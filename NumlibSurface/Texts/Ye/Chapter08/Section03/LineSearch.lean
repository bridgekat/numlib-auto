/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter08.Section03
import Mathlib.Topology.Instances.Matrix
import Numlib.Optimization.Complexity.Telescoping

/-!
# Ye, Section 8.3.1: Attainment of the potential line searches

Algorithm 8.2 of [ye1997interior] minimizes the primal-dual potential on a dual
ray and then on a primal ray. For a fixed positive definite factor, an affine ray
either contains a trial below positive tolerance or the potential attains a minimum on it.
A strictly feasible run with this tolerance exit reaches the corrected bound of
Corollary 8.15.

## Main definitions

* `Ye.algorithm_8_2_with_tolerance` permits the exact iteration or an early
  feasible trial with objective gap below tolerance.

## Main results

* `Ye.semidefiniteAffineRay_attainment_or_tolerance` proves the alternatives
  for the matrix potential on a nonempty positive definite affine ray.
* `Ye.semidefiniteDualPotentialSearch_attainment_or_tolerance` and
  `Ye.semidefinitePrimalPotentialSearch_attainment_or_tolerance` apply the
  alternatives to the two searches of Algorithm 8.2.
* `Ye.algorithm_8_2_search_attainment_or_tolerance` gives an exact iteration or
  a feasible tolerance exit.
* Corollary 8.15, `Ye.corollary_8_15_with_tolerance` constructs a strictly
  feasible run and bounds the iteration at which the gap reaches tolerance.

## Deviations from the source

* **Algorithm 8.2 and Corollary 8.15** (correction). The printed proof assumes that the exact
  line searches attain their minima, which it does not establish; the algorithm may stop at a
  strictly feasible trial below tolerance. No counterexample to the printed bound is known. See
  `Ye.corollary_8_15_with_tolerance`.
* **Corollary 8.15** (generalization). The bound holds at every strictly feasible start and
  includes the initial log-det barrier excess. See `Ye.corollary_8_15_with_tolerance`.
-/

open Matrix Set
open scoped Matrix

namespace Ye

variable {n : Type*} [Fintype n] [DecidableEq n]

private theorem semidefinitePrimalDualPotential_comm (X S : Matrix n n ℝ) (ρ : ℝ) :
    semidefinitePrimalDualPotential X S ρ = semidefinitePrimalDualPotential S X ρ := by
  unfold semidefinitePrimalDualPotential
  rw [Matrix.trace_mul_comm S X, Matrix.det_mul, Matrix.det_mul, mul_comm X.det S.det]

omit [Fintype n] [DecidableEq n] in
private theorem posSemidef_affine_ray_isClosed [Finite n] {A D : Matrix n n ℝ}
    (hA : A.IsHermitian) (hD : D.IsHermitian) :
    IsClosed {t : ℝ | (A + t • D).PosSemidef} := by
  classical
  let _ := Fintype.ofFinite n
  have hquad (v : n → ℝ) (t : ℝ) :
      v ⬝ᵥ ((A + t • D) *ᵥ v) = (v ⬝ᵥ (A *ᵥ v)) + t * (v ⬝ᵥ (D *ᵥ v)) := by
    simp only [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
      smul_eq_mul]
  have he : {t : ℝ | (A + t • D).PosSemidef} =
      ⋂ v : n → ℝ, {t : ℝ | 0 ≤ (v ⬝ᵥ (A *ᵥ v)) + t * (v ⬝ᵥ (D *ᵥ v))} := by
    ext t
    simp only [mem_ofPred_eq, mem_iInter]
    constructor
    · intro h v
      rw [← hquad]
      simpa only [star_trivial] using h.dotProduct_mulVec_nonneg v
    · intro h
      have hY : (A + t • D).IsHermitian :=
        Matrix.isHermitian_iff_isSymm.mpr (hA.isSymm.add (hD.isSymm.smul t))
      apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hY
      intro v
      simpa only [star_trivial, hquad] using h v
  rw [he]
  exact isClosed_iInter fun v =>
    isClosed_le continuous_const (continuous_const.add (continuous_id.mul continuous_const))

/-- **Algorithm 8.2** of [ye1997interior]. On a nonempty positive definite
affine ray with a fixed positive definite factor and a positive parameter
$\rho$, either a trial has trace gap below a positive tolerance or the
primal-dual potential attains its minimum on the ray. -/
theorem semidefiniteAffineRay_attainment_or_tolerance [Nonempty n]
    {S A D : Matrix n n ℝ} (hS : S.PosDef) (hA : A.IsHermitian) (hD : D.IsHermitian)
    {ε ρ l : ℝ} (hε : 0 < ε) (hρ : 0 < ρ)
    (hnonempty : ∃ t : ℝ, l ≤ t ∧ (A + t • D).PosDef) :
    let T := {t : ℝ | l ≤ t ∧ (A + t • D).PosDef}
    (∃ t ∈ T, (S * (A + t • D)).trace < ε) ∨
      ∃ t ∈ T, IsMinOn (fun a => semidefinitePrimalDualPotential (A + a • D) S ρ) T t := by
  let N : ℝ := Fintype.card n
  let Y (t : ℝ) := A + t • D
  let T := {t : ℝ | l ≤ t ∧ (Y t).PosDef}
  let gap (t : ℝ) := (S * Y t).trace
  let det (t : ℝ) := (Y t * S).det
  let f (t : ℝ) := semidefinitePrimalDualPotential (Y t) S ρ
  change (∃ t ∈ T, gap t < ε) ∨ ∃ t ∈ T, IsMinOn f T t
  by_cases hs : ∃ t ∈ T, gap t < ε
  · exact Or.inl hs
  refine Or.inr ?_
  obtain ⟨t₀, ht₀⟩ := hnonempty
  have h₀ : t₀ ∈ T := ht₀
  have hgap (t : ℝ) (ht : t ∈ T) : ε ≤ gap t :=
    le_of_not_gt fun h => hs ⟨t, ht, h⟩
  by_cases hzero : D = 0
  · refine ⟨t₀, h₀, isMinOn_iff.mpr ?_⟩
    intro t _
    simp [f, Y, hzero]
  let M := f t₀
  let U := {t ∈ T | f t ≤ M}
  have hU₀ : t₀ ∈ U := ⟨h₀, le_rfl⟩
  have hdetpos (t : ℝ) (ht : t ∈ T) : 0 < det t := by
    have hY : (Y t).PosDef := ht.2
    change 0 < (Y t * S).det
    rw [Matrix.det_mul]
    exact mul_pos hY.det_pos hS.det_pos
  have hYcont : Continuous Y := continuous_const.add (continuous_id.smul continuous_const)
  have hgapcont : Continuous gap := (continuous_const.matrix_mul hYcont).matrix_trace
  have hdcont : Continuous det := (hYcont.matrix_mul continuous_const).matrix_det
  let gcl (t : ℝ) := max ε (gap t)
  have hgcl : Continuous gcl := continuous_const.max hgapcont
  have hlogcl : Continuous (fun t => Real.log (gcl t)) :=
    hgcl.log fun t => (hε.trans_le (le_max_left _ _)).ne'
  let L (t : ℝ) := Real.exp ((N + ρ) * Real.log (gcl t) - M)
  have hLc : Continuous L :=
    Real.continuous_exp.comp ((continuous_const.mul hlogcl).sub continuous_const)
  have hsublevel : U =
      (((Ici l ∩ {t | (Y t).PosSemidef}) ∩ {t | ε ≤ gap t}) ∩ {t | L t ≤ det t}) := by
    ext t
    constructor
    · rintro ⟨ht, hf⟩
      have hge := hgap t ht
      refine ⟨⟨⟨ht.1, ht.2.posSemidef⟩, hge⟩, ?_⟩
      change Real.exp ((N + ρ) * Real.log (max ε (gap t)) - M) ≤ det t
      rw [max_eq_right hge]
      apply (Real.le_log_iff_exp_le (hdetpos t ht)).mp
      change (N + ρ) * Real.log (gap t) - Real.log (det t) ≤ M at hf
      linarith only [hf]
    · rintro ⟨⟨⟨htl, hts⟩, hge⟩, hLd⟩
      have hdp : 0 < det t := (Real.exp_pos _).trans_le hLd
      have hYdet : (Y t).det ≠ 0 := by
        intro he
        apply hdp.ne'
        change (Y t * S).det = 0
        rw [Matrix.det_mul, he, zero_mul]
      have hps : (Y t).PosSemidef := hts
      refine ⟨⟨htl, hps.posDef_iff_det_ne_zero.mpr hYdet⟩, ?_⟩
      change Real.exp ((N + ρ) * Real.log (max ε (gap t)) - M) ≤ det t at hLd
      rw [max_eq_right (show ε ≤ gap t from hge)] at hLd
      have hf := (Real.le_log_iff_exp_le hdp).mpr hLd
      change (N + ρ) * Real.log (gap t) - Real.log (det t) ≤ M
      linarith only [hf]
  have hclosed : IsClosed U := by
    rw [hsublevel]
    exact ((isClosed_Ici.inter (posSemidef_affine_ray_isClosed hA hD)).inter
      (isClosed_le continuous_const hgapcont)).inter (isClosed_le hLc hdcont)
  have hgap_affine (t : ℝ) :
      gap t = (S * A).trace + t * (S * D).trace := by
    change (S * (A + t • D)).trace = _
    rw [Matrix.mul_add, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
  have hbounded : ∃ B : ℝ, ∀ t ∈ U, t ≤ B := by
    rcases lt_trichotomy (S * D).trace 0 with hc | hc | hc
    · refine ⟨((S * A).trace - ε) / (-(S * D).trace), fun t ht => ?_⟩
      apply (le_div_iff₀ (neg_pos.mpr hc)).mpr
      have h := hgap t ht.1
      rw [hgap_affine] at h
      linarith only [h]
    · have hn : ¬D.PosSemidef := by
        intro hp
        have h := hp.trace_mul_pos_of_posDef hzero hS
        rw [Matrix.trace_mul_comm, hc] at h
        exact lt_irrefl _ h
      obtain ⟨v, hv⟩ : ∃ v : n → ℝ, v ⬝ᵥ (D *ᵥ v) < 0 := by
        by_contra! h
        apply hn
        exact Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hD
          (by simpa only [star_trivial] using h)
      refine ⟨(v ⬝ᵥ (A *ᵥ v)) / (-(v ⬝ᵥ (D *ᵥ v))), fun t ht => ?_⟩
      apply (le_div_iff₀ (neg_pos.mpr hv)).mpr
      have h := (show (Y t).PosDef from ht.1.2).posSemidef.dotProduct_mulVec_nonneg v
      change 0 ≤ star v ⬝ᵥ ((A + t • D) *ᵥ v) at h
      simp only [star_trivial, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add,
        dotProduct_smul, smul_eq_mul] at h
      linarith only [h]
    · let G := Real.exp ((M - N * Real.log N) / ρ)
      refine ⟨(G - (S * A).trace) / (S * D).trace, fun t ht => ?_⟩
      have h := (semidefinitePrimalDualPotential_lower
        (show (Y t).PosDef from ht.1.2) hS ρ).trans (show f t ≤ M from ht.2)
      change ρ * Real.log (gap t) + N * Real.log N ≤ M at h
      have hg : gap t ≤ G := by
        apply (Real.log_le_iff_le_exp (hε.trans_le (hgap t ht.1))).mp
        apply (le_div_iff₀ hρ).mpr
        linarith only [h]
      rw [hgap_affine] at hg
      apply (le_div_iff₀ hc).mpr
      linarith only [hg]
  obtain ⟨B, hB⟩ := hbounded
  have hcompact : IsCompact U :=
    isCompact_Icc.of_isClosed_subset hclosed fun t ht => ⟨ht.1.1, hB t ht⟩
  have hf : ContinuousOn f U := by
    change ContinuousOn (fun t => (N + ρ) * Real.log (gap t) - Real.log (det t)) U
    have hglog : ContinuousOn (fun t => Real.log (gap t)) U :=
      hgapcont.continuousOn.log (fun t ht => (hε.trans_le (hgap t ht.1)).ne')
    have hdlog : ContinuousOn (fun t => Real.log (det t)) U :=
      hdcont.continuousOn.log (fun t ht => (hdetpos t ht.1).ne')
    exact (continuousOn_const.mul hglog).sub hdlog
  obtain ⟨t, ht, hmin⟩ := hcompact.exists_isMinOn ⟨t₀, hU₀⟩ hf
  refine ⟨t, ht.1, isMinOn_iff.mpr fun a ha => ?_⟩
  by_cases h : f a ≤ M
  · exact isMinOn_iff.mp hmin a ⟨ha, h⟩
  · exact (show f t ≤ M from ht.2).trans (le_of_lt (lt_of_not_ge h))


open scoped MatrixOrder Matrix.Norms.Frobenius

variable {m : Type*} [Fintype m] [DecidableEq m]

omit [Fintype n] [DecidableEq n] [DecidableEq m] in
private theorem constraintCombination_isHermitian (P : SemidefiniteProgram m n) (y : m → ℝ) :
    (∑ i, y i • P.A i).IsHermitian := by
  apply Matrix.isHermitian_iff_isSymm.mpr
  change (∑ i, y i • P.A i)ᵀ = ∑ i, y i • P.A i
  simp only [transpose_sum, transpose_smul]
  exact Finset.sum_congr rfl (fun i _ => congrArg (y i • ·) (P.symm_A i).eq)

private theorem lineSearch_trialSlack_isHermitian (P : SemidefiniteProgram m n)
    (X : Matrix n n ℝ) (z ρ : ℝ) :
    (semidefiniteDualPotentialTrial P X z ρ).2.IsHermitian := by
  let y := (semidefiniteDualPotentialTrial P X z ρ).1
  change (P.C - ∑ i, y i • P.A i).IsHermitian
  exact (Matrix.isHermitian_iff_isSymm.mpr P.symm_C).sub (constraintCombination_isHermitian P y)

omit [DecidableEq n] [DecidableEq m] in
private theorem lineSearch_gap_eq_trace {P : SemidefiniteProgram m n}
    {X : Matrix n n ℝ} {ys : (m → ℝ) × Matrix n n ℝ}
    (hx : X ∈ P.primalInterior) (hy : ys ∈ P.dualInterior) :
    P.primalObjective X - P.dualObjective ys = (ys.2 * X).trace := by
  have hY : ys.2.PosDef := hy.1
  simpa only [matrixInner, hY.isHermitian.isSymm.eq] using
    (SemidefiniteProgram.dualityGap_eq_matrixInner (P := P)
      ⟨(show X.PosDef from hx.1).posSemidef, hx.2⟩ ⟨hY.posSemidef, hy.2⟩)

private theorem dualTrial_slack_affine (P : SemidefiniteProgram m n)
    (X : Matrix n n ℝ) (ρ : ℝ) :
    ∃ D : Matrix n n ℝ, D.IsHermitian ∧ ∀ z,
      (semidefiniteDualPotentialTrial P X z ρ).2 =
        (semidefiniteDualPotentialTrial P X 0 ρ).2 + z • D := by
  let c : ℝ := Fintype.card n + ρ
  let G := semidefiniteScaledGram P X
  let R := CFC.sqrt X
  let g := fun i => matrixInner (semidefiniteScaledConstraint P X i) (R * P.C * R)
  let w := G⁻¹ *ᵥ P.b
  let a := c⁻¹ • w
  let V := ∑ i, a i • P.A i
  let y (z : ℝ) := (semidefiniteDualPotentialTrial P X z ρ).1
  have hy (z : ℝ) : y z = y 0 + z • a := by
    change G⁻¹ *ᵥ g - ((P.primalObjective X - z) / c) • w =
      G⁻¹ *ᵥ g - ((P.primalObjective X - 0) / c) • w + z • (c⁻¹ • w)
    rw [sub_zero, sub_div, sub_smul, smul_smul, div_eq_mul_inv z]
    abel
  have hsum (z : ℝ) :
      (∑ i, y z i • P.A i) = (∑ i, y 0 i • P.A i) + z • V := by
    change _ = _ + z • ∑ i, a i • P.A i
    rw [hy z]
    simp only [Pi.add_apply, Pi.smul_apply, add_smul, smul_eq_mul, mul_smul,
      Finset.sum_add_distrib, Finset.smul_sum]
  refine ⟨-V, (constraintCombination_isHermitian P a).neg, fun z => ?_⟩
  change P.C - (∑ i, y z i • P.A i) = P.C - (∑ i, y 0 i • P.A i) + z • -V
  rw [hsum, smul_neg]
  abel

/-- The dual search of Algorithm 8.2 either finds a strictly feasible trial
below tolerance or attains its minimum, including the old dual pair as a
candidate. -/
theorem semidefiniteDualPotentialSearch_attainment_or_tolerance [Nonempty n]
    {P : SemidefiniteProgram m n} {X : Matrix n n ℝ} {ys : (m → ℝ) × Matrix n n ℝ}
    (hx : X ∈ P.primalInterior) (hy : ys ∈ P.dualInterior) {ε ρ : ℝ}
    (hε : 0 < ε) (hρ : 0 < ρ) :
    let T := semidefiniteDualPotentialSearch P X ys ρ
    (∃ u ∈ T, P.primalObjective X - P.dualObjective u < ε) ∨
      ∃ u ∈ T, IsMinOn (fun v => semidefinitePrimalDualPotential X v.2 ρ) T u := by
  let l := P.dualObjective ys
  let trial (z : ℝ) := semidefiniteDualPotentialTrial P X z ρ
  let A := (trial 0).2
  obtain ⟨D, hD, hDaff⟩ := dualTrial_slack_affine P X ρ
  let Y (z : ℝ) := A + z • D
  let K := {z : ℝ | l ≤ z ∧ (Y z).PosDef}
  let T := semidefiniteDualPotentialSearch P X ys ρ
  let f (u : (m → ℝ) × Matrix n n ℝ) := semidefinitePrimalDualPotential X u.2 ρ
  have hA : A.IsHermitian := lineSearch_trialSlack_isHermitian P X 0 ρ
  have hX : X.PosDef := hx.1
  have hyT : ys ∈ T := Or.inl rfl
  have hex (z : ℝ) : (trial z).2 = Y z := hDaff z
  have hfeas (z : ℝ) (hz : z ∈ K) : trial z ∈ P.dualInterior := by
    refine ⟨?_, ?_⟩
    · rw [hex]
      exact hz.2
    · change (∑ i, (trial z).1 i • P.A i) + (P.C - ∑ i, (trial z).1 i • P.A i) = P.C
      abel
  have hcand (z : ℝ) (hz : z ∈ K) : trial z ∈ T :=
    Or.inr ⟨hfeas z hz, z, hz.1, rfl⟩
  have hf (z : ℝ) : f (trial z) = semidefinitePrimalDualPotential (Y z) X ρ := by
    change semidefinitePrimalDualPotential X (trial z).2 ρ = _
    rw [hex, semidefinitePrimalDualPotential_comm X (Y z)]
  change (∃ u ∈ T, P.primalObjective X - P.dualObjective u < ε) ∨
    ∃ u ∈ T, IsMinOn f T u
  by_cases hK : K.Nonempty
  · rcases semidefiniteAffineRay_attainment_or_tolerance hX hA hD hε hρ hK with
      ⟨z, hz, hgap⟩ | ⟨z, hz, hmin⟩
    · refine Or.inl ⟨trial z, hcand z hz, ?_⟩
      rw [lineSearch_gap_eq_trace hx (hfeas z hz), hex, trace_mul_comm]
      exact hgap
    · have hcmp (w : (m → ℝ) × Matrix n n ℝ)
          (hw : w ∈ P.dualInterior) (a : ℝ) (ha : l ≤ a) (he : w = trial a) :
          f (trial z) ≤ f w := by
        have haK : a ∈ K := ⟨ha, by
          rw [← hex, ← he]
          exact hw.1⟩
        rw [he, hf, hf]
        exact isMinOn_iff.mp hmin a haK
      rcases le_total (f ys) (f (trial z)) with h | h
      · refine Or.inr ⟨ys, hyT, isMinOn_iff.mpr fun w hw => ?_⟩
        rcases hw with rfl | ⟨hi, a, ha, he⟩
        · exact le_rfl
        · exact h.trans (hcmp w hi a ha he)
      · refine Or.inr ⟨trial z, hcand z hz, isMinOn_iff.mpr fun w hw => ?_⟩
        rcases hw with rfl | ⟨hi, a, ha, he⟩
        · exact h
        · exact hcmp w hi a ha he
  · refine Or.inr ⟨ys, hyT, isMinOn_iff.mpr fun w hw => ?_⟩
    rcases hw with rfl | ⟨hi, a, ha, he⟩
    · exact le_rfl
    · exfalso
      apply hK
      refine ⟨a, ha, ?_⟩
      rw [← hex]
      change (semidefiniteDualPotentialTrial P X a ρ).2.PosDef
      rw [← he]
      exact hi.1

/-- The primal search of Algorithm 8.2 either finds a strictly feasible trial
below tolerance or attains its minimum. The scaled Gram matrix is invertible
so the whole projected ray respects the primal affine equalities. -/
theorem semidefinitePrimalPotentialSearch_attainment_or_tolerance [Nonempty n]
    {P : SemidefiniteProgram m n} {X : Matrix n n ℝ} {ys : (m → ℝ) × Matrix n n ℝ}
    (hx : X ∈ P.primalInterior) (hy : ys ∈ P.dualInterior)
    (hG : IsUnit (semidefiniteScaledGram P X)) {ε ρ : ℝ}
    (hε : 0 < ε) (hρ : 0 < ρ) :
    let T := semidefinitePrimalPotentialSearch P X ys ρ
    (∃ Y ∈ T, P.primalObjective Y - P.dualObjective ys < ε) ∨
      ∃ Y ∈ T, IsMinOn (fun Z => semidefinitePrimalDualPotential Z ys.2 ρ) T Y := by
  let R := CFC.sqrt X
  let z := P.dualObjective ys
  let Q := semidefiniteProjectedGradient P X z ρ
  let D := -(R * Q * R)
  let W (a : ℝ) := X + a • D
  let K := {a : ℝ | 0 ≤ a ∧ (W a).PosDef}
  let T := semidefinitePrimalPotentialSearch P X ys ρ
  let f (Y : Matrix n n ℝ) := semidefinitePrimalDualPotential Y ys.2 ρ
  have hX : X.PosDef := hx.1
  have hS : ys.2.PosDef := hy.1
  have hR : R.IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg X)).isHermitian
  have hRS : (R * (semidefiniteDualPotentialTrial P X z ρ).2 * R).IsHermitian := by
    simpa only [hR.eq] using Matrix.isHermitian_conjTranspose_mul_mul R
      (lineSearch_trialSlack_isHermitian P X z ρ)
  have hQ : Q.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr
    ((hRS.isSymm.smul _).sub Matrix.isSymm_one)
  have hD : D.IsHermitian := by
    apply Matrix.IsHermitian.neg
    simpa only [hR.eq] using Matrix.isHermitian_conjTranspose_mul_mul R hQ
  have hW (a : ℝ) : W a = X - a • (R * Q * R) := by
    change X + a • (-(R * Q * R)) = _
    rw [smul_neg, sub_eq_add_neg]
  have hgap : 0 < P.primalObjective X - z := by
    rw [lineSearch_gap_eq_trace hx hy]
    exact hS.posSemidef.trace_mul_pos_of_posDef hS.isUnit.ne_zero hX
  have hN : (0 : ℝ) ≤ Fintype.card n := Nat.cast_nonneg _
  have hcoef : 0 < (Fintype.card n : ℝ) + ρ := add_pos_of_nonneg_of_pos hN hρ
  have heq (a : ℝ) (i : m) : matrixInner (P.A i) (W a) = P.b i := by
    by_cases hzero : Q = 0
    · rw [hW, hzero, Matrix.mul_zero, Matrix.zero_mul, smul_zero, sub_zero]
      exact hx.2 i
    have ha : W a = semidefinitePrimalPotentialStep P X z ρ (a * ‖Q‖) := by
      change W a = X - (a * ‖Q‖ / ‖Q‖) • (R * Q * R)
      rw [hW, mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr hzero)]
    rw [ha]
    exact (semidefinitePrimalPotentialStep_preserves hx hgap.ne' hcoef.ne' hG (a * ‖Q‖)).1 i
  have hcand (a : ℝ) (ha : a ∈ K) : W a ∈ T :=
    ⟨⟨ha.2, heq a⟩, a, ha.1, hW a⟩
  have hK : K.Nonempty := ⟨0, le_rfl, by simpa only [W, zero_smul, add_zero] using hX⟩
  change (∃ Y ∈ T, P.primalObjective Y - P.dualObjective ys < ε) ∨
    ∃ Y ∈ T, IsMinOn f T Y
  rcases semidefiniteAffineRay_attainment_or_tolerance hS hX.isHermitian hD hε hρ hK with
    ⟨a, ha, hsmall⟩ | ⟨a, ha, hmin⟩
  · refine Or.inl ⟨W a, hcand a ha, ?_⟩
    rw [lineSearch_gap_eq_trace (show W a ∈ P.primalInterior from (hcand a ha).1) hy]
    exact hsmall
  · refine Or.inr ⟨W a, hcand a ha, isMinOn_iff.mpr fun Y hY => ?_⟩
    obtain ⟨hYfeas, b, hb, heY⟩ := hY
    have heY' : Y = W b := heY.trans (hW b).symm
    have hbK : b ∈ K := ⟨hb, heY' ▸ hYfeas.1⟩
    rw [heY']
    exact isMinOn_iff.mp hmin b hbK

/-- **Algorithm 8.2** of [ye1997interior] admits a next step from a strictly
feasible nonterminal pair and an invertible scaled Gram matrix, with the
following tolerance safeguard. End the run if a strictly feasible trial in
either search has gap below tolerance. Otherwise both exact minima exist
and the original two-search iteration applies. -/
theorem algorithm_8_2_search_attainment_or_tolerance [Nonempty n]
    {P : SemidefiniteProgram m n} {X : Matrix n n ℝ} {ys : (m → ℝ) × Matrix n n ℝ}
    (hx : X ∈ P.primalInterior) (hy : ys ∈ P.dualInterior)
    (hG : IsUnit (semidefiniteScaledGram P X)) {ε : ℝ} (hε : 0 < ε)
    (hgap : ε ≤ P.primalObjective X - P.dualObjective ys) :
    let ρ := Real.sqrt (Fintype.card n : ℝ)
    let T := semidefiniteDualPotentialSearch P X ys ρ
    (∃ u ∈ T, P.primalObjective X - P.dualObjective u < ε) ∨
      ∃ u ∈ T, IsMinOn (fun v => semidefinitePrimalDualPotential X v.2 ρ) T u ∧
        ((∃ Y ∈ semidefinitePrimalPotentialSearch P X u ρ,
          P.primalObjective Y - P.dualObjective u < ε) ∨ ∃ Y, algorithm_8_2 P ε X ys Y u) := by
  let ρ := Real.sqrt (Fintype.card n : ℝ)
  have hρ : 0 < ρ := by
    apply Real.sqrt_pos.mpr
    exact_mod_cast Fintype.card_pos (α := n)
  rcases semidefiniteDualPotentialSearch_attainment_or_tolerance hx hy hε hρ with
    ⟨u, hu, hs⟩ | ⟨u, hu, hd⟩
  · exact Or.inl ⟨u, hu, hs⟩
  have huInt : u ∈ P.dualInterior := by
    rcases hu with h | h
    · exact h.symm ▸ hy
    · exact h.1
  refine Or.inr ⟨u, hu, hd, ?_⟩
  rcases semidefinitePrimalPotentialSearch_attainment_or_tolerance hx huInt hG hε hρ with
    ⟨Y, hY, hs⟩ | ⟨Y, hY, hp⟩
  · exact Or.inl ⟨Y, hY, hs⟩
  · exact Or.inr ⟨Y, Or.inr ⟨hgap, hu, hd, hY, hp⟩⟩


/-- **Algorithm 8.2** of [ye1997interior], with a tolerance exit. An iteration
either follows the exact two-search transition, or stops early at a feasible
dual trial or a feasible primal trial at the dual minimizer whose gap is below
$\epsilon$. -/
def algorithm_8_2_with_tolerance (P : SemidefiniteProgram m n) (ε : ℝ)
    (X : Matrix n n ℝ) (ys : (m → ℝ) × Matrix n n ℝ)
    (Y : Matrix n n ℝ) (u : (m → ℝ) × Matrix n n ℝ) : Prop :=
  let ρ := Real.sqrt (Fintype.card n : ℝ)
  let T := semidefiniteDualPotentialSearch P X ys ρ
  algorithm_8_2 P ε X ys Y u ∨
    (ε ≤ P.primalObjective X - P.dualObjective ys ∧
      ((Y = X ∧ u ∈ T ∧ P.primalObjective X - P.dualObjective u < ε) ∨
        (u ∈ T ∧ IsMinOn (fun v => semidefinitePrimalDualPotential X v.2 ρ) T u ∧
          Y ∈ semidefinitePrimalPotentialSearch P X u ρ ∧
          P.primalObjective Y - P.dualObjective u < ε)))

private theorem lineSearch_dualCandidate_interior {P : SemidefiniteProgram m n} {ρ : ℝ}
    {X : Matrix n n ℝ} {ys u : (m → ℝ) × Matrix n n ℝ}
    (hy : ys ∈ P.dualInterior) (hu : u ∈ semidefiniteDualPotentialSearch P X ys ρ) :
    u ∈ P.dualInterior := by
  rcases hu with h | h
  · exact h.symm ▸ hy
  · exact h.1

/-- The tolerance-exit version of Algorithm 8.2 can advance from every
strictly feasible pair with invertible scaled Gram matrix, and the returned
pair is strictly feasible. A terminal pair stays fixed. -/
theorem algorithm_8_2_with_tolerance_step_exists [Nonempty n]
    {P : SemidefiniteProgram m n} {X : Matrix n n ℝ} {ys : (m → ℝ) × Matrix n n ℝ}
    (hx : X ∈ P.primalInterior) (hy : ys ∈ P.dualInterior)
    (hG : IsUnit (semidefiniteScaledGram P X)) {ε : ℝ} (hε : 0 < ε) :
    ∃ Y u, Y ∈ P.primalInterior ∧ u ∈ P.dualInterior ∧
      algorithm_8_2_with_tolerance P ε X ys Y u := by
  by_cases hstop : P.primalObjective X - P.dualObjective ys < ε
  · exact ⟨X, ys, hx, hy, Or.inl (Or.inl ⟨hstop, rfl, rfl⟩)⟩
  have hgap := le_of_not_gt hstop
  rcases algorithm_8_2_search_attainment_or_tolerance hx hy hG hε hgap with
    ⟨u, hu, hs⟩ | ⟨u, hu, hd, ⟨Y, hY, hs⟩ | ⟨Y, hY⟩⟩
  · exact ⟨X, u, hx, lineSearch_dualCandidate_interior hy hu,
      Or.inr ⟨hgap, Or.inl ⟨rfl, hu, hs⟩⟩⟩
  · exact ⟨Y, u, hY.1, lineSearch_dualCandidate_interior hy hu,
      Or.inr ⟨hgap, Or.inr ⟨hu, hd, hY, hs⟩⟩⟩
  · have hYfeas : Y ∈ P.primalInterior := by
      rcases hY with ⟨_, hEq, _⟩ | ⟨_, _, _, hMem, _⟩
      · exact hEq.symm ▸ hx
      · exact hMem.1
    exact ⟨Y, u, hYfeas, lineSearch_dualCandidate_interior hy hu, Or.inl hY⟩

/-- **Corollary 8.15** of [ye1997interior], with an early tolerance exit.
Assume the scaled Gram matrix is invertible along the strictly feasible
affine slice. There is a strictly feasible run of the tolerance-exit
Algorithm 8.2 from the given initial pair, and its gap falls below
$\epsilon$ by the rounded bound of the attained-search corollary with the
initial barrier excess.

**Correction.** Corollary 8.15 bounds the iterations of Algorithm 8.2, whose steps are exact
line searches, but the printed proof does not establish that each exact line search attains its
minimum. For example, in the scalar problem with no equality constraints and $C=S=X=1$, the
primal search ray is $X(a)=1-a$, $0\le a<1$, on which the potential is unbounded below as the
gap tends to zero. The corollary is therefore stated for the algorithm with a tolerance exit,
which always has a run. No counterexample to the printed bound is known.

**Generalization.** For an arbitrary strictly feasible initial pair the bound
includes the initial log-det barrier excess. It vanishes under the standing
central-start assumption in §8.3. -/
theorem corollary_8_15_with_tolerance [Nonempty n] (P : SemidefiniteProgram m n)
    {ε : ℝ} (hε : 0 < ε) {X₀ : Matrix n n ℝ} {ys₀ : (m → ℝ) × Matrix n n ℝ}
    (hx : X₀ ∈ P.primalInterior) (hy : ys₀ ∈ P.dualInterior)
    (hG : ∀ X ∈ P.primalInterior, IsUnit (semidefiniteScaledGram P X)) :
    let N : ℝ := Fintype.card n
    let g₀ := P.primalObjective X₀ - P.dualObjective ys₀
    let B₀ := semidefinitePrimalDualPotential X₀ ys₀.2 0 - N * Real.log N
    ∃ (X : ℕ → Matrix n n ℝ) (ys : ℕ → (m → ℝ) × Matrix n n ℝ) (k : ℕ),
      X 0 = X₀ ∧ ys 0 = ys₀ ∧
      (∀ j, X j ∈ P.primalInterior ∧ ys j ∈ P.dualInterior) ∧
      (∀ j, algorithm_8_2_with_tolerance P ε (X j) (ys j) (X (j + 1)) (ys (j + 1))) ∧
      k ≤ ⌈(Real.sqrt N * Real.log (g₀ / ε) + B₀) / (21 / 400)⌉₊ + 1 ∧
      P.primalObjective (X k) - P.dualObjective (ys k) < ε := by
  classical
  let Z := {q : Matrix n n ℝ × ((m → ℝ) × Matrix n n ℝ) |
    q.1 ∈ P.primalInterior ∧ q.2 ∈ P.dualInterior}
  have hnext (q : Z) : ∃ r : Z, algorithm_8_2_with_tolerance P ε q.1.1 q.1.2 r.1.1 r.1.2 := by
    obtain ⟨Y, u, hY, hu, hstep⟩ := algorithm_8_2_with_tolerance_step_exists
      q.2.1 q.2.2 (hG q.1.1 q.2.1) hε
    exact ⟨⟨(Y, u), hY, hu⟩, hstep⟩
  let F (q : Z) : Z := Classical.choose (hnext q)
  let q₀ : Z := ⟨(X₀, ys₀), hx, hy⟩
  let q (j : ℕ) : Z := F^[j] q₀
  let X (j : ℕ) := (q j).1.1
  let ys (j : ℕ) := (q j).1.2
  have hfeas (j : ℕ) : X j ∈ P.primalInterior ∧ ys j ∈ P.dualInterior := (q j).2
  have hrun (j : ℕ) : algorithm_8_2_with_tolerance P ε (X j) (ys j)
      (X (j + 1)) (ys (j + 1)) := by
    simpa only [X, ys, q, Function.iterate_succ_apply'] using Classical.choose_spec (hnext (q j))
  let N : ℝ := Fintype.card n
  let ρ := Real.sqrt N
  let δ : ℝ := 21 / 400
  let g (j : ℕ) := P.primalObjective (X j) - P.dualObjective (ys j)
  let pot (j : ℕ) := semidefinitePrimalDualPotential (X j) (ys j).2 ρ
  let B₀ := semidefinitePrimalDualPotential X₀ ys₀.2 0 - N * Real.log N
  let budget := ρ * Real.log ((P.primalObjective X₀ - P.dualObjective ys₀) / ε) + B₀
  let K : ℕ := ⌈budget / δ⌉₊ + 1
  have hδ : 0 < δ := by norm_num [δ]
  have htrace (j : ℕ) : g j = ((ys j).2 * X j).trace :=
    lineSearch_gap_eq_trace (hfeas j).1 (hfeas j).2
  have hinit : P.primalObjective X₀ - P.dualObjective ys₀ = (ys₀.2 * X₀).trace :=
    lineSearch_gap_eq_trace hx hy
  have hinitpos : 0 < P.primalObjective X₀ - P.dualObjective ys₀ := by
    rw [hinit]
    have hS : ys₀.2.PosDef := hy.1
    exact hS.posSemidef.trace_mul_pos_of_posDef hS.isUnit.ne_zero hx.1
  have hbudget : pot 0 - (ρ * Real.log ε + N * Real.log N) = budget := by
    change semidefinitePrimalDualPotential X₀ ys₀.2 ρ - (ρ * Real.log ε + N * Real.log N) =
      ρ * Real.log ((P.primalObjective X₀ - P.dualObjective ys₀) / ε) + B₀
    rw [Real.log_div hinitpos.ne' hε.ne', hinit]
    dsimp only [B₀, semidefinitePrimalDualPotential]
    ring
  have hceil : budget / δ ≤ (⌈budget / δ⌉₊ : ℝ) := Nat.le_ceil _
  have hK : budget / δ < (K : ℝ) := by
    apply hceil.trans_lt
    change (↑⌈budget / δ⌉₊ : ℝ) < (↑(⌈budget / δ⌉₊ + 1) : ℝ)
    push_cast
    linarith
  have hhit : ∃ k ≤ K, g k < ε := by
    by_contra! hnone
    have hdec (j : ℕ) (hj : j < K) : δ ≤ pot j - pot (j + 1) := by
      rcases hrun j with he | ⟨_, ⟨hYeq, _, hearly⟩ | ⟨_, _, _, hearly⟩⟩
      · have h := algorithm_8_2_decreases (hfeas j).1 (hfeas j).2
          (hG (X j) (hfeas j).1) (hnone j hj.le) he
        change pot (j + 1) ≤ pot j - δ at h
        linarith only [h]
      · exfalso
        apply (hnone (j + 1) (Nat.succ_le_of_lt hj)).not_gt
        change P.primalObjective (X (j + 1)) - P.dualObjective (ys (j + 1)) < ε
        rw [hYeq]
        exact hearly
      · exact ((hnone (j + 1) (Nat.succ_le_of_lt hj)).not_gt hearly).elim
    have hcounts : (K : ℝ) * δ ≤ pot 0 - pot K := by
      simpa only [Finset.card_range] using
        (Optimization.card_mul_le_sub_of_decrease (φ := pot) (c := δ) (T := Finset.range K)
          (N := K) (subset_rfl)
          (fun j hj => by linarith only [hdec j hj, hδ])
          (fun j hj => hdec j (Finset.mem_range.mp hj)))
    have hlow₀ : ρ * Real.log (g K) + N * Real.log N ≤ pot K := by
      rw [htrace K]
      exact semidefinitePrimalDualPotential_lower (hfeas K).1.1 (hfeas K).2.1 ρ
    have hlog := mul_le_mul_of_nonneg_left (Real.log_le_log hε (hnone K le_rfl))
      (Real.sqrt_nonneg N)
    change ρ * Real.log ε ≤ ρ * Real.log (g K) at hlog
    have hbudget_lt := (div_lt_iff₀ hδ).mp hK
    linarith only [hcounts, hlow₀, hlog, hbudget_lt, hbudget]
  obtain ⟨k, hk, hsmall⟩ := hhit
  exact ⟨X, ys, k, rfl, rfl, hfeas, hrun, hk, hsmall⟩


end Ye
