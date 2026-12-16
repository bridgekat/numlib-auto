/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter06.Section02
import NumlibSurface.Texts.Ye.Chapter07.Section02.DirectionBlocks

/-!
# Ye, Section 6.2: Exact decisions from small Phase I gaps

This module proves Theorem 6.6 of [ye1997interior]. Suppose that (6.5) has a feasible point with
coordinates between $n^{-d}$ and $n^d$ (6.9), or that (6.11) has a slack with this property (6.10).
Then the optimal solutions of the Phase I program (6.6) have a positive margin, and once the Phase I
gap of the predictor–corrector run is small enough, a test of the dual multiplier and of the
corrected primal point returns an exact certificate. The run reaches that gap within
$\lceil 2\sqrt{n+1}\,(\log(32/3) + (2d+2)\log n)\rceil$ iterations.

## Main results

* Theorem 6.6, `Ye.theorem_6_6`: the Phase I run returns an exact certificate within
  $O(\sqrt n \log n)$ iterations.
-/

open Matrix Set
open scoped Matrix

namespace Ye

variable {m n : Type*} [Fintype m] [Fintype n]

/-- The kernel witness obtained by subtracting the Phase I artificial coordinate. -/
def phaseOneKernelWitness (w : Option n → ℝ) : n → ℝ :=
  fun i ↦ w (some i) - w none

omit [Fintype m] in
/-- Subtracting the artificial coordinate from a feasible Phase I point
gives a point in the original kernel. -/
theorem phaseOneKernelWitness_mulVec (A : Matrix m n ℝ) {w : Option n → ℝ}
    (hw : w ∈ (homogeneousFeasibilityLP A).primalFeasible) :
    A *ᵥ phaseOneKernelWitness w = 0 := by
  have h := ((homogeneousFeasibilityLP_primalFeasible_iff A).1 hw).1
  have he : phaseOneKernelWitness w = (fun i ↦ w (some i)) - w none • (fun _ ↦ 1) := by
    funext i
    simp [phaseOneKernelWitness, Pi.smul_apply, smul_eq_mul]
  rw [he, mulVec_sub, mulVec_smul, h, sub_self]

omit [Fintype m] in
/-- The augmented feasible witness obtained by scaling the original kernel witness. -/
theorem normalizedPhaseOneWitness {A : Matrix m n ℝ} [Nonempty n]
    {u : n → ℝ} {α β : ℝ} (hu : A *ᵥ u = 0) (hα : 0 < α)
    (hlo : ∀ i, α ≤ u i) (hhi : ∀ i, u i ≤ β) :
    ∃ w ∈ (homogeneousFeasibilityLP A).primalFeasible,
      w none = 0 ∧ ∀ i, α / ((Fintype.card n : ℝ) * β) ≤ w (some i) := by
  let r := ∑ i, u i
  have hr : 0 < r := Finset.sum_pos (fun i _ ↦ hα.trans_le (hlo i)) Finset.univ_nonempty
  have hr' : r ≤ (Fintype.card n : ℝ) * β := by
    have h := Finset.sum_le_sum (s := (Finset.univ : Finset n)) (fun i _ ↦ hhi i)
    simpa only [r, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using h
  let w : Option n → ℝ := fun i ↦ i.elim 0 (r⁻¹ • u)
  have h0 : w none = 0 := rfl
  refine ⟨w, (homogeneousFeasibilityLP_primalFeasible_iff A).2 ⟨?_, ?_, ?_⟩, h0, ?_⟩
  · change A *ᵥ (r⁻¹ • u) = (0 : ℝ) • (A *ᵥ (fun _ ↦ 1))
    rw [mulVec_smul, hu, smul_zero, zero_smul]
  · change (∑ i, r⁻¹ * u i) = 1
    rw [← Finset.mul_sum]
    exact inv_mul_cancel₀ hr.ne'
  · intro i
    cases i with
    | none => exact le_rfl
    | some i => exact mul_nonneg (inv_nonneg.mpr hr.le) (hα.le.trans (hlo i))
  · intro i
    change α / ((Fintype.card n : ℝ) * β) ≤ r⁻¹ * u i
    rw [inv_mul_eq_div]
    exact (div_le_div_of_nonneg_left hα.le hr hr').trans
      (div_le_div_of_nonneg_right (hlo i) hr.le)

/-- A polynomially bounded positive range witness gives an explicit positive
lower bound on the Phase I optimum through a feasible dual certificate. -/
theorem normalizedPhaseOneDualWitness {A : Matrix m n ℝ} [Nonempty n]
    {v : m → ℝ} {α β : ℝ} (hα : 0 < α)
    (hlo : ∀ i, α ≤ (Aᵀ *ᵥ v) i) (hhi : ∀ i, (Aᵀ *ᵥ v) i ≤ β) :
    ∃ ys ∈ (homogeneousFeasibilityLP A).dualFeasible,
      α / ((Fintype.card n : ℝ) * β) ≤ (homogeneousFeasibilityLP A).dualObjective ys := by
  let r := ∑ i, (Aᵀ *ᵥ v) i
  have hr : 0 < r := Finset.sum_pos (fun i _ ↦ hα.trans_le (hlo i)) Finset.univ_nonempty
  have hr' : r ≤ (Fintype.card n : ℝ) * β := by
    have h := Finset.sum_le_sum (s := (Finset.univ : Finset n)) (fun i _ ↦ hhi i)
    simpa only [r, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using h
  let y : Option m → ℝ := fun i ↦ i.elim (α / r) ((-r⁻¹) • v)
  let s : Option n → ℝ := fun i ↦ i.elim 0 (fun j ↦ ((Aᵀ *ᵥ v) j - α) / r)
  refine ⟨(y, s), (homogeneousFeasibilityLP_dualFeasible_iff A).2 ⟨?_, ?_, ?_⟩, ?_⟩
  · intro j
    change ((Aᵀ *ᵥ v) j - α) / r = -(Aᵀ *ᵥ ((-r⁻¹) • v)) j - α / r
    rw [mulVec_smul]
    change ((Aᵀ *ᵥ v) j - α) / r = -(-r⁻¹ * (Aᵀ *ᵥ v) j) - α / r
    ring
  · change 0 = 1 + (A *ᵥ (fun _ ↦ 1)) ⬝ᵥ ((-r⁻¹) • v)
    rw [dotProduct_smul, dotProduct_comm (A *ᵥ (fun _ ↦ 1)) v,
      ← dotProduct_transpose_mulVec]
    have ht : (fun _ : n ↦ (1 : ℝ)) ⬝ᵥ (Aᵀ *ᵥ v) = r := by
      simp only [r, dotProduct, one_mul]
    rw [ht, smul_eq_mul, neg_mul, inv_mul_cancel₀ hr.ne', add_neg_cancel]
  · intro i
    cases i with
    | none => exact le_rfl
    | some i => exact div_nonneg (sub_nonneg.mpr (hlo i)) hr.le
  · rw [homogeneousFeasibilityLP_dualObjective]
    change α / ((Fintype.card n : ℝ) * β) ≤ α / r
    exact div_le_div_of_nonneg_left hα.le hr hr'

/-- When the primal kernel has a uniformly positive normalized point, a
centered Phase I state with small gap gives an exact strictly positive
kernel certificate by subtracting the artificial coordinate. -/
theorem phaseOneKernelWitness_pos_of_small_gap {A : Matrix m n ℝ}
    {q : PrimalDualPotentialState (homogeneousFeasibilityLP A)}
    (hq : q ∈ centralNeighborhoodTwo (homogeneousFeasibilityLP A) (1 / 4))
    {u : Option n → ℝ} (hu : u ∈ (homogeneousFeasibilityLP A).primalFeasible)
    (hu₀ : u none = 0) {a : ℝ} (ha : 0 < a) (hu₁ : ∀ i, a ≤ u (some i))
    (hgap : q.gap < (3 / 4 : ℝ) * a / Fintype.card (Option n)) :
    ∀ i, 0 < phaseOneKernelWitness q.x i := by
  let P := homogeneousFeasibilityLP A
  have hpr : P.primalObjective u = 0 := by rw [homogeneousFeasibilityLP_primalObjective, hu₀]
  have hprice : P.dualObjective q.ys ≤ 0 := by
    rw [← hpr]
    exact LinearProgram.weak_duality_theorem_1_11 hu q.dualInterior.1
  have hz : q.x none ≤ q.gap := by
    change q.x none ≤ P.primalObjective q.x - P.dualObjective q.ys
    rw [homogeneousFeasibilityLP_primalObjective]
    linarith only [hprice]
  have hdot : u ⬝ᵥ q.ys.2 ≤ q.gap := by
    rw [← LinearProgram.dualityGap_eq_dotProduct hu q.dualInterior.1]
    change P.primalObjective u - P.dualObjective q.ys ≤
      P.primalObjective q.x - P.dualObjective q.ys
    rw [hpr]
    have hz₀ : 0 ≤ P.primalObjective q.x := by
      rw [homogeneousFeasibilityLP_primalObjective]
      exact (q.primalInterior.2 none).le
    linarith only [hz₀]
  intro i
  have hterm : a * q.ys.2 (some i) ≤ q.gap := by
    refine (mul_le_mul_of_nonneg_right (hu₁ i) (q.dualInterior.2 (some i)).le).trans ?_
    refine (Finset.single_le_sum (f := fun j ↦ u j * q.ys.2 j)
      (fun j _ ↦ mul_nonneg (hu.2 j) (q.dualInterior.2 j).le)
      (Finset.mem_univ (some i))).trans hdot
  have hb := (centralNeighborhoodTwo_product_bounds hq (some i)).1
  rw [show pathFollowingMean q.x q.ys.2 = q.gap / Fintype.card (Option n) from
    by unfold pathFollowingMean; rw [← q.gap_eq_dotProduct]] at hb
  have hq' : a * ((1 - 1 / 4) * (q.gap / Fintype.card (Option n))) ≤ q.x (some i) * q.gap :=
    (mul_le_mul_of_nonneg_left hb ha.le).trans
      (by simpa only [mul_left_comm] using
        mul_le_mul_of_nonneg_left hterm (q.primalInterior.2 (some i)).le)
  have hr : (3 / 4 : ℝ) * a / Fintype.card (Option n) ≤ q.x (some i) := by
    apply le_of_mul_le_mul_right _ q.gap_pos
    convert hq' using 1
    ring
  change 0 < q.x (some i) - q.x none
  linarith only [hz, hgap, hr]

/-- The standard Phase I start on the radius-`1/4` predictor neighborhood. -/
noncomputable def phaseOneInitialState (A : Matrix m n ℝ) [Nonempty n] :
    PrimalDualPotentialState (homogeneousFeasibilityLP A) :=
  ⟨fun _ ↦ (Fintype.card n : ℝ)⁻¹, (fun i ↦ i.elim (-1) 0, fun _ ↦ 1),
    (homogeneousFeasibilityLP_standardStart A).1, (homogeneousFeasibilityLP_standardStart A).2⟩

/-- The standard Phase I starting gap is `1 + 1/n`. -/
theorem phaseOneInitialState_gap (A : Matrix m n ℝ) [Nonempty n] :
    (phaseOneInitialState A).gap = 1 + (Fintype.card n : ℝ)⁻¹ := by
  change (homogeneousFeasibilityLP A).primalObjective (phaseOneInitialState A).x -
    (homogeneousFeasibilityLP A).dualObjective (phaseOneInitialState A).ys = _
  rw [homogeneousFeasibilityLP_primalObjective, homogeneousFeasibilityLP_dualObjective]
  change (Fintype.card n : ℝ)⁻¹ - (-1) = _
  ring

/-- The primal and slack products at the standard Phase I start are constant. -/
theorem phaseOneInitialState_centered (A : Matrix m n ℝ) [Nonempty n] :
    phaseOneInitialState A ∈ centralNeighborhoodTwo (homogeneousFeasibilityLP A) (1 / 4) := by
  let q := phaseOneInitialState A
  let t := (Fintype.card n : ℝ)⁻¹
  have hμ : pathFollowingMean q.x q.ys.2 = t := by
    change (∑ _i : Option n, t * 1) / (Fintype.card (Option n) : ℝ) = t
    simp only [mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_div_cancel_left₀ _ (by positivity)
  have hres : pathFollowingResidual q.x q.ys.2 = 0 := by
    funext i
    change t * 1 - pathFollowingMean q.x q.ys.2 = 0
    rw [hμ, mul_one, sub_self]
  change ‖WithLp.toLp 2 (pathFollowingResidual q.x q.ys.2)‖ ≤
    (1 / 4 : ℝ) * pathFollowingMean q.x q.ys.2
  rw [hres, WithLp.toLp_zero, norm_zero, hμ]
  dsimp [t]
  positivity

/-- The two forms of an exact certificate for a homogeneous feasibility instance. -/
def IsPhaseOneDecision (A : Matrix m n ℝ) : (n → ℝ) ⊕ (m → ℝ) → Prop
  | Sum.inl x => A *ᵥ x = 0 ∧ ∀ i, 0 < x i
  | Sum.inr y => ∀ i, 0 < (Aᵀ *ᵥ y) i

/-- Test the positive Phase I dual multiplier and the positive corrected
primal vector, returning the corresponding exact certificate when available. -/
noncomputable def phaseOneDecision {A : Matrix m n ℝ}
    (q : PrimalDualPotentialState (homogeneousFeasibilityLP A)) : Option ((n → ℝ) ⊕ (m → ℝ)) := by
  classical
  exact if 0 < q.ys.1 none then some (Sum.inr (fun i ↦ -q.ys.1 (some i))) else
    if ∀ i, 0 < phaseOneKernelWitness q.x i then some (Sum.inl (phaseOneKernelWitness q.x))
    else none

/-- Every result returned by the Phase I test is a correct exact certificate. -/
theorem phaseOneDecision_sound {A : Matrix m n ℝ}
    {q : PrimalDualPotentialState (homogeneousFeasibilityLP A)}
    {out : (n → ℝ) ⊕ (m → ℝ)}
    (h : phaseOneDecision q = some out) : IsPhaseOneDecision A out := by
  classical
  unfold phaseOneDecision at h
  split_ifs at h with hd hp
  · obtain rfl := Option.some.inj h
    exact homogeneousFeasibilityLP_positiveDual_certificate A q.dualInterior.1 hd
  · obtain rfl := Option.some.inj h
    exact ⟨phaseOneKernelWitness_mulVec A q.primalInterior.1, hp⟩

/-- Small enough Phase I gap guarantees a certificate when either
the kernel or the transposed range contains a quantitatively positive witness. -/
theorem phaseOneDecision_success {A : Matrix m n ℝ} [Nonempty n]
    {q : PrimalDualPotentialState (homogeneousFeasibilityLP A)}
    (hq : q ∈ centralNeighborhoodTwo (homogeneousFeasibilityLP A) (1 / 4))
    {α β : ℝ} (hα : 0 < α)
    (hw : (∃ x : n → ℝ, A *ᵥ x = 0 ∧ (∀ i, α ≤ x i) ∧ (∀ i, x i ≤ β)) ∨
      (∃ y : m → ℝ, (∀ i, α ≤ (Aᵀ *ᵥ y) i) ∧ (∀ i, (Aᵀ *ᵥ y) i ≤ β)))
    (hg : q.gap ≤ (3 / 8 : ℝ) * (α / ((Fintype.card n : ℝ) * β)) /
      (Fintype.card (Option n) : ℝ)) :
    ∃ out, phaseOneDecision q = some out ∧ IsPhaseOneDecision A out := by
  classical
  let a := α / ((Fintype.card n : ℝ) * β)
  rcases hw with ⟨x, hx, hlo, hhi⟩ | ⟨y, hlo, hhi⟩
  · have hβ : 0 < β := (hα.trans_le (hlo (Classical.arbitrary n))).trans_le (hhi _)
    have ha : 0 < a := div_pos hα (by positivity)
    obtain ⟨u, hu, hu₀, hu₁⟩ := normalizedPhaseOneWitness hx hα hlo hhi
    have hsmall : q.gap < (3 / 4 : ℝ) * a / Fintype.card (Option n) :=
      hg.trans_lt (div_lt_div_of_pos_right (by linarith only [ha]) (by positivity))
    have hp := phaseOneKernelWitness_pos_of_small_gap hq hu hu₀ ha hu₁ hsmall
    have hP : (homogeneousFeasibilityLP A).primalObjective u = 0 := by
      rw [homogeneousFeasibilityLP_primalObjective, hu₀]
    have hd := LinearProgram.weak_duality_theorem_1_11 hu q.dualInterior.1
    rw [hP, homogeneousFeasibilityLP_dualObjective] at hd
    refine ⟨Sum.inl (phaseOneKernelWitness q.x), ?_, phaseOneKernelWitness_mulVec A
      q.primalInterior.1, hp⟩
    simp [phaseOneDecision, not_lt.mpr hd, hp]
  · have hβ : 0 < β := (hα.trans_le (hlo (Classical.arbitrary n))).trans_le (hhi _)
    have ha : 0 < a := div_pos hα (by positivity)
    obtain ⟨ys, hys, ha'⟩ := normalizedPhaseOneDualWitness hα hlo hhi
    have hlow := ha'.trans (LinearProgram.weak_duality_theorem_1_11 q.primalInterior.1 hys)
    have hsmall : q.gap < a := hg.trans_lt (by
      apply (div_lt_iff₀ (by positivity)).2
      have hn : (1 : ℝ) ≤ Fintype.card (Option n) := by
        simp [Fintype.card_option]
      nlinarith only [ha, mul_le_mul_of_nonneg_left hn ha.le])
    have hd : 0 < q.ys.1 none := by
      rw [← homogeneousFeasibilityLP_dualObjective A q.ys]
      change (homogeneousFeasibilityLP A).primalObjective q.x -
        (homogeneousFeasibilityLP A).dualObjective q.ys < a at hsmall
      linarith only [hlow, hsmall]
    refine ⟨Sum.inr (fun i ↦ -q.ys.1 (some i)), ?_, ?_⟩
    · simp [phaseOneDecision, hd]
    · exact homogeneousFeasibilityLP_positiveDual_certificate A q.dualInterior.1 hd

/-- The Phase I tolerance for witnesses with components between `n⁻ᵈ`
and `nᵈ`. -/
noncomputable def phaseOneDecisionTolerance (n d : ℕ) : ℝ :=
  (3 / 8 : ℝ) * (((n : ℝ) ^ d)⁻¹ / ((n : ℝ) * (n : ℝ) ^ d)) / (n + 1)

/-- For $n \ge 1$ the Phase I tolerance `Ye.phaseOneDecisionTolerance n d` is positive. -/
theorem phaseOneDecisionTolerance_pos {n : ℕ} (hn : 0 < n) (d : ℕ) :
    0 < phaseOneDecisionTolerance n d := by
  unfold phaseOneDecisionTolerance
  have hN : 0 < (n : ℝ) := by exact_mod_cast hn
  positivity

variable [DecidableEq m] [DecidableEq n]

/-- The actual radius-`1/4` predictor–corrector run for the standard Phase I program. -/
noncomputable def phaseOnePredictorRun (A : Matrix m n ℝ) [Nonempty n]
    (hA : LinearIndependent ℝ A) (d : ℕ) :
    ℕ → PrimalDualPotentialState (homogeneousFeasibilityLP A) :=
  predictorCorrectorRun (homogeneousFeasibilityLP A)
    (homogeneousFeasibilityLP_linearIndependent A hA)
    (phaseOneDecisionTolerance_pos (Fintype.card_pos (α := n)) d)
    (phaseOneInitialState A) (phaseOneInitialState_centered A)

/-- **Theorem 6.6.** A polynomially bounded strictly positive kernel or
transposed-range witness guarantees that the standard Phase I run returns
an exact certificate within the explicit `O(√n log n)` iteration bound. -/
theorem theorem_6_6 (A : Matrix m n ℝ) [Nonempty n] (hA : LinearIndependent ℝ A) (d : ℕ)
    (hw : let n₀ : ℝ := Fintype.card n
      (∃ x : n → ℝ, A *ᵥ x = 0 ∧ ∀ i, (n₀ ^ d)⁻¹ ≤ x i ∧ x i ≤ n₀ ^ d) ∨
      (∃ y : m → ℝ, ∀ i, (n₀ ^ d)⁻¹ ≤ (Aᵀ *ᵥ y) i ∧ (Aᵀ *ᵥ y) i ≤ n₀ ^ d)) :
    let n₀ : ℝ := Fintype.card n
    ∃ k ≤ ⌈2 * Real.sqrt (n₀ + 1) * (Real.log (32 / 3) + (2 * d + 2) * Real.log n₀)⌉₊,
      ∃ out, phaseOneDecision (phaseOnePredictorRun A hA d k) = some out ∧
        IsPhaseOneDecision A out := by
  let N : ℝ := Fintype.card n
  let D : ℝ := Fintype.card (Option n)
  let q₀ := phaseOneInitialState A
  let P := homogeneousFeasibilityLP A
  let ε := phaseOneDecisionTolerance (Fintype.card n) d
  let hP := homogeneousFeasibilityLP_linearIndependent A hA
  have hN : 0 < N := by
    dsimp only [N]
    exact_mod_cast Fintype.card_pos
  have hN₁ : 1 ≤ N := by
    dsimp only [N]
    exact_mod_cast Fintype.card_pos
  have hD : D = N + 1 := by simp [D, N, Nat.cast_add]
  have hD₀ : 0 < D := by rw [hD]; positivity
  have hβ : 0 < N ^ d := pow_pos hN d
  have hε : 0 < ε := phaseOneDecisionTolerance_pos (Fintype.card_pos (α := n)) d
  have hq₀ : q₀ ∈ centralNeighborhoodTwo P (1 / 4) := phaseOneInitialState_centered A
  have hε' : ε = (3 / 8 : ℝ) * ((N ^ d)⁻¹ / (N * N ^ d)) / D := by
    rw [hD]
    rfl
  obtain ⟨k, hk, hg⟩ := theorem_4_18 P hP hε q₀ hq₀
  have hg' : (phaseOnePredictorRun A hA d k).gap ≤
      (3 / 8 : ℝ) * ((N ^ d)⁻¹ / (N * N ^ d)) / D :=
    hg.trans (le_of_eq hε')
  have hq : phaseOnePredictorRun A hA d k ∈ centralNeighborhoodTwo P (1 / 4) :=
    lemma_4_16 P hP hε q₀ hq₀ k
  have hw' : (∃ x : n → ℝ, A *ᵥ x = 0 ∧ (∀ i, (N ^ d)⁻¹ ≤ x i) ∧
      (∀ i, x i ≤ N ^ d)) ∨ (∃ y : m → ℝ, (∀ i, (N ^ d)⁻¹ ≤ (Aᵀ *ᵥ y) i) ∧
      (∀ i, (Aᵀ *ᵥ y) i ≤ N ^ d)) := by
    rcases hw with ⟨x, hx, hh⟩ | ⟨y, hh⟩
    · exact Or.inl ⟨x, hx, fun i ↦ (hh i).1, fun i ↦ (hh i).2⟩
    · exact Or.inr ⟨y, fun i ↦ (hh i).1, fun i ↦ (hh i).2⟩
  refine ⟨k, hk.trans ?_, phaseOneDecision_success hq (inv_pos.mpr hβ) hw' hg'⟩
  have htotal : (1 + N⁻¹) * D ≤ 4 * N := by
    have hstart : 1 + N⁻¹ ≤ 2 := by
      have h := inv_le_one_of_one_le₀ hN₁
      linarith only [h]
    have hdim : D ≤ 2 * N := by rw [hD]; linarith only [hN₁]
    calc
      _ ≤ 2 * (2 * N) := mul_le_mul hstart hdim hD₀.le (by norm_num)
      _ = _ := by ring
  have hp : N ^ (2 * d + 2) = (N ^ d) * (N ^ d) * N ^ 2 := by
    rw [show 2 * d + 2 = d + d + 2 by omega, pow_add N (d + d) 2, pow_add N d d]
  have hratio : q₀.gap / ε ≤ (32 / 3 : ℝ) * N ^ (2 * d + 2) := by
    have hge : q₀.gap = 1 + N⁻¹ := phaseOneInitialState_gap A
    rw [hge, hε', hp]
    calc
      _ = (8 / 3 : ℝ) * ((1 + N⁻¹) * D) * (N * (N ^ d) ^ 2) := by
        field_simp [hN.ne', hD₀.ne', hβ.ne']
      _ ≤ (8 / 3 : ℝ) * (4 * N) * (N * (N ^ d) ^ 2) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left htotal (by norm_num)) (by positivity)
      _ = _ := by ring
  have hlog := Real.log_le_log (div_pos q₀.gap_pos hε) hratio
  rw [Real.log_mul (by norm_num) (pow_pos hN _).ne', Real.log_pow] at hlog
  push_cast at hlog
  rw [← hD]
  exact Nat.ceil_mono (mul_le_mul_of_nonneg_left hlog (by positivity))

end Ye
