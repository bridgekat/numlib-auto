/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Numlib.Analysis.Matrix.PositiveConeInterior
import NumlibSurface.Texts.Ye.Chapter02.Section04.SemidefiniteGapSublevel
import NumlibSurface.Texts.Ye.Chapter02.Section05

/-!
# Ye, Section 2.5: Existence of the semidefinite central point

The determinant times an exponential linear factor attains a positive
maximum on the dual feasible set. Stationarity along the dual multipliers
produces the primal matrix in the central equations of [ye1997interior].
-/

open Matrix Set Filter Topology
open scoped Matrix Matrix.Norms.Elementwise

namespace Ye

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] [Nonempty n]

omit [DecidableEq n] [Nonempty n] in
private theorem continuous_matrixInner_const_right (X : Matrix n n ℝ) :
    Continuous (fun S : Matrix n n ℝ ↦ matrixInner S X) := by
  unfold matrixInner Matrix.trace Matrix.diag
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  fun_prop

omit [DecidableEq n] [Nonempty n] in
private theorem matrixInner_posSemidef_trace {S : Matrix n n ℝ} (hS : S.PosSemidef)
    (X : Matrix n n ℝ) : matrixInner S X = (X * S).trace := by
  rw [matrixInner, hS.1.isSymm.eq, trace_mul_comm]

private theorem exists_dualBarrierMax {P : SemidefiniteProgram m n}
    (hA : LinearIndependent ℝ P.A) {X₀ : Matrix n n ℝ} (hX₀ : X₀ ∈ P.primalInterior)
    (hd : P.dualInterior.Nonempty) {μ : ℝ} (hμ : 0 < μ) :
    ∃ ys ∈ P.dualInterior, IsMaxOn
      (fun w : (m → ℝ) × Matrix n n ℝ ↦ w.2.det * Real.exp (-(matrixInner w.2 X₀) / μ))
      P.dualFeasible ys := by
  let N : ℝ := Fintype.card n
  let T := Fintype.card n
  let L : (m → ℝ) →ₗ[ℝ] Matrix n n ℝ := Fintype.linearCombination ℝ P.A
  let f : (m → ℝ) × Matrix n n ℝ → ℝ := fun ys ↦
    ys.2.det * Real.exp (-(matrixInner ys.2 X₀) / μ)
  let g : (m → ℝ) × Matrix n n ℝ → ℝ := fun ys ↦ matrixInner ys.2 X₀
  let A := (N ^ T * X₀.det)⁻¹
  obtain ⟨ys₀, hys₀⟩ := hd
  have hf₀ : 0 < f ys₀ := mul_pos hys₀.1.det_pos (Real.exp_pos _)
  have hN : 0 < N := by positivity
  have hXdet : 0 < X₀.det := hX₀.1.det_pos
  have hA₀ : 0 < A := by positivity
  have hg : Continuous g := (continuous_matrixInner_const_right X₀).comp continuous_snd
  have hf : Continuous f := by
    exact (continuous_snd.matrix_det).mul
      (Real.continuous_exp.comp (hg.neg.div_const μ))
  have hdom (ys : (m → ℝ) × Matrix n n ℝ) (hys : ys ∈ P.dualFeasible) :
      f ys ≤ A * (g ys) ^ T * Real.exp (-(g ys) / μ) := by
    have hgnn : 0 ≤ g ys := by
      change 0 ≤ matrixInner ys.2 X₀
      rw [matrixInner_posSemidef_trace hys.1]
      exact hX₀.1.posSemidef.trace_mul_nonneg hys.1
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    by_cases hdet : ys.2.det = 0
    · rw [hdet]
      positivity
    have hdef : ys.2.PosDef := hys.1.posDef_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet))
    have hSdet := hdef.det_pos
    have hgp : 0 < g ys := by
      change 0 < matrixInner ys.2 X₀
      rw [matrixInner_posSemidef_trace hys.1]
      exact hX₀.1.posSemidef.trace_mul_pos_of_posDef hX₀.1.isUnit.ne_zero hdef
    have hpot := pspPrimalDualPotential_ge hX₀.1 hdef 0
    unfold pspPrimalDualPotential at hpot
    rw [← matrixInner_posSemidef_trace hys.1] at hpot
    change N * Real.log N + 0 * Real.log (g ys) ≤
      (N + 0) * Real.log (g ys) - Real.log (X₀.det * ys.2.det) at hpot
    have hlg : Real.log (X₀.det * ys.2.det) ≤ Real.log ((g ys / N) ^ T) := by
      rw [Real.log_pow, Real.log_div hgp.ne' hN.ne']
      change Real.log (X₀.det * ys.2.det) ≤ N * (Real.log (g ys) - Real.log N)
      linarith only [hpot]
    have hmin := (Real.log_le_log_iff (mul_pos hXdet hSdet)
      (pow_pos (div_pos hgp hN) _)).mp hlg
    rw [show A * g ys ^ T = g ys ^ T / (N ^ T * X₀.det) by unfold A; ring]
    apply (le_div_iff₀ (mul_pos (pow_pos hN _) hXdet)).mpr
    rw [div_pow] at hmin
    have hh := (le_div_iff₀ (pow_pos hN _)).mp hmin
    convert hh using 1
    ring
  let base : ℝ → ℝ := fun t ↦ A * t ^ T * Real.exp (-t / μ)
  have hlim : Tendsto base atTop (𝓝 0) := by
    have h := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (T : ℝ) (1 / μ) (by positivity)
    have h' := h.const_mul A
    convert h' using 1
    · funext t
      unfold base
      rw [Real.rpow_natCast, show -t / μ = -(1 / μ) * t by ring, mul_assoc]
    · simp
  obtain ⟨B, hB⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds hf₀))
  let D := max B (g ys₀)
  let K : Set ((m → ℝ) × Matrix n n ℝ) := {ys | ys ∈ P.dualFeasible ∧ g ys ≤ D}
  have hKclosed : IsClosed K := by
    have hdclosed : IsClosed P.dualFeasible := by
      have hlin : Continuous (fun ys : (m → ℝ) × Matrix n n ℝ ↦ L ys.1 + ys.2) :=
        (L.continuous_of_finiteDimensional.comp continuous_fst).add continuous_snd
      exact (Matrix.posSemidef_is_closed.preimage continuous_snd).inter
        (isClosed_eq hlin continuous_const)
    exact hdclosed.inter (isClosed_le hg continuous_const)
  have hKbounded : Bornology.IsBounded K := by
    have hsubset : K ⊆ Prod.snd '' {p : Matrix n n ℝ × ((m → ℝ) × Matrix n n ℝ) |
        p.1 ∈ P.primalFeasible ∧ p.2 ∈ P.dualFeasible ∧ (p.1 * p.2.2).trace ≤ D} := by
      intro ys hys
      refine ⟨(X₀, ys), ⟨⟨hX₀.1.posSemidef, hX₀.2⟩, hys.1, ?_⟩, rfl⟩
      have he : g ys = (X₀ * ys.2).trace := matrixInner_posSemidef_trace hys.1.1 _
      exact he ▸ hys.2
    exact (LipschitzWith.prod_snd.isBounded_image
      (isBounded_pspGapSublevel hA ⟨X₀, hX₀⟩ ⟨ys₀, hys₀⟩ D)).subset hsubset
  have hys₀K : ys₀ ∈ K := ⟨⟨hys₀.1.posSemidef, hys₀.2⟩, le_max_right _ _⟩
  have hKcompact := Metric.isCompact_of_isClosed_isBounded hKclosed hKbounded
  obtain ⟨ys, hys, hmax⟩ := hKcompact.exists_isMaxOn ⟨ys₀, hys₀K⟩ hf.continuousOn
  have hfpos : 0 < f ys := hf₀.trans_le (hmax hys₀K)
  have hsdet : 0 < ys.2.det := pos_of_mul_pos_left hfpos (Real.exp_pos _).le
  have hS : ys.2.PosDef := hys.1.1.posDef_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hsdet.ne'))
  refine ⟨ys, ⟨hS, hys.1.2⟩, ?_⟩
  apply isMaxOn_iff.mpr
  intro z hz
  by_cases hzd : g z ≤ D
  · exact hmax ⟨hz, hzd⟩
  · have hb : B ≤ g z := (le_max_left _ _).trans (le_of_not_ge hzd)
    exact ((hdom z hz).trans_lt (hB _ hb)).le.trans (hmax hys₀K)

omit [Nonempty n] in
/-- The determinant derivative on an affine matrix line through an invertible matrix. -/
theorem hasDerivAt_det_smul_add {S E : Matrix n n ℝ} (hS : IsUnit S) :
    HasDerivAt (fun t : ℝ ↦ (S + t • E).det) (S.det * (S⁻¹ * E).trace) 0 := by
  let V := S⁻¹ * E
  let q := (1 + (Polynomial.X : Polynomial ℝ) • V.map Polynomial.C).det
  have hq := q.hasDerivAt 0
  have hq' : q.derivative.eval 0 = V.trace := Matrix.derivative_det_one_add_X_smul V
  rw [hq'] at hq
  have heq (t : ℝ) : q.eval t = (1 + t • V).det := by
    change (Polynomial.evalRingHom t) (1 + (Polynomial.X : Polynomial ℝ) •
      V.map Polynomial.C).det = _
    rw [RingHom.map_det]
    congr 1
    ext i j
    change Polynomial.eval t ((1 : Matrix n n (Polynomial ℝ)) i j +
      Polynomial.X * Polynomial.C (V i j)) = (1 : Matrix n n ℝ) i j + t * V i j
    rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  have hSdet := (Matrix.isUnit_iff_isUnit_det _).mp hS
  have hfactor (t : ℝ) : S + t • E = S * (1 + t • V) := by
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, show V = S⁻¹ * E from rfl,
      ← Matrix.mul_assoc, Matrix.mul_nonsing_inv S hSdet, Matrix.one_mul]
  have he : (fun t : ℝ ↦ (S + t • E).det) = fun t ↦ S.det * q.eval t := by
    funext t
    rw [hfactor t, Matrix.det_mul, heq]
  rw [he]
  exact hq.const_mul _

/-- **Corollary 2.20** of [ye1997interior], existence. A semidefinite
program with independent equality constraints and strict primal and dual
feasibility has a central point at every positive parameter. -/
theorem exists_isPSPCentralPoint {P : SemidefiniteProgram m n}
    (hA : LinearIndependent ℝ P.A) (hp : P.primalInterior.Nonempty)
    (hd : P.dualInterior.Nonempty) {μ : ℝ} (hμ : 0 < μ) :
    ∃ X ys, IsPSPCentralPoint P μ X ys := by
  classical
  obtain ⟨X₀, hX₀⟩ := hp
  obtain ⟨ys, hys, hmax⟩ := exists_dualBarrierMax hA hX₀ hd hμ
  let S := ys.2
  let X := μ • S⁻¹
  have hS : S.PosDef := hys.1
  have hX : X.PosDef := hS.inv.smul hμ
  have hXS : X * S = μ • 1 := by
    rw [show X = μ • S⁻¹ from rfl, Matrix.smul_mul,
      Matrix.nonsing_inv_mul S ((Matrix.isUnit_iff_isUnit_det S).mp hS.isUnit)]
  refine ⟨X, ys, ⟨hX, ?_⟩, hys, hμ, hXS⟩
  intro i
  let E := -P.A i
  let Y (t : ℝ) := S + t • E
  let w (t : ℝ) := (ys.1 + t • Pi.single i (1 : ℝ), Y t)
  let G := {Z : Matrix n n ℝ | Z.PosSemidef}
  have hE : E.IsHermitian := (Matrix.isHermitian_iff_isSymm.mpr (P.symm_A i)).neg
  obtain ⟨r, hr, hrY⟩ := hS.exists_pos_smul_add_posDef hE
  have hspan (t : ℝ) : Y t ∈ affineSpan ℝ G := by
    have he : Y t = AffineMap.lineMap S (Y r) (t / r) := by
      rw [AffineMap.lineMap_apply_module']
      dsimp only [Y]
      rw [add_sub_cancel_left, smul_smul, div_mul_cancel₀ _ hr.ne']
      exact add_comm _ _
    rw [he]
    exact AffineMap.lineMap_mem _ (subset_affineSpan ℝ G hS.posSemidef)
      (subset_affineSpan ℝ G hrY.posSemidef)
  obtain ⟨_, ε, hε, hball⟩ :=
    ConvexAnalysis.mem_intrinsicInterior_iff.mp hS.mem_intrinsicInterior_posSemidef
  have hY : Continuous Y := by unfold Y; fun_prop
  have hnear : ∀ᶠ t in 𝓝 (0 : ℝ), w t ∈ P.dualFeasible := by
    have hball0 : Y 0 ∈ Metric.ball S ε := by simpa [Y] using Metric.mem_ball_self (x := S) hε
    filter_upwards [hY.continuousAt.eventually (Metric.isOpen_ball.mem_nhds hball0)] with t ht
    refine ⟨hball (Y t) (hspan t) ht, ?_⟩
    let L : (m → ℝ) →ₗ[ℝ] Matrix n n ℝ := Fintype.linearCombination ℝ P.A
    have hL : L ys.1 + S = P.C := hys.2
    change L (ys.1 + t • Pi.single i 1) + (S + t • E) = P.C
    rw [map_add, map_smul, show L (Pi.single i 1) = P.A i by
      simp [L, Fintype.linearCombination_apply_single], ← hL]
    dsimp only [E]
    module
  let g (t : ℝ) := (Y t).det * Real.exp (-(matrixInner (Y t) X₀) / μ)
  have hlocal : IsLocalMax g 0 := by
    change ∀ᶠ t in 𝓝 (0 : ℝ), g t ≤ g 0
    filter_upwards [hnear] with t ht
    have h := isMaxOn_iff.mp hmax (w t) ht
    simpa only [g, w, Y, zero_smul, add_zero] using h
  have hlin (t : ℝ) : matrixInner (Y t) X₀ = matrixInner S X₀ - t * P.b i := by
    unfold Y E matrixInner
    rw [transpose_add, transpose_smul, Matrix.add_mul, Matrix.smul_mul,
      trace_add, trace_smul, smul_eq_mul, transpose_neg, Matrix.neg_mul, trace_neg]
    change matrixInner S X₀ + t * -(matrixInner (P.A i) X₀) =
      matrixInner S X₀ - t * P.b i
    rw [hX₀.2 i]
    ring
  have hdexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-(matrixInner (Y t) X₀) / μ))
      (Real.exp (-(matrixInner S X₀) / μ) * (P.b i / μ)) 0 := by
    simp only [hlin]
    have h := (((hasDerivAt_const (0 : ℝ) (matrixInner S X₀)).sub
      ((hasDerivAt_id 0).mul_const (P.b i))).neg.div_const μ).exp
    change HasDerivAt (fun t : ℝ ↦ Real.exp (-(matrixInner S X₀ - t * P.b i) / μ))
      (Real.exp (-(matrixInner S X₀ - 0 * P.b i) / μ) * (-(0 - 1 * P.b i) / μ)) 0 at h
    simpa only [zero_mul, sub_zero, zero_sub, neg_neg, one_mul] using h
  have hdet := hasDerivAt_det_smul_add (E := E) hS.isUnit
  have hg := hdet.mul hdexp
  change HasDerivAt g ((S.det * (S⁻¹ * E).trace) *
    Real.exp (-(matrixInner (Y 0) X₀) / μ) +
    (Y 0).det * (Real.exp (-(matrixInner S X₀) / μ) * (P.b i / μ))) 0 at hg
  simp only [Y, zero_smul, add_zero] at hg
  have hzero := hlocal.hasDerivAt_eq_zero hg
  have hcoef : S.det * Real.exp (-(matrixInner S X₀) / μ) ≠ 0 :=
    mul_ne_zero hS.det_pos.ne' (Real.exp_ne_zero _)
  have hstat : (S⁻¹ * E).trace + P.b i / μ = 0 := by
    apply (mul_eq_zero.mp _).resolve_left hcoef
    linear_combination hzero
  change matrixInner (P.A i) (μ • S⁻¹) = P.b i
  unfold matrixInner
  rw [P.symm_A i |>.eq, Matrix.mul_smul, trace_smul, smul_eq_mul]
  rw [show E = -P.A i from rfl, Matrix.mul_neg, trace_neg, trace_mul_comm] at hstat
  field_simp [hμ.ne'] at hstat
  linarith only [hstat]

end Ye
