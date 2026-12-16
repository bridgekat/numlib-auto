/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter09.Section04.MultiplierSearch
import NumlibSurface.Texts.Ye.Chapter09.Section04.ShiftedSolves

/-!
# Ye, Section 9.4.3: Selecting a sufficient shifted ball step

The largest-norm shifted basis solve provides the direction for the
near-threshold correction. The proof uses an eigenvector to bound the
maximum, while the selection itself compares solution norms.
-/

open Subproblem
open scoped RealInnerProductSpace

namespace Ye

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **§9.4.3**, case (B.2), of [ye1997interior]. Among the shifted
coordinate solves, a largest-norm solve is large enough for the
boundary correction. The direction can be selected by comparing norms. -/
theorem indefiniteQp_exists_maxNormShiftedSolve {r : Type*} [Fintype r] [Nonempty r]
    (B : OrthonormalBasis r ℝ E) (H : E →L[ℝ] E) (hH : (H : E →ₗ[ℝ] E).IsSymmetric)
    {μ pole : ℝ} {q : E} (hq : ‖q‖ = 1) (heig : H q = -pole • q)
    (hgap : 0 ≤ μ - pole) (y : r → E)
    (hsolve : ∀ i, (H + μ • (1 : E →L[ℝ] E)) (y i) = B i) :
    ∃ i, (∀ j, ‖y j‖ ≤ ‖y i‖) ∧
      1 ≤ Real.sqrt (Fintype.card r : ℝ) * (μ - pole) * ‖y i‖ := by
  classical
  obtain ⟨j, hj⟩ := indefiniteQp_exists_basisComponent B hq
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun i ↦ ‖y i‖) Finset.univ_nonempty
  have hmax j : ‖y j‖ ≤ ‖y i‖ := hi j (Finset.mem_univ _)
  have hS : 0 < Real.sqrt (Fintype.card r : ℝ) := by positivity
  have h := indefiniteQpShiftedSolve_norm_lower H hH hgap hS hq heig (hsolve j) hj
  exact ⟨i, hmax, h.trans (mul_le_mul_of_nonneg_left (hmax j) (mul_nonneg hS.le hgap))⟩

variable [FiniteDimensional ℝ E] [Nontrivial E]

/-- **§9.4.3**, cases (B.1) and (B.2), of [ye1997interior]. A sufficiently
accurate right shift supplies either the direct resolvent trial or
a boundary correction using a largest-norm shifted basis solve. One
of these candidates meets the relative model-error allowance. -/
theorem indefiniteQp_exists_shiftedDescentCandidate
    {r : Type*} [Fintype r] [Nonempty r] (B : OrthonormalBasis r ℝ E)
    (g : E) (H : E →L[ℝ] E) (hH : (H : E →ₗ[ℝ] E).IsSymmetric)
    {μ μstar α η : ℝ} {w : E} (hαpos : 0 < α) (hw : ‖w‖ = α)
    (hmul : IsTrustRegionMultiplier g H α w μstar)
    (hμ : indefiniteQpShiftAccepts g H hH α μ) (hclose : μ - μstar ≤ η) (hη : 0 < η)
    (hwell : η ≤ μstar / 72)
    (hnear : η * (1 + 12 * Real.sqrt (Fintype.card r : ℝ)) ≤ μstar / 6) :
    let v := step g H μ
    let y := fun i ↦ step (-(B i)) H μ
    ∃ z : E, ‖z‖ ≤ α ∧ quadModel g H z - quadModel g H w ≤ α ^ 2 * μstar / 6 ∧
      (z = v ∨ ∃ (i : r) (τ : ℝ), (∀ j, ‖y j‖ ≤ ‖y i‖) ∧ z = v + τ • y i ∧ ‖z‖ = α) := by
  dsimp only
  let pole := -leftmost hH
  let v := step g H μ
  let y := fun i ↦ step (-(B i)) H μ
  let S := Real.sqrt (Fintype.card r : ℝ)
  have hα : 0 ≤ α := hw ▸ norm_nonneg w
  have hμpos : pole < μ := hμ.1
  have hv : ‖v‖ ≤ α := hμ.2
  have hsolve : (H + μ • (1 : E →L[ℝ] E)) v = -g := (step_spec (hH := hH) hμpos).1
  have hsolvey (i : r) : (H + μ • (1 : E →L[ℝ] E)) (y i) = B i := by
    simpa only [y, neg_neg] using (step_spec (hH := hH) (g := -(B i)) hμpos).1
  have hright : 0 ≤ μ - μstar :=
    sub_nonneg.mpr ((indefiniteQpShiftAccepts_iff g H hH hαpos hw hmul).mp hμ).2
  by_cases hsep : pole + 5 * η ≤ μstar
  · have hcoer (u : E) : (μ - μstar + 5 * η) * ‖u‖ ^ 2 ≤
        ⟪u, (H + μ • (1 : E →L[ℝ] E)) u⟫ := by
      rw [real_inner_comm]
      exact (mul_le_mul_of_nonneg_right (by dsimp [pole] at hsep; linarith only [hsep])
        (sq_nonneg ‖u‖)).trans (add_leftmost_mul_norm_sq_le (hH := hH) μ u)
    have herror := (indefiniteQpShiftedSolve_modelError g H hH hmul.nonneg hright hclose hη hα
      hv hw hsolve hmul.shifted hcoer).2
    refine ⟨v, hv, herror.trans ?_, Or.inl rfl⟩
    nlinarith only [mul_nonneg (sub_nonneg.mpr hwell) (sq_nonneg α)]
  · have hgap : 0 ≤ μ - pole := sub_nonneg.mpr hμpos.le
    have hgap' : μ - pole ≤ 6 * η := by linarith only [hclose, le_of_not_ge hsep]
    obtain ⟨j, hj⟩ := exists_eigenvalues_eq_leftmost (hH := hH)
    let q := hH.eigenvectorBasis rfl j
    have hq : ‖q‖ = 1 := (hH.eigenvectorBasis rfl).norm_eq_one j
    have heig : H q = -pole • q := by
      change H (hH.eigenvectorBasis rfl j) = -(-leftmost hH) • (hH.eigenvectorBasis rfl j)
      rw [apply_eigenvectorBasis' (hH := hH), hj, neg_neg]
    obtain ⟨i, hmax, hy⟩ := indefiniteQp_exists_maxNormShiftedSolve B H hH hq heig hgap y hsolvey
    have hS : 0 < S := by dsimp [S]; positivity
    obtain ⟨τ, hτ, _, herror⟩ := indefiniteQpCorrectedShiftedSolve_modelError_of_norm g H hH
      hright hclose hα hv hw hsolve hmul.shifted (hsolvey i) hgap hgap' hS (B.norm_eq_one i) hy
    refine ⟨v + τ • y i, hτ.le, herror.trans ?_, Or.inr ⟨i, τ, hmax, rfl, hτ⟩⟩
    nlinarith only [mul_nonneg (sub_nonneg.mpr hnear) (sq_nonneg α)]

end Ye
