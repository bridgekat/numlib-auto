/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Numlib.Analysis.Calculus.PiecewiseAffine.InverseGraph
import Numlib.Analysis.InnerProductSpace.Projection.Polyhedral
import Numlib.Analysis.Variational.Inequality.AffineResidual
import Numlib.Analysis.Variational.Inequality.Sensitivity.NaturalErrorBound

/-!
# Polyhedral VI semistability and error bounds
-/

open ConvexAnalysis Metric Set
open scoped Pointwise

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {K : Set E} (A : E →ₗ[ℝ] E) (q : E)

/-- The affine normal map of a nonempty polyhedron has a polyhedral inverse graph. -/
theorem ConvexAnalysis.Polyhedral.isPolyhedralMultifunction_normalMap_preimage_singleton
    (hK : Polyhedral K) (hne : K.Nonempty) :
    IsPolyhedralMultifunction (fun p =>
      (variationalInequalityNormalMap K (fun y => q + A y)) ⁻¹' {p}) := by
  let P := bestApprox K
  let f := ContinuousAffineMap.const ℝ E q + A.toContinuousLinearMap.toContinuousAffineMap
  let I := (ContinuousLinearMap.id ℝ E).toContinuousAffineMap
  have hP : IsPiecewiseAffine P := hK.isPiecewiseAffine_bestApprox hne
  have h := ((f.isPiecewiseAffine.comp hP).add I.isPiecewiseAffine).sub hP
  exact h.isPolyhedralMultifunction_preimage_singleton

/-- An affine VI over a polyhedral feasible set is semistable. -/
theorem ConvexAnalysis.Polyhedral.isVariationalInequalitySemistable_affine (hK : Polyhedral K)
    (hne : K.Nonempty) :
    IsVariationalInequalitySemistable K (fun y => q + A y) := by
  let _ := FiniteDimensional.completeSpace ℝ E
  let F (y : E) := q + A y
  let N := variationalInequalityNormalMap K F
  have hF : Continuous F := continuous_const.add A.continuous_of_finiteDimensional
  have ht := variationalInequalitySemistable_tfae hne hK.isClosed hK.convex hF
  apply (ht.out 3 1).mp
  obtain ⟨c, hc, ε, hε, hlip⟩ :=
    (hK.isPolyhedralMultifunction_normalMap_preimage_singleton A q hne).exists_local_upper_bound 0
  refine ⟨c, hc, ε, hε, fun z hz => ?_⟩
  have hN : dist (N z) 0 < ε := by simpa only [dist_zero_right] using hz
  obtain ⟨w, hw, hdist⟩ := hlip (N z) hN z rfl
  have hw0 : N w = 0 := hw
  have hwS := ((variationalInequalityNormalMap_eq_zero_iff hne hK.isClosed hK.convex).mp hw0).1
  calc
    infDist (bestApprox K z) {y | IsVariationalInequalitySolution F 0 0 K y}
        ≤ dist (bestApprox K z) (bestApprox K w) := infDist_le_dist_of_mem hwS
    _ ≤ dist z w := by
      rw [dist_eq_norm, dist_eq_norm]
      exact norm_bestApprox_sub_bestApprox_le hne hK.isClosed hK.convex z w
    _ ≤ c * ‖N z‖ := by simpa only [dist_zero_right] using hdist

/-- The natural map of an affine VI over a nonempty polyhedron gives a local
Lipschitzian error bound. -/
theorem ConvexAnalysis.Polyhedral.hasLocalNaturalErrorBound_affine (hK : Polyhedral K)
    (hne : K.Nonempty) :
    HasLocalNaturalErrorBound K (fun y => q + A y) := by
  let _ := FiniteDimensional.completeSpace ℝ E
  let L := A.toContinuousLinearMap
  refine hasLocalNaturalErrorBound_of_isVariationalInequalitySemistable hne hK.isClosed hK.convex
    (continuous_const.add L.continuous) (hK.isVariationalInequalitySemistable_affine A q hne)
    (L := ‖L‖ + 1) (δ := 1) (by positivity) zero_lt_one ?_
  intro x _ y _
  rw [map_add, ← add_assoc, add_sub_cancel_left]
  exact (L.le_opNorm y).trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))

/-- A homogeneous conic affine natural map gives a global bound for the distance
to the kernel when the cone is polyhedral. -/
theorem AffineVI.exists_pos_infDist_kernel_le_norm_naturalMap_of_polyhedral
    (C : PointedCone ℝ E) (hC : Polyhedral (C : Set E)) :
    ∃ c > (0 : ℝ), ∀ x : E, infDist x (AffineVI.kernel (C : Set E) A) ≤
      c * ‖variationalInequalityNaturalMap (C : Set E) A x‖ := by
  let _ := FiniteDimensional.completeSpace ℝ E
  let S := AffineVI.kernel (C : Set E) A
  let N := variationalInequalityNaturalMap (C : Set E) A
  have hF0 : (fun z => (0 : E) + A z) = A := by funext z; simp
  have hK : Convex ℝ (C : Set E) := hC.convex
  have hne : (C : Set E).Nonempty := ⟨0, C.zero_mem⟩
  have hEq : {x | IsVariationalInequalitySolution A 0 0 (C : Set E) x} = S := by
    ext x
    exact (isVariationalInequalitySolution_iff_naturalMap_eq_zero hne hC.isClosed hK).trans
      (AffineVI.naturalMap_eq_zero_iff_mem_kernel C hC.isClosed)
  have hloc := hC.hasLocalNaturalErrorBound_affine A 0 hne
  rw [hF0, HasLocalNaturalErrorBound, hEq] at hloc
  obtain ⟨c, hc, ε, hε, hb⟩ := hloc
  refine ⟨c, hc, fun x => ?_⟩
  let t := ε / (‖N x‖ + 1)
  have ht : 0 < t := div_pos hε (by positivity)
  have hpos : 0 < ‖N x‖ + 1 := by positivity
  have hN (y : E) (u : ℝ) (hu : 0 ≤ u) : N (u • y) = u • N y :=
    AffineVI.naturalMap_nonneg_smul C hC.isClosed u hu
  have hS (y : E) : y ∈ S ↔ N y = 0 :=
    (AffineVI.naturalMap_eq_zero_iff_mem_kernel C hC.isClosed).symm
  have hscale : t • S = S := by
    ext y
    rw [hS]
    constructor
    · rintro ⟨w, hw, rfl⟩
      rw [hN w t ht.le, (hS w).mp hw, smul_zero]
    · intro hy
      refine ⟨t⁻¹ • y, (hS _).mpr ?_, ?_⟩
      · rw [hN y _ (inv_nonneg.mpr ht.le), hy, smul_zero]
      · change t • (t⁻¹ • y) = y
        rw [smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
  have hr : ‖N (t • x)‖ = t * ‖N x‖ := by
    rw [hN x t ht.le, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
  have hrsmall : ‖N (t • x)‖ ≤ ε := by
    rw [hr, show t * (‖N x‖) = ε * (‖N x‖ / (‖N x‖ + 1)) by dsimp only [t]; ring]
    exact mul_le_of_le_one_right hε.le ((div_le_one hpos).mpr (le_add_of_nonneg_right zero_le_one))
  have hx := hb (t • x) hrsmall
  change infDist (t • x) S ≤ c * ‖N (t • x)‖ at hx
  rw [← hscale, infDist_smul₀ t, Real.norm_eq_abs, abs_of_pos ht, hr] at hx
  exact (mul_le_mul_iff_of_pos_left ht).mp (by simpa only [mul_left_comm c t] using hx)
