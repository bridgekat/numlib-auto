/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Numlib.Analysis.InnerProductSpace.Projection.Polyhedral
import Numlib.Analysis.Polynomial.RightLimit
import Numlib.Analysis.Variational.Inequality.Projection
import Numlib.Analysis.Variational.Inequality.Regularization.Trajectory

/-!
# Right limits of affine regularization trajectories on polyhedra
-/

open ConvexAnalysis Filter Matrix Metric Module Polynomial Set Topology
open scoped Matrix RealInnerProductSpace Topology

namespace IsVariationalInequalityRegularizationTrajectory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private theorem detPolynomial_ne_zero_and_coordinate_relation
    {ι : Type*} [Finite ι] (b : Basis ι ℝ E)
    (L M : E →ₗ[ℝ] E) (v : E) {s : ℝ} (h : Function.Injective (L + s • M)) :
    ∃ (q : ℝ[X]) (p : ι → ℝ[X]), q ≠ 0 ∧
      ∀ (t : ℝ) (x : E), (L + t • M) x = v → ∀ i, q.eval t * b.coord i x = (p i).eval t := by
  classical
  let := Fintype.ofFinite ι
  let B : Matrix ι ι ℝ[X] := fun i j => C (LinearMap.toMatrix b b L i j) +
    X * C (LinearMap.toMatrix b b M i j)
  let r : ι → ℝ[X] := fun i => C (b.coord i v)
  have hmap (t : ℝ) : (evalRingHom t).mapMatrix B = LinearMap.toMatrix b b (L + t • M) := by
    ext i j
    change (B i j).eval t = _
    simp only [B, eval_add, eval_mul, eval_X, eval_C, map_add, map_smul,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  have hdet : B.det ≠ 0 := by
    intro hz
    have he := (evalRingHom s).map_det B
    rw [hz, map_zero, hmap, LinearMap.det_toMatrix] at he
    exact (LinearMap.det_eq_zero_iff_ker_ne_bot.mp he.symm) (LinearMap.ker_eq_bot.mpr h)
  refine ⟨B.det, B.adjugate *ᵥ r, hdet, ?_⟩
  intro t x ht i
  have hlin : (evalRingHom t).mapMatrix B *ᵥ (b.repr x : ι → ℝ) = b.repr v := by
    rw [hmap, LinearMap.toMatrix_mulVec_repr, ht]
  symm
  change (evalRingHom t) ((B.adjugate *ᵥ r) i) = (evalRingHom t) B.det * b.coord i x
  rw [RingHom.map_mulVec]
  change (((evalRingHom t).mapMatrix B.adjugate) *ᵥ (evalRingHom t ∘ r)) i = _
  rw [RingHom.map_adjugate, RingHom.map_det]
  have hr : evalRingHom t ∘ r = (b.repr v : ι → ℝ) := by ext j; simp [r, Basis.coord]
  rw [hr, ← hlin, mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec]
  rfl

private theorem injective_regularized_projection_linear_part (A : E →L[ℝ] E)
    (S : Submodule ℝ E) : Function.Injective
      (⇑((LinearMap.id - S.starProjection.toLinearMap +
        S.starProjection.toLinearMap.comp A.toLinearMap) +
        (‖A‖ + 1) • S.starProjection.toLinearMap : E →ₗ[ℝ] E)) := by
  let P := S.starProjection
  apply LinearMap.ker_eq_bot.mp
  rw [LinearMap.ker_eq_bot']
  intro x hx
  change x - P x + P (A x) + (‖A‖ + 1) • P x = 0 at hx
  have he : x = P x - P (A x) - (‖A‖ + 1) • P x := by
    calc
      x = (x - P x + P (A x) + (‖A‖ + 1) • P x) +
            (P x - P (A x) - (‖A‖ + 1) • P x) := by abel
      _ = _ := by rw [hx, zero_add]
  have hxS : x ∈ S := by
    rw [he]
    exact S.sub_mem (S.sub_mem (S.starProjection_apply_mem _) (S.starProjection_apply_mem _))
      (S.smul_mem _ (S.starProjection_apply_mem _))
  have hxP : P x = x := S.starProjection_eq_self_iff.mpr hxS
  have hs : P (A x) + (‖A‖ + 1) • x = 0 := by simpa only [hxP, sub_self, zero_add] using hx
  have hinner := congrArg (fun y => inner ℝ y x) hs
  have horth := S.starProjection_inner_eq_zero (A x) x hxS
  rw [inner_sub_left, sub_eq_zero] at horth
  change inner ℝ (A x) x = inner ℝ (P (A x)) x at horth
  rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, inner_zero_left,
    ← horth] at hinner
  have hlo := neg_le_of_abs_le (abs_real_inner_le_norm (A x) x)
  have hhi := mul_le_mul_of_nonneg_right (A.le_opNorm x) (norm_nonneg x)
  by_contra hx0
  have hpos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx0)
  nlinarith only [hinner, hlo, hhi, hpos]

/-- An eventually bounded continuous trajectory for an affine field on a polyhedron
has a right limit at zero. The affine projection pieces give polynomial relations in the
regularization parameter. -/
theorem tendsto_of_polyhedral_affine_of_eventually_bounded {K : Set E}
    (hK : Polyhedral K) (A : E →L[ℝ] E) (a : E) {u : ℝ → E}
    (hu : IsVariationalInequalityRegularizationTrajectory K (fun x => A x + a) id u)
    (hcont : ContinuousOn u (Ioi 0)) {R : ℝ}
    (hb : ∀ᶠ t in 𝓝[>] (0 : ℝ), u t ∈ closedBall 0 R) :
    ∃ z, Tendsto u (𝓝[>] (0 : ℝ)) (𝓝 z) := by
  let := FiniteDimensional.completeSpace ℝ E
  have hne : K.Nonempty := ⟨u 1, hu.mem one_pos⟩
  obtain ⟨m, S, c, hproj⟩ := hK.exists_finite_orthogonal_pieces_bestApprox hne
  let P (j : Fin m) := (S j).starProjection.toLinearMap
  let L (j : Fin m) := LinearMap.id - P j + (P j).comp A.toLinearMap
  let v (j : Fin m) := c j - P j a
  let b := Module.finBasis ℝ E
  choose q p hq hp using fun j => detPolynomial_ne_zero_and_coordinate_relation b
    (L j) (P j) (v j) (injective_regularized_projection_linear_part A (S j))
  apply tendsto_right_of_eventually_polynomial_relation b hcont p q hq ?_ hb
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht
  have hz := (isVariationalInequalitySolution_iff_naturalMap_eq_zero hne hK.isClosed hK.convex).mp
    (hu t ht)
  change u t - bestApprox K (u t - ((A (u t) + a) + t • u t)) = 0 at hz
  rw [sub_eq_zero] at hz
  obtain ⟨j, hj⟩ := hproj (u t - ((A (u t) + a) + t • u t))
  refine ⟨j, hp j t (u t) ?_⟩
  rw [hj] at hz
  change u t = P j (u t - ((A (u t) + a) + t • u t)) + c j at hz
  rw [map_sub, map_add, map_add, map_smul, sub_add_eq_sub_sub, sub_add_eq_sub_sub] at hz
  change u t - P j (u t) + P j (A (u t)) + t • P j (u t) = c j - P j a
  calc
    _ = (u t - (P j (u t) - P j (A (u t)) - P j a - t • P j (u t) + c j)) +
          (c j - P j a) := by abel
    _ = _ := by rw [← hz, sub_self, zero_add]

end IsVariationalInequalityRegularizationTrajectory
