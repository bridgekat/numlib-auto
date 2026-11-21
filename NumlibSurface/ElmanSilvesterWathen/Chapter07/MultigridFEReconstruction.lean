/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter07.Section03

/-! # Finite element reconstruction of coefficient multigrid -/

open Matrix

namespace ElmanSilvesterWathen.Chapter07

noncomputable section

variable {n m U : Type*} [Fintype n] [AddCommGroup U] [Module ℝ U]

/-- Reconstruct a finite element function from its coefficient vector. -/
def convectionDiffusionReconstruct (φ : n → U) : (n → ℝ) →ₗ[ℝ] U where
  toFun x := ∑ i, x i • φ i
  map_add' x y := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' r x := by simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum,
    RingHom.id_apply]

/-- **Section 7.3.3** of [elman2014finite]. The coefficient iteration error
reconstructs as the difference between the discrete solution and the
current finite element iterate, including when both have the same
inhomogeneous boundary lift. -/
theorem convectionDiffusionMultigridError_reconstruction
    (φ : n → U) (lift : U) (solution iterate : n → ℝ) :
    convectionDiffusionReconstruct φ (multigridIterationError solution iterate) =
      (lift + convectionDiffusionReconstruct φ solution) -
        (lift + convectionDiffusionReconstruct φ iterate) := by
  rw [multigridIterationError, map_sub, add_sub_add_left_eq_sub]

/-- Coarse coefficients prolonged in the fine nodal basis recover the
same finite element function when the matrix columns are the coarse
basis functions in fine coordinates. -/
theorem convectionDiffusionReconstruct_prolongation [Fintype m]
    (φ : n → U) (ψ : m → U) (P : Matrix n m ℝ)
    (hP : ∀ j, ψ j = convectionDiffusionReconstruct φ (fun i => P i j))
    (z : m → ℝ) :
    convectionDiffusionReconstruct φ (P *ᵥ z) = convectionDiffusionReconstruct ψ z := by
  change ∑ i, ((P *ᵥ z) i) • φ i = ∑ j, z j • ψ j
  simp only [mulVec, dotProduct, Finset.sum_smul, hP, convectionDiffusionReconstruct,
    LinearMap.coe_mk, AddHom.coe_mk, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by rw [mul_comm]

/-- The assembled coefficient residual equals the weak residual tested
against each shape function. This identifies the residual acted on by
the two-grid formula (7.39). -/
theorem convectionDiffusionReconstruct_residual
    (a : U →ₗ[ℝ] U →ₗ[ℝ] ℝ) (ℓ : U →ₗ[ℝ] ℝ) (φ : n → U)
    (lift : U) (z : n → ℝ) (i : n) :
    let F : Matrix n n ℝ := Matrix.of fun i j => a (φ j) (φ i)
    let b : n → ℝ := fun i => ℓ (φ i) - a lift (φ i)
    (b - F *ᵥ z) i = ℓ (φ i) - a (lift + convectionDiffusionReconstruct φ z) (φ i) := by
  dsimp only
  simp only [convectionDiffusionReconstruct, Pi.sub_apply, mulVec, dotProduct, Matrix.of_apply,
    LinearMap.coe_mk, AddHom.coe_mk, map_add, map_sum, map_smul, LinearMap.add_apply,
    LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  rw [sub_sub, Finset.sum_congr rfl (fun _ _ => mul_comm _ _)]

/-- Transposed prolongation restricts the fine residual to the coarse
weak test functions. This holds when the coarse stiffness is assembled
by rediscretization as well. -/
theorem convectionDiffusionReconstruct_restriction [Fintype m]
    (φ : n → U) (ψ : m → U) (P : Matrix n m ℝ)
    (hP : ∀ j, ψ j = convectionDiffusionReconstruct φ (fun i => P i j))
    (r : U →ₗ[ℝ] ℝ) (j : m) :
    (Pᵀ *ᵥ fun i => r (φ i)) j = r (ψ j) := by
  simp only [mulVec, dotProduct, transpose_apply, hP, convectionDiffusionReconstruct,
    LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul, smul_eq_mul]

end
end ElmanSilvesterWathen.Chapter07
