/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.FDeriv.Add
import Numlib.Analysis.Calculus.Gradient
import Numlib.Analysis.Calculus.Transport
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Differential operators for Euclidean vector fields

The Jacobian records the differential of a vector field in standard coordinates. Its trace
is the divergence and its symmetric part is the strain. The divergence of a tensor field
is the vector of row divergences. The curl in dimension three extracts the cyclic differences
of the entries of the Jacobian.
-/

open scoped BigOperators Gradient InnerProductSpace Matrix

namespace EuclideanSpace

variable {n m : ℕ}

/-- The Jacobian in standard coordinates has entries $\partial_j u_i$. -/
noncomputable def jacobian (u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) : Matrix (Fin m) (Fin n) ℝ :=
  fun i j => fderiv ℝ u x (EuclideanSpace.single j 1) i

/-- The Jacobian entry in row $i$ and column $j$ is the $i$-th coordinate of the
differential applied to the $j$-th standard basis vector. -/
theorem jacobian_apply (u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin m) (j : Fin n) :
    jacobian u x i j = fderiv ℝ u x (EuclideanSpace.single j 1) i := rfl

/-- The differential in standard coordinates is the Jacobian matrix applied to the
coordinate vector. -/
theorem fderiv_apply_eq_jacobian_mulVec
    (u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x v : EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    fderiv ℝ u x v i = (jacobian u x *ᵥ (fun j => v j)) i := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  have h : (∑ j, v j • EuclideanSpace.single j 1) = v := calc
    _ = ∑ j, b.toBasis.repr v j • b j := by
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [EuclideanSpace.basisFun_apply]
      rfl
    _ = v := b.toBasis.sum_repr v
  calc
    _ = (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ)
          (fderiv ℝ u x (∑ j, v j • EuclideanSpace.single j 1)) := by rw [h]; rfl
    _ = _ := by
      simp only [map_sum, map_smul, Matrix.mulVec, dotProduct, jacobian,
        EuclideanSpace.coe_proj, smul_eq_mul]
      exact Finset.sum_congr rfl (fun j _ => mul_comm _ _)

/-- The row divergence of a matrix-valued field $T$ is the vector with coordinates
$\sum_j \partial_j T_{ij}$. -/
noncomputable def tensorDivergence
    (T : EuclideanSpace ℝ (Fin n) → Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (fun i => ∑ j, fderiv ℝ T x (EuclideanSpace.single j 1) i j)

/-- The $i$-th coordinate of tensor divergence is the sum of the derivatives
$\partial_j T_{ij}$ across row $i$. -/
theorem tensorDivergence_apply
    (T : EuclideanSpace ℝ (Fin n) → Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    tensorDivergence T x i = ∑ j, fderiv ℝ T x (EuclideanSpace.single j 1) i j := rfl

/-- The strain tensor is the symmetric part $(Du+(Du)^T)/2$ of the Jacobian. -/
noncomputable def strain (u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  (1 / 2 : ℝ) • (jacobian u x + (jacobian u x)ᵀ)

/-- The entries of the strain are $\tfrac12(\partial_j u_i+\partial_i u_j)$. -/
theorem strain_apply (u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    strain u x i j = (jacobian u x i j + jacobian u x j i) / 2 := by
  simp [strain, div_eq_mul_inv, mul_comm]

/-- The trace of the strain equals the trace of the Jacobian, which is the
divergence of the vector field. -/
@[simp] theorem trace_strain (u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    Matrix.trace (strain u x) = Matrix.trace (jacobian u x) := by
  change (∑ i, strain u x i i) = ∑ i, jacobian u x i i
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [strain_apply, ← two_mul, mul_div_cancel_left₀ _ two_ne_zero]

/-- In three dimensions, curl has the cyclic coordinate differences
$(\partial_1 u_2-\partial_2 u_1,\partial_2 u_0-\partial_0 u_2,\partial_0 u_1-\partial_1 u_0)$,
with coordinates indexed from zero. -/
noncomputable def curl (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  let J := jacobian u x
  WithLp.toLp 2 ![J 2 1 - J 1 2, J 0 2 - J 2 0, J 1 0 - J 0 1]

/-- The coordinates of curl are the antisymmetric differences of the Jacobian. -/
theorem curl_apply (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    curl u x i = ![jacobian u x 2 1 - jacobian u x 1 2,
      jacobian u x 0 2 - jacobian u x 2 0, jacobian u x 1 0 - jacobian u x 0 1] i := rfl

/-- The self-transport of a differentiable vector field in three dimensions is half the
gradient of its squared speed minus the cross product of the field with its curl. -/
theorem transportDeriv_self_eq_gradient_sub_cross_curl
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {x : EuclideanSpace ℝ (Fin 3)} (hu : DifferentiableAt ℝ u x) :
    VectorField.transportDeriv u u x =
      (1 / 2 : ℝ) • (∇ fun y => ⟪u y, u y⟫_ℝ) x -
        WithLp.toLp 2 ((fun i => u x i) ⨯₃ (fun i => curl u x i)) := by
  ext i
  have hgrad : (∇ fun y => ⟪u y, u y⟫_ℝ) x i =
      (∑ j, u x j * jacobian u x j i) + ∑ j, jacobian u x j i * u x j := by
    rw [gradient_apply, fderiv_inner_apply ℝ hu hu]
    simp only [real_inner_eq_sum, jacobian]
  simp only [VectorField.transportDeriv, fderiv_apply_eq_jacobian_mulVec,
    PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hgrad]
  change (jacobian u x *ᵥ (fun j => u x j)) i =
    1 / 2 * ((∑ j, u x j * jacobian u x j i) + ∑ j, jacobian u x j i * u x j) -
      ((fun j => u x j) ⨯₃ (fun j => curl u x j)) i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, cross_apply, curl_apply, Fin.sum_univ_three] <;>
    ring

end EuclideanSpace
