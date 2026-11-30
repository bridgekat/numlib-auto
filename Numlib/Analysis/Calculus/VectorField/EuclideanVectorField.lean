/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Numlib.Analysis.Calculus.VectorField.Gradient
import Numlib.Analysis.Calculus.VectorField.Transport
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Laplacian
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

open scoped BigOperators Gradient InnerProductSpace Laplacian Matrix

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

/-- Row divergence commutes with constant scalar multiplication. -/
theorem tensorDivergence_const_smul (c : ℝ)
    (T : EuclideanSpace ℝ (Fin n) → Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    tensorDivergence (c • T) x = c • tensorDivergence T x := by
  ext i
  let F : EuclideanSpace ℝ (Fin n) → (Fin m → Fin n → ℝ) := T
  have h : fderiv ℝ (c • T) x = c • fderiv ℝ T x := by
    change fderiv ℝ (c • F) x = c • fderiv ℝ F x
    exact congrFun (fderiv_const_smul_field (𝕜 := ℝ) (f := F) c) x
  rw [tensorDivergence_apply, h]
  simp only [tensorDivergence_apply, smul_apply, Matrix.smul_apply, smul_eq_mul,
    PiLp.smul_apply, Finset.mul_sum]

/-- For a twice continuously differentiable velocity, the row divergence of
the symmetric gradient is half the vector Laplacian plus half the gradient
of the Jacobian trace. -/
theorem tensorDivergence_strain
    {u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (hu : ContDiffAt ℝ 2 u x) :
    tensorDivergence (strain u) x =
      (1 / 2 : ℝ) • ((Δ u) x + (∇ fun y => Matrix.trace (jacobian u y)) x) := by
  let E := EuclideanSpace ℝ (Fin n)
  let e (j : Fin n) : E := EuclideanSpace.single j 1
  let DD := fderiv ℝ (fderiv ℝ u) x
  have hD : DifferentiableAt ℝ (fderiv ℝ u) x :=
    (hu.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero
  let J (i j : Fin n) : E →L[ℝ] ℝ :=
    (EuclideanSpace.proj i).comp ((ContinuousLinearMap.apply ℝ E (e j)).comp DD)
  have hJ (i j : Fin n) : HasFDerivAt (fun y => jacobian u y i j) (J i j) x := by
    change HasFDerivAt ((EuclideanSpace.proj i) ∘
      (ContinuousLinearMap.apply ℝ E (e j)) ∘ fderiv ℝ u) _ x
    exact (EuclideanSpace.proj i).hasFDerivAt.comp x
      ((ContinuousLinearMap.apply ℝ E (e j)).hasFDerivAt.comp x hD.hasFDerivAt)
  have hSij (i j : Fin n) : HasFDerivAt (fun y => strain u y i j)
      ((1 / 2 : ℝ) • (J i j + J j i)) x := by
    have hfun : (fun y => strain u y i j) =
        (1 / 2 : ℝ) • (fun y => jacobian u y i j + jacobian u y j i) := by
      funext y
      rw [strain_apply]
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    rw [hfun]
    exact ((hJ i j).add (hJ j i)).const_smul _
  have hSi (i : Fin n) : DifferentiableAt ℝ (fun y => strain u y i) x :=
    differentiableAt_pi.mpr (fun j => (hSij i j).differentiableAt)
  have hS : DifferentiableAt ℝ (strain u) x := differentiableAt_pi.mpr hSi
  have hStrain (i j : Fin n) : fderiv ℝ (strain u) x (e j) i j =
      ((DD (e j) (e j)) i + (DD (e j) (e i)) j) / 2 := by
    have h₁ := fderiv_apply hS i
    have h₂ := fderiv_apply (hSi i) j
    rw [h₁] at h₂
    have hCoord := congrArg (fun D : E →L[ℝ] ℝ => D (e j)) h₂
    change fderiv ℝ (fun y => strain u y i j) x (e j) =
      fderiv ℝ (strain u) x (e j) i j at hCoord
    rw [← hCoord]
    rw [(hSij i j).fderiv]
    simp only [smul_apply, add_apply, smul_eq_mul, J, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.apply_apply, EuclideanSpace.coe_proj]
    ring
  have hLap (i : Fin n) : ((Δ u) x) i = ∑ j, (DD (e j) (e j)) i := by
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis u
      (EuclideanSpace.basisFun (Fin n) ℝ)]
    simp [iteratedFDeriv_two_apply, EuclideanSpace.basisFun_apply, DD, e]
  have hGrad (i : Fin n) : (∇ fun y => Matrix.trace (jacobian u y)) x i =
      ∑ j, (DD (e i) (e j)) j := by
    rw [gradient_apply]
    change fderiv ℝ (fun y => ∑ j, jacobian u y j j) x (e i) = _
    rw [fderiv_fun_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin n))) =>
      (hJ j j).differentiableAt), sum_apply]
    exact Finset.sum_congr rfl (fun j _ => by rw [(hJ j j).fderiv]; rfl)
  have hsymm := hu.isSymmSndFDerivAt (by simp)
  ext i
  simp only [tensorDivergence_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, hLap, hGrad]
  change (∑ j, fderiv ℝ (strain u) x (e j) i j) =
    1 / 2 * ((∑ j, (DD (e j) (e j)) i) + ∑ j, (DD (e i) (e j)) j)
  simp only [hStrain]
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [show (DD (e j) (e i)) j = (DD (e i) (e j)) j from
    congrArg (fun v : E => v j) (hsymm (e j) (e i))]
  ring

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
