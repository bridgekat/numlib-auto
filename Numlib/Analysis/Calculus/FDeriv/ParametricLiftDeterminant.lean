/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.LinearAlgebra.Basis.Prod
import Numlib.Topology.Degree.ParametricLift

/-!
# Determinants of parameter-preserving derivatives
-/

open ContinuousLinearMap Matrix

namespace BrouwerDegree

variable {ι κ τ : Type*} [Fintype ι] [Fintype κ] [Fintype τ]
local notation "E" => EuclideanSpace ℝ ι
local notation "P" => EuclideanSpace ℝ κ
local notation "V" => EuclideanSpace ℝ τ

omit [Fintype ι] [Fintype κ] in
private theorem det_prod_fst_id [Finite ι] [Finite κ] (A : E × P →L[ℝ] E) :
    (A.prod (snd ℝ E P)).toLinearMap.det = (A.comp (inl ℝ E P)).toLinearMap.det := by
  classical
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite κ
  let b := (EuclideanSpace.basisFun ι ℝ).toBasis
  let c := (EuclideanSpace.basisFun κ ℝ).toBasis
  let B := (A.comp (inl ℝ E P)).toLinearMap
  let C := (A.comp (inr ℝ E P)).toLinearMap
  have he : LinearMap.toMatrix (b.prod c) (b.prod c) (A.prod (snd ℝ E P)).toLinearMap =
      Matrix.fromBlocks (LinearMap.toMatrix b b B) (LinearMap.toMatrix c b C) 0 1 := by
    ext i j
    rcases i with (i | i) <;> rcases j with (j | j)
    · simp [LinearMap.toMatrix_apply, B]
    · simp [LinearMap.toMatrix_apply, C]
    · simp [LinearMap.toMatrix_apply]
    · simp [LinearMap.toMatrix_apply, Finsupp.single_apply, Matrix.one_apply, eq_comm]
  rw [← LinearMap.det_toMatrix (b.prod c), he, det_fromBlocks_zero₂₁, det_one, mul_one,
    LinearMap.det_toMatrix]

/-- The determinant of the derivative of a parameter-preserving map is
the determinant of the partial derivative in the first variable. -/
theorem det_fderiv_parametricLift_eq_fixed_slice (e : V ≃L[ℝ] E × P) {F : E × P → E}
    {q : E × P} (hF : DifferentiableAt ℝ F q) :
    (fderiv ℝ (parametricLift e F) (e.symm q)).toLinearMap.det =
      (fderiv ℝ (fun z => F (z, q.2)) q.1).toLinearMap.det := by
  let A := fderiv ℝ F q
  let D := A.prod (snd ℝ E P)
  have hD : HasFDerivAt (fun w : E × P => (F w, w.2)) D q :=
    hF.hasFDerivAt.prodMk hasFDerivAt_snd
  have h₁ : HasFDerivAt (parametricLift e F)
      (e.symm.toContinuousLinearMap.comp (D.comp e.toContinuousLinearMap)) (e.symm q) := by
    have hD' : HasFDerivAt (fun w : E × P => (F w, w.2)) D (e (e.symm q)) := by
      simpa only [e.apply_symm_apply] using hD
    exact e.symm.toContinuousLinearMap.hasFDerivAt.comp (e.symm q)
      (hD'.comp (e.symm q) e.toContinuousLinearMap.hasFDerivAt)
  have h₂ : HasFDerivAt (fun z => F (z, q.2)) (A.comp (inl ℝ E P)) q.1 :=
    hF.hasFDerivAt.comp q.1 ((hasFDerivAt_id q.1).prodMk (hasFDerivAt_const q.2 q.1))
  rw [h₁.fderiv, h₂.fderiv]
  change (e.symm.toLinearEquiv.toLinearMap ∘ₗ D.toLinearMap ∘ₗ e.toLinearEquiv.toLinearMap).det =
    (A.comp (inl ℝ E P)).toLinearMap.det
  exact (LinearMap.det_conj D.toLinearMap e.symm.toLinearEquiv).trans (det_prod_fst_id A)

end BrouwerDegree
