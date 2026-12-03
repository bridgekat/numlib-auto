/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Numlib.Analysis.InnerProductSpace.Projection.NewtonApproximation
import Numlib.Analysis.Matrix.ToEuclideanLin
import Numlib.Optimization.Constrained.StrongCoherentOrientation

/-!
# The signed saddle determinant of a smooth normal chart
-/

open ContinuousLinearMap Matrix

namespace Constrained

variable {ι κ : Type*} [Fintype κ] [DecidableEq κ] [DecidableEq ι] {J : Finset ι}
local notation "E" => EuclideanSpace ℝ κ
local notation "U" => EuclideanSpace ℝ J

private noncomputable def productEuclideanBasis : Module.Basis (κ ⊕ J) ℝ (E × U) :=
  (EuclideanSpace.basisFun κ ℝ).toBasis.prod (EuclideanSpace.basisFun J ℝ).toBasis

private theorem toMatrix_saddle (G : E →ₗ[ℝ] E) (T : U →ₗ[ℝ] E) :
    let b := (EuclideanSpace.basisFun κ ℝ).toBasis
    let c := (EuclideanSpace.basisFun J ℝ).toBasis
    let Q := LinearMap.toMatrix c b T
    LinearMap.toMatrix productEuclideanBasis productEuclideanBasis
      (projectionSaddleOperator G T).toLinearMap =
      Matrix.fromBlocks (LinearMap.toMatrix b b G) Q (-Qᵀ) 0 := by
  classical
  let b := (EuclideanSpace.basisFun κ ℝ).toBasis
  let c := (EuclideanSpace.basisFun J ℝ).toBasis
  let Q := LinearMap.toMatrix c b T
  change LinearMap.toMatrix (b.prod c) (b.prod c) (projectionSaddleOperator G T).toLinearMap = _
  have hAdj : LinearMap.toMatrix b c T.adjoint = Qᵀ := by
    rw [LinearMap.toMatrix_adjoint, conjTranspose_eq_transpose_of_trivial]
  ext i j
  rcases i with i | i <;> rcases j with j | j
  · simp [LinearMap.toMatrix_apply, projectionSaddleOperator, b]
  · simp [LinearMap.toMatrix_apply, projectionSaddleOperator, b, c]
  · rw [← hAdj]
    simp [LinearMap.toMatrix_apply, projectionSaddleOperator]
  · simp [LinearMap.toMatrix_apply, projectionSaddleOperator]

/-- The signed saddle operator for the projection support has the determinant
of the signed KKT matrix in Euclidean coordinates. -/
theorem projectionSaddleOperator_det_eq_signedKKTMatrix
    (g : ι → E → ℝ) (x : E) (B : Matrix κ κ ℝ) :
    (projectionSaddleOperator B.toEuclideanLin
      (supportedGradientMap g J x).toLinearMap).toLinearMap.det =
      (signedKKTMatrix (J := J) B (fun j => gradient (g j) x)).det := by
  classical
  let b := (EuclideanSpace.basisFun κ ℝ).toBasis
  let c := (EuclideanSpace.basisFun J ℝ).toBasis
  have hb : LinearMap.toMatrix b b B.toEuclideanLin = B := by
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.toMatrix_toLin]
  let M : Matrix J κ ℝ := fun i j => gradient (g i) x j
  have hc : LinearMap.toMatrix c b (supportedGradientMap g J x).toLinearMap = Mᵀ := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    have h : c j = EuclideanSpace.single j 1 := EuclideanSpace.basisFun_apply J ℝ j
    rw [h]
    change (supportedGradientMap g J x (EuclideanSpace.single j 1)) i = _
    rw [supportedGradientMap_apply, Finset.sum_eq_single j]
    · simp only [PiLp.single_eq_same, one_smul]
      rfl
    · intro k _ hk
      rw [PiLp.single_eq_of_ne 2 hk, zero_smul]
    · simp
  rw [← LinearMap.det_toMatrix productEuclideanBasis, toMatrix_saddle]
  change (Matrix.fromBlocks (LinearMap.toMatrix b b B.toEuclideanLin)
    (LinearMap.toMatrix c b (supportedGradientMap g J x).toLinearMap)
    (-(LinearMap.toMatrix c b (supportedGradientMap g J x).toLinearMap)ᵀ) 0).det = _
  rw [hb, hc, Matrix.transpose_transpose]
  rfl

omit [DecidableEq κ] [DecidableEq ι] in
/-- The smooth normal chart determinant, multiplied by the positive
projection saddle determinant, gives the Lagrangian saddle determinant. -/
theorem projectionNormalChart_det_mul_projectionSaddleOperator_det
    (A G : E →ₗ[ℝ] E) (hG : G.IsCoercive) (hGs : G.IsSymmetric)
    (T : U →ₗ[ℝ] E) (hT : Function.Injective T) :
    let R := schurProjectionOperator G hG T hT
    let H := 1 + (A - 1) ∘ₗ R.toLinearMap
    let S := (projectionSaddleOperator G T).toLinearMap
    0 < S.det ∧ H.det * S.det =
      (projectionSaddleOperator (A + G - 1) T).toLinearMap.det := by
  classical
  let R := schurProjectionOperator G hG T hT
  let H := 1 + (A - 1) ∘ₗ R.toLinearMap
  let S := (projectionSaddleOperator G T).toLinearMap
  let S' := (projectionSaddleOperator (A + G - 1) T).toLinearMap
  let b := (EuclideanSpace.basisFun κ ℝ).toBasis
  let c := (EuclideanSpace.basisFun J ℝ).toBasis
  let N := LinearMap.toMatrix b b G
  let Q := LinearMap.toMatrix c b T
  have heG : N.toEuclideanLin = G := by
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.toLin_toMatrix]
  have hpd : N.PosDef := (Matrix.posDef_iff_isSymmetricCoercive N).mpr (heG.symm ▸ ⟨hGs, hG⟩)
  have heT : Q.toEuclideanLin = T := by
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.toLin_toMatrix]
  have hq : Function.Injective Q.mulVec := by
    intro a b he
    have hh := congrArg (WithLp.toLp 2) he
    rw [← Matrix.toEuclideanLin_toLp, ← Matrix.toEuclideanLin_toLp, heT] at hh
    exact WithLp.toLp_injective 2 (hT hh)
  have hQ : (Qᵀ * N⁻¹ * Q).PosDef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hpd.inv.conjTranspose_mul_mul_same hq
  have hpos : 0 < S.det := by
    rw [← LinearMap.det_toMatrix productEuclideanBasis, show S =
      (projectionSaddleOperator G T).toLinearMap from rfl, toMatrix_saddle]
    change 0 < (Matrix.fromBlocks N Q (-Qᵀ) 0).det
    let : Invertible N := hpd.isUnit.invertible
    rw [Matrix.det_fromBlocks₁₁, invOf_eq_nonsing_inv, Matrix.neg_mul,
      Matrix.neg_mul, zero_sub, neg_neg]
    exact mul_pos hpd.det_pos hQ.det_pos
  let e := LinearEquiv.ofInjectiveEndo S (projectionSaddleOperator_injective hG hT)
  let W := S' ∘ₗ e.symm.toLinearMap
  have hWS : W ∘ₗ S = S' := by
    apply LinearMap.ext
    intro q
    exact congrArg S' (e.symm_apply_apply q)
  have hsecond (q : E × U) : (W q).2 = q.2 := by
    change -(T.adjoint (e.symm q).1) = q.2
    exact congrArg Prod.snd (e.apply_symm_apply q)
  have hfirst (v : E) : (W (v, 0)).1 = H v := by
    obtain ⟨l, hl₁, hl₂⟩ := schurProjectionOperator_exists_multiplier G hG T hT v
    have he : e (R v, l) = (v, 0) := by
      change (G (R v) + T l, -(T.adjoint (R v))) = (v, 0)
      exact Prod.ext hl₁ (by rw [hl₂, neg_zero])
    change ((A + G - 1) (e.symm (v, 0)).1) + T (e.symm (v, 0)).2 = H v
    rw [← he, e.symm_apply_apply]
    change A (R v) + G (R v) - R v + T l = v + (A (R v) - R v)
    calc
      _ = (G (R v) + T l) + (A (R v) - R v) := by abel
      _ = _ := congrArg (fun u : E => u + (A (R v) - R v)) hl₁
  let L := (LinearMap.fst ℝ E U) ∘ₗ W ∘ₗ (LinearMap.inr ℝ E U)
  have hMat : LinearMap.toMatrix (b.prod c) (b.prod c) W =
      Matrix.fromBlocks (LinearMap.toMatrix b b H) (LinearMap.toMatrix c b L) 0 1 := by
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · simp [LinearMap.toMatrix_apply, hfirst]
    · simp [LinearMap.toMatrix_apply, L]
    · simp [LinearMap.toMatrix_apply, hsecond]
    · simp [LinearMap.toMatrix_apply, hsecond, Finsupp.single_apply, Matrix.one_apply, eq_comm]
  have hdetW : W.det = H.det := by
    rw [← LinearMap.det_toMatrix (b.prod c), hMat, Matrix.det_fromBlocks_zero₂₁,
      Matrix.det_one, mul_one, LinearMap.det_toMatrix]
  exact ⟨hpos, by rw [← hdetW, ← LinearMap.det_comp, hWS]⟩

end Constrained
