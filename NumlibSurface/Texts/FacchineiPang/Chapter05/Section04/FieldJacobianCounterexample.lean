/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Convex.Mul
import Numlib.Analysis.InnerProductSpace.Projection.MultiplierStability
import Numlib.Analysis.Matrix.ToEuclideanLin
import Numlib.LinearAlgebra.Matrix.Block.ProjectionSaddle
import Numlib.Optimization.Constrained.VICriticalCone
import NumlibSurface.Texts.FacchineiPang.Chapter05.Section04.StrongCoherentOrientation

/-!
# The field Jacobian cannot replace the Lagrangian Jacobian in the range premise
-/

open Constrained ContinuousLinearMap ConvexAnalysis Matrix Set
open scoped RealInnerProductSpace

namespace FacchineiPang.Chapter05

noncomputable section

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "Q" => E × E
local notation "M" => EuclideanSpace ℝ Bool

private abbrev e (i : Fin 2) : E := EuclideanSpace.single i 1
private abbrev coord (i : Fin 2) : E →L[ℝ] ℝ := EuclideanSpace.proj i

private def parabolaConstraint (i : Bool) (x : E) : ℝ :=
  if i then x 0 ^ 2 - x 1 else -(x 0)

private def verticalField (_ : Q) : E := e 1

private def parabolaFeasible : Set E := {x | ∀ i, parabolaConstraint i x ≤ 0}

private theorem parabola_mem (x : E) :
    x ∈ parabolaFeasible ↔ 0 ≤ x 0 ∧ x 0 ^ 2 ≤ x 1 := by
  change (∀ i, parabolaConstraint i x ≤ 0) ↔ _
  simp [parabolaConstraint, Bool.forall_bool]

private theorem parabola_smooth (i : Bool) : ContDiff ℝ 2 (parabolaConstraint i) := by
  cases i
  · exact (coord 0).contDiff.neg
  · exact ((coord 0).contDiff.pow 2).sub (coord 1).contDiff

private theorem parabola_convex (i : Bool) : ConvexOn ℝ univ (parabolaConstraint i) := by
  cases i
  · exact (-(coord 0).toLinearMap).convexOn convex_univ
  · have hp : ConvexOn ℝ univ (fun x : E => x 0 ^ 2) := by
      refine ⟨convex_univ, fun x _ y _ r s hr hs hrs => ?_⟩
      change (r * x 0 + s * y 0)^2 ≤ r * (x 0)^2 + s * (y 0)^2
      have h : r * (x 0)^2 + s * (y 0)^2 - (r * x 0 + s * y 0)^2 =
          r * s * (x 0 - y 0)^2 := by
        rw [show s = 1 - r by linarith]
        ring
      rw [← sub_nonneg, h]
      exact mul_nonneg (mul_nonneg hr hs) (sq_nonneg _)
    exact hp.add ((-(coord 1).toLinearMap).convexOn convex_univ)

private theorem parabola_gradient (i : Bool) (x : E) :
    gradient (parabolaConstraint i) x =
      if i then (2 * x 0) • e 0 - e 1 else -e 0 := by
  have hD : fderiv ℝ (parabolaConstraint i) x =
      if i then (2 * x 0) • coord 0 - coord 1 else -coord 0 := by
    cases i
    · exact (coord 0).hasFDerivAt.neg.fderiv
    · change fderiv ℝ (fun x => coord 0 x ^ 2 - coord 1 x) x =
        (2 * coord 0 x) • coord 0 - coord 1
      have h := ((coord 0).hasFDerivAt (x := x) |>.pow 2).sub (coord 1).hasFDerivAt
      rw [show (fun y => coord 0 y ^ 2) - ⇑(coord 1) =
        (fun y => coord 0 y ^ 2 - coord 1 y) from rfl] at h
      simpa only [Nat.reduceSub, pow_one, nsmul_eq_mul, Nat.cast_ofNat] using h.fderiv
  apply ext_inner_right ℝ
  intro z
  rw [inner_gradient_left, hD]
  cases i <;> simp [EuclideanSpace.inner_single_left, inner_sub_left, real_inner_smul_left]

private theorem parabola_independent (x : E) :
    LinearIndependent ℝ (fun i => gradient (parabolaConstraint i) x) := by
  apply Fintype.linearIndependent_iff.mpr
  intro l hl
  have h1 : l true = 0 := by
    simpa [parabola_gradient] using congrArg (fun z : E => z 1) hl
  have h0 : l false = 0 := by
    simpa [parabola_gradient, h1] using congrArg (fun z : E => z 0) hl
  intro i
  cases i <;> assumption

private theorem parabola_crcq : IsInequalityCRCQPoint parabolaConstraint 0 := by
  refine ⟨(parabola_mem 0).mpr (by simp), Filter.Eventually.of_forall fun x J _ => ?_⟩
  have hJ (y : E) : LinearIndependent ℝ (fun i : J => gradient (parabolaConstraint i) y) :=
    (parabola_independent y).comp Subtype.val Subtype.val_injective
  rw [finrank_span_eq_card (hJ x), finrank_span_eq_card (hJ 0)]

private theorem parabola_solution (p : E) (x : E) :
    IsVariationalInequalitySolution (fun y => verticalField (y, p)) 0 0 parabolaFeasible x ↔
      x = 0 := by
  rw [isVariationalInequalitySolution_zero_zero_iff]
  have h0 : (0 : E) ∈ parabolaFeasible := (parabola_mem 0).mpr (by simp)
  constructor
  · rintro ⟨hx, hVI⟩
    have h := hVI 0 h0
    have hx' := (parabola_mem x).mp hx
    simp [verticalField, EuclideanSpace.inner_single_left] at h
    have h1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0)]
    have h0' : x 0 = 0 := by nlinarith
    ext i
    fin_cases i <;> simp [h0', h1]
  · rintro rfl
    exact ⟨h0, fun y hy => by
      simp only [verticalField, sub_zero, EuclideanSpace.inner_single_left, map_one, one_mul]
      exact (sq_nonneg (y 0)).trans ((parabola_mem y).mp hy).2⟩

private theorem parabola_mfcq :
    ∃ d : E, ∀ i, parabolaConstraint i 0 = 0 → ⟪gradient (parabolaConstraint i) 0, d⟫ < 0 := by
  refine ⟨e 0 + e 1, fun i _ => ?_⟩
  rw [parabola_gradient]
  cases i <;> norm_num [EuclideanSpace.inner_single_left]

private theorem parabola_tangent (v : E) :
    v ∈ posTangentConeAt parabolaFeasible 0 ↔ 0 ≤ v 0 ∧ 0 ≤ v 1 := by
  let h : Fin 0 → E → ℝ := Fin.elim0
  have hK : feasible h parabolaConstraint = parabolaFeasible := by
    ext y
    rw [mem_feasible]
    exact ⟨And.right, fun hy => ⟨fun i => Fin.elim0 i, hy⟩⟩
  have hM : IsMFCQPoint h parabolaConstraint 0 := by
    obtain ⟨d, hd⟩ := parabola_mfcq
    refine isMFCQPoint_iff_direction.mpr
      ⟨hK.symm ▸ (parabola_mem 0).mpr (by simp), linearIndependent_empty_type,
        d, fun i => Fin.elim0 i, ?_⟩
    intro i hi
    rw [← inner_gradient_left]
    exact hd i hi
  have hA := hM.isAbadiePoint (fun i => Fin.elim0 i) (fun i =>
    (parabola_smooth i).contDiffAt.differentiableAt (by norm_num))
  rw [← hK, hA.2, mem_linearizationCone_iff]
  simp [activeSet, parabolaConstraint, ← inner_gradient_left, parabola_gradient,
    Bool.forall_bool, EuclideanSpace.inner_single_left]

private theorem parabola_criticalCone :
    ConvexAnalysis.criticalConeAt parabolaFeasible 0 (-verticalField (0, 0)) =
      {v : E | 0 ≤ v 0 ∧ v 1 = 0} := by
  ext v
  rw [ConvexAnalysis.mem_criticalConeAt, parabola_tangent, verticalField, inner_neg_right,
    neg_eq_zero, real_inner_comm (e 1) v, EuclideanSpace.inner_single_left, map_one, one_mul]
  exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.ge⟩, h.2⟩⟩

private def baseGradient (i : Bool) : E := gradient (parabolaConstraint i) 0

private theorem baseGradient_eq (i : Bool) :
    baseGradient i = if i then -e 1 else -e 0 := by
  unfold baseGradient
  rw [parabola_gradient]
  cases i <;> simp

private def basePrimalMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal fun j => if j = 0 then 2 else 0

private theorem parabola_signed_det (J : Finset Bool) (hJ : true ∈ J) :
    0 < (signedKKTMatrix (J := J) basePrimalMatrix baseGradient).det := by
  let G : Matrix J (Fin 2) ℝ := fun i j => baseGradient i j
  have hGram : G * Gᵀ = 1 := by
    ext i j
    rw [Matrix.mul_apply]
    change (∑ k : Fin 2, baseGradient i k * baseGradient j k) = _
    rcases i with ⟨i, hi⟩
    rcases j with ⟨j, hj⟩
    cases i <;> cases j <;> simp [baseGradient_eq, Subtype.ext_iff]
  have hGr (x : J → ℝ) : (x ᵥ* G) ᵥ* Gᵀ = x := by
    rw [vecMul_vecMul, hGram, vecMul_one]
  have hInj : Function.Injective (fun x : J → ℝ => x ᵥ* G) := by
    intro x y h
    change x ᵥ* G = y ᵥ* G at h
    rw [← hGr x, h, hGr y]
  have hdet := det_projectionSaddle basePrimalMatrix G hInj
  change (signedKKTMatrix (J := J) basePrimalMatrix baseGradient).det =
    (G * Gᵀ).det * (basePrimalMatrix * (1 - Gᵀ * (G * Gᵀ)⁻¹ * G) + Gᵀ * (G * Gᵀ)⁻¹ * G).det at hdet
  rw [hGram, Matrix.det_one, inv_one, Matrix.mul_one, one_mul] at hdet
  rw [hdet]
  let r (j : Fin 2) : ℝ := if j = 0 then (if false ∈ J then 1 else 0) else 1
  have hProj : Gᵀ * G = Matrix.diagonal r := by
    ext i j
    rw [Matrix.mul_apply]
    change (∑ k ∈ J.attach, baseGradient k i * baseGradient k j) = _
    rw [Finset.sum_attach J (fun k => baseGradient k i * baseGradient k j)]
    have h00 (k : Bool) : baseGradient k 0 * baseGradient k 0 =
        (if k = false then 1 else 0) := by cases k <;> simp [baseGradient_eq]
    have h01 (k : Bool) : baseGradient k 0 * baseGradient k 1 = 0 := by
      cases k <;> simp [baseGradient_eq]
    have h10 (k : Bool) : baseGradient k 1 * baseGradient k 0 = 0 := by rw [mul_comm, h01]
    have h11 (k : Bool) : baseGradient k 1 * baseGradient k 1 =
        (if k = true then 1 else 0) := by cases k <;> simp [baseGradient_eq]
    fin_cases i <;> fin_cases j <;>
      simp [h00, h01, h10, h11, r, hJ, Finset.sum_ite_eq']
  have hDiag : basePrimalMatrix * (1 - Matrix.diagonal r) + Matrix.diagonal r =
      Matrix.diagonal (fun j => (if j = 0 then 2 else 0) * (1 - r j) + r j) := by
    rw [basePrimalMatrix, ← Matrix.diagonal_one, Matrix.diagonal_sub,
      Matrix.diagonal_mul_diagonal, Matrix.diagonal_add]
  rw [hProj, hDiag, Matrix.det_diagonal, Fin.prod_univ_two]
  by_cases h : false ∈ J <;> norm_num [r, h]

private theorem parabola_scoc :
    definition_5_4_11 (fun i q => parabolaConstraint i q.1) verticalField 0 0 := by
  let g (i : Bool) (q : Q) := parabolaConstraint i q.1
  change HasStrongCoherentOrientation {i | g i (0, 0) = 0} baseGradient (e 1)
    (fun ell => LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
      (fderiv ℝ (fun y => verticalField (y, 0) +
        ∑ i, ell i • partialGradient (g i) (y, 0)) 0).toLinearMap)
  refine ⟨1, Or.inl rfl, fun J ell hJ => ?_⟩
  have hstat : 1 + -ell true = 0 := by
    simpa [baseGradient_eq] using congrArg (fun y : E => y 1) hJ.2.2.1.2.2
  have htrue : ell true = 1 := by linarith
  have hin : true ∈ J := by
    by_contra hn
    have he := hJ.2.2.2 true hn
    linarith
  rw [one_mul]
  have hL : (fun y : E => verticalField (y, 0) + ∑ i, ell i • partialGradient (g i) (y, 0)) =
      (fun y => ((2 : ℝ) • (coord 0).smulRight (e 0)) y + (-ell false) • e 0) := by
    funext y
    have hg (i : Bool) : partialGradient (g i) (y, 0) = gradient (parabolaConstraint i) y := rfl
    simp only [hg, Fintype.sum_bool, parabola_gradient, htrue, Bool.false_eq_true, ite_false,
      ite_true, one_smul, verticalField, smul_apply, smulRight_apply, smul_smul]
    change e 1 + ((2 * y 0) • e 0 - e 1 + ell false • (-e 0)) =
      (2 * y 0) • e 0 + (-ell false) • e 0
    simp only [smul_neg, neg_smul]
    abel
  have hD : fderiv ℝ (fun y : E => verticalField (y, 0) +
      ∑ i, ell i • partialGradient (g i) (y, 0)) 0 = (2 : ℝ) • (coord 0).smulRight (e 0) := by
    rw [hL]
    exact ((((2 : ℝ) • (coord 0).smulRight (e 0))).hasFDerivAt.add_const
      ((-ell false) • e 0)).fderiv
  dsimp only
  rw [hD]
  have he : LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
      ((2 : ℝ) • (coord 0).smulRight (e 0)).toLinearMap = basePrimalMatrix := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [basePrimalMatrix, LinearMap.toMatrix_apply, EuclideanSpace.basisFun_apply,
        Matrix.diagonal_apply]
  rw [he]
  exact parabola_signed_det J hin


private theorem parabola_criticalCone_not_subspace :
    ¬∃ S : Submodule ℝ E, ConvexAnalysis.criticalConeAt parabolaFeasible 0
      (-verticalField (0, 0)) = (S : Set E) := by
  rw [parabola_criticalCone]
  rintro ⟨S, hS⟩
  have h : e 0 ∈ S := by
    rw [← SetLike.mem_coe, ← hS]
    simp
  have hn : -e 0 ∈ S := S.neg_mem h
  rw [← SetLike.mem_coe, ← hS] at hn
  norm_num at hn

private theorem parabola_degenerate :
    ¬IsNondegenerateVISolution parabolaFeasible (fun x => verticalField (x, 0)) 0 := by
  have hK : Convex ℝ parabolaFeasible := by
    have he : parabolaFeasible = ⋂ i, {x ∈ (univ : Set E) | parabolaConstraint i x ≤ 0} := by
      ext x
      simp [parabolaFeasible]
    rw [he]
    exact convex_iInter fun i => (parabola_convex i).convex_le 0
  have hs := (parabola_solution 0 0).mpr rfl
  exact mt ((isNondegenerateVISolution_iff_criticalConeAt_submodule hK hs).1.mp)
    parabola_criticalCone_not_subspace

/-- **Corollary 5.4.14** of [facchinei2003finite] fails with its printed
field-Jacobian range premise. The field is constant and the feasible set
is the epigraph of a square over a half-line. The unique solution branch
is constant, and its critical cone is a ray. -/
theorem counterexample_5_4_14_field_jacobian_range :
    ∃ (g : Bool → E → ℝ) (F : Q → E) (u : E → E),
      let K : Set E := {x | ∀ i, g i x ≤ 0}
      let C := ConvexAnalysis.criticalConeAt K 0 (-F (0, 0))
      let Jx := fderiv ℝ (fun x => F (x, 0)) (0 : E)
      let Jp := fderiv ℝ (fun p => F (0, p)) (0 : E)
      ContDiff ℝ 1 F ∧
      (∀ i, ContDiff ℝ 2 (g i) ∧ ConvexOn ℝ univ (g i)) ∧
      (∃ d : E, ∀ i, g i 0 = 0 → ⟪gradient (g i) 0, d⟫ < 0) ∧
      IsInequalityCRCQPoint g 0 ∧ definition_5_4_11 (fun i q => g i q.1) F 0 0 ∧
      u 0 = 0 ∧ ContDiff ℝ 1 u ∧ DifferentiableAt ℝ u 0 ∧
      (∀ p x, IsVariationalInequalitySolution (fun y => F (y, p)) 0 0 K x ↔ x = u p) ∧
      Jx '' C ⊆ range Jp ∧
      (¬∃ S : Submodule ℝ E, C = (S : Set E)) ∧
      ¬IsNondegenerateVISolution K (fun x => F (x, 0)) 0 := by
  refine ⟨parabolaConstraint, verticalField, fun _ => 0, contDiff_const,
    fun i => ⟨parabola_smooth i, parabola_convex i⟩, parabola_mfcq, parabola_crcq,
    parabola_scoc, rfl, contDiff_const, differentiableAt_const _, parabola_solution, ?_, ?_⟩
  · change (fderiv ℝ (fun _ : E => e 1) 0) '' _ ⊆ range (fderiv ℝ (fun _ : E => e 1) 0)
    rw [fderiv_const_apply]
    rintro _ ⟨v, _, rfl⟩
    exact ⟨v, rfl⟩
  · exact ⟨parabola_criticalCone_not_subspace, parabola_degenerate⟩

end

end FacchineiPang.Chapter05
