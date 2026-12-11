/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Calculus.FDeriv.PiecewiseSmooth
import Numlib.Analysis.InnerProductSpace.Projection.ParametricSupport
import Numlib.Optimization.Constrained.ParametricAVI
import NumlibSurface.Texts.FacchineiPang.Chapter04.Section05.PiecewiseSmooth
import NumlibSurface.Texts.FacchineiPang.Chapter05.Section04.StrongCoherentOrientation

/-!
# The directional AVI does not characterize Fréchet differentiability

Equation (5.4.25) in the printed Theorem 5.4.13 uses the directional
critical set. The scalar positive-part solution branch solves that AVI
in every direction, although the branch is not differentiable at zero.
-/

open Constrained ContinuousLinearMap Filter InnerProductSpace Matrix Set Topology
open scoped Matrix RealInnerProductSpace

namespace FacchineiPang.Chapter05

local notation "E" => EuclideanSpace ℝ (Fin 1)

private noncomputable def unitDir : E := EuclideanSpace.single 0 1

@[simp] private theorem unitDir_apply : unitDir 0 = 1 := by simp [unitDir]

private noncomputable def constraintMap : E →L[ℝ] ℝ := toDual ℝ E (-unitDir)

private noncomputable def constraint (_ : Unit) (q : E × E) : ℝ := constraintMap q.1

private theorem constraintMap_apply (x : E) : constraintMap x = -x 0 := by
  rw [constraintMap, toDual_apply_apply, inner_neg_left]
  simp [unitDir, EuclideanSpace.inner_single_left]

private theorem constraint_contDiff (i : Unit) : ContDiff ℝ 2 (constraint i) :=
  constraintMap.contDiff.comp contDiff_fst

private theorem constraint_convexOn (i : Unit) (p : E) :
    ConvexOn ℝ univ (fun x ↦ constraint i (x, p)) := by
  refine ⟨convex_univ, fun x _ y _ a b _ _ _ ↦ le_of_eq ?_⟩
  change constraintMap (a • x + b • y) = a • constraintMap x + b • constraintMap y
  rw [map_add, map_smul, map_smul]

private theorem constraintGradient (i : Unit) (q : E × E) :
    partialGradient (constraint i) q = -unitDir := by
  change gradient (⇑constraintMap) q.1 = _
  rw [gradient, constraintMap.fderiv]
  exact (toDual ℝ E).symm_apply_apply _

private theorem constraint_jointCRCQ : IsJointInequalityCRCQPoint constraint ((0, 0) : E × E) := by
  refine ⟨fun _ ↦ constraintMap.map_zero |>.le, Eventually.of_forall fun q J _ ↦ ?_⟩
  have he : (fun i : J ↦ partialGradient (constraint i) q) =
      fun i : J ↦ partialGradient (constraint i) (0, 0) :=
    funext fun i ↦ (constraintGradient i q).trans (constraintGradient i (0, 0)).symm
  rw [he]

private theorem constraint_mfcq :
    IsMFCQPoint (fun (_ : Fin 0) (_ : E) ↦ 0) (fun i x ↦ constraint i (x, 0)) (0 : E) := by
  apply isMFCQPoint_iff_direction.mpr
  refine ⟨⟨fun i ↦ i.elim0, fun _ ↦ constraintMap.map_zero |>.le⟩,
    linearIndependent_empty_type, unitDir, fun i ↦ i.elim0, fun i _ ↦ ?_⟩
  change fderiv ℝ (⇑constraintMap) 0 unitDir < 0
  rw [constraintMap.fderiv, constraintMap_apply, unitDir_apply]
  norm_num

private noncomputable def fieldMap : E × E →L[ℝ] E :=
  ContinuousLinearMap.fst ℝ E E - ContinuousLinearMap.snd ℝ E E

@[simp] private theorem fieldMap_apply (q : E × E) : fieldMap q = q.1 - q.2 := rfl

private theorem identity_primal_scoC :
    definition_5_4_11 constraint (⇑fieldMap) (0 : E) (0 : E) := by
  classical
  unfold definition_5_4_11 HasStrongCoherentOrientation
  refine ⟨1, Or.inl rfl, fun J ell _ ↦ ?_⟩
  rw [one_mul]
  have hf : fderiv ℝ (fun y : E ↦ fieldMap (y, 0) +
      ∑ i, ell i • partialGradient (constraint i) (y, 0)) 0 = ContinuousLinearMap.id ℝ E := by
    have he : (fun y : E ↦ fieldMap (y, 0) +
        ∑ i, ell i • partialGradient (constraint i) (y, 0)) =
        fun y ↦ y + (∑ i : Unit, ell i • (-unitDir)) := by
      funext y
      simp [constraintGradient]
    rw [he]
    exact ((hasFDerivAt_id (0 : E)).add_const _).fderiv
  dsimp only []
  rw [hf]
  let G : Matrix J (Fin 1) ℝ := fun _ _ ↦ -1
  have hK : signedKKTMatrix (J := J)
      (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis
        (ContinuousLinearMap.id ℝ E).toLinearMap)
      (fun i ↦ partialGradient (constraint i) (0, 0)) = Matrix.fromBlocks 1 Gᵀ (-G) 0 := by
    have hG : (fun (i : J) (j : Fin 1) ↦ partialGradient (constraint i) (0, 0) j) = G := by
      funext i j
      fin_cases j
      rw [constraintGradient]
      change -(unitDir 0) = -1
      rw [unitDir_apply]
    simp only [signedKKTMatrix, hG]
    let b := (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis
    change Matrix.fromBlocks (LinearMap.toMatrix b b LinearMap.id) Gᵀ (-G) 0 =
      Matrix.fromBlocks 1 Gᵀ (-G) 0
    rw [LinearMap.toMatrix_id]
  rw [hK, Matrix.det_fromBlocks_one₁₁, Matrix.neg_mul, zero_sub, neg_neg]
  rcases isEmpty_or_nonempty J with hJ | hJ
  · let : IsEmpty J := hJ
    simpa only [Matrix.det_isEmpty] using (zero_lt_one : (0 : ℝ) < 1)
  · let : Unique J := uniqueOfSubsingleton (Classical.choice hJ)
    rw [Matrix.det_unique, Matrix.mul_apply, Fin.sum_univ_one]
    change 0 < (-1 : ℝ) * (-1)
    norm_num

private noncomputable def branch (p : E) : E := max (p 0) 0 • unitDir

@[simp] private theorem branch_apply (p : E) : branch p 0 = max (p 0) 0 := by
  simp [branch, PiLp.smul_apply]

private theorem branch_zero : branch 0 = 0 := by simp [branch]

private theorem branch_eq_self {p : E} (hp : 0 ≤ p 0) : branch p = p := by
  ext i
  fin_cases i
  change branch p 0 = p 0
  rw [branch_apply, max_eq_left hp]

private theorem branch_eq_zero {p : E} (hp : p 0 ≤ 0) : branch p = 0 := by
  simp [branch, max_eq_right hp]

private theorem branch_piecewiseC1 : FacchineiPang.Chapter04.definition_4_5_1 univ branch 0 := by
  let B (i : Fin 2) : E → E := if i = 0 then id else fun _ ↦ 0
  have hB : Continuous branch :=
    (((EuclideanSpace.proj 0 : E →L[ℝ] ℝ).continuous).max continuous_const).smul continuous_const
  refine ⟨hB.continuousOn, univ, Subset.rfl, isOpen_univ, mem_univ _, 2, by decide, B, ?_⟩
  refine ⟨⟨hB.continuousOn, fun p _ ↦ ?_⟩, fun i ↦ ?_⟩
  · rcases le_total 0 (p 0) with hp | hp
    · exact ⟨0, by simp [activePieces, B, branch_eq_self hp]⟩
    · exact ⟨1, by simp [activePieces, B, branch_eq_zero hp]⟩
  · by_cases hi : i = 0
    · simp only [B, hi, ite_true]
      exact contDiff_id.contDiffOn
    · simp only [B, hi, ite_false]
      exact contDiff_const.contDiffOn

private theorem branch_right (d : E) : HasRightLineDerivAt branch (branch d) 0 d := by
  apply hasRightLineDerivAt_iff_tendsto.mpr
  apply tendsto_const_nhds.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht₀ : 0 < t := ht
  have he : branch (t • d) = t • branch d := by
    change max ((t • d) 0) 0 • unitDir = t • (max (d 0) 0 • unitDir)
    rw [PiLp.smul_apply, smul_eq_mul, smul_smul, mul_max_of_nonneg (d 0) 0 ht₀.le, mul_zero]
  rw [rightLineSlope, zero_add, branch_zero, sub_zero, he, inv_smul_smul₀ ht₀.ne']

private theorem branch_not_differentiable : ¬ DifferentiableAt ℝ branch 0 := by
  intro h
  let D := fderiv ℝ branch 0
  have he (d : E) : D d = branch d :=
    ((h.hasFDerivAt.hasRightLineDerivAt d).derivWithin (uniqueDiffWithinAt_Ici 0)).symm.trans
      ((branch_right d).derivWithin (uniqueDiffWithinAt_Ici 0))
  have h₁ : D unitDir = unitDir :=
    (he unitDir).trans (branch_eq_self (by simp))
  have h₂ : D (-unitDir) = 0 :=
    (he (-unitDir)).trans (branch_eq_zero (by simp))
  rw [map_neg, h₁] at h₂
  have hh := congrArg (fun x : E ↦ x 0) h₂
  simp at hh

private theorem constraint_feasible (p x : E) :
    x ∈ parametricInequalityFeasible constraint p ↔ 0 ≤ x 0 := by
  change (∀ i : Unit, constraint i (x, p) ≤ 0) ↔ _
  simp only [constraint, constraintMap_apply, neg_nonpos, forall_const]

private theorem halfline_variational (p x : E) :
    IsVariationalInequalitySolution (fun y ↦ fieldMap (y, p)) 0 0
      (parametricInequalityFeasible constraint p) x ↔ x = branch p := by
  have hB : IsVariationalInequalitySolution (fun y ↦ fieldMap (y, p)) 0 0
      (parametricInequalityFeasible constraint p) (branch p) := by
    apply isVariationalInequalitySolution_zero_zero_iff.mpr
    refine ⟨(constraint_feasible p _).mpr (by simp), fun v hv ↦ ?_⟩
    have hv₀ := (constraint_feasible p v).mp hv
    simp only [fieldMap_apply, PiLp.inner_apply, Real.inner_apply, Fin.sum_univ_one,
      PiLp.sub_apply, branch_apply]
    rcases le_total (p 0) 0 with hp | hp
    · rw [max_eq_right hp, zero_sub, sub_zero]
      exact mul_nonneg (neg_nonneg.mpr hp) hv₀
    · simp only [max_eq_left hp, sub_self, zero_mul, le_refl]
  refine ⟨fun h ↦ IsVariationalInequalitySolution.unique one_pos ?_ h hB, fun h ↦ h.symm ▸ hB⟩
  intro x y
  simp only [fieldMap_apply, sub_sub_sub_cancel_right, real_inner_self_eq_norm_sq, one_mul]
  exact le_rfl

private theorem constraintParameterDerivative (i : Unit) (d : E) :
    fderiv ℝ (constraint i) ((0, 0) : E × E) (0, d) = 0 := by
  change fderiv ℝ (⇑(constraintMap.comp (ContinuousLinearMap.fst ℝ E E))) (0, 0) (0, d) = 0
  rw [ContinuousLinearMap.fderiv]
  exact constraintMap.map_zero

private theorem directional_set_halfline (d : E) :
    directionalCriticalPrimalSet {i | constraint i ((0, 0) : E × E) = 0}
      (fun i ↦ partialGradient (constraint i) (0, 0))
      (fun i ↦ fderiv ℝ (constraint i) ((0, 0) : E × E) (0, d)) (fieldMap (0, 0)) =
    parametricInequalityFeasible constraint d := by
  have he : directionalLinearizedFeasible {i | constraint i ((0, 0) : E × E) = 0}
      (fun i ↦ partialGradient (constraint i) (0, 0))
      (fun i ↦ fderiv ℝ (constraint i) ((0, 0) : E × E) (0, d)) =
      parametricInequalityFeasible constraint d := by
    ext v
    change (∀ i : Unit, constraint i (0, 0) = 0 →
      ⟪partialGradient (constraint i) (0, 0), v⟫ + fderiv ℝ (constraint i) (0, 0) (0, d) ≤ 0) ↔ _
    simp only [constraintGradient, constraintParameterDerivative, add_zero]
    change (∀ i : Unit, constraint i (0, 0) = 0 → constraintMap v ≤ 0) ↔ _
    simp only [constraint, map_zero, forall_const]
    rw [constraint_feasible, constraintMap_apply, neg_nonpos]
  ext v
  rw [directionalCriticalPrimalSet]
  change (_ ∧ _) ↔ _
  rw [he]
  refine ⟨And.left, fun hv ↦ ⟨hv, ?_⟩⟩
  exact fun w _ ↦ by simp

private theorem derivative_field_with_multiplier (ell : EuclideanSpace ℝ Unit) :
    fderiv ℝ (fun q ↦ fieldMap q + ∑ i, ell i • partialGradient (constraint i) q)
      ((0, 0) : E × E) = fieldMap := by
  have he : (fun q ↦ fieldMap q + ∑ i, ell i • partialGradient (constraint i) q) =
      fun q ↦ fieldMap q + ∑ i : Unit, ell i • (-unitDir) := by
    funext q
    simp only [constraintGradient]
  rw [he]
  exact (fieldMap.hasFDerivAt.add_const _).fderiv

/-- This branch satisfies the printed clause (c) of Theorem 5.4.13 for
every direction and every multiplier. It satisfies MFCQ, joint CRCQ,
and SCOC at zero, yet is not Fréchet differentiable there. -/
theorem counterexample_5_4_13_printed_c :
    ∃ (g : Unit → E × E → ℝ) (F : E × E → E) (u : E → E),
      (∀ i, ContDiff ℝ 2 (g i)) ∧
      (∀ i p, ConvexOn ℝ univ (fun x ↦ g i (x, p))) ∧ ContDiff ℝ 1 F ∧
      IsMFCQPoint (fun (_ : Fin 0) (_ : E) ↦ 0) (fun i x ↦ g i (x, 0)) (0 : E) ∧
      IsJointInequalityCRCQPoint g ((0, 0) : E × E) ∧ definition_5_4_11 g F 0 0 ∧
      u 0 = 0 ∧ FacchineiPang.Chapter04.definition_4_5_1 univ u 0 ∧
      (∀ p x, IsVariationalInequalitySolution (fun y ↦ F (y, p)) 0 0
        (parametricInequalityFeasible g p) x ↔ x = u p) ∧
      (∀ d, HasRightLineDerivAt u (u d) 0 d) ∧
      (∀ (d : E) (ell : EuclideanSpace ℝ Unit) (v : E),
        IsVariationalInequalitySolution
          (fun w ↦ fderiv ℝ (fun q ↦ F q + ∑ i, ell i • partialGradient (g i) q) (0, 0) (w, d))
          0 0 (directionalCriticalPrimalSet {i | g i (0, 0) = 0}
            (fun i ↦ partialGradient (g i) (0, 0))
            (fun i ↦ fderiv ℝ (g i) (0, 0) (0, d)) (F (0, 0))) v ↔ v = u d) ∧
      ¬ DifferentiableAt ℝ u 0 := by
  refine ⟨constraint, fieldMap, branch, constraint_contDiff, fun i p ↦ constraint_convexOn i p,
    fieldMap.contDiff, constraint_mfcq, constraint_jointCRCQ, identity_primal_scoC, branch_zero,
    branch_piecewiseC1, halfline_variational, branch_right, ?_, branch_not_differentiable⟩
  intro d ell v
  rw [directional_set_halfline, derivative_field_with_multiplier]
  exact halfline_variational d v

end FacchineiPang.Chapter05
