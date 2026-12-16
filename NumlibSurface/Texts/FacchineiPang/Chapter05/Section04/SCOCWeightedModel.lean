/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Sensitivity.WeightedCriticalInvertibility
import Numlib.Optimization.Constrained.LagrangianJacobian
import NumlibSurface.Texts.FacchineiPang.Chapter04.Section03.NormalInjective
import NumlibSurface.Texts.FacchineiPang.Chapter05.Section04.LocalWeightedProjection
import NumlibSurface.Texts.FacchineiPang.Chapter05.Section04.SCOCNormalMap

/-!
# The weighted normal model of a smooth constrained variational inequality
-/

open AffineVI Constrained ContinuousLinearMap ConvexAnalysis Filter InnerProductSpace Set
open scoped Topology

namespace FacchineiPang.Chapter05

variable {m n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "M" => EuclideanSpace ℝ (Fin m)

private noncomputable def activeInequalityRows (g : Fin m → E → ℝ) (x : E) :
    Finset (Fin m) := Finset.univ.filter (fun i => g i x = 0)

private theorem coe_activeInequalityRows (g : Fin m → E → ℝ) (x : E) :
    (activeInequalityRows g x : Set (Fin m)) = activeSet g x := by
  ext i
  simp [activeInequalityRows, mem_activeSet]

/-- The fixed-parameter Lagrangian Jacobian in the Euclidean coordinate
basis, as used in the SCOC. -/
noncomputable def fixedInequalityLagrangianJacobian
    (F : E → E) (g : Fin m → E → ℝ) (x : E) (ell : M) : Matrix (Fin n) (Fin n) ℝ :=
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  LinearMap.toMatrix b b (fderiv ℝ (fun y => F y + ∑ j, ell j • gradient (g j) y) x).toLinearMap

private theorem bestApprox_inequalityFeasible_eq_of_isSolution
    {F : E → E} {g : Fin m → E → ℝ} {x : E} (hg : ∀ j, Continuous (g j))
    (hcv : ∀ j, ConvexOn ℝ univ (g j))
    (hx : IsVariationalInequalitySolution F 0 0 (inequalityFeasible g) x) :
    bestApprox (inequalityFeasible g) (x - F x) = x := by
  let K := inequalityFeasible g
  have hK : K = ⋂ j, {y | g j y ≤ 0} := by ext y; simp [K, inequalityFeasible]
  have hcl : IsClosed K := by
    rw [hK]
    exact isClosed_iInter fun j => isClosed_le (hg j) continuous_const
  have hc : Convex ℝ K := by
    rw [hK]
    exact convex_iInter fun j => by simpa using (hcv j).convex_le 0
  exact (sub_eq_zero.mp ((isVariationalInequalitySolution_iff_naturalMap_eq_zero
    ⟨x, hx.1⟩ hcl hc).mp hx)).symm

private theorem hasBouligandDerivativeAt_normalMap_of_projector {K : Set E}
    {F D : E → E} (z : E) (hP : HasBouligandDerivativeAt (bestApprox K) D z)
    (hF : ContDiffAt ℝ 1 F (bestApprox K z)) :
    HasBouligandDerivativeAt (variationalInequalityNormalMap K F)
      (directionalNormalModel (fderiv ℝ F (bestApprox K z)).toLinearMap D) z := by
  let S := bestApprox K
  let A := fderiv ℝ F (S z)
  let L : E × E →L[ℝ] E := fst ℝ E E + snd ℝ E E
  have hStrict := (hF.hasStrictFDerivAt_fderiv one_ne_zero).sub (hasStrictFDerivAt_id (S z))
  have hG := hStrict.hasStrongBouligandDerivativeAt.1.comp hP
  have hId := (hasStrictFDerivAt_id z).hasStrongBouligandDerivativeAt.1
  have hSum := L.hasStrictFDerivAt.hasStrongBouligandDerivativeAt.1.comp (hG.prodMk hId)
  have he : (fun y => L ((F ∘ S) y - S y, y)) = variationalInequalityNormalMap K F := by
    funext y
    change F (S y) - S y + y = F (S y) + y - S y
    abel
  have hD : (fun d => L (A (D d) - D d, d)) = directionalNormalModel A.toLinearMap D := by
    funext d
    change A (D d) - D d + d = A (D d) + d - D d
    abel
  convert hSum using 1
  · exact he.symm
  · exact hD.symm

private theorem polyhedral_homogeneous_gradientCone {g : Fin m → E → ℝ} {x : E}
    (a : E) :
    Polyhedral ({d : E | ∀ j ∈ activeSet g x, fderiv ℝ (g j) x d ≤ 0}
      ∩ {d | inner ℝ d a = 0}) := by
  apply Polyhedral.inter
  · rw [show {d : E | ∀ j ∈ activeSet g x, fderiv ℝ (g j) x d ≤ 0} =
      ⋂ j : activeSet g x, {d | fderiv ℝ (g j.1) x d ≤ 0} by
        ext d
        simp only [mem_ofPred_eq, mem_iInter]
        exact ⟨fun h j => h j j.2, fun h j hj => h ⟨j, hj⟩⟩]
    exact polyhedral_iInter fun j => polyhedral_halfSpace (fderiv ℝ (g j.1) x).toLinearMap 0
  · exact (polyhedral_singleton (0 : ℝ)).comap ((innerₗ E).flip a)

/-- The weighted ordinary Bouligand model used in **Theorem 5.4.12(a)** of
[facchinei2003finite]. MFCQ supplies projection multipliers, and CRCQ
identifies the projector derivative with every base multiplier's metric
on the same polyhedral critical cone. -/
theorem theorem_5_4_12_weighted_directional_model_of_local_c2
    {F : E → E} {g : Fin m → E → ℝ} {x : E}
    (hF : ContDiffAt ℝ 1 F x)
    (hgc : ∀ j, Continuous (g j)) (hg : ∀ j, ContDiffAt ℝ 2 (g j) x)
    (hcv : ∀ j, ConvexOn ℝ univ (g j))
    (hx : IsVariationalInequalitySolution F 0 0 (inequalityFeasible g) x)
    (hM : IsMFCQPoint (fun (_ : Fin 0) (_ : E) => 0) g x)
    (hCRC : IsInequalityCRCQPoint g x) :
    let K := inequalityFeasible g
    let z := x - F x
    let D := bouligandDerivative (bestApprox K) z
    let A := (fderiv ℝ F x).toLinearMap
    let I : Finset (Fin m) := Finset.univ.filter (fun j => g j x = 0)
    ∃ C : PointedCone ℝ E,
      (C : Set E) = criticalConeAt K x (-F x) ∧ Polyhedral (C : Set E) ∧
      posTangentConeAt K x = directionalLinearizedFeasible I (fun j => gradient (g j) x)
        (fun _ => 0) ∧
      HasBouligandDerivativeAt (variationalInequalityNormalMap K F)
        (directionalNormalModel A D) z ∧
      (inequalityMultiplierSet I (fun j => gradient (g j) x) (F x)).Nonempty ∧
      ∀ ell ∈ inequalityMultiplierSet I (fun j => gradient (g j) x) (F x),
        let G := projectionNewtonMetric g Finset.univ x (WithLp.toLp 2 (fun j => ell j))
        G.IsCoercive ∧ (∀ v, IsVariationalInequalitySolution G 0 v (C : Set E) (D v)) ∧
          (fixedInequalityLagrangianJacobian F g x ell).toEuclideanLin = A + G - 1 := by
  classical
  dsimp only
  let K := inequalityFeasible g
  let z := x - F x
  let I := activeInequalityRows g x
  let a (j : Fin m) := gradient (g j) x
  have hp : bestApprox K z = x :=
    bestApprox_inequalityFeasible_eq_of_isSolution hgc hcv hx
  have hK : K = ⋂ j, {y | g j y ≤ 0} := by ext y; simp [K, inequalityFeasible]
  have hc : Convex ℝ K := by
    rw [hK]
    exact convex_iInter fun j => by simpa using (hcv j).convex_le 0
  have hgd (j : Fin m) : DifferentiableAt ℝ (g j) x := (hg j).differentiableAt (by decide)
  have hCRC' : IsInequalityCRCQPoint g (bestApprox K z) := hp.symm ▸ hCRC
  have hg' (j : Fin m) : ContDiffAt ℝ 2 (g j) (bestApprox K z) := hp.symm ▸ hg j
  have hM' : IsMFCQPoint (fun (i : Fin 0) (_ : E) => i.elim0) g (bestApprox K z) := by
    have he : (fun (i : Fin 0) (_ : E) => i.elim0 : Fin 0 → E → ℝ) = fun _ _ => 0 :=
      funext fun i => i.elim0
    rw [hp, he]
    exact hM
  obtain ⟨hD, hmult, hVI⟩ := hasBouligandDerivativeAt_bestApprox_and_weighted_vi_of_local_c2
    hgc hcv hg' hM' hCRC'
  have hprojCone : projectionCriticalCone K z = criticalConeAt K x (-F x) := by
    rw [projectionCriticalCone, hp]
    congr 1
    dsimp [z]
    abel
  have hTan := posTangentConeAt_inequalityFeasible_eq_of_isMFCQPoint
    hgd hM
  have hTan' : posTangentConeAt K x =
      directionalLinearizedFeasible I a (fun _ => 0) := by
    rw [hTan]
    ext d
    simp only [directionalLinearizedFeasible, mem_ofPred_eq, add_zero, a, inner_gradient_left]
    rw [show (I : Set (Fin m)) = activeSet g x from coe_activeInequalityRows g x]
  obtain ⟨T, _, hT⟩ := exists_isClosed_pointedCone_eq_posTangentConeAt hc hx.1
  let C := T ⊓ PointedCone.ofSubmodule (LinearMap.ker ((innerₗ E).flip (-F x)))
  have hC : (C : Set E) = criticalConeAt K x (-F x) := by
    rw [criticalConeAt, hT]
    rfl
  have hCpoly : Polyhedral (C : Set E) := by
    rw [hC, criticalConeAt, hTan]
    exact polyhedral_homogeneous_gradientCone (-F x)
  have hNormal := hasBouligandDerivativeAt_normalMap_of_projector z hD
    (hp.symm ▸ hF)
  rw [hp] at hNormal
  have hMultiplier (ell : M) : ell ∈ inequalityMultiplierSet I a (F x) ↔
      (fun i => ell i) ∈ projectionMultiplierSet g z := by
    change ((∀ j, 0 ≤ ell j) ∧ (∀ j ∉ (I : Set (Fin m)), ell j = 0) ∧
      F x + ∑ j, ell j • a j = 0) ↔ _
    rw [projectionMultiplierSet, hp, coe_activeInequalityRows]
    change (_ ∧ _ ∧ (F x + ∑ j, ell j • a j = 0)) ↔
      (_ ∧ _ ∧ (∑ j, ell j • a j = z - x))
    rw [show z - x = -F x by dsimp [z]; abel, add_eq_zero_iff_eq_neg']
  obtain ⟨ell₀, hell₀⟩ := hmult
  have hne : (inequalityMultiplierSet I a (F x)).Nonempty :=
    ⟨WithLp.toLp 2 ell₀, (hMultiplier _).mpr hell₀⟩
  change ∃ C : PointedCone ℝ E, _ ∧ _ ∧ posTangentConeAt K x =
    directionalLinearizedFeasible I a (fun _ => 0) ∧ _
  refine ⟨C, hC, hCpoly, hTan', hNormal, hne, fun ell hell => ?_⟩
  let G := projectionNewtonMetric g Finset.univ x (WithLp.toLp 2 (fun j => ell j))
  have hMetric : G.IsCoerciveWith 1 := projectionNewtonMetric_isCoerciveWith_one_of_contDiffAt
    hcv _ _ hg _ (fun j => hell.1 j)
  refine ⟨⟨1, one_pos, hMetric⟩, fun v => ?_, ?_⟩
  · have h := hVI (fun i => ell i) ((hMultiplier ell).mp hell) v
    change IsVariationalInequalitySolution
      (fun w => projectionNewtonMetric g Finset.univ (bestApprox K z)
        (WithLp.toLp 2 (fun j => ell j)) w - v) 0 0 (projectionCriticalCone K z)
      (bouligandDerivative (bestApprox K) z v) at h
    rw [hp, hprojCone, ← hC] at h
    simpa only [IsVariationalInequalitySolution, Pi.zero_apply, add_zero, sub_zero,
      inner_sub_left, inner_zero_left, sub_nonneg, G] using h
  · rw [fixedInequalityLagrangianJacobian, Matrix.toEuclideanLin_eq_toLin_orthonormal,
      Matrix.toLin_toMatrix]
    exact fderiv_inequalityLagrangian_eq_add_projectionNewtonMetric_sub_one
      (hF.differentiableAt one_ne_zero) hg (fun i => ell i)

/-- The weighted normal model under globally C² constraints. -/
theorem theorem_5_4_12_weighted_directional_model
    {F : E → E} {g : Fin m → E → ℝ} {x : E}
    (hF : ContDiffAt ℝ 1 F x)
    (hg : ∀ j, ContDiff ℝ 2 (g j)) (hcv : ∀ j, ConvexOn ℝ univ (g j))
    (hx : IsVariationalInequalitySolution F 0 0 (inequalityFeasible g) x)
    (hM : IsMFCQPoint (fun (_ : Fin 0) (_ : E) => 0) g x)
    (hCRC : IsInequalityCRCQPoint g x) :
    let K := inequalityFeasible g
    let z := x - F x
    let D := bouligandDerivative (bestApprox K) z
    let A := (fderiv ℝ F x).toLinearMap
    let I : Finset (Fin m) := Finset.univ.filter (fun j => g j x = 0)
    ∃ C : PointedCone ℝ E,
      (C : Set E) = criticalConeAt K x (-F x) ∧ Polyhedral (C : Set E) ∧
      posTangentConeAt K x = directionalLinearizedFeasible I (fun j => gradient (g j) x)
        (fun _ => 0) ∧
      HasBouligandDerivativeAt (variationalInequalityNormalMap K F)
        (directionalNormalModel A D) z ∧
      (inequalityMultiplierSet I (fun j => gradient (g j) x) (F x)).Nonempty ∧
      ∀ ell ∈ inequalityMultiplierSet I (fun j => gradient (g j) x) (F x),
        let G := projectionNewtonMetric g Finset.univ x (WithLp.toLp 2 (fun j => ell j))
        G.IsCoercive ∧ (∀ v, IsVariationalInequalitySolution G 0 v (C : Set E) (D v)) ∧
          (fixedInequalityLagrangianJacobian F g x ell).toEuclideanLin = A + G - 1 :=
  theorem_5_4_12_weighted_directional_model_of_local_c2 hF (fun j => (hg j).continuous)
    (fun j => (hg j).contDiffAt) hcv hx hM hCRC

private theorem exists_extreme_inequalityMultiplier (I : Set (Fin m)) (a : Fin m → E) (f : E)
    (hne : (inequalityMultiplierSet I a f).Nonempty) :
    ((inequalityMultiplierSet I a f).extremePoints ℝ).Nonempty := by
  classical
  obtain ⟨l, hl⟩ := hne
  let S := Finset.univ.filter (fun i => 0 < l i)
  have hS (i : Fin m) (hi : i ∈ S) : 0 < l i := (Finset.mem_filter.mp hi).2
  obtain ⟨J, w, hJ, hw, hind, he⟩ := exists_subset_linearIndepOn_of_sum a S (fun i => l i) hS
  let ell : M := WithLp.toLp 2 (fun i => if i ∈ J then w i else 0)
  have heq (i : Fin m) : ell i = if i ∈ J then w i else 0 := rfl
  have hpos (i : Fin m) : 0 ≤ ell i := by
    rw [heq]
    split_ifs with hi
    · exact (hw i hi).le
    · exact le_rfl
  have hz (i : Fin m) (hi : i ∉ I) : ell i = 0 := by
    rw [heq, ite_eq_right]
    exact fun hj => (hS i (hJ hj)).ne' (hl.2.1 i hi)
  have hsum₁ : ∑ i ∈ J, w i • a i = ∑ i, ell i • a i := by
    calc
      _ = ∑ i ∈ J, ell i • a i := Finset.sum_congr rfl fun i hi => by rw [heq, ite_eq_left hi]
      _ = _ := Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by
        rw [heq, ite_eq_right hi, zero_smul]
  have hsum₂ : ∑ i ∈ S, l i • a i = ∑ i, l i • a i :=
    Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by
      have hn : ¬ 0 < l i := fun hp => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩)
      rw [le_antisymm (le_of_not_gt hn) (hl.1 i), zero_smul]
  have hstation : f + ∑ i, ell i • a i = 0 := by
    rw [← hsum₁, he, hsum₂]
    exact hl.2.2
  have hsupp : multiplierSupport ell = J := by
    ext i
    rw [mem_multiplierSupport, heq]
    constructor
    · exact fun hn => by
        by_contra hi
        exact hn (ite_eq_right hi)
    · intro hi
      exact (ite_eq_left hi).trans_ne (hw i hi).ne'
  refine ⟨ell, (mem_extremePoints_inequalityMultiplierSet_iff I a f ell).mpr
    ⟨⟨hpos, hz, hstation⟩, ?_⟩⟩
  rwa [hsupp]

/-- Under MFCQ, CRCQ and SCOC, the actual directional normal map in
**Theorem 5.4.12(a)** of [facchinei2003finite] is a globally Lipschitz
homeomorphism. -/
theorem theorem_5_4_12_directional_normal_model_isGloballyLipschitzHomeomorphism_of_local_c2
    (d : BrouwerDegree E) {F : E → E} {g : Fin m → E → ℝ} {x : E}
    (hF : ContDiffAt ℝ 1 F x)
    (hgc : ∀ j, Continuous (g j)) (hg : ∀ j, ContDiffAt ℝ 2 (g j) x)
    (hcv : ∀ j, ConvexOn ℝ univ (g j))
    (hx : IsVariationalInequalitySolution F 0 0 (inequalityFeasible g) x)
    (hM : IsMFCQPoint (fun (_ : Fin 0) (_ : E) => 0) g x)
    (hCRC : IsInequalityCRCQPoint g x)
    (hSCOC : HasStrongCoherentOrientation (activeSet g x)
      (fun j => gradient (g j) x) (F x) (fixedInequalityLagrangianJacobian F g x)) :
    IsGloballyLipschitzHomeomorphism
      (bouligandDerivative
        (variationalInequalityNormalMap (inequalityFeasible g) F) (x - F x)) := by
  let I := activeInequalityRows g x
  let a (j : Fin m) := gradient (g j) x
  let B := fixedInequalityLagrangianJacobian F g x
  obtain ⟨C, hC, hCpoly, hTan, hD, hne, hmod⟩ :=
    theorem_5_4_12_weighted_directional_model_of_local_c2 hF hgc hg hcv hx hM hCRC
  have hne' : (inequalityMultiplierSet I a (F x)).Nonempty := hne
  obtain ⟨ell, hext⟩ := exists_extreme_inequalityMultiplier I a (F x) hne'
  have hell := ((mem_extremePoints_inequalityMultiplierSet_iff I a (F x) ell).mp hext).1
  obtain ⟨hG, hP, hEq⟩ := hmod ell hell
  have hSCOC' : HasStrongCoherentOrientation I a (F x) B := by
    rwa [coe_activeInequalityRows]
  have hor := theorem_5_4_12_base_critical_cone_orientation I a (F x) B ell hext hSCOC' hTan
  rw [← hC] at hor
  have hi := Chapter04.theorem_4_3_1 d hCpoly ⟨0, C.zero_mem⟩ (B ell) hor
  have hs := hor.surjective_of_degree d
  have hInv := directionalNormalModel_invertibility_iff (A := (fderiv ℝ F x).toLinearMap)
    hCpoly hG hP
  rw [hD.bouligandDerivative_eq]
  refine hInv.2.2.2.mpr (hInv.2.1.mpr ?_)
  rw [← hEq]
  exact ⟨hi, hs⟩

/-- The directional normal map under globally C² constraints. -/
theorem theorem_5_4_12_directional_normal_model_isGloballyLipschitzHomeomorphism
    (d : BrouwerDegree E) {F : E → E} {g : Fin m → E → ℝ} {x : E}
    (hF : ContDiffAt ℝ 1 F x)
    (hg : ∀ j, ContDiff ℝ 2 (g j)) (hcv : ∀ j, ConvexOn ℝ univ (g j))
    (hx : IsVariationalInequalitySolution F 0 0 (inequalityFeasible g) x)
    (hM : IsMFCQPoint (fun (_ : Fin 0) (_ : E) => 0) g x)
    (hCRC : IsInequalityCRCQPoint g x)
    (hSCOC : HasStrongCoherentOrientation (activeSet g x)
      (fun j => gradient (g j) x) (F x) (fixedInequalityLagrangianJacobian F g x)) :
    IsGloballyLipschitzHomeomorphism
      (bouligandDerivative
        (variationalInequalityNormalMap (inequalityFeasible g) F) (x - F x)) :=
  theorem_5_4_12_directional_normal_model_isGloballyLipschitzHomeomorphism_of_local_c2 d hF
    (fun j => (hg j).continuous) (fun j => (hg j).contDiffAt) hcv hx hM hCRC hSCOC

end FacchineiPang.Chapter05
