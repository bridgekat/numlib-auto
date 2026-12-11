/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.InnerProductSpace.Projection.LocalFixedSelection
import Numlib.Optimization.Constrained.ProjectionChartOrientation
import NumlibSurface.Texts.FacchineiPang.Chapter04.Section06.CoherentSmoothInverse
import NumlibSurface.Texts.FacchineiPang.Chapter05.Section02.RegularityDegree
import NumlibSurface.Texts.FacchineiPang.Chapter05.Section03.NormalEquationStability
import NumlibSurface.Texts.FacchineiPang.Chapter05.Section04.SCOCWeightedModel

/-!
# Strong stability for a smooth convex inequality VI under SCOC
-/

open Constrained ConvexAnalysis Filter InnerProductSpace Metric Set
open scoped Topology

namespace FacchineiPang.Chapter05

variable {m n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "M" => EuclideanSpace ℝ (Fin m)

/-- A determinant sign for the signed KKT matrix on a fixed support block
gives the same sign for the corresponding smooth fixed-parameter normal chart. -/
theorem det_sign_of_projection_normal_chart_of_block
    {F : E → E} {g : Fin m → E → ℝ} {x : E} (hF : DifferentiableAt ℝ F x)
    (hg : ∀ i, ContDiffAt ℝ 2 (g i) x) (hcv : ∀ i, ConvexOn ℝ univ (g i))
    {J : Finset (Fin m)} {l : EuclideanSpace ℝ J}
    (hpos : ∀ j, 0 ≤ l j)
    (hind : LinearIndependent ℝ (fun j : J => gradient (g j) x))
    (hJ : (J : Set (Fin m)) ⊆ activeSet g x)
    (he : supportedGradientMap g J x l = -F x)
    {σ : ℝ} (hs : ∀ ell : M, isSCOCBlock (activeSet g x)
      (fun j => gradient (g j) x) (F x) J ell →
      0 < σ * (signedKKTMatrix (fixedInequalityLagrangianJacobian F g x ell)
        (fun j => gradient (g j) x) (J := J)).det) :
    let A := (fderiv ℝ F x).toLinearMap
    let G := projectionNewtonMetric g J x l
    let T := (supportedGradientMap g J x).toLinearMap
    let R := schurProjectionOperator G
      ⟨1, one_pos, projectionNewtonMetric_isCoerciveWith_one_of_contDiffAt hcv J x hg l hpos⟩
      T ((supportedGradientMap_injective_iff g J x).mpr hind)
    0 < σ * (1 + (A - 1) ∘ₗ R.toLinearMap).det := by
  classical
  dsimp only
  let A := (fderiv ℝ F x).toLinearMap
  let G := projectionNewtonMetric g J x l
  let T := (supportedGradientMap g J x).toLinearMap
  let w (i : Fin m) := if hi : i ∈ J then l ⟨i, hi⟩ else 0
  let ell : M := WithLp.toLp 2 w
  have hwJ (j : J) : w j = l j := dite_eq_left j.2
  have hw₀ (j : Fin m) (hj : j ∉ J) : w j = 0 := dite_eq_right hj
  have hsum : ∑ j, w j • gradient (g j) x = T l := by
    rw [← Finset.sum_subset (Finset.subset_univ J)
      (f := fun j => w j • gradient (g j) x) (fun j _ hj => by rw [hw₀ j hj, zero_smul])]
    rw [← Finset.sum_coe_sort J]
    change (∑ j : J, w j • gradient (g j) x) = supportedGradientMap g J x l
    rw [supportedGradientMap_apply]
    exact Finset.sum_congr rfl fun j _ => by rw [hwJ j]
  have hell : ell ∈
      inequalityMultiplierSet (activeSet g x) (fun j => gradient (g j) x) (F x) := by
    refine ⟨fun j => ?_, fun j hj => hw₀ j (fun h => hj (hJ h)), ?_⟩
    · change 0 ≤ w j
      dsimp only [w]
      split_ifs with hj
      · exact hpos ⟨j, hj⟩
      · exact le_rfl
    · change F x + ∑ j, w j • gradient (g j) x = 0
      rw [hsum, show T l = -F x from he, add_neg_cancel]
  have hblock : isSCOCBlock (activeSet g x) (fun j => gradient (g j) x) (F x) J ell :=
    ⟨hJ, hind, hell, hw₀⟩
  have hMetric := projectionNewtonMetric_univ_eq_supported g x l w hwJ hw₀
  let B := fixedInequalityLagrangianJacobian F g x ell
  have hL : B.toEuclideanLin = A + G - 1 := by
    dsimp only [B, fixedInequalityLagrangianJacobian]
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.toLin_toMatrix]
    have h := fderiv_inequalityLagrangian_eq_add_projectionNewtonMetric_sub_one
      hF hg w
    rw [hMetric] at h
    exact h
  have hSigned := hs ell hblock
  rw [← projectionSaddleOperator_det_eq_signedKKTMatrix g x B, hL] at hSigned
  have hG : G.IsCoercive :=
    ⟨1, one_pos, projectionNewtonMetric_isCoerciveWith_one_of_contDiffAt hcv J x hg l hpos⟩
  have hGs : G.IsSymmetric := by
    intro u v
    simp only [G, projectionNewtonMetric, LinearMap.add_apply, LinearMap.id_apply,
      LinearMap.sum_apply, LinearMap.smul_apply, inner_add_left, inner_add_right,
      sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right, add_right_inj]
    exact Finset.sum_congr rfl fun j _ => congrArg (fun t : ℝ => l j * t)
      (Optimization.hessianOperator_isSymmetric (hg j) u v)
  obtain ⟨hdet, hratio⟩ := projectionNormalChart_det_mul_projectionSaddleOperator_det
    A G hG hGs T ((supportedGradientMap_injective_iff g J x).mpr hind)
  rw [← hratio, ← mul_assoc] at hSigned
  exact pos_of_mul_pos_left hSigned hdet.le

/-- SCOC fixes the sign of the determinant of a smooth supported normal
chart with the feasible-set parameter held fixed. -/
theorem det_sign_of_projection_normal_chart
    {F : E → E} {g : Fin m → E → ℝ} {x : E} (hF : DifferentiableAt ℝ F x)
    (hg : ∀ i, ContDiffAt ℝ 2 (g i) x) (hcv : ∀ i, ConvexOn ℝ univ (g i))
    {J : Finset (Fin m)} {l : EuclideanSpace ℝ J}
    (hpos : ∀ j, 0 ≤ l j)
    (hind : LinearIndependent ℝ (fun j : J => gradient (g j) x))
    (hJ : (J : Set (Fin m)) ⊆ activeSet g x)
    (he : supportedGradientMap g J x l = -F x)
    {σ : ℝ} (hs : ∀ J (ell : M), isSCOCBlock (activeSet g x)
      (fun j => gradient (g j) x) (F x) J ell →
      0 < σ * (signedKKTMatrix (fixedInequalityLagrangianJacobian F g x ell)
        (fun j => gradient (g j) x) (J := J)).det) :
    let A := (fderiv ℝ F x).toLinearMap
    let G := projectionNewtonMetric g J x l
    let T := (supportedGradientMap g J x).toLinearMap
    let R := schurProjectionOperator G
      ⟨1, one_pos, projectionNewtonMetric_isCoerciveWith_one_of_contDiffAt hcv J x hg l hpos⟩
      T ((supportedGradientMap_injective_iff g J x).mpr hind)
    0 < σ * (1 + (A - 1) ∘ₗ R.toLinearMap).det :=
  det_sign_of_projection_normal_chart_of_block hF hg hcv hpos hind hJ he (hs J)

/-- Fixed-parameter strong stability in **Theorem 5.4.12(a)** of
[facchinei2003finite] for a smooth convex inequality VI. The weighted
directional model and the coherent smooth charts follow from the actual
constraint data. -/
theorem theorem_5_4_12_strongly_stable_of_mfcq_crcq_scoc_of_local_c2
    (d : BrouwerDegree E) {F : E → E} {g : Fin m → E → ℝ} {x : E}
    (hFc : Continuous F) (hF : ContDiffAt ℝ 1 F x)
    (hgc : ∀ j, Continuous (g j)) (hg : ∀ j, ContDiffAt ℝ 2 (g j) x)
    (hcv : ∀ j, ConvexOn ℝ univ (g j))
    (hx : IsVariationalInequalitySolution F 0 0 (inequalityFeasible g) x)
    (hM : IsMFCQPoint (fun (_ : Fin 0) (_ : E) => 0) g x)
    (hCRC : IsInequalityCRCQPoint g x)
    (hSCOC : HasStrongCoherentOrientation (activeSet g x)
      (fun j => gradient (g j) x) (F x) (fixedInequalityLagrangianJacobian F g x)) :
    IsVIStronglyStableSolution (inequalityFeasible g) F x := by
  classical
  let K := inequalityFeasible g
  let z := x - F x
  let P := bestApprox K
  let N := variationalInequalityNormalMap K F
  let A := fderiv ℝ F x
  have hK : K = ⋂ j, {q | g j q ≤ 0} := by ext q; simp [K, inequalityFeasible]
  have hcl : IsClosed K := by
    rw [hK]
    exact isClosed_iInter fun j => isClosed_le (hgc j) continuous_const
  have hc : Convex ℝ K := by
    rw [hK]
    exact convex_iInter fun j => by simpa using (hcv j).convex_le 0
  have hne : K.Nonempty := ⟨x, hx.1⟩
  have hp : P z = x := (sub_eq_zero.mp ((isVariationalInequalitySolution_iff_naturalMap_eq_zero
    hne hcl hc).mp hx)).symm
  have hNc : Continuous N :=
    ((hFc.comp (lipschitzWith_bestApprox hne hcl hc).continuous).add continuous_id).sub
      (lipschitzWith_bestApprox hne hcl hc).continuous
  have hNz : N z = 0 := by
    change F (P z) + z - P z = 0
    rw [hp]
    dsimp [z]
    abel
  have hCRC' : IsInequalityCRCQPoint g (P z) := hp.symm ▸ hCRC
  have hg' (j : Fin m) : ContDiffAt ℝ 2 (g j) (P z) := hp.symm ▸ hg j
  have hM' : IsMFCQPoint (fun (i : Fin 0) (_ : E) => i.elim0) g (P z) := by
    have he : (fun (i : Fin 0) (_ : E) => i.elim0 : Fin 0 → E → ℝ) = fun _ _ => 0 :=
      funext fun i => i.elim0
    rw [hp, he]
    exact hM
  obtain ⟨l, q, ⟨hl, hq⟩, hsel⟩ := exists_supportedProjectionSelection_with_derivative_of_local_c2
    hgc hcv hg' hM' hCRC'
  let I := supportedProjectionBlocks g z
  let r (j : I) (y : E) := F (q j y) + y - q j y
  have hrBase (j : I) : r j z = N z := by
    change F (q j z) + z - q j z = N z
    rw [(hq j).2.1]
    rfl
  have hrSmooth (j : I) : ContDiffAt ℝ 1 (r j) z := by
    have hb : q j z = x := (hq j).2.1.trans hp
    have hFF : ContDiffAt ℝ 1 F (q j z) := hb.symm ▸ hF
    exact ((hFF.comp z (hq j).1).add contDiffAt_id).sub (hq j).1
  have hSCOC' := hSCOC
  obtain ⟨σ, hσ, hsign⟩ := hSCOC'
  obtain ⟨τ, hτ, hτσ⟩ : ∃ τ : ℤ, (τ = 1 ∨ τ = -1) ∧ (τ : ℝ) = σ := by
    rcases hσ with rfl | rfl
    · exact ⟨1, Or.inl rfl, by norm_num⟩
    · exact ⟨-1, Or.inr rfl, by norm_num⟩
  have hrSign (j : I) : 0 < (τ : ℝ) * (fderiv ℝ (r j) z).toLinearMap.det := by
    rw [hτσ]
    have hl' := hl j
    change (j.1 : Set (Fin m)) ⊆ activeSet g (P z) ∧
      (∀ i, 0 ≤ l j i) ∧ supportedGradientMap g j.1 (P z) (l j) = z - P z at hl'
    rw [hp, show z - x = -F x by dsimp [z]; abel] at hl'
    have hind : LinearIndependent ℝ (fun i : j.1 => gradient (g i) x) := by
      have h := j.2.1
      change LinearIndependent ℝ (fun i : j.1 => gradient (g i) (P z)) at h
      rwa [hp] at h
    obtain ⟨hJ, hlpos, he⟩ := hl'
    let G := projectionNewtonMetric g j.1 x (l j)
    let T := (supportedGradientMap g j.1 x).toLinearMap
    let R := schurProjectionOperator G
      ⟨1, one_pos, projectionNewtonMetric_isCoerciveWith_one_of_contDiffAt hcv j.1 x hg (l j) hlpos⟩
      T ((supportedGradientMap_injective_iff g j.1 x).mpr hind)
    have hRq : HasFDerivAt (q j) R z := by
      let R' := schurProjectionOperator (projectionNewtonMetric g j.1 (P z) (l j))
        ⟨1, one_pos, projectionNewtonMetric_isCoerciveWith_one_of_contDiffAt hcv j.1 (P z)
          hg' (l j) (hl j).2.1⟩ (supportedGradientMap g j.1 (P z)).toLinearMap
        ((supportedGradientMap_injective_iff g j.1 (P z)).mpr j.2.1)
      have h := (hq j).2.2
      change HasFDerivAt (q j) R' z at h
      have hCongr {G G' : E →ₗ[ℝ] E} (hG : G.IsCoercive) (hG' : G'.IsCoercive)
          {T T' : EuclideanSpace ℝ j.1 →ₗ[ℝ] E}
          (hT : Function.Injective T) (hT' : Function.Injective T')
          (hG₀ : G = G') (hT₀ : T = T') :
          schurProjectionOperator G hG T hT = schurProjectionOperator G' hG' T' hT' := by
        subst G'
        subst T'
        rfl
      have hEq : R' = R := hCongr _ _ _ _ (by rw [hp]) (by rw [hp])
      exact hEq ▸ h
    have hFF : HasFDerivAt F A (q j z) :=
      ((hq j).2.1.trans hp).symm ▸ (hF.differentiableAt one_ne_zero).hasFDerivAt
    have hChart : HasFDerivAt (r j) (A.comp R + ContinuousLinearMap.id ℝ E - R) z :=
      (((hFF.comp z hRq).add (hasFDerivAt_id z)).sub hRq)
    rw [hChart.fderiv]
    have hEq : (A.comp R + ContinuousLinearMap.id ℝ E - R).toLinearMap =
        1 + (A.toLinearMap - 1) ∘ₗ R.toLinearMap := by
      apply LinearMap.ext
      intro v
      change A (R v) + v - R v = v + (A (R v) - R v)
      abel
    rw [hEq]
    exact det_sign_of_projection_normal_chart (hF.differentiableAt one_ne_zero)
      hg hcv hlpos hind hJ he hsign
  have hSmoothNear : ∀ᶠ y in 𝓝 z, ∀ j : I, ContDiffAt ℝ 1 (r j) y :=
    eventually_all.mpr fun j => (hrSmooth j).eventually (by decide)
  obtain ⟨δ, hδ, hNear⟩ := Metric.mem_nhds_iff.mp (hSmoothNear.and hsel)
  let V := ball z δ
  let e := Fintype.equivFin I
  have hf : IsPiecewiseC1WithOn N (fun j => r (e.symm j)) V := by
    refine ⟨⟨hNc.continuousOn, fun y hy => ?_⟩,
      fun j y hy => ((hNear hy).1 (e.symm j)).contDiffWithinAt⟩
    obtain ⟨j, hj⟩ := (hNear hy).2
    refine ⟨e j, ?_⟩
    change N y = r (e.symm (e j)) y
    rw [e.symm_apply_apply]
    change F (P y) + y - P y = F (q j y) + y - q j y
    exact congrArg (fun p => F p + y - p) hj
  have hmodel : Function.Bijective (bouligandDerivative N z) := by
    obtain ⟨e, he, _, _, _, _⟩ :=
      theorem_5_4_12_directional_normal_model_isGloballyLipschitzHomeomorphism_of_local_c2
        d hF hgc hg hcv hx hM hCRC hSCOC
    exact he ▸ e.bijective
  obtain ⟨W, _, hW, hzW, k₁, k₂, hL₁, hL₂⟩ :=
    Chapter04.theorem_4_6_5_local_inverse_of_coherent_charts d hf isOpen_ball (mem_ball_self hδ)
      (fun j => hrBase (e.symm j)) hτ (fun j => hrSign (e.symm j)) hmodel
  have hNs : IsEquationStronglyStableZero univ N z :=
    theorem_5_2_8_b d hNc.continuousOn hNz ⟨W, subset_univ _, hW, hzW, k₁, k₂, hL₁, hL₂⟩
  obtain ⟨L, T, hT, hLip⟩ := hF.exists_lipschitzOnWith
  obtain ⟨ε, hε, hBall⟩ := Metric.mem_nhds_iff.mp hT
  exact (proposition_5_3_6 hcl hc hFc hx hε (hLip.mono hBall)).mpr hNs

/-- The fixed VI is strongly stable under globally C² convex constraints,
MFCQ, CRCQ and SCOC. -/
theorem theorem_5_4_12_strongly_stable_of_mfcq_crcq_scoc
    (d : BrouwerDegree E) {F : E → E} {g : Fin m → E → ℝ} {x : E}
    (hFc : Continuous F) (hF : ContDiffAt ℝ 1 F x)
    (hg : ∀ j, ContDiff ℝ 2 (g j)) (hcv : ∀ j, ConvexOn ℝ univ (g j))
    (hx : IsVariationalInequalitySolution F 0 0 (inequalityFeasible g) x)
    (hM : IsMFCQPoint (fun (_ : Fin 0) (_ : E) => 0) g x)
    (hCRC : IsInequalityCRCQPoint g x)
    (hSCOC : HasStrongCoherentOrientation (activeSet g x)
      (fun j => gradient (g j) x) (F x) (fixedInequalityLagrangianJacobian F g x)) :
    IsVIStronglyStableSolution (inequalityFeasible g) F x :=
  theorem_5_4_12_strongly_stable_of_mfcq_crcq_scoc_of_local_c2 d hFc hF (fun j => (hg j).continuous)
    (fun j => (hg j).contDiffAt) hcv hx hM hCRC hSCOC

end FacchineiPang.Chapter05
