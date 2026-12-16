/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Calculus.FDeriv.Bouligand.Operations
import Numlib.Analysis.Calculus.FDeriv.PiecewiseSmooth
import Numlib.Analysis.Convex.Set.Face
import Numlib.Topology.Degree.FiniteDimensional
import NumlibSurface.Texts.FacchineiPang.Chapter04.Section04.ProjectionMinimax
import NumlibSurface.Texts.FacchineiPang.Chapter05.Section03.DirectionalStability

/-!
# Stability of a finitely represented VI with its loaded multiplier family

Source: [facchinei2003finite], Volume I, Lemmas 5.3.12–13 and Theorem 5.3.14.
-/

open AffineVI FacchineiPang.Chapter04 Constrained ContinuousLinearMap ConvexAnalysis
open Filter InnerProductSpace Optimization Set Topology
open scoped RealInnerProductSpace

namespace FacchineiPang.Chapter05

variable {E ι κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [Fintype ι] [Fintype κ]
local notation "Q" => (ι → ℝ) × (κ → ℝ)

variable {h : ι → E →ᵃ[ℝ] ℝ} {g : κ → E → ℝ} {F : E → E} {x : E}
local notation "K" => feasible (fun i => (h i : E → ℝ)) g
private def viMultipliers (h : ι → E →ᵃ[ℝ] ℝ) (g : κ → E → ℝ) (F : E → E) (x : E) :
    Set Q := {l | IsVIKKTPoint F (fun i => (h i : E → ℝ)) g x l.1 l.2}

local notation "W" => viMultipliers h g F x
local notation "z" => (x - F x)

omit [FiniteDimensional ℝ E] [Fintype ι] [Fintype κ] in
private theorem projection_eq_of_solution
    (hcl : IsClosed K) (hcv : Convex ℝ K)
    (hx : IsVariationalInequalitySolution F 0 0 K x) :
    bestApprox K z = x := by
  obtain ⟨hxK, hv⟩ := isVariationalInequalitySolution_zero_zero_iff.mp hx
  refine (bestApprox_eq_iff ⟨x, hxK⟩ hcl hcv).mpr ⟨hxK, fun y hy => ?_⟩
  have he : (x - F x) - x = -(F x) := by abel
  rw [he, inner_neg_left, neg_nonpos]
  exact hv y hy

private theorem projectionMultiplier_eq_of_solution
    (hcl : IsClosed K) (hcv : Convex ℝ K)
    (hx : IsVariationalInequalitySolution F 0 0 K x) :
    projectionMultipliers h g z = W := by
  ext l
  have he : x - (x - F x) = F x := by abel
  simp only [projectionMultipliers, viMultipliers, mem_ofPred_eq,
    projection_eq_of_solution hcl hcv hx, isVIKKTPoint_iff, vectorLagrangian, he]

private theorem affine_gradient_constant (a : E →ᵃ[ℝ] ℝ) (x : E) :
    gradient (fun y => a y) = fun _ => gradient (fun y => a y) x := by
  funext y
  apply (toDual ℝ E).injective
  rw [toDual_gradient, toDual_gradient, (a.hasFDerivAt_of_finiteDimensional y).fderiv,
    (a.hasFDerivAt_of_finiteDimensional x).fderiv]

private theorem lagrangian_derivative_eq (h : ι → E →ᵃ[ℝ] ℝ)
    (hF : ContDiffAt ℝ 1 F x) (hg : ∀ j, ContDiffAt ℝ 2 (g j) x) (l : Q) :
    (fderiv ℝ (fun y => vectorLagrangian F (fun i => (h i : E → ℝ)) g y l.1 l.2) x).toLinearMap =
      (fderiv ℝ F x).toLinearMap + (projectionDirectionalHessian g x l.2).toLinearMap - 1 := by
  have he : (fun y => vectorLagrangian F (fun i => (h i : E → ℝ)) g y l.1 l.2) =
      (fun y => F y + (∑ i, l.1 i • gradient (fun p => h i p) x) +
        ∑ j, l.2 j • gradient (g j) y) := by
    funext y
    have hh (i : ι) : gradient (fun w => h i w) y = gradient (fun w => h i w) x :=
      congrFun (affine_gradient_constant (h i) x) y
    simp only [vectorLagrangian, hh]
  have hh := (((hF.differentiableAt one_ne_zero).hasFDerivAt).add_const
    (∑ i, l.1 i • gradient (fun p => h i p) x)).add
    (HasFDerivAt.fun_sum (u := Finset.univ) fun j _ =>
      (hasFDerivAt_gradient_hessianOperator (hg j)).const_smul (l.2 j))
  have hhd : HasFDerivAt
      (fun y => F y + (∑ i, l.1 i • gradient (fun p => h i p) x) +
        ∑ j, l.2 j • gradient (g j) y)
      (fderiv ℝ F x + ∑ j, l.2 j • hessianOperator (g j) x) x := by
    convert hh using 1
  rw [he, hhd.fderiv]
  ext v
  simp only [projectionDirectionalHessian, LinearMap.add_apply, LinearMap.sub_apply,
    one_apply_eq_self, ContinuousLinearMap.coe_coe, ContinuousLinearMap.id_apply, add_apply,
    sum_apply, smul_apply]
  abel

private theorem G_coercive (hg : ∀ j, ContDiffAt ℝ 2 (g j) x)
    (hgc : ∀ j, ConvexOn ℝ univ (g j)) (l : Q) (hl : l ∈ W) :
    (projectionDirectionalHessian g x l.2).toLinearMap.IsCoercive := by
  refine ⟨1, one_pos, fun v => ?_⟩
  have hn := (isVIKKTPoint_iff.mp hl).2.2.1
  simp only [projectionDirectionalHessian, ContinuousLinearMap.coe_coe, add_apply, sum_apply,
    smul_apply, ContinuousLinearMap.id_apply, RCLike.re_to_real, inner_add_left, sum_inner,
    real_inner_smul_left, real_inner_self_eq_norm_sq, one_mul]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => mul_nonneg (hn j)
    (by rw [real_inner_comm]; exact inner_hessianOperator_nonneg_of_convexOn (hgc j) (hg j) v))

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
private theorem hasBouligandDerivativeAt_actual_normalMap
    {K₀ : Set E} {z₀ : E} {D : E → E} (hD : HasBouligandDerivativeAt (bestApprox K₀) D z₀)
    (hproj : bestApprox K₀ z₀ = x) (hF : ContDiffAt ℝ 1 F x) :
    HasBouligandDerivativeAt (variationalInequalityNormalMap K₀ F)
      (directionalNormalModel (fderiv ℝ F x).toLinearMap D) z₀ := by
  let P := bestApprox K₀
  let A := fderiv ℝ F x
  let L : E × E →L[ℝ] E := fst ℝ E E + snd ℝ E E
  have hF' : ContDiffAt ℝ 1 F (bestApprox K₀ z₀) := by rwa [hproj]
  have hStrict := ((hF' : ContDiffAt ℝ 1 F (P z₀)).hasStrictFDerivAt_fderiv one_ne_zero).sub
    (hasStrictFDerivAt_id (P z₀))
  have hG := HasBouligandDerivativeAt.comp hStrict.hasStrongBouligandDerivativeAt.1 hD
  have hId := (hasStrictFDerivAt_id z₀).hasStrongBouligandDerivativeAt.1
  have hSum := HasBouligandDerivativeAt.comp L.hasStrictFDerivAt.hasStrongBouligandDerivativeAt.1
    (hG.prodMk hId)
  have he : (fun y => L ((F ∘ P) y - P y, y)) = variationalInequalityNormalMap K₀ F := by
    funext y
    change F (P y) - P y + y = F (P y) + y - P y
    abel
  have hJ :
      (fun d => L (fderiv ℝ F (P z₀) (D d) - D d, d)) = directionalNormalModel A.toLinearMap D := by
    funext d
    change fderiv ℝ F (bestApprox K₀ z₀) (D d) - D d + d = A (D d) + d - D d
    rw [hproj]
    abel
  convert hSum using 1
  · exact he.symm
  · exact hJ.symm

private theorem projected_direction_of_SBCQ (hcl : IsClosed K) (hcv : Convex ℝ K)
    (hx : IsVariationalInequalitySolution F 0 0 K x)
    (hS : HasProjectionSBCQAt h g z) (hg : ∀ j, ContDiffAt ℝ 2 (g j) x)
    (hgc : ∀ j, ConvexOn ℝ univ (g j)) {C : PointedCone ℝ E}
    (hC : (C : Set E) = criticalConeAt K x (-F x)) :
    ∃ D : E → E, HasBouligandDerivativeAt (bestApprox K) D z ∧
      ∀ d, ∃ l : W, IsVariationalInequalitySolution
        (projectionDirectionalHessian g x l.1.2) 0 d (C : Set E) (D d) := by
  have hp := projection_eq_of_solution hcl hcv hx
  have hn : (K : Set E).Nonempty := ⟨x, hx.1⟩
  obtain ⟨D, hD, _, _⟩ := theorem_4_4_1 hn hcl hcv hS
    (fun j => hp.symm ▸ hg j) hgc
  refine ⟨D, hD, fun d => ?_⟩
  obtain ⟨l, hl, hsol, _⟩ := (proposition_4_4_4_corrected hn hcl hcv hS
    (fun j => hp.symm ▸ hg j) hgc).mp (hD.2 d)
  have hcload : (C : Set E) = criticalConeAt K (bestApprox K z) (z - bestApprox K z) := by
    rw [hC, hp]
    congr 1
    abel
  have hw : l ∈ W := projectionMultiplier_eq_of_solution hcl hcv hx ▸ hl
  refine ⟨⟨l, hw⟩, ?_⟩
  have he := (Complementarity.isVariationalInequalitySolution_iff
    (isCone_coe_pointedCone C) C.zero_mem).mpr (hcload.symm ▸ hsol)
  rw [hp] at he
  simpa only [IsVariationalInequalitySolution, sub_zero, Pi.zero_apply, add_zero,
    inner_zero_left, inner_sub_left, sub_nonneg] using he

omit [CompleteSpace E] [FiniteDimensional ℝ E] [Fintype ι] [Fintype κ] in
private theorem projection_D_zero {D : E → E} (hD : HasBouligandDerivativeAt (bestApprox K) D z) :
    D 0 = 0 := by simpa only [zero_smul] using hD.map_nonneg_smul (a := 0) le_rfl (0 : E)

/-- **Lemma 5.3.12** of [facchinei2003finite], at the normal coordinate.
Copositivity holds for all KKT multipliers, including any nonextreme
multiplier needed by the loaded projector representation. -/
theorem lemma_5_3_12_of_projectionSBCQ_of_copositive_multipliers
    (hcl : IsClosed K) (hcv : Convex ℝ K)
    (hx : IsVariationalInequalitySolution F 0 0 K x)
    (hS : HasProjectionSBCQAt h g z) (hF : ContDiffAt ℝ 1 F x)
    (hg : ∀ j, ContDiffAt ℝ 2 (g j) x) (hgc : ∀ j, ConvexOn ℝ univ (g j))
    {C : PointedCone ℝ E} (hC : (C : Set E) = criticalConeAt K x (-F x))
    (hCc : IsClosed (C : Set E))
    (hcop : ∀ l ∈ W,
      let J := (fderiv ℝ (fun y =>
        vectorLagrangian F (fun i => (h i : E → ℝ)) g y l.1 l.2) x).toLinearMap
      J.IsCopositiveOn (C : Set E)) :
    ∃ D : E → E, HasBouligandDerivativeAt (variationalInequalityNormalMap K F) D z ∧
      (BrouwerDegree.finiteDimensional E).HasNonvanishingAt univ (fun y => D (y - z)) z := by
  obtain ⟨D, hD, hRep⟩ := projected_direction_of_SBCQ hcl hcv hx hS hg hgc hC
  refine ⟨_, hasBouligandDerivativeAt_actual_normalMap hD (projection_eq_of_solution hcl hcv hx)
    hF, ?_⟩
  refine directionalNormalModel_hasNonvanishingAt (G := fun l : W =>
    (projectionDirectionalHessian g x l.1.2).toLinearMap) (BrouwerDegree.finiteDimensional E)
    hCc (projection_D_zero hD) hRep (fun l => G_coercive hg hgc l.1 l.2) ?_ z
  intro l
  rw [← lagrangian_derivative_eq h hF hg l.1]
  exact hcop l.1 l.2

/-- **Lemma 5.3.13(b,c)** of [facchinei2003finite] when the whole KKT
multiplier set is a singleton. In that case its loaded projector represents
every direction. -/
theorem lemma_5_3_13_b_iff_c_of_projectionSBCQ_of_singleton_multipliers
    (hcl : IsClosed K) (hcv : Convex ℝ K)
    (hx : IsVariationalInequalitySolution F 0 0 K x)
    (hS : HasProjectionSBCQAt h g z) (hF : ContDiffAt ℝ 1 F x)
    (hg : ∀ j, ContDiffAt ℝ 2 (g j) x) (hgc : ∀ j, ConvexOn ℝ univ (g j))
    {C : PointedCone ℝ E} (hC : (C : Set E) = criticalConeAt K x (-F x))
    (hCc : IsClosed (C : Set E)) {l : Q} (hW : W = {l}) :
    ∃ D : E → E, HasBouligandDerivativeAt (variationalInequalityNormalMap K F) D z ∧
      ((∀ d, D d = 0 ↔ d = 0) ↔
        IsRZero (C : Set E) (fderiv ℝ (fun y =>
          vectorLagrangian F (fun i => (h i : E → ℝ)) g y l.1 l.2) x).toLinearMap) := by
  obtain ⟨D, hD, hRep⟩ := projected_direction_of_SBCQ hcl hcv hx hS hg hgc hC
  refine ⟨_, hasBouligandDerivativeAt_actual_normalMap hD (projection_eq_of_solution hcl hcv hx)
    hF, ?_⟩
  have hl : l ∈ W := hW.symm ▸ mem_singleton l
  have hAll (i : Unit) (d : E) :
      IsVariationalInequalitySolution (projectionDirectionalHessian g x l.2) 0 d (C : Set E)
        (D d) := by
    obtain ⟨q, hq⟩ := hRep d
    have he : q.1 = l := mem_singleton_iff.mp (hW ▸ q.2)
    rwa [he] at hq
  rw [lagrangian_derivative_eq h hF hg l]
  have h := directionalNormalModel_zero_iff_isRZero (A := (fderiv ℝ F x).toLinearMap)
    (G := fun _ : Unit => (projectionDirectionalHessian g x l.2).toLinearMap)
    hCc (projection_D_zero hD)
    (fun _ => G_coercive hg hgc l hl) hAll
  simpa only [forall_const] using h

/-- The implication (d) to (e) in **Theorem 5.3.14** of
[facchinei2003finite] holds if both copositivity and R₀ hold for every KKT
multiplier of the finitely represented problem. -/
theorem theorem_5_3_14_stable_of_projectionSBCQ_of_all_multipliers
    (hcl : IsClosed K) (hcv : Convex ℝ K)
    (hx : IsVariationalInequalitySolution F 0 0 K x)
    (hS : HasProjectionSBCQAt h g z) (hF : ContDiffAt ℝ 1 F x) (hFc : ContinuousOn F K)
    (hg : ∀ j, ContDiffAt ℝ 2 (g j) x) (hgc : ∀ j, ConvexOn ℝ univ (g j))
    {C : PointedCone ℝ E} (hC : (C : Set E) = criticalConeAt K x (-F x))
    (hCc : IsClosed (C : Set E))
    (hcritical : ∀ l ∈ W,
      let J := (fderiv ℝ (fun y =>
        vectorLagrangian F (fun i => (h i : E → ℝ)) g y l.1 l.2) x).toLinearMap
      J.IsCopositiveOn (C : Set E) ∧ IsRZero (C : Set E) J) :
    IsVIStableSolution K F x := by
  obtain ⟨D, hD, hRep⟩ := projected_direction_of_SBCQ hcl hcv hx hS hg hgc hC
  have hDc : Continuous D := (hD.lipschitzWith univ_mem
    (lipschitzWith_bestApprox ⟨x, hx.1⟩ hcl hcv).lipschitzOnWith).continuous
  let degree := BrouwerDegree.finiteDimensional E
  have hNormal := hasBouligandDerivativeAt_actual_normalMap hD
    (projection_eq_of_solution hcl hcv hx) hF
  have hReg : ∀ τ ≥ (0 : ℝ), ∀ d, ∃ l : W,
      IsVariationalInequalitySolution (projectionDirectionalHessian g x l.1.2) 0 d
          (C : Set E) (D d) ∧
        IsRZero (C : Set E) ((fderiv ℝ F x).toLinearMap +
          (projectionDirectionalHessian g x l.1.2).toLinearMap - 1 +
            τ • (projectionDirectionalHessian g x l.1.2).toLinearMap) := by
    intro τ hτ d
    obtain ⟨l, hl⟩ := hRep d
    refine ⟨l, hl, ?_⟩
    rw [← lagrangian_derivative_eq h hF hg l.1]
    rcases hτ.eq_or_lt with he | ht
    · subst τ
      simpa only [zero_smul, add_zero] using (hcritical l.1 l.2).2
    · exact isRZero_add_pos_smul_of_isCopositiveOn hCc (hcritical l.1 l.2).1
        (G_coercive hg hgc l.1 l.2) ht
  obtain ⟨hk, hi⟩ := directionalNormalModel_index_eq_one
    (G := fun l : W => (projectionDirectionalHessian g x l.1.2).toLinearMap)
    degree hCc (projection_D_zero hD) hDc hReg z
  exact hNormal.isVIStableSolution_of_normalMap_index_ne_zero_of_continuousOn
    degree hcl hcv hFc hF.continuousAt hx (fun v => (hk v).mp) (hi.symm ▸ one_ne_zero)

private theorem copositive_multipliers_of_compact (hF : ContDiffAt ℝ 1 F x)
    (hg : ∀ j, ContDiffAt ℝ 2 (g j) x) {C : Set E}
    (hWc : IsCompact W) (hWv : Convex ℝ W)
    (hcop : ∀ l ∈ (W).extremePoints ℝ,
      (fderiv ℝ (fun y => vectorLagrangian F (fun i => (h i : E → ℝ)) g y l.1 l.2)
        x).toLinearMap.IsCopositiveOn C) :
    ∀ l ∈ W, (fderiv ℝ (fun y => vectorLagrangian F (fun i => (h i : E → ℝ)) g y l.1 l.2)
      x).toLinearMap.IsCopositiveOn C := by
  intro l hl v hv
  let c := ⟪fderiv ℝ F x v, v⟫
  let b (j : κ) := ⟪hessianOperator (g j) x v, v⟫
  let L : Q →ₗ[ℝ] ℝ := ∑ j, (b j) •
    ((LinearMap.proj j).comp (LinearMap.snd ℝ (ι → ℝ) (κ → ℝ)))
  have hL (q : Q) : L q = ∑ j, q.2 j * b j := by
    simp [L, mul_comm]
  have he (q : Q) :
      ⟪fderiv ℝ (fun y => vectorLagrangian F (fun i => (h i : E → ℝ)) g y q.1 q.2) x v, v⟫ =
        c + L q := by
    rw [hL]
    have he := congrArg (fun A : E →ₗ[ℝ] E => ⟪A v, v⟫) (lagrangian_derivative_eq h hF hg q)
    have hh : ⟪(projectionDirectionalHessian g x q.2) v, v⟫ = ‖v‖ ^ 2 + ∑ j, q.2 j * b j := by
      simp only [projectionDirectionalHessian, add_apply, ContinuousLinearMap.id_apply, sum_apply,
        smul_apply, inner_add_left, sum_inner, real_inner_smul_left, real_inner_self_eq_norm_sq, b]
    simp only [ContinuousLinearMap.coe_coe, LinearMap.sub_apply, LinearMap.add_apply,
      one_apply_eq_self, inner_sub_left, inner_add_left, hh, real_inner_self_eq_norm_sq] at he
    change _ = ⟪fderiv ℝ F x v, v⟫ + _
    linarith only [he]
  have hE : ((W).extremePoints ℝ) ⊆ {q | -c ≤ L q} := by
    intro q hq
    have hqpos := hcop q hq v hv
    change 0 ≤ ⟪fderiv ℝ (fun y =>
      vectorLagrangian F (fun i => (h i : E → ℝ)) g y q.1 q.2) x v, v⟫ at hqpos
    rw [he] at hqpos
    change -c ≤ L q
    linarith only [hqpos]
  have hHull := convexHull_min hE (convex_halfSpace_ge L.isLinear (-c))
  rw [convexHull_extremePoints hWc hWv] at hHull
  change 0 ≤ ⟪fderiv ℝ (fun y =>
    vectorLagrangian F (fun i => (h i : E → ℝ)) g y l.1 l.2) x v, v⟫
  rw [he]
  have hle : -c ≤ L l := hHull hl
  linarith only [hle]

/-- When the KKT multiplier set is compact and convex, the extreme
copositivity hypothesis of **Lemma 5.3.12** suffices at the normal coordinate. -/
theorem lemma_5_3_12_of_projectionSBCQ_of_compact_extreme_multipliers
    (hcl : IsClosed K) (hcv : Convex ℝ K)
    (hx : IsVariationalInequalitySolution F 0 0 K x)
    (hS : HasProjectionSBCQAt h g z) (hF : ContDiffAt ℝ 1 F x)
    (hg : ∀ j, ContDiffAt ℝ 2 (g j) x) (hgc : ∀ j, ConvexOn ℝ univ (g j))
    {C : PointedCone ℝ E} (hC : (C : Set E) = criticalConeAt K x (-F x))
    (hCc : IsClosed (C : Set E)) (hWc : IsCompact W) (hWv : Convex ℝ W)
    (hcop : ∀ l ∈ (W).extremePoints ℝ,
      let J := (fderiv ℝ (fun y =>
        vectorLagrangian F (fun i => (h i : E → ℝ)) g y l.1 l.2) x).toLinearMap
      J.IsCopositiveOn (C : Set E)) :
    ∃ D : E → E, HasBouligandDerivativeAt (variationalInequalityNormalMap K F) D z ∧
      (BrouwerDegree.finiteDimensional E).HasNonvanishingAt univ (fun y => D (y - z)) z :=
  lemma_5_3_12_of_projectionSBCQ_of_copositive_multipliers hcl hcv hx hS hF hg hgc hC hCc
    (copositive_multipliers_of_compact hF hg hWc hWv hcop)

/-- The singleton-extreme case of **Lemma 5.3.13(b,c)** under compactness
and convexity of the KKT multiplier set. -/
theorem lemma_5_3_13_b_iff_c_of_projectionSBCQ_of_compact_singleton_extreme_multipliers
    (hcl : IsClosed K) (hcv : Convex ℝ K)
    (hx : IsVariationalInequalitySolution F 0 0 K x)
    (hS : HasProjectionSBCQAt h g z) (hF : ContDiffAt ℝ 1 F x)
    (hg : ∀ j, ContDiffAt ℝ 2 (g j) x) (hgc : ∀ j, ConvexOn ℝ univ (g j))
    {C : PointedCone ℝ E} (hC : (C : Set E) = criticalConeAt K x (-F x))
    (hCc : IsClosed (C : Set E)) (hWc : IsCompact W) (hWv : Convex ℝ W)
    {l : Q} (hW : (W).extremePoints ℝ = {l}) :
    ∃ D : E → E, HasBouligandDerivativeAt (variationalInequalityNormalMap K F) D z ∧
      ((∀ d, D d = 0 ↔ d = 0) ↔
        IsRZero (C : Set E) (fderiv ℝ (fun y =>
          vectorLagrangian F (fun i => (h i : E → ℝ)) g y l.1 l.2) x).toLinearMap) := by
  apply lemma_5_3_13_b_iff_c_of_projectionSBCQ_of_singleton_multipliers
    hcl hcv hx hS hF hg hgc hC hCc
  rw [← convexHull_extremePoints hWc hWv, hW, convexHull_singleton]

end FacchineiPang.Chapter05
