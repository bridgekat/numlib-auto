/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter07.OutflowRectangularVariableRobin

/-!
# Bounded interior wind perturbations on physical outflow rectangles

The smooth right-wall wind specifies the adjoint Robin trace. An essentially
bounded perturbation with bounded weak divergence and zero weak normal trace
is absorbed into a physical $L^2$ load for the verified smooth-profile inverses.
This extends the rectangular regularity setting of §7.3.4 of [elman2014finite].
-/

open Filter MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped ENNReal InnerProductSpace

namespace ElmanSilvesterWathen.Chapter07

open Chapter01 Chapter03 Chapter06 Chapter11

noncomputable section

variable {L H : ℝ} (hL : 0 < L) (hH : 0 < H)

local notation "V" => FlowSpace 2
local notation "D" => rectangularCavity L H
local notation "B" => rectangularCavityBoundaryData hL hH
local notation "T" => rectangularCavity_traceFamily hL hH
local notation "N" => CavityWall.right.face L H
local notation "K" => rectangularOutflowSpace hL hH
local notation "Vol" => volume.restrict (D : Set V)
local notation "H₁" => SobolevEuclidean 2 1 2 D
local notation "H₂" => SobolevEuclidean 2 2 2 D
local notation "F" => poissonL2 D
local notation "V₂" => poissonVolumeValue

/-- An essentially bounded physical wind with bounded weak divergence and zero
weak outward flux. Adding it preserves the physical normal trace. -/
structure RectangularInteriorWind where
  wind : Lp V ⊤ Vol
  divergence : Lp ℝ ⊤ Vol
  normal_zero : HasWeakWindNormalTrace B wind divergence 0

/-- Lower bound for the full mixed $H^1$ coercivity constant after perturbation. -/
def rectangularInteriorWindMargin (ε P d : ℝ) : ℝ := ε / P ^ 2 - d / 2

private def divergenceLoad (d : Lp ℝ ⊤ Vol) (u : H₁) : F :=
  (ContinuousLinearMap.mul ℝ ℝ).holder 2 d (V₂ u)

private theorem divergenceLoad_norm (d : Lp ℝ ⊤ Vol) (u : H₁) :
    ‖divergenceLoad d u‖ ≤ ‖d‖ * ‖u‖ := by
  refine ((ContinuousLinearMap.mul ℝ ℝ).norm_holder_apply_apply_le d (V₂ u)).trans ?_
  calc
    _ ≤ 1 * ‖d‖ * ‖u‖ := by
      gcongr
      · exact ContinuousLinearMap.opNorm_mul_le ℝ ℝ
      · exact norm_fnL_apply_le u
    _ = _ := by rw [one_mul]

private theorem divergenceLoad_pair (d : Lp ℝ ⊤ Vol) (u v : H₁) :
    ⟪divergenceLoad d u, V₂ v⟫_ℝ = ∫ x, d x * fn u x * fn v x ∂Vol := by
  rw [poissonL2_inner]
  apply integral_congr_ae
  filter_upwards [(ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (r := 2) d (V₂ u)] with x hx
  change divergenceLoad d u x * fn v x = _
  rw [divergenceLoad, hx]
  rfl

private theorem perturbation_green (q : RectangularInteriorWind hL hH) (u v : H₁) :
    convectionForm D q.wind u v + convectionForm D q.wind v u +
      ⟪divergenceLoad q.divergence u, V₂ v⟫_ℝ = 0 := by
  rw [divergenceLoad_pair]
  have h := convectionForm_green_weakWind B T
    (rectangularCavity_hasSmoothDensity hL hH) q.normal_zero u v
  refine h.trans ?_
  rw [← integral_zero (μ := (B).σ) (α := V) (G := ℝ)]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_zero ℝ ⊤ (B).σ] with x hx
  rw [hx]
  simp

private theorem perturbation_wind_norm (w : Lp V ⊤ Vol) (u : H₁) :
    ‖windDerivative D w u‖ ≤ ‖w‖ * ‖u‖ := by
  have hsub : (D : Set V) ⊆ (D : Set V) := Subset.rfl
  have hG : ‖SobolevEuclidean.gradFnL 2 D hsub u‖ = gradNorm u := by
    apply (sq_eq_sq₀ (norm_nonneg _) (gradNorm_nonneg _)).mp
    have h := SobolevEuclidean.integral_norm_gradFn_rpow_eq (p := 2) (by norm_num) hsub u
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h
    rw [← h, ← Elliptic.dirichletForm_self_eq_gradNorm_sq, Elliptic.dirichletForm_apply]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [gradFn, pow_two]
  unfold windDerivative
  rw [ContinuousLinearMap.comp_apply]
  refine ((innerSL ℝ).norm_holder_apply_apply_le _ _).trans ?_
  rw [hG]
  have hs : ‖(innerSL ℝ : V →L[ℝ] V →L[ℝ] ℝ)‖ * ‖w‖ ≤ ‖w‖ := by
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (norm_innerSL_le ℝ) (norm_nonneg w)
  exact mul_le_mul hs (gradNorm_le_norm u) (gradNorm_nonneg _) (norm_nonneg _)

private theorem perturbation_form_add (ε : ℝ) (w q : Lp V ⊤ Vol) (u v : H₁) :
    convectionDiffusionForm D ε (w + q) u v =
      convectionDiffusionForm D ε w u v + convectionForm D q u v := by
  have he : windDerivative D (w + q) u = windDerivative D w u + windDerivative D q u := by
    unfold windDerivative
    simp only [ContinuousLinearMap.comp_apply, map_add, add_apply]
  simp only [convectionDiffusionForm_apply, convectionForm_apply_inner, he, inner_add_left,
    add_assoc]

local notation "A[" p "," ε "]" =>
  convectionDiffusionForm D ε (RectangularOutflowProfile.volumeWind hL hH p)
local notation "AQ[" p "," q "," ε "]" =>
  convectionDiffusionForm D ε
    (RectangularOutflowProfile.volumeWind hL hH p + RectangularInteriorWind.wind q)

private theorem interiorWind_base_coercive (p : RectangularOutflowProfile hL hH)
    {ε P : ℝ} (hε : 0 < ε) (hP : 0 < P) (hp : ∀ v ∈ K, ‖v‖ ≤ P * gradNorm v)
    (u : H₁) (hu : u ∈ K) : (ε / P ^ 2) * ‖u‖ ^ 2 ≤ A[p,ε] u u := by
  have hn : ∀ᵐ x ∂(B).σ.restrict N, 0 ≤ ⟪p.field x, (B).ν x⟫_ℝ := by
    filter_upwards [p.normal_eq, ae_restrict_mem (CavityWall.right.measurableSet_face L H)]
      with x he hx
    rw [he]
    exact p.profile_nonneg _ (Ioo_subset_Icc_self hx.2)
  rw [← Measure.restrict_congr_set (rectangularOutflow_natural_ae_eq hL hH)] at hn
  have hd : EuclideanSpace.div p.field =ᵐ[Vol] 0 := by
    filter_upwards [ae_restrict_mem (D).isOpen.measurableSet] with x hx
    exact p.div_zero x hx
  calc
    _ ≤ (ε / P ^ 2) * (P * gradNorm u) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hp u hu) 2)
        (div_nonneg hε.le (sq_nonneg P))
    _ = ε * gradNorm u ^ 2 := by field_simp
    _ ≤ _ := convectionDiffusion_coercive T (rectangularCavity_hasSmoothDensity hL hH)
      p.wind_smooth.continuous.continuousOn
      (p.wind_smooth.contDiffOn.contDiffOnClosure (D).isOpen) hd
      (measurableSet_rectangularOutflowEssential L H) hn ε u hu

/-- The perturbed form loses at most half the weak divergence norm in its
$H^1$ coercivity constant. Only the divergence size enters this loss. -/
theorem rectangularInteriorWind_coercive (p : RectangularOutflowProfile hL hH)
    (q : RectangularInteriorWind hL hH) {ε P : ℝ} (hε : 0 < ε) (hP : 0 < P)
    (hp : ∀ v ∈ K, ‖v‖ ≤ P * gradNorm v) (u : H₁) (hu : u ∈ K) :
    rectangularInteriorWindMargin ε P ‖q.divergence‖ * ‖u‖ ^ 2 ≤ AQ[p,q,ε] u u := by
  rw [perturbation_form_add]
  have hbase := interiorWind_base_coercive hL hH p hε hP hp u hu
  have hgreen := perturbation_green hL hH q u u
  have hdiv : ⟪divergenceLoad q.divergence u, V₂ u⟫_ℝ ≤ ‖q.divergence‖ * ‖u‖ ^ 2 := by
    refine (real_inner_le_norm _ _).trans ?_
    calc
      _ ≤ (‖q.divergence‖ * ‖u‖) * ‖u‖ := mul_le_mul (divergenceLoad_norm _ _)
        (norm_fnL_apply_le u) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  unfold rectangularInteriorWindMargin
  linarith only [hbase, hgreen, hdiv]

private theorem perturbation_weak_solve (A : SesqForm ℝ H₁) {c : ℝ} (hc : 0 < c)
    (hcoer : ∀ u ∈ K, c * ‖u‖ ^ 2 ≤ A u u) (f : F) :
    ∃ u : H₁, u ∈ K ∧ (∀ v ∈ K, A u v = ⟪f, V₂ v⟫_ℝ) ∧ ‖u‖ ≤ c⁻¹ * ‖f‖ := by
  let : CompleteSpace K := (rectangularOutflowSpace_isClosed hL hH).completeSpace_coe
  let A₀ := A.restrict K
  let ℓ := (Elliptic.load D f).comp (K).subtypeL
  have hA₀ : A₀.IsCoerciveWith c :=
    (A₀.isCoerciveWith_real_iff c).2 fun v ↦ hcoer v.val v.property
  obtain ⟨u, hu, _⟩ := A₀.laxMilgram ℓ hc hA₀
  refine ⟨u.val, u.property, fun v hv ↦ hu ⟨v, hv⟩, ?_⟩
  have hℓ : ‖ℓ‖ ≤ ‖f‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro v
    change ‖⟪f, V₂ v.val⟫_ℝ‖ ≤ ‖f‖ * ‖v.val‖
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (norm_fnL_apply_le _) (norm_nonneg _))
  calc
    _ ≤ ‖ℓ‖ / c := A₀.norm_le_of_forall_apply_eq ℓ hc hA₀ hu
    _ ≤ ‖f‖ / c := div_le_div_of_nonneg_right hℓ hc.le
    _ = _ := by ring

private theorem perturbation_weak_unique (A : SesqForm ℝ H₁) {c : ℝ} (hc : 0 < c)
    (hcoer : ∀ u ∈ K, c * ‖u‖ ^ 2 ≤ A u u) {u v : H₁} (hu : u ∈ K) (hv : v ∈ K)
    (he : ∀ w ∈ K, A u w = A v w) : u = v := by
  let z := u - v
  have hz := (K).sub_mem hu hv
  have hAz : A z z = 0 := by
    change A (u - v) z = 0
    rw [map_sub A, sub_apply, he z hz, sub_self]
  have h := hcoer z hz
  rw [hAz] at h
  have hnorm : ‖z‖ = 0 := by
    by_contra hn
    exact (not_lt_of_ge h) (mul_pos hc (sq_pos_of_ne_zero hn))
  exact sub_eq_zero.1 (norm_eq_zero.1 hnorm)

private theorem perturbation_graphNorm (z : H₂) :
    ‖z‖ ≤ ‖poissonH2ToH1 z‖ + Real.sqrt (poissonHessianSq z) := by
  have hh : Real.sqrt (poissonHessianSq z) = topSeminorm ℝ
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis 2 2 D volume z := by
    rw [poissonHessianSq, ← PiLp.norm_sq_eq_of_L2, Real.sqrt_sq (norm_nonneg _), topSeminorm_apply]
  rw [hh]
  exact norm_le_norm_toLowerOrder_add_topSeminorm ENNReal.ofNat_ne_top z

private theorem perturbation_graph_bound (z : H₂) {u : H₁} (hu : poissonH2ToH1 z = u)
    {m C R : ℝ} {f g : F} (hC : 0 ≤ C) (hm : ‖u‖ ≤ m * ‖f‖)
    (hR : ‖g‖ ≤ R * ‖f‖) (hg : Real.sqrt (poissonHessianSq z) ≤ C * ‖g‖) :
    Real.sqrt (poissonHessianSq z) ≤ C * R * ‖f‖ ∧ ‖z‖ ≤ (m + C * R) * ‖f‖ := by
  have hh : Real.sqrt (poissonHessianSq z) ≤ C * R * ‖f‖ := by
    rw [mul_assoc]
    exact hg.trans (mul_le_mul_of_nonneg_left hR hC)
  refine ⟨hh, (perturbation_graphNorm z).trans ?_⟩
  rw [hu, add_mul]
  exact add_le_add hm hh

private theorem profile_primal_bound_nonneg (p : RectangularOutflowProfile hL hH)
    (k : RectangularOutflowProfileBounds hL hH p) {ε P : ℝ} (hε : 0 < ε) :
    0 ≤ RectangularOutflowProfileBounds.primal hL hH p k ε P := by
  unfold RectangularOutflowProfileBounds.primal outflowRectanglePoissonHessianBound
  positivity

private theorem profile_adjoint_bound_nonneg (p : RectangularOutflowProfile hL hH)
    (k : RectangularOutflowProfileBounds hL hH p) {ε P : ℝ} (hε : 0 < ε) :
    0 ≤ RectangularOutflowProfileBounds.adjoint hL hH p k ε P := by
  let E := Real.exp (L * k.value / ε)
  let Q := rectangularOutflowPhaseScale L ε k.value k.slope k.curvature
  let I := (Fintype.card (MultiIndexLE (Fin 2) 1) : ℝ) * (1 + Q)
  let M := (Fintype.card (MultiIndexLE (Fin 2) 2) : ℝ) *
    ((Fintype.card (MultiIndexLE (Fin 2) 1) : ℝ) * (E + 2 * (E * Q) + 2 * E * Q ^ 2))
  let R := 4 * ε * (E * Q) + E * k.speed + (2 * ε * (2 * E * Q ^ 2) + 2 * (E * Q) * k.speed)
  have hE : 0 ≤ E := Real.exp_nonneg _
  have hQ : 0 ≤ Q := by unfold Q rectangularOutflowPhaseScale; positivity
  have hI : 0 ≤ I := by unfold I; positivity
  have hM : 0 ≤ M := by unfold M; positivity
  have hR : 0 ≤ R := by unfold R; positivity
  change 0 ≤ M * (I * (ε / P ^ 2)⁻¹ + outflowRectanglePoissonHessianBound L H *
    (ε⁻¹ * (1 + R * (I * (ε / P ^ 2)⁻¹))))
  unfold outflowRectanglePoissonHessianBound
  positivity

set_option maxHeartbeats 800000 in
-- Compare the perturbed energy solution with the strong base solution.
/-- The physical primal mixed solution for the total wind has homogeneous
outlet Neumann trace and quantitative Hessian and full $H^2$ bounds. -/
theorem rectangularInteriorWind_primal (p : RectangularOutflowProfile hL hH)
    (k : RectangularOutflowProfileBounds hL hH p) (q : RectangularInteriorWind hL hH)
    {ε P : ℝ} (hε : 0 < ε) (hP : 0 < P) (hp : ∀ v ∈ K, ‖v‖ ≤ P * gradNorm v)
    (hc : 0 < rectangularInteriorWindMargin ε P ‖q.divergence‖) (f : F) :
    let c := rectangularInteriorWindMargin ε P ‖q.divergence‖
    let C := RectangularOutflowProfileBounds.primal hL hH p k ε P * (1 + ‖q.wind‖ * c⁻¹)
    ∃ z : H₂, poissonH2ToH1 z ∈ K ∧ rectangularOutletDerivative hL hH z = 0 ∧
      (∀ v ∈ K, AQ[p,q,ε] (poissonH2ToH1 z) v = ⟪f, V₂ v⟫_ℝ) ∧
      Real.sqrt (poissonHessianSq z) ≤ C * ‖f‖ ∧ ‖z‖ ≤ (c⁻¹ + C) * ‖f‖ := by
  intro c C
  obtain ⟨u, hu, hw, hnorm⟩ := perturbation_weak_solve hL hH AQ[p,q,ε] hc
    (rectangularInteriorWind_coercive hL hH p q hε hP hp) f
  let g := f - windDerivative D q.wind u
  have hR (v : H₁) (hv : v ∈ K) : A[p,ε] u v = ⟪g, V₂ v⟫_ℝ := by
    have h := hw v hv
    rw [perturbation_form_add, convectionForm_apply_inner] at h
    rw [show g = f - windDerivative D q.wind u from rfl, inner_sub_left]
    linarith only [h]
  obtain ⟨z, hz, hn, hzw, hb⟩ := rectangularOutflowProfile_primal hL hH p k hε hP hp g
  have hc₀ : 0 < ε / P ^ 2 := by positivity
  have hzu := perturbation_weak_unique hL hH A[p,ε] hc₀
    (interiorWind_base_coercive hL hH p hε hP hp) hz hu
    (fun v hv ↦ (hzw v hv).trans (hR v hv).symm)
  have huNorm : ‖u‖ ≤ c⁻¹ * ‖f‖ := hnorm
  have hdNorm : ‖windDerivative D q.wind u‖ ≤ ‖q.wind‖ * ‖u‖ :=
    perturbation_wind_norm (L := L) (H := H) q.wind u
  have hgn : ‖g‖ ≤ (1 + ‖q.wind‖ * c⁻¹) * ‖f‖ := by
    calc
      _ ≤ ‖f‖ + ‖windDerivative D q.wind u‖ := norm_sub_le _ _
      _ ≤ ‖f‖ + ‖q.wind‖ * (c⁻¹ * ‖f‖) :=
        add_le_add le_rfl (hdNorm.trans (mul_le_mul_of_nonneg_left huNorm (norm_nonneg q.wind)))
      _ = _ := by ring
  exact ⟨z, hz, hn, hzu.symm ▸ hw, perturbation_graph_bound z hzu
    (profile_primal_bound_nonneg hL hH p k hε (P := P)) hnorm hgn hb⟩

set_option maxHeartbeats 1000000 in
-- Use the weak Green identity before comparing with the strong base adjoint.
/-- The physical adjoint has the original variable Robin trace. The adjoint
$L^2$ correction includes the weak divergence as a zero-order term. -/
theorem rectangularInteriorWind_adjoint (p : RectangularOutflowProfile hL hH)
    (k : RectangularOutflowProfileBounds hL hH p) (q : RectangularInteriorWind hL hH)
    {ε P : ℝ} (hε : 0 < ε) (hP : 0 < P) (hp : ∀ v ∈ K, ‖v‖ ≤ P * gradNorm v)
    (hc : 0 < rectangularInteriorWindMargin ε P ‖q.divergence‖) (f : F) :
    let c := rectangularInteriorWindMargin ε P ‖q.divergence‖
    let C := RectangularOutflowProfileBounds.adjoint hL hH p k ε P *
      (1 + (‖q.wind‖ + ‖q.divergence‖) * c⁻¹)
    ∃ z : H₂, poissonH2ToH1 z ∈ K ∧
      (∀ v ∈ K, AQ[p,q,ε] v (poissonH2ToH1 z) = ⟪f, V₂ v⟫_ℝ) ∧
      (∀ᵐ x ∂(B).σ.restrict N, ε * rectangularOutletDerivative hL hH z x +
        p.profile (x 1) * rectangularOutletTrace hL hH (poissonH2ToH1 z) x = 0) ∧
      Real.sqrt (poissonHessianSq z) ≤ C * ‖f‖ ∧ ‖z‖ ≤ (c⁻¹ + C) * ‖f‖ := by
  intro c C
  obtain ⟨u, hu, hw, hnorm⟩ := perturbation_weak_solve hL hH AQ[p,q,ε].flip hc
    (rectangularInteriorWind_coercive hL hH p q hε hP hp) f
  let g := f + windDerivative D q.wind u + divergenceLoad q.divergence u
  have hR (v : H₁) (hv : v ∈ K) : A[p,ε] v u = ⟪g, V₂ v⟫_ℝ := by
    have h : AQ[p,q,ε] v u = ⟪f, V₂ v⟫_ℝ := hw v hv
    rw [perturbation_form_add] at h
    have he := perturbation_green hL hH q u v
    rw [convectionForm_apply_inner D q.wind u v] at he
    unfold g
    simp only [inner_add_left]
    linarith only [h, he]
  obtain ⟨z, hz, hzw, hn, hb⟩ := rectangularOutflowProfile_adjoint hL hH p k hε hP hp g
  have hc₀ : 0 < ε / P ^ 2 := by positivity
  have hzu := perturbation_weak_unique hL hH A[p,ε].flip hc₀
    (interiorWind_base_coercive hL hH p hε hP hp) hz hu
    (fun v hv ↦ (hzw v hv).trans (hR v hv).symm)
  have huNorm : ‖u‖ ≤ c⁻¹ * ‖f‖ := hnorm
  have hdNorm : ‖windDerivative D q.wind u‖ ≤ ‖q.wind‖ * (c⁻¹ * ‖f‖) :=
    (perturbation_wind_norm (L := L) (H := H) q.wind u).trans
      (mul_le_mul_of_nonneg_left huNorm (norm_nonneg q.wind))
  have hdivNorm : ‖divergenceLoad q.divergence u‖ ≤ ‖q.divergence‖ * (c⁻¹ * ‖f‖) :=
    (divergenceLoad_norm (L := L) (H := H) q.divergence u).trans
      (mul_le_mul_of_nonneg_left huNorm (norm_nonneg q.divergence))
  have hgn : ‖g‖ ≤ (1 + (‖q.wind‖ + ‖q.divergence‖) * c⁻¹) * ‖f‖ := by
    calc
      _ ≤ ‖f‖ + ‖windDerivative D q.wind u‖ + ‖divergenceLoad q.divergence u‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ ‖f‖ + ‖q.wind‖ * (c⁻¹ * ‖f‖) + ‖q.divergence‖ * (c⁻¹ * ‖f‖) :=
        add_le_add (add_le_add le_rfl hdNorm) hdivNorm
      _ = _ := by ring
  exact ⟨z, hz, hzu.symm ▸ hw, hn, perturbation_graph_bound z hzu
    (profile_adjoint_bound_nonneg hL hH p k hε (P := P)) hnorm hgn hb⟩

/-- The Hessian part of the physical graph-norm estimates gives the regularity
pair used by the fitted Galerkin approximation. -/
theorem rectangularInteriorWind_hessian (p : RectangularOutflowProfile hL hH)
    (k : RectangularOutflowProfileBounds hL hH p) (q : RectangularInteriorWind hL hH)
    {ε P : ℝ} (hε : 0 < ε) (hP : 0 < P) (hp : ∀ v ∈ K, ‖v‖ ≤ P * gradNorm v)
    (hc : 0 < rectangularInteriorWindMargin ε P ‖q.divergence‖) :
    let c := rectangularInteriorWindMargin ε P ‖q.divergence‖
    GalerkinHessianRegularity (ContinuousLinearMap.toLinearMap₁₂ (AQ[p,q,ε])) K
      (RectangularOutflowProfileBounds.primal hL hH p k ε P * (1 + ‖q.wind‖ * c⁻¹))
      (RectangularOutflowProfileBounds.adjoint hL hH p k ε P *
        (1 + (‖q.wind‖ + ‖q.divergence‖) * c⁻¹)) := by
  intro c
  constructor
  · intro f
    obtain ⟨z, hz, _, hw, hb, _⟩ := rectangularInteriorWind_primal hL hH p k q hε hP hp hc f
    exact ⟨z, hz, hw, hb⟩
  · intro f
    obtain ⟨z, hz, hw, _, hb, _⟩ := rectangularInteriorWind_adjoint hL hH p k q hε hP hp hc f
    exact ⟨z, hz, hw, hb⟩


/-- The base profile bounds and a physical Poincaré constant can be chosen
once for the perturbed estimates at every admissible diffusivity. -/
theorem rectangularInteriorWind_exists_hessian (p : RectangularOutflowProfile hL hH)
    (q : RectangularInteriorWind hL hH) :
    ∃ (k : RectangularOutflowProfileBounds hL hH p) (P : ℝ), 0 < P ∧
      ∀ ε > 0, let c := rectangularInteriorWindMargin ε P ‖q.divergence‖
        0 < c → GalerkinHessianRegularity (ContinuousLinearMap.toLinearMap₁₂ (AQ[p,q,ε])) K
          (RectangularOutflowProfileBounds.primal hL hH p k ε P * (1 + ‖q.wind‖ * c⁻¹))
          (RectangularOutflowProfileBounds.adjoint hL hH p k ε P *
            (1 + (‖q.wind‖ + ‖q.divergence‖) * c⁻¹)) := by
  obtain ⟨k⟩ := p.exists_bounds hL hH
  obtain ⟨P, hP, hp⟩ := rectangularOutflow_poincare hL hH
  exact ⟨k, P, hP, fun ε hε hc ↦ rectangularInteriorWind_hessian hL hH p k q hε hP hp hc⟩

section Strip

local notation "e" => fun i : Fin 2 ↦ EuclideanSpace.single i (1 : ℝ)

private def stripVelocity (H α : ℝ) (x : V) : V :=
  (α * (x 1 * (H - x 1))) • e 1

private def stripDivergence (H α : ℝ) (x : V) : ℝ :=
  α * (H - 2 * x 1)

private theorem stripVelocity_smooth (H α : ℝ) : ContDiff ℝ 1 (stripVelocity H α) := by
  unfold stripVelocity
  let y : V →L[ℝ] ℝ := EuclideanSpace.proj 1
  change ContDiff ℝ 1 (fun x ↦ (α * (y x * (H - y x))) • e 1)
  fun_prop

private theorem stripVelocity_div (H α : ℝ) (x : V) :
    EuclideanSpace.div (stripVelocity H α) x = stripDivergence H α x := by
  let y : V →L[ℝ] ℝ := EuclideanSpace.proj 1
  have hy := (y.hasFDerivAt (x := x)).mul ((y.hasFDerivAt (x := x)).const_sub H)
  have h := (hy.const_mul α).smul_const (e 1)
  change HasFDerivAt (stripVelocity H α) _ x at h
  rw [EuclideanSpace.div, h.fderiv, Fin.sum_univ_two]
  simp [y, stripDivergence, EuclideanSpace.single, smul_eq_mul]
  ring

private theorem stripDivergence_cont (H α : ℝ) : Continuous (stripDivergence H α) := by
  unfold stripDivergence
  let y : V →L[ℝ] ℝ := EuclideanSpace.proj 1
  change Continuous (fun x ↦ α * (H - 2 * y x))
  fun_prop

include hL hH in
private theorem stripVelocity_memLp {a : ℝ} (α : ℝ) :
    MemLp ((rectangularCavity a H : Set V).indicator (stripVelocity H α)) ⊤ Vol := by
  exact ((stripVelocity_smooth H α).continuous.memLp_restrict_of_isCompact_closure
    (B).isBounded.isCompact_closure).indicator
      (rectangularCavity a H).isOpen.measurableSet.nullMeasurableSet

include hL hH in
private theorem stripDivergence_memLp {a : ℝ} (α : ℝ) :
    MemLp ((rectangularCavity a H : Set V).indicator (stripDivergence H α)) ⊤ Vol := by
  exact ((stripDivergence_cont H α).memLp_restrict_of_isCompact_closure
    (B).isBounded.isCompact_closure).indicator
      (rectangularCavity a H).isOpen.measurableSet.nullMeasurableSet

private theorem restrict_strip {a : ℝ} (haL : a ≤ L) :
    (Vol).restrict (rectangularCavity a H : Set V) =
      volume.restrict (rectangularCavity a H : Set V) := by
  rw [Measure.restrict_restrict (rectangularCavity a H).isOpen.measurableSet]
  congr 1
  exact inter_eq_left.2 fun _ hx ↦ ⟨⟨hx.1.1, hx.1.2.trans_le haL⟩, hx.2⟩

private theorem stripVelocity_normal_zero {a : ℝ} (ha : 0 < a) (α : ℝ) :
    ∀ᵐ x ∂(rectangularCavityBoundaryData ha hH).σ,
      ⟪stripVelocity H α x, (rectangularCavityBoundaryData ha hH).ν x⟫_ℝ = 0 := by
  filter_upwards [(rectangularCavitySurface ha hH).ae_openFaces] with x hx
  obtain ⟨w, hw⟩ := hx
  change ⟪stripVelocity H α x, rectangularCavityNormal a H x⟫_ℝ = _
  rw [rectangularCavityNormal_eq_wall ha hH w hw]
  cases w
  · simp [stripVelocity, CavityWall.normal, planeVector,
      EuclideanSpace.inner_single_right, EuclideanSpace.single]
  · simp [stripVelocity, CavityWall.normal, planeVector,
      EuclideanSpace.inner_single_right, EuclideanSpace.single]
  · have hy : x 1 = 0 := hw.1
    simp [stripVelocity, hy]
  · have hy : x 1 = H := hw.1
    simp [stripVelocity, hy]

include hH in
private theorem stripGreen {a : ℝ} (ha : 0 < a) (α : ℝ)
    (φ : V → ℝ) (hφ : ContDiff ℝ 1 φ) :
    (∫ x in (rectangularCavity a H : Set V), ⟪stripVelocity H α x, gradient φ x⟫_ℝ) +
      (∫ x in (rectangularCavity a H : Set V), stripDivergence H α x * φ x) = 0 := by
  let S := rectangularCavity a H
  let Bs := rectangularCavityBoundaryData ha hH
  have hW := stripVelocity_smooth H α
  have hF := hφ.smul hW
  have hG := Bs.integral_div_eq_of_contDiff hF
  have hB : (∫ x, ⟪φ x • stripVelocity H α x, Bs.ν x⟫_ℝ ∂Bs.σ) = 0 := by
    rw [← integral_zero (μ := Bs.σ) (α := V) (G := ℝ)]
    apply integral_congr_ae
    filter_upwards [stripVelocity_normal_zero hH ha α] with x hx
    change ⟪φ x • stripVelocity H α x, Bs.ν x⟫_ℝ = 0
    rw [real_inner_smul_left, hx, mul_zero]
  have hg : Continuous (gradient φ) :=
    (InnerProductSpace.toDualReal V).symm.continuous.comp (hφ.continuous_fderiv one_ne_zero)
  have h₁ : IntegrableOn (fun x ↦ ⟪stripVelocity H α x, gradient φ x⟫_ℝ) (S : Set V) :=
    Bs.integrableOn_of_continuousOn (hW.continuous.inner hg).continuousOn
  have h₂ : IntegrableOn (fun x ↦ stripDivergence H α x * φ x) (S : Set V) :=
    Bs.integrableOn_of_continuousOn ((stripDivergence_cont H α).mul hφ.continuous).continuousOn
  rw [← integral_add h₁ h₂]
  calc
    _ = ∫ x in (S : Set V), EuclideanSpace.div (fun y ↦ φ y • stripVelocity H α y) x := by
      apply integral_congr_ae
      exact Eventually.of_forall fun x ↦ by
        dsimp only
        rw [EuclideanSpace.div_smul_fun (hφ.differentiable one_ne_zero x)
          (hW.differentiable one_ne_zero x), stripVelocity_div,
          real_inner_comm (gradient φ x) (stripVelocity H α x), mul_comm (φ x)]
    _ = _ := hG.trans hB

/-- A strip with a tangential wind jump at its vertical interface. Its vertical
component is $\alpha y(H-y)$ inside the strip and zero outside. The weak
divergence is the ordinary vertical derivative inside the strip. -/
def rectangularInteriorWind_strip {a : ℝ} (ha : 0 < a) (haL : a ≤ L)
    (α : ℝ) : RectangularInteriorWind hL hH where
  wind := (stripVelocity_memLp hL hH (a := a) α).toLp _
  divergence := (stripDivergence_memLp hL hH (a := a) α).toLp _
  normal_zero := by
    intro φ hφ
    let S := rectangularCavity a H
    let wind : Lp V ⊤ Vol := (stripVelocity_memLp hL hH (a := a) α).toLp _
    let div : Lp ℝ ⊤ Vol := (stripDivergence_memLp hL hH (a := a) α).toLp _
    have hw : (∫ x, ⟪wind x, gradient φ x⟫_ℝ ∂Vol) =
        ∫ x in (S : Set V), ⟪stripVelocity H α x, gradient φ x⟫_ℝ := by
      rw [← restrict_strip (H := H) haL]
      rw [← integral_indicator S.isOpen.measurableSet]
      exact integral_congr_ae ((stripVelocity_memLp hL hH (a := a) α).coeFn_toLp.mono
        fun x hx ↦ by
          change wind x = _ at hx
          dsimp only
          rw [hx]
          by_cases hm : x ∈ (S : Set V) <;> simp [S, hm])
    have hd : (∫ x, div x * φ x ∂Vol) =
        ∫ x in (S : Set V), stripDivergence H α x * φ x := by
      rw [← restrict_strip (H := H) haL]
      rw [← integral_indicator S.isOpen.measurableSet]
      exact integral_congr_ae ((stripDivergence_memLp hL hH (a := a) α).coeFn_toLp.mono
        fun x hx ↦ by
          change div x = _ at hx
          dsimp only
          rw [hx]
          by_cases hm : x ∈ (S : Set V) <;> simp [S, hm])
    have hz : (∫ x, (0 : Lp ℝ ⊤ (B).σ) x * φ x ∂(B).σ) = 0 := by
      rw [← integral_zero (μ := (B).σ) (α := V) (G := ℝ)]
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_zero ℝ ⊤ (B).σ] with x hx
      change (0 : Lp ℝ ⊤ (B).σ) x * φ x = 0
      rw [hx, Pi.zero_apply, zero_mul]
    change (∫ x, ⟪wind x, gradient φ x⟫_ℝ ∂Vol) + (∫ x, div x * φ x ∂Vol) = _
    rw [hw, hd, hz]
    exact stripGreen hH ha α φ hφ

/-- The weak divergence of the strip is bounded by the amplitude times the
height, independently of the horizontal position of the interface. -/
theorem rectangularInteriorWind_strip_divergence_norm {a : ℝ} (ha : 0 < a)
    (haL : a ≤ L) (α : ℝ) :
    ‖(rectangularInteriorWind_strip hL hH ha haL α).divergence‖ ≤ |α| * H := by
  apply Lp.norm_top_le_of_ae_bound (by positivity)
  filter_upwards [(stripDivergence_memLp hL hH (a := a) α).coeFn_toLp,
    ae_restrict_mem (D).isOpen.measurableSet] with x hx hD
  change ‖((stripDivergence_memLp hL hH (a := a) α).toLp _) x‖ ≤ _
  rw [hx]
  by_cases hs : x ∈ (rectangularCavity a H : Set V)
  · rw [indicator_of_mem hs, stripDivergence, Real.norm_eq_abs, abs_mul]
    refine mul_le_mul_of_nonneg_left (abs_le.2 ⟨?_, ?_⟩) (abs_nonneg _)
    · linarith [hD.2.2]
    · linarith [hD.2.1]
  · rw [indicator_of_notMem hs, norm_zero]
    positivity

private theorem closure_rightStrip {a : ℝ} (haL : a < L) (hH : 0 < H) :
    closure {x : V | x 0 ∈ Ioo a L ∧ x 1 ∈ Ioo 0 H} =
      {x : V | x 0 ∈ Icc a L ∧ x 1 ∈ Icc 0 H} := by
  let shift : V ≃ₜ V := Homeomorph.addRight (-planeVector a 0)
  have he : {x : V | x 0 ∈ Ioo a L ∧ x 1 ∈ Ioo 0 H} =
      shift ⁻¹' (rectangularCavity (L - a) H : Set V) := by
    ext x
    change (x 0 ∈ Ioo a L ∧ x 1 ∈ Ioo 0 H) ↔
      ((x + -planeVector a 0) 0 ∈ Ioo 0 (L - a) ∧ (x + -planeVector a 0) 1 ∈ Ioo 0 H)
    simp only [PiLp.add_apply, PiLp.neg_apply, planeVector_zero_coord, planeVector_one_coord,
      neg_zero, add_zero, mem_Ioo]
    constructor
    · rintro ⟨⟨ha, hL⟩, hy⟩
      exact ⟨⟨by linarith, by linarith⟩, hy⟩
    · rintro ⟨⟨ha, hL⟩, hy⟩
      exact ⟨⟨by linarith, by linarith⟩, hy⟩
  rw [he, ← shift.preimage_closure, closure_rectangularCavity (sub_pos.2 haL) hH]
  ext x
  change ((x + -planeVector a 0) 0 ∈ Icc 0 (L - a) ∧ (x + -planeVector a 0) 1 ∈ Icc 0 H)
    ↔ (x 0 ∈ Icc a L ∧ x 1 ∈ Icc 0 H)
  simp only [PiLp.add_apply, PiLp.neg_apply, planeVector_zero_coord, planeVector_one_coord,
    neg_zero, add_zero, mem_Icc]
  constructor
  · rintro ⟨⟨ha, hL⟩, hy⟩
    exact ⟨⟨by linarith, by linarith⟩, hy⟩
  · rintro ⟨⟨ha, hL⟩, hy⟩
    exact ⟨⟨by linarith, by linarith⟩, hy⟩

/-- A nonzero strip wind has no continuous representative even in the open
physical rectangle. The jump is tangential to the vertical interface. -/
theorem rectangularInteriorWind_strip_no_continuous {a : ℝ} (ha : 0 < a)
    (haL : a < L) {α : ℝ} (hα : α ≠ 0) :
    ¬ ∃ W : V → V, ContinuousOn W (D : Set V) ∧
      W =ᵐ[Vol] (rectangularInteriorWind_strip hL hH ha haL.le α).wind := by
  rintro ⟨W, hW, hw⟩
  let S := rectangularCavity a H
  let R : Set V := {x | x 0 ∈ Ioo a L ∧ x 1 ∈ Ioo 0 H}
  have hRo : IsOpen R :=
    (isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous).inter
      (isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous)
  let x := planeVector a (H / 2)
  have hx : x ∈ (D : Set V) := by
    change x 0 ∈ Ioo 0 L ∧ x 1 ∈ Ioo 0 H
    simpa only [x, planeVector_zero_coord, planeVector_one_coord] using
      (show a ∈ Ioo 0 L ∧ H / 2 ∈ Ioo 0 H from ⟨⟨ha, haL⟩, ⟨by linarith, by linarith⟩⟩)
  have hxS : x ∈ closure (S : Set V) := by
    rw [closure_rectangularCavity ha hH]
    exact ⟨⟨by simpa [x] using ha.le, by simp [x]⟩, ⟨hx.2.1.le, hx.2.2.le⟩⟩
  have hxR : x ∈ closure R := by
    change x ∈ closure {z : V | z 0 ∈ Ioo a L ∧ z 1 ∈ Ioo 0 H}
    rw [closure_rightStrip haL hH]
    exact ⟨⟨by simp [x], hx.1.2.le⟩, ⟨hx.2.1.le, hx.2.2.le⟩⟩
  have hd : W =ᵐ[Vol] (S : Set V).indicator (stripVelocity H α) :=
    hw.trans (stripVelocity_memLp hL hH (a := a) α).coeFn_toLp
  have hSD : (S : Set V) ⊆ (D : Set V) :=
    fun _ hy ↦ ⟨⟨hy.1.1, hy.1.2.trans haL⟩, hy.2⟩
  have hRD : R ⊆ (D : Set V) := fun _ hy ↦ ⟨⟨ha.trans hy.1.1, hy.1.2⟩, hy.2⟩
  have hS : EqOn W (stripVelocity H α) (S : Set V) := by
    apply Measure.eqOn_open_of_ae_eq (μ := volume) _ S.isOpen (hW.mono hSD)
      (stripVelocity_smooth H α).continuous.continuousOn
    filter_upwards [ae_mono (Measure.restrict_mono hSD le_rfl) hd,
      ae_restrict_mem S.isOpen.measurableSet] with y hy h
    exact hy.trans (indicator_of_mem h _)
  have hR : EqOn W (fun _ ↦ (0 : V)) R := by
    apply Measure.eqOn_open_of_ae_eq (μ := volume) _ hRo (hW.mono hRD) continuousOn_const
    filter_upwards [ae_mono (Measure.restrict_mono hRD le_rfl) hd,
      ae_restrict_mem hRo.measurableSet] with y hy h
    have hn : y ∉ (S : Set V) := fun hyS ↦ (not_lt_of_ge h.1.1.le) hyS.1.2
    exact hy.trans (indicator_of_notMem hn _)
  have hleft := hS.of_subset_closure (hW.mono (insert_subset hx hSD))
    (stripVelocity_smooth H α).continuous.continuousOn (subset_insert x (S : Set V))
    (insert_subset hxS subset_closure) (mem_insert x (S : Set V))
  have hright := hR.of_subset_closure (hW.mono (insert_subset hx hRD)) continuousOn_const
    (subset_insert x R) (insert_subset hxR subset_closure) (mem_insert x R)
  have hzero := congrArg (fun v : V ↦ v 1) (hleft.symm.trans hright)
  have hpos : 0 < H / 2 * (H - H / 2) := mul_pos (by linarith) (by linarith)
  apply mul_ne_zero hα hpos.ne'
  simpa [stripVelocity, x, PiLp.smul_apply, EuclideanSpace.single] using hzero

/-- Adding the nonzero strip to a smooth base wind still gives a total
physical wind with no continuous representative in the rectangle. -/
theorem rectangularInteriorWind_strip_total_no_continuous (p : RectangularOutflowProfile hL hH)
    {a : ℝ} (ha : 0 < a) (haL : a < L) {α : ℝ} (hα : α ≠ 0) :
    let q := rectangularInteriorWind_strip hL hH ha haL.le α
    let w := RectangularOutflowProfile.volumeWind hL hH p
    ¬ ∃ U : V → V, ContinuousOn U (D : Set V) ∧ U =ᵐ[Vol] (w + q.wind : Lp V ⊤ Vol) := by
  intro q w h
  obtain ⟨U, hU, he⟩ := h
  apply rectangularInteriorWind_strip_no_continuous hL hH ha haL hα
  refine ⟨U - p.field, hU.sub p.wind_smooth.continuous.continuousOn, ?_⟩
  have hw : (w : V → V) =ᵐ[Vol] p.field :=
    coeFn_closureWindLp B p.wind_smooth.continuous.continuousOn
  filter_upwards [he, Lp.coeFn_add w q.wind, hw] with x hx hy hz
  change U x - p.field x = q.wind x
  rw [hx, hy, Pi.add_apply, hz]
  abel

/-- An explicit sufficient diffusivity condition for the strip perturbation. -/
theorem rectangularInteriorWind_strip_margin {a : ℝ} (ha : 0 < a) (haL : a ≤ L)
    {ε P α : ℝ} (h : |α| * H / 2 < ε / P ^ 2) :
    0 < rectangularInteriorWindMargin ε P
      ‖(rectangularInteriorWind_strip hL hH ha haL α).divergence‖ := by
  unfold rectangularInteriorWindMargin
  apply sub_pos.2
  exact (div_le_div_of_nonneg_right
    (rectangularInteriorWind_strip_divergence_norm hL hH ha haL α) (by norm_num)).trans_lt h

end Strip

end

end ElmanSilvesterWathen.Chapter07
