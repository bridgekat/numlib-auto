/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Sobolev.Inequality.Friedrichs
import Numlib.Analysis.Variational.Galerkin.Compact.CompactGalerkinStability
import NumlibSurface.ElmanSilvesterWathen.Chapter09.FractionalStepProjectionBoundary
import NumlibSurface.ElmanSilvesterWathen.Chapter10.Section02

/-!
# Elman, Silvester and Wathen, Chapter 9: The mean-zero weak Neumann projection of a physical velocity

This module accompanies Chapter 9 of [elman2014finite]. The physical weak gradient sends a scalar
Sobolev function to its vector of spatial $L^2$ weak derivatives.
-/

namespace ElmanSilvesterWathen.Chapter09

open Chapter03 Chapter10 EuclideanSpace Filter MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped InnerProductSpace

noncomputable section

variable {d : ℕ} (Ω : Opens (FlowSpace d))

local notation "V" => FlowSpace d
local notation "H" => SobolevEuclidean d 1 2 Ω
local notation "U" => VelocityL2 Ω
local notation "𝔟" => OrthonormalBasis.toBasis (basisFun (Fin d) ℝ)
local notation "vol" => Measure.restrict (volume : Measure (FlowSpace d)) (Ω : Set (FlowSpace d))

/-- The physical weak gradient sends a scalar Sobolev function to its
vector of spatial $L^2$ weak derivatives. -/
def fractionalStepWeakGradient : H →L[ℝ] U :=
  (PiLp.continuousLinearEquiv 2 ℝ _).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i => weakDerivL ℝ 𝔟 1 2 Ω volume (MultiIndexLE.single i))

/-- The Dirichlet energy pairs the actual weak gradients. -/
theorem fractionalStepWeakGradient_inner (p q : H) :
    ⟪fractionalStepWeakGradient Ω p, fractionalStepWeakGradient Ω q⟫_ℝ =
      Elliptic.dirichletForm Ω p q := by
  rw [PiLp.inner_apply, Elliptic.dirichletForm_apply_inner]
  rfl

variable [IsFiniteMeasure ((volume : Measure (FlowSpace d)).restrict (Ω : Set (FlowSpace d)))]

/-- The mean-zero gauge, realized as the kernel of the physical volume integral. -/
def fractionalStepPressureMean : H →L[ℝ] ℝ :=
  (innerSL ℝ (stokesConstantPressure Ω)).comp (fnL ℝ 𝔟 1 2 Ω volume)

/-- The pressure gauge integrates the Sobolev volume representative. -/
theorem fractionalStepPressureMean_apply (p : H) :
    fractionalStepPressureMean Ω p = ∫ x, fn p x ∂vol := by
  unfold fractionalStepPressureMean
  rw [ContinuousLinearMap.comp_apply]
  exact stokesConstantPressure_inner Ω _

/-- The homogeneous physical pressure gauge for the weak Neumann solve. -/
abbrev fractionalStepMeanZeroPressure := (fractionalStepPressureMean Ω).ker

local notation "X" => fractionalStepMeanZeroPressure Ω
local notation "G" => fractionalStepWeakGradient Ω
local notation "M" => fractionalStepPressureMean Ω
local notation "val" => fnL ℝ 𝔟 1 2 Ω volume

private theorem exists_gaugeConstant (hb : Bornology.IsBounded (Ω : Set V))
    (hΩ : (Ω : Set V).Nonempty) : ∃ c : H, M c ≠ 0 ∧ G c = 0 := by
  have h : MemSobolev (fun _ : V => (1 : ℝ)) 1 2 Ω (volume : Measure V) :=
    contDiff_const.memSobolev_of_isBounded hb 2
  obtain ⟨c, hc⟩ := (h.memSobolevMultiIndex (b := 𝔟)).exists_sobolevMultiIndex
  refine ⟨c, ?_, ?_⟩
  · rw [fractionalStepPressureMean_apply, integral_congr_ae hc, integral_const,
      smul_eq_mul, mul_one, Measure.real, Measure.restrict_apply_univ]
    exact ENNReal.toReal_ne_zero.mpr ⟨(Ω.isOpen.measure_pos volume hΩ).ne', hb.measure_lt_top.ne⟩
  · apply PiLp.ext
    intro i
    change weakDeriv c (MultiIndexLE.single i) = 0
    apply Lp.eq_zero_iff_ae_eq_zero.mpr
    have hc' := Elliptic.weakDeriv_single_ae_eq_fderiv_of_contDiffOn Ω contDiffOn_const hc i
    filter_upwards [hc'] with x hx
    simp [hx]

set_option maxHeartbeats 2600000 in
-- Solve on the closed mean-zero gauge, then subtract a constant from every unrestricted test.
/-- The weak Neumann equation has a unique mean-zero pressure impulse for
each physical intermediate $L^2$ velocity. Subtracting its gradient
makes the corrected velocity orthogonal to every weak gradient and
gives the exact kinetic-energy decomposition. -/
theorem fractionalStepWeakNeumann_existsUnique
    (hb : Bornology.IsBounded (Ω : Set V)) (hΩ : (Ω : Set V).Nonempty)
    {C : ℝ} (hP : ∀ p : H, M p = 0 → ‖weakDeriv p 0‖ ≤ C * gradNorm p)
    (v : U) :
    ∃! p : X,
      (∀ q : H, ⟪v - G p, G q⟫_ℝ = 0) ∧
        ‖v - G p‖ ^ 2 + ‖G p‖ ^ 2 = ‖v‖ ^ 2 := by
  let a := (Elliptic.dirichletForm Ω).restrict X
  let α := (C ^ 2 + 1)⁻¹
  have hα : 0 < α := by dsimp only [α]; positivity
  have ha : a.IsCoerciveWith α := by
    intro p
    change α * ‖p.val‖ ^ 2 ≤ Elliptic.dirichletForm Ω p.val p.val
    rw [Elliptic.dirichletForm_self_eq_gradNorm_sq, Chapter01.definition_1_4]
    have h := pow_le_pow_left₀ (norm_nonneg _) (hP p.val p.property) 2
    rw [mul_pow] at h
    change ‖fnL ℝ 𝔟 1 2 Ω volume p.val‖ ^ 2 ≤ C ^ 2 * gradNorm p.val ^ 2 at h
    dsimp only [α]
    rw [← div_eq_inv_mul, div_le_iff₀ (by positivity)]
    nlinarith only [h]
  let hclose : IsClosed (X : Set H) := (M).isClosed_ker
  let _ : CompleteSpace X := hclose.completeSpace_coe
  obtain ⟨S, hS, _⟩ := a.exists_solutionEquiv hα ha
  let load := (innerSL ℝ v).comp ((G).comp (X).subtypeL)
  let p := S load
  obtain ⟨c, hc, hGc⟩ := exists_gaugeConstant Ω hb hΩ
  have hp (q : H) : ⟪G p, G q⟫_ℝ = ⟪v, G q⟫_ℝ := by
    have hq₀ : M (q - (M q / M c) • c) = 0 := by
      rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hc, sub_self]
    let q₀ : X := ⟨q - (M q / M c) • c, hq₀⟩
    have hG : G q₀ = G q := by
      change G (q - (M q / M c) • c) = _
      rw [map_sub, map_smul, hGc, smul_zero, sub_zero]
    have hz := hS load q₀
    change Elliptic.dirichletForm Ω (p : H) (q₀ : H) = ⟪v, G q₀⟫_ℝ at hz
    rwa [← fractionalStepWeakGradient_inner, hG] at hz
  refine ⟨p, ⟨fun q => by rw [inner_sub_left, hp q, sub_self], ?_⟩, ?_⟩
  · rw [norm_sub_sq_real, ← hp p, real_inner_self_eq_norm_sq]
    ring
  · rintro u ⟨hu, _⟩
    let e := u - p
    have he : a e e = 0 := by
      have hh := hu (e : H)
      rw [inner_sub_left, sub_eq_zero] at hh
      change Elliptic.dirichletForm Ω (e : H) (e : H) = 0
      rw [← fractionalStepWeakGradient_inner]
      change ⟪G ((u : H) - p), G (e : H)⟫_ℝ = 0
      rw [map_sub, inner_sub_left, hp (e : H), hh, sub_self]
    have hzero : ‖e‖ = 0 := by
      have h : α * ‖e‖ ^ 2 ≤ 0 := by simpa only [he, RCLike.zero_re] using ha e
      have h' := nonpos_of_mul_nonpos_right h hα
      nlinarith only [h', norm_nonneg e]
    exact sub_eq_zero.mp (norm_eq_zero.mp hzero)

set_option maxHeartbeats 1800000 in
-- A vanishing weak derivative on the connected domain makes the pressure constant.
private theorem meanZero_eq_zero_of_gradient_eq_zero (hΩ : IsConnected (Ω : Set V))
    (p : H) (hp : M p = 0) (hg : G p = 0) : p = 0 := by
  obtain ⟨w, hw, _, hcoord, _⟩ := exists_hasWeakFDerivOn_fn p
  have hpartials (i : Fin d) : weakDeriv p (MultiIndexLE.single i) = 0 :=
    congrArg (fun z : U => z i) hg
  have hf (i : Fin d) : (fun x => w x (𝔟 i)) =ᵐ[vol] fun _ => 0 := by
    have h := hcoord i
    rw [hpartials i] at h
    exact h.trans (Lp.coeFn_zero _ _ _)
  have hz : w =ᵐ[vol] 0 := by
    filter_upwards [ae_all_iff.2 hf] with x hx
    exact ContinuousLinearMap.coe_injective ((𝔟).ext fun i => hx i)
  obtain ⟨c, hc⟩ := hw.ae_eq_const_of_isPreconnected hz hΩ.isPreconnected
  have hm := hp
  rw [fractionalStepPressureMean_apply, integral_congr_ae hc, integral_const, smul_eq_mul,
    Measure.real, Measure.restrict_apply_univ] at hm
  have hv : (volume (Ω : Set V)).toReal ≠ 0 := by
    apply ENNReal.toReal_ne_zero.mpr
    refine ⟨(Ω.isOpen.measure_pos volume hΩ.nonempty).ne', ?_⟩
    simpa only [Measure.restrict_apply_univ] using (measure_lt_top vol univ).ne
  have hc₀ := (mul_eq_zero.mp hm).resolve_left hv
  apply ext_of_fn_ae_eq
  rw [hc₀] at hc
  exact hc.trans (fn_zero (F := ℝ) (b := 𝔟) (k := 1) (p := 2) (Ω := Ω) (μ := volume)).symm

set_option maxHeartbeats 3000000 in
-- Remove the compact mass part of the Sobolev inner product on the connected pressure gauge.
/-- A connected finite-volume Sobolev extension domain has a Poincaré
bound on the physical mean-zero pressures. -/
theorem fractionalStepMeanZeroPressure_poincare
    (hΩ : IsConnected (Ω : Set V)) (hExt : IsSobolevExtensionDomain d 2 Ω) :
    ∃ C > 0, ∀ p : H, M p = 0 → ‖weakDeriv p 0‖ ≤ C * gradNorm p := by
  let _ : CompleteSpace X := (M).isClosed_ker.completeSpace_coe
  let a : SesqForm ℝ X := innerSL ℝ
  let W : X →L[ℝ] StokesPressure Ω := (val).comp (X).subtypeL
  let b : SesqForm ℝ X := -SesqForm.ofOperator ((ContinuousLinearMap.adjoint W).comp W)
  have hb : IsCompactOperator b := by
    have hv : volume (Ω : Set V) ≠ ⊤ := by
      simpa only [Measure.restrict_apply_univ] using (measure_lt_top vol univ).ne
    have hval : IsCompactOperator val := by
      let : Fact (1 ≤ ((2 : NNReal) : ENNReal)) := ⟨by norm_num⟩
      have h := (SobolevEuclidean.isCompactEmbedding_toLp_self_of_isSobolevExtensionDomain
        (p := 2) hExt hv).isCompactOperator
      rwa [toLpₗ_self] at h
    have hW : IsCompactOperator W := hval.comp_clm (X).subtypeL
    exact ((hW.clm_comp (ContinuousLinearMap.adjoint W)).clm_comp (innerSL ℝ)).neg
  have hab (p q : X) : (a + b) p q = ⟪G p, G q⟫_ℝ := by
    change ⟪(p : H), (q : H)⟫_ℝ -
      ⟪ContinuousLinearMap.adjoint W (W p), q⟫_ℝ = ⟪G p, G q⟫_ℝ
    rw [ContinuousLinearMap.adjoint_inner_left, Chapter01.poissonH1_inner,
      fractionalStepWeakGradient_inner]
    change ⟪W p, W q⟫_ℝ + _ - ⟪W p, W q⟫_ℝ = _
    ring
  have hk (p : X) (hp : ∀ q : X, (a + b) p q = 0) : p = 0 := by
    have hz := hp p
    rw [hab, real_inner_self_eq_norm_sq] at hz
    have hG : G p = 0 := norm_eq_zero.mp ((pow_eq_zero_iff (by decide : 2 ≠ 0)).mp hz)
    exact Subtype.ext (meanZero_eq_zero_of_gradient_eq_zero Ω hΩ p p.property hG)
  let K (_j : ℕ) : Submodule ℝ X := ⊤
  let Kcomplete (j : ℕ) : CompleteSpace (K j) :=
    (show IsClosed ((K j) : Set X) from by
      rw [show ((K j) : Set X) = univ from rfl]
      exact isClosed_univ).completeSpace_coe
  obtain ⟨β, hβ, hbound⟩ := @SesqForm.exists_eventually_galerkin_infSup_of_isCompactOperator
    X _ _ _ a b 1 zero_lt_one SesqForm.innerSL_isCoerciveWith hb hk K Kcomplete
    (fun p δ hδ => Eventually.of_forall fun j =>
      ⟨p, Submodule.mem_top, by rwa [sub_self, norm_zero]⟩)
  obtain ⟨j, hj⟩ := hbound.exists
  refine ⟨(‖G‖ + 1) / β, by positivity, fun p hp => ?_⟩
  let x : X := ⟨p, hp⟩
  let z : K j := ⟨x, Submodule.mem_top⟩
  have hgrad : ‖G p‖ = gradNorm p := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← real_inner_self_eq_norm_sq, fractionalStepWeakGradient_inner,
      Elliptic.dirichletForm_self_eq_gradNorm_sq]
    rfl
  have hnorm : β * ‖p‖ ≤ ‖G‖ * gradNorm p := by
    have hn := mul_nonneg (norm_nonneg (G)) (show 0 ≤ gradNorm p from norm_nonneg _)
    refine (hj z).trans (ContinuousLinearMap.opNorm_le_bound _ hn fun q => ?_)
    change ‖(a + b) z.val q.val‖ ≤ _
    rw [hab]
    refine (norm_inner_le_norm _ _).trans ?_
    change ‖G p‖ * ‖G (q.val : H)‖ ≤ ‖G‖ * gradNorm p * ‖q‖
    rw [hgrad, mul_comm ‖G‖, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((G).le_opNorm (q.val : H)) (norm_nonneg _)
  have hl2 : ‖weakDeriv p 0‖ ≤ ‖p‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [Chapter01.definition_1_4]
    exact le_add_of_nonneg_right (sq_nonneg _)
  refine hl2.trans ?_
  calc
    ‖p‖ ≤ ‖G‖ * gradNorm p / β := (le_div_iff₀ hβ).2 (by simpa [mul_comm] using hnorm)
    _ ≤ (‖G‖ + 1) * gradNorm p / β :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)) hβ.le
    _ = _ := by ring

/-- On a connected bounded Sobolev extension domain the mean-zero pressure
projection exists for every physical intermediate velocity. -/
theorem fractionalStepWeakNeumann_existsUnique_ofExtension
    (hb : Bornology.IsBounded (Ω : Set V)) (hΩ : IsConnected (Ω : Set V))
    (hExt : IsSobolevExtensionDomain d 2 Ω) (v : U) :
    ∃! p : X,
      (∀ q : H, ⟪v - G p, G q⟫_ℝ = 0) ∧
        ‖v - G p‖ ^ 2 + ‖G p‖ ^ 2 = ‖v‖ ^ 2 := by
  obtain ⟨C, _, hP⟩ := fractionalStepMeanZeroPressure_poincare Ω hΩ hExt
  exact fractionalStepWeakNeumann_existsUnique Ω hb hΩ.nonempty hP v

set_option maxHeartbeats 2200000 in
-- Scaling the pressure impulse recovers the time-step pressure and projected velocity.
/-- For a nonzero time step the physical pressure has a unique mean-zero
weak Neumann realization. Its gradient correction satisfies the same
kinetic-energy decomposition as the pressure impulse. -/
theorem fractionalStepWeakNeumann_pressure
    (hb : Bornology.IsBounded (Ω : Set V)) (hΩ : IsConnected (Ω : Set V))
    (hExt : IsSobolevExtensionDomain d 2 Ω) (v : U) {k : ℝ} (hk : k ≠ 0) :
    ∃! p : X, (∀ q : H, k * Elliptic.dirichletForm Ω p q = ⟪v, G q⟫_ℝ) ∧
      ‖v - k • G p‖ ^ 2 + ‖k • G p‖ ^ 2 = ‖v‖ ^ 2 := by
  obtain ⟨π, hπ, huniq⟩ := fractionalStepWeakNeumann_existsUnique_ofExtension Ω hb hΩ hExt v
  let p : X := k⁻¹ • π
  have hkp : k • p = π := by
    dsimp only [p]
    rw [smul_smul, mul_inv_cancel₀ hk, one_smul]
  have hs (z : X) : G ((k • z : X) : H) = k • G z :=
    (G).map_smul k (z : H)
  have hG : k • G p = G π := (hs p).symm.trans (congrArg (fun z : X => G z) hkp)
  have he (z : X) (q : H) :
      k * Elliptic.dirichletForm Ω z q = ⟪G (k • z : X), G q⟫_ℝ := by
    rw [hs, real_inner_smul_left, fractionalStepWeakGradient_inner]
  refine ⟨p, ⟨?_, by simpa only [hG] using hπ.2⟩, ?_⟩
  · intro q
    rw [he, hkp]
    exact (sub_eq_zero.mp ((inner_sub_left _ _ _).symm.trans (hπ.1 q))).symm
  · rintro z ⟨hz, hnorm⟩
    have hu : k • z = π := huniq _ ⟨fun q => by
      rw [inner_sub_left, ← he, hz, sub_self], by simpa only [hs] using hnorm⟩
    have h := congrArg (fun y : X => k⁻¹ • y) hu
    simpa only [p, smul_smul, inv_mul_cancel₀ hk, one_smul] using h

end

end ElmanSilvesterWathen.Chapter09
