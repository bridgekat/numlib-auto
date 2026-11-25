/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Sobolev.Boundary.LipschitzDivergence

/-! # Agreement of outward normals on overlapping Lipschitz graphs -/

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology Pointwise ContDiff

noncomputable section

namespace EuclideanSpace

variable {d : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin (d + 1))
local notation "𝔼'" => EuclideanSpace ℝ (Fin d)

set_option maxHeartbeats 1000000 in
-- The affine-isometric coordinate simplification expands the normal and its vertical component.
/-- At a differentiable parameter of a graph, its outward normal points out of the
epigraph, and the opposite normal points into it. -/
theorem graphNormal_outward_of_differentiableAt
    {T : 𝔼 ≃ᵃⁱ[ℝ] 𝔼} {g : 𝔼' → ℝ} (x' : 𝔼') (hg : DifferentiableAt ℝ g x') :
    ∀ᶠ t in 𝓝[>] (0 : ℝ),
      graphParam T g x' + t • graphNormal T g (graphParam T g x') ∉ T ⁻¹' epigraph g ∧
      graphParam T g x' - t • graphNormal T g (graphParam T g x') ∈ T ⁻¹' epigraph g := by
  set c := graphDensity g x' with hcdef
  set a := gradient g x' with hadef
  have hc : 0 < c := graphDensity_pos (g := g) x'
  let h : ℝ → ℝ := fun t ↦ g (x' + (t * c⁻¹) • a) - g x' + t * c⁻¹
  have hmem : ∀ t : ℝ, graphParam T g x' + t • graphNormal T g (graphParam T g x')
      ∈ T ⁻¹' epigraph g ↔ h t < 0 := fun t ↦ by
    rw [mem_preimage, apply_graphParam_add_smul_graphNormal, snocLast_mem_epigraph]
    rw [← hcdef, ← hadef]
    change g (x' + (t * c⁻¹) • a) < g x' - t * c⁻¹ ↔
      g (x' + (t * c⁻¹) • a) - g x' + t * c⁻¹ < 0
    constructor <;> intro ht <;> linarith only [ht]
  have hline : HasDerivAt (fun t : ℝ ↦ x' + (t * c⁻¹) • a) (c⁻¹ • a) 0 := by
    have := (((hasDerivAt_id (0 : ℝ)).mul_const c⁻¹).smul_const a).const_add x'
    simpa using this
  have hg1 : HasDerivAt (fun t : ℝ ↦ g (x' + (t * c⁻¹) • a)) (fderiv ℝ g x' (c⁻¹ • a)) 0 := by
    have hgd : HasFDerivAt g (fderiv ℝ g x') (x' + ((0 : ℝ) * c⁻¹) • a) := by
      simpa using hg.hasFDerivAt
    exact hgd.comp_hasDerivAt 0 hline
  have hh : HasDerivAt h (c⁻¹ * ‖a‖ ^ 2 + c⁻¹) 0 := by
    have := (hg1.sub_const (g x')).add ((hasDerivAt_id (0 : ℝ)).mul_const c⁻¹)
    refine this.congr_deriv ?_
    rw [map_smul, smul_eq_mul, ← inner_gradient_eq_fderiv, ← hadef, real_inner_self_eq_norm_sq,
      one_mul]
  have hpos : 0 < c⁻¹ * ‖a‖ ^ 2 + c⁻¹ := by positivity
  have h0 : h 0 = 0 := by simp [h]
  filter_upwards [eventually_pos_and_neg_of_hasDerivAt_pos hh hpos h0] with t ⟨ht1, ht2⟩
  refine ⟨fun hmem' ↦ ?_, ?_⟩
  · rw [hmem] at hmem'
    linarith
  · rw [sub_eq_add_neg, ← neg_smul, hmem]
    exact ht2


private theorem fderiv_graphParam_comp_at
    {T₁ T₂ : 𝔼 ≃ᵃⁱ[ℝ] 𝔼} {g₁ g₂ : 𝔼' → ℝ} {V : Set 𝔼}
    (hc₁ : Continuous g₁) (hc₂ : Continuous g₂) (hV : IsOpen V)
    (hΩ : V ∩ T₁ ⁻¹' epigraph g₁ = V ∩ T₂ ⁻¹' epigraph g₂) {x' : 𝔼'}
    (hx' : x' ∈ graphParam T₁ g₁ ⁻¹' V)
    (hd₁ : DifferentiableAt ℝ g₁ x')
    (hd₂ : DifferentiableAt ℝ g₂ (graphTransition T₁ g₁ T₂ x')) :
    fderiv ℝ (graphParam T₁ g₁) x'
      = fderiv ℝ (graphParam T₂ g₂) (graphTransition T₁ g₁ T₂ x') ∘L
        fderiv ℝ (graphTransition T₁ g₁ T₂) x' := by
  have hD : graphParam T₁ g₁ ⁻¹' V ∈ 𝓝 x' :=
    (hV.preimage (continuous_graphParam hc₁)).mem_nhds hx'
  have heq : graphParam T₁ g₁ =ᶠ[𝓝 x'] graphParam T₂ g₂ ∘ graphTransition T₁ g₁ T₂ := by
    filter_upwards [hD] with y' hy'
    exact (graphParam_graphTransition hc₁ hc₂ hV hΩ hy').symm
  rw [heq.fderiv_eq]
  have h₁ := (hasFDerivAt_graphParam (T := T₁) hd₁.hasFDerivAt).differentiableAt
  have h₂ := (hasFDerivAt_graphParam (T := T₂) hd₂.hasFDerivAt).differentiableAt
  have hψ : DifferentiableAt ℝ (graphTransition T₁ g₁ T₂) x' := by
    exact ((contDiff_init (n := 1)).comp (contDiff_affineIsometryEquiv T₂)
      |>.differentiable one_ne_zero _).comp _ h₁
  exact fderiv_comp x' h₂ hψ

/-- The outward normals agree at a common point where both graph functions are
differentiable at the corresponding parameters. -/
theorem graphNormal_eq_of_differentiableAt
    {T₁ T₂ : 𝔼 ≃ᵃⁱ[ℝ] 𝔼} {g₁ g₂ : 𝔼' → ℝ} {V : Set 𝔼}
    (hc₁ : Continuous g₁) (hc₂ : Continuous g₂) (hV : IsOpen V)
    (hΩ : V ∩ T₁ ⁻¹' epigraph g₁ = V ∩ T₂ ⁻¹' epigraph g₂) {x : 𝔼}
    (hx : x ∈ frontier (T₁ ⁻¹' epigraph g₁) ∩ V)
    (hd₁ : DifferentiableAt ℝ g₁ (init (T₁ x)))
    (hd₂ : DifferentiableAt ℝ g₂ (init (T₂ x))) :
    graphNormal T₁ g₁ x = graphNormal T₂ g₂ x := by
  set x₁ := init (T₁ x) with hx₁def
  have hxeq : graphParam T₁ g₁ x₁ = x := graphParam_eq_of_mem_frontier hc₁ hx.1
  have hx₁ : x₁ ∈ graphParam T₁ g₁ ⁻¹' V := by
    change graphParam T₁ g₁ x₁ ∈ V
    rw [hxeq]; exact hx.2
  have hxeq₂ : graphParam T₂ g₂ (graphTransition T₁ g₁ T₂ x₁) = x := by
    rw [graphParam_graphTransition hc₁ hc₂ hV hΩ hx₁, hxeq]
  have hψ : graphTransition T₁ g₁ T₂ x₁ = init (T₂ x) := by
    rw [graphTransition, hxeq]
  have hd₂' : DifferentiableAt ℝ g₂ (graphTransition T₁ g₁ T₂ x₁) := hψ.symm ▸ hd₂
  set ν₁ := graphNormal T₁ g₁ x with hν₁
  set ν₂ := graphNormal T₂ g₂ x with hν₂
  -- both normals are orthogonal to the tangent space of chart 1
  have horth₁ : ∀ v, ⟪ν₁, fderiv ℝ (graphParam T₁ g₁) x₁ v⟫_ℝ = 0 := fun v ↦ by
    rw [hν₁, ← hxeq]
    exact inner_graphNormal_fderiv_graphParam hd₁ v
  have horth₂ : ∀ v, ⟪ν₂, fderiv ℝ (graphParam T₁ g₁) x₁ v⟫_ℝ = 0 := fun v ↦ by
    rw [hν₂, ← hxeq₂, fderiv_graphParam_comp_at hc₁ hc₂ hV hΩ hx₁ hd₁ hd₂',
      ContinuousLinearMap.comp_apply]
    exact inner_graphNormal_fderiv_graphParam hd₂' _
  -- hence `ν₂ = ⟪ν₂, ν₁⟫ ν₁`
  set c := ⟪ν₂, ν₁⟫_ℝ with hcdef
  have hν₁' : T₁.linearIsometryEquiv.symm (snocLast (gradient g₁ x₁) (-1))
      = graphDensity g₁ x₁ • ν₁ := by
    rw [hν₁, graphNormal, ← hx₁def, smul_smul, mul_inv_cancel₀ (graphDensity_ne_zero _), one_smul]
  have hz : T₁.linearIsometryEquiv (ν₂ - c • ν₁) = 0 := by
    refine eq_zero_of_inner_snocLast_eq_zero (a := gradient g₁ x₁) (fun v ↦ ?_) ?_
    · have hD : fderiv ℝ (graphParam T₁ g₁) x₁ v
          = T₁.linearIsometryEquiv.symm (snocLast v ⟪gradient g₁ x₁, v⟫_ℝ) := by
        rw [fderiv_graphParam hd₁, inner_gradient_eq_fderiv]
        rfl
      rw [← LinearIsometryEquiv.inner_map_map T₁.linearIsometryEquiv.symm,
        LinearIsometryEquiv.symm_apply_apply, ← hD, inner_sub_left, inner_smul_left, horth₁,
        horth₂]
      simp
    · rw [← LinearIsometryEquiv.inner_map_map T₁.linearIsometryEquiv.symm,
        LinearIsometryEquiv.symm_apply_apply, hν₁', inner_smul_right, inner_sub_left,
        inner_smul_left, real_inner_self_eq_norm_sq, norm_graphNormal, ← hcdef]
      simp
  have hν₂c : ν₂ = c • ν₁ := by
    have := (LinearIsometryEquiv.map_eq_zero_iff _).1 hz
    exact sub_eq_zero.1 this
  -- `|c| = 1`
  have hc1 : |c| = 1 := by
    have := norm_graphNormal (T := T₂) (g := g₂) x
    rw [← hν₂, hν₂c, norm_smul, norm_graphNormal, mul_one, Real.norm_eq_abs] at this
    exact this
  rcases abs_eq (zero_le_one) |>.1 hc1 with hc | hc
  · rw [hν₂c, hc, one_smul]
  -- the case `c = -1` contradicts the outward orientation of both normals
  exfalso
  have hout₁ := graphNormal_outward_of_differentiableAt (T := T₁) x₁ hd₁
  have hout₂ := graphNormal_outward_of_differentiableAt (T := T₂) _ hd₂'
  rw [hxeq] at hout₁
  rw [hxeq₂] at hout₂
  have hV' : ∀ᶠ t in 𝓝[>] (0 : ℝ), x + t • ν₁ ∈ V := by
    have ht : Tendsto (fun t : ℝ ↦ x + t • ν₁) (𝓝[>] 0) (𝓝 x) := by
      have : Tendsto (fun t : ℝ ↦ x + t • ν₁) (𝓝 0) (𝓝 (x + (0 : ℝ) • ν₁)) :=
        tendsto_const_nhds.add (tendsto_id.smul_const ν₁)
      rw [zero_smul, add_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    exact ht.eventually (hV.mem_nhds hx.2)
  obtain ⟨t, ⟨h1, _⟩, ⟨_, h2⟩, h3⟩ := (hout₁.and (hout₂.and hV')).exists
  apply h1
  have h4 : x - t • ν₂ = x + t • ν₁ := by
    rw [hν₂c, hc, neg_one_smul, smul_neg, sub_neg_eq_add]
  rw [h4] at h2
  have h5 : x + t • ν₁ ∈ V ∩ T₂ ⁻¹' epigraph g₂ := ⟨h3, h2⟩
  rw [← hΩ] at h5
  exact h5.2


end EuclideanSpace

/-- A Lipschitz self-map of a finite-dimensional real normed space sends Haar-null sets
to Haar-null sets. -/
theorem LipschitzWith.addHaar_image_eq_zero {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {f : E → E} {K : NNReal}
    (hf : LipschitzWith K f) {s : Set E} (hs : μ s = 0) : μ (f '' s) = 0 := by
  let A : E →L[ℝ] E := 0
  let m := Real.toNNReal (|A.det| + 1)
  have hm : ENNReal.ofReal |A.det| < (m : ℝ≥0∞) := by
    change ENNReal.ofReal |A.det| < ENNReal.ofReal (|A.det| + 1)
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith)
  have hpos : ∀ᶠ δ : NNReal in 𝓝[>] (0 : NNReal), 0 < δ := self_mem_nhdsWithin
  obtain ⟨δ, hδ, hvol⟩ := (hpos.and (addHaar_image_le_mul_of_det_lt μ A hm)).exists
  let r : ℝ := (δ : ℝ) / ((K : ℝ) + 1)
  have hr : 0 < r := div_pos (NNReal.coe_pos.mpr hδ) (by positivity)
  let F (x : E) := r • f x
  have hscale : r * (K : ℝ) ≤ δ := by
    dsimp [r]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith only [show 0 ≤ (δ : ℝ) from δ.coe_nonneg]
  have hA : ApproximatesLinearOn F A s δ := by
    intro x _ y _
    rw [show F x - F y - A (x - y) = r • (f x - f y) by simp [F, A, smul_sub],
      norm_smul, Real.norm_of_nonneg hr.le]
    calc
      r * ‖f x - f y‖ ≤ r * ((K : ℝ) * ‖x - y‖) :=
        mul_le_mul_of_nonneg_left (hf.norm_sub_le _ _) hr.le
      _ = r * (K : ℝ) * ‖x - y‖ := by rw [mul_assoc]
      _ ≤ (δ : ℝ) * ‖x - y‖ := mul_le_mul_of_nonneg_right hscale (norm_nonneg _)
  have hz : μ (F '' s) = 0 := le_antisymm (by simpa only [hs, mul_zero] using hvol s F hA) zero_le
  have hEq : f '' s = r⁻¹ • (F '' s) := by
    ext x
    change x ∈ f '' s ↔ x ∈ (fun y : E ↦ r⁻¹ • y) '' (F '' s)
    rw [image_image]
    simp only [F, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
  rw [hEq, Measure.addHaar_smul, hz, mul_zero]

namespace EuclideanSpace

variable {d : ℕ}
local notation "𝔼" => EuclideanSpace ℝ (Fin (d + 1))
local notation "𝔼'" => EuclideanSpace ℝ (Fin d)

private theorem lipschitzWith_graphTransition {T₁ T₂ : 𝔼 ≃ᵃⁱ[ℝ] 𝔼}
    {g : 𝔼' → ℝ} {K : NNReal} (hg : LipschitzWith K g) :
    LipschitzWith (1 + K) (graphTransition T₁ g T₂) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have hbound : dist (graphParam T₁ g x) (graphParam T₁ g y) ≤
      ((1 + K : NNReal) : ℝ) * dist x y := by
    rw [graphParam, graphParam, T₁.symm.dist_map, dist_eq_norm, dist_eq_norm]
    have heq : snocLast x (g x) - snocLast y (g y) = snocLast (x - y) (g x - g y) := by
      ext i
      induction i using Fin.lastCases <;> simp [PiLp.sub_apply]
    rw [heq]
    exact (norm_snocLast_le _ _).trans <| by
      have h := hg.norm_sub_le x y
      rw [Real.norm_eq_abs] at h
      push_cast
      linarith only [h]
  refine le_trans ?_ hbound
  change dist (init (T₂ (graphParam T₁ g x))) (init (T₂ (graphParam T₁ g y))) ≤ _
  rw [← T₂.dist_map, dist_eq_norm, dist_eq_norm, ← init_sub]
  exact norm_init_le _

set_option maxHeartbeats 700000 in
-- The measure pushforward and Fréchet charts carry several dependent coercions.
/-- On a common open part of two Lipschitz graph charts, the outward normals agree almost
everywhere for the weighted graph measure of the first chart. -/
theorem ae_graphNormal_eq_on_overlap {T₁ T₂ : 𝔼 ≃ᵃⁱ[ℝ] 𝔼} {g₁ g₂ : 𝔼' → ℝ}
    {K₁ K₂ : NNReal} (hg₁ : LipschitzWith K₁ g₁) (hg₂ : LipschitzWith K₂ g₂)
    {V : Set 𝔼} (hV : IsOpen V)
    (hΩ : V ∩ T₁ ⁻¹' epigraph g₁ = V ∩ T₂ ⁻¹' epigraph g₂) :
    ∀ᵐ x ∂graphMeasure T₁ g₁ (graphParam T₁ g₁ ⁻¹' V),
      graphNormal T₁ g₁ x = graphNormal T₂ g₂ x := by
  let S := graphParam T₁ g₁ ⁻¹' V
  let ψ := graphTransition T₁ g₁ T₂
  let ϕ := graphTransition T₂ g₂ T₁
  let bad := {y : 𝔼' | ¬ DifferentiableAt ℝ g₂ y}
  have hbad : volume bad = 0 :=
    measure_eq_zero_iff_ae_notMem.2
      (hg₂.ae_differentiableAt.mono fun y hy ↦ by simpa [bad] using hy)
  have hnull : volume (ϕ '' bad) = 0 :=
    (lipschitzWith_graphTransition (T₁ := T₂) (T₂ := T₁) hg₂).addHaar_image_eq_zero hbad
  have hgood : ∀ᵐ y ∂(volume : Measure 𝔼'), y ∉ ϕ '' bad :=
    measure_eq_zero_iff_ae_notMem.1 hnull
  have hS : MeasurableSet S := hV.measurableSet.preimage
    (continuous_graphParam hg₁.continuous).measurable
  have hp : ∀ᵐ y ∂(volume.restrict S),
      graphNormal T₁ g₁ (graphParam T₁ g₁ y) = graphNormal T₂ g₂ (graphParam T₁ g₁ y) := by
    filter_upwards [ae_restrict_mem hS, ae_restrict_of_ae hgood,
      ae_restrict_of_ae (hg₁.ae_differentiableAt (μ := volume))] with y hy hyn hd₁
    have hd₂ : DifferentiableAt ℝ g₂ (ψ y) := by
      by_contra hn
      have hi := graphTransition_graphTransition hg₂.continuous hg₁.continuous hV hΩ.symm hy
      exact hyn ⟨ψ y, hn, hi⟩
    have hcoord : init (T₁ (graphParam T₁ g₁ y)) = y :=
      init_apply_graphParam (T := T₁) (g := g₁) y
    have hd₁' : DifferentiableAt ℝ g₁ (init (T₁ (graphParam T₁ g₁ y))) :=
      hcoord.symm ▸ hd₁
    exact graphNormal_eq_of_differentiableAt (x := graphParam T₁ g₁ y)
      hg₁.continuous hg₂.continuous hV hΩ
      ⟨graphParam_mem_frontier_epigraph (T := T₁) hg₁.continuous y, hy⟩ hd₁' hd₂
  change ∀ᵐ x ∂Measure.map (graphParam T₁ g₁)
      ((volume.restrict S).withDensity fun y ↦ ENNReal.ofReal (graphDensity g₁ y)), _
  rw [ae_map_iff ((continuous_graphParam hg₁.continuous).measurable.aemeasurable)
    (measurableSet_eq_fun (measurable_graphNormal T₁ g₁) (measurable_graphNormal T₂ g₂))]
  exact (withDensity_absolutelyContinuous _ _).ae_le hp

end EuclideanSpace
