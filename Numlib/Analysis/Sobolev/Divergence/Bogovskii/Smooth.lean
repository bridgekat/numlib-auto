/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Calculus.Integral.CompactParametricIntegral
import Numlib.Analysis.Sobolev.Boundary.Trace.Data
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Convex.Star
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The Bogovskiĭ formula on compactly supported data

In dimension `d + 2` the radial vector coefficient is `r ^ (d + 1)`.
The two halves of the segment integral can both be expressed using dilation factors
in $[1,2]$. The divergence of the radial integrand is the scale derivative of the
dilated scalar. The common endpoint terms cancel under reflection in the output
point, leaving the data minus their mean times the normalized bump.
-/

open Filter Function MeasureTheory Set
open scoped ContDiff Topology

noncomputable section

namespace EuclideanSpace

variable {d : ℕ}

local notation "V" => EuclideanSpace ℝ (Fin (d + 2))
local notation "P" => ℝ × V
local notation "I" => Set.Icc (1 : ℝ) 2

private def radialArgument (r : ℝ) (x y : V) : V := y + r • (x - y)

private def radialCoefficient (f g : V → ℝ) (x : V) (p : P) : ℝ :=
  g p.2 * p.1 ^ (d + 1) * f (radialArgument p.1 x p.2)

private def radialKernel (f g : V → ℝ) (x : V) (p : P) : V :=
  radialCoefficient f g x p • (x - p.2)

private def radialKernelDerivative (f g : V → ℝ) (x : V) (p : P) : V →L[ℝ] V :=
  radialCoefficient f g x p • ContinuousLinearMap.id ℝ V +
    ((g p.2 * p.1 ^ (d + 1)) • ((fderiv ℝ f (radialArgument p.1 x p.2)) ∘L
      (p.1 • ContinuousLinearMap.id ℝ V))).smulRight (x - p.2)

private theorem continuous_radialCoefficient {f g : V → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (uncurry (radialCoefficient f g)) := by
  unfold uncurry radialCoefficient radialArgument
  fun_prop

private theorem continuous_radialKernel {f g : V → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (uncurry (radialKernel f g)) := by
  exact (continuous_radialCoefficient hf hg).smul
    (continuous_fst.sub (continuous_snd.snd))

private theorem continuous_radialKernelDerivative {f g : V → ℝ}
    (hf : ContDiff ℝ 1 f) (hg : Continuous g) :
    Continuous (uncurry (radialKernelDerivative f g)) := by
  apply Continuous.add ((continuous_radialCoefficient hf.continuous hg).smul continuous_const)
  change Continuous (fun z : V × P ↦ (ContinuousLinearMap.smulRightL ℝ V V
    ((g z.2.2 * z.2.1 ^ (d + 1)) • ((fderiv ℝ f (radialArgument z.2.1 z.1 z.2.2)) ∘L
      (z.2.1 • ContinuousLinearMap.id ℝ V)))) (z.1 - z.2.2))
  have hf' := (contDiff_one_iff_fderiv.1 hf).2
  unfold radialArgument
  fun_prop

private theorem hasFDerivAt_radialKernel {f g : V → ℝ} (hf : ContDiff ℝ 1 f)
    (x : V) (p : P) :
    HasFDerivAt (fun z ↦ radialKernel f g z p) (radialKernelDerivative f g x p) x := by
  have harg : HasFDerivAt (fun z ↦ radialArgument p.1 z p.2)
      (p.1 • ContinuousLinearMap.id ℝ V) x := by
    exact (((hasFDerivAt_id x).sub_const p.2).const_smul p.1).const_add p.2
  have hd := ((hf.differentiable one_ne_zero (radialArgument p.1 x p.2)).hasFDerivAt.comp
    x harg).const_smul (g p.2 * p.1 ^ (d + 1))
  exact hd.smul ((hasFDerivAt_id x).sub_const p.2)

private def derivativeTraceL : (V →L[ℝ] V) →L[ℝ] ℝ :=
  ∑ i : Fin (d + 2), (EuclideanSpace.proj (𝕜 := ℝ) i).comp
    (ContinuousLinearMap.apply ℝ V (EuclideanSpace.single i 1))

private theorem derivativeTraceL_eq_trace (D : V →L[ℝ] V) :
    derivativeTraceL D = LinearMap.trace ℝ V (D : V →ₗ[ℝ] V) := by
  rw [LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin (d + 2)) ℝ)]
  simp only [derivativeTraceL, sum_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply, EuclideanSpace.basisFun_apply,
    ContinuousLinearMap.coe_coe, EuclideanSpace.inner_single_left, conj_trivial, one_mul]
  rfl

private theorem derivativeTraceL_radialKernelDerivative (f g : V → ℝ) (x : V) (p : P) :
    derivativeTraceL (radialKernelDerivative f g x p) =
      g p.2 * (((d : ℝ) + 2) * p.1 ^ (d + 1) * f (radialArgument p.1 x p.2) +
        p.1 ^ (d + 2) * fderiv ℝ f (radialArgument p.1 x p.2) (x - p.2)) := by
  have hId : LinearMap.trace ℝ V (ContinuousLinearMap.id ℝ V).toLinearMap = (d : ℝ) + 2 := by
    change LinearMap.trace ℝ V (LinearMap.id : V →ₗ[ℝ] V) = (d : ℝ) + 2
    simp [LinearMap.trace_id]
  rw [derivativeTraceL_eq_trace]
  simp only [radialKernelDerivative, radialCoefficient, ContinuousLinearMap.toLinearMap_add,
    ContinuousLinearMap.toLinearMap_smul, map_add, map_smul, hId]
  rw [show (↑(((g p.2 * p.1 ^ (d + 1)) • ((fderiv ℝ f (radialArgument p.1 x p.2)) ∘L
        (p.1 • ContinuousLinearMap.id ℝ V))).smulRight (x - p.2)) : V →ₗ[ℝ] V) =
      ((g p.2 * p.1 ^ (d + 1)) • ((fderiv ℝ f (radialArgument p.1 x p.2)) ∘L
        (p.1 • ContinuousLinearMap.id ℝ V))).toLinearMap.smulRight (x - p.2) from rfl,
    LinearMap.trace_smulRight]
  simp only [smul_eq_mul, ContinuousLinearMap.coe_coe, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, map_smul, pow_succ _ (d + 1)]
  ring

private theorem hasDerivAt_radialPotential {f : V → ℝ} (hf : ContDiff ℝ 1 f)
    (x y : V) (r : ℝ) :
    HasDerivAt (fun s ↦ s ^ (d + 2) * f (radialArgument s x y))
      (((d : ℝ) + 2) * r ^ (d + 1) * f (radialArgument r x y) +
        r ^ (d + 2) * fderiv ℝ f (radialArgument r x y) (x - y)) r := by
  have ha : HasDerivAt (fun s ↦ radialArgument s x y) (x - y) r := by
    simpa only [one_smul, radialArgument, id_eq] using
      (((hasDerivAt_id r).smul_const (x - y)).const_add y)
  have hb := (hf.differentiable one_ne_zero (radialArgument r x y)).hasFDerivAt.comp_hasDerivAt r ha
  have hc := ((hasDerivAt_id r).pow (d + 2)).mul hb
  convert hc using 1
  · rfl
  · simp [Pi.pow_apply, Function.comp_apply]

/-- One radial part of the Bogovskiĭ formula. The parameter set has
dilation factors between one and two and centers in the support of the weight. -/
def bogovskiiRadial (f g : V → ℝ) (x : V) : V :=
  ∫ p in I ×ˢ tsupport g, radialKernel f g x p ∂((volume : Measure ℝ).prod volume)

private theorem hasFDerivAt_bogovskiiRadial {f g : V → ℝ} (hf : ContDiff ℝ 1 f)
    (hg : Continuous g) (hgc : HasCompactSupport g) (x : V) :
    HasFDerivAt (bogovskiiRadial f g)
      (∫ p in I ×ˢ tsupport g, radialKernelDerivative f g x p
        ∂((volume : Measure ℝ).prod volume)) x :=
  hasFDerivAt_setIntegral_of_isCompact (isCompact_Icc.prod hgc)
    (measurableSet_Icc.prod (isClosed_closure : IsClosed (tsupport g)).measurableSet)
    (continuous_radialKernel hf.continuous hg) (continuous_radialKernelDerivative hf hg)
    (fun z p _ ↦ hasFDerivAt_radialKernel hf z p) x

/-- The radial part has a continuous classical derivative. -/
theorem contDiff_bogovskiiRadial {f g : V → ℝ} (hf : ContDiff ℝ 1 f)
    (hg : Continuous g) (hgc : HasCompactSupport g) : ContDiff ℝ 1 (bogovskiiRadial f g) :=
  contDiff_one_setIntegral_of_isCompact (isCompact_Icc.prod hgc)
    (measurableSet_Icc.prod (isClosed_closure : IsClosed (tsupport g)).measurableSet)
    (continuous_radialKernel hf.continuous hg) (continuous_radialKernelDerivative hf hg)
    (fun z p _ ↦ hasFDerivAt_radialKernel hf z p)

private theorem radialPotential_ends {f g : V → ℝ} (hf : ContDiff ℝ 1 f) (x y : V) :
    (∫ r in I, derivativeTraceL (radialKernelDerivative f g x (r, y))) =
      g y * (2 ^ (d + 2) * f (2 • x - y) - f x) := by
  simp_rw [derivativeTraceL_radialKernelDerivative]
  rw [integral_const_mul]
  have hcont : Continuous (fun r : ℝ ↦ ((d : ℝ) + 2) * r ^ (d + 1) * f (radialArgument r x y) +
        r ^ (d + 2) * fderiv ℝ f (radialArgument r x y) (x - y)) := by
    have hf' := (contDiff_one_iff_fderiv.1 hf).2
    unfold radialArgument
    fun_prop
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 2),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ hasDerivAt_radialPotential hf x y r)
      (hcont.intervalIntegrable 1 2)]
  have hTwo : radialArgument 2 x y = 2 • x - y := by
    unfold radialArgument
    module
  have hOne : radialArgument 1 x y = x := by simp [radialArgument]
  norm_num [hTwo, hOne]

/-- The divergence of the radial part is an endpoint convolution minus the
undilated input times the integral of the weight. -/
theorem div_bogovskiiRadial {f g : V → ℝ} (hf : ContDiff ℝ 1 f)
    (hg : Continuous g) (hgc : HasCompactSupport g) (x : V) :
    div (bogovskiiRadial f g) x =
      2 ^ (d + 2) * (∫ y, g y * f (2 • x - y)) - f x * (∫ y, g y) := by
  let μ := (volume : Measure ℝ).prod (volume : Measure V)
  let K := I ×ˢ tsupport g
  have hK : IsCompact K := isCompact_Icc.prod hgc
  have hcont : Continuous (radialKernelDerivative f g x) :=
    (continuous_radialKernelDerivative hf hg).comp (continuous_const.prodMk continuous_id)
  have hD : IntegrableOn (radialKernelDerivative f g x) K μ :=
    hcont.continuousOn.integrableOn_compact hK
  have hTrace : IntegrableOn (fun p ↦ derivativeTraceL (radialKernelDerivative f g x p)) K μ :=
    derivativeTraceL.integrable_comp hD
  have hVol : ((volume : Measure ℝ).restrict I).prod
      ((volume : Measure V).restrict (tsupport g)) = μ.restrict K :=
    Measure.prod_restrict _ _
  have h₁ : div (bogovskiiRadial f g) x =
      ∫ p in K, derivativeTraceL (radialKernelDerivative f g x p) ∂μ := by
    rw [div_eq_trace, (hasFDerivAt_bogovskiiRadial hf hg hgc x).fderiv,
      ← derivativeTraceL_eq_trace, ← derivativeTraceL.integral_comp_comm hD]
  rw [h₁, ← hVol]
  rw [integral_prod_symm _ (hVol.symm ▸ hTrace)]
  simp_rw [radialPotential_ends hf]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy ↦ by
    rw [image_eq_zero_of_notMem_tsupport hy, zero_mul])]
  have h₀ : Integrable g := hg.integrable_of_hasCompactSupport hgc
  have h₁' : Integrable (fun y ↦ g y * f (2 • x - y)) := by
    have hs : HasCompactSupport (fun y ↦ g y * f (2 • x - y)) :=
      hgc.mul_right
    have hc : Continuous (fun y ↦ g y * f (2 • x - y)) :=
      hg.mul (hf.continuous.comp (continuous_const.sub continuous_id))
    exact hc.integrable_of_hasCompactSupport hs
  simp_rw [mul_sub, show ∀ y, g y * (2 ^ (d + 2) * f (2 • x - y)) =
    2 ^ (d + 2) * (g y * f (2 • x - y)) from fun y ↦ by ring]
  rw [integral_sub (h₁'.const_mul (2 ^ (d + 2))) (h₀.mul_const (f x)),
    integral_const_mul, integral_mul_const, mul_comm (∫ y, g y) (f x)]

private theorem integral_reflect_at (h : V → ℝ) (x : V) :
    (∫ y, h (2 • x - y)) = ∫ y, h y := by
  simp only [sub_eq_add_neg]
  calc
    _ = ∫ y, h (2 • x + y) :=
      integral_neg_eq_self (fun y : V ↦ h (2 • x + y)) volume
    _ = _ := integral_add_left_eq_self (μ := volume) h (2 • x)

/-- The Bogovskiĭ lift with auxiliary bump `η`. In the two radial
parts the factors carrying the data and the bump switch roles. -/
def bogovskii (η f : V → ℝ) : V → V :=
  bogovskiiRadial η f - bogovskiiRadial f η

/-- The lift is classically continuously differentiable on compactly
supported continuously differentiable data. -/
theorem contDiff_bogovskii {η f : V → ℝ} (hη : ContDiff ℝ 1 η) (hf : ContDiff ℝ 1 f)
    (hηc : HasCompactSupport η) (hfc : HasCompactSupport f) : ContDiff ℝ 1 (bogovskii η f) :=
  (contDiff_bogovskiiRadial hη hf.continuous hfc).sub
    (contDiff_bogovskiiRadial hf hη.continuous hηc)

/-- The remaining divergence is the prescribed datum times the bump integral,
minus the datum integral times the bump. The common midpoint convolution
cancels by reflection, so no boundary differentiation of an integral is involved. -/
theorem div_bogovskii {η f : V → ℝ} (hη : ContDiff ℝ 1 η) (hf : ContDiff ℝ 1 f)
    (hηc : HasCompactSupport η) (hfc : HasCompactSupport f) (x : V) :
    div (bogovskii η f) x = f x * (∫ y, η y) - η x * (∫ y, f y) := by
  dsimp only [bogovskii]
  rw [sub_eq_add_neg,
    div_add ((contDiff_bogovskiiRadial hη hf.continuous hfc).differentiable one_ne_zero x)
      (((contDiff_bogovskiiRadial hf hη.continuous hηc).differentiable one_ne_zero x).neg),
    div_neg, div_bogovskiiRadial hη hf.continuous hfc,
    div_bogovskiiRadial hf hη.continuous hηc]
  have he : (∫ y, f y * η (2 • x - y)) = ∫ y, η y * f (2 • x - y) := by
    rw [← integral_reflect_at (fun y ↦ f y * η (2 • x - y)) x]
    simp only [sub_sub_cancel]
    exact integral_congr_ae (.of_forall fun _ ↦ mul_comm _ _)
  rw [he]
  ring


private def segmentCarrier (A B : Set V) : Set V :=
  (fun p : ℝ × V × V ↦ (1 - p.1) • p.2.1 + p.1 • p.2.2) ''
    (Set.Icc (0 : ℝ) 1 ×ˢ (A ×ˢ B))

private theorem isCompact_segmentCarrier {A B : Set V} (hA : IsCompact A) (hB : IsCompact B) :
    IsCompact (segmentCarrier A B) :=
  (isCompact_Icc.prod (hA.prod hB)).image (by fun_prop)

private theorem segmentCarrier_subset {Ω A B : Set V}
    (h : ∀ y ∈ A, ∀ z ∈ B, segment ℝ y z ⊆ Ω) : segmentCarrier A B ⊆ Ω := by
  rintro _ ⟨⟨t, y, z⟩, ht, rfl⟩
  change t ∈ Set.Icc (0 : ℝ) 1 ∧ y ∈ A ∧ z ∈ B at ht
  apply h y ht.2.1 z ht.2.2
  change (1 - t) • y + t • z ∈ segment ℝ y z
  rw [← AffineMap.lineMap_apply_module]
  exact lineMap_mem_segment ℝ y z ht.1

private theorem mem_segmentCarrier_of_radialArgument {A B : Set V} {x y : V} {r : ℝ}
    (hr : 1 ≤ r) (hy : y ∈ A) (hz : radialArgument r x y ∈ B) :
    x ∈ segmentCarrier A B := by
  have hr₀ : 0 < r := zero_lt_one.trans_le hr
  have ht : r⁻¹ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨inv_nonneg.2 hr₀.le, inv_le_one_of_one_le₀ hr⟩
  refine ⟨(r⁻¹, y, radialArgument r x y), ⟨ht, hy, hz⟩, ?_⟩
  simp only [radialArgument, smul_add, smul_smul, inv_mul_cancel₀ hr₀.ne', one_smul, sub_smul]
  abel

private theorem tsupport_bogovskiiRadial_subset {f g : V → ℝ}
    (hfc : HasCompactSupport f) (hgc : HasCompactSupport g) :
    tsupport (bogovskiiRadial f g) ⊆ segmentCarrier (tsupport g) (tsupport f) := by
  apply closure_minimal _ (isCompact_segmentCarrier hgc hfc).isClosed
  intro x hx
  by_contra hn
  apply hx
  unfold bogovskiiRadial
  refine (setIntegral_congr_fun
    (measurableSet_Icc.prod (isClosed_closure : IsClosed (tsupport g)).measurableSet)
    (g := fun _ ↦ 0) fun p hp ↦ ?_).trans (integral_zero P V)
  have hfzero : f (radialArgument p.1 x p.2) = 0 := by
    by_contra hne
    exact hn (mem_segmentCarrier_of_radialArgument hp.1.1 hp.2 (subset_tsupport f hne))
  simp [radialKernel, radialCoefficient, hfzero]

/-- If the two compact supports can be joined by segments inside the domain,
the lift has compact support inside the same domain. -/
theorem bogovskii_hasCompactSupport_on_segments {Ω : Set V} {η f : V → ℝ}
    (hηc : HasCompactSupport η) (hfc : HasCompactSupport f)
    (hseg : ∀ y ∈ tsupport η, ∀ z ∈ tsupport f, segment ℝ y z ⊆ Ω) :
    HasCompactSupport (bogovskii η f) ∧ tsupport (bogovskii η f) ⊆ Ω := by
  let K := segmentCarrier (tsupport f) (tsupport η) ∪
    segmentCarrier (tsupport η) (tsupport f)
  have hK : IsCompact K := (isCompact_segmentCarrier hfc hηc).union
    (isCompact_segmentCarrier hηc hfc)
  have hKΩ : K ⊆ Ω := union_subset
    (segmentCarrier_subset fun y hy z hz ↦ by simpa only [segment_symm] using hseg z hz y hy)
    (segmentCarrier_subset hseg)
  have hs : Function.support (bogovskii η f) ⊆ K := by
    intro x hx
    by_contra hn
    have h₁ : bogovskiiRadial η f x = 0 := by
      by_contra hne
      exact hn (Or.inl (tsupport_bogovskiiRadial_subset hηc hfc
        (subset_tsupport _ hne)))
    have h₂ : bogovskiiRadial f η x = 0 := by
      by_contra hne
      exact hn (Or.inr (tsupport_bogovskiiRadial_subset hfc hηc
        (subset_tsupport _ hne)))
    exact hx (by simp [bogovskii, h₁, h₂])
  exact ⟨HasCompactSupport.of_support_subset_isCompact hK hs,
    (closure_minimal hs hK.isClosed).trans hKΩ⟩

/-- A smooth compactly supported bump of integral one inside a ball. -/
theorem exists_normalized_bump_ball {c : V} {r : ℝ} (hr : 0 < r) :
    ∃ η : V → ℝ, ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧
      tsupport η ⊆ Metric.ball c r ∧ ∫ y, η y = 1 := by
  let b : ContDiffBump c :=
    ⟨r / 4, r / 2, by positivity, by linarith⟩
  let η := b.normed (volume : Measure V)
  refine ⟨η, b.contDiff_normed, b.hasCompactSupport_normed, ?_, b.integral_normed⟩
  rw [show tsupport η = Metric.closedBall c b.rOut from b.tsupport_normed_eq]
  exact Metric.closedBall_subset_ball (by dsimp [b]; linarith)

/-- Compactly supported C¹ mean-zero data on a domain star-shaped with
respect to a ball have a compactly supported C¹ divergence lift. The bump
defining the lift is normalized inside the ball. -/
theorem exists_compactSupport_div_eq_on_starShapedBall {Ω : Set V} {c : V} {r : ℝ}
    (hr : 0 < r) (hstar : ∀ y ∈ Metric.ball c r, StarConvex ℝ y Ω)
    {f : V → ℝ} (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f)
    (hfs : tsupport f ⊆ Ω) (hmean : ∫ x, f x = 0) :
    ∃ u : V → V, ContDiff ℝ 1 u ∧ HasCompactSupport u ∧ tsupport u ⊆ Ω ∧ div u = f := by
  obtain ⟨η, hηsmooth, hηc, hηs, hηint⟩ := exists_normalized_bump_ball (c := c) hr
  have hη : ContDiff ℝ 1 η := hηsmooth.of_le (by simp)
  obtain ⟨hc, hs⟩ := bogovskii_hasCompactSupport_on_segments hηc hfc
    (fun y hy z hz ↦ (hstar y (hηs hy)).segment_subset (hfs hz))
  refine ⟨bogovskii η f, contDiff_bogovskii hη hf hηc hfc, hc, hs, ?_⟩
  funext x
  rw [div_bogovskii hη hf hηc hfc, hηint, hmean, mul_one, mul_zero, sub_zero]

/-- On the regular radial part of the lift the derivative can be estimated by
the $L^1$ norm of the weight, with no derivative of that weight. The constants
are uniform when the differentiated factor is the fixed normalized bump. -/
theorem norm_fderiv_bogovskiiRadial_le {f g : V → ℝ} (hf : ContDiff ℝ 1 f)
    (hg : Continuous g) (hgc : HasCompactSupport g) {M L D : ℝ}
    (hM : ∀ z, ‖f z‖ ≤ M) (hL : ∀ z, ‖fderiv ℝ f z‖ ≤ L)
    (x : V) (hD : ∀ y ∈ tsupport g, ‖x - y‖ ≤ D) :
    ‖fderiv ℝ (bogovskiiRadial f g) x‖ ≤
      (2 ^ (d + 1) * M + 2 ^ (d + 2) * D * L) * ∫ y, ‖g y‖ := by
  let μ := (volume : Measure ℝ).prod (volume : Measure V)
  let K := I ×ˢ tsupport g
  let C := 2 ^ (d + 1) * M + 2 ^ (d + 2) * D * L
  have hK : IsCompact K := isCompact_Icc.prod hgc
  have hKm : MeasurableSet K :=
    measurableSet_Icc.prod (isClosed_closure : IsClosed (tsupport g)).measurableSet
  have hM₀ : 0 ≤ M := (norm_nonneg (f 0)).trans (hM 0)
  have hL₀ : 0 ≤ L := (norm_nonneg (fderiv ℝ f 0)).trans (hL 0)
  have hcore (p : P) (hp : p ∈ K) :
      ‖radialKernelDerivative f g x p‖ ≤ C * ‖g p.2‖ := by
    have hI : p.1 ∈ I := hp.1
    have : 0 ≤ D := (norm_nonneg _).trans (hD p.2 hp.2)
    have hr₀ : 0 ≤ p.1 := zero_le_one.trans hI.1
    let u := radialArgument p.1 x p.2
    let A := fderiv ℝ f u
    let Id := ContinuousLinearMap.id ℝ V
    have hId : ‖Id‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    have hId' : ‖p.1 • Id‖ ≤ 2 := by
      rw [norm_smul, Real.norm_of_nonneg hr₀]
      exact (mul_le_mul_of_nonneg_left hId hr₀).trans (by simpa only [mul_one] using hI.2)
    have hA : ‖A ∘L (p.1 • Id)‖ ≤ L * 2 :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul (hL u) hId' (norm_nonneg _) hL₀)
    calc
      _ ≤ ‖(g p.2 * p.1 ^ (d + 1) * f u) • Id‖ +
          ‖((g p.2 * p.1 ^ (d + 1)) • (A ∘L (p.1 • Id))).smulRight (x - p.2)‖ :=
        norm_add_le _ _
      _ ≤ ‖g p.2‖ * 2 ^ (d + 1) * M + ‖g p.2‖ * 2 ^ (d + 1) * (L * 2) * D := by
        apply add_le_add
        · rw [norm_smul, norm_mul, norm_mul, Real.norm_of_nonneg (pow_nonneg hr₀ _)]
          calc
            _ ≤ ‖g p.2‖ * 2 ^ (d + 1) * M * 1 := by
              gcongr
              · exact hI.2
              · exact hM u
            _ = _ := mul_one _
        · rw [ContinuousLinearMap.norm_smulRight_apply, norm_smul,
            norm_mul, Real.norm_of_nonneg (pow_nonneg hr₀ _)]
          gcongr
          · exact hI.2
          · exact hD p.2 hp.2
      _ = _ := by dsimp [C]; rw [pow_succ _ (d + 1)]; ring
  have hc : Continuous (fun p : P ↦ ‖g p.2‖) := (hg.comp continuous_snd).norm
  have hint : IntegrableOn (fun p : P ↦ ‖g p.2‖) K μ :=
    hc.continuousOn.integrableOn_compact hK
  have hIntegral : (∫ p in K, ‖g p.2‖ ∂μ) = ∫ y, ‖g y‖ := by
    have he : ((volume : Measure ℝ).restrict I).prod
        ((volume : Measure V).restrict (tsupport g)) = μ.restrict K :=
      Measure.prod_restrict _ _
    rw [← he, integral_prod_symm _ (he.symm ▸ hint)]
    change (∫ y in tsupport g, ∫ _ : ℝ in I, ‖g y‖) = _
    have hI : (volume : Measure ℝ).real I = 1 := by
      norm_num [Measure.real, Real.volume_Icc]
    simp only [setIntegral_const, hI, one_smul]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun y hy ↦ by rw [image_eq_zero_of_notMem_tsupport hy, norm_zero])
  rw [(hasFDerivAt_bogovskiiRadial hf hg hgc x).fderiv]
  have hbound := norm_integral_le_of_norm_le (hint.const_mul C)
    ((ae_restrict_mem hKm).mono hcore)
  rwa [integral_const_mul, hIntegral] at hbound

section Planar

/-- The planar specialization of the radial Bogovskiĭ formula. -/
abbrev bogovskiiPlanarRadial := @bogovskiiRadial 0

/-- The planar specialization of the Bogovskiĭ lift. -/
abbrev bogovskiiPlanar := @bogovskii 0

local notation "V₂" => EuclideanSpace ℝ (Fin 2)

/-- The planar radial Bogovskiĭ lift is continuously differentiable when its data satisfy the stated
regularity and support assumptions. -/
@[inherit_doc contDiff_bogovskiiRadial]
theorem contDiff_bogovskiiPlanarRadial {f g : V₂ → ℝ} (hf : ContDiff ℝ 1 f)
    (hg : Continuous g) (hgc : HasCompactSupport g) : ContDiff ℝ 1 (bogovskiiPlanarRadial f g) :=
  contDiff_bogovskiiRadial hf hg hgc

/-- The divergence of the planar radial Bogovskiĭ lift is four times the radial average of the
reflected input minus the input at $x$ times the integral of the radial weight. -/
@[inherit_doc div_bogovskiiRadial]
theorem div_bogovskiiPlanarRadial {f g : V₂ → ℝ} (hf : ContDiff ℝ 1 f)
    (hg : Continuous g) (hgc : HasCompactSupport g) (x : V₂) :
    div (bogovskiiPlanarRadial f g) x =
      4 * (∫ y, g y * f (2 • x - y)) - f x * (∫ y, g y) := by
  simpa [show (2 : ℝ) ^ (2 : ℕ) = 4 by norm_num] using div_bogovskiiRadial hf hg hgc x

/-- The planar Bogovskiĭ lift is continuously differentiable for compactly supported continuously
differentiable data. -/
@[inherit_doc contDiff_bogovskii]
theorem contDiff_bogovskiiPlanar {η f : V₂ → ℝ} (hη : ContDiff ℝ 1 η) (hf : ContDiff ℝ 1 f)
    (hηc : HasCompactSupport η) (hfc : HasCompactSupport f) : ContDiff ℝ 1 (bogovskiiPlanar η f) :=
  contDiff_bogovskii hη hf hηc hfc

/-- The divergence of the planar Bogovskiĭ lift equals the input times the integral of the bump,
minus the bump times the integral of the input. -/
@[inherit_doc div_bogovskii]
theorem div_bogovskiiPlanar {η f : V₂ → ℝ} (hη : ContDiff ℝ 1 η) (hf : ContDiff ℝ 1 f)
    (hηc : HasCompactSupport η) (hfc : HasCompactSupport f) (x : V₂) :
    div (bogovskiiPlanar η f) x = f x * (∫ y, η y) - η x * (∫ y, f y) :=
  div_bogovskii hη hf hηc hfc x

/-- If every segment joining a point in one support to a point in the other lies in $Omega$, the
planar lift has compact support contained in $Omega$. -/
@[inherit_doc bogovskii_hasCompactSupport_on_segments]
theorem bogovskiiPlanar_hasCompactSupport_on_segments {Ω : Set V₂} {η f : V₂ → ℝ}
    (hηc : HasCompactSupport η) (hfc : HasCompactSupport f)
    (hseg : ∀ y ∈ tsupport η, ∀ z ∈ tsupport f, segment ℝ y z ⊆ Ω) :
    HasCompactSupport (bogovskiiPlanar η f) ∧ tsupport (bogovskiiPlanar η f) ⊆ Ω :=
  bogovskii_hasCompactSupport_on_segments hηc hfc hseg

/-- The derivative norm of the planar radial lift is bounded pointwise by $(2M+4DL)$ times the $L^1$
norm of the radial weight under the stated bounds on the input and its derivative. -/
@[inherit_doc norm_fderiv_bogovskiiRadial_le]
theorem norm_fderiv_bogovskiiPlanarRadial_le {f g : V₂ → ℝ} (hf : ContDiff ℝ 1 f)
    (hg : Continuous g) (hgc : HasCompactSupport g) {M L D : ℝ}
    (hM : ∀ z, ‖f z‖ ≤ M) (hL : ∀ z, ‖fderiv ℝ f z‖ ≤ L)
    (x : V₂) (hD : ∀ y ∈ tsupport g, ‖x - y‖ ≤ D) :
    ‖fderiv ℝ (bogovskiiPlanarRadial f g) x‖ ≤
      (2 * M + 4 * D * L) * ∫ y, ‖g y‖ := by
  simpa [show (2 : ℝ) ^ (2 : ℕ) = 4 by norm_num] using
    norm_fderiv_bogovskiiRadial_le hf hg hgc hM hL x hD

end Planar

end EuclideanSpace
