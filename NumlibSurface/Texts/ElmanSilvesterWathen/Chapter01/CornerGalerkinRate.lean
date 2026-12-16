/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Calculus.FDeriv.AnchoredLipschitz
import Numlib.Analysis.Sobolev.WeakDeriv.PunctureBumpSecondDerivative
import Numlib.Analysis.Sobolev.Compactness.RadialTail
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.CornerProfile
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.RectangularTensorAssembly

/-!
# Elman, Silvester and Wathen, Chapter 1: Galerkin energy rate for the L-shaped corner profile

The truncated profile keeps the boundary values of Example 1.1.4. The radial bounds on its Hessian
and on the discarded gradient give the energy bound of order $h^{2/3}$ for rectangular tensor
elements of any fixed positive degree, strengthening the corresponding case of (1.86). This material
accompanies Chapter 1 of [elman2014finite].
-/

namespace ElmanSilvesterWathen.Chapter01

open Filter MeasureTheory Metric Set TopologicalSpace SobolevMultiIndex EuclideanSpace
open scoped ContDiff ENNReal Topology

noncomputable section

local notation "V" => FlowSpace 2

private theorem cornerPhysicalProfile_contDiffOn :
    ContDiffOn ℝ 2 cornerPhysicalProfile lShapedDomain :=
  fun x hx => (cornerPhysicalProfile_harmonic x hx).1.contDiffWithinAt

private theorem corner_norm_pos {x : V} (hx : x ∈ lShapedDomain) : 0 < ‖x‖ := by
  apply norm_pos_iff.mpr
  intro h
  exact hx.2 (by rw [h]; simp)

private theorem cutoffFactor_bounds (δ : ℝ) (x : V) :
    0 ≤ 1 - punctureBump (0 : V) δ x ∧ 1 - punctureBump (0 : V) δ x ≤ 1 :=
  ⟨sub_nonneg.mpr punctureBump_le_one, sub_le_self _ punctureBump_nonneg⟩

private theorem cornerCutoffProfile_contDiffOn (δ : ℝ) :
    ContDiffOn ℝ 2 (cornerCutoffProfile δ) lShapedDomain :=
  (contDiffOn_const.sub ((contDiff_punctureBump (0 : V) δ).of_le (by simp)).contDiffOn).mul
    cornerPhysicalProfile_contDiffOn

private theorem iteratedFDeriv_cornerCutoffProfile_zero_of_lt {δ : ℝ} {x : V}
    (hδ : 0 < δ) (hx : ‖x‖ < δ) (m : ℕ) :
    iteratedFDeriv ℝ m (cornerCutoffProfile δ) x = 0 := by
  have hloc : cornerCutoffProfile δ =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [continuous_norm.continuousAt.tendsto (gt_mem_nhds hx)] with y hy
    rw [cornerCutoffProfile, punctureBump_eq_one hδ (by simpa using hy.le), sub_self, zero_mul]
  have h := (hloc.iteratedFDeriv (𝕜 := ℝ) m).self_of_nhds
  simpa using h

private theorem norm_iteratedFDeriv_two_mul_le_corner
    {f g : V → ℝ} (hf : ContDiffOn ℝ 2 f lShapedDomain)
    (hg : ContDiffOn ℝ 2 g lShapedDomain) {x : V} (hx : x ∈ lShapedDomain) :
    ‖iteratedFDeriv ℝ 2 (fun y => f y * g y) x‖ ≤
      ‖f x‖ * ‖iteratedFDeriv ℝ 2 g x‖ +
      2 * ‖fderiv ℝ f x‖ * ‖fderiv ℝ g x‖ +
      ‖iteratedFDeriv ℝ 2 f x‖ * ‖g x‖ := by
  have h := norm_iteratedFDeriv_mul_le_of_isOpen isOpen_lShapedDomain hf hg hx
  norm_num [Finset.sum_range_succ, norm_iteratedFDeriv_zero, norm_iteratedFDeriv_one] at h
  simpa only [Nat.reduceSub, norm_iteratedFDeriv_zero, norm_iteratedFDeriv_one,
    Real.norm_eq_abs] using h

private theorem div_le_scaled_of_le_twice {K δ r : ℝ} (hK : 0 ≤ K)
    (hδ : 0 < δ) (hr : 0 < r) (hrδ : r ≤ 2 * δ) :
    K / δ ≤ (2 * K) / r :=
  (div_le_div_iff₀ hδ hr).mpr
    ((mul_le_mul_of_nonneg_left hrδ hK).trans_eq (by ring))

private theorem div_sq_le_scaled_of_le_twice {K δ r : ℝ} (hK : 0 ≤ K)
    (hδ : 0 < δ) (hr : 0 < r) (hrδ : r ≤ 2 * δ) :
    K / δ ^ 2 ≤ (4 * K) / r ^ 2 :=
  (div_le_div_iff₀ (sq_pos_of_pos hδ) (sq_pos_of_pos hr)).mpr
    ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le hrδ 2) hK).trans_eq (by ring))

/-- Outside the inner cutoff ball the regularized corner Hessian is bounded
by the original radial singular power, with a constant uniform in the radius. -/
theorem norm_iteratedFDeriv_two_cornerCutoffProfile_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ δ : ℝ, 0 < δ → ∀ x ∈ lShapedDomain,
      ‖iteratedFDeriv ℝ 2 (cornerCutoffProfile δ) x‖ ≤
        C * ((ball (0 : V) δ)ᶜ.indicator (fun y : V => ‖y‖ ^ (-(4 / 3) : ℝ))) x := by
  obtain ⟨A, hA, h₁⟩ := exists_norm_fderiv_punctureBump_le (E := V)
  obtain ⟨B, hB, h₂⟩ := exists_norm_iteratedFDeriv_two_punctureBump_le (E := V)
  refine ⟨2 / 9 + (8 / 3) * A + 4 * B, by positivity, ?_⟩
  intro δ hδ x hx
  let r := ‖x‖
  have hr : 0 < r := corner_norm_pos hx
  by_cases hnear : r < δ
  · have hb : x ∈ ball (0 : V) δ := by simpa [mem_ball, dist_zero_right, r] using hnear
    rw [iteratedFDeriv_cornerCutoffProfile_zero_of_lt hδ hnear,
      indicator_of_notMem (by simpa using hb), norm_zero, mul_zero]
  have hout : x ∈ (ball (0 : V) δ)ᶜ := by simpa [mem_ball, dist_zero_right, r] using hnear
  rw [indicator_of_mem hout]
  let χ := punctureBump (0 : V) δ
  let c : V → ℝ := fun y => 1 - χ y
  have hcχ : ContDiff ℝ 2 χ := (contDiff_punctureBump (0 : V) δ).of_le (by simp)
  have hc : ContDiff ℝ 2 c := contDiff_const.sub hcχ
  have hnorm : ‖c x‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (cutoffFactor_bounds δ x).1]
    exact (cutoffFactor_bounds δ x).2
  have hdc : fderiv ℝ c x = -fderiv ℝ χ x := by
    change fderiv ℝ ((fun _ : V => (1 : ℝ)) - χ) x = _
    rw [fderiv_sub (differentiableAt_const (1 : ℝ)) (hcχ.differentiable (by decide) x),
      fderiv_fun_const]
    simp only [zero_sub]
  have hddc : iteratedFDeriv ℝ 2 c x = -iteratedFDeriv ℝ 2 χ x := by
    change iteratedFDeriv ℝ 2 ((fun _ : V => (1 : ℝ)) - χ) x = _
    rw [iteratedFDeriv_sub_apply contDiffAt_const hcχ.contDiffAt,
      iteratedFDeriv_const_of_ne (by decide : (2 : ℕ) ≠ 0), Pi.zero_apply, zero_sub]
  have hderiv : ‖fderiv ℝ c x‖ ≤ 2 * A / r := by
    rw [hdc, norm_neg]
    by_cases hann : r ≤ 2 * δ
    · exact (h₁ 0 δ hδ x).trans (div_le_scaled_of_le_twice hA hδ hr hann)
    rw [fderiv_punctureBump_eq_zero hδ (by simpa [r] using le_of_not_ge hann), norm_zero]
    positivity
  have hsecond : ‖iteratedFDeriv ℝ 2 c x‖ ≤ 4 * B / r ^ 2 := by
    rw [hddc, norm_neg]
    by_cases hann : r ≤ 2 * δ
    · exact (h₂ δ hδ x).trans (div_sq_le_scaled_of_le_twice hB hδ hr hann)
    rw [iteratedFDeriv_two_punctureBump_eq_zero hδ (Or.inr (lt_of_not_ge hann)), norm_zero]
    positivity
  have hval : ‖cornerPhysicalProfile x‖ ≤ r ^ (2 / 3 : ℝ) := by
    rw [Real.norm_eq_abs]
    exact abs_cornerPhysicalProfile_le x
  have hgrad := norm_fderiv_cornerPhysicalProfile_le hx
  have hhess := norm_iteratedFDeriv_two_cornerPhysicalProfile_le hx
  change ‖iteratedFDeriv ℝ 2 (fun y => c y * cornerPhysicalProfile y) x‖ ≤ _
  calc
    _ ≤ ‖c x‖ * ‖iteratedFDeriv ℝ 2 cornerPhysicalProfile x‖ +
        2 * ‖fderiv ℝ c x‖ * ‖fderiv ℝ cornerPhysicalProfile x‖ +
        ‖iteratedFDeriv ℝ 2 c x‖ * ‖cornerPhysicalProfile x‖ :=
      norm_iteratedFDeriv_two_mul_le_corner hc.contDiffOn cornerPhysicalProfile_contDiffOn hx
    _ ≤ 1 * ((2 / 9) * r ^ (-(4 / 3) : ℝ)) +
        2 * (2 * A / r) * ((2 / 3) * r ^ (-(1 / 3) : ℝ)) +
        (4 * B / r ^ 2) * r ^ (2 / 3 : ℝ) := by
      gcongr
    _ = _ := by
      have h₁ : r⁻¹ * r ^ (-(1 / 3) : ℝ) = r ^ (-(4 / 3) : ℝ) := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add hr]
        norm_num
      have h₂ : (r ^ 2)⁻¹ * r ^ (2 / 3 : ℝ) = r ^ (-(4 / 3) : ℝ) := by
        rw [← Real.rpow_two, ← Real.rpow_neg hr.le, ← Real.rpow_add hr]
        norm_num
      calc
        _ = (2 / 9 : ℝ) * r ^ (-(4 / 3) : ℝ) + (8 / 3) * A *
            (r⁻¹ * r ^ (-(1 / 3) : ℝ)) + 4 * B * ((r ^ 2)⁻¹ * r ^ (2 / 3 : ℝ)) := by ring
        _ = _ := by rw [h₁, h₂]; ring

/-- The part of the corner profile removed by the cutoff. -/
def cornerNearProfile (δ : ℝ) (x : V) : ℝ :=
  punctureBump (0 : V) δ x * cornerPhysicalProfile x

private theorem near_contDiffOn (δ : ℝ) :
    ContDiffOn ℝ 2 (cornerNearProfile δ) lShapedDomain :=
  (((contDiff_punctureBump (0 : V) δ).of_le (by simp)).contDiffOn).mul
    cornerPhysicalProfile_contDiffOn

/-- The removed profile has gradient supported on the cutoff ball and bounded
there by the physical radial power $r^{-1/3}$. -/
theorem norm_fderiv_cornerNearProfile_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ δ : ℝ, 0 < δ → ∀ x ∈ lShapedDomain,
      ‖fderiv ℝ (cornerNearProfile δ) x‖ ≤
        C * ((ball (0 : V) (2 * δ)).indicator (fun y : V => ‖y‖ ^ (-(1 / 3) : ℝ))) x := by
  obtain ⟨A, hA, h₁⟩ := exists_norm_fderiv_punctureBump_le (E := V)
  refine ⟨2 / 3 + 2 * A, by positivity, ?_⟩
  intro δ hδ x hx
  let r := ‖x‖
  let χ := punctureBump (0 : V) δ
  have hr : 0 < r := corner_norm_pos hx
  have hχ : DifferentiableAt ℝ χ x := (contDiff_punctureBump (0 : V) δ).differentiable (by simp) x
  have hu : DifferentiableAt ℝ cornerPhysicalProfile x :=
    (cornerPhysicalProfile_harmonic x hx).1.differentiableAt (by decide)
  change ‖fderiv ℝ (fun y => χ y * cornerPhysicalProfile y) x‖ ≤ _
  rw [fderiv_fun_mul hχ hu]
  by_cases hn : r < 2 * δ
  · have hball : x ∈ ball (0 : V) (2 * δ) := by simpa [r, dist_zero_right] using hn
    rw [indicator_of_mem hball]
    have hχ₁ : ‖χ x‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_of_nonneg punctureBump_nonneg]
      exact punctureBump_le_one
    have hgrad := norm_fderiv_cornerPhysicalProfile_le hx
    have hu₀ : ‖cornerPhysicalProfile x‖ ≤ r ^ (2 / 3 : ℝ) := by
      rw [Real.norm_eq_abs]
      exact abs_cornerPhysicalProfile_le x
    have hc : ‖fderiv ℝ χ x‖ ≤ 2 * A / r :=
      (h₁ 0 δ hδ x).trans (div_le_scaled_of_le_twice hA hδ hr hn.le)
    calc
      _ ≤ ‖χ x‖ * ‖fderiv ℝ cornerPhysicalProfile x‖ +
          ‖cornerPhysicalProfile x‖ * ‖fderiv ℝ χ x‖ := by
        simpa only [norm_smul] using norm_add_le
          (χ x • fderiv ℝ cornerPhysicalProfile x) (cornerPhysicalProfile x • fderiv ℝ χ x)
      _ ≤ 1 * ((2 / 3) * r ^ (-(1 / 3) : ℝ)) + (r ^ (2 / 3 : ℝ)) * (2 * A / r) := by
        gcongr
      _ = _ := by
        have hh : r ^ (2 / 3 : ℝ) * r⁻¹ = r ^ (-(1 / 3) : ℝ) := by
          rw [← Real.rpow_neg_one, ← Real.rpow_add hr]
          norm_num
        change _ = (2 / 3 + 2 * A) * r ^ (-(1 / 3) : ℝ)
        calc
          _ = (2 / 3 : ℝ) * r ^ (-(1 / 3) : ℝ) +
              (2 * A) * (r ^ (2 / 3 : ℝ) * r⁻¹) := by ring
          _ = _ := by rw [hh]; ring
  · have hball : x ∉ ball (0 : V) (2 * δ) := by simpa [r, dist_zero_right] using hn
    have hδ₀ : 2 * δ ≤ dist x (0 : V) := by simpa [r, dist_zero_right] using le_of_not_gt hn
    have hχ₀ : χ x = 0 := punctureBump_eq_zero hδ hδ₀
    have hχ' : fderiv ℝ χ x = 0 := fderiv_punctureBump_eq_zero hδ hδ₀
    rw [indicator_of_notMem hball, hχ₀, hχ', zero_smul, smul_zero, add_zero, norm_zero, mul_zero]

/-- Both pieces of the cutoff decomposition give back the original profile. -/
theorem cornerCutoffProfile_add_cornerNearProfile (δ : ℝ) :
    cornerCutoffProfile δ + cornerNearProfile δ = cornerPhysicalProfile := by
  funext x
  change (1 - punctureBump (0 : V) δ x) * cornerPhysicalProfile x +
    punctureBump (0 : V) δ x * cornerPhysicalProfile x = cornerPhysicalProfile x
  ring

private theorem pow_two_rpow_norm (x : V) (q : ℝ) :
    (‖x‖ ^ q) ^ 2 = ‖x‖ ^ (q * 2) := by
  rw [← Real.rpow_two, ← Real.rpow_mul (norm_nonneg x)]

private theorem memLp_and_integral_sq_le_of_indicator_radial {F : Type*} [NormedAddCommGroup F]
    {p : V → F} {q C : ℝ} {S : Set V} (hS : MeasurableSet S)
    (hp : AEStronglyMeasurable p (volume.restrict lShapedDomain))
    (hI : IntegrableOn (fun x : V => ‖x‖ ^ (q * 2)) S volume)
    (hpLe : ∀ x ∈ lShapedDomain, ‖p x‖ ≤ C * S.indicator (fun y : V => ‖y‖ ^ q) x) :
    MemLp p 2 (volume.restrict lShapedDomain) ∧
      (∫ x in lShapedDomain, ‖p x‖ ^ 2) ≤ C ^ 2 * ∫ x in S, ‖x‖ ^ (q * 2) := by
  let F₀ : V → ℝ := fun x => C ^ 2 * S.indicator (fun y => ‖y‖ ^ (q * 2)) x
  have hIndicator : Integrable (S.indicator (fun y : V => ‖y‖ ^ (q * 2))) volume :=
    (integrable_indicator_iff hS).2 hI
  have hF₀ : Integrable F₀ volume := hIndicator.const_mul _
  have hF : Integrable F₀ (volume.restrict lShapedDomain) :=
    hF₀.mono_measure Measure.restrict_le_self
  have hF₀pos : ∀ x : V, 0 ≤ F₀ x := by
    intro x
    apply mul_nonneg (sq_nonneg _)
    exact Set.indicator_nonneg (fun _ _ => Real.rpow_nonneg (norm_nonneg _) _) _
  have hpSq : ∀ᵐ x ∂volume.restrict lShapedDomain, ‖p x‖ ^ 2 ≤ F₀ x := by
    filter_upwards [ae_restrict_mem isOpen_lShapedDomain.measurableSet] with x hx
    have h := pow_le_pow_left₀ (norm_nonneg _) (hpLe x hx) 2
    rw [mul_pow] at h
    by_cases hsx : x ∈ S
    · simpa only [F₀, indicator_of_mem hsx, pow_two_rpow_norm] using h
    · simpa only [F₀, indicator_of_notMem hsx, zero_pow two_ne_zero, mul_zero] using h
  have hI₂ : Integrable (fun x => ‖p x‖ ^ 2) (volume.restrict lShapedDomain) := by
    refine hF.mono' (hp.norm.pow 2) ?_
    exact hpSq.mono fun x h => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (‖p x‖ : ℝ))]
      exact h
  refine ⟨(memLp_two_iff_integrable_sq_norm hp).mpr hI₂, ?_⟩
  calc
    _ ≤ ∫ x in lShapedDomain, F₀ x := integral_mono_ae hI₂ hF hpSq
    _ ≤ ∫ x, F₀ x :=
      integral_mono_measure Measure.restrict_le_self (Eventually.of_forall hF₀pos) hF₀
    _ = _ := by rw [show F₀ = fun x => C ^ 2 * S.indicator (fun y => ‖y‖ ^ (q * 2)) x from rfl,
      integral_const_mul, integral_indicator hS]

private theorem corner_eLpNorm_toReal_sq_eq_integral_sq {F : Type*} [NormedAddCommGroup F]
    {D : V → F} {μ : Measure V} (hD : MemLp D 2 μ) :
    (eLpNorm D 2 μ).toReal ^ 2 = ∫ x, ‖D x‖ ^ 2 ∂μ := by
  have hg := hD.norm
  let f := hg.toLp (fun x => ‖D x‖)
  have hf : ‖f‖ = (eLpNorm D 2 μ).toReal := by
    rw [Lp.norm_toLp, eLpNorm_norm D hD.aestronglyMeasurable]
  rw [← hf, L2.norm_sq_eq_integral_sq]
  exact integral_congr_ae (hg.coeFn_toLp.mono fun x h => congrArg (fun r : ℝ => r ^ 2) h)

/-- The discarded part of the corner profile has an $L^2$ gradient bounded
by a constant times the radius to the power $2/3$. -/
theorem cornerNearProfile_gradient_integral_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ δ : ℝ, 0 < δ →
      MemLp (fderiv ℝ (cornerNearProfile δ)) 2 (volume.restrict lShapedDomain) ∧
      (∫ x in lShapedDomain, ‖fderiv ℝ (cornerNearProfile δ) x‖ ^ 2) ≤
        C * δ ^ (4 / 3 : ℝ) := by
  obtain ⟨K, hK, hN⟩ := norm_fderiv_cornerNearProfile_le
  let L := ∫ x in ball (0 : V) 1, ‖x‖ ^ (-(2 / 3) : ℝ)
  have hL : 0 ≤ L := integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg x) _
  refine ⟨K ^ 2 * 2 ^ (4 / 3 : ℝ) * L, by positivity, ?_⟩
  intro δ hδ
  have hc := near_contDiffOn δ
  have hD : AEStronglyMeasurable (fderiv ℝ (cornerNearProfile δ)) (volume.restrict lShapedDomain) :=
    (hc.continuousOn_fderiv_of_isOpen isOpen_lShapedDomain (by decide)).aestronglyMeasurable
      isOpen_lShapedDomain.measurableSet
  have hI : IntegrableOn (fun x : V => ‖x‖ ^ ((-(1 / 3) : ℝ) * 2))
      (ball (0 : V) (2 * δ)) volume :=
    integrableOn_norm_rpow_ball_zero (μ := volume) (by simp [FlowSpace])
      (by simp [FlowSpace]; norm_num) _
  obtain ⟨hmem, hbound⟩ := memLp_and_integral_sq_le_of_indicator_radial measurableSet_ball
    hD hI (hN δ hδ)
  refine ⟨hmem, hbound.trans_eq ?_⟩
  rw [show ((-(1 / 3) : ℝ) * 2) = -(2 / 3) by ring,
    setIntegral_norm_rpow_ball_zero (μ := volume) (mul_pos (by norm_num) hδ)]
  have htwo : Module.finrank ℝ V = 2 := by simp [FlowSpace]
  rw [htwo, ← Real.rpow_two (2 * δ), ← mul_assoc ((2 * δ) ^ (2 : ℝ)),
    ← Real.rpow_add (mul_pos (by norm_num) hδ), show (2 : ℝ) + -(2 / 3) = 4 / 3 by ring,
    Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hδ.le]
  change _ = _
  dsimp [L]
  ring

/-- The cutoff profile has a squared physical Hessian norm bounded by
a constant times the radius to the power $-2/3$. -/
theorem cornerCutoffProfile_hessian_integral_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ δ : ℝ, 0 < δ →
      MemLp (iteratedFDeriv ℝ 2 (cornerCutoffProfile δ)) 2 (volume.restrict lShapedDomain) ∧
      (∫ x in lShapedDomain, ‖iteratedFDeriv ℝ 2 (cornerCutoffProfile δ) x‖ ^ 2) ≤
        C * δ ^ (-(2 / 3) : ℝ) := by
  obtain ⟨K, hK, hN⟩ := norm_iteratedFDeriv_two_cornerCutoffProfile_le
  let L := ∫ x in (ball (0 : V) 1)ᶜ, ‖x‖ ^ (-(8 / 3) : ℝ)
  have hL : 0 ≤ L := integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg x) _
  refine ⟨K ^ 2 * L, by positivity, ?_⟩
  intro δ hδ
  have hD : AEStronglyMeasurable (iteratedFDeriv ℝ 2 (cornerCutoffProfile δ))
      (volume.restrict lShapedDomain) :=
    (ContinuousOn.continuousOn_iteratedFDeriv (cornerCutoffProfile_contDiffOn δ)
      isOpen_lShapedDomain (by decide : (2 : ℕ∞ω) ≤ 2)).aestronglyMeasurable
        isOpen_lShapedDomain.measurableSet
  have hI : IntegrableOn (fun x : V => ‖x‖ ^ ((-(4 / 3) : ℝ) * 2))
      (ball (0 : V) δ)ᶜ volume :=
    integrableOn_norm_rpow_compl_ball_zero volume (by simp [FlowSpace]; norm_num) hδ
  obtain ⟨hmem, hbound⟩ := memLp_and_integral_sq_le_of_indicator_radial measurableSet_ball.compl
    hD hI (hN δ hδ)
  refine ⟨hmem, hbound.trans_eq ?_⟩
  rw [show ((-(4 / 3) : ℝ) * 2) = -(8 / 3) by ring,
    setIntegral_norm_rpow_compl_ball_zero volume hδ]
  have htwo : Module.finrank ℝ V = 2 := by simp [FlowSpace]
  rw [htwo, ← Real.rpow_two δ, ← mul_assoc (δ ^ (2 : ℝ)), ← Real.rpow_add hδ,
    show (2 : ℝ) + -(8 / 3) = -(2 / 3) by ring]
  dsimp [L]
  ring


local notation "D₀" => cornerOpens
local notation "μ₀" => volume.restrict lShapedDomain
open EuclideanSpace

local notation "𝓑" => OrthonormalBasis.toBasis (basisFun (Fin 2) ℝ)

private theorem memLp_iteratedFDeriv_zero_of_memLp {v : V → ℝ} (hv : MemLp v 2 μ₀)
    (hc : ContDiffOn ℝ 2 v lShapedDomain) :
    MemLp (iteratedFDeriv ℝ 0 v) 2 μ₀ := by
  refine hv.congr_norm
    ((ContinuousOn.continuousOn_iteratedFDeriv hc isOpen_lShapedDomain (by decide :
      (0 : ℕ∞ω) ≤ 2)).aestronglyMeasurable isOpen_lShapedDomain.measurableSet) ?_
  exact .of_forall fun x => (norm_iteratedFDeriv_zero (𝕜 := ℝ) (f := v) (x := x)).symm

private theorem memLp_iteratedFDeriv_one_of_fderiv {v : V → ℝ}
    (hv : MemLp (fderiv ℝ v) 2 μ₀) (hc : ContDiffOn ℝ 2 v lShapedDomain) :
    MemLp (iteratedFDeriv ℝ 1 v) 2 μ₀ := by
  refine hv.congr_norm
    ((ContinuousOn.continuousOn_iteratedFDeriv hc isOpen_lShapedDomain (by decide :
      (1 : ℕ∞ω) ≤ 2)).aestronglyMeasurable isOpen_lShapedDomain.measurableSet) ?_
  exact .of_forall fun x => (norm_iteratedFDeriv_one v).symm

private theorem cornerPhysicalProfile_fderiv_memLp :
    MemLp (fderiv ℝ cornerPhysicalProfile) 2 μ₀ := by
  have hs : MemSobolev cornerPhysicalProfile 1 2 D₀ volume := cornerPhysicalProfile_memH1.memSobolev
  have hc : ContDiffOn ℝ 1 cornerPhysicalProfile lShapedDomain :=
    cornerPhysicalProfile_contDiffOn.of_le (by decide)
  have hw := (hc.hasWeakIteratedFDerivOn (Ω := D₀) (μ := volume) le_rfl).weakIteratedFDeriv_ae_eq
  have ht := (hs.memLp_weakIteratedFDeriv le_rfl).ae_eq
    ((ae_restrict_iff' isOpen_lShapedDomain.measurableSet).2 hw)
  exact ht.congr_norm
    ((hc.continuousOn_fderiv_of_isOpen isOpen_lShapedDomain (by decide)).aestronglyMeasurable
      isOpen_lShapedDomain.measurableSet) (.of_forall fun _ => norm_iteratedFDeriv_one _)

private theorem memLp_cutoff {δ : ℝ} : MemLp (cornerCutoffProfile δ) 2 μ₀ := by
  have hu : MemLp cornerPhysicalProfile 2 μ₀ := cornerPhysicalProfile_memH1.memSobolev.memLp
  refine hu.of_le ((cornerCutoffProfile_contDiffOn δ).continuousOn.aestronglyMeasurable
    isOpen_lShapedDomain.measurableSet) (.of_forall fun x => ?_)
  rw [cornerCutoffProfile, norm_mul, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr (punctureBump_le_one (a := (0 : V)) (δ := δ) (x := x)))]
  exact mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ punctureBump_nonneg)

private theorem memLp_near {δ : ℝ} : MemLp (cornerNearProfile δ) 2 μ₀ := by
  have hu : MemLp cornerPhysicalProfile 2 μ₀ := cornerPhysicalProfile_memH1.memSobolev.memLp
  refine hu.of_le ((near_contDiffOn δ).continuousOn.aestronglyMeasurable
    isOpen_lShapedDomain.measurableSet) (.of_forall fun x => ?_)
  rw [cornerNearProfile, norm_mul, Real.norm_eq_abs, abs_of_nonneg punctureBump_nonneg]
  exact mul_le_of_le_one_left (norm_nonneg _) punctureBump_le_one

private theorem near_memSobolev {δ : ℝ} (hδ : 0 < δ) :
    MemSobolev (cornerNearProfile δ) 1 2 D₀ volume := by
  obtain ⟨C, _, h⟩ := cornerNearProfile_gradient_integral_le
  have hc := near_contDiffOn δ
  refine ⟨memLp_near, fun n hn => ⟨iteratedFDeriv ℝ n (cornerNearProfile δ),
    hc.hasWeakIteratedFDerivOn (by exact_mod_cast (hn.trans (by decide : (1 : ℕ∞) ≤ 2))), ?_⟩⟩
  have hn' : n ≤ 1 := by exact_mod_cast hn
  interval_cases n
  · exact memLp_iteratedFDeriv_zero_of_memLp memLp_near hc
  · exact memLp_iteratedFDeriv_one_of_fderiv (h δ hδ).1 hc

private theorem cutoff_memSobolev {δ : ℝ} (hδ : 0 < δ) :
    MemSobolev (cornerCutoffProfile δ) 2 2 D₀ volume := by
  obtain ⟨C, _, hH⟩ := cornerCutoffProfile_hessian_integral_le
  obtain ⟨A, _, hN⟩ := cornerNearProfile_gradient_integral_le
  have hc := cornerCutoffProfile_contDiffOn δ
  have hnear := near_contDiffOn δ
  have hgrad : MemLp (fderiv ℝ (cornerCutoffProfile δ)) 2 μ₀ := by
    refine (cornerPhysicalProfile_fderiv_memLp.sub (hN δ hδ).1).ae_eq ?_
    filter_upwards [ae_restrict_mem isOpen_lShapedDomain.measurableSet] with x hx
    have he : cornerCutoffProfile δ = cornerPhysicalProfile - cornerNearProfile δ := by
      rw [← cornerCutoffProfile_add_cornerNearProfile δ, add_sub_cancel_right]
    change fderiv ℝ cornerPhysicalProfile x - fderiv ℝ (cornerNearProfile δ) x = _
    have hx₀ := isOpen_lShapedDomain.mem_nhds hx
    rw [he, fderiv_sub ((cornerPhysicalProfile_contDiffOn.contDiffAt hx₀).differentiableAt
      (by decide)) ((hnear.contDiffAt hx₀).differentiableAt (by decide))]
  refine ⟨memLp_cutoff, fun n hn => ⟨iteratedFDeriv ℝ n (cornerCutoffProfile δ),
    hc.hasWeakIteratedFDerivOn (by exact_mod_cast hn), ?_⟩⟩
  have hn' : n ≤ 2 := by exact_mod_cast hn
  interval_cases n
  · exact memLp_iteratedFDeriv_zero_of_memLp memLp_cutoff hc
  · exact memLp_iteratedFDeriv_one_of_fderiv hgrad hc
  · exact (hH δ hδ).1

private theorem near_gradNorm_sq {δ : ℝ} (hδ : 0 < δ)
    (w : SobolevEuclidean 2 1 2 D₀) (hw : fn w =ᵐ[μ₀] cornerNearProfile δ) :
    gradNorm w ^ 2 = ∫ x in lShapedDomain, ‖fderiv ℝ (cornerNearProfile δ) x‖ ^ 2 := by
  obtain ⟨C, _, hN⟩ := cornerNearProfile_gradient_integral_le
  have hc : ContDiffOn ℝ 1 (cornerNearProfile δ) lShapedDomain :=
    (near_contDiffOn δ).of_le (by decide)
  have hweak := hc.hasWeakIteratedFDerivOn (Ω := D₀) (μ := volume)
    (m := 1) (by decide : ((1 : ℕ) : ℕ∞ω) ≤ 1)
  have he : eLpNorm (iteratedFDeriv ℝ 1 (cornerNearProfile δ)) 2 μ₀ =
      eLpNorm (fderiv ℝ (cornerNearProfile δ)) 2 μ₀ := by
    refine eLpNorm_congr_norm_ae
      (memLp_iteratedFDeriv_one_of_fderiv (hN δ hδ).1 (near_contDiffOn δ)).aestronglyMeasurable
      (hN δ hδ).1.aestronglyMeasurable (.of_forall fun _ => norm_iteratedFDeriv_one _)
  rw [← poissonTriangleDerivativeSq_one, triangleDerivativeSq_ae_eq hw,
    poissonTriangleDerivativeSq, sobolevSeminorm, hweak.eLpNorm_weakIteratedFDeriv]
  change (eLpNorm (iteratedFDeriv ℝ 1 (cornerNearProfile δ)) 2 μ₀).toReal ^ 2 = _
  rw [he, corner_eLpNorm_toReal_sq_eq_integral_sq (hN δ hδ).1]

private theorem sqrt_poissonHessianSq_eq_topSeminorm (w : SobolevEuclidean 2 2 2 D₀) :
    Real.sqrt (poissonHessianSq w) = topSeminorm ℝ 𝓑 2 2 D₀ volume w := by
  rw [topSeminorm_apply, poissonHessianSq, ← PiLp.norm_sq_eq_of_L2,
    Real.sqrt_sq (norm_nonneg _)]

private theorem cutoff_hessian_le :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ δ : ℝ, 0 < δ → ∀ (w : SobolevEuclidean 2 2 2 D₀),
      fn w =ᵐ[μ₀] cornerCutoffProfile δ →
      Real.sqrt (poissonHessianSq w) ≤ B * δ ^ (-(1 / 3) : ℝ) := by
  obtain ⟨H, hH, hess⟩ := cornerCutoffProfile_hessian_integral_le
  let K : ℝ := ∑ α : MultiIndexEq (Fin 2) 2,
      ∏ j, ‖multiIndexTuple (𝓑 : Fin 2 → V) α.val.val j‖
  have hK : 0 ≤ K := Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => norm_nonneg _
  refine ⟨K * Real.sqrt H, by positivity, ?_⟩
  intro δ hδ w hw
  have hweak := (cornerCutoffProfile_contDiffOn δ).hasWeakIteratedFDerivOn
      (Ω := D₀) (μ := volume) (m := 2) (by decide : ((2 : ℕ) : ℕ∞ω) ≤ 2)
  have h := topSeminorm_le_mul_toReal_sobolevSeminorm w
  rw [← sqrt_poissonHessianSq_eq_topSeminorm, sobolevSeminorm_congr_ae hw,
    sobolevSeminorm, hweak.eLpNorm_weakIteratedFDeriv] at h
  refine h.trans ?_
  rw [mul_assoc]
  gcongr
  apply le_of_pow_le_pow_left₀ (n := 2) two_ne_zero (by positivity)
  change (eLpNorm (iteratedFDeriv ℝ 2 (cornerCutoffProfile δ)) 2 μ₀).toReal ^ 2 ≤ _
  rw [corner_eLpNorm_toReal_sq_eq_integral_sq (hess δ hδ).1, mul_pow, Real.sq_sqrt hH,
    ← Real.rpow_two, ← Real.rpow_mul hδ.le,
    show (-(1 / 3) : ℝ) * 2 = -(2 / 3) by ring]
  exact (hess δ hδ).2

private theorem cutoff_agreeOnSideVertices {I : Type*}
    (M : PoissonRectangleQ1Mesh D₀ I) {sides : Finset (I × Fin 4)}
    (hs : M.AreBoundarySides sides) {δ : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1 / 2) :
    M.AgreeOnSideVertices sides (cornerCutoffProfile δ) cornerPhysicalProfile := by
  intro e he
  obtain ⟨t, a, hb, ha⟩ := hs e he
  have hfront : (M.cells e.1).edge e.2 ⊆ frontier lShapedDomain := by
    rw [ha]
    exact M.triangulation.segment_subset_frontier_of_isBoundaryEdge hb
  exact ⟨cornerCutoffProfile_eqOn_frontier hδ hδ₁ (hfront (left_mem_segment ℝ _ _)),
    cornerCutoffProfile_eqOn_frontier hδ hδ₁ (hfront (right_mem_segment ℝ _ _))⟩

/-- A first-order energy bound for interpolation of the regularized corner
profile gives an order-$h^{2/3}$ bound for approximating the original profile. -/
theorem gradNorm_cornerCutoffInterpolation_le (A : ℝ) (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {h β : ℝ}, 0 < h → 0 ≤ β →
      ∀ (u vh : SobolevEuclidean 2 1 2 D₀), fn u =ᵐ[μ₀] cornerPhysicalProfile →
      (∀ w : SobolevEuclidean 2 2 2 D₀,
        fn w =ᵐ[μ₀] cornerCutoffProfile h →
          gradNorm (poissonH2ToH1 w - vh) ≤ A * β * h * Real.sqrt (poissonHessianSq w)) →
      gradNorm (u - vh) ≤ C * (1 + β) * h ^ (2 / 3 : ℝ) := by
  obtain ⟨B, hB, hhess⟩ := cutoff_hessian_le
  obtain ⟨K, hK, hnear⟩ := cornerNearProfile_gradient_integral_le
  refine ⟨Real.sqrt K + A * B, by positivity, ?_⟩
  intro h β hh hβ u vh hu hinterp
  obtain ⟨w, hw⟩ := ((cutoff_memSobolev hh).memSobolevMultiIndex
    (b := 𝓑)).exists_sobolevMultiIndex
  obtain ⟨z, hz⟩ := ((near_memSobolev hh).memSobolevMultiIndex
    (b := 𝓑)).exists_sobolevMultiIndex
  have hdiff : u - poissonH2ToH1 w = z := by
    apply ext_of_fn_ae_eq
    have hw' : fn (poissonH2ToH1 w) =ᵐ[μ₀] cornerCutoffProfile h := hw
    refine (fn_sub _ _).trans ((hu.sub hw').trans ?_)
    filter_upwards [hz] with x hx
    change cornerPhysicalProfile x - cornerCutoffProfile h x = fn z x
    rw [hx, ← congrFun (cornerCutoffProfile_add_cornerNearProfile h) x, Pi.add_apply]
    ring
  have hfirst : gradNorm (u - poissonH2ToH1 w) ≤ Real.sqrt K * h ^ (2 / 3 : ℝ) := by
    rw [hdiff]
    apply le_of_pow_le_pow_left₀ (n := 2) two_ne_zero (by positivity)
    rw [near_gradNorm_sq hh z hz, mul_pow, Real.sq_sqrt hK, ← Real.rpow_two,
      ← Real.rpow_mul hh.le, show (2 / 3 : ℝ) * 2 = 4 / 3 by ring]
    exact (hnear h hh).2
  have hsecond : gradNorm (poissonH2ToH1 w - vh) ≤ A * B * β * h ^ (2 / 3 : ℝ) := by
    have hb := hinterp w hw
    have he : h * h ^ (-(1 / 3) : ℝ) = h ^ (2 / 3 : ℝ) := by
      conv_lhs => lhs; rw [← Real.rpow_one h]
      rw [← Real.rpow_add hh, show (1 : ℝ) + -(1 / 3) = 2 / 3 by ring]
    calc
      _ ≤ A * β * h * (B * h ^ (-(1 / 3) : ℝ)) :=
        hb.trans (mul_le_mul_of_nonneg_left (hhess h hh w hw) (by positivity))
      _ = _ := by rw [← he]; ring
  have hsum : u - vh = (u - poissonH2ToH1 w) + (poissonH2ToH1 w - vh) := by abel
  rw [hsum]
  calc
    _ ≤ gradNorm (u - poissonH2ToH1 w) + gradNorm (poissonH2ToH1 w - vh) := gradNorm_add_le _ _
    _ ≤ Real.sqrt K * h ^ (2 / 3 : ℝ) + A * B * β * h ^ (2 / 3 : ℝ) :=
      add_le_add hfirst hsecond
    _ ≤ _ := by
      rw [← add_mul]
      gcongr
      nlinarith [Real.sqrt_nonneg K, mul_nonneg hA hB, mul_nonneg (Real.sqrt_nonneg K) hβ]

/-- The cutoff interpolant is an admissible $Q_1$ trial function within
$C(1+\beta)h^{2/3}$ of the L-shaped corner profile in the energy seminorm. -/
theorem exists_poissonCornerQ1Trial :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {I : Type*} [Fintype I] [Nonempty I]
      (M : PoissonRectangleQ1Mesh D₀ I) (hI : M.triangulation.InteriorEdgesSubset)
      (sides : Finset (I × Fin 4)), M.AreBoundarySides sides →
      ∀ β : ℝ, 0 ≤ β → (∀ i, (M.cells i).aspect ≤ β) → M.meshSize ≤ 1 / 2 →
      ∀ (u : SobolevEuclidean 2 1 2 D₀), fn u =ᵐ[μ₀] cornerPhysicalProfile →
      ∃ vh ∈ poissonDiscreteSpaces (M.q1TestSpace (M.triangulation.traceFamily hI) sides)
        (M.q1EssentialLift cornerPhysicalProfile),
        gradNorm (u - vh) ≤ C * (1 + β) * M.meshSize ^ (2 / 3 : ℝ) := by
  obtain ⟨A, hA, hinterp⟩ := poissonQ1Interpolation_gradNorm_le
  obtain ⟨C, hC, hrate⟩ := gradNorm_cornerCutoffInterpolation_le A hA
  refine ⟨C, hC, ?_⟩
  intro I _ _ M hI sides hs β hβ haspect hsmall u hu
  let h := M.meshSize
  have hh : 0 < h := by
    obtain ⟨i⟩ := (inferInstance : Nonempty I)
    exact ((M.cells i).width_pos.trans_le (le_max_left _ _)).trans_le (M.size_le_meshSize i)
  let vh := M.q1Interp (cornerCutoffProfile h)
  have hvh := M.q1Interp_mem_trial (M.triangulation.traceFamily hI) sides
    (cutoff_agreeOnSideVertices M hs hh hsmall)
  exact ⟨vh, hvh, hrate hh hβ u vh hu fun w hw =>
    hinterp M.toPoissonRectanglePartition w (cornerCutoffProfile h) hw
      (continuousOn_cornerCutoffProfile h) vh (M.fn_q1Interp_on_cell _) β h hβ hh.le
      haspect M.size_le_meshSize⟩

/-- With any fixed positive-degree rectangular tensor nodes, interpolating the
cutoff profile gives an admissible trial function with energy error of order $h^{2/3}$. -/
theorem exists_poissonCornerTensorTrial {k : ℕ} (hk : 1 ≤ k)
    (G : PoissonRectangleNodalGrid k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {I : Type*} [Fintype I] [Nonempty I]
      (M : PoissonRectangleQ1Mesh D₀ I) (hI : M.triangulation.InteriorEdgesSubset)
      (sides : Finset (I × Fin 4)), M.AreBoundarySides sides →
      ∀ β : ℝ, 0 ≤ β → (∀ i, (M.cells i).aspect ≤ β) → M.meshSize ≤ 1 / 2 →
      ∀ (u : SobolevEuclidean 2 1 2 D₀), fn u =ᵐ[μ₀] cornerPhysicalProfile →
      ∃ vh ∈ poissonDiscreteSpaces (M.tensorTestSpace G (M.triangulation.traceFamily hI) sides)
        (M.tensorEssentialLift G cornerPhysicalProfile),
        gradNorm (u - vh) ≤ C * (1 + β) * M.meshSize ^ (2 / 3 : ℝ) := by
  obtain ⟨A, hA, hinterp⟩ := poissonQmInterpolation_gradNorm_le_of_H2 hk G
  obtain ⟨C, hC, hrate⟩ := gradNorm_cornerCutoffInterpolation_le A hA
  refine ⟨C, hC, ?_⟩
  intro I _ _ M hI sides hs β hβ haspect hsmall u hu
  let h := M.meshSize
  have hh : 0 < h := by
    obtain ⟨i⟩ := (inferInstance : Nonempty I)
    exact ((M.cells i).width_pos.trans_le (le_max_left _ _)).trans_le (M.size_le_meshSize i)
  let vh := M.tensorInterp G (cornerCutoffProfile h)
  have hagree : M.AgreeOnSideNodes G sides (cornerCutoffProfile h) cornerPhysicalProfile := by
    intro e he i
    obtain ⟨t, a, hb, ha⟩ := hs e he
    have hfront : (M.cells e.1).edge e.2 ⊆ frontier lShapedDomain := by
      rw [ha]
      exact M.triangulation.segment_subset_frontier_of_isBoundaryEdge hb
    exact cornerCutoffProfile_eqOn_frontier hh hsmall
      (hfront ((M.cells e.1).sideNode_mem_edge G e.2 i))
  have hvh := M.tensorInterp_mem_trial G (M.triangulation.traceFamily hI) sides hagree
  exact ⟨vh, hvh, hrate hh hβ u vh hu fun w hw =>
    hinterp M w (cornerCutoffProfile h) hw (continuousOn_cornerCutoffProfile h) β hβ haspect⟩

/-- The physical L-shaped corner profile has rectangular $Q_1$ Galerkin energy
error bounded by $C(1+\beta)h^{2/3}$ on fitted meshes with aspect cap $\beta$.
The essential vertex values are those of the corner profile. -/
theorem poissonCornerGalerkinRate :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {I : Type*} [Fintype I] [Nonempty I]
      (M : PoissonRectangleQ1Mesh D₀ I) (hI : M.triangulation.InteriorEdgesSubset)
      (sides : Finset (I × Fin 4)), M.AreBoundarySides sides →
      ∀ β : ℝ, 0 ≤ β → (∀ i, (M.cells i).aspect ≤ β) → M.meshSize ≤ 1 / 2 →
      ∀ {σN : Measure V} (traceN : SobolevEuclidean 2 1 2 D₀ →L[ℝ] Lp ℝ 2 σN)
        {gD : Lp ℝ 2 (M.triangulation.boundaryMeasure.restrict (M.essentialSides sides))}
        {gN : Lp ℝ 2 σN} {f : Lp ℝ 2 μ₀} {u uh : SobolevEuclidean 2 1 2 D₀},
      fn u =ᵐ[μ₀] cornerPhysicalProfile →
      isWeakPoissonSolution D₀ (poissonBoundaryTrace
        (M.triangulation.traceFamily hI) (M.essentialSides sides)) traceN gD gN f u →
      isPoissonGalerkinSolution (M.q1TestSpace (M.triangulation.traceFamily hI) sides)
        (M.q1EssentialLift cornerPhysicalProfile) (poissonLoad traceN f gN) uh →
      gradNorm (u - uh) ≤ C * (1 + β) * M.meshSize ^ (2 / 3 : ℝ) := by
  obtain ⟨C, hC, htrial⟩ := exists_poissonCornerQ1Trial
  refine ⟨C, hC, ?_⟩
  intro I _ _ M hI sides hs β hβ haspect hsmall σN traceN gD gN f u uh hu hweak hdisc
  obtain ⟨vh, hvh, hrate⟩ := htrial M hI sides hs β hβ haspect hsmall u hu
  exact ((theorem_1_3 inf_le_right hweak hdisc).2 ⟨vh, hvh, rfl⟩).trans hrate
end

end ElmanSilvesterWathen.Chapter01
