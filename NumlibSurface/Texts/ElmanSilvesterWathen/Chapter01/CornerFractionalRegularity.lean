/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.MeasureTheory.Group.Prod
import Numlib.Analysis.Sobolev.Slobodeckij
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.CornerProfile

/-!
# Elman, Silvester and Wathen, Chapter 1: Fractional Sobolev regularity of the L-shaped corner

Near a pair of close points the Hessian bounds the gradient difference along the connecting segment.
A weighted Hölder estimate and integrable radial powers then control the Sobolev–Slobodeckij
seminorm on the physical product domain. This material accompanies Chapter 1 of [elman2014finite].
-/

namespace ElmanSilvesterWathen.Chapter01

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff ENNReal Topology

noncomputable section

local notation "V" => FlowSpace 2

private theorem segment_subset_lShapedDomain_of_near {x y : V}
    (hx : x ∈ lShapedDomain) (hy : y ∈ lShapedDomain)
    (hnear : ‖y - x‖ < ‖x‖) :
    segment ℝ x y ⊆ lShapedDomain := by
  have hpx : 0 < x 0 ∨ 0 < x 1 := by
    have h : ¬ (x 0 ≤ 0 ∧ x 1 ≤ 0) := hx.2
    simpa only [not_and_or, not_le] using h
  have hpy : 0 < y 0 ∨ 0 < y 1 := by
    have h : ¬ (y 0 ≤ 0 ∧ y 1 ≤ 0) := hy.2
    simpa only [not_and_or, not_le] using h
  have hshared : ∃ i : Fin 2, 0 < x i ∧ 0 < y i := by
    by_contra! h
    have hs (i : Fin 2) : (x i) ^ 2 ≤ ((y - x) i) ^ 2 := by
      have he : (y - x) i = y i - x i := rfl
      rw [he]
      fin_cases i
      · change (x 0) ^ 2 ≤ (y 0 - x 0) ^ 2
        rcases hpx with hx₀ | hx₁
        · have hy₀ := h 0 hx₀
          nlinarith [mul_nonpos_of_nonneg_of_nonpos hx₀.le hy₀]
        · have hy₁ := h 1 hx₁
          have hy₀ := hpy.resolve_right (not_lt.mpr hy₁)
          have hx₀ : x 0 ≤ 0 := by by_contra! hp; exact (not_lt.mpr (h 0 hp)) hy₀
          nlinarith [mul_nonpos_of_nonneg_of_nonpos hy₀.le hx₀]
      · change (x 1) ^ 2 ≤ (y 1 - x 1) ^ 2
        rcases hpx with hx₀ | hx₁
        · have hy₀ := h 0 hx₀
          have hy₁ := hpy.resolve_left (not_lt.mpr hy₀)
          have hx₁ : x 1 ≤ 0 := by by_contra! hp; exact (not_lt.mpr (h 1 hp)) hy₁
          nlinarith [mul_nonpos_of_nonneg_of_nonpos hy₁.le hx₁]
        · have hy₁ := h 1 hx₁
          nlinarith [mul_nonpos_of_nonneg_of_nonpos hx₁.le hy₁]
    have H (z : V) : ‖z‖ ^ 2 = (z 0)^2 + (z 1)^2 := by
      simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    have hle : ‖x‖ ^ 2 ≤ ‖y - x‖ ^ 2 := by
      rw [H, H]
      exact add_le_add (hs 0) (hs 1)
    exact (not_le.mpr hnear) (le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) hle)
  obtain ⟨i, hxi, hyi⟩ := hshared
  rw [segment_eq_image_lineMap]
  rintro _ ⟨t, ht, rfl⟩
  rw [AffineMap.lineMap_apply_module]
  have hx' : ∀ j : Fin 2, x j ∈ Ioo (-1 : ℝ) 1 := by
    intro j
    fin_cases j
    · exact hx.1.1
    · exact hx.1.2
  have hy' : ∀ j : Fin 2, y j ∈ Ioo (-1 : ℝ) 1 := by
    intro j
    fin_cases j
    · exact hy.1.1
    · exact hy.1.2
  have hsq (j : Fin 2) : ((1 - t) • x + t • y) j ∈ Ioo (-1 : ℝ) 1 := by
    change (1 - t) * x j + t * y j ∈ Ioo (-1 : ℝ) 1
    exact (convex_Ioo (-1 : ℝ) 1) (hx' j) (hy' j) (sub_nonneg.mpr ht.2) ht.1 (by ring)
  have hp : 0 < ((1 - t) • x + t • y) i := by
    change 0 < (1 - t) * x i + t * y i
    have h := (convex_Ioi (0 : ℝ)) hxi hyi (sub_nonneg.mpr ht.2) ht.1 (by ring : 1 - t + t = 1)
    exact h
  refine ⟨⟨hsq 0, hsq 1⟩, ?_⟩
  intro h
  fin_cases i
  · exact (not_lt.mpr h.1) hp
  · exact (not_lt.mpr h.2) hp

private theorem norm_fderiv_fderiv_le_iterated_two (u : V → ℝ) (z : V) :
    ‖fderiv ℝ (fderiv ℝ u) z‖ ≤ ‖iteratedFDeriv ℝ 2 u z‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro v
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  intro w
  let m : Fin 2 → V := ![v, w]
  have h := (iteratedFDeriv ℝ 2 u z).le_opNorm m
  rw [iteratedFDeriv_two_apply, Fin.prod_univ_two] at h
  simpa [m, mul_assoc] using h

private theorem cornerGradient_near_le {x y : V}
    (hx : x ∈ lShapedDomain) (hy : y ∈ lShapedDomain)
    (hn : ‖y - x‖ < ‖x‖ / 2) :
    ‖fderiv ℝ cornerPhysicalProfile y - fderiv ℝ cornerPhysicalProfile x‖ ≤
      (2 / 9) * (‖x‖ / 2) ^ (-(4 / 3) : ℝ) * ‖y - x‖ := by
  have hr : 0 < ‖x‖ := by linarith [norm_nonneg (y - x)]
  have hseg : segment ℝ x y ⊆ lShapedDomain :=
    segment_subset_lShapedDomain_of_near hx hy (by linarith)
  refine (convex_segment (𝕜 := ℝ) x y).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) ?_ ?_
    (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
  · intro z hz
    have hD := (cornerPhysicalProfile_harmonic z (hseg hz)).1.fderiv_right (m := 1) (by decide)
    exact hD.differentiableAt one_ne_zero
  · intro z hz
    have hz' := hseg hz
    have hzdist : ‖z - x‖ ≤ ‖y - x‖ := by
      rw [segment_eq_image_lineMap] at hz
      obtain ⟨t, ht, rfl⟩ := hz
      rw [AffineMap.lineMap_apply_module', add_sub_cancel_right, norm_smul,
        Real.norm_eq_abs, abs_of_nonneg ht.1]
      exact mul_le_of_le_one_left (norm_nonneg _) ht.2
    have hzlower : ‖x‖ / 2 ≤ ‖z‖ := by
      have ht : ‖x‖ ≤ ‖z‖ + ‖z - x‖ := by
        simpa [sub_sub_cancel] using norm_sub_le z (z - x)
      linarith
    have hb := (norm_fderiv_fderiv_le_iterated_two _ _).trans
      (norm_iteratedFDeriv_two_cornerPhysicalProfile_le hz')
    refine hb.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (by positivity) hzlower (by norm_num)) (by norm_num))

private theorem corner_point_norm_pos {x : V} (hx : x ∈ lShapedDomain) : 0 < ‖x‖ := by
  apply norm_pos_iff.mpr
  intro h
  exact hx.2 (by rw [h]; simp)

private theorem radial_near_interpolation {s d r : ℝ} (hd : 0 < d) (hr : 0 < r)
    (hdr : d ≤ r) (hs : s ≤ 1) :
    r ^ (-(4 / 3) : ℝ) * d ≤ d ^ s * r ^ (-(1 / 3) - s) := by
  have he : (-(4 / 3) : ℝ) + (1 - s) = -(1 / 3) - s := by ring
  calc
    _ = r ^ (-(4 / 3) : ℝ) * (d ^ s * d ^ (1 - s)) := by
      rw [← Real.rpow_add hd, show s + (1 - s) = 1 by ring, Real.rpow_one]
    _ ≤ r ^ (-(4 / 3) : ℝ) * (d ^ s * r ^ (1 - s)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hd.le hdr (sub_nonneg.mpr hs)) (by positivity)) (by positivity)
    _ = _ := by
      rw [← he, Real.rpow_add hr]
      ring

private theorem radial_far_interpolation {s d r : ℝ} (hd : 0 ≤ d) (hr : 0 < r)
    (hdr : r ≤ 3 * d) (hs₀ : 0 ≤ s) (hs : s ≤ 1) :
    r ^ (-(1 / 3) : ℝ) ≤ 3 * d ^ s * r ^ (-(1 / 3) - s) := by
  have h₃ : (3 : ℝ) ^ s ≤ 3 := calc
    _ ≤ (3 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hs
    _ = _ := Real.rpow_one _
  calc
    _ = r ^ s * r ^ (-(1 / 3) - s) := by
      rw [← Real.rpow_add hr, show s + (-(1 / 3) - s) = -(1 / 3) by ring]
    _ ≤ (3 * d) ^ s * r ^ (-(1 / 3) - s) := by gcongr
    _ = (3 : ℝ) ^ s * d ^ s * r ^ (-(1 / 3) - s) := by
      rw [Real.mul_rpow (by norm_num : 0 ≤ (3 : ℝ)) hd]
    _ ≤ _ := by gcongr

/-- A weighted Hölder estimate for the gradient of the physical corner profile. -/
theorem cornerGradient_weighted_holder :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
      ∀ x ∈ lShapedDomain, ∀ y ∈ lShapedDomain,
        ‖fderiv ℝ cornerPhysicalProfile y - fderiv ℝ cornerPhysicalProfile x‖ ≤
          C * ‖y - x‖ ^ s * (‖x‖ ^ (-(1 / 3) - s) + ‖y‖ ^ (-(1 / 3) - s)) := by
  let A : ℝ := (2 / 9) * (2 : ℝ) ^ (4 / 3 : ℝ)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  refine ⟨A + 2, by positivity, ?_⟩
  intro s hs₀ hs x hx y hy
  by_cases hxy : x = y
  · subst y
    simp only [sub_self, norm_zero]
    positivity
  have hd : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hxy))
  have hx₀ := corner_point_norm_pos hx
  have hy₀ := corner_point_norm_pos hy
  by_cases hn : ‖y - x‖ < ‖x‖ / 2
  · have h := cornerGradient_near_le hx hy hn
    have he : (2 / 9) * (‖x‖ / 2) ^ (-(4 / 3) : ℝ) * ‖y - x‖ =
        A * (‖x‖ ^ (-(4 / 3) : ℝ) * ‖y - x‖) := by
      rw [Real.div_rpow hx₀.le (by norm_num : 0 ≤ (2 : ℝ)), Real.rpow_neg (by norm_num :
        0 ≤ (2 : ℝ)), div_inv_eq_mul]
      dsimp [A]
      ring
    rw [he] at h
    refine h.trans ((mul_le_mul_of_nonneg_left
      (radial_near_interpolation hd hx₀ (by linarith) hs) hA).trans ?_)
    have hw : ‖y - x‖ ^ s * ‖x‖ ^ (-(1 / 3) - s) ≤
        ‖y - x‖ ^ s * (‖x‖ ^ (-(1 / 3) - s) + ‖y‖ ^ (-(1 / 3) - s)) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)
    exact (mul_le_mul (by linarith : A ≤ A + 2) hw (by positivity) (by positivity)).trans_eq
      (mul_assoc _ _ _).symm
  have hxr : ‖x‖ ≤ 3 * ‖y - x‖ := by linarith
  have hyr : ‖y‖ ≤ 3 * ‖y - x‖ := by
    have ht : ‖y‖ ≤ ‖y - x‖ + ‖x‖ := by
      simpa [sub_add_cancel] using norm_add_le (y - x) x
    linarith
  have hxR := radial_far_interpolation hd.le hx₀ hxr hs₀ hs
  have hyR := radial_far_interpolation hd.le hy₀ hyr hs₀ hs
  calc
    _ ≤ ‖fderiv ℝ cornerPhysicalProfile y‖ + ‖fderiv ℝ cornerPhysicalProfile x‖ := norm_sub_le _ _
    _ ≤ (2 / 3) * ‖y‖ ^ (-(1 / 3) : ℝ) + (2 / 3) * ‖x‖ ^ (-(1 / 3) : ℝ) :=
      add_le_add (norm_fderiv_cornerPhysicalProfile_le hy) (norm_fderiv_cornerPhysicalProfile_le hx)
    _ ≤ (2 / 3) * (3 * ‖y - x‖ ^ s * ‖y‖ ^ (-(1 / 3) - s)) +
        (2 / 3) * (3 * ‖y - x‖ ^ s * ‖x‖ ^ (-(1 / 3) - s)) := by gcongr
    _ = 2 * ‖y - x‖ ^ s * (‖x‖ ^ (-(1 / 3) - s) + ‖y‖ ^ (-(1 / 3) - s)) := by ring
    _ ≤ _ := by gcongr; linarith

local notation "μ₂" => prodRestrict cornerOpens volume

private theorem ae_pair_mem_corner :
    ∀ᵐ z : V × V ∂μ₂, z.1 ∈ lShapedDomain ∧ z.2 ∈ lShapedDomain := by
  rw [show μ₂ = ((volume : Measure V).prod volume).restrict
      (lShapedDomain ×ˢ lShapedDomain) from Measure.prod_restrict _ _]
  exact ae_restrict_mem
    (isOpen_lShapedDomain.measurableSet.prod isOpen_lShapedDomain.measurableSet)

private theorem integrable_corner_pair_power {a c : ℝ} (ha : -2 < a) (hc : -2 < c) :
    Integrable (fun z : V × V => ‖z.1‖ ^ a * ‖z.1 - z.2‖ ^ c) μ₂ := by
  let A : V → ℝ := (ball 0 2).indicator (fun x => ‖x‖ ^ a)
  let B : V → ℝ := (ball 0 4).indicator (fun x => ‖x‖ ^ c)
  have hd : Module.finrank ℝ V = 2 := by simp [FlowSpace]
  have hball (s : ℝ) (hs : -2 < s) (r : ℝ) :
      Integrable ((ball (0 : V) r).indicator (fun x => ‖x‖ ^ s)) volume :=
    (integrable_indicator_iff measurableSet_ball).mpr
      (integrableOn_norm_rpow_ball_zero (by rw [hd]; decide)
        (by simpa only [hd, Nat.cast_ofNat] using hs) r)
  have hAB := (hball a ha 2).mul_prod (hball c hc 4)
  change Integrable (fun z : V × V => A z.1 * B z.2)
    ((volume : Measure V).prod volume) at hAB
  have hs := measurePreserving_prod_sub (volume : Measure V) volume
  have hShear := hs.integrable_comp_of_integrable hAB
  have hRestrict : μ₂ ≤ (volume : Measure V).prod volume :=
    Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self
  refine ((hShear.mono_measure hRestrict).congr ?_)
  filter_upwards [ae_pair_mem_corner] with z hz
  have h₁ := mem_ball_zero_iff.mp (lShapedDomain_subset_ball_two hz.1)
  have h₂ := mem_ball_zero_iff.mp (lShapedDomain_subset_ball_two hz.2)
  have h₃ : z.2 - z.1 ∈ ball (0 : V) 4 :=
    mem_ball_zero_iff.mpr ((norm_sub_le _ _).trans_lt (by linarith))
  change A z.1 * B (z.2 - z.1) = _
  dsimp only [A, B]
  rw [indicator_of_mem (lShapedDomain_subset_ball_two hz.1), indicator_of_mem h₃, norm_sub_rev]

private theorem memLp_cornerGradient_slobodeckij {σ : ℝ}
    (hσ : 0 < σ) (hσ' : σ < 2 / 3) :
    MemLp (slobodeckijQuotient σ 2 (fderiv ℝ cornerPhysicalProfile)) 2 μ₂ := by
  obtain ⟨C, hC, hholder⟩ := cornerGradient_weighted_holder
  let s := (σ + 2 / 3) / 2
  let p := -(1 / 3 : ℝ) - s
  let q := s - (σ + 1)
  have h₀ : 0 ≤ s := by dsimp [s]; linarith
  have h₁ : s ≤ 1 := by dsimp [s]; linarith
  have hp : -2 < p * 2 := by dsimp [p, s]; linarith
  have hq : -2 < q * 2 := by dsimp [q, s]; linarith
  let K : V × V → ℝ := fun z => ‖z.1‖ ^ (p * 2) * ‖z.1 - z.2‖ ^ (q * 2)
  have hK : Integrable K μ₂ := integrable_corner_pair_power hp hq
  have hswap : Integrable (fun z : V × V => ‖z.2‖ ^ (p * 2) * ‖z.1 - z.2‖ ^ (q * 2)) μ₂ := by
    refine hK.swap.congr (.of_forall fun z => ?_)
    change ‖z.2‖ ^ (p * 2) * ‖z.2 - z.1‖ ^ (q * 2) = _
    rw [norm_sub_rev]
  have hKsum := (hK.add hswap).const_mul (2 * C ^ 2)
  let G := fderiv ℝ cornerPhysicalProfile
  have hG : Measurable G := measurable_fderiv ℝ _
  have hquot : AEStronglyMeasurable (slobodeckijQuotient σ 2 G) μ₂ := by
    unfold slobodeckijQuotient
    have hs : Measurable (fun z : V × V =>
        (‖z.1 - z.2‖ ^ (σ + Module.finrank ℝ V / (2 : ℝ≥0∞).toReal))⁻¹) :=
      ((measurable_norm.comp (measurable_fst.sub measurable_snd)).pow measurable_const).inv
    exact (hs.smul ((hG.comp measurable_fst).sub (hG.comp measurable_snd))).aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq_norm hquot).mpr (hKsum.mono' (hquot.norm.pow 2) ?_)
  filter_upwards [ae_pair_mem_corner] with z hz
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (‖slobodeckijQuotient σ 2 G z‖ : ℝ))]
  have h_rhs : 0 ≤ 2 * C ^ 2 * (K z + ‖z.2‖ ^ (p * 2) * ‖z.1 - z.2‖ ^ (q * 2)) :=
    by dsimp [K]; positivity
  change ‖slobodeckijQuotient σ 2 G z‖ ^ 2 ≤
    2 * C ^ 2 * (K z + ‖z.2‖ ^ (p * 2) * ‖z.1 - z.2‖ ^ (q * 2))
  by_cases he : z.1 = z.2
  · simpa [slobodeckijQuotient, he, G, K] using h_rhs
  have hd : 0 < ‖z.1 - z.2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr he)
  have hpoint : ‖G z.1 - G z.2‖ ≤
      C * ‖z.1 - z.2‖ ^ s * (‖z.1‖ ^ p + ‖z.2‖ ^ p) := by
    have h := hholder s h₀ h₁ z.1 hz.1 z.2 hz.2
    rw [norm_sub_rev (G z.1)]
    simpa only [norm_sub_rev z.2 z.1] using h
  have hqle : ‖slobodeckijQuotient σ 2 G z‖ ≤
      C * ‖z.1 - z.2‖ ^ q * (‖z.1‖ ^ p + ‖z.2‖ ^ p) := by
    have hexp : (Module.finrank ℝ V : ℝ) / (2 : ℝ≥0∞).toReal = 1 := by
      simp [FlowSpace]
    rw [norm_slobodeckijQuotient, hexp]
    refine (div_le_div_of_nonneg_right hpoint (by positivity)).trans_eq ?_
    calc
      _ = C * (‖z.1 - z.2‖ ^ s / ‖z.1 - z.2‖ ^ (σ + 1)) *
          (‖z.1‖ ^ p + ‖z.2‖ ^ p) := by ring
      _ = _ := by rw [← Real.rpow_sub hd]
  calc
    _ ≤ (C * ‖z.1 - z.2‖ ^ q * (‖z.1‖ ^ p + ‖z.2‖ ^ p)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hqle 2
    _ ≤ (C * ‖z.1 - z.2‖ ^ q) ^ 2 * (2 * ((‖z.1‖ ^ p) ^ 2 + (‖z.2‖ ^ p) ^ 2)) := by
      rw [mul_pow]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      nlinarith [sq_nonneg (‖z.1‖ ^ p - ‖z.2‖ ^ p)]
    _ = _ := by
      dsimp [K]
      simp only [mul_pow, ← Real.rpow_two,
        ← Real.rpow_mul (norm_nonneg (z.1 - z.2)),
        ← Real.rpow_mul (norm_nonneg z.1), ← Real.rpow_mul (norm_nonneg z.2)]
      ring

open SobolevMultiIndex

local notation "B₂" => OrthonormalBasis.toBasis (EuclideanSpace.basisFun (Fin 2) ℝ)

/-- **Problem 1.27** of [elman2014finite]. The harmonic corner profile belongs
to $H^{1+sigma}$ in the Sobolev–Slobodeckij sense whenever $0<sigma<2/3$. -/
theorem exists_cornerPhysicalProfile_sobolevSlobodeckij {σ : ℝ}
    (hσ : 0 < σ) (hσ' : σ < 2 / 3) :
    ∃ U : SobolevSlobodeckij ℝ B₂ 1 σ 2 cornerOpens volume,
      SobolevSlobodeckij.fn U =ᵐ[volume.restrict lShapedDomain] cornerPhysicalProfile := by
  obtain ⟨u, hu⟩ := cornerPhysicalProfile_memH1.exists_sobolevMultiIndex
  have hc : ContDiffOn ℝ 1 cornerPhysicalProfile (cornerOpens : Set V) :=
    fun x hx => ((cornerPhysicalProfile_harmonic x hx).1.of_le (by decide)).contDiffWithinAt
  have hgrad := memLp_cornerGradient_slobodeckij hσ hσ'
  have htop (α : MultiIndexEq (Fin 2) 1) :
      MemLp (slobodeckijQuotient σ 2 (weakDeriv u α.1 : V → ℝ)) 2 μ₂ := by
    rcases α.1.eq_zero_or_exists_eq_single with hz | ⟨i, hi⟩
    · have hh := α.2
      rw [hz] at hh
      simp at hh
    rw [hi]
    let e := EuclideanSpace.single i (1 : ℝ)
    let A : (V →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ e
    have hmap : A ∘ slobodeckijQuotient σ 2 (fderiv ℝ cornerPhysicalProfile) =
        slobodeckijQuotient σ 2 (fun x => fderiv ℝ cornerPhysicalProfile x e) := by
      funext z
      simp [A, slobodeckijQuotient]
    have hp := A.comp_memLp' hgrad
    rw [hmap] at hp
    have he := Elliptic.weakDeriv_single_ae_eq_fderiv_of_contDiffOn cornerOpens hc hu i
    exact hp.ae_eq (slobodeckijQuotient_congr_ae (Ω := cornerOpens) he).symm
  let U : SobolevSlobodeckijTuple ℝ (Fin 2) 1 2 cornerOpens volume :=
    WithLp.toLp 2 (u.val, WithLp.toLp 2 (fun α => (htop α).toLp _))
  have hU : U ∈ SobolevSlobodeckij ℝ B₂ 1 σ 2 cornerOpens volume :=
    ⟨u.property, fun α => (htop α).coeFn_toLp⟩
  exact ⟨⟨U, hU⟩, hu⟩

end

end ElmanSilvesterWathen.Chapter01
