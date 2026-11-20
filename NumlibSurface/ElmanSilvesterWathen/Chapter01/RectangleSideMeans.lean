/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter01.Section05
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Side means on Cartesian rectangles

Integration by parts compares the cell mean with the mean on either
normal endpoint. Fubini and the quadratic integral bound give the
aspect-dependent factor for the side-to-volume difference.
-/

open MeasureTheory Set

namespace ElmanSilvesterWathen.Chapter01

/-- The integral of a smooth function minus its left endpoint value, with
the affine weight arising from integration by parts. -/
theorem interval_integral_sub_left_eq {a b : ℝ} {f D : ℝ → ℝ}
    (hf : Continuous f) (hD : Continuous D) (hd : ∀ t, HasDerivAt f (D t) t) :
    (∫ t in a..b, (f t - f a)) = ∫ t in a..b, (b - t) * D t := by
  have hw (t : ℝ) : HasDerivAt (fun s : ℝ => b - s) (-1) t := by
    exact (hasDerivAt_id t).const_sub b
  have hprod (t : ℝ) :
      HasDerivAt (fun s => (b - s) * (f s - f a))
        ((b - t) * D t - (f t - f a)) t := by
    convert (hw t).mul ((hd t).sub_const (f a)) using 1; ring
  have hF : (∫ t in a..b, (b - t) * D t - (f t - f a)) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hprod t)]
    · simp
    · exact (((continuous_const.sub continuous_id).mul hD).sub
        (hf.sub continuous_const)).intervalIntegrable _ _
  have hleft : IntervalIntegrable (fun t => (b - t) * D t) volume a b :=
    (((continuous_const.sub continuous_id).mul hD)).intervalIntegrable _ _
  have hright : IntervalIntegrable (fun t => f t - f a) volume a b :=
    (hf.sub continuous_const).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub hleft hright] at hF
  exact (sub_eq_zero.mp hF).symm

/-- The corresponding formula with the boundary value at the right endpoint. -/
theorem interval_integral_sub_right_eq {a b : ℝ} {f D : ℝ → ℝ}
    (hf : Continuous f) (hD : Continuous D) (hd : ∀ t, HasDerivAt f (D t) t) :
    (∫ t in a..b, (f t - f b)) = -∫ t in a..b, (t - a) * D t := by
  calc
    _ = -(∫ t in b..a, (f t - f b)) := by rw [intervalIntegral.integral_symm a b, neg_neg]
    _ = -(∫ t in b..a, (a - t) * D t) := by rw [interval_integral_sub_left_eq hf hD hd]
    _ = _ := by
      rw [intervalIntegral.integral_symm a b, neg_neg]
      rw [show (fun t => (a - t) * D t) = (fun t => -((t - a) * D t)) from
        funext (by intro t; ring), intervalIntegral.integral_neg]


open EuclideanSpace

/-- Fubini on an open Cartesian rectangle using the physical axes. -/
theorem rectangle_integral_iterated {a b c d : ℝ} (F : ℝ × ℝ → ℝ)
    (hF : Continuous F) :
    (∫ p in Ioo a b ×ˢ Ioo c d, F p) = ∫ x in Ioo a b, ∫ y in Ioo c d, F (x, y) := by
  have hi : IntegrableOn F (Ioo a b ×ˢ Ioo c d) :=
    (hF.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  let μ : Measure ℝ := volume
  change Integrable F ((μ.prod μ).restrict (Ioo a b ×ˢ Ioo c d)) at hi
  change (∫ p in Ioo a b ×ˢ Ioo c d, F p ∂μ.prod μ) = _
  rw [← Measure.prod_restrict] at hi ⊢
  exact integral_prod F hi

private theorem intervalIntegral_eq_integral_Ioo {a b : ℝ} (hab : a ≤ b) (f : ℝ → ℝ) :
    (∫ t in a..b, f t) = ∫ t in Ioo a b, f t := by
  rw [intervalIntegral.integral_of_le hab,
    setIntegral_congr_set (Ioo_ae_eq_Ioc (μ := (volume : Measure ℝ)))]

/-- On a Cartesian rectangle the volume integral of the difference from
the lower side value is the derivative integral with an affine weight. -/
theorem rectangle_integral_sub_bottom_eq {a b c d : ℝ} (hcd : c ≤ d)
    {F D : ℝ × ℝ → ℝ} (hF : Continuous F) (hD : Continuous D)
    (hd : ∀ x y, HasDerivAt (fun t => F (x, t)) (D (x, y)) y) :
    (∫ p in Ioo a b ×ˢ Ioo c d, (F p - F (p.1, c))) =
      ∫ p in Ioo a b ×ˢ Ioo c d, (d - p.2) * D p := by
  have h₁ : Continuous (fun p : ℝ × ℝ => F p - F (p.1, c)) :=
    hF.sub (hF.comp (continuous_fst.prodMk continuous_const))
  have h₂ : Continuous (fun p : ℝ × ℝ => (d - p.2) * D p) :=
    (continuous_const.sub continuous_snd).mul hD
  rw [rectangle_integral_iterated _ h₁, rectangle_integral_iterated _ h₂]
  congr 1
  funext x
  rw [← intervalIntegral_eq_integral_Ioo hcd, ← intervalIntegral_eq_integral_Ioo hcd]
  exact interval_integral_sub_left_eq
    (hF.comp (continuous_const.prodMk continuous_id))
    (hD.comp (continuous_const.prodMk continuous_id)) (hd x)

/-- The corresponding volume identity for the upper side. -/
theorem rectangle_integral_sub_top_eq {a b c d : ℝ} (hcd : c ≤ d)
    {F D : ℝ × ℝ → ℝ} (hF : Continuous F) (hD : Continuous D)
    (hd : ∀ x y, HasDerivAt (fun t => F (x, t)) (D (x, y)) y) :
    (∫ p in Ioo a b ×ˢ Ioo c d, (F p - F (p.1, d))) =
      -(∫ p in Ioo a b ×ˢ Ioo c d, (p.2 - c) * D p) := by
  have h₁ : Continuous (fun p : ℝ × ℝ => F p - F (p.1, d)) :=
    hF.sub (hF.comp (continuous_fst.prodMk continuous_const))
  have h₂ : Continuous (fun p : ℝ × ℝ => (p.2 - c) * D p) :=
    (continuous_snd.sub continuous_const).mul hD
  rw [rectangle_integral_iterated _ h₁, rectangle_integral_iterated _ h₂, ← integral_neg]
  congr 1
  funext x
  rw [← intervalIntegral_eq_integral_Ioo hcd, ← intervalIntegral_eq_integral_Ioo hcd]
  exact interval_integral_sub_right_eq
    (hF.comp (continuous_const.prodMk continuous_id))
    (hD.comp (continuous_const.prodMk continuous_id)) (hd x)

/-- Fubini for a function on the Euclidean plane with physical Cartesian axes. -/
theorem euclideanRectangle_integral_iterated {a b c d : ℝ} (f : FlowSpace 2 → ℝ)
    (hf : Continuous f) :
    (∫ p in (EuclideanSpace.rect a b c d : Set (FlowSpace 2)), f p) =
      ∫ x in Ioo a b, ∫ y in Ioo c d, f (WithLp.toLp 2 ![x, y]) := by
  let E := planeMeasurableEquiv
  let F := f ∘ E.symm
  have hE : (EuclideanSpace.rect a b c d : Set (FlowSpace 2)) =
      E ⁻¹' (Ioo a b ×ˢ Ioo c d) := by
    ext x
    simp only [mem_rect, Set.mem_preimage, E, planeMeasurableEquiv_apply, Set.mem_prod, Set.mem_Ioo,
      and_assoc]
  have hF : Continuous F := by
    change Continuous (fun p : ℝ × ℝ => f (E.symm p))
    simp only [E, planeMeasurableEquiv_symm_apply]
    fun_prop
  calc
    _ = ∫ p in E ⁻¹' (Ioo a b ×ˢ Ioo c d), F (E p) := by rw [← hE]; simp [F]
    _ = ∫ p in Ioo a b ×ˢ Ioo c d, F p :=
      measurePreserving_planeMeasurableEquiv.setIntegral_preimage_emb E.measurableEmbedding F _
    _ = _ := by
      rw [rectangle_integral_iterated F hF]
      simp only [F, Function.comp_apply, E, planeMeasurableEquiv_symm_apply]


private theorem rectangle_sqrt_volume {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    Real.sqrt (volume.real (Ioo a b ×ˢ Ioo c d)) = Real.sqrt ((b - a) * (d - c)) := by
  congr 1
  rw [show (volume : Measure (ℝ × ℝ)) = (volume : Measure ℝ).prod volume from rfl,
    measureReal_prod_prod, measureReal_def, measureReal_def,
    Real.volume_Ioo, Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr hab),
    ENNReal.toReal_ofReal (sub_nonneg.mpr hcd)]

/-- The integral of the absolute value is bounded by the square root of the
area times the physical quadratic mean without area normalization. -/
theorem rectangle_integral_norm_le {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    {D : ℝ × ℝ → ℝ} (hD : Continuous D) :
    (∫ p in Ioo a b ×ˢ Ioo c d, ‖D p‖) ≤
      Real.sqrt ((b - a) * (d - c)) *
        Real.sqrt (∫ p in Ioo a b ×ˢ Ioo c d, (D p) ^ 2) := by
  let S := Ioo a b ×ˢ Ioo c d
  let μ := (volume : Measure (ℝ × ℝ)).restrict S
  have hb : Bornology.IsBounded S :=
    (isCompact_Icc.prod isCompact_Icc).isBounded.subset (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  have hmem : MemLp D (ENNReal.ofReal 2) μ :=
    hD.memLp_restrict_of_isCompact_closure hb.isCompact_closure
  have h := integral_mul_norm_le_Lp_mul_Lq (μ := μ) Real.HolderConjugate.two_two
    (f := fun _ : ℝ × ℝ => (1 : ℝ)) (g := D) (memLp_const 1) hmem
  simp only [norm_one, one_mul, Real.rpow_two, sq_abs, Real.norm_eq_abs,
    ← Real.sqrt_eq_rpow] at h
  rw [integral_const, one_pow, smul_eq_mul, mul_one] at h
  dsimp only [μ, S] at h
  rw [measureReal_def, Measure.restrict_apply_univ, ← measureReal_def] at h
  rw [rectangle_sqrt_volume hab hcd] at h
  exact h

/-- The side-to-volume mean difference is bounded by the normal derivative
with the exact factor of normal width divided by the square root of area. -/
theorem rectangle_side_mean_sub_volume_mean_le {a b c d e : ℝ}
    (hab : a < b) (hcd : c < d) (he : e = c ∨ e = d)
    {F D : ℝ × ℝ → ℝ} (hF : Continuous F) (hD : Continuous D)
    (hd : ∀ x y, HasDerivAt (fun t => F (x, t)) (D (x, y)) y) :
    ‖(∫ x in Ioo a b, F (x, e)) / (b - a) -
      (∫ p in Ioo a b ×ˢ Ioo c d, F p) / ((b - a) * (d - c))‖ ≤
      (d - c) / Real.sqrt ((b - a) * (d - c)) *
        Real.sqrt (∫ p in Ioo a b ×ˢ Ioo c d, (D p) ^ 2) := by
  let S := Ioo a b ×ˢ Ioo c d
  let μ := (volume : Measure (ℝ × ℝ)).restrict S
  let A := (b - a) * (d - c)
  have hA : 0 < A := mul_pos (sub_pos.mpr hab) (sub_pos.mpr hcd)
  have hi {f : ℝ × ℝ → ℝ} (hf : Continuous f) : Integrable f μ :=
    (hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  have hvol : (∫ p, F (p.1, e) ∂μ) = (d - c) * (∫ x in Ioo a b, F (x, e)) := by
    have hside : Continuous (fun p : ℝ × ℝ => F (p.1, e)) :=
      hF.comp (continuous_fst.prodMk continuous_const)
    change (∫ p in Ioo a b ×ˢ Ioo c d, F (p.1, e)) = _
    rw [rectangle_integral_iterated _ hside]
    simp only [integral_const, smul_eq_mul, measureReal_def, Measure.restrict_apply_univ,
      Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr hcd.le), integral_const_mul]
  have hdiff :
      (∫ x in Ioo a b, F (x, e)) / (b - a) - (∫ p, F p ∂μ) / A =
        -(∫ p, (F p - F (p.1, e)) ∂μ) / A := by
    have hside : Integrable (fun p : ℝ × ℝ => F (p.1, e)) μ :=
      hi (hF.comp (continuous_fst.prodMk continuous_const))
    rw [integral_sub (hi hF) hside, hvol]
    dsimp only [A]
    field_simp [sub_ne_zero.mpr hab.ne', sub_ne_zero.mpr hcd.ne']; ring
  have hweighted (W : ℝ × ℝ → ℝ) (hW : Continuous W)
      (hb : ∀ p ∈ S, ‖W p‖ ≤ d - c) :
      ‖∫ p, W p * D p ∂μ‖ ≤ (d - c) * (∫ p, ‖D p‖ ∂μ) := by
    refine (norm_integral_le_integral_norm _).trans ?_
    rw [← integral_const_mul]
    apply integral_mono_ae (hi (hW.mul hD)).norm ((hi hD).norm.const_mul _)
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with p hp
    change ‖W p * D p‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hb p hp) (norm_nonneg _)
  have hnum : ‖∫ p, (F p - F (p.1, e)) ∂μ‖ ≤ (d - c) * (∫ p, ‖D p‖ ∂μ) := by
    rcases he with he | he
    · rw [he]
      rw [show (∫ p, (F p - F (p.1, c)) ∂μ) = ∫ p, (d - p.2) * D p ∂μ from
        rectangle_integral_sub_bottom_eq hcd.le hF hD hd]
      exact hweighted (fun p => d - p.2) (continuous_const.sub continuous_snd)
        (fun p hp => by rw [Real.norm_of_nonneg (sub_nonneg.mpr hp.2.2.le)]; linarith [hp.2.1])
    · rw [he]
      rw [show (∫ p, (F p - F (p.1, d)) ∂μ) = -(∫ p, (p.2 - c) * D p ∂μ) from
        rectangle_integral_sub_top_eq hcd.le hF hD hd, norm_neg]
      exact hweighted (fun p => p.2 - c) (continuous_snd.sub continuous_const)
        (fun p hp => by rw [Real.norm_of_nonneg (sub_nonneg.mpr hp.2.1.le)]; linarith [hp.2.2])
  change ‖_ - (∫ p, F p ∂μ) / A‖ ≤ (d - c) / Real.sqrt A * _
  rw [hdiff, norm_div, norm_neg, Real.norm_of_nonneg hA.le]
  refine (div_le_div_of_nonneg_right hnum hA.le).trans ?_
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (rectangle_integral_norm_le hab.le hcd.le hD) (sub_nonneg.mpr hcd.le)) hA.le).trans_eq ?_
  change ((d - c) * (Real.sqrt A * _)) / A = _
  have hs := Real.sq_sqrt hA.le
  have hv : Real.sqrt A / A = 1 / Real.sqrt A :=
    (div_eq_div_iff hA.ne' (Real.sqrt_pos.2 hA).ne').mpr (by nlinarith only [hs])
  calc
    _ = (d - c) * (Real.sqrt A / A) * Real.sqrt (∫ p in S, (D p) ^ 2) := by ring
    _ = _ := by rw [hv]; ring

end ElmanSilvesterWathen.Chapter01
