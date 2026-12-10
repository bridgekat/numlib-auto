/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.RectangleEdgeBubbleLift
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Elman, Silvester and Wathen, Chapter 1: Side means on Cartesian rectangles

Integration by parts compares the cell mean with the mean on either normal endpoint. Fubini and the
quadratic integral bound give the aspect-dependent factor for the side-to-volume difference.
Arclength and the shared-side geometry transfer the estimates to fitted physical cells and their
neighbors. Cell means telescope along a chain of adjacent cells. Integrating a coordinate derivative
gives the two corresponding physical side fluxes. This material accompanies Chapter 1 of
[elman2014finite].
-/

open MeasureTheory Set TopologicalSpace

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
    (isCompact_Icc.prod isCompact_Icc).isBounded.subset
      (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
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

open EuclideanSpace

local notation "V" => FlowSpace 2

/-- Integrate over a physical rectangle using its Cartesian coordinates. -/
theorem euclideanRectangle_integral_prod {a b c d : ℝ} (f : V → ℝ) :
    (∫ p in (EuclideanSpace.rect a b c d : Set V), f p) =
      ∫ p in Ioo a b ×ˢ Ioo c d, f (WithLp.toLp 2 ![p.1, p.2]) := by
  let E := planeMeasurableEquiv
  let F := f ∘ E.symm
  have he : (EuclideanSpace.rect a b c d : Set V) = E ⁻¹' (Ioo a b ×ˢ Ioo c d) := by
    ext p
    simp only [mem_rect, E, Set.mem_preimage, planeMeasurableEquiv_apply, Set.mem_prod,
      Set.mem_Ioo, and_assoc]
  calc
    _ = ∫ p in E ⁻¹' (Ioo a b ×ˢ Ioo c d), F (E p) := by rw [← he]; simp [F]
    _ = ∫ p in Ioo a b ×ˢ Ioo c d, F p :=
      measurePreserving_planeMeasurableEquiv.setIntegral_preimage_emb E.measurableEmbedding F _
    _ = _ := by simp only [F, Function.comp_apply, E, planeMeasurableEquiv_symm_apply]

/-- Arclength on a nondegenerate horizontal segment integrates by the
physical horizontal coordinate. -/
theorem integral_horizontalEdge_eq {a b e : ℝ} (hab : a < b) {f : V → ℝ}
    (hf : Continuous f) :
    (∫ p, f p ∂edgeMeasure (WithLp.toLp 2 ![a,e]) (WithLp.toLp 2 ![b,e])) =
      ∫ x in Ioo a b, f (WithLp.toLp 2 ![x,e]) := by
  let P : V := WithLp.toLp 2 ![a,e]
  let Q : V := WithLp.toLp 2 ![b,e]
  have hQ : Q - P = (b - a) • EuclideanSpace.single 0 1 := by
    ext i
    fin_cases i <;> simp [P, Q, EuclideanSpace.single]
  have hL : ‖Q - P‖ = b - a := by
    rw [hQ, norm_smul, EuclideanSpace.single, PiLp.norm_single, norm_one, mul_one,
      Real.norm_of_nonneg (sub_nonneg.mpr hab.le)]
  have hx (t : ℝ) : AffineMap.lineMap P Q t = WithLp.toLp 2 ![a + (b - a) * t, e] := by
    rw [AffineMap.lineMap_apply_module]
    ext i
    fin_cases i <;> simp [P, Q, PiLp.add_apply, PiLp.smul_apply] <;> ring
  change (∫ p, f p ∂edgeMeasure P Q) = _
  rw [integral_edgeMeasure hf.continuousOn, hL]
  simp_rw [hx]
  rw [← intervalIntegral_eq_integral_Ioo hab.le]
  let g (t : ℝ) := f (WithLp.toLp 2 ![t,e])
  change (b - a) * (∫ t in (0 : ℝ)..1, g (a + (b - a) * t)) = ∫ t in a..b, g t
  have h := intervalIntegral.smul_integral_comp_add_mul g (a := (0 : ℝ)) (b := 1) (b - a) a
  simpa only [smul_eq_mul, mul_zero, add_zero, mul_one, add_sub_cancel] using h

/-- For either horizontal side of a physical rectangular cell, its
arclength mean differs from the volume mean by the normal-direction
derivative times the normal width divided by the square root of area. -/
theorem euclideanRectangle_horizontalSide_mean_le {a b c d e : ℝ}
    (hab : a < b) (hcd : c < d) (he : e = c ∨ e = d)
    {f : V → ℝ} (hf : ContDiff ℝ 1 f) :
    ‖(∫ p, f p ∂edgeMeasure (WithLp.toLp 2 ![a,e]) (WithLp.toLp 2 ![b,e])) / (b - a) -
      (∫ p in (EuclideanSpace.rect a b c d : Set V), f p) / ((b - a) * (d - c))‖ ≤
      (d - c) / Real.sqrt ((b - a) * (d - c)) *
        Real.sqrt (∫ p in (EuclideanSpace.rect a b c d : Set V),
          (fderiv ℝ f p (EuclideanSpace.single 1 1)) ^ 2) := by
  let F (p : ℝ × ℝ) := f (WithLp.toLp 2 ![p.1, p.2])
  let D (p : ℝ × ℝ) := fderiv ℝ f (WithLp.toLp 2 ![p.1, p.2]) (EuclideanSpace.single 1 1)
  have ht : Continuous (fun p : ℝ × ℝ => (WithLp.toLp 2 ![p.1, p.2] : V)) := by fun_prop
  have hF : Continuous F := hf.continuous.comp ht
  have hD : Continuous D := by
    have hg := hf.continuous_fderiv (by decide : (1 : WithTop ℕ∞) ≠ 0)
    exact (hg.comp ht).clm_apply continuous_const
  have hd (x y : ℝ) : HasDerivAt (fun t => F (x, t)) (D (x,y)) y :=
    (hf.differentiable (by decide) _).hasFDerivAt.comp_hasDerivAt y (hasDerivAt_toLp_snd x y)
  rw [integral_horizontalEdge_eq hab hf.continuous, euclideanRectangle_integral_prod f,
    euclideanRectangle_integral_prod (fun p => (fderiv ℝ f p (EuclideanSpace.single 1 1)) ^ 2)]
  exact rectangle_side_mean_sub_volume_mean_le hab hcd he hF hD hd

/-- Integrate over a physical rectangle with the Cartesian coordinates exchanged. -/
theorem euclideanRectangle_integral_prod_swap {a b c d : ℝ} (f : V → ℝ) :
    (∫ p in (EuclideanSpace.rect a b c d : Set V), f p) =
      ∫ p in Ioo c d ×ˢ Ioo a b, f (WithLp.toLp 2 ![p.2, p.1]) := by
  rw [euclideanRectangle_integral_prod]
  exact (setIntegral_prod_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
    (Ioo a b) (Ioo c d) (fun p => f (WithLp.toLp 2 ![p.1, p.2]))).symm

/-- Arclength on a nondegenerate vertical segment integrates by the
physical vertical coordinate. -/
theorem integral_verticalEdge_eq {c d e : ℝ} (hcd : c < d) {f : V → ℝ}
    (hf : Continuous f) :
    (∫ p, f p ∂edgeMeasure (WithLp.toLp 2 ![e, c]) (WithLp.toLp 2 ![e, d])) =
      ∫ y in Ioo c d, f (WithLp.toLp 2 ![e, y]) := by
  let P : V := WithLp.toLp 2 ![e, c]
  let Q : V := WithLp.toLp 2 ![e, d]
  have hQ : Q - P = (d - c) • EuclideanSpace.single 1 1 := by
    ext i
    fin_cases i <;> simp [P, Q, EuclideanSpace.single]
  have hL : ‖Q - P‖ = d - c := by
    rw [hQ, norm_smul, EuclideanSpace.single, PiLp.norm_single, norm_one, mul_one,
      Real.norm_of_nonneg (sub_nonneg.mpr hcd.le)]
  have hx (t : ℝ) : AffineMap.lineMap P Q t = WithLp.toLp 2 ![e, c + (d - c) * t] := by
    rw [AffineMap.lineMap_apply_module]
    ext i
    fin_cases i <;> simp [P, Q, PiLp.add_apply, PiLp.smul_apply] <;> ring
  change (∫ p, f p ∂edgeMeasure P Q) = _
  rw [integral_edgeMeasure hf.continuousOn, hL]
  simp_rw [hx]
  rw [← intervalIntegral_eq_integral_Ioo hcd.le]
  let g (t : ℝ) := f (WithLp.toLp 2 ![e, t])
  change (d - c) * (∫ t in (0 : ℝ)..1, g (c + (d - c) * t)) = ∫ t in c..d, g t
  have h := intervalIntegral.smul_integral_comp_add_mul g (a := (0 : ℝ)) (b := 1) (d - c) c
  simpa only [smul_eq_mul, mul_zero, add_zero, mul_one, add_sub_cancel] using h

/-- The corresponding normal derivative bound for either vertical side. -/
theorem euclideanRectangle_verticalSide_mean_le {a b c d e : ℝ}
    (hab : a < b) (hcd : c < d) (he : e = a ∨ e = b)
    {f : V → ℝ} (hf : ContDiff ℝ 1 f) :
    ‖(∫ p, f p ∂edgeMeasure (WithLp.toLp 2 ![e, c]) (WithLp.toLp 2 ![e, d])) / (d - c) -
      (∫ p in (EuclideanSpace.rect a b c d : Set V), f p) / ((b - a) * (d - c))‖ ≤
      (b - a) / Real.sqrt ((b - a) * (d - c)) *
        Real.sqrt (∫ p in (EuclideanSpace.rect a b c d : Set V),
          (fderiv ℝ f p (EuclideanSpace.single 0 1)) ^ 2) := by
  let F (p : ℝ × ℝ) := f (WithLp.toLp 2 ![p.2, p.1])
  let D (p : ℝ × ℝ) := fderiv ℝ f (WithLp.toLp 2 ![p.2, p.1]) (EuclideanSpace.single 0 1)
  have ht : Continuous (fun p : ℝ × ℝ => (WithLp.toLp 2 ![p.2, p.1] : V)) := by fun_prop
  have hF : Continuous F := hf.continuous.comp ht
  have hD : Continuous D := by
    have hg := hf.continuous_fderiv (by decide : (1 : WithTop ℕ∞) ≠ 0)
    exact (hg.comp ht).clm_apply continuous_const
  have hd (y x : ℝ) : HasDerivAt (fun t => F (y, t)) (D (y, x)) x :=
    (hf.differentiable (by decide) _).hasFDerivAt.comp_hasDerivAt x (hasDerivAt_toLp_fst x y)
  rw [integral_verticalEdge_eq hcd hf.continuous, euclideanRectangle_integral_prod_swap f,
    euclideanRectangle_integral_prod_swap
      (fun p => (fderiv ℝ f p (EuclideanSpace.single 0 1)) ^ 2)]
  simpa only [mul_comm (d - c) (b - a)]
    using rectangle_side_mean_sub_volume_mean_le hcd hab he hF hD hd

private theorem normal_width_div_sqrt_area {l w : ℝ} (hl : 0 < l) (hw : 0 < w) :
    w / Real.sqrt (l * w) = Real.sqrt (w / l) := by
  rw [Real.sqrt_div hw.le, Real.sqrt_mul hl.le]
  have h := Real.sq_sqrt hw.le
  field_simp [(Real.sqrt_pos.2 hl).ne', (Real.sqrt_pos.2 hw).ne']
  nlinarith only [h]

/-- The Cartesian coordinate of a physical rectangle vertex. -/
theorem PoissonRectangle.vertex_coordinate (T : PoissonRectangle) (i : Fin 4) (k : Fin 2) :
    T.vertex i k = (![T.width / 2, T.height / 2] : Fin 2 → ℝ) k *
      q1Axis (quadrilateralVertexIndex i k) + T.center k := by
  change (T.linearPart (poissonReferenceTensorNode q1Axis (quadrilateralVertexIndex i)) +
    T.center) k = _
  rw [PiLp.add_apply, PoissonRectangle.linearPart_apply]
  rfl

/-- The arclength mean on a physical cell side approximates the cell volume
mean with a factor bounded by the square root of the cell aspect ratio. -/
theorem poissonRectangle_sideMean_sub_cellMean_le (T : PoissonRectangle) (s : Fin 4)
    {f : V → ℝ} (hf : ContDiff ℝ 1 f) :
    let P := T.vertex (PoissonRectangle.edgeStart s)
    let Q := T.vertex (PoissonRectangle.edgeEnd s)
    ‖(∫ p, f p ∂edgeMeasure P Q) / ‖Q - P‖ -
      (∫ p in (T.cell : Set V), f p) / (T.width * T.height)‖ ≤
      Real.sqrt T.aspect * Real.sqrt (∫ p in (T.cell : Set V),
        (fderiv ℝ f p (EuclideanSpace.single (![1, 0, 1, 0] s) 1)) ^ 2) := by
  let a := T.center 0 - T.width / 2
  let b := T.center 0 + T.width / 2
  let c := T.center 1 - T.height / 2
  let d := T.center 1 + T.height / 2
  have hw : b - a = T.width := by dsimp only [a, b]; ring
  have hh : d - c = T.height := by dsimp only [c, d]; ring
  have hab : a < b := sub_pos.mp (hw ▸ T.width_pos)
  have hcd : c < d := sub_pos.mp (hh ▸ T.height_pos)
  have hhor (z : ℝ) (hz : z = c ∨ z = d) :
      let P : V := WithLp.toLp 2 ![a, z]
      let Q : V := WithLp.toLp 2 ![b, z]
      ‖(∫ p, f p ∂edgeMeasure P Q) / ‖Q - P‖ -
        (∫ p in (T.cell : Set V), f p) / (T.width * T.height)‖ ≤
        Real.sqrt T.aspect * Real.sqrt (∫ p in (T.cell : Set V),
          (fderiv ℝ f p (EuclideanSpace.single 1 1)) ^ 2) := by
    let P : V := WithLp.toLp 2 ![a, z]
    let Q : V := WithLp.toLp 2 ![b, z]
    have hQ : Q - P = (b - a) • EuclideanSpace.single 0 1 := by
      ext i
      fin_cases i <;> simp [P, Q, EuclideanSpace.single]
    change ‖(∫ p, f p ∂edgeMeasure P Q) / ‖Q - P‖ - _‖ ≤ _
    rw [hQ, norm_smul, EuclideanSpace.single, PiLp.norm_single, norm_one, mul_one,
      Real.norm_of_nonneg (sub_nonneg.mpr hab.le), hw]
    have he := euclideanRectangle_horizontalSide_mean_le hab hcd hz hf
    rw [hw, hh] at he
    refine he.trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
    rw [normal_width_div_sqrt_area T.width_pos T.height_pos]
    exact Real.sqrt_le_sqrt (le_max_right _ _)
  have hvert (z : ℝ) (hz : z = a ∨ z = b) :
      let P : V := WithLp.toLp 2 ![z, c]
      let Q : V := WithLp.toLp 2 ![z, d]
      ‖(∫ p, f p ∂edgeMeasure P Q) / ‖Q - P‖ -
        (∫ p in (T.cell : Set V), f p) / (T.width * T.height)‖ ≤
        Real.sqrt T.aspect * Real.sqrt (∫ p in (T.cell : Set V),
          (fderiv ℝ f p (EuclideanSpace.single 0 1)) ^ 2) := by
    let P : V := WithLp.toLp 2 ![z, c]
    let Q : V := WithLp.toLp 2 ![z, d]
    have hQ : Q - P = (d - c) • EuclideanSpace.single 1 1 := by
      ext i
      fin_cases i <;> simp [P, Q, EuclideanSpace.single]
    change ‖(∫ p, f p ∂edgeMeasure P Q) / ‖Q - P‖ - _‖ ≤ _
    rw [hQ, norm_smul, EuclideanSpace.single, PiLp.norm_single, norm_one, mul_one,
      Real.norm_of_nonneg (sub_nonneg.mpr hcd.le), hh]
    have he := euclideanRectangle_verticalSide_mean_le hab hcd hz hf
    rw [hw, hh] at he
    refine he.trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
    rw [mul_comm T.width T.height, normal_width_div_sqrt_area T.height_pos T.width_pos]
    exact Real.sqrt_le_sqrt (le_max_left _ _)
  have hnode (s : Fin 4) : T.vertex s =
      (![WithLp.toLp 2 ![a, c], WithLp.toLp 2 ![b, c],
        WithLp.toLp 2 ![b, d], WithLp.toLp 2 ![a, d]] : Fin 4 → V) s := by
    ext i
    fin_cases s <;> fin_cases i <;>
      norm_num [PoissonRectangle.vertex_coordinate, quadrilateralVertexIndex,
        q1Axis, a, b, c, d] <;> ring
  dsimp only
  rw [hnode (PoissonRectangle.edgeStart s), hnode (PoissonRectangle.edgeEnd s)]
  fin_cases s
  · exact hhor c (Or.inl rfl)
  · exact hvert b (Or.inr rfl)
  · exact hhor d (Or.inr rfl)
  · exact hvert a (Or.inl rfl)

/-- Two fine cells with a common physical side have a difference of
volume means controlled by the normal derivative on the two cells. -/
theorem poissonRectangle_neighbor_cellMean_le {Ω : Opens V} {I : Type*}
    (M : PoissonRectangleQ1Mesh Ω I) (R : PoissonRectangleSideRefinement M)
    (e : I × Fin 4) (he : ¬ poissonRectangleIsBoundarySide M R e)
    {f : V → ℝ} (hf : ContDiff ℝ 1 f) :
    let e' := poissonRectanglePartner M R e he
    let T := M.cells e.1
    let S := M.cells e'.1
    ‖(∫ p in (T.cell : Set V), f p) / (T.width * T.height) -
      (∫ p in (S.cell : Set V), f p) / (S.width * S.height)‖ ≤
      Real.sqrt T.aspect * Real.sqrt (∫ p in (T.cell : Set V),
        (fderiv ℝ f p (EuclideanSpace.single (![1, 0, 1, 0] e.2) 1)) ^ 2) +
      Real.sqrt S.aspect * Real.sqrt (∫ p in (S.cell : Set V),
        (fderiv ℝ f p (EuclideanSpace.single (![1, 0, 1, 0] e'.2) 1)) ^ 2) := by
  let e' := poissonRectanglePartner M R e he
  let T := M.cells e.1
  let S := M.cells e'.1
  let sideMean (e : I × Fin 4) :=
    let endpoints := poissonRectangleSideEndpoints M e
    (∫ p, f p ∂edgeMeasure endpoints.1 endpoints.2) / ‖endpoints.2 - endpoints.1‖
  let cellMean (T : PoissonRectangle) := (∫ p in (T.cell : Set V), f p) / (T.width * T.height)
  have ht := poissonRectangle_sideMean_sub_cellMean_le T e.2 hf
  have hs := poissonRectangle_sideMean_sub_cellMean_le S e'.2 hf
  change ‖sideMean e - cellMean T‖ ≤ _ at ht
  change ‖sideMean e' - cellMean S‖ ≤ _ at hs
  have heq : sideMean e' = sideMean e := by
    unfold sideMean
    rw [(poissonRectanglePartner_endpoints M R e he).1]
  rw [heq] at hs
  change ‖cellMean T - cellMean S‖ ≤ _
  have h := dist_triangle (cellMean T) (sideMean e) (cellMean S)
  simp only [dist_eq_norm] at h
  refine h.trans (add_le_add ?_ hs)
  rw [norm_sub_rev]
  exact ht

/-- The mean of a scalar field over a physical rectangle. -/
noncomputable def poissonRectangleCellMean (T : PoissonRectangle) (f : V → ℝ) : ℝ :=
  (∫ p in (T.cell : Set V), f p) / (T.width * T.height)

/-- On a chain of adjacent fitted rectangles, the cell-average difference
is bounded using the sum of the cell derivative norms along the chain. -/
theorem poissonRectangle_cellMean_le_of_sideChain {Ω : Opens V} {I : Type*}
    (M : PoissonRectangleQ1Mesh Ω I) (R : PoissonRectangleSideRefinement M)
    {f : V → ℝ} (hf : ContDiff ℝ 1 f) {ρ : ℝ}
    (ha : ∀ i, (M.cells i).aspect ≤ ρ) (G : I → ℝ)
    (hG : ∀ i (a : Fin 2), Real.sqrt (∫ p in ((M.cells i).cell : Set V),
      (fderiv ℝ f p (EuclideanSpace.single a 1)) ^ 2) ≤ G i)
    (cells : ℕ → I) (m : ℕ)
    (hpath : ∀ k < m, ∃ e : I × Fin 4, ∃ he : ¬ poissonRectangleIsBoundarySide M R e,
      cells k = e.1 ∧ cells (k + 1) = (poissonRectanglePartner M R e he).1) :
    ‖poissonRectangleCellMean (M.cells (cells 0)) f -
      poissonRectangleCellMean (M.cells (cells m)) f‖ ≤
      Real.sqrt ρ * ∑ k ∈ Finset.range m, (G (cells k) + G (cells (k + 1))) := by
  rw [Finset.mul_sum]
  change dist (poissonRectangleCellMean (M.cells (cells 0)) f)
    (poissonRectangleCellMean (M.cells (cells m)) f) ≤ _
  refine dist_le_range_sum_of_dist_le (f :=
    fun k => poissonRectangleCellMean (M.cells (cells k)) f) m ?_
  intro k hk
  obtain ⟨e, he, hleft, hright⟩ := hpath k hk
  rw [hleft, hright, dist_eq_norm, mul_add]
  refine (poissonRectangle_neighbor_cellMean_le M R e he hf).trans ?_
  apply add_le_add
  · exact mul_le_mul (Real.sqrt_le_sqrt (ha _)) (hG _ _) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  · exact mul_le_mul (Real.sqrt_le_sqrt (ha _)) (hG _ _) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

/-- The integral of the vertical derivative is the difference of
the upper and lower physical side integrals. -/
theorem euclideanRectangle_integral_verticalDerivative {a b c d : ℝ}
    (hab : a < b) (hcd : c < d) {f : V → ℝ} (hf : ContDiff ℝ 1 f) :
    (∫ p in (EuclideanSpace.rect a b c d : Set V),
      fderiv ℝ f p (EuclideanSpace.single 1 1)) =
    (∫ p, f p ∂edgeMeasure (WithLp.toLp 2 ![a, d]) (WithLp.toLp 2 ![b, d])) -
      ∫ p, f p ∂edgeMeasure (WithLp.toLp 2 ![a, c]) (WithLp.toLp 2 ![b, c]) := by
  have hD : Continuous (fun p : V => fderiv ℝ f p (EuclideanSpace.single 1 1)) :=
    (hf.continuous_fderiv (by decide : (1 : WithTop ℕ∞) ≠ 0)).clm_apply continuous_const
  rw [euclideanRectangle_integral_iterated _ hD, integral_horizontalEdge_eq hab hf.continuous,
    integral_horizontalEdge_eq hab hf.continuous]
  have hInt (y : ℝ) : IntegrableOn (fun x => f (WithLp.toLp 2 ![x, y])) (Ioo a b) :=
    ((hf.continuous.comp
      (continuous_toLp₂ continuous_id continuous_const)).continuousOn.integrableOn_compact
      isCompact_Icc).mono_set Ioo_subset_Icc_self
  rw [← integral_sub (hInt d) (hInt c)]
  apply integral_congr_ae
  filter_upwards with x
  rw [← intervalIntegral_eq_integral_Ioo hcd.le]
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro y _
    exact (hf.differentiable (by decide) _).hasFDerivAt.comp_hasDerivAt y (hasDerivAt_toLp_snd x y)
  · exact (hD.comp (continuous_toLp₂ continuous_const continuous_id)).intervalIntegrable _ _

/-- The integral of the horizontal derivative is the difference of
the right and left physical side integrals. -/
theorem euclideanRectangle_integral_horizontalDerivative {a b c d : ℝ}
    (hab : a < b) (hcd : c < d) {f : V → ℝ} (hf : ContDiff ℝ 1 f) :
    (∫ p in (EuclideanSpace.rect a b c d : Set V),
      fderiv ℝ f p (EuclideanSpace.single 0 1)) =
    (∫ p, f p ∂edgeMeasure (WithLp.toLp 2 ![b, c]) (WithLp.toLp 2 ![b, d])) -
      ∫ p, f p ∂edgeMeasure (WithLp.toLp 2 ![a, c]) (WithLp.toLp 2 ![a, d]) := by
  let D (p : V) := fderiv ℝ f p (EuclideanSpace.single 0 1)
  have hD : Continuous D :=
    (hf.continuous_fderiv (by decide : (1 : WithTop ℕ∞) ≠ 0)).clm_apply continuous_const
  have h : Continuous (fun p : ℝ × ℝ => D (WithLp.toLp 2 ![p.2, p.1])) := by
    have hl : Continuous (fun p : ℝ × ℝ => (WithLp.toLp 2 ![p.2, p.1] : V)) := by fun_prop
    exact hD.comp hl
  change (∫ p in (EuclideanSpace.rect a b c d : Set V), D p) = _
  rw [euclideanRectangle_integral_prod_swap D, rectangle_integral_iterated _ h,
    integral_verticalEdge_eq hcd hf.continuous, integral_verticalEdge_eq hcd hf.continuous]
  have hInt (x : ℝ) : IntegrableOn (fun y => f (WithLp.toLp 2 ![x, y])) (Ioo c d) :=
    ((hf.continuous.comp
      (continuous_toLp₂ continuous_const continuous_id)).continuousOn.integrableOn_compact
      isCompact_Icc).mono_set Ioo_subset_Icc_self
  rw [← integral_sub (hInt b) (hInt a)]
  apply integral_congr_ae
  filter_upwards with y
  rw [← intervalIntegral_eq_integral_Ioo hab.le]
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro x _
    exact (hf.differentiable (by decide) _).hasFDerivAt.comp_hasDerivAt x (hasDerivAt_toLp_fst x y)
  · exact (hD.comp (continuous_toLp₂ continuous_id continuous_const)).intervalIntegrable _ _

/-- The integral of a coordinate derivative over a physical rectangle is
the outward flux through its two sides with a normal in that coordinate. -/
theorem poissonRectangle_integral_partial_eq_side_flux (T : PoissonRectangle) (i : Fin 2)
    {f : V → ℝ} (hf : ContDiff ℝ 1 f) :
    let side (s : Fin 4) :=
      edgeMeasure (T.vertex (PoissonRectangle.edgeStart s)) (T.vertex (PoissonRectangle.edgeEnd s))
    (∫ p in (T.cell : Set V), fderiv ℝ f p (EuclideanSpace.single i 1)) =
      (∫ p, f p ∂side (![1, 2] i)) - (∫ p, f p ∂side (![3, 0] i)) := by
  let a := T.center 0 - T.width / 2
  let b := T.center 0 + T.width / 2
  let c := T.center 1 - T.height / 2
  let d := T.center 1 + T.height / 2
  have hab : a < b := by dsimp only [a, b]; linarith [T.width_pos]
  have hcd : c < d := by dsimp only [c, d]; linarith [T.height_pos]
  have hnode (s : Fin 4) : T.vertex s =
      (![WithLp.toLp 2 ![a, c], WithLp.toLp 2 ![b, c],
        WithLp.toLp 2 ![b, d], WithLp.toLp 2 ![a, d]] : Fin 4 → V) s := by
    ext j
    fin_cases s <;> fin_cases j <;>
      norm_num [PoissonRectangle.vertex_coordinate, quadrilateralVertexIndex,
        q1Axis, a, b, c, d] <;> ring
  dsimp only
  rw [hnode (PoissonRectangle.edgeStart (![1, 2] i)),
    hnode (PoissonRectangle.edgeEnd (![1, 2] i)),
    hnode (PoissonRectangle.edgeStart (![3, 0] i)),
    hnode (PoissonRectangle.edgeEnd (![3, 0] i))]
  fin_cases i
  · exact euclideanRectangle_integral_horizontalDerivative hab hcd hf
  · exact euclideanRectangle_integral_verticalDerivative hab hcd hf

/-- If the field vanishes on a Dirichlet side, the cell mean is controlled
by its normal derivative on the cell. -/
theorem poissonRectangle_cellMean_le_of_zero_on_side (T : PoissonRectangle) (s : Fin 4)
    {f : V → ℝ} (hf : ContDiff ℝ 1 f) (hz : Set.EqOn f 0 (T.edge s)) :
    ‖poissonRectangleCellMean T f‖ ≤
      Real.sqrt T.aspect * Real.sqrt (∫ p in (T.cell : Set V),
        (fderiv ℝ f p (EuclideanSpace.single (![1, 0, 1, 0] s) 1)) ^ 2) := by
  let P := T.vertex (PoissonRectangle.edgeStart s)
  let Q := T.vertex (PoissonRectangle.edgeEnd s)
  have hzero : f =ᵐ[edgeMeasure P Q] 0 :=
    (ae_mem_segment P Q).mono (fun _ hx => hz hx)
  have h := poissonRectangle_sideMean_sub_cellMean_le T s hf
  change ‖(∫ p, f p ∂edgeMeasure P Q) / ‖Q - P‖ - poissonRectangleCellMean T f‖ ≤ _ at h
  rw [integral_congr_ae hzero] at h
  simpa only [Pi.zero_apply, integral_zero, zero_div, zero_sub, norm_neg] using h

end ElmanSilvesterWathen.Chapter01
