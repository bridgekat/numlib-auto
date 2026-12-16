/-
Copyright (c) 2022 Sébastien Gouëzel and 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.InnerProductSpace.NormDet
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Calculus.Rademacher

/-!
# The area formula for injective Lipschitz parametrizations
-/

open Filter Function Metric Module Set
open scoped ENNReal Function NNReal Pointwise Topology

namespace ApproximatesLinearOn

open MeasureTheory MeasureTheory.Measure

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- At almost every point of a measurable set where a map is uniformly approximated by
a linear map, its derivative within the set is within the same error in operator norm.
The argument is the Lebesgue-density-point proof of
`ApproximatesLinearOn.norm_fderiv_sub_le`, with an arbitrary normed codomain. -/
theorem norm_fderiv_sub_le_of_codomain {f : E → F} {s : Set E}
    {A : E →L[ℝ] F} {δ : ℝ≥0} (hf : ApproximatesLinearOn f A s δ)
    (μ : Measure E) [μ.IsAddHaarMeasure] (hs : MeasurableSet s) (f' : E → E →L[ℝ] F)
    (hf' : ∀ x ∈ s, HasFDerivWithinAt f (f' x) s x) : ∀ᵐ x ∂μ.restrict s, ‖f' x - A‖₊ ≤ δ := by
  /- The conclusion will hold at the Lebesgue density points of `s` (which have full measure).
    At such a point `x`, for any `z` and any `ε > 0` one has for small `r`
    that `{x} + r • closedBall z ε` intersects `s`. At a point `y` in the intersection,
    `f y - f x` is close both to `f' x (r z)` (by differentiability) and to `A (r z)`
    (by linear approximation), so these two quantities are close, i.e., `(f' x - A) z` is small. -/
  filter_upwards [Besicovitch.ae_tendsto_measure_inter_div μ s, ae_restrict_mem hs]
  -- start from a Lebesgue density point `x`, belonging to `s`.
  intro x hx xs
  -- consider an arbitrary vector `z`.
  apply ContinuousLinearMap.opNorm_le_bound _ δ.val_nonneg fun z ↦ ?_
  -- to show that `‖(f' x - A) z‖ ≤ δ ‖z‖`, it suffices to do it up to some error that vanishes
  -- asymptotically in terms of `ε > 0`.
  suffices H : ∀ ε, 0 < ε → ‖(f' x - A) z‖ ≤ (δ + ε) * (‖z‖ + ε) + ‖f' x - A‖ * ε by
    have :
      Tendsto (fun ε : ℝ ↦ ((δ : ℝ) + ε) * (‖z‖ + ε) + ‖f' x - A‖ * ε) (𝓝[>] 0)
        (𝓝 ((δ + 0) * (‖z‖ + 0) + ‖f' x - A‖ * 0)) :=
      Tendsto.mono_left (Continuous.tendsto (by fun_prop) 0) nhdsWithin_le_nhds
    simp only [add_zero, mul_zero] at this
    apply le_of_tendsto_of_tendsto tendsto_const_nhds this
    filter_upwards [self_mem_nhdsWithin]
    exact H
  -- fix a positive `ε`.
  intro ε εpos
  -- for small enough `r`, the rescaled ball `r • closedBall z ε` intersects `s`, as `x` is a
  -- density point
  have B₁ : ∀ᶠ r in 𝓝[>] (0 : ℝ), (s ∩ ({x} + r • closedBall z ε)).Nonempty :=
    eventually_nonempty_inter_smul_of_density_one μ s x hx _ measurableSet_closedBall
      (measure_closedBall_pos μ z εpos).ne'
  obtain ⟨ρ, ρpos, hρ⟩ :
    ∃ ρ > 0, ball x ρ ∩ s ⊆ {y : E | ‖f y - f x - (f' x) (y - x)‖ ≤ ε * ‖y - x‖} :=
    mem_nhdsWithin_iff.1 ((hf' x xs).isLittleO.def εpos)
  -- for small enough `r`, the rescaled ball `r • closedBall z ε` is included in the set where
  -- `f y - f x` is well approximated by `f' x (y - x)`.
  have B₂ : ∀ᶠ r in 𝓝[>] (0 : ℝ), {x} + r • closedBall z ε ⊆ ball x ρ := by
    apply nhdsWithin_le_nhds
    exact eventually_singleton_add_smul_subset isBounded_closedBall (ball_mem_nhds x ρpos)
  -- fix a small positive `r` satisfying the above properties, as well as a corresponding `y`.
  obtain ⟨r, ⟨y, ⟨ys, hy⟩⟩, rρ, rpos⟩ :
    ∃ r : ℝ,
      (s ∩ ({x} + r • closedBall z ε)).Nonempty ∧ {x} + r • closedBall z ε ⊆ ball x ρ ∧ 0 < r :=
    (B₁.and (B₂.and self_mem_nhdsWithin)).exists
  -- write `y = x + r a` with `a ∈ closedBall z ε`.
  obtain ⟨a, az, ya⟩ : ∃ a, a ∈ closedBall z ε ∧ y = x + r • a := by
    simp only [mem_smul_set, image_add_left, mem_preimage, singleton_add] at hy
    rcases hy with ⟨a, az, ha⟩
    exact ⟨a, az, by simp only [ha, add_neg_cancel_left]⟩
  have norm_a : ‖a‖ ≤ ‖z‖ + ε :=
    calc
      ‖a‖ = ‖z + (a - z)‖ := by simp only [add_sub_cancel]
      _ ≤ ‖z‖ + ‖a - z‖ := norm_add_le _ _
      _ ≤ ‖z‖ + ε := by grw [mem_closedBall_iff_norm.1 az]
  -- use the approximation properties to control `(f' x - A) a`, and then `(f' x - A) z` as `z` is
  -- close to `a`.
  have I : r * ‖(f' x - A) a‖ ≤ r * (δ + ε) * (‖z‖ + ε) :=
    calc
      r * ‖(f' x - A) a‖ = ‖(f' x - A) (r • a)‖ := by
        simp only [map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg rpos.le]
      _ = ‖f y - f x - A (y - x) - (f y - f x - (f' x) (y - x))‖ := by
        simp only [ya, add_sub_cancel_left, sub_sub_sub_cancel_left, FunLike.coe_sub,
          Pi.sub_apply, map_smul, smul_sub]
      _ ≤ ‖f y - f x - A (y - x)‖ + ‖f y - f x - (f' x) (y - x)‖ := norm_sub_le _ _
      _ ≤ δ * ‖y - x‖ + ε * ‖y - x‖ := (add_le_add (hf _ ys _ xs) (hρ ⟨rρ hy, ys⟩))
      _ = r * (δ + ε) * ‖a‖ := by
        simp only [ya, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg rpos.le]
        ring
      _ ≤ r * (δ + ε) * (‖z‖ + ε) := by gcongr
  calc
    ‖(f' x - A) z‖ = ‖(f' x - A) a + (f' x - A) (z - a)‖ := by
      congr 1
      simp only [FunLike.coe_sub, map_sub, Pi.sub_apply]
      abel
    _ ≤ ‖(f' x - A) a‖ + ‖(f' x - A) (z - a)‖ := norm_add_le _ _
    _ ≤ (δ + ε) * (‖z‖ + ε) + ‖f' x - A‖ * ‖z - a‖ := by
      apply add_le_add
      · rw [mul_assoc] at I; exact (mul_le_mul_iff_right₀ rpos).1 I
      · apply ContinuousLinearMap.le_opNorm
    _ ≤ (δ + ε) * (‖z‖ + ε) + ‖f' x - A‖ * ε := by
      rw [mem_closedBall_iff_norm'] at az
      gcongr

end ApproximatesLinearOn

open MeasureTheory MeasureTheory.Measure

/-- A Lipschitz map on a set increases normalized Euclidean Hausdorff measure by at most
the Lipschitz constant to the power of the dimension. -/
theorem LipschitzOnWith.euclideanHausdorffMeasure_image_le {X Y : Type*}
    [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [EMetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {s : Set X} {f : X → Y} {K : ℝ≥0} (hf : LipschitzOnWith K f s) (n : ℕ) :
    μHE[n] (f '' s) ≤ (K : ℝ≥0∞) ^ n * μHE[n] s := by
  simp only [euclideanHausdorffMeasure_def, _root_.smul_apply, nnreal_smul_coe_apply]
  rw [mul_left_comm ((K : ℝ≥0∞) ^ n)]
  exact mul_le_mul_right (by simpa only [ENNReal.rpow_natCast] using
    hf.hausdorffMeasure_image_le (show 0 ≤ (n : ℝ) by positivity)) _

namespace MeasureTheory

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

private noncomputable def areaFactor (A : E →L[ℝ] F) : ℝ≥0∞ :=
  ENNReal.ofReal (A : E →ₗ[ℝ] F).normDet
local notation "N" => finrank ℝ E

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] in
private theorem measure_image_le_of_dist_le_mul {f g : E → F} {s : Set E} {K : ℝ≥0}
    (hg : InjOn g s)
    (hfg : ∀ x ∈ s, ∀ y ∈ s, dist (f x) (f y) ≤ (K : ℝ) * dist (g x) (g y)) :
    μHE[N] (f '' s) ≤ (K : ℝ≥0∞) ^ N * μHE[N] (g '' s) := by
  let φ := f ∘ invFunOn g s
  have hleft := hg.leftInvOn_invFunOn
  have hlip : LipschitzOnWith K φ (g '' s) := by
    apply LipschitzOnWith.of_dist_le_mul
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    simpa only [φ, comp_apply, hleft hx, hleft hy] using hfg x hx y hy
  have himage : φ '' (g '' s) = f '' s := by
    change (fun z ↦ f (invFunOn g s z)) '' (g '' s) = _
    rw [← image_image f (invFunOn g s) (g '' s), hleft.image_image]
  rw [← himage]
  exact hlip.euclideanHausdorffMeasure_image_le _

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
private theorem dist_le_one_add_mul_of_error {f g : E → F} {s : Set E} {δ : ℝ≥0}
    (hg : ∀ x ∈ s, ∀ y ∈ s, dist x y ≤ dist (g x) (g y))
    (herr : ∀ x ∈ s, ∀ y ∈ s, ‖f x - f y - (g x - g y)‖ ≤ (δ : ℝ) * dist x y) :
    ∀ x ∈ s, ∀ y ∈ s, dist (f x) (f y) ≤ ((1 + δ : ℝ≥0) : ℝ) * dist (g x) (g y) := by
  intro x hx y hy
  calc
    dist (f x) (f y) ≤ ‖f x - f y - (g x - g y)‖ + dist (g x) (g y) := by
      simp only [dist_eq_norm]
      calc
        ‖f x - f y‖ = ‖(f x - f y - (g x - g y)) + (g x - g y)‖ := by
          rw [sub_add_cancel]
        _ ≤ _ := norm_add_le _ _
    _ ≤ (δ : ℝ) * dist (g x) (g y) + dist (g x) (g y) :=
      add_le_add_left ((herr x hx y hy).trans
        (mul_le_mul_of_nonneg_left (hg x hx y hy) δ.coe_nonneg)) _
    _ = _ := by push_cast; ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] in
private theorem pairwise_measure_image_le_of_error {f g : E → F} {s : Set E} {δ : ℝ≥0}
    (hf : ∀ x ∈ s, ∀ y ∈ s, dist x y ≤ dist (f x) (f y))
    (hg : ∀ x ∈ s, ∀ y ∈ s, dist x y ≤ dist (g x) (g y))
    (herr : ∀ x ∈ s, ∀ y ∈ s, ‖f x - f y - (g x - g y)‖ ≤ (δ : ℝ) * dist x y) :
    μHE[N] (f '' s) ≤ (1 + (δ : ℝ≥0∞)) ^ N * μHE[N] (g '' s) ∧
      μHE[N] (g '' s) ≤ (1 + (δ : ℝ≥0∞)) ^ N * μHE[N] (f '' s) := by
  have hinj (h : E → F) (hh : ∀ x ∈ s, ∀ y ∈ s, dist x y ≤ dist (h x) (h y)) :
      InjOn h s := by
    intro x hx y hy heq
    apply dist_le_zero.1
    simpa only [heq, dist_self] using hh x hx y hy
  have herr' : ∀ x ∈ s, ∀ y ∈ s, ‖g x - g y - (f x - f y)‖ ≤ (δ : ℝ) * dist x y :=
    fun x hx y hy ↦ by rw [norm_sub_rev]; exact herr x hx y hy
  constructor
  · simpa only [ENNReal.coe_add, ENNReal.coe_one] using
      measure_image_le_of_dist_le_mul (hinj g hg) (dist_le_one_add_mul_of_error hg herr)
  · simpa only [ENNReal.coe_add, ENNReal.coe_one] using
      measure_image_le_of_dist_le_mul (hinj f hf) (dist_le_one_add_mul_of_error hf herr')

omit [FiniteDimensional ℝ F] in
private theorem pairwise_normDet_le_of_error {A B : E →L[ℝ] F} {δ : ℝ≥0}
    (hA : ∀ v, ‖v‖ ≤ ‖A v‖) (hB : ∀ v, ‖v‖ ≤ ‖B v‖)
    (herr : ‖B - A‖₊ ≤ δ) :
    areaFactor B ≤ (1 + (δ : ℝ≥0∞)) ^ N * areaFactor A ∧
      areaFactor A ≤ (1 + (δ : ℝ≥0∞)) ^ N * areaFactor B := by
  let b := stdOrthonormalBasis ℝ E
  let s := parallelepiped ℝ b
  have hBA : ∀ x ∈ s, ∀ y ∈ s, ‖B x - B y - (A x - A y)‖ ≤ (δ : ℝ) * dist x y := by
    intro x _ y _
    rw [← map_sub, ← map_sub, ← _root_.sub_apply, dist_eq_norm]
    exact ((B - A).le_opNorm _).trans (mul_le_mul_of_nonneg_right herr (norm_nonneg _))
  have h := pairwise_measure_image_le_of_error
    (fun x _ y _ ↦ by simpa only [dist_eq_norm, map_sub] using hB (x - y))
    (fun x _ y _ ↦ by simpa only [dist_eq_norm, map_sub] using hA (x - y)) hBA
  let aImage := μHE[N] ((A : E →ₗ[ℝ] F) '' s)
  let bImage := μHE[N] ((B : E →ₗ[ℝ] F) '' s)
  change bImage ≤ (1 + (δ : ℝ≥0∞)) ^ N * aImage ∧
    aImage ≤ (1 + (δ : ℝ≥0∞)) ^ N * bImage at h
  have hs : volume s = 1 := b.volume_parallelepiped
  simpa only [areaFactor, aImage, bImage,
    LinearMap.euclideanHausdorffMeasure_image_eq_normDet_mul_volume, hs, mul_one] using h

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
private theorem lower_bound_fderiv {f : E → F}
    (hf : ∀ x y, dist x y ≤ dist (f x) (f y)) {x : E} {A : E →L[ℝ] F}
    (hA : HasFDerivAt f A x) (v : E) : ‖v‖ ≤ ‖A v‖ := by
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hAd : HasFDerivAt f A ((fun t : ℝ ↦ x + t • v) 0) := by simpa using hA
  -- the arguments are given explicitly: inferring them times out
  have hd : HasDerivAt (f ∘ fun t : ℝ ↦ x + t • v) (A v) 0 :=
    HasFDerivAt.comp_hasDerivAt (l := f) (l' := A) (f := fun t : ℝ ↦ x + t • v) (x := 0) hAd hline
  have hlim := hd.tendsto_slope_zero_right.norm
  simp only [Function.comp_apply, zero_smul, add_zero, zero_add] at hlim
  refine ge_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))] with t ht
  have hp : 0 < t := ht
  have hb := hf (x + t • v) x
  rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hp.le,
    dist_eq_norm] at hb
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hp.le)]
  calc
    ‖v‖ = t⁻¹ * (t * ‖v‖) := by rw [← mul_assoc, inv_mul_cancel₀ hp.ne', one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left hb (inv_nonneg.2 hp.le)

private theorem area_comparison_of_differentiableOn {f : E → F} {K : ℝ≥0}
    (hLip : LipschitzWith K f) (hLower : ∀ x y, dist x y ≤ dist (f x) (f y))
    {s : Set E} (hs : MeasurableSet s) (hDiff : ∀ x ∈ s, DifferentiableAt ℝ f x)
    {δ : ℝ≥0} (hδ : δ ≠ 0) :
    let C : ℝ≥0∞ := (1 + (δ : ℝ≥0∞)) ^ N
    μHE[N] (f '' s) ≤ (C * C) * (∫⁻ x in s, areaFactor (fderiv ℝ f x)) ∧
      (∫⁻ x in s, areaFactor (fderiv ℝ f x)) ≤ (C * C) * μHE[N] (f '' s) := by
  let C : ℝ≥0∞ := (1 + (δ : ℝ≥0∞)) ^ N
  have hC : C ≠ ⊤ := by simp [C]
  change μHE[N] (f '' s) ≤ (C * C) * (∫⁻ x in s, areaFactor (fderiv ℝ f x)) ∧
    (∫⁻ x in s, areaFactor (fderiv ℝ f x)) ≤ (C * C) * μHE[N] (f '' s)
  have hD (x : E) (hx : x ∈ s) : HasFDerivAt f (fderiv ℝ f x) x := (hDiff x hx).hasFDerivAt
  obtain ⟨t, A, ht_disj, ht_meas, ht_cover, ht_error, ht_deriv⟩ :=
    exists_partition_approximatesLinearOn_of_hasFDerivWithinAt f s (fderiv ℝ f)
      (fun x hx ↦ (hD x hx).hasFDerivWithinAt) (fun _ ↦ δ) (fun _ ↦ hδ)
  let S (n : ℕ) := s ∩ t n
  have hSm (n : ℕ) : MeasurableSet (S n) := hs.inter (ht_meas n)
  have hDisj : Pairwise (Disjoint on S) := fun i j hij ↦
    (ht_disj hij).mono inter_subset_right inter_subset_right
  have heq : s = ⋃ n, S n := by
    rw [← inter_iUnion]
    exact subset_antisymm (subset_inter Subset.rfl ht_cover) inter_subset_left
  have hf_inj : Injective f := fun x y h ↦ dist_le_zero.1 (by simpa [h] using hLower x y)
  have hImageSum : μHE[N] (f '' s) = ∑' n, μHE[N] (f '' S n) := by
    rw [heq, image_iUnion, measure_iUnion]
    · exact fun i j hij ↦ (hDisj hij).image hf_inj.injOn (subset_univ _) (subset_univ _)
    · exact fun n ↦ (hSm n).image_of_continuousOn_injOn hLip.continuous.continuousOn hf_inj.injOn
  have hIntSum : (∫⁻ x in s, areaFactor (fderiv ℝ f x)) =
      ∑' n, ∫⁻ x in S n, areaFactor (fderiv ℝ f x) := by
    rw [heq, lintegral_iUnion hSm hDisj]
  have hpiece (n : ℕ) : μHE[N] (f '' S n) ≤ (C * C) * (∫⁻ x in S n, areaFactor (fderiv ℝ f x)) ∧
      (∫⁻ x in S n, areaFactor (fderiv ℝ f x)) ≤ (C * C) * μHE[N] (f '' S n) := by
    by_cases hS : (S n).Nonempty
    swap
    · rw [not_nonempty_iff_eq_empty] at hS
      simp [hS]
    obtain ⟨y, hy, hAy⟩ := ht_deriv (hS.mono inter_subset_left) n
    have hA : ∀ v, ‖v‖ ≤ ‖A n v‖ := by rw [hAy]; exact lower_bound_fderiv hLower (hD y hy)
    have hA_lower : ∀ x ∈ S n, ∀ y ∈ S n, dist x y ≤ dist (A n x) (A n y) :=
      fun x _ y _ ↦ by simpa only [dist_eq_norm, map_sub] using hA (x - y)
    have hBA : ∀ x ∈ S n, ∀ y ∈ S n,
        ‖f x - f y - (A n x - A n y)‖ ≤ (δ : ℝ) * dist x y := by
      intro x hx y hy
      rw [← map_sub, dist_eq_norm]
      exact ht_error n x hx y hy
    have hArea : μHE[N] (f '' S n) ≤ C * (areaFactor (A n) * volume (S n)) ∧
        areaFactor (A n) * volume (S n) ≤ C * μHE[N] (f '' S n) := by
      have h := pairwise_measure_image_le_of_error (fun x _ y _ ↦ hLower x y) hA_lower hBA
      change μHE[N] (f '' S n) ≤ C * μHE[N] ((A n : E →ₗ[ℝ] F) '' S n) ∧
        μHE[N] ((A n : E →ₗ[ℝ] F) '' S n) ≤ C * μHE[N] (f '' S n) at h
      simpa only [areaFactor, LinearMap.euclideanHausdorffMeasure_image_eq_normDet_mul_volume]
        using h
    have hJ : ∀ᵐ x ∂(volume.restrict (S n)),
        areaFactor (fderiv ℝ f x) ≤ C * areaFactor (A n) ∧
          areaFactor (A n) ≤ C * areaFactor (fderiv ℝ f x) := by
      have hnear := (ht_error n).norm_fderiv_sub_le_of_codomain volume (hSm n) (fderiv ℝ f)
        (fun x hx ↦ (hD x hx.1).hasFDerivWithinAt)
      filter_upwards [ae_restrict_mem (hSm n), hnear] with x hx he
      exact pairwise_normDet_le_of_error hA (lower_bound_fderiv hLower (hD x hx.1)) he
    have hInt₁ : (∫⁻ x in S n, areaFactor (fderiv ℝ f x)) ≤
        C * (areaFactor (A n) * volume (S n)) := by
      simpa only [lintegral_const, Measure.restrict_apply_univ, mul_assoc] using
        (lintegral_mono_ae (hJ.mono fun _ h ↦ h.1))
    have hInt₂ : areaFactor (A n) * volume (S n) ≤
        C * (∫⁻ x in S n, areaFactor (fderiv ℝ f x)) := by
      simpa only [lintegral_const, Measure.restrict_apply_univ, lintegral_const_mul' C _ hC] using
        (lintegral_mono_ae (hJ.mono fun _ h ↦ h.2))
    constructor
    · rw [mul_assoc]
      exact hArea.1.trans (mul_le_mul_right hInt₂ C)
    · rw [mul_assoc]
      exact hInt₁.trans (mul_le_mul_right hArea.2 C)
  rw [hImageSum, hIntSum, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
  exact ⟨tsum_le_tsum (fun n ↦ (hpiece n).1), tsum_le_tsum (fun n ↦ (hpiece n).2)⟩

/-- The area formula for a Lipschitz parametrization with a uniform lower distance bound of
one. On any measurable set, the normalized Hausdorff measure of the image is the integral
of the norm determinant of the Fréchet derivative. The hypothesis holds for graph
parametrizations because their horizontal projection is a left inverse of norm at most one. -/
theorem euclideanHausdorffMeasure_image_eq_lintegral_normDet {f : E → F} {K : ℝ≥0}
    (hLip : LipschitzWith K f) (hLower : ∀ x y, dist x y ≤ dist (f x) (f y))
    {s : Set E} (hs : MeasurableSet s) :
    μHE[N] (f '' s) =
      ∫⁻ x in s, ENNReal.ofReal (fderiv ℝ f x).toLinearMap.normDet := by
  change μHE[N] (f '' s) = ∫⁻ x in s, areaFactor (fderiv ℝ f x)
  obtain ⟨Z, hZ, hZm, hZ0⟩ := exists_measurable_superset_of_null
    (ae_iff.1 (hLip.ae_differentiableAt (μ := volume)))
  let t := s \ Z
  have htm : MeasurableSet t := hs.diff hZm
  have hDiff : ∀ x ∈ t, DifferentiableAt ℝ f x := by
    intro x hx
    by_contra h
    exact hx.2 (hZ h)
  have hNull : μHE[N] (f '' Z) = 0 := by
    apply le_antisymm _ bot_le
    have h := hLip.lipschitzOnWith.euclideanHausdorffMeasure_image_le (s := Z) N
    rwa [InnerProductSpace.euclideanHausdorffMeasure_eq_volume, hZ0, mul_zero] at h
  have himage : μHE[N] (f '' s) = μHE[N] (f '' t) := by
    refine le_antisymm ?_ (measure_mono (image_mono sdiff_subset))
    calc
      _ ≤ μHE[N] ((f '' t) ∪ (f '' Z)) := by
        apply measure_mono
        rw [← image_union]
        exact image_mono (fun x hx ↦ by
          by_cases h : x ∈ Z
          · exact Or.inr h
          · exact Or.inl ⟨hx, h⟩)
      _ ≤ μHE[N] (f '' t) := by
        simpa only [hNull, add_zero] using
          (measure_union_le (μ := (μHE[N] : Measure F)) (f '' t) (f '' Z))
  have hInt : (∫⁻ x in s, areaFactor (fderiv ℝ f x)) =
      ∫⁻ x in t, areaFactor (fderiv ℝ f x) := by
    apply setLIntegral_congr
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hZ0] with x hx
    exact ⟨fun h ↦ ⟨h, hx⟩, And.left⟩
  rw [himage, hInt]
  let c (δ : ℝ≥0) : ℝ≥0∞ := (1 + (δ : ℝ≥0∞)) ^ N
  have hNear : ∀ᶠ δ in 𝓝[>] (0 : ℝ≥0), 0 < δ := self_mem_nhdsWithin
  have hlim : Tendsto (fun δ ↦ c δ * c δ) (𝓝[>] (0 : ℝ≥0)) (𝓝 1) := by
    have he : Continuous c := (ENNReal.continuous_pow _).comp
      ((continuous_const_add _).comp ENNReal.continuous_coe)
    have h : Tendsto c (𝓝[>] (0 : ℝ≥0)) (𝓝 1) := by
      have ht : Tendsto c (𝓝[>] (0 : ℝ≥0)) (𝓝 (c 0)) :=
        (he.tendsto 0).mono_left nhdsWithin_le_nhds
      simpa [c] using ht
    simpa only [one_mul] using ENNReal.Tendsto.mul h (Or.inl one_ne_zero) h (Or.inl one_ne_zero)
  apply le_antisymm
  · refine ge_of_tendsto (by
      simpa only [one_mul] using ENNReal.Tendsto.mul_const hlim (Or.inl one_ne_zero)) ?_
    exact hNear.mono fun δ hδ ↦ (area_comparison_of_differentiableOn hLip hLower htm hDiff hδ.ne').1
  · refine ge_of_tendsto (by
      simpa only [one_mul] using ENNReal.Tendsto.mul_const hlim (Or.inl one_ne_zero)) ?_
    exact hNear.mono fun δ hδ ↦ (area_comparison_of_differentiableOn hLip hLower htm hDiff hδ.ne').2

end MeasureTheory
