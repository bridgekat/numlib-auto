/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Complex.Isometry
import NumlibSurface.ElmanSilvesterWathen.Chapter01.CornerProfile
import NumlibSurface.ElmanSilvesterWathen.Chapter07.RectangularOutflow

/-!
# A flat-side Dirichlet–Neumann junction

The junction is the midpoint of the bottom side of the physical rectangle
$(0,2)\times(0,1)$. A localized square-root harmonic mode has zero Dirichlet
trace to the right of the junction and zero normal derivative to its left.
The obstruction concerns the mixed geometry in §7.3.4 of [elman2014finite].
-/

open Filter InnerProductSpace MeasureTheory Metric Set SobolevMultiIndex TopologicalSpace
open scoped Distributions ENNReal Laplacian Topology

namespace ElmanSilvesterWathen.Chapter07

open Chapter01 Chapter03 Chapter11

noncomputable section

local notation "V" => FlowSpace 2
local notation "D" => rectangularCavity 2 1
local notation "volD" => volume.restrict (D : Set V)
local notation "b" => OrthonormalBasis.toBasis (EuclideanSpace.basisFun (Fin 2) ℝ)
local notation "e" => fun i : Fin 2 ↦ EuclideanSpace.single i (1 : ℝ)
local notation "c" => (EuclideanSpace.single 0 (1 : ℝ) : V)

private def coordinates : V ≃ₗᵢ[ℝ] ℂ :=
  Complex.orthonormalBasisOneI.repr.symm.trans
    (rotation ⟨-Complex.I, by change dist (-Complex.I) 0 = 1; simp⟩)

private theorem coord_formula (x : V) :
    coordinates x = -Complex.I * Complex.orthonormalBasisOneI.repr.symm x := by
  rfl

private theorem coord_re (x : V) : (coordinates x).re = x 1 := by
  simp [coord_formula, Complex.orthonormalBasisOneI_repr_symm_apply, Complex.mul_re, Complex.mul_im]

private theorem coord_im (x : V) : (coordinates x).im = -x 0 := by
  simp [coord_formula, Complex.orthonormalBasisOneI_repr_symm_apply, Complex.mul_re, Complex.mul_im]

private theorem coord_e0 : coordinates (e 0) = -Complex.I := by
  apply Complex.ext <;> simp [coord_re, coord_im, EuclideanSpace.single]

private theorem coord_e1 : coordinates (e 1) = 1 := by
  apply Complex.ext <;> simp [coord_re, coord_im, EuclideanSpace.single]

private def root (z : ℂ) : ℂ :=
  Complex.exp (Complex.log z * (1 / 2 : ℂ) + (Real.pi / 4 : ℝ) * Complex.I)

private def rootD (z : ℂ) : ℂ := root z * (z⁻¹ * (1 / 2 : ℂ))
private def rootDD (z : ℂ) : ℂ := root z * (-(1 / 4 : ℂ)) * (z ^ 2)⁻¹

private theorem root_norm {z : ℂ} (hz : z ≠ 0) : ‖root z‖ = ‖z‖ ^ (1 / 2 : ℝ) := by
  rw [root, Complex.norm_exp, Real.rpow_def_of_pos (norm_pos_iff.mpr hz)]
  simp [Complex.mul_re, Complex.log_re]

private theorem root_hasDerivAt {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    HasDerivAt root (rootD z) z := by
  exact (((Complex.hasDerivAt_log hz).mul_const (1 / 2 : ℂ)).add_const
    ((Real.pi / 4 : ℝ) * Complex.I)).cexp

private theorem rootD_hasDerivAt {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    HasDerivAt rootD (rootDD z) z := by
  have hn := (Complex.mem_slitPlane_iff_arg.mp hz).2
  have h := (root_hasDerivAt hz).mul ((hasDerivAt_inv hn).mul_const (1 / 2 : ℂ))
  convert h using 1
  · rfl
  · unfold rootD rootDD
    field_simp [hn]
    ring

private theorem rootDD_norm {z : ℂ} (hz : z ≠ 0) :
    ‖rootDD z‖ = (1 / 4 : ℝ) * ‖z‖ ^ (-(3 / 2) : ℝ) := by
  unfold rootDD
  rw [norm_mul, norm_mul, norm_inv, norm_pow, norm_neg, root_norm hz]
  have hc : ‖(1 / 4 : ℂ)‖ = (1 / 4 : ℝ) := by norm_num [norm_div]
  rw [hc]
  have hp : ‖z‖ ^ (1 / 2 : ℝ) * (‖z‖ ^ 2)⁻¹ = ‖z‖ ^ (-(3 / 2) : ℝ) := by
    rw [show (-(3 / 2) : ℝ) = (1 / 2) - 2 by ring,
      Real.rpow_sub (norm_pos_iff.mpr hz), Real.rpow_two]
    rfl
  rw [mul_comm (‖z‖ ^ (1 / 2 : ℝ)), mul_assoc, hp]

private def z (x : V) : ℂ := coordinates (x - c)

private theorem z_re (x : V) : (z x).re = x 1 := by
  simp [z, coord_re, EuclideanSpace.single]

private theorem z_im (x : V) : (z x).im = -(x 0 - 1) := by
  simp [z, coord_im, EuclideanSpace.single]
  ring

private theorem z_ne {x : V} (hx : x ≠ c) : z x ≠ 0 := by
  intro h
  exact hx (sub_eq_zero.mp (coordinates.injective (h.trans coordinates.map_zero.symm)))

private theorem z_slit {x : V} (hx : 0 ≤ x 1) (hc : x ≠ c) : z x ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  refine (lt_or_eq_of_le hx).elim (fun h ↦ Or.inl (by rwa [z_re])) fun h ↦ ?_
  refine Or.inr ?_
  intro hi
  apply z_ne hc
  exact Complex.ext (by rw [z_re, ← h, Complex.zero_re]) (by simpa using hi)

/-- The square-root mixed mode, with the continuous value at the junction. -/
def flatMixedJunctionMode (x : V) : ℝ := if x = c then 0 else (root (z x)).im

private theorem fold_mode {x : V} (hx : x ≠ c) :
    flatMixedJunctionMode =ᶠ[𝓝 x] fun y ↦ (root (z y)).im := by
  filter_upwards [isOpen_ne.mem_nhds hx] with y hy
  simp [flatMixedJunctionMode, hy]

private theorem mode_harmonicAt {x : V} (hx : 0 ≤ x 1) (hc : x ≠ c) :
    HarmonicAt flatMixedJunctionMode x := by
  have ha : AnalyticAt ℂ root (z x) := by
    unfold root
    exact (((analyticAt_clog (z_slit hx hc)).mul analyticAt_const).add analyticAt_const).cexp
  have hh := ha.harmonicAt_im
  let f : V → ℝ := (fun w ↦ (root w).im) ∘ coordinates
  have hshift : ContinuousAt (fun y : V ↦ y - c) x := continuousAt_id.sub continuousAt_const
  have hcond : ContDiffAt ℝ 2 f (x - c) :=
    hh.1.comp (x - c) coordinates.contDiff.contDiffAt
  apply (harmonicAt_congr_nhds (fold_mode hc)).mpr
  change HarmonicAt (f ∘ fun y ↦ y - c) x
  refine ⟨hcond.comp x (contDiff_id.sub contDiff_const).contDiffAt, ?_⟩
  have he : Δ f =ᶠ[𝓝 (x - c)] 0 := by
    filter_upwards [coordinates.continuous.continuousAt.eventually hh.2] with y hy
    change Δ ((fun w ↦ (root w).im) ∘ coordinates) y = 0
    rwa [coordinates.laplacian_comp_right]
  filter_upwards [hshift.eventually he] with y hy
  change Δ (f ∘ fun q ↦ q - c) y = 0
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _
    (EuclideanSpace.basisFun (Fin 2) ℝ)]
  change (∑ i : Fin 2, iteratedFDeriv ℝ 2 (fun q ↦ f (q - c)) y
    ![(EuclideanSpace.basisFun (Fin 2) ℝ) i, (EuclideanSpace.basisFun (Fin 2) ℝ) i]) = 0
  rw [iteratedFDeriv_comp_sub]
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f
    (EuclideanSpace.basisFun (Fin 2) ℝ)] at hy
  exact hy

private theorem mode_C2 : ContDiffOn ℝ 2 flatMixedJunctionMode (D : Set V) := by
  intro x hx
  have hp : 0 < x 1 := hx.2.1
  have hc : x ≠ c := fun he ↦ by simp [he, EuclideanSpace.single] at hp
  exact (mode_harmonicAt hp.le hc).1.contDiffWithinAt

private theorem mode_first {x : V} (hx : 0 ≤ x 1) (hc : x ≠ c) (v : V) :
    fderiv ℝ flatMixedJunctionMode x v = (coordinates v * rootD (z x)).im := by
  let E : V →L[ℝ] ℂ := coordinates.toContinuousLinearEquiv.toContinuousLinearMap
  have hz := E.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const c)
  have h := (Complex.imCLM.hasFDerivAt.comp _
    ((root_hasDerivAt (z_slit hx hc)).hasFDerivAt.restrictScalars ℝ)).comp x hz
  rw [(fold_mode hc).fderiv_eq]
  change fderiv ℝ ((Complex.imCLM ∘ root) ∘ z) x v = _
  rw [h.fderiv]
  rfl

private theorem mode_second {x : V} (hx : x ∈ (D : Set V)) (u v : V) :
    fderiv ℝ (fun y ↦ fderiv ℝ flatMixedJunctionMode y u) x v =
      (coordinates u * (coordinates v * rootDD (z x))).im := by
  let E : V →L[ℝ] ℂ := coordinates.toContinuousLinearEquiv.toContinuousLinearMap
  have hp : 0 < x 1 := hx.2.1
  have hc : x ≠ c := fun he ↦ by simp [he, EuclideanSpace.single] at hp
  have hz := E.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const c)
  have hd := ((rootD_hasDerivAt (z_slit hp.le hc)).const_mul (coordinates u)).hasFDerivAt
  have h := (Complex.imCLM.hasFDerivAt.comp _ (hd.restrictScalars ℝ)).comp x hz
  have he : (fun y ↦ fderiv ℝ flatMixedJunctionMode y u) =ᶠ[𝓝 x]
      fun y ↦ (coordinates u * rootD (z y)).im := by
    filter_upwards [(D).isOpen.mem_nhds hx] with y hy
    have hy' : 0 < y 1 := hy.2.1
    exact mode_first hy'.le (fun he ↦ by simp [he, EuclideanSpace.single] at hy') u
  rw [he.fderiv_eq]
  change fderiv ℝ ((Complex.imCLM ∘ fun w ↦ coordinates u * rootD w) ∘ z) x v = _
  rw [h.fderiv]
  change (coordinates v * (coordinates u * rootDD (z x))).im = _
  congr 1
  ring

private theorem center_not_mem {x : V} (hx : x ∈ (D : Set V)) : x ≠ c :=
  fun he ↦ by
    have hy : (0 : ℝ) < x 1 := hx.2.1
    simp [he, EuclideanSpace.single] at hy

private theorem above_of_closure {x : V} (hx : x ∈ closure (D : Set V)) : 0 ≤ x 1 := by
  have h : (D : Set V) ⊆ {y | 0 ≤ y 1} := fun _ hy ↦ hy.2.1.le
  exact closure_minimal h
    (isClosed_le continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous) hx

private theorem mode_bound (x : V) : ‖flatMixedJunctionMode x‖ ≤ ‖x - c‖ ^ (1 / 2 : ℝ) := by
  by_cases hc : x = c
  · rw [flatMixedJunctionMode, ite_eq_left hc, norm_zero]
    positivity
  · rw [flatMixedJunctionMode, ite_eq_right hc, Real.norm_eq_abs]
    exact (Complex.abs_im_le_norm _).trans_eq
      (by rw [root_norm (z_ne hc), z, coordinates.norm_map])

private theorem mode_continuous : ContinuousOn flatMixedJunctionMode (closure (D : Set V)) := by
  intro x hx
  by_cases hc : x = c
  · subst x
    apply ContinuousAt.continuousWithinAt
    apply tendsto_iff_dist_tendsto_zero.2
    have he : flatMixedJunctionMode c = 0 := ite_eq_left rfl
    rw [he]
    simp only [dist_zero_right]
    have h := (Real.continuousAt_rpow_const 0 (1 / 2) (Or.inr (by norm_num))).tendsto
    have ht : Tendsto (fun y : V ↦ ‖y - c‖) (𝓝 c) (𝓝 0) := by
      have hcont : Continuous (fun y : V ↦ ‖y - c‖) :=
        (continuous_id.sub continuous_const).norm
      simpa only [sub_self, norm_zero] using (hcont.continuousAt (x := c)).tendsto
    have hlim := h.comp ht
    rw [Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0)] at hlim
    exact squeeze_zero (fun _ ↦ norm_nonneg _) mode_bound hlim
  · exact (mode_harmonicAt (above_of_closure hx) hc).1.continuousAt.continuousWithinAt

private theorem norm_first {x : V} (hx : x ∈ (D : Set V)) (i : Fin 2) :
    ‖fderiv ℝ flatMixedJunctionMode x (e i)‖ ≤ (1 / 2 : ℝ) * ‖x - c‖ ^ (-(1 / 2) : ℝ) := by
  have hc := center_not_mem hx
  have hz : 0 < ‖z x‖ := norm_pos_iff.mpr (z_ne hc)
  rw [mode_first hx.2.1.le hc, Real.norm_eq_abs]
  refine (Complex.abs_im_le_norm _).trans_eq ?_
  rw [norm_mul, coordinates.norm_map, PiLp.norm_single, norm_one, one_mul,
    rootD, norm_mul, norm_mul, norm_inv, root_norm (z_ne hc)]
  have hp : ‖z x‖ ^ (1 / 2 : ℝ) * ‖z x‖⁻¹ = ‖z x‖ ^ (-(1 / 2) : ℝ) := by
    rw [show (-(1 / 2) : ℝ) = 1 / 2 - 1 by ring, Real.rpow_sub hz, Real.rpow_one]
    rfl
  rw [← mul_assoc, hp, z, coordinates.norm_map]
  norm_num [norm_div]
  ring

private theorem radius_sq (x : V) : ‖x - c‖ ^ 2 = (x 0 - 1) ^ 2 + (x 1) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs, EuclideanSpace.single]

private theorem subset_ball : (D : Set V) ⊆ ball c 2 := by
  intro x hx
  rw [mem_ball, dist_eq_norm]
  have hx₀ : x 0 ∈ Ioo (0 : ℝ) 2 := hx.1
  have hx₁ : x 1 ∈ Ioo (0 : ℝ) 1 := hx.2
  have hn := radius_sq x
  have h₀ : (x 0 - 1) ^ 2 ≤ 1 := by nlinarith [mul_nonneg hx₀.1.le (sub_nonneg.mpr hx₀.2.le)]
  have h₁ : (x 1) ^ 2 ≤ 1 := by nlinarith [mul_nonneg hx₁.1.le (sub_nonneg.mpr hx₁.2.le)]
  nlinarith [norm_nonneg (x - c)]

private theorem radial_memLp (s : ℝ) (hs : -(2 : ℝ) < s * 2) :
    MemLp (fun x : V ↦ ‖x - c‖ ^ s) 2 volD := by
  have h := memLp_comp_affine (μ := (volume : Measure V))
    (ContinuousLinearEquiv.refl ℝ V) (-c) isOpen_ball.measurableSet
    (memLp_norm_rpow_ball (N := 2) (by decide) hs 2)
  have he : (fun x : V ↦ (ContinuousLinearEquiv.refl ℝ V) x + -c) ⁻¹' ball 0 2 =
      ball c 2 := by
    ext x
    simp [mem_ball, dist_eq_norm, sub_eq_add_neg]
  rw [he] at h
  have hh : MemLp (fun x : V ↦ ‖x - c‖ ^ s) 2 (volume.restrict (ball c 2)) := by
    have hp : ((2 : ℕ) : ℝ≥0∞) = 2 := by norm_num
    simpa only [ContinuousLinearEquiv.refl_apply, sub_eq_add_neg, hp] using h
  exact hh.mono_measure (Measure.restrict_mono subset_ball le_rfl)

private theorem mode_memH1 :
    MemSobolevMultiIndex b flatMixedJunctionMode 1 2 D volume := by
  have hC := mode_C2.of_le (by decide : (1 : WithTop ℕ∞) ≤ 2)
  have hm := (D).isOpen.measurableSet
  refine SobolevEuclidean.memSobolevMultiIndex_one_of_forall ?_ (fun i ↦ ?_)
    (fun i ↦ hC.hasWeakIteratedLineDerivOn_single D i)
  · exact (radial_memLp (1 / 2) (by norm_num)).mono'
      (hC.continuousOn.aestronglyMeasurable hm) (Eventually.of_forall mode_bound)
  · have hr : MemLp (fun x : V ↦ (1 / 2 : ℝ) * ‖x - c‖ ^ (-(1 / 2) : ℝ)) 2 volD :=
      (radial_memLp (-(1 / 2)) (by norm_num)).const_mul (1 / 2 : ℝ)
    refine hr.mono' ?_ ?_
    · exact ((hC.continuousOn_fderiv_of_isOpen (D).isOpen (by decide)).clm_apply
        continuousOn_const).aestronglyMeasurable hm
    · filter_upwards [ae_restrict_mem hm] with x hx
      simpa only [norm_mul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
        Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)] using norm_first hx i

private def cutoff (x : V) : ℝ :=
  Real.smoothTransition (2 - 16 * ((x 0 - 1) ^ 2 + (x 1) ^ 2))

private theorem cutoff_smooth : ContDiff ℝ 2 cutoff := by
  unfold cutoff
  fun_prop

private theorem cutoff_one {x : V} (hx : x ∈ ball c (1 / 4)) : cutoff x = 1 := by
  rw [mem_ball, dist_eq_norm] at hx
  apply Real.smoothTransition.one_of_one_le
  rw [← radius_sq]
  nlinarith [norm_nonneg (x - c)]

private theorem cutoff_zero {x : V} (hx : (1 / 2 : ℝ) ≤ ‖x - c‖) : cutoff x = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  rw [← radius_sq]
  nlinarith [norm_nonneg (x - c)]

private theorem cutoff_compact : HasCompactSupport cutoff := by
  change IsCompact (closure (Function.support cutoff))
  refine (isCompact_closedBall c (1 / 2)).of_isClosed_subset isClosed_closure
    (closure_minimal ?_ isClosed_closedBall)
  intro x hx
  rw [mem_closedBall, dist_eq_norm]
  by_contra! h
  exact hx (cutoff_zero h.le)

/-- The mode is localized to a neighborhood of the junction in physical coordinates. -/
def flatMixedJunctionField (x : V) : ℝ := cutoff x * flatMixedJunctionMode x

private theorem field_agrees {x : V} (hx : x ∈ ball c (1 / 4)) :
    flatMixedJunctionField =ᶠ[𝓝 x] flatMixedJunctionMode := by
  filter_upwards [isOpen_ball.mem_nhds hx] with y hy
  simp [flatMixedJunctionField, cutoff_one hy]

/-- The localized singular field belongs to the physical energy space. -/
theorem flatMixedJunctionField_memH1 :
    MemSobolevMultiIndex b flatMixedJunctionField 1 2 D volume := by
  have hχ : IsContDiffConstOffCompact 1 cutoff :=
    IsContDiffConstOffCompact.of_hasCompactSupport (cutoff_smooth.of_le (by decide)) cutoff_compact
  exact MemSobolevMultiIndex.mul_of_isContDiffConstOffCompact 1 hχ mode_memH1

private theorem field_C2 : ContDiffOn ℝ 2 flatMixedJunctionField (D : Set V) :=
  cutoff_smooth.contDiffOn.mul mode_C2

private theorem field_continuous : ContinuousOn flatMixedJunctionField (closure (D : Set V)) :=
  cutoff_smooth.continuous.continuousOn.mul mode_continuous

private abbrev nearJunction : Set V := (D : Set V) ∩ ball c (1 / 4)

private theorem weight_not_integrable :
    ¬ IntegrableOn (fun x : V ↦ ‖x - c‖ ^ (-3 : ℝ)) nearJunction := by
  intro h
  let I := ∫ x in nearJunction, ‖x - c‖ ^ (-3 : ℝ)
  have hlo (δ : ℝ) (hδ : 0 < δ) (hδ₁ : δ ≤ 1 / 4) :
      (Real.pi / 16) * δ ^ (-1 : ℝ) ≤ I := by
    let a : V := c + (δ / 2) • e 1
    let U := ball a (δ / 4)
    let _ : IsFiniteMeasure (volume.restrict U) :=
      isFiniteMeasure_restrict.2 (show volume U < ⊤ from measure_ball_lt_top).ne
    have ha : ‖a - c‖ = δ / 2 := by
      simp [a, norm_smul, PiLp.norm_single, abs_of_nonneg hδ.le]
    have hay : a 1 = δ / 2 := by simp [a, EuclideanSpace.single, PiLp.smul_apply]
    have hgeo (x : V) (hx : x ∈ U) :
        x ∈ nearJunction ∧ 0 < ‖x - c‖ ∧ ‖x - c‖ < δ := by
      have hd : ‖x - a‖ < δ / 4 := by simpa only [U, mem_ball, dist_eq_norm] using hx
      have hr : ‖x - c‖ < δ := by
        have htri : ‖x - c‖ ≤ ‖x - a‖ + ‖a - c‖ := by
          simpa only [sub_add_sub_cancel] using norm_add_le (x - a) (a - c)
        linarith
      have hy : 0 < x 1 := by
        have hd₁ := (PiLp.norm_apply_le (x - a) 1).trans_lt hd
        change |x 1 - a 1| < δ / 4 at hd₁
        rw [hay] at hd₁
        linarith [(abs_lt.mp hd₁).1]
      have hx₀ := (PiLp.norm_apply_le (x - c) 0).trans_lt (hr.trans_le hδ₁)
      have hx₁ := (PiLp.norm_apply_le (x - c) 1).trans_lt (hr.trans_le hδ₁)
      change |x 0 - c 0| < 1 / 4 at hx₀
      change |x 1 - c 1| < 1 / 4 at hx₁
      have hc₀ : c 0 = 1 := by simp [EuclideanSpace.single]
      have hc₁ : c 1 = 0 := by simp [EuclideanSpace.single]
      rw [hc₀] at hx₀
      rw [hc₁, sub_zero] at hx₁
      have hD : x ∈ (D : Set V) := by
        change x 0 ∈ Ioo 0 2 ∧ x 1 ∈ Ioo 0 1
        exact ⟨⟨by linarith [(abs_lt.mp hx₀).1], by linarith [(abs_lt.mp hx₀).2]⟩,
          hy, by linarith [(abs_lt.mp hx₁).2]⟩
      exact ⟨⟨hD, mem_ball_iff_norm.2 (hr.trans_le hδ₁)⟩,
        norm_pos_iff.mpr (sub_ne_zero.mpr (center_not_mem hD)), hr⟩
    have hsub : U ⊆ nearJunction := fun x hx ↦ (hgeo x hx).1
    have hi : IntegrableOn (fun x : V ↦ ‖x - c‖ ^ (-3 : ℝ)) U := h.mono_set hsub
    have hc : (∫ _x in U, δ ^ (-3 : ℝ)) = (Real.pi / 16) * δ ^ (-1 : ℝ) := by
      rw [setIntegral_const]
      have hv : volume.real U = (δ / 4) ^ 2 * Real.pi := by
        simp [U, Measure.real, EuclideanSpace.volume_ball_fin_two, ENNReal.toReal_mul,
          ENNReal.toReal_ofReal (by positivity : 0 ≤ δ / 4), ENNReal.toReal_ofReal Real.pi_pos.le]
      rw [hv, smul_eq_mul, show (δ / 4) ^ 2 * Real.pi = (Real.pi / 16) * δ ^ 2 by ring,
        mul_assoc, ← Real.rpow_natCast, ← Real.rpow_add hδ]
      congr 1
      norm_num
    calc
      _ = ∫ _x in U, δ ^ (-3 : ℝ) := hc.symm
      _ ≤ ∫ x in U, ‖x - c‖ ^ (-3 : ℝ) := by
        apply integral_mono_ae (integrable_const _) hi
        filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with x hx
        exact Real.rpow_le_rpow_of_nonpos (hgeo x hx).2.1 (hgeo x hx).2.2.le (by norm_num)
      _ ≤ I := setIntegral_mono_set h
        (Eventually.of_forall fun x ↦ Real.rpow_nonneg (norm_nonneg _) _)
        (Eventually.of_forall hsub)
  have ht := (tendsto_rpow_neg_nhdsGT_zero (show (-1 : ℝ) < 0 by norm_num)).const_mul_atTop
    (show 0 < Real.pi / 16 by positivity)
  have hlarge := tendsto_atTop.1 ht (I + 1)
  have hs : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ ≤ 1 / 4 :=
    (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 4)).filter_mono nhdsWithin_le_nhds
  have hf : ∀ᶠ _ : ℝ in 𝓝[>] (0 : ℝ), False := by
    filter_upwards [hlarge, hs, self_mem_nhdsWithin] with δ hlarge hs hp
    linarith only [hlarge, hlo δ hp hs]
  exact hf.exists.choose_spec

set_option maxHeartbeats 1200000 in
-- Compare the two actual weak second derivatives with the complex derivative in the inner ball.
/-- The localized mode fails to belong to physical $H^2$. -/
theorem flatMixedJunctionField_not_memH2 :
    ¬ MemSobolevMultiIndex b flatMixedJunctionField 2 2 D volume := by
  intro h
  obtain ⟨U, hU⟩ := h.exists_sobolevMultiIndex
  let U₁ := poissonH2ToH1 U
  let W := partialDeriv ℝ b 2 D volume (0 : Fin 2) U
  let v (x : V) := fderiv ℝ flatMixedJunctionField x (e 0)
  have hu : fn U₁ =ᵐ[volD] flatMixedJunctionField := hU
  have hfirst := Elliptic.weakDeriv_single_ae_eq_fderiv_of_contDiffOn D
    (field_C2.of_le (by decide)) hu (0 : Fin 2)
  have hW : fn W =ᵐ[volD] v := by
    have he : fn W = (weakDeriv U₁ (MultiIndexLE.single 0) : V → ℝ) := by
      unfold W U₁
      rw [fn_partialDeriv]
      rfl
    rw [he]
    exact hfirst
  have hCv : ContDiffOn ℝ 1 v (D : Set V) :=
    (field_C2.fderiv_of_isOpen (D).isOpen (by decide)).clm_apply contDiffOn_const
  have hD (i : Fin 2) := Elliptic.weakDeriv_single_ae_eq_fderiv_of_contDiffOn D hCv hW i
  let X (i : Fin 2) := weakDeriv W (MultiIndexLE.single i)
  have hI : Integrable (fun x ↦ X 0 x * X 0 x + X 1 x * X 1 x) volD :=
    ((Lp.memLp (X 0)).integrable_mul (Lp.memLp (X 0))).add
      ((Lp.memLp (X 1)).integrable_mul (Lp.memLp (X 1)))
  have hk : MeasurableSet nearJunction := (D).isOpen.measurableSet.inter isOpen_ball.measurableSet
  have hμ : volume.restrict nearJunction ≤ volD := Measure.restrict_mono inter_subset_left le_rfl
  have he : (fun x ↦ X 0 x * X 0 x + X 1 x * X 1 x) =ᵐ[volume.restrict nearJunction]
      fun x ↦ (1 / 4 : ℝ) ^ 2 * ‖x - c‖ ^ (-3 : ℝ) := by
    filter_upwards [ae_mono hμ (hD 0), ae_mono hμ (hD 1), ae_restrict_mem hk] with x h₀ h₁ hx
    have hm (j : Fin 2) :
        fderiv ℝ v x (e j) = (coordinates (e 0) * (coordinates (e j) * rootDD (z x))).im := by
      have hh := ((field_agrees hx.2).fderiv (𝕜 := ℝ)).mono fun _ hy ↦
        congrArg (fun A : V →L[ℝ] ℝ ↦ A (e 0)) hy
      change v =ᶠ[𝓝 x] _ at hh
      rw [hh.fderiv_eq, mode_second hx.1]
    change X 0 x = fderiv ℝ v x (e 0) at h₀
    change X 1 x = fderiv ℝ v x (e 1) at h₁
    have hsq : ‖rootDD (z x)‖ ^ 2 = (1 / 4 : ℝ) ^ 2 * ‖x - c‖ ^ (-3 : ℝ) := by
      rw [rootDD_norm (z_ne (center_not_mem hx.1)), z, coordinates.norm_map, mul_pow]
      have hp : (‖x - c‖ ^ (-(3 / 2) : ℝ)) ^ 2 = ‖x - c‖ ^ (-3 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
        congr 1
        norm_num
      rw [hp]
    rw [h₀, h₁, hm, hm, coord_e0, coord_e1, ← hsq, Complex.sq_norm, Complex.normSq_apply]
    simp [Complex.mul_im, Complex.mul_re]
    ring
  apply weight_not_integrable
  have hi := ((hI.mono_measure hμ).congr he).const_mul ((1 / 4 : ℝ) ^ 2)⁻¹
  exact hi.congr (Eventually.of_forall fun x ↦ by
    dsimp only
    rw [← mul_assoc, inv_mul_cancel₀ (by norm_num : (1 / 4 : ℝ) ^ 2 ≠ 0), one_mul])


private theorem two_pos_real : (0 : ℝ) < 2 := by norm_num

local notation "B" => rectangularCavityBoundaryData two_pos_real zero_lt_one
local notation "T" => rectangularCavity_traceFamily two_pos_real zero_lt_one

/-- The other three walls and the right open portion of the bottom wall carry
essential data. Individual corner and junction points are arclength-null. -/
def flatMixedJunctionDirichlet : Set V :=
  CavityWall.left.face 2 1 ∪ CavityWall.right.face 2 1 ∪ CavityWall.top.face 2 1 ∪
    (CavityWall.bottom.face 2 1 ∩ {x | 1 < x 0})

/-- The left open portion of the bottom wall is the natural side. -/
def flatMixedJunctionNeumann : Set V :=
  CavityWall.bottom.face 2 1 ∩ {x | x 0 < 1}

private theorem mode_zero_right {x : V} (hy : x 1 = 0) (hx : 1 < x 0) :
    flatMixedJunctionMode x = 0 := by
  have hc : x ≠ c := fun h ↦ by simp [h, EuclideanSpace.single] at hx
  have ha : (z x).arg = -(Real.pi / 2) := Complex.arg_eq_neg_pi_div_two_iff.mpr
    ⟨(z_re x).trans hy, by rw [z_im]; linarith⟩
  rw [flatMixedJunctionMode, ite_eq_right hc, root, Complex.exp_im]
  have he : (Complex.log (z x) * (1 / 2 : ℂ) + (Real.pi / 4 : ℝ) * Complex.I).im = 0 := by
    simp [Complex.mul_im, Complex.log_im, ha]
    ring
  rw [he, Real.sin_zero, mul_zero]

private theorem field_zero_essential {x : V} (hx : x ∈ flatMixedJunctionDirichlet) :
    flatMixedJunctionField x = 0 := by
  have hzero (h : (1 / 2 : ℝ) ≤ ‖x - c‖) : flatMixedJunctionField x = 0 := by
    rw [flatMixedJunctionField, cutoff_zero h, zero_mul]
  have hr := radius_sq x
  rcases hx with ((hl | hr') | ht) | ⟨hb, hx₀⟩
  · apply hzero
    have he : x 0 = 0 := hl.1
    rw [he] at hr
    nlinarith [sq_nonneg (x 1), norm_nonneg (x - c)]
  · apply hzero
    have he : x 0 = 2 := hr'.1
    rw [he] at hr
    nlinarith [sq_nonneg (x 1), norm_nonneg (x - c)]
  · apply hzero
    have he : x 1 = 1 := ht.1
    rw [he] at hr
    nlinarith [sq_nonneg (x 0 - 1), norm_nonneg (x - c)]
  · rw [flatMixedJunctionField, mode_zero_right hb.1 hx₀, mul_zero]

/-- The Sobolev trace vanishes on the physical Dirichlet faces. -/
theorem flatMixedJunctionField_dirichlet_trace (U : SobolevEuclidean 2 1 2 D)
    (hU : fn U =ᵐ[volD] flatMixedJunctionField) :
    poissonBoundaryTrace T flatMixedJunctionDirichlet U = 0 := by
  have hm : MeasurableSet flatMixedJunctionDirichlet := by
    unfold flatMixedJunctionDirichlet
    exact (((CavityWall.left.measurableSet_face 2 1).union
      (CavityWall.right.measurableSet_face 2 1)).union
      (CavityWall.top.measurableSet_face 2 1)).union
      ((CavityWall.bottom.measurableSet_face 2 1).inter
        (measurableSet_lt measurable_const
          (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.measurable))
  apply Lp.eq_zero_iff_ae_eq_zero.2
  refine (poissonBoundaryTrace_ae_eq T _ U).trans ?_
  have ht : ((T).traceL 2 ENNReal.ofNat_ne_top U : V → ℝ)
      =ᵐ[(B).σ.restrict flatMixedJunctionDirichlet] flatMixedJunctionField :=
    ae_mono Measure.restrict_le_self
      ((T).traceL_ae_eq 2 ENNReal.ofNat_ne_top U _ hU field_continuous)
  exact ht.trans ((ae_restrict_mem hm).mono fun _ hx ↦ field_zero_essential hx)

private theorem mode_neumann {x : V} (hy : x 1 = 0) (hx : x 0 < 1) :
    fderiv ℝ flatMixedJunctionMode x (e 1) = 0 := by
  have hc : x ≠ c := fun h ↦ by simp [h, EuclideanSpace.single] at hx
  have haz : (z x).arg = Real.pi / 2 := Complex.arg_eq_pi_div_two_iff.mpr
    ⟨(z_re x).trans hy, by rw [z_im]; linarith⟩
  have he : (Complex.log (z x) * (1 / 2 : ℂ) + (Real.pi / 4 : ℝ) * Complex.I).im =
      Real.pi / 2 := by
    simp [Complex.mul_im, Complex.log_im, haz]
    ring
  have hr : (root (z x)).re = 0 := by rw [root, Complex.exp_re, he, Real.cos_pi_div_two, mul_zero]
  have hi : ((z x)⁻¹).re = 0 := by rw [Complex.inv_re, z_re, hy, zero_div]
  rw [mode_first hy.ge hc, coord_e1, one_mul, rootD]
  simp [Complex.mul_im, Complex.mul_re, hr, hi]

private theorem cutoff_neumann {x : V} (hy : x 1 = 0) : fderiv ℝ cutoff x (e 1) = 0 := by
  let p : V →L[ℝ] ℝ := EuclideanSpace.proj 0
  let q : V →L[ℝ] ℝ := EuclideanSpace.proj 1
  have ha := ((p.hasFDerivAt (x := x)).sub_const (1 : ℝ)).pow 2
  have hb := (q.hasFDerivAt (x := x)).pow 2
  have hc := (((ha.add hb).const_mul (16 : ℝ)).const_sub (2 : ℝ))
  have hs : ContDiff ℝ 1 Real.smoothTransition := Real.smoothTransition.contDiff
  have h := (hs.differentiable one_ne_zero _).hasFDerivAt.comp x hc
  change HasFDerivAt cutoff _ x at h
  rw [h.fderiv]
  simp [p, q, hy, EuclideanSpace.single]

/-- On the open Neumann segment the mode is smooth across the flat wall and its
actual classical outward normal derivative vanishes. -/
theorem flatMixedJunctionField_neumann {x : V} (hx : x ∈ flatMixedJunctionNeumann) :
    ContDiffAt ℝ 2 flatMixedJunctionField x ∧
      fderiv ℝ flatMixedJunctionField x ((B).ν x) = 0 := by
  have hy : x 1 = 0 := hx.1.1
  have hc : x ≠ c := fun h ↦ by simpa [h, EuclideanSpace.single] using hx.2
  have hm := (mode_harmonicAt hy.ge hc).1
  refine ⟨cutoff_smooth.contDiffAt.mul hm, ?_⟩
  change fderiv ℝ flatMixedJunctionField x (rectangularCavityNormal 2 1 x) = 0
  rw [rectangularCavityNormal_eq_wall two_pos_real zero_lt_one .bottom hx.1]
  have hn : CavityWall.bottom.normal = -e 1 := by
    simp [CavityWall.normal, planeVector]
  rw [hn, map_neg, neg_eq_zero]
  have hh := (cutoff_smooth.differentiable (by norm_num) x).hasFDerivAt.mul
    (hm.differentiableAt (by norm_num)).hasFDerivAt
  change HasFDerivAt flatMixedJunctionField _ x at hh
  rw [hh.fderiv]
  simp [cutoff_neumann hy, mode_neumann hy hx.2]

/-- On every shorter Neumann-side rectangle, the normal derivative has zero
Sobolev trace on its bottom face. These rectangles exhaust the open Neumann segment. -/
theorem flatMixedJunctionField_neumann_trace {a : ℝ} (ha : 0 < a) (ha' : a < 1) :
    ∃ U : SobolevEuclidean 2 2 2 (rectangularCavity a 1),
      fn U =ᵐ[volume.restrict (rectangularCavity a 1 : Set V)] flatMixedJunctionField ∧
      poissonBoundaryTrace (rectangularCavity_traceFamily ha zero_lt_one)
        (CavityWall.bottom.face a 1)
        (-(partialDeriv ℝ b 2 (rectangularCavity a 1) volume 1 U)) = 0 := by
  let R := rectangularCavity a 1
  let M := rectangularCavityBoundaryData ha zero_lt_one
  let TR := rectangularCavity_traceFamily ha zero_lt_one
  have hR : (R : Set V) ⊆ (D : Set V) := fun _ hx ↦
    ⟨⟨hx.1.1, hx.1.2.trans (ha'.trans (by norm_num))⟩, hx.2⟩
  have hle : closure (R : Set V) ⊆ {x : V | x 0 ≤ a} :=
    closure_minimal (fun _ hx ↦ hx.1.2.le) (isClosed_le
      (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous continuous_const)
  have hCAt (x : V) (hx : x ∈ closure (R : Set V)) :
      ContDiffAt ℝ 2 flatMixedJunctionField x := by
    have hc : x ≠ c := by
      intro h
      have hb : x 0 ≤ a := hle hx
      exact (not_le_of_gt ha') (by simpa [h, EuclideanSpace.single] using hb)
    exact cutoff_smooth.contDiffAt.mul
      (mode_harmonicAt (above_of_closure (closure_mono hR hx)) hc).1
  have hC : ContDiffOn ℝ 2 flatMixedJunctionField (closure (R : Set V)) :=
    fun x hx ↦ (hCAt x hx).contDiffWithinAt
  obtain ⟨U, hU⟩ :=
    ((hC.contDiffOnClosure R.isOpen).memSobolevMultiIndex_of_isBounded_of_le R
      M.isBounded 2 (by decide : (2 : WithTop ℕ∞) ≤ 2)).exists_sobolevMultiIndex
  refine ⟨U, hU, ?_⟩
  let W := partialDeriv ℝ b 2 R volume 1 U
  let f (x : V) := -(fderiv ℝ flatMixedJunctionField x (e 1))
  have hU₁ : fn (poissonH2ToH1 U) =ᵐ[volume.restrict (R : Set V)] flatMixedJunctionField := hU
  have hW : fn (-W) =ᵐ[volume.restrict (R : Set V)] f := by
    have he : fn W = (weakDeriv (poissonH2ToH1 U) (MultiIndexLE.single 1) : V → ℝ) := by
      unfold W
      rw [fn_partialDeriv]
      rfl
    have hW' : fn W =ᵐ[volume.restrict (R : Set V)]
        fun x ↦ fderiv ℝ flatMixedJunctionField x (e 1) := by
      rw [he]
      exact Elliptic.weakDeriv_single_ae_eq_fderiv_of_contDiffOn R
        (fun x hx ↦ ((hCAt x (subset_closure hx)).of_le (by decide)).contDiffWithinAt)
        hU₁ 1
    exact (Lp.coeFn_neg _).trans hW'.neg
  have hCf : ContinuousOn f (closure (R : Set V)) := by
    intro x hx
    exact (((hCAt x hx).continuousAt_fderiv (by decide)).clm_apply
      continuousAt_const).neg.continuousWithinAt
  change poissonBoundaryTrace TR (CavityWall.bottom.face a 1) (-W) = 0
  apply Lp.eq_zero_iff_ae_eq_zero.2
  refine (poissonBoundaryTrace_ae_eq TR _ (-W)).trans ?_
  have htrace : (TR.traceL 2 ENNReal.ofNat_ne_top (-W) : V → ℝ)
      =ᵐ[M.σ.restrict (CavityWall.bottom.face a 1)] f :=
    ae_mono Measure.restrict_le_self (TR.traceL_ae_eq 2 ENNReal.ofNat_ne_top (-W) f hW hCf)
  refine htrace.trans ?_
  filter_upwards [ae_restrict_mem (CavityWall.bottom.measurableSet_face a 1)] with x hx
  have hN : x ∈ flatMixedJunctionNeumann :=
    ⟨⟨hx.1, ⟨hx.2.1, hx.2.2.trans (ha'.trans (by norm_num))⟩⟩, hx.2.2.trans ha'⟩
  have hn := (flatMixedJunctionField_neumann hN).2
  change fderiv ℝ flatMixedJunctionField x (rectangularCavityNormal 2 1 x) = 0 at hn
  rw [rectangularCavityNormal_eq_wall two_pos_real zero_lt_one .bottom hN.1] at hn
  simpa [f, CavityWall.normal, planeVector] using hn

/-- The body load is the negative physical Laplacian, with zero value at the
junction where only the energy regularity of the field is asserted. -/
def flatMixedJunctionForce (x : V) : ℝ :=
  if x = c then 0 else -Δ flatMixedJunctionField x

private theorem force_continuous : ContinuousOn flatMixedJunctionForce (closure (D : Set V)) := by
  intro x hx
  by_cases hc : x = c
  · subst x
    have hconst : ContinuousWithinAt (fun _ : V ↦ (0 : ℝ)) (closure (D : Set V)) c :=
      continuousWithinAt_const
    refine hconst.congr_of_eventuallyEq ?_ (by simp [flatMixedJunctionForce])
    filter_upwards [nhdsWithin_le_nhds (isOpen_ball.mem_nhds
      (mem_ball_self (by norm_num : (0 : ℝ) < 1 / 4))), self_mem_nhdsWithin] with y hy hclosure
    by_cases h : y = c
    · simp [flatMixedJunctionForce, h]
    · have hz := (mode_harmonicAt (above_of_closure hclosure) h).2.eq_of_nhds
      rw [flatMixedJunctionForce, ite_eq_right h,
        (laplacian_congr_nhds (field_agrees hy)).eq_of_nhds,
        show Δ flatMixedJunctionMode y = 0 from hz, neg_zero]
  · have hC : ContDiffAt ℝ 2 flatMixedJunctionField x :=
      cutoff_smooth.contDiffAt.mul (mode_harmonicAt (above_of_closure hx) hc).1
    have hL : ContinuousAt (Δ flatMixedJunctionField) x := by
      rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _
        (EuclideanSpace.basisFun (Fin 2) ℝ)]
      simp only [Fin.sum_univ_two]
      have hF := hC.continuousAt_iteratedFDeriv (by decide : (2 : WithTop ℕ∞) ≤ 2)
      exact ((continuous_eval_const _).continuousAt.comp hF).add
        ((continuous_eval_const _).continuousAt.comp hF)
    refine hL.neg.continuousWithinAt.congr_of_eventuallyEq ?_
      (by simp [flatMixedJunctionForce, hc])
    filter_upwards [nhdsWithin_le_nhds (isOpen_ne.mem_nhds hc)] with y hy
    simp [flatMixedJunctionForce, hy]

/-- The physical body forcing from localization is square integrable. -/
theorem flatMixedJunctionForce_memL2 : MemLp flatMixedJunctionForce 2 volD := by
  let : IsFiniteMeasure volD := (B).isFiniteMeasure_volume_restrict
  exact (force_continuous.memLp_top_restrict_of_isBounded (B).isBounded
    (D).isOpen.measurableSet).mono_exponent le_top

/-- The body force satisfies the interior equation for compactly supported
physical test functions. -/
theorem flatMixedJunctionForce_weak_interior (U Vt : SobolevEuclidean 2 1 2 D)
    (hU : fn U =ᵐ[volD] flatMixedJunctionField) {φ : 𝓓(D, ℝ)} (hV : fn Vt =ᵐ[volD] φ) :
    Elliptic.dirichletForm D U Vt = ∫ x in (D : Set V), flatMixedJunctionForce x * φ x := by
  rw [Elliptic.dirichletForm_eq_integral_neg_laplacian_mul D field_C2 hU hV]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (D).isOpen.measurableSet] with x hx
  simp [flatMixedJunctionForce, center_not_mem hx]

/-- A single physical $H^1$ field has homogeneous essential trace, zero
classical outward derivative on the natural segment, and a physical $L^2$
Poisson load, but admits no $H^2$ representative. The equation here is tested
against compactly supported interior test functions. -/
theorem flatMixedJunctionH2Obstruction :
    ∃ U : SobolevEuclidean 2 1 2 D,
      fn U =ᵐ[volD] flatMixedJunctionField ∧
      poissonBoundaryTrace T flatMixedJunctionDirichlet U = 0 ∧
      (∀ x ∈ flatMixedJunctionNeumann, fderiv ℝ flatMixedJunctionField x ((B).ν x) = 0) ∧
      MemLp flatMixedJunctionForce 2 volD ∧
      (∀ (Vt : SobolevEuclidean 2 1 2 D) (φ : 𝓓(D, ℝ)), fn Vt =ᵐ[volD] φ →
        Elliptic.dirichletForm D U Vt = ∫ x in (D : Set V), flatMixedJunctionForce x * φ x) ∧
      ¬ ∃ W : SobolevEuclidean 2 2 2 D, fn W =ᵐ[volD] fn U := by
  obtain ⟨U, hU⟩ := flatMixedJunctionField_memH1.exists_sobolevMultiIndex
  refine ⟨U, hU, flatMixedJunctionField_dirichlet_trace U hU,
    fun _ hx ↦ (flatMixedJunctionField_neumann hx).2, flatMixedJunctionForce_memL2,
    fun Vt _ hV ↦ flatMixedJunctionForce_weak_interior U Vt hU hV, ?_⟩
  rintro ⟨W, hW⟩
  exact flatMixedJunctionField_not_memH2 ((memSobolevMultiIndex W).congr_ae (hW.trans hU))

end

end ElmanSilvesterWathen.Chapter07
