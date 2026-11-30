/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Numlib.Analysis.Calculus.MultivariateTaylor.Coord
import Numlib.Analysis.Sobolev.Embedding.EmbeddingDomain
import Numlib.Analysis.Sobolev.WeakDeriv.RemovableSingularity
import NumlibSurface.ElmanSilvesterWathen.Chapter01.Section01

/-!
# Elman, Silvester and Wathen, Chapter 1: Sobolev regularity of the L-shaped corner profile

This module accompanies Chapter 1 of [elman2014finite]. The corner datum evaluated at physical
points in the L-shaped domain. The complex argument converts the usual counterclockwise polar angle
to the book's clockwise angle measured from the top ray.
-/

open Filter InnerProductSpace MeasureTheory Metric Set TopologicalSpace
open scoped Laplacian Topology

namespace ElmanSilvesterWathen.Chapter01

noncomputable section

local notation "V" => FlowSpace 2

private def cornerComplexCoordinates : V ≃ₗᵢ[ℝ] ℂ :=
  Complex.orthonormalBasisOneI.repr.symm

/-- The corner datum evaluated at physical points in the L-shaped domain.
The complex argument converts the usual counterclockwise polar angle to the
book's clockwise angle measured from the top ray. -/
def cornerPhysicalProfile (x : V) : ℝ :=
  cornerProfile ‖x‖ (Real.pi / 2 - (cornerComplexCoordinates x).arg)

private def cornerHolomorphic (z : ℂ) : ℂ :=
  -Complex.exp (Complex.log z * (2 / 3 : ℂ) - (2 * (Real.pi : ℂ) / 3) * Complex.I)

private theorem cornerPhysicalProfile_eq {x : V} (hx : x ≠ 0) :
    cornerPhysicalProfile x = (cornerHolomorphic (cornerComplexCoordinates x)).im := by
  have hxnorm : 0 < ‖x‖ := norm_pos_iff.mpr hx
  let z := cornerComplexCoordinates x
  have hz : ‖z‖ = ‖x‖ := cornerComplexCoordinates.norm_map x
  have hre :
      (Complex.log z * (2 / 3 : ℂ) - (2 * (Real.pi : ℂ) / 3) * Complex.I).re =
      Real.log ‖x‖ * (2 / 3) := by
    simp [Complex.mul_re, Complex.sub_re, Complex.log_re, hz]
  have him :
      (Complex.log z * (2 / 3 : ℂ) - (2 * (Real.pi : ℂ) / 3) * Complex.I).im =
      -((2 * (Real.pi / 2 - z.arg) + Real.pi) / 3) := by
    simp [Complex.mul_im, Complex.sub_im, Complex.log_im]
    ring
  change cornerProfile ‖x‖ (Real.pi / 2 - z.arg) = (cornerHolomorphic z).im
  rw [cornerHolomorphic, Complex.neg_im, Complex.exp_im, hre, him]
  rw [cornerProfile, Real.sin_neg, mul_neg, neg_neg, Real.rpow_def_of_pos hxnorm]

private theorem cornerComplex_in_slitPlane {x : V} (hx : x ∈ lShapedDomain) :
    cornerComplexCoordinates x ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  simp only [cornerComplexCoordinates, Complex.orthonormalBasisOneI_repr_symm_apply,
    Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re,
    Complex.mul_im, Complex.I_re, Complex.I_im, mul_one, mul_zero, zero_add,
    add_zero, sub_zero]
  exact or_iff_not_imp_left.mpr fun hx₀ hx₁ => hx.2 ⟨le_of_not_gt hx₀, hx₁.le⟩

/-- **Example 1.1.4** of [elman2014finite]. The physical corner profile is
harmonic throughout the open L-shaped domain. The principal complex branch
avoids the removed lower-left sector. -/
theorem cornerPhysicalProfile_harmonic :
    HarmonicOnNhd cornerPhysicalProfile lShapedDomain := by
  intro x hx
  have hz := cornerComplex_in_slitPlane hx
  have ha : AnalyticAt ℂ cornerHolomorphic (cornerComplexCoordinates x) := by
    unfold cornerHolomorphic
    exact (((analyticAt_clog hz).mul analyticAt_const).sub analyticAt_const).cexp.neg
  have hh := ha.harmonicAt_im
  let F : V → ℝ := (fun z => (cornerHolomorphic z).im) ∘ cornerComplexCoordinates
  have hF : HarmonicAt F x := by
    refine ⟨hh.1.comp x (cornerComplexCoordinates.contDiff.contDiffAt), ?_⟩
    have hcont : ContinuousAt cornerComplexCoordinates x :=
      cornerComplexCoordinates.continuous.continuousAt
    filter_upwards [hcont.eventually hh.2] with y hy
    rw [cornerComplexCoordinates.laplacian_comp_right]
    exact hy
  have hEq : cornerPhysicalProfile =ᶠ[𝓝 x] F := by
    filter_upwards [isOpen_lShapedDomain.mem_nhds hx] with y hy
    have hy₀ : y ≠ 0 := fun h => hy.2 (by rw [h]; simp)
    exact cornerPhysicalProfile_eq hy₀
  exact (harmonicAt_congr_nhds hEq).mpr hF

/-- The corner profile has zero values on both rays bordering the removed
quadrant, including the reentrant vertex. -/
theorem cornerPhysicalProfile_zero_on_rays (x : V)
    (hx : (x 0 ≤ 0 ∧ x 1 = 0) ∨ (x 0 = 0 ∧ x 1 ≤ 0)) :
    cornerPhysicalProfile x = 0 := by
  have hre : (cornerComplexCoordinates x).re = x 0 := by
    simp [cornerComplexCoordinates, Complex.orthonormalBasisOneI_repr_symm_apply, Complex.mul_re]
  have him : (cornerComplexCoordinates x).im = x 1 := by
    simp [cornerComplexCoordinates, Complex.orthonormalBasisOneI_repr_symm_apply, Complex.mul_im]
  by_cases hzero : x = 0
  · subst x
    simp [cornerPhysicalProfile, cornerProfile, Real.zero_rpow (by norm_num : (2 / 3 : ℝ) ≠ 0)]
  have hh : ¬(x 0 = 0 ∧ x 1 = 0) := by
    rintro ⟨h₀, h₁⟩
    apply hzero
    apply PiLp.ext
    exact Fin.forall_fin_two.mpr ⟨h₀, h₁⟩
  rcases hx with ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩
  · have ht : (cornerComplexCoordinates x).arg = Real.pi :=
      Complex.arg_eq_pi_iff.mpr
        ⟨hre.symm ▸ lt_of_le_of_ne h₀ (fun he => hh ⟨he, h₁⟩), him.trans h₁⟩
    rw [cornerPhysicalProfile, ht, cornerProfile]
    rw [show (2 * (Real.pi / 2 - Real.pi) + Real.pi) / 3 = 0 by ring, Real.sin_zero, mul_zero]
  · have ht : (cornerComplexCoordinates x).arg = -(Real.pi / 2) :=
      Complex.arg_eq_neg_pi_div_two_iff.mpr
        ⟨hre.trans h₀, him.symm ▸ lt_of_le_of_ne h₁ (fun he => hh ⟨h₀, he⟩)⟩
    rw [cornerPhysicalProfile, ht, cornerProfile]
    rw [show (2 * (Real.pi / 2 - -(Real.pi / 2)) + Real.pi) / 3 = Real.pi by ring,
      Real.sin_pi, mul_zero]


/-- The radial derivative has the singular power $r^{-1/3}$. -/
theorem cornerProfile_radial_deriv {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    deriv (fun s => cornerProfile s θ) r =
      (2 / 3) * r ^ (-(1 / 3) : ℝ) * Real.sin ((2 * θ + Real.pi) / 3) := by
  have h := (Real.hasDerivAt_rpow_const (x := r) (p := (2 / 3 : ℝ)) (Or.inl hr.ne')).mul_const
    (Real.sin ((2 * θ + Real.pi) / 3))
  rw [show (2 / 3 : ℝ) - 1 = -(1 / 3) by norm_num] at h
  exact h.deriv

/-- Along the top ray in the fluid, the radial derivative diverges as
the point approaches the reentrant vertex. -/
theorem cornerProfile_radial_deriv_tendsto :
    Tendsto (fun r => deriv (fun s => cornerProfile s 0) r) (𝓝[>] (0 : ℝ)) atTop := by
  have hc : 0 < (2 / 3 : ℝ) * Real.sin (Real.pi / 3) := by
    rw [Real.sin_pi_div_three]
    positivity
  have h :=
    (tendsto_rpow_neg_nhdsGT_zero (show (-(1 / 3) : ℝ) < 0 by norm_num)).const_mul_atTop hc
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  change 0 < r at hr
  rw [cornerProfile_radial_deriv hr]
  simp
  ring


/-- The open L-shaped domain of the corner example. -/
def cornerOpens : Opens V := ⟨lShapedDomain, isOpen_lShapedDomain⟩

/-- The physical L-shaped domain is contained in the radius-two origin ball. -/
theorem lShapedDomain_subset_ball_two : lShapedDomain ⊆ Metric.ball (0 : V) 2 := by
  intro x hx
  have h : x 0 ∈ Ioo (-1 : ℝ) 1 ∧ x 1 ∈ Ioo (-1 : ℝ) 1 := hx.1
  have hzero := abs_lt.mpr h.1
  have hone := abs_lt.mpr h.2
  apply mem_ball_zero_iff.mpr
  have hn := EuclideanSpace.norm_sq_eq x
  simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] at hn
  have hs₀ : x 0 ^ 2 < 1 := by nlinarith [h.1.1, h.1.2]
  have hs₁ : x 1 ^ 2 < 1 := by nlinarith [h.2.1, h.2.2]
  nlinarith [norm_nonneg x]

private theorem cornerHolomorphic_hasDerivAt {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    HasDerivAt cornerHolomorphic (cornerHolomorphic z * (z⁻¹ * (2 / 3 : ℂ))) z := by
  have h := ((Complex.hasDerivAt_log hz).mul_const (2 / 3 : ℂ)).sub_const
    ((2 * (Real.pi : ℂ) / 3) * Complex.I)
  convert h.cexp.const_mul (-1 : ℂ) using 1
  · funext y
    simp [cornerHolomorphic]
  · simp [cornerHolomorphic, neg_mul]

private theorem cornerHolomorphic_norm {z : ℂ} (hz : z ≠ 0) :
    ‖cornerHolomorphic z‖ = ‖z‖ ^ (2 / 3 : ℝ) := by
  rw [cornerHolomorphic, norm_neg, Complex.norm_exp]
  simp [Complex.mul_re, Complex.sub_re, Complex.log_re, Real.rpow_def_of_pos (norm_pos_iff.mpr hz)]

private theorem cornerPhysicalProfile_fderiv_apply {x : V} (hx : x ∈ lShapedDomain) (v : V) :
    fderiv ℝ cornerPhysicalProfile x v =
      (cornerComplexCoordinates v *
        (cornerHolomorphic (cornerComplexCoordinates x) *
          ((cornerComplexCoordinates x)⁻¹ * (2 / 3 : ℂ)))).im := by
  let e := cornerComplexCoordinates
  let z := e x
  have hz : z ∈ Complex.slitPlane := cornerComplex_in_slitPlane hx
  have fder := (((Complex.imCLM).hasFDerivAt.comp z
    ((cornerHolomorphic_hasDerivAt hz).hasFDerivAt.restrictScalars ℝ)).comp x
      e.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt)
  have he : cornerPhysicalProfile =ᶠ[𝓝 x] fun y => (cornerHolomorphic (e y)).im := by
    filter_upwards [isOpen_lShapedDomain.mem_nhds hx] with y hy
    have hy₀ : y ≠ 0 := fun h => hy.2 (by rw [h]; simp)
    exact cornerPhysicalProfile_eq hy₀
  have hd := he.fderiv_eq (𝕜 := ℝ)
  rw [hd]
  change fderiv ℝ ((Complex.imCLM ∘ cornerHolomorphic) ∘
    e.toContinuousLinearEquiv.toContinuousLinearMap) x v = _
  rw [fder.fderiv]
  rfl

private theorem cornerPhysicalProfile_partial_bound {x : V} (hx : x ∈ lShapedDomain)
    (j : Fin 2) :
    |fderiv ℝ cornerPhysicalProfile x (EuclideanSpace.single j 1)| ≤
      (2 / 3) * ‖x‖ ^ (-(1 / 3) : ℝ) := by
  let e := cornerComplexCoordinates
  let z := e x
  have hz : z ∈ Complex.slitPlane := cornerComplex_in_slitPlane hx
  have hn : z ≠ 0 := (Complex.mem_slitPlane_iff_arg.mp hz).2
  have hx₀ : 0 < ‖z‖ := norm_pos_iff.mpr hn
  rw [cornerPhysicalProfile_fderiv_apply hx]
  calc
    _ ≤ ‖e (EuclideanSpace.single j 1) *
        (cornerHolomorphic z * (z⁻¹ * (2 / 3 : ℂ)))‖ := Complex.abs_im_le_norm _
    _ = (2 / 3) * ‖x‖ ^ (-(1 / 3) : ℝ) := by
      rw [norm_mul, e.norm_map, PiLp.norm_single, norm_one, one_mul, norm_mul, norm_mul, norm_inv,
        cornerHolomorphic_norm hn]
      have hpow : ‖z‖ ^ (2 / 3 : ℝ) * ‖z‖⁻¹ = ‖z‖ ^ (-(1 / 3) : ℝ) := by
        rw [show (-(1 / 3) : ℝ) = (2 / 3) - 1 by ring, Real.rpow_sub hx₀, Real.rpow_one]
        exact (div_eq_mul_inv _ _).symm
      rw [← mul_assoc, hpow]
      norm_num [norm_div, z, e]
      ring

/-- The reentrant-corner solution belongs to $H^1$ on the physical
L-shaped domain. The two weak first derivatives are locally classical and
their singular weight $r^{-1/3}$ is square integrable. -/
theorem cornerPhysicalProfile_memH1 :
    MemSobolevMultiIndex (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis cornerPhysicalProfile
      1 2 cornerOpens volume := by
  have hC : ContDiffOn ℝ 2 cornerPhysicalProfile lShapedDomain :=
    fun x hx => (cornerPhysicalProfile_harmonic x hx).1.contDiffWithinAt
  have h₁ : ContDiffOn ℝ 1 cornerPhysicalProfile (cornerOpens : Set V) := hC.of_le (by decide)
  have hμ : volume.restrict (cornerOpens : Set V) ≤ volume.restrict (Metric.ball (0 : V) 2) :=
    Measure.restrict_mono lShapedDomain_subset_ball_two le_rfl
  have hLp (s : ℝ) (hs : -(2 : ℝ) < s * 2) :
      MemLp (fun x : V => ‖x‖ ^ s) 2 (volume.restrict (cornerOpens : Set V)) :=
    (memLp_norm_rpow_ball (N := 2) (by decide) hs 2).mono_measure hμ
  have hm := cornerOpens.isOpen.measurableSet
  have hu : MemLp cornerPhysicalProfile 2 (volume.restrict (cornerOpens : Set V)) := by
    apply (hLp (2 / 3) (by norm_num)).mono' (h₁.continuousOn.aestronglyMeasurable hm)
    filter_upwards [ae_restrict_mem hm] with x hx
    rw [Real.norm_eq_abs, cornerPhysicalProfile, cornerProfile, abs_mul,
      abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact mul_le_of_le_one_right (Real.rpow_nonneg (norm_nonneg _) _) (Real.abs_sin_le_one _)
  have hd (j : Fin 2) :
      MemLp (fun x => fderiv ℝ cornerPhysicalProfile x (EuclideanSpace.single j 1))
        2 (volume.restrict (cornerOpens : Set V)) := by
    refine ((hLp (-(1 / 3)) (by norm_num)).const_mul (2 / 3 : ℝ)).mono' ?_ ?_
    · exact ((h₁.continuousOn_fderiv_of_isOpen cornerOpens.isOpen (by decide)).clm_apply
        continuousOn_const).aestronglyMeasurable hm
    · filter_upwards [ae_restrict_mem hm] with x hx
      exact cornerPhysicalProfile_partial_bound hx j
  exact SobolevEuclidean.memSobolevMultiIndex_one_of_forall hu hd
    (fun j => h₁.hasWeakIteratedLineDerivOn_single cornerOpens j)


private theorem corner_weight_not_integrable :
    ¬ IntegrableOn (fun x : V => ‖x‖ ^ (-(8 / 3) : ℝ)) lShapedDomain := by
  intro h
  let I := ∫ x in lShapedDomain, ‖x‖ ^ (-(8 / 3) : ℝ)
  have hlo (δ : ℝ) (hδ : 0 < δ) (hδ₁ : δ ≤ 1) :
      (Real.pi / 16) * δ ^ (-(2 / 3) : ℝ) ≤ I := by
    let e : V := EuclideanSpace.single 0 1
    let z : V := (δ / 2) • e
    let U := Metric.ball z (δ / 4)
    let _ : IsFiniteMeasure (volume.restrict U) :=
      isFiniteMeasure_restrict.2 (show volume U < ⊤ from measure_ball_lt_top).ne
    have hz : ‖z‖ = δ / 2 := by
      simp [z, e, norm_smul, PiLp.norm_single, abs_of_nonneg hδ.le]
    have hze : z 0 = δ / 2 := by simp [z, e, PiLp.smul_apply]
    have hgeo (x : V) (hx : x ∈ U) : x ∈ lShapedDomain ∧ 0 < ‖x‖ ∧ ‖x‖ < δ := by
      have hd : ‖x - z‖ < δ / 4 := by simpa only [U, mem_ball, dist_eq_norm] using hx
      have hnorm : ‖x‖ < δ := by
        have htri : ‖x‖ ≤ ‖x - z‖ + ‖z‖ := by
          simpa only [sub_add_cancel] using norm_add_le (x - z) z
        linarith [htri, hz]
      have hx₀ : 0 < x 0 := by
        have hc := (PiLp.norm_apply_le (x - z) 0).trans_lt hd
        change |x 0 - z 0| < δ / 4 at hc
        rw [hze] at hc
        linarith [(abs_lt.mp hc).1]
      have hin (j : Fin 2) : x j ∈ Ioo (-1 : ℝ) 1 :=
        abs_lt.mp <| lt_of_le_of_lt (PiLp.norm_apply_le x j) (hnorm.trans_le hδ₁)
      refine ⟨⟨⟨hin 0, hin 1⟩, fun hh => (not_le_of_gt hx₀) hh.1⟩, ?_, hnorm⟩
      exact norm_pos_iff.mpr fun hzero => by simp [hzero] at hx₀
    have hsub : U ⊆ lShapedDomain := fun x hx => (hgeo x hx).1
    have hint : IntegrableOn (fun x : V => ‖x‖ ^ (-(8 / 3) : ℝ)) U := h.mono_set hsub
    have hconst : (∫ _x in U, δ ^ (-(8 / 3) : ℝ)) =
        (Real.pi / 16) * δ ^ (-(2 / 3) : ℝ) := by
      rw [setIntegral_const]
      have hv : volume.real U = (δ / 4) ^ 2 * Real.pi := by
        simp [U, Measure.real, EuclideanSpace.volume_ball_fin_two, ENNReal.toReal_mul,
          ENNReal.toReal_ofReal (by positivity : 0 ≤ δ / 4),
          ENNReal.toReal_ofReal Real.pi_pos.le]
      rw [hv, smul_eq_mul, show (δ / 4) ^ 2 * Real.pi = (Real.pi / 16) * δ ^ 2 by ring,
        mul_assoc, ← Real.rpow_natCast, ← Real.rpow_add hδ]
      congr 1
      norm_num
    calc
      _ = ∫ _x in U, δ ^ (-(8 / 3) : ℝ) := hconst.symm
      _ ≤ ∫ x in U, ‖x‖ ^ (-(8 / 3) : ℝ) := by
        apply integral_mono_ae (integrable_const _) hint
        filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with x hx
        have hx' := hgeo x hx
        exact Real.rpow_le_rpow_of_nonpos hx'.2.1 hx'.2.2.le (by norm_num)
      _ ≤ I := setIntegral_mono_set h
        (Eventually.of_forall fun x => Real.rpow_nonneg (norm_nonneg x) _)
        (Eventually.of_forall hsub)
  have ht := (tendsto_rpow_neg_nhdsGT_zero
    (show (-(2 / 3) : ℝ) < 0 by norm_num)).const_mul_atTop
      (show 0 < Real.pi / 16 by positivity)
  have hlarge := (tendsto_atTop.1 ht (I + 1))
  have hδ₁ : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ ≤ 1 :=
    (eventually_le_nhds (by norm_num : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds
  have hfalse : ∀ᶠ _ : ℝ in 𝓝[>] (0 : ℝ), False := by
    filter_upwards [hlarge, hδ₁, self_mem_nhdsWithin] with δ hδlarge hδsmall hδ
    have hδ₀ : 0 < δ := hδ
    linarith only [hδlarge, hlo δ hδ₀ hδsmall]
  obtain ⟨_, hf⟩ := hfalse.exists
  exact hf


private def cornerComplexD1 (z : ℂ) : ℂ := cornerHolomorphic z * (z⁻¹ * (2 / 3 : ℂ))

private def cornerComplexD2 (z : ℂ) : ℂ := cornerHolomorphic z * (-(2 / 9 : ℂ)) * (z ^ 2)⁻¹

private theorem cornerComplexD1_hasDerivAt {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    HasDerivAt cornerComplexD1 (cornerComplexD2 z) z := by
  have hn := (Complex.mem_slitPlane_iff_arg.mp hz).2
  have hinv := (hasDerivAt_inv hn).mul_const (2 / 3 : ℂ)
  have hm := (cornerHolomorphic_hasDerivAt hz).mul hinv
  convert hm using 1
  · rfl
  · unfold cornerComplexD2
    field_simp [hn]
    ring

private theorem norm_cornerComplexD2 {z : ℂ} (hz : z ≠ 0) :
    ‖cornerComplexD2 z‖ = (2 / 9) * ‖z‖ ^ (-(4 / 3) : ℝ) := by
  unfold cornerComplexD2
  rw [norm_mul, norm_mul, norm_inv, norm_pow, norm_neg, cornerHolomorphic_norm hz]
  have hc : ‖(2 / 9 : ℂ)‖ = (2 / 9 : ℝ) := by norm_num [norm_div]
  rw [hc]
  have hpow : ‖z‖ ^ (2 / 3 : ℝ) * (‖z‖ ^ 2)⁻¹ = ‖z‖ ^ (-(4 / 3) : ℝ) := by
    rw [show (-(4 / 3) : ℝ) = (2 / 3) - 2 by ring,
      Real.rpow_sub (norm_pos_iff.mpr hz), Real.rpow_two]
    exact (div_eq_mul_inv _ _).symm
  rw [mul_comm (‖z‖ ^ (2 / 3 : ℝ)), mul_assoc, hpow]

private theorem cornerComplexCoordinates_basis_zero :
    cornerComplexCoordinates (EuclideanSpace.single 0 1) = 1 := by
  apply Complex.ext <;>
    simp [cornerComplexCoordinates]

private theorem cornerComplexCoordinates_basis_one :
    cornerComplexCoordinates (EuclideanSpace.single 1 1) = Complex.I := by
  apply Complex.ext <;>
    simp [cornerComplexCoordinates]

private def cornerPartialX (x : V) : ℝ :=
  fderiv ℝ cornerPhysicalProfile x (EuclideanSpace.single 0 1)

private theorem cornerPartialX_eq {x : V} (hx : x ∈ lShapedDomain) :
    cornerPartialX x = (cornerComplexD1 (cornerComplexCoordinates x)).im := by
  rw [cornerPartialX, cornerPhysicalProfile_fderiv_apply hx, cornerComplexCoordinates_basis_zero,
    one_mul]
  rfl

private theorem cornerPartialX_fderiv_eq {x : V} (hx : x ∈ lShapedDomain) (v : V) :
    fderiv ℝ cornerPartialX x v =
      (cornerComplexCoordinates v * cornerComplexD2 (cornerComplexCoordinates x)).im := by
  let e := cornerComplexCoordinates
  let z := e x
  have hz : z ∈ Complex.slitPlane := cornerComplex_in_slitPlane hx
  have hF := (Complex.imCLM.hasFDerivAt.comp z
    ((cornerComplexD1_hasDerivAt hz).hasFDerivAt.restrictScalars ℝ)).comp x
      e.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt
  have he : cornerPartialX =ᶠ[𝓝 x] ((Complex.imCLM ∘ cornerComplexD1) ∘
      e.toContinuousLinearEquiv.toContinuousLinearMap) := by
    filter_upwards [isOpen_lShapedDomain.mem_nhds hx] with y hy
    exact cornerPartialX_eq hy
  rw [he.fderiv_eq (𝕜 := ℝ), hF.fderiv]
  rfl

/-- The corner profile is bounded by its radial power on the whole plane. -/
theorem abs_cornerPhysicalProfile_le (x : V) :
    |cornerPhysicalProfile x| ≤ ‖x‖ ^ (2 / 3 : ℝ) := by
  simp only [cornerPhysicalProfile, cornerProfile, abs_mul,
    abs_of_nonneg (Real.rpow_nonneg (norm_nonneg x) _)]
  exact mul_le_of_le_one_right (Real.rpow_nonneg (norm_nonneg x) _) (Real.abs_sin_le_one _)

/-- The gradient of the physical corner profile has the classical radial singularity. -/
theorem norm_fderiv_cornerPhysicalProfile_le {x : V} (hx : x ∈ lShapedDomain) :
    ‖fderiv ℝ cornerPhysicalProfile x‖ ≤ (2 / 3) * ‖x‖ ^ (-(1 / 3) : ℝ) := by
  let e := cornerComplexCoordinates
  let z := e x
  have hz : z ∈ Complex.slitPlane := cornerComplex_in_slitPlane hx
  have hn : z ≠ 0 := (Complex.mem_slitPlane_iff_arg.mp hz).2
  have hp : 0 < ‖z‖ := norm_pos_iff.mpr hn
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  rw [cornerPhysicalProfile_fderiv_apply hx, Real.norm_eq_abs]
  refine (Complex.abs_im_le_norm _).trans_eq ?_
  change ‖e v * (cornerHolomorphic z * (z⁻¹ * (2 / 3 : ℂ)))‖ = _
  rw [norm_mul, e.norm_map, norm_mul, norm_mul, norm_inv, cornerHolomorphic_norm hn]
  have hpow : ‖z‖ ^ (2 / 3 : ℝ) * ‖z‖⁻¹ = ‖z‖ ^ (-(1 / 3) : ℝ) := by
    rw [show (-(1 / 3) : ℝ) = (2 / 3) - 1 by ring, Real.rpow_sub hp, Real.rpow_one]
    exact (div_eq_mul_inv _ _).symm
  rw [← mul_assoc (‖z‖ ^ (2 / 3 : ℝ)), hpow]
  norm_num [norm_div, z, e]
  ring

private theorem cornerDirectionalDeriv_fderiv_apply {x : V} (hx : x ∈ lShapedDomain)
    (u v : V) :
    fderiv ℝ (fun y => fderiv ℝ cornerPhysicalProfile y u) x v =
      (cornerComplexCoordinates u *
        (cornerComplexCoordinates v * cornerComplexD2 (cornerComplexCoordinates x))).im := by
  let e := cornerComplexCoordinates
  let z := e x
  have hz : z ∈ Complex.slitPlane := cornerComplex_in_slitPlane hx
  have hF := (Complex.imCLM.hasFDerivAt.comp z
    (((cornerComplexD1_hasDerivAt hz).const_mul (e u)).hasFDerivAt.restrictScalars ℝ)).comp x
      e.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt
  have he : (fun y => fderiv ℝ cornerPhysicalProfile y u) =ᶠ[𝓝 x]
      ((Complex.imCLM ∘ fun z => e u * cornerComplexD1 z) ∘
        e.toContinuousLinearEquiv.toContinuousLinearMap) := by
    filter_upwards [isOpen_lShapedDomain.mem_nhds hx] with y hy
    exact cornerPhysicalProfile_fderiv_apply hy u
  rw [he.fderiv_eq (𝕜 := ℝ), hF.fderiv]
  change (e v * (e u * cornerComplexD2 z)).im = _
  congr 1
  ring

/-- The Hessian of the physical corner profile has operator norm at most
$2r^{-4/3}/9$ on the open L-shaped domain. -/
theorem norm_iteratedFDeriv_two_cornerPhysicalProfile_le {x : V} (hx : x ∈ lShapedDomain) :
    ‖iteratedFDeriv ℝ 2 cornerPhysicalProfile x‖ ≤
      (2 / 9) * ‖x‖ ^ (-(4 / 3) : ℝ) := by
  let E := cornerComplexCoordinates
  have hD : DifferentiableAt ℝ (fderiv ℝ cornerPhysicalProfile) x :=
    ((cornerPhysicalProfile_harmonic x hx).1.fderiv_right (m := 1) (by decide))
      |>.differentiableAt one_ne_zero
  apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
  intro z
  have hC := congrArg (fun A : V →L[ℝ] ℝ => A (z 0))
    (fderiv_clm_apply hD (differentiableAt_const (c := z 1) (x := x)))
  rw [iteratedFDeriv_two_apply]
  have hh : fderiv ℝ (fun y => fderiv ℝ cornerPhysicalProfile y (z 1)) x (z 0) =
      fderiv ℝ (fderiv ℝ cornerPhysicalProfile) x (z 0) (z 1) := by
    have hzero : fderiv ℝ (fun _ : V => z 1) x = 0 := by simp
    simpa only [hzero, ContinuousLinearMap.comp_zero, zero_add,
      ContinuousLinearMap.flip_apply] using hC
  rw [← hh, cornerDirectionalDeriv_fderiv_apply hx, Real.norm_eq_abs]
  have hn := (Complex.mem_slitPlane_iff_arg.mp (cornerComplex_in_slitPlane hx)).2
  refine (Complex.abs_im_le_norm _).trans_eq ?_
  change ‖E (z 1) * (E (z 0) * cornerComplexD2 (E x))‖ = _
  rw [norm_mul, norm_mul, norm_cornerComplexD2 hn, E.norm_map, E.norm_map, E.norm_map,
    Fin.prod_univ_two]
  ring

private theorem cornerClosure_subset_nonnegative_halfPlanes :
    closure lShapedDomain ⊆ {x : V | 0 ≤ x 0 ∨ 0 ≤ x 1} := by
  apply closure_minimal _ ((isClosed_le continuous_const (EuclideanSpace.proj 0).continuous).union
    (isClosed_le continuous_const (EuclideanSpace.proj 1).continuous))
  intro x hx
  change 0 ≤ x 0 ∨ 0 ≤ x 1
  by_contra! h
  exact hx.2 ⟨h.1.le, h.2.le⟩

/-- The corner profile vanishes on the part of the actual boundary with radius
less than one. These boundary points lie on the two sides of the reentrant corner. -/
theorem cornerPhysicalProfile_zero_on_frontier_of_norm_lt_one {x : V}
    (hx : x ∈ frontier lShapedDomain) (hr : ‖x‖ < 1) : cornerPhysicalProfile x = 0 := by
  rw [isOpen_lShapedDomain.frontier_eq] at hx
  have hn : x ∈ squareDomain := by
    change x 0 ∈ Ioo (-1 : ℝ) 1 ∧ x 1 ∈ Ioo (-1 : ℝ) 1
    exact ⟨abs_lt.mp ((EuclideanSpace.abs_apply_le_norm x 0).trans_lt hr),
      abs_lt.mp ((EuclideanSpace.abs_apply_le_norm x 1).trans_lt hr)⟩
  have hQuadrant : x 0 ≤ 0 ∧ x 1 ≤ 0 := by
    by_contra hnQ
    exact hx.2 ⟨hn, hnQ⟩
  rcases cornerClosure_subset_nonnegative_halfPlanes hx.1 with h | h
  · exact cornerPhysicalProfile_zero_on_rays x (Or.inr ⟨le_antisymm hQuadrant.1 h, hQuadrant.2⟩)
  · exact cornerPhysicalProfile_zero_on_rays x (Or.inl ⟨hQuadrant.1, le_antisymm hQuadrant.2 h⟩)

/-- The physical profile has a continuous representative on the entire
closed L-shape, including the two rays and the reentrant vertex. -/
theorem continuousOn_cornerPhysicalProfile :
    ContinuousOn cornerPhysicalProfile (closure lShapedDomain) := by
  intro x hx
  by_cases hzero : x = 0
  · subst x
    apply ContinuousAt.continuousWithinAt
    have hval : cornerPhysicalProfile (0 : V) = 0 :=
      cornerPhysicalProfile_zero_on_rays _ (by simp)
    change Tendsto cornerPhysicalProfile (𝓝 0) (𝓝 (cornerPhysicalProfile 0))
    rw [hval, tendsto_zero_iff_norm_tendsto_zero]
    have hrad : Tendsto (fun x : V => ‖x‖ ^ (2 / 3 : ℝ)) (𝓝 0) (𝓝 0) := by
      have hC : Continuous (fun x : V => ‖x‖ ^ (2 / 3 : ℝ)) :=
        continuous_norm.rpow_const (fun _ => Or.inr (by norm_num))
      simpa [Real.zero_rpow (by norm_num : (2 / 3 : ℝ) ≠ 0)] using
        hC.continuousAt.tendsto (x := (0 : V))
    exact squeeze_zero (fun _ => norm_nonneg _) (fun y => by
      rw [Real.norm_eq_abs]
      exact abs_cornerPhysicalProfile_le y) hrad
  let e := cornerComplexCoordinates
  let z := e x
  have hre (y : V) : (e y).re = y 0 := by
    simp [e, cornerComplexCoordinates, Complex.orthonormalBasisOneI_repr_symm_apply, Complex.mul_re]
  have him (y : V) : (e y).im = y 1 := by
    simp [e, cornerComplexCoordinates, Complex.orthonormalBasisOneI_repr_symm_apply, Complex.mul_im]
  have harg : ContinuousWithinAt (fun y => (e y).arg) (closure lShapedDomain) x := by
    by_cases hslit : z ∈ Complex.slitPlane
    · have he : ContinuousWithinAt (e : V → ℂ) (closure lShapedDomain) x :=
        e.continuous.continuousWithinAt
      exact (Complex.continuousAt_arg (x := e x) hslit).comp_continuousWithinAt he
    rw [Complex.mem_slitPlane_iff, not_or, not_lt] at hslit
    have hIm : z.im = 0 := not_ne_iff.mp hslit.2
    have hRe : z.re < 0 := lt_of_le_of_ne hslit.1 (fun h => hzero
      (e.map_eq_zero_iff.mp (Complex.ext h hIm)))
    have hx₀ : x 0 < 0 := hre x ▸ hRe
    have hn : ∀ᶠ y in 𝓝[closure lShapedDomain] x, y 0 < 0 :=
      (EuclideanSpace.proj 0 : V →L[ℝ] ℝ).continuous.continuousWithinAt.tendsto (gt_mem_nhds hx₀)
    have ht : Tendsto e (𝓝[closure lShapedDomain] x) (𝓝[{w : ℂ | 0 ≤ w.im}] z) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨e.continuous.continuousWithinAt.tendsto, ?_⟩
      filter_upwards [self_mem_nhdsWithin, hn] with y hy hy₀
      rw [him]
      exact (cornerClosure_subset_nonnegative_halfPlanes hy).resolve_left (not_le.mpr hy₀)
    exact (Complex.continuousWithinAt_arg_of_re_neg_of_im_zero hRe hIm).tendsto.comp ht
  have hn : ContinuousWithinAt (fun y : V => ‖y‖ ^ (2 / 3 : ℝ))
      (closure lShapedDomain) x :=
    continuous_norm.continuousWithinAt.rpow_const (Or.inr (by norm_num))
  unfold cornerPhysicalProfile cornerProfile
  exact hn.mul (Real.continuous_sin.continuousAt.comp_continuousWithinAt
    (((continuousWithinAt_const.sub harg).const_mul 2).add continuousWithinAt_const |>.div_const 3))

/-- A smooth cutoff of the singularity, equal to the original profile outside
the ball of radius $2δ$ and zero inside the ball of radius $δ$. -/
def cornerCutoffProfile (δ : ℝ) (x : V) : ℝ :=
  (1 - punctureBump (0 : V) δ x) * cornerPhysicalProfile x

/-- Cutting off the vertex preserves the Dirichlet data of the corner profile. -/
theorem cornerCutoffProfile_eqOn_frontier {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) :
    EqOn (cornerCutoffProfile δ) cornerPhysicalProfile (frontier lShapedDomain) := by
  intro x hx
  by_cases hr : 2 * δ ≤ ‖x‖
  · rw [cornerCutoffProfile, punctureBump_eq_zero hδ (by simpa using hr), sub_zero, one_mul]
  · rw [cornerCutoffProfile, cornerPhysicalProfile_zero_on_frontier_of_norm_lt_one hx (by linarith),
      mul_zero]

/-- The cutoff profile remains continuous on the closed L-shaped domain. -/
theorem continuousOn_cornerCutoffProfile (δ : ℝ) :
    ContinuousOn (cornerCutoffProfile δ) (closure lShapedDomain) :=
  (continuousOn_const.sub (contDiff_punctureBump (0 : V) δ).continuous.continuousOn).mul
    continuousOn_cornerPhysicalProfile


section SecondOrder

open SobolevMultiIndex

set_option maxHeartbeats 1300000 in
-- Lower the order once to identify the first derivative of the actual H² class.
/-- **Example 1.1.4** of [elman2014finite]. The corner profile does
not belong to $H^2$ on the physical L-shaped domain. Two of its second
partials have squared sum proportional to $r^{-8/3}$. -/
theorem cornerPhysicalProfile_not_memH2 :
    ¬ MemSobolevMultiIndex (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis cornerPhysicalProfile
      2 2 cornerOpens volume := by
  intro h
  obtain ⟨U, hU⟩ := h.exists_sobolevMultiIndex
  let basis := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  let U₁ := toLowerOrder ℝ basis 2 cornerOpens volume (by decide : (1 : ℕ) ≤ 2) U
  let W := partialDeriv ℝ basis 2 cornerOpens volume (0 : Fin 2) U
  have hu : fn U₁ =ᵐ[volume.restrict (cornerOpens : Set V)] cornerPhysicalProfile := hU
  have hC : ContDiffOn ℝ 2 cornerPhysicalProfile (cornerOpens : Set V) :=
    fun x hx => (cornerPhysicalProfile_harmonic x hx).1.contDiffWithinAt
  have hfirst := Elliptic.weakDeriv_single_ae_eq_fderiv_of_contDiffOn cornerOpens
    (hC.of_le (by decide)) hu (0 : Fin 2)
  have hW : fn W =ᵐ[volume.restrict (cornerOpens : Set V)] cornerPartialX := by
    have he : fn W = (weakDeriv U₁ (MultiIndexLE.single 0) : V → ℝ) := by
      unfold W U₁
      rw [fn_partialDeriv, weakDeriv_toLowerOrder]
      rfl
    rw [he]
    exact hfirst
  have hCX : ContDiffOn ℝ 1 cornerPartialX (cornerOpens : Set V) :=
    (hC.fderiv_of_isOpen cornerOpens.isOpen (by decide)).clm_apply contDiffOn_const
  have hD (j : Fin 2) := Elliptic.weakDeriv_single_ae_eq_fderiv_of_contDiffOn cornerOpens
    hCX hW j
  let X (j : Fin 2) := weakDeriv W (MultiIndexLE.single j)
  have hI : Integrable (fun x => X 0 x * X 0 x + X 1 x * X 1 x)
      (volume.restrict (cornerOpens : Set V)) :=
    ((Lp.memLp (X 0)).integrable_mul (Lp.memLp (X 0))).add
      ((Lp.memLp (X 1)).integrable_mul (Lp.memLp (X 1)))
  have hEq : (fun x => X 0 x * X 0 x + X 1 x * X 1 x)
      =ᵐ[volume.restrict (cornerOpens : Set V)]
        fun x => (2 / 9 : ℝ) ^ 2 * ‖x‖ ^ (-(8 / 3) : ℝ) := by
    filter_upwards [hD 0, hD 1, ae_restrict_mem cornerOpens.isOpen.measurableSet]
      with x hx₀ hx₁ hx
    change X 0 x = _ at hx₀
    change X 1 x = _ at hx₁
    have hnear : x ∈ lShapedDomain := hx
    rw [hx₀, hx₁, cornerPartialX_fderiv_eq hnear, cornerPartialX_fderiv_eq hnear,
      cornerComplexCoordinates_basis_zero, cornerComplexCoordinates_basis_one]
    let z := cornerComplexCoordinates x
    have hn : z ≠ 0 := (Complex.mem_slitPlane_iff_arg.mp (cornerComplex_in_slitPlane hnear)).2
    have hnorm : ‖z‖ = ‖x‖ := cornerComplexCoordinates.norm_map _
    have hsum : ‖cornerComplexD2 z‖ ^ 2 = (2 / 9 : ℝ) ^ 2 * ‖x‖ ^ (-(8 / 3) : ℝ) := by
      rw [norm_cornerComplexD2 hn, hnorm, mul_pow]
      have hp : (‖x‖ ^ (-(4 / 3) : ℝ)) ^ 2 = ‖x‖ ^ (-(8 / 3) : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
        congr 1
        norm_num
      rw [hp]
    rw [← hsum, Complex.sq_norm, Complex.normSq_apply]
    simp [z, Complex.mul_im, add_comm]
  apply corner_weight_not_integrable
  have hW := (hI.congr hEq).const_mul ((2 / 9 : ℝ) ^ 2)⁻¹
  exact hW.congr (Eventually.of_forall fun x => by
    change ((2 / 9 : ℝ) ^ 2)⁻¹ * ((2 / 9 : ℝ) ^ 2 * ‖x‖ ^ (-(8 / 3) : ℝ)) = _
    rw [← mul_assoc, inv_mul_cancel₀ (by norm_num : (2 / 9 : ℝ) ^ 2 ≠ 0), one_mul])

/-- **Example 1.1.4** of [elman2014finite]. The L-shaped corner profile
solves the homogeneous Laplace equation with its own Dirichlet datum and
belongs to $H^1$ and fails to belong to $H^2$, with an unbounded radial derivative. -/
theorem example_1_1_4 :
    poissonBoundaryProblem lShapedDomain 0 1 0 cornerPhysicalProfile 0 cornerPhysicalProfile ∧
      MemSobolevMultiIndex (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis cornerPhysicalProfile
        1 2 cornerOpens volume ∧
      ¬ MemSobolevMultiIndex (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis cornerPhysicalProfile
        2 2 cornerOpens volume ∧
      Tendsto (fun r => deriv (fun s => cornerProfile s 0) r) (𝓝[>] (0 : ℝ)) atTop := by
  refine ⟨(poissonBoundaryProblem_dirichlet_iff ..).2 ⟨?_, fun _ _ => rfl⟩,
    cornerPhysicalProfile_memH1, cornerPhysicalProfile_not_memH2,
    cornerProfile_radial_deriv_tendsto⟩
  intro x hx
  have h := (cornerPhysicalProfile_harmonic x hx).2.self_of_nhds
  change Δ cornerPhysicalProfile x = 0 at h
  simp [h]


end SecondOrder

end
end ElmanSilvesterWathen.Chapter01
