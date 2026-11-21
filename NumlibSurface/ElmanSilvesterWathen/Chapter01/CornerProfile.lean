/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Numlib.Analysis.Sobolev.EmbeddingDomain
import NumlibSurface.ElmanSilvesterWathen.Chapter01.Section01

/-! # Harmonicity and first-order Sobolev regularity of the L-shaped corner profile -/

open Filter InnerProductSpace MeasureTheory Set TopologicalSpace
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
  have h := (tendsto_rpow_neg_nhdsGT_zero (show (-(1 / 3) : ℝ) < 0 by norm_num)).const_mul_atTop hc
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  change 0 < r at hr
  rw [cornerProfile_radial_deriv hr]
  simp
  ring


/-- The open L-shaped domain of the corner example. -/
def cornerOpens : Opens V := ⟨lShapedDomain, isOpen_lShapedDomain⟩

private theorem corner_subset_ball : lShapedDomain ⊆ Metric.ball (0 : V) 2 := by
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

private theorem cornerPhysicalProfile_partial_bound {x : V} (hx : x ∈ lShapedDomain)
    (j : Fin 2) :
    |fderiv ℝ cornerPhysicalProfile x (EuclideanSpace.single j 1)| ≤
      (2 / 3) * ‖x‖ ^ (-(1 / 3) : ℝ) := by
  let e := cornerComplexCoordinates
  let z := e x
  have hz : z ∈ Complex.slitPlane := cornerComplex_in_slitPlane hx
  have hn : z ≠ 0 := (Complex.mem_slitPlane_iff_arg.mp hz).2
  have hx₀ : 0 < ‖z‖ := norm_pos_iff.mpr hn
  have fder := (((Complex.imCLM).hasFDerivAt.comp z
    ((cornerHolomorphic_hasDerivAt hz).hasFDerivAt.restrictScalars ℝ)).comp x
      e.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt)
  have he : cornerPhysicalProfile =ᶠ[𝓝 x] fun y => (cornerHolomorphic (e y)).im := by
    filter_upwards [isOpen_lShapedDomain.mem_nhds hx] with y hy
    have hy₀ : y ≠ 0 := fun h => hy.2 (by rw [h]; simp)
    exact cornerPhysicalProfile_eq hy₀
  have hd := he.fderiv_eq (𝕜 := ℝ)
  rw [hd]
  change |fderiv ℝ ((Complex.imCLM ∘ cornerHolomorphic) ∘
    e.toContinuousLinearEquiv.toContinuousLinearMap) x (EuclideanSpace.single j 1)| ≤ _
  rw [fder.fderiv]
  change |(e (EuclideanSpace.single j 1) *
    (cornerHolomorphic z * (z⁻¹ * (2 / 3 : ℂ)))).im| ≤ _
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
    Measure.restrict_mono corner_subset_ball le_rfl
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


end
end ElmanSilvesterWathen.Chapter01
