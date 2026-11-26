/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Complex.Isometry
import NumlibSurface.ElmanSilvesterWathen.Chapter03.StokesCornerMode
import NumlibSurface.ElmanSilvesterWathen.Chapter03.StokesCornerApproximationLower

/-!
# The local Stokes corner mode on the fitted backward-facing step

The step bisector is at angle `π / 4`. An explicit planar isometry puts the
separated (3pi/2) mode on the physical step.

## Deviations from the source

* **Remark 3.10** of [elman2014finite]. This uses an explicit corner field for
  the local approximation result. The leading mode coefficient for the
  prescribed expansion-flow data of Example 3.1.2 is a separate question.
-/

namespace ElmanSilvesterWathen.Chapter03

open Filter InnerProductSpace MeasureTheory MvPolynomial Set SobolevMultiIndex TopologicalSpace
open scoped Asymptotics ContDiff Distributions ENNReal Gradient Laplacian Pointwise Topology

noncomputable section

local notation "V" => FlowSpace 2
local notation "frame" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "basis" => OrthonormalBasis.toBasis (EuclideanSpace.basisFun (Fin 2) ℝ)
local notation "StepΩ" => Opens.mk stepDomain isOpen_stepDomain
local notation "K₀" => EuclideanSpace.rect 0 1 0 1
local notation "μ[" K "]" => volume.restrict (K : Set V)

private def stepComplex : V ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm

private theorem stepComplex_re (x : V) : (stepComplex x).re = x 0 := by
  simp [stepComplex, Complex.orthonormalBasisOneI_repr_symm_apply, Complex.mul_re]

private theorem stepComplex_im (x : V) : (stepComplex x).im = x 1 := by
  simp [stepComplex, Complex.orthonormalBasisOneI_repr_symm_apply, Complex.mul_im]

/-- Rotate the physical step bisector to the positive horizontal axis. -/
def stokesStepCornerRotation : V ≃ₗᵢ[ℝ] V :=
  (stepComplex.trans (rotation (Circle.exp (-(Real.pi / 4))))).trans stepComplex.symm

private theorem stepComplex_rotation (x : V) :
    stepComplex (stokesStepCornerRotation x) =
      (Circle.exp (-(Real.pi / 4)) : ℂ) * stepComplex x := by
  change stepComplex (stepComplex.symm (rotation (Circle.exp (-(Real.pi / 4))) (stepComplex x))) = _
  rw [LinearIsometryEquiv.apply_symm_apply, rotation_apply]

private theorem stepRotationArg :
    (Circle.exp (-(Real.pi / 4)) : ℂ).arg = -(Real.pi / 4) := by
  rw [Circle.coe_exp, Complex.arg_exp_mul_I]
  exact toIocMod_eq_self _ |>.2 ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

/-- The physical cone at the reentrant step vertex. -/
def stokesStepCornerCone : Opens V :=
  ⟨stokesStepCornerRotation ⁻¹' stokesCornerWedge,
    isOpen_stokesCornerWedge.preimage stokesStepCornerRotation.continuous⟩

private theorem mem_stokesStepCornerCone_of_pos {x : V} (hx : 0 < x 0 ∨ 0 < x 1) :
    x ∈ (stokesStepCornerCone : Set V) := by
  let z := stepComplex x
  let w : ℂ := Circle.exp (-(Real.pi / 4))
  have hz : z ≠ 0 := by
    intro h
    have hx0 : x = 0 := stepComplex.injective (by simpa only [map_zero] using h)
    rcases hx with hx | hx <;> simp [hx0] at hx
  have harg : z.arg - Real.pi / 4 ∈ Ioo (-(3 * Real.pi / 4)) (3 * Real.pi / 4) := by
    rcases hx with h | h
    · have h' : 0 < z.re := by simpa only [z, stepComplex_re] using h
      have hθ := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl h'))
      exact ⟨by linarith [hθ.1], by linarith [hθ.2, Real.pi_pos]⟩
    · have h' : 0 < z.im := by simpa only [z, stepComplex_im] using h
      have hlo : 0 ≤ z.arg := le_of_not_gt fun hn ↦ (not_lt_of_ge h'.le) (Complex.arg_neg_iff.mp hn)
      exact ⟨by linarith [Real.pi_pos], by linarith [Complex.arg_lt_pi_iff.mpr (Or.inr h'.ne')]⟩
  have hmid : w.arg + z.arg ∈ Ioc (-Real.pi) Real.pi := by
    change (Circle.exp (-(Real.pi / 4)) : ℂ).arg + z.arg ∈ Ioc (-Real.pi) Real.pi
    rw [stepRotationArg]
    exact ⟨by linarith [harg.1, Real.pi_pos], by linarith [harg.2, Real.pi_pos]⟩
  have hw : w ≠ 0 := Circle.coe_ne_zero _
  have hshift : (w * z).arg = z.arg - Real.pi / 4 := by
    rw [Complex.arg_mul hw hz hmid]
    change (Circle.exp (-(Real.pi / 4)) : ℂ).arg + z.arg = _
    rw [stepRotationArg]
    ring
  change stepComplex (stokesStepCornerRotation x) ∈ Complex.slitPlane ∧
    (stepComplex (stokesStepCornerRotation x)).arg ∈ Ioo (-(3 * Real.pi / 4)) (3 * Real.pi / 4)
  rw [stepComplex_rotation]
  change w * z ∈ Complex.slitPlane ∧ (w * z).arg ∈ Ioo (-(3 * Real.pi / 4)) (3 * Real.pi / 4)
  rw [Complex.mem_slitPlane_iff_arg, hshift]
  exact ⟨⟨(harg.2.trans (by linarith [Real.pi_pos])).ne, mul_ne_zero hw hz⟩, harg⟩

/-- Every interior point of the physical step belongs to the rotated open wedge. -/
theorem stepDomain_subset_stokesStepCornerCone : stepDomain ⊆ (stokesStepCornerCone : Set V) := by
  intro x hx
  apply mem_stokesStepCornerCone_of_pos
  by_contra! h
  exact hx.2 h

private theorem cornerSquare_subset_stokesStepCornerCone : K₀ ≤ stokesStepCornerCone := by
  intro x hx
  exact mem_stokesStepCornerCone_of_pos (Or.inl (EuclideanSpace.mem_rect.mp hx).1)

/-- The separated velocity rotated back into the physical Cartesian coordinates. -/
def stokesStepCornerVelocity (α : ℝ) (x : V) : V :=
  stokesStepCornerRotation.symm (stokesCornerVelocity α (stokesStepCornerRotation x))

/-- The physical scalar pressure of the rotated mode. -/
def stokesStepCornerPressure (α : ℝ) (x : V) : ℝ :=
  stokesCornerPressure α (stokesStepCornerRotation x)

/-- The physical stream function of the rotated mode. -/
def stokesStepCornerStream (α : ℝ) (x : V) : ℝ :=
  stokesCornerStream α (stokesStepCornerRotation x)

/-- The mode retains its exact homogeneity after rotation into the step. -/
theorem stokesStepCornerVelocity_homogeneous (α : ℝ) {t : ℝ} (ht : 0 < t)
    {x : V} (hx : x ∈ (stokesStepCornerCone : Set V)) :
    t • x ∈ (stokesStepCornerCone : Set V) ∧
      stokesStepCornerVelocity α (t • x) = t ^ α • stokesStepCornerVelocity α x := by
  obtain ⟨hmem, hu, _, _⟩ :=
    stokesCornerMode_homogeneous α ht (x := stokesStepCornerRotation x) hx
  constructor
  · change stokesStepCornerRotation (t • x) ∈ stokesCornerWedge
    rwa [map_smul]
  · simp only [stokesStepCornerVelocity, map_smul, hu]

/-- The separated velocity is smooth on the physical step cone. -/
theorem stokesStepCornerVelocity_contDiffOn (α : ℝ) :
    ContDiffOn ℝ ∞ (stokesStepCornerVelocity α) stokesStepCornerCone := by
  have h := (stokesCornerMode_contDiffOn α).1.comp
    stokesStepCornerRotation.contDiff.contDiffOn
    (show MapsTo stokesStepCornerRotation (stokesStepCornerCone : Set V) stokesCornerWedge
      from fun _ hx ↦ hx)
  exact stokesStepCornerRotation.symm.contDiff.comp_contDiffOn h

private theorem stepComplex_cornerBisector (r : ℝ) :
    stepComplex (Curvilinear.polarPoint frame r 0) = (r : ℂ) := by
  rw [Curvilinear.polarPoint]
  simp [stepComplex, EuclideanSpace.basisFun_apply]

private theorem stepCornerSquare_nonzero {α : ℝ} (hα : 0 < α) (hα' : α < 1) :
    ∃ j : Fin 2, ∃ x ∈ (K₀ : Set V), stokesStepCornerVelocity α x j ≠ 0 := by
  let y := Curvilinear.polarPoint frame (1 / 2) 0
  let x := stokesStepCornerRotation.symm y
  have hxrot : stokesStepCornerRotation x = y := stokesStepCornerRotation.apply_symm_apply y
  have hz : stepComplex x = (Circle.exp (Real.pi / 4) : ℂ) * (1 / 2 : ℝ) := by
    have h := stepComplex_rotation x
    rw [hxrot, show stepComplex y = ((1 / 2 : ℝ) : ℂ) from stepComplex_cornerBisector _] at h
    have hi : (Circle.exp (Real.pi / 4) : ℂ) * (Circle.exp (-(Real.pi / 4)) : ℂ) = 1 := by
      rw [← Circle.coe_mul, ← Circle.exp_add, add_neg_cancel, Circle.exp_zero, Circle.coe_one]
    calc
      _ = (1 : ℂ) * stepComplex x := (one_mul _).symm
      _ = _ := by rw [← hi, mul_assoc, ← h]
  have hx : x ∈ (K₀ : Set V) := by
    have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
    have hs' : Real.sqrt 2 < 4 := by
      rw [Real.sqrt_lt (by norm_num)] <;> norm_num
    have hx₀ := congrArg Complex.re hz
    have hx₁ := congrArg Complex.im hz
    rw [stepComplex_re, Circle.coe_exp, Complex.exp_mul_I] at hx₀
    rw [stepComplex_im, Circle.coe_exp, Complex.exp_mul_I] at hx₁
    simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.cos_ofReal_re, Complex.cos_ofReal_im, Complex.sin_ofReal_re, Complex.sin_ofReal_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero,
      zero_add, add_zero, sub_zero, mul_one, Real.cos_pi_div_four, Real.sin_pi_div_four] at hx₀ hx₁
    exact EuclideanSpace.mem_rect.mpr ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hne : stokesStepCornerVelocity α x ≠ 0 := by
    rw [stokesStepCornerVelocity, hxrot]
    intro h
    exact stokesCornerVelocity_bisector_nonzero hα hα' (by norm_num : 0 < (1 / 2 : ℝ))
      (stokesStepCornerRotation.symm.injective (h.trans (map_zero _).symm))
  obtain ⟨j, hj⟩ : ∃ j : Fin 2, stokesStepCornerVelocity α x j ≠ 0 := by
    by_contra! h
    exact hne (PiLp.ext fun j ↦ h j)
  exact ⟨j, x, hx, hj⟩

private theorem stepCornerVelocity_fderiv {α : ℝ} {x : V}
    (hx : x ∈ (stokesStepCornerCone : Set V)) :
    fderiv ℝ (stokesStepCornerVelocity α) x =
      (stokesStepCornerRotation.symm : V →L[ℝ] V).comp
        ((fderiv ℝ (stokesCornerVelocity α) (stokesStepCornerRotation x)).comp
          (stokesStepCornerRotation : V →L[ℝ] V)) := by
  let R := stokesStepCornerRotation
  have hd : DifferentiableAt ℝ (stokesCornerVelocity α) (R x) :=
    ((stokesCornerMode_contDiffOn α).1.differentiableOn (by simp) (R x) hx).differentiableAt
      (isOpen_stokesCornerWedge.mem_nhds hx)
  exact ((R.symm : V →L[ℝ] V).hasFDerivAt.comp x
    (hd.hasFDerivAt.comp x (R : V →L[ℝ] V).hasFDerivAt)).fderiv

/-- The physical step coordinates preserve the radial velocity, derivative
and pressure bounds of the separated mode. -/
theorem stokesStepCornerMode_radial_bounds (α : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ (stokesStepCornerCone : Set V),
      ‖stokesStepCornerVelocity α x‖ ≤ C * ‖x‖ ^ α ∧
      ‖fderiv ℝ (stokesStepCornerVelocity α) x‖ ≤ C * ‖x‖ ^ (α - 1) ∧
      ‖stokesStepCornerPressure α x‖ ≤ C * ‖x‖ ^ (α - 1) := by
  obtain ⟨C, hC, h⟩ := stokesCornerMode_radial_bounds α
  refine ⟨C, hC, fun x hx ↦ ?_⟩
  let R := stokesStepCornerRotation
  obtain ⟨hu, hd, hp⟩ := h (R x) hx
  rw [R.norm_map] at hu hd hp
  refine ⟨?_, ?_, hp⟩
  · change ‖R.symm (stokesCornerVelocity α (R x))‖ ≤ _
    rwa [R.symm.norm_map]
  · rw [stepCornerVelocity_fderiv hx]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    change ‖R.symm (fderiv ℝ (stokesCornerVelocity α) (R x) (R v))‖ ≤ _
    rw [R.symm.norm_map, ← R.norm_map v]
    exact ((fderiv ℝ (stokesCornerVelocity α) (R x)).le_opNorm (R v)).trans
      (mul_le_mul_of_nonneg_right hd (norm_nonneg _))

private theorem stepDomain_subset_ball : stepDomain ⊆ Metric.ball (0 : V) 7 := by
  intro x hx
  have hx₀ : |x 0| ≤ 5 := abs_le.2 ⟨by linarith [hx.1.1.1], hx.1.1.2.le⟩
  have hx₁ : |x 1| ≤ 1 := abs_le.2 ⟨hx.1.2.1.le, hx.1.2.2.le⟩
  rw [Metric.mem_ball, dist_zero_right]
  exact (EuclideanSpace.norm_le_abs_add_abs x).trans_lt (by linarith)

private theorem cornerSquare_subset_ball : (K₀ : Set V) ⊆ Metric.ball (0 : V) 2 := by
  intro x hx
  obtain ⟨hx₀, hx₀', hx₁, hx₁'⟩ := EuclideanSpace.mem_rect.mp hx
  rw [Metric.mem_ball, dist_zero_right]
  exact (EuclideanSpace.norm_le_abs_add_abs x).trans_lt (by
    rw [abs_of_pos hx₀, abs_of_pos hx₁]
    linarith)

private theorem existsH1_of_radial_bounds {Ω : Opens V} {s : V → ℝ} {C α R : ℝ}
    (hα : 0 < α) (hΩ : (Ω : Set V) ⊆ Metric.ball (0 : V) R) (hs : ContDiffOn ℝ 1 s Ω)
    (hbound : ∀ x ∈ (Ω : Set V), ‖s x‖ ≤ C * ‖x‖ ^ α ∧
      ∀ i : Fin 2, ‖fderiv ℝ s x (EuclideanSpace.single i 1)‖ ≤ C * ‖x‖ ^ (α - 1)) :
    ∃ S : SobolevEuclidean 2 1 2 Ω, fn S =ᵐ[μ[Ω]] s := by
  have hμ : μ[Ω] ≤ volume.restrict (Metric.ball (0 : V) R) := Measure.restrict_mono hΩ le_rfl
  have hLp (q : ℝ) (hq : -(2 : ℝ) < q * 2) :
      MemLp (fun x : V ↦ ‖x‖ ^ q) 2 μ[Ω] :=
    (memLp_norm_rpow_ball (N := 2) (by decide) hq R).mono_measure hμ
  have hm := Ω.isOpen.measurableSet
  have hval : MemLp s 2 μ[Ω] := by
    refine ((hLp α (by linarith)).const_mul C).mono'
      (hs.continuousOn.aestronglyMeasurable hm) ?_
    filter_upwards [ae_restrict_mem hm] with x hx
    exact (hbound x hx).1
  have hd (i : Fin 2) :
      MemLp (fun x ↦ fderiv ℝ s x (EuclideanSpace.single i 1)) 2 μ[Ω] := by
    refine ((hLp (α - 1) (by linarith)).const_mul C).mono' ?_ ?_
    · have hcont := (hs.continuousOn_fderiv_of_isOpen Ω.isOpen le_rfl).clm_apply
        (continuousOn_const (c := EuclideanSpace.single i (1 : ℝ)))
      exact hcont.aestronglyMeasurable hm
    · filter_upwards [ae_restrict_mem hm] with x hx
      exact (hbound x hx).2 i
  exact (SobolevEuclidean.memSobolevMultiIndex_one_of_forall hval hd
    (fun i ↦ hs.hasWeakIteratedLineDerivOn_single Ω i)).exists_sobolevMultiIndex

private theorem stepCornerComponent_bounds (α : ℝ) (j : Fin 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ (stokesStepCornerCone : Set V),
      ‖stokesStepCornerVelocity α x j‖ ≤ C * ‖x‖ ^ α ∧
      ∀ i : Fin 2, ‖fderiv ℝ (fun y ↦ stokesStepCornerVelocity α y j)
        x (EuclideanSpace.single i 1)‖ ≤ C * ‖x‖ ^ (α - 1) := by
  obtain ⟨C, hC, h⟩ := stokesStepCornerMode_radial_bounds α
  refine ⟨C, hC, fun x hx ↦ ⟨(PiLp.norm_apply_le _ _).trans (h x hx).1, fun i ↦ ?_⟩⟩
  let u := stokesStepCornerVelocity α
  have hu : DifferentiableAt ℝ u x :=
    ((stokesStepCornerVelocity_contDiffOn α).differentiableOn (by simp) x hx).differentiableAt
      (stokesStepCornerCone.isOpen.mem_nhds hx)
  have he : fderiv ℝ (fun y ↦ u y j) x =
      (EuclideanSpace.proj j).comp (fderiv ℝ u x) :=
    (((EuclideanSpace.proj j : V →L[ℝ] ℝ)).hasFDerivAt.comp x hu.hasFDerivAt).fderiv
  have hnorm : ‖(EuclideanSpace.single i (1 : ℝ) : V)‖ = 1 := by simp
  rw [he]
  change ‖fderiv ℝ u x (EuclideanSpace.single i 1) j‖ ≤ _
  exact (PiLp.norm_apply_le _ _).trans
    (((fderiv ℝ u x).le_opNorm (EuclideanSpace.single i 1)).trans
      (by rw [hnorm, mul_one]; exact (h x hx).2.1))

private theorem stepCornerComponent_contDiffOn (α : ℝ) (j : Fin 2) :
    ContDiffOn ℝ 1 (fun x ↦ stokesStepCornerVelocity α x j) stokesStepCornerCone :=
  (EuclideanSpace.proj j).contDiff.comp_contDiffOn
    ((stokesStepCornerVelocity_contDiffOn α).of_le (by simp))

private theorem stepCornerComponent_H1 {α : ℝ} (hα : 0 < α) (j : Fin 2)
    {Ω : Opens V} {R : ℝ} (hΩ : Ω ≤ stokesStepCornerCone)
    (hR : (Ω : Set V) ⊆ Metric.ball (0 : V) R) :
    ∃ S : SobolevEuclidean 2 1 2 Ω,
      fn S =ᵐ[μ[Ω]] fun x ↦ stokesStepCornerVelocity α x j := by
  obtain ⟨C, _, hC⟩ := stepCornerComponent_bounds α j
  exact existsH1_of_radial_bounds hα hR ((stepCornerComponent_contDiffOn α j).mono hΩ)
    (fun x hx ↦ hC x (hΩ hx))

/-- The rotated mode is a finite-energy velocity on the actual bounded step. -/
theorem stokesStepCornerVelocity_memH1 {α : ℝ} (hα : 0 < α) :
    ∃ u : StokesVelocity StepΩ, ∀ j, fn (u j) =ᵐ[μ[StepΩ]]
      fun x ↦ stokesStepCornerVelocity α x j := by
  choose u hu using fun j : Fin 2 ↦ stepCornerComponent_H1 hα j
    (Ω := StepΩ) stepDomain_subset_stokesStepCornerCone stepDomain_subset_ball
  exact ⟨WithLp.toLp 2 u, hu⟩

/-- On the reference corner square a selected Cartesian derivative of the
physical mode is nonzero, square-integrable and homogeneous of degree `α - 1`. -/
theorem stokesStepCornerVelocity_nonzero_derivative {α : ℝ} (hα : 0 < α) (hα₁ : α < 1) :
    ∃ j i : Fin 2, ∃ x₀ ∈ (K₀ : Set V),
      let ψ := fun x ↦ fderiv ℝ (fun y ↦ stokesStepCornerVelocity α y j) x (basis i)
      ψ x₀ ≠ 0 ∧ ContinuousOn ψ K₀ ∧ MemLp ψ 2 μ[K₀] ∧
      ∀ t : ℝ, 0 < t → ∀ x ∈ (stokesStepCornerCone : Set V), ψ (t • x) = t ^ (α - 1) * ψ x := by
  obtain ⟨j, x₀, hx₀, hs₀⟩ := stepCornerSquare_nonzero hα hα₁
  obtain ⟨i, hi⟩ := cornerMode_exists_derivative_profile cornerSquare_subset_stokesStepCornerCone
    hα (stepCornerComponent_contDiffOn α j)
    (fun _ ht _ hx ↦ (stokesStepCornerVelocity_homogeneous α ht hx).1)
    (fun _ ht x hx ↦ congrArg (fun w : V ↦ w j) (stokesStepCornerVelocity_homogeneous α ht hx).2)
    (stepCornerComponent_H1 hα j cornerSquare_subset_stokesStepCornerCone cornerSquare_subset_ball)
    hx₀ hs₀
  exact ⟨j, i, x₀, hx₀, hi⟩

/-- A conforming velocity that agrees with the rotated corner mode near the
vertex satisfies the fitted energy lower bound for every fixed polynomial degree.
The physical expansion has zero remainder on all sufficiently fine corner cells. -/
theorem remark_3_10_step_exact_corner_mode_lower {α : ℝ} (hα : 0 < α) (hα₁ : α < 1)
    (u : StokesVelocity StepΩ) {ε : ℝ} (hε : 0 < ε)
    (hu : ∀ j, fn (u j) =ᵐ[μ[stepDomain ∩ Metric.ball (0 : V) ε]]
      fun x ↦ stokesStepCornerVelocity α x j) :
    ∃ j : Fin 2, ∀ k : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ v : ℕ → StokesVelocity StepΩ,
      (∀ᶠ m in atTop, ∃ q : restrictTotalDegree (Fin 2) ℝ k,
        fn (v m j) =ᵐ[μ[stokesStepWidth m • (K₀ : Set V)]]
          fun x ↦ evalBasis basis q.1 ((stokesStepWidth m)⁻¹ • x)) →
      (∀ᶠ m in atTop, c * stokesStepWidth m ^ α ≤
        Real.sqrt (stokesVelocityForm StepΩ (u - v m) (u - v m))) ∧
      ¬ (fun m ↦ Real.sqrt (stokesVelocityForm StepΩ (u - v m) (u - v m))) =O[atTop]
        stokesStepWidth := by
  obtain ⟨j, x₀, hx₀, hs₀⟩ := stepCornerSquare_nonzero hα hα₁
  obtain ⟨S, hS⟩ := stepCornerComponent_H1 hα j
    cornerSquare_subset_stokesStepCornerCone cornerSquare_subset_ball
  have hpos : ∀ᶠ m in atTop, 0 < stokesStepWidth m :=
    stokesStepWidth_tendsto_zero_right self_mem_nhdsWithin
  have hsmall : ∀ᶠ m in atTop, stokesStepWidth m < ε / 2 :=
    (tendsto_nhdsWithin_iff.mp stokesStepWidth_tendsto_zero_right).1
      (Iio_mem_nhds (by positivity : (0 : ℝ) < ε / 2))
  have hexp : ∀ᶠ m in atTop,
      (fun x ↦ fn (u j) (stokesStepWidth m • x)) =ᵐ[μ[K₀]] fun x ↦
        stokesStepWidth m ^ α * (1 * fn S x + fn (0 : SobolevEuclidean 2 1 2 K₀) x) := by
    filter_upwards [eventually_gt_atTop (0 : ℕ), hpos, hsmall] with m hm hh hsmall
    have hmaps : MapsTo (stokesStepWidth m • ·) (K₀ : Set V)
        (stepDomain ∩ Metric.ball (0 : V) ε) := by
      intro x hx
      refine ⟨stokesStepCornerCell_geometry.2.2 m hm (smul_mem_smul_set hx), ?_⟩
      have hnorm : ‖x‖ < 2 := mem_ball_zero_iff.mp (cornerSquare_subset_ball hx)
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hh.le]
      exact ((mul_lt_mul_of_pos_left hnorm hh).trans
        (mul_lt_mul_of_pos_right hsmall (by norm_num))).trans_eq (by ring)
    have hmeasure : QuasiMeasurePreserving (stokesStepWidth m • ·) μ[K₀]
        μ[stepDomain ∩ Metric.ball (0 : V) ε] :=
      (Measure.quasiMeasurePreserving_smul volume hh.ne').restrict hmaps
    filter_upwards [hmeasure.ae_eq_comp (hu j), hS, fn_zero (F := ℝ) (b := basis)
      (k := 1) (p := 2) (Ω := K₀) (μ := volume),
      ae_restrict_mem ((K₀ : Opens V).isOpen.measurableSet)] with x hx hSx hz hxK
    have hhomo := (stokesStepCornerVelocity_homogeneous α hh
      (cornerSquare_subset_stokesStepCornerCone hxK)).2
    change fn (u j) (stokesStepWidth m • x) =
      stokesStepCornerVelocity α (stokesStepWidth m • x) j at hx
    rw [hx, hhomo, hSx, hz]
    simp [PiLp.smul_apply]
  refine ⟨j, fun k ↦ ?_⟩
  exact remark_3_10_step_approximation_lower cornerSquare_subset_stokesStepCornerCone k hα hα₁
    (stepCornerComponent_contDiffOn α j)
    (fun _ ht _ hx ↦ (stokesStepCornerVelocity_homogeneous α ht hx).1)
    (fun _ ht x hx ↦ congrArg (fun w : V ↦ w j) (stokesStepCornerVelocity_homogeneous α ht hx).2)
    S hS hx₀ hs₀ u j (a := 1) one_ne_zero (fun _ ↦ 0)
    (by
      have hz : grad (0 : SobolevEuclidean 2 1 2 K₀) = 0 := by
        ext i
        rfl
      simpa only [gradNorm, hz, norm_zero] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (𝓝 0)))
    hexp

/-- The actual fitted step admits an explicit finite-energy corner field for
which every conforming fixed-degree trial family has the slower energy rate. -/
theorem remark_3_10_step_corner_field :
    ∃ α : ℝ, 1 / 2 < α ∧ α < 5 / 9 ∧ Real.sin (3 * Real.pi * α / 2) = α ∧
      ∃ u : StokesVelocity StepΩ,
        (∀ j, fn (u j) =ᵐ[μ[StepΩ]] fun x ↦ stokesStepCornerVelocity α x j) ∧
        ∃ j : Fin 2, ∀ k : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ v : ℕ → StokesVelocity StepΩ,
          (∀ᶠ m in atTop, ∃ q : restrictTotalDegree (Fin 2) ℝ k,
            fn (v m j) =ᵐ[μ[stokesStepWidth m • (K₀ : Set V)]]
              fun x ↦ evalBasis basis q.1 ((stokesStepWidth m)⁻¹ • x)) →
          (∀ᶠ m in atTop, c * stokesStepWidth m ^ α ≤
            Real.sqrt (stokesVelocityForm StepΩ (u - v m) (u - v m))) ∧
          ¬ (fun m ↦ Real.sqrt (stokesVelocityForm StepΩ (u - v m) (u - v m))) =O[atTop]
            stokesStepWidth := by
  obtain ⟨α, hlo, hhi, hroot⟩ := stokesCornerExponent_exists
  have hα : 0 < α := by linarith
  have hα₁ : α < 1 := by linarith
  obtain ⟨u, hu⟩ := stokesStepCornerVelocity_memH1 hα
  refine ⟨α, hlo, hhi, ?_, u, hu, ?_⟩
  · rw [show 3 * Real.pi * α / 2 = 2 * (3 * Real.pi / 4) * α by ring]
    exact hroot
  · exact remark_3_10_step_exact_corner_mode_lower hα hα₁ u zero_lt_one
      (fun j ↦ ae_mono (Measure.restrict_mono inter_subset_left le_rfl) (hu j))

private theorem stepRotation_gradient (f : V → ℝ) (x : V) :
    ∇ (f ∘ stokesStepCornerRotation) x =
      stokesStepCornerRotation.symm (∇ f (stokesStepCornerRotation x)) := by
  let R := stokesStepCornerRotation
  refine ext_inner_left ℝ fun v ↦ ?_
  rw [inner_gradient_right, ← R.inner_map_eq_flip, inner_gradient_right]
  congr 1
  exact congrArg (fun L : V →L[ℝ] ℝ ↦ L v)
    (R.toContinuousLinearEquiv.comp_right_fderiv (f := f) (x := x))

private theorem stepComplex_perp (v : V) :
    stepComplex (EuclideanSpace.perp v) = -Complex.I * stepComplex v := by
  apply Complex.ext <;>
    simp [stepComplex_re, stepComplex_im, Complex.mul_re, Complex.mul_im]

private theorem stepRotation_perp (v : V) :
    stokesStepCornerRotation (EuclideanSpace.perp v) =
      EuclideanSpace.perp (stokesStepCornerRotation v) := by
  apply stepComplex.injective
  rw [stepComplex_rotation, stepComplex_perp, stepComplex_perp, stepComplex_rotation]
  ring

/-- The rotated velocity is generated by the rotated stream function. -/
theorem stokesStepCornerStream_velocity (α : ℝ) {x : V}
    (hx : x ∈ (stokesStepCornerCone : Set V)) :
    stokesStepCornerVelocity α x = EuclideanSpace.perp (∇ (stokesStepCornerStream α) x) := by
  let R := stokesStepCornerRotation
  change R.symm (stokesCornerVelocity α (R x)) =
    EuclideanSpace.perp (∇ (stokesCornerStream α ∘ R) x)
  apply R.injective
  rw [R.apply_symm_apply, stepRotation_gradient, stepRotation_perp, R.apply_symm_apply,
    stokesCornerStream_velocity α hx]
  ext i
  fin_cases i
  · change planeVector _ _ 0 = EuclideanSpace.perp _ 0
    simp
  · change planeVector _ _ 1 = EuclideanSpace.perp _ 1
    simp

/-- The separated uncut mode satisfies the actual Cartesian equations in the step. -/
theorem stokesStepCornerMode_stokesEquations (α : ℝ) :
    StokesEquations stepDomain (stokesStepCornerVelocity α) (stokesStepCornerPressure α) 0 := by
  intro x hx
  let R := stokesStepCornerRotation
  have hx' : R x ∈ stokesCornerWedge := stepDomain_subset_stokesStepCornerCone hx
  obtain ⟨hmom, hdiv⟩ := stokesCornerMode_stokesEquations α (R x) hx'
  have hu : ContDiffAt ℝ 2 (stokesCornerVelocity α) (R x) :=
    ((stokesCornerMode_contDiffOn α).1.contDiffAt (isOpen_stokesCornerWedge.mem_nhds hx')).of_le
      (by simp)
  have hc : ContDiffAt ℝ 2 (stokesCornerVelocity α ∘ R) x :=
    hu.comp x R.contDiff.contDiffAt
  have hl : Δ (stokesStepCornerVelocity α) x = R.symm (Δ (stokesCornerVelocity α) (R x)) := by
    change Δ ((R.symm : V →L[ℝ] V) ∘ (stokesCornerVelocity α ∘ R)) x = _
    rw [hc.laplacian_CLM_comp_left]
    change R.symm (Δ (stokesCornerVelocity α ∘ R) x) = _
    rw [R.laplacian_comp_right]
  constructor
  · change -Δ (stokesStepCornerVelocity α) x + ∇ (stokesCornerPressure α ∘ R) x = 0
    rw [hl, stepRotation_gradient, ← map_neg, ← map_add, hmom]
    exact map_zero R.symm
  · have hd₀ : DifferentiableAt ℝ (stokesCornerVelocity α) (R.toContinuousLinearEquiv x + 0) := by
      rw [add_zero]
      exact hu.differentiableAt (by norm_num)
    have hd := EuclideanSpace.div_comp_continuousLinearEquiv R.toContinuousLinearEquiv 0 hd₀
    simp only [add_zero] at hd
    exact hd.trans hdiv

/-- Smooth physical cutoff supported inside the radius-one-half corner patch. -/
def stokesStepCornerBump : ContDiffBump (0 : V) where
  rIn := 1 / 4
  rOut := 1 / 2
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

/-- The cutoff acts on the stream, preserving incompressibility. -/
def stokesStepCutoffVelocity (α : ℝ) (x : V) : V :=
  EuclideanSpace.perp (∇ (fun y ↦ stokesStepCornerBump y * stokesStepCornerStream α y) x)

/-- The pressure of the cutoff corner pair. -/
def stokesStepCutoffPressure (α : ℝ) (x : V) : ℝ :=
  stokesStepCornerBump x * stokesStepCornerPressure α x

/-- Body force of the physical cutoff pair at unit viscosity. -/
def stokesStepCutoffForce (α : ℝ) (x : V) : V :=
  -Δ (stokesStepCutoffVelocity α) x + ∇ (stokesStepCutoffPressure α) x

private theorem stepCutoff_eq_mode_nhds (α : ℝ) {x : V}
    (hx : x ∈ stepDomain ∩ Metric.ball (0 : V) (1 / 4)) :
    stokesStepCutoffVelocity α =ᶠ[𝓝 x] stokesStepCornerVelocity α ∧
      stokesStepCutoffPressure α =ᶠ[𝓝 x] stokesStepCornerPressure α := by
  have hb : ∀ᶠ y in 𝓝 x, y ∈ Metric.ball (0 : V) (1 / 4) :=
    Metric.isOpen_ball.mem_nhds hx.2
  have hd : ∀ᶠ y in 𝓝 x, y ∈ stepDomain := isOpen_stepDomain.mem_nhds hx.1
  have he : ∀ y ∈ Metric.ball (0 : V) (1 / 4), stokesStepCornerBump y = 1 :=
    fun _ hy ↦ stokesStepCornerBump.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)
  constructor
  · filter_upwards [hb, hd] with y hy hys
    have hf : (fun z ↦ stokesStepCornerBump z * stokesStepCornerStream α z)
        =ᶠ[𝓝 y] stokesStepCornerStream α := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hy] with z hz
      rw [he z hz, one_mul]
    have hge : ∇ (fun z ↦ stokesStepCornerBump z * stokesStepCornerStream α z) y =
        ∇ (stokesStepCornerStream α) y := by
      rw [gradient, hf.fderiv_eq]
      rfl
    exact (congrArg EuclideanSpace.perp hge).trans
      (stokesStepCornerStream_velocity α (stepDomain_subset_stokesStepCornerCone hys)).symm
  · filter_upwards [hb] with y hy
    rw [stokesStepCutoffPressure, he y hy, one_mul]

/-- The cutoff leaves the original field exactly intact in the inner corner patch. -/
theorem stokesStepCutoffVelocity_eq_mode (α : ℝ) {x : V}
    (hx : x ∈ stepDomain ∩ Metric.ball (0 : V) (1 / 4)) :
    stokesStepCutoffVelocity α x = stokesStepCornerVelocity α x :=
  (stepCutoff_eq_mode_nhds α hx).1.eq_of_nhds

private theorem stepClosure_coordinate {x : V} (hx : x ∈ closure stepDomain) :
    0 ≤ x 0 ∨ 0 ≤ x 1 := by
  have hc : IsClosed ({x : V | 0 ≤ x 0} ∪ {x : V | 0 ≤ x 1}) :=
    (isClosed_le continuous_const (EuclideanSpace.proj (0 : Fin 2)).continuous).union
      (isClosed_le continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous)
  exact closure_minimal (fun y hy ↦ by
    change 0 ≤ y 0 ∨ 0 ≤ y 1
    rcases (not_and_or.mp hy.2) with h | h
    · exact Or.inl (lt_of_not_ge h).le
    · exact Or.inr (lt_of_not_ge h).le) hc hx

private theorem stepClosure_negative_wall {x : V} (hx : x ∈ closure stepDomain) (hx₀ : x ≠ 0)
    (hpos : ¬ (0 < x 0 ∨ 0 < x 1)) :
    (x 0 < 0 ∧ x 1 = 0) ∨ (x 0 = 0 ∧ x 1 < 0) := by
  push Not at hpos
  have hn : ¬ (x 0 = 0 ∧ x 1 = 0) := by
    intro h
    apply hx₀
    apply PiLp.ext
    intro i
    fin_cases i
    · exact h.1
    · exact h.2
  rcases stepClosure_coordinate hx with h | h
  · have he := le_antisymm hpos.1 h
    exact Or.inr ⟨he, lt_of_le_of_ne hpos.2 (fun h' ↦ hn ⟨he, h'⟩)⟩
  · have he := le_antisymm hpos.2 h
    exact Or.inl ⟨lt_of_le_of_ne hpos.1 (fun h' ↦ hn ⟨h', he⟩), he⟩

private theorem stepRotation_arg_wall {x : V} (hx₀ : x ≠ 0)
    (hb : (x 0 < 0 ∧ x 1 = 0) ∨ (x 0 = 0 ∧ x 1 < 0)) :
    (stepComplex (stokesStepCornerRotation x)).arg = 3 * Real.pi / 4 ∨
      (stepComplex (stokesStepCornerRotation x)).arg = -(3 * Real.pi / 4) := by
  let z := stepComplex x
  let w : ℂ := Circle.exp (-(Real.pi / 4))
  have hz : z ≠ 0 := fun h ↦ hx₀ (stepComplex.injective (h.trans (map_zero _).symm))
  have hw : w ≠ 0 := Circle.coe_ne_zero _
  have hza : z.arg = Real.pi ∨ z.arg = -(Real.pi / 2) := by
    rcases hb with hb | hb
    · left
      have he : z = (x 0 : ℝ) := by
        apply Complex.ext
        · exact stepComplex_re x
        · rw [show z.im = x 1 from stepComplex_im x, hb.2, Complex.ofReal_im]
      rw [he, Complex.arg_ofReal_of_neg hb.1]
    · right
      have he : z = ((-x 1 : ℝ) : ℂ) * -Complex.I := by
        apply Complex.ext <;>
          simp [z, stepComplex_re, stepComplex_im, hb.1, Complex.mul_re, Complex.mul_im]
      rw [he, Complex.arg_real_mul _ (neg_pos.mpr hb.2), Complex.arg_neg_I]
  have harg : w.arg + z.arg ∈ Ioc (-Real.pi) Real.pi := by
    rw [show w.arg = -(Real.pi / 4) from stepRotationArg]
    rcases hza with h | h <;> rw [h] <;>
      exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  rw [stepComplex_rotation]
  change (w * z).arg = 3 * Real.pi / 4 ∨ (w * z).arg = -(3 * Real.pi / 4)
  rw [Complex.arg_mul hw hz harg, show w.arg = -(Real.pi / 4) from stepRotationArg]
  rcases hza with h | h
  · left
    rw [h]
    ring
  · right
    rw [h]
    ring

private theorem stepClosure_slit {x : V} (hx : x ∈ closure stepDomain) (hx₀ : x ≠ 0) :
    stepComplex (stokesStepCornerRotation x) ∈ Complex.slitPlane := by
  by_cases hpos : 0 < x 0 ∨ 0 < x 1
  · exact (mem_stokesStepCornerCone_of_pos hpos).1
  have hn : stepComplex (stokesStepCornerRotation x) ≠ 0 := by
    intro h
    exact hx₀ ((stokesStepCornerRotation.trans stepComplex).injective
      (h.trans (map_zero (stokesStepCornerRotation.trans stepComplex)).symm))
  refine Complex.mem_slitPlane_iff_arg.mpr ⟨?_, hn⟩
  rcases stepRotation_arg_wall hx₀ (stepClosure_negative_wall hx hx₀ hpos) with h | h <;>
    rw [h] <;> linarith [Real.pi_pos]

private theorem stepCutoffPressure_contDiffAt {n : ℕ∞} (α : ℝ) {x : V}
    (hx : x ∈ closure stepDomain) (hx₀ : x ≠ 0) :
    ContDiffAt ℝ n (stokesStepCutoffPressure α) x := by
  have hp := (stokesCornerMode_contDiffAt_of_slit α (stepClosure_slit hx hx₀)).2.1
  exact (stokesStepCornerBump.contDiff.contDiffAt).mul
    ((hp.of_le (by simp)).comp x stokesStepCornerRotation.contDiff.contDiffAt)

private theorem stepCutoffStream_contDiffAt {n : ℕ∞} (α : ℝ) {x : V}
    (hx : x ∈ closure stepDomain) (hx₀ : x ≠ 0) :
    ContDiffAt ℝ n (fun y ↦ stokesStepCornerBump y * stokesStepCornerStream α y) x := by
  have hs := (stokesCornerMode_contDiffAt_of_slit α (stepClosure_slit hx hx₀)).2.2
  exact (stokesStepCornerBump.contDiff.contDiffAt).mul
    ((hs.of_le (by simp)).comp x stokesStepCornerRotation.contDiff.contDiffAt)

private theorem stepPerp_contDiff {n : WithTop ℕ∞} :
    ContDiff ℝ n (EuclideanSpace.perp : V → V) := by
  have he : EuclideanSpace.perp =
      fun v : V ↦ stepComplex.symm (-Complex.I * stepComplex v) := by
    funext v
    rw [← stepComplex_perp, LinearIsometryEquiv.symm_apply_apply]
  rw [he]
  exact stepComplex.symm.contDiff.comp (contDiff_const.mul stepComplex.contDiff)

private theorem stepCutoffVelocity_contDiffAt {n : ℕ∞} (α : ℝ) {x : V}
    (hx : x ∈ closure stepDomain) (hx₀ : x ≠ 0) :
    ContDiffAt ℝ n (stokesStepCutoffVelocity α) x := by
  have hD := (stepCutoffStream_contDiffAt (n := n + 1) α hx hx₀).fderiv_right (m := n) le_rfl
  have hg : ContDiffAt ℝ n (∇ fun y ↦ stokesStepCornerBump y * stokesStepCornerStream α y) x :=
    (toDual ℝ V).symm.contDiff.contDiffAt.comp x hD
  exact (stepPerp_contDiff.contDiffAt.comp x hg)

private theorem stepCutoff_outer_nhds (α : ℝ) {x : V} (hx : 1 / 2 < ‖x‖) :
    stokesStepCutoffVelocity α =ᶠ[𝓝 x] 0 ∧ stokesStepCutoffPressure α =ᶠ[𝓝 x] 0 := by
  have hB (y : V) (hy : 1 / 2 < ‖y‖) : stokesStepCornerBump y = 0 :=
    stokesStepCornerBump.zero_of_le_dist (by
      rw [dist_zero_right]
      exact hy.le)
  have he : ∀ᶠ y in 𝓝 x, 1 / 2 < ‖y‖ :=
    (isOpen_lt continuous_const continuous_norm).mem_nhds hx
  constructor
  · filter_upwards [he] with y hy
    have hh : (fun z ↦ stokesStepCornerBump z * stokesStepCornerStream α z) =ᶠ[𝓝 y] 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hy] with z hz
      rw [hB z hz, zero_mul, Pi.zero_apply]
    unfold stokesStepCutoffVelocity
    rw [gradient, hh.fderiv_eq]
    simp [EuclideanSpace.perp]
  · filter_upwards [he] with y hy
    rw [stokesStepCutoffPressure, hB y hy, zero_mul, Pi.zero_apply]

/-- The physical body force vanishes in the inner ball and outside the
outer ball. Its support within the flow lies in the cutoff annulus. -/
theorem stokesStepCutoffForce_eq_zero (α : ℝ) {x : V} (hx : x ∈ stepDomain)
    (hr : ‖x‖ < 1 / 4 ∨ 1 / 2 < ‖x‖) : stokesStepCutoffForce α x = 0 := by
  rcases hr with hr | hr
  · obtain ⟨hu, hp⟩ := stepCutoff_eq_mode_nhds α ⟨hx, mem_ball_zero_iff.mpr hr⟩
    have hg : ∇ (stokesStepCutoffPressure α) x = ∇ (stokesStepCornerPressure α) x := by
      rw [gradient, hp.fderiv_eq]
      rfl
    rw [stokesStepCutoffForce, (laplacian_congr_nhds hu).eq_of_nhds, hg]
    exact (stokesStepCornerMode_stokesEquations α x hx).1
  · obtain ⟨hu, hp⟩ := stepCutoff_outer_nhds α hr
    have hg : ∇ (stokesStepCutoffPressure α) x = 0 := by
      rw [gradient, hp.fderiv_eq]
      simp
    rw [stokesStepCutoffForce, (laplacian_congr_nhds hu).eq_of_nhds, hg]
    simp [show (0 : V → V) = fun _ ↦ 0 from rfl]

private theorem stepDomain_ne_zero {x : V} (hx : x ∈ stepDomain) : x ≠ 0 := by
  intro h
  subst x
  exact hx.2 (by simp)

private theorem stepCutoffForce_continuousAt (α : ℝ) {x : V}
    (hx : x ∈ closure stepDomain) (hx₀ : x ≠ 0) :
    ContinuousAt (stokesStepCutoffForce α) x := by
  let u := stokesStepCutoffVelocity α
  let p := stokesStepCutoffPressure α
  have hu : ContDiffAt ℝ 3 u x := stepCutoffVelocity_contDiffAt α hx hx₀
  have hp : ContDiffAt ℝ 2 p x := stepCutoffPressure_contDiffAt α hx hx₀
  have hl : ContinuousAt (Δ u) x := by
    have he : Δ u = fun y ↦ ∑ i : Fin 2, fderiv ℝ (fderiv ℝ u) y (frame i) (frame i) := by
      funext y
      rw [laplacian_eq_iteratedFDeriv_orthonormalBasis u frame]
      simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [he]
    have hd := ((hu.fderiv_right (m := 2) (by decide)).fderiv_right (m := 1) le_rfl).continuousAt
    have hh (i : Fin 2) :
        ContinuousAt (fun y ↦ fderiv ℝ (fderiv ℝ u) y (frame i) (frame i)) x :=
      (hd.clm_apply continuousAt_const).clm_apply continuousAt_const
    simp only [Fin.sum_univ_two]
    exact (hh 0).add (hh 1)
  have hg : ContinuousAt (∇ p) x :=
    (toDual ℝ V).symm.continuous.continuousAt.comp
      (hp.fderiv_right (m := 1) le_rfl).continuousAt
  exact hl.neg.add hg

private def stepOuterCorner : Set V := closure stepDomain ∩ {x | 1 / 4 ≤ ‖x‖}

private theorem stepOuterCorner_compact : IsCompact stepOuterCorner :=
  (Metric.isBounded_ball.subset stepDomain_subset_ball).isCompact_closure.inter_right
    (isClosed_le continuous_const continuous_norm)

private theorem stepOuterCorner_ne_zero {x : V} (hx : x ∈ stepOuterCorner) : x ≠ 0 := by
  intro h
  have hh := hx.2
  change (1 / 4 : ℝ) ≤ ‖x‖ at hh
  rw [h, norm_zero] at hh
  norm_num at hh

private theorem stepCutoffAnnulus_bounds (α : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ stepOuterCorner,
      ‖stokesStepCutoffVelocity α x‖ ≤ C ∧ ‖fderiv ℝ (stokesStepCutoffVelocity α) x‖ ≤ C ∧
      ‖stokesStepCutoffPressure α x‖ ≤ C ∧ ‖stokesStepCutoffForce α x‖ ≤ C := by
  let g (x : V) := ‖stokesStepCutoffVelocity α x‖ + ‖fderiv ℝ (stokesStepCutoffVelocity α) x‖ +
    ‖stokesStepCutoffPressure α x‖ + ‖stokesStepCutoffForce α x‖
  have hg : ContinuousOn g stepOuterCorner := by
    intro x hx
    have h₀ := stepOuterCorner_ne_zero hx
    have hu : ContDiffAt ℝ 2 (stokesStepCutoffVelocity α) x :=
      stepCutoffVelocity_contDiffAt α hx.1 h₀
    have hp : ContDiffAt ℝ 1 (stokesStepCutoffPressure α) x :=
      stepCutoffPressure_contDiffAt α hx.1 h₀
    have hc : ContinuousAt g x := ((hu.continuousAt.norm.add
      (hu.fderiv_right (m := 1) le_rfl).continuousAt.norm).add hp.continuousAt.norm).add
      (stepCutoffForce_continuousAt α hx.1 h₀).norm
    exact hc.continuousWithinAt
  obtain ⟨C, hC⟩ := stepOuterCorner_compact.bddAbove_image hg
  refine ⟨max C 0, le_max_right _ _, fun x hx ↦ ?_⟩
  have hh : g x ≤ max C 0 := (hC ⟨x, hx, rfl⟩).trans (le_max_left _ _)
  have hu := norm_nonneg (stokesStepCutoffVelocity α x)
  have hd := norm_nonneg (fderiv ℝ (stokesStepCutoffVelocity α) x)
  have hp := norm_nonneg (stokesStepCutoffPressure α x)
  have hf := norm_nonneg (stokesStepCutoffForce α x)
  dsimp only [g] at hh
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-- The physical body force is square-integrable on the step. -/
theorem stokesStepCutoffForce_memLp (α : ℝ) :
    MemLp (stokesStepCutoffForce α) 2 μ[StepΩ] := by
  have : IsFiniteMeasure μ[StepΩ] := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono stepDomain_subset_ball).trans_lt measure_ball_lt_top⟩
  obtain ⟨C, hC, hh⟩ := stepCutoffAnnulus_bounds α
  have hcont : ContinuousOn (stokesStepCutoffForce α) stepDomain := fun x hx ↦
    (stepCutoffForce_continuousAt α (subset_closure hx) (stepDomain_ne_zero hx)).continuousWithinAt
  refine (memLp_const C).mono' (hcont.aestronglyMeasurable isOpen_stepDomain.measurableSet) ?_
  filter_upwards [ae_restrict_mem isOpen_stepDomain.measurableSet] with x hx
  by_cases h : ‖x‖ < 1 / 4
  · rw [stokesStepCutoffForce_eq_zero α hx (.inl h), norm_zero]
    exact hC
  · exact (hh x ⟨subset_closure hx, le_of_not_gt h⟩).2.2.2

private theorem stepCutoff_radial_bounds {α : ℝ} (hα : 0 < α) (hα₁ : α < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ stepDomain,
      ‖stokesStepCutoffVelocity α x‖ ≤ C * ‖x‖ ^ α ∧
      ‖fderiv ℝ (stokesStepCutoffVelocity α) x‖ ≤ C * ‖x‖ ^ (α - 1) ∧
      ‖stokesStepCutoffPressure α x‖ ≤ C * ‖x‖ ^ (α - 1) := by
  obtain ⟨A, hA, hAA⟩ := stokesStepCornerMode_radial_bounds α
  obtain ⟨B, hB, hBB⟩ := stepCutoffAnnulus_bounds α
  let a : ℝ := (1 / 4 : ℝ) ^ α
  let b : ℝ := (7 : ℝ) ^ (α - 1)
  have ha : 0 < a := Real.rpow_pos_of_pos (by norm_num) _
  have hb : 0 < b := Real.rpow_pos_of_pos (by norm_num) _
  let C := A + B / a + B / b
  have haB := div_nonneg hB ha.le
  have hbB := div_nonneg hB hb.le
  have hCA : A ≤ C := by dsimp only [C]; linarith
  have hCa : B / a ≤ C := by dsimp only [C]; linarith
  have hCb : B / b ≤ C := by dsimp only [C]; linarith
  refine ⟨C, hA.trans hCA, fun x hx ↦ ?_⟩
  by_cases h : ‖x‖ < 1 / 4
  · obtain ⟨hu, hp⟩ := stepCutoff_eq_mode_nhds α ⟨hx, mem_ball_zero_iff.mpr h⟩
    obtain ⟨h₁, h₂, h₃⟩ := hAA x (stepDomain_subset_stokesStepCornerCone hx)
    rw [hu.eq_of_nhds, hu.fderiv_eq, hp.eq_of_nhds]
    exact ⟨h₁.trans (mul_le_mul_of_nonneg_right hCA (Real.rpow_nonneg (norm_nonneg _) _)),
      h₂.trans (mul_le_mul_of_nonneg_right hCA (Real.rpow_nonneg (norm_nonneg _) _)),
      h₃.trans (mul_le_mul_of_nonneg_right hCA (Real.rpow_nonneg (norm_nonneg _) _))⟩
  · have hlow := le_of_not_gt h
    have hr : 0 < ‖x‖ := norm_pos_iff.mpr (stepDomain_ne_zero hx)
    have hhi : ‖x‖ ≤ 7 := (mem_ball_zero_iff.mp (stepDomain_subset_ball hx)).le
    have hla : a ≤ ‖x‖ ^ α := Real.rpow_le_rpow (by norm_num) hlow hα.le
    have hlb : b ≤ ‖x‖ ^ (α - 1) :=
      Real.rpow_le_rpow_of_nonpos hr hhi (sub_nonpos.mpr hα₁.le)
    obtain ⟨h₁, h₂, h₃, _⟩ := hBB x ⟨subset_closure hx, hlow⟩
    have ha' : B ≤ C * ‖x‖ ^ α := ((div_le_iff₀ ha).mp hCa).trans
      (mul_le_mul_of_nonneg_left hla (hA.trans hCA))
    have hb' : B ≤ C * ‖x‖ ^ (α - 1) := ((div_le_iff₀ hb).mp hCb).trans
      (mul_le_mul_of_nonneg_left hlb (hA.trans hCA))
    exact ⟨h₁.trans ha', h₂.trans hb', h₃.trans hb'⟩

/-- The cutoff field has finite velocity energy and square-integrable pressure. -/
theorem stokesStepCutoff_memH1_pressure_memLp {α : ℝ} (hα : 0 < α) (hα₁ : α < 1) :
    (∃ u : StokesVelocity StepΩ, ∀ j, fn (u j) =ᵐ[μ[StepΩ]]
      fun x ↦ stokesStepCutoffVelocity α x j) ∧ MemLp (stokesStepCutoffPressure α) 2 μ[StepΩ] := by
  obtain ⟨C, _, hC⟩ := stepCutoff_radial_bounds hα hα₁
  have hu : ContDiffOn ℝ 1 (stokesStepCutoffVelocity α) stepDomain := fun x hx ↦
    (stepCutoffVelocity_contDiffAt α (subset_closure hx) (stepDomain_ne_zero hx)).contDiffWithinAt
  have hp : ContinuousOn (stokesStepCutoffPressure α) stepDomain := fun x hx ↦
    ((stepCutoffPressure_contDiffAt (n := 1) α
      (subset_closure hx) (stepDomain_ne_zero hx)).continuousAt).continuousWithinAt
  constructor
  · have hscalar (j : Fin 2) :
        ∃ u : SobolevEuclidean 2 1 2 StepΩ,
          fn u =ᵐ[μ[StepΩ]] fun x ↦ stokesStepCutoffVelocity α x j := by
      refine existsH1_of_radial_bounds (C := C) hα stepDomain_subset_ball
        ((EuclideanSpace.proj j : V →L[ℝ] ℝ).contDiff.comp_contDiffOn hu) fun x hx ↦ ?_
      refine ⟨(PiLp.norm_apply_le _ _).trans (hC x hx).1, fun i ↦ ?_⟩
      have hd := (hu.differentiableOn one_ne_zero x hx).differentiableAt
        (isOpen_stepDomain.mem_nhds hx)
      have he : fderiv ℝ (fun y ↦ stokesStepCutoffVelocity α y j) x =
          (EuclideanSpace.proj j).comp (fderiv ℝ (stokesStepCutoffVelocity α) x) :=
        ((EuclideanSpace.proj j : V →L[ℝ] ℝ).hasFDerivAt.comp x hd.hasFDerivAt).fderiv
      have hn : ‖(EuclideanSpace.single i (1 : ℝ) : V)‖ = 1 := by simp
      rw [he]
      change ‖fderiv ℝ (stokesStepCutoffVelocity α) x (EuclideanSpace.single i 1) j‖ ≤ _
      exact (PiLp.norm_apply_le _ _).trans
        (((fderiv ℝ (stokesStepCutoffVelocity α) x).le_opNorm
          (EuclideanSpace.single i 1)).trans (by rw [hn, mul_one]; exact (hC x hx).2.1))
    choose u hu using hscalar
    exact ⟨WithLp.toLp 2 u, hu⟩
  · have hμ : μ[StepΩ] ≤ volume.restrict (Metric.ball (0 : V) 7) :=
      Measure.restrict_mono stepDomain_subset_ball le_rfl
    have hα₂ : -(2 : ℝ) < (α - 1) * 2 := by linarith
    refine (((memLp_norm_rpow_ball (N := 2) (by decide) (s := α - 1)
      (by simpa using hα₂) 7).mono_measure hμ).const_mul C).mono'
      (hp.aestronglyMeasurable isOpen_stepDomain.measurableSet) ?_
    filter_upwards [ae_restrict_mem isOpen_stepDomain.measurableSet] with x hx
    exact (hC x hx).2.2

private theorem gradient_coord (f : V → ℝ) (x : V) (i : Fin 2) :
    (∇ f x) i = fderiv ℝ f x (EuclideanSpace.single i 1) := by
  calc
    _ = ⟪∇ f x, EuclideanSpace.single i 1⟫_ℝ := by
      simp only [EuclideanSpace.inner_single_right, starRingEnd_apply, star_trivial, one_mul]
    _ = _ := inner_gradient_left

/-- Cutting off the stream leaves the physical velocity divergence zero. -/
theorem stokesStepCutoff_stokesEquations (α : ℝ) :
    StokesEquations stepDomain (stokesStepCutoffVelocity α) (stokesStepCutoffPressure α)
      (stokesStepCutoffForce α) := by
  intro x hx
  refine ⟨rfl, ?_⟩
  let f : V → ℝ := fun y ↦ stokesStepCornerBump y * stokesStepCornerStream α y
  let e (i : Fin 2) : V := EuclideanSpace.single i 1
  have hf : ContDiffAt ℝ 2 f x := stepCutoffStream_contDiffAt α (subset_closure hx)
    (stepDomain_ne_zero hx)
  have hdf := (hf.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have h0 : (fun y ↦ stokesStepCutoffVelocity α y 0) = fun y ↦ fderiv ℝ f y (e 1) :=
    funext fun y ↦ gradient_coord f y 1
  have h1 : (fun y ↦ stokesStepCutoffVelocity α y 1) = fun y ↦ -fderiv ℝ f y (e 0) :=
    funext fun y ↦ congrArg Neg.neg (gradient_coord f y 0)
  have hd (i j : Fin 2) :
      fderiv ℝ (fun y ↦ fderiv ℝ f y (e j)) x (e i) = fderiv ℝ (fderiv ℝ f) x (e i) (e j) := by
    rw [fderiv_clm_apply hdf (differentiableAt_const _)]
    simp
  have huv : DifferentiableAt ℝ (stokesStepCutoffVelocity α) x :=
    (stepCutoffVelocity_contDiffAt (n := 1) α (subset_closure hx)
      (stepDomain_ne_zero hx)).differentiableAt one_ne_zero
  rw [planarDivergence_eq huv, h0, h1]
  change fderiv ℝ (fun y ↦ fderiv ℝ f y (e 1)) x (e 0) +
    fderiv ℝ (fun y ↦ -fderiv ℝ f y (e 0)) x (e 1) = 0
  rw [fderiv_fun_neg, neg_apply, hd, hd, hf.isSymmSndFDerivAt (by simp) (e 0) (e 1),
    add_neg_cancel]

private theorem stepCutoff_component_contDiff {n : ℕ∞} (α : ℝ) (i : Fin 2) :
    ContDiffOn ℝ n (fun x ↦ stokesStepCutoffVelocity α x i) stepDomain := by
  have hu : ContDiffOn ℝ n (stokesStepCutoffVelocity α) stepDomain := fun x hx ↦
    (stepCutoffVelocity_contDiffAt α (subset_closure hx) (stepDomain_ne_zero hx)).contDiffWithinAt
  exact (EuclideanSpace.proj i : V →L[ℝ] ℝ).contDiff.comp_contDiffOn hu

private theorem stepCutoff_weakDivergence (α : ℝ) (u : StokesVelocity StepΩ)
    (hu : ∀ i, fn (u i) =ᵐ[μ[StepΩ]] fun x ↦ stokesStepCutoffVelocity α x i) :
    stokesDivergence StepΩ u = 0 := by
  rw [stokesDivergence_apply]
  have hd (i : Fin 2) :=
    SobolevEuclidean.weakDeriv_single_ae_eq (u i) (hu i)
      ((stepCutoff_component_contDiff (n := 1) α i).hasWeakIteratedLineDerivOn_single StepΩ i)
  apply Lp.ext
  filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun i ↦ weakDeriv (u i) (MultiIndexLE.single i)),
    hd 0, hd 1, Lp.coeFn_zero ℝ 2 μ[StepΩ], ae_restrict_mem isOpen_stepDomain.measurableSet]
    with x hx h₀ h₁ hz hxΩ
  simp only [Fin.sum_univ_two, Pi.add_apply] at hx
  rw [Fin.sum_univ_two, hx, h₀, h₁, hz, Pi.zero_apply]
  have hu₁ := (stepCutoffVelocity_contDiffAt (n := 1) α (subset_closure hxΩ)
    (stepDomain_ne_zero hxΩ)).differentiableAt one_ne_zero
  exact (planarDivergence_eq hu₁).symm.trans (stokesStepCutoff_stokesEquations α x hxΩ).2

private theorem stepCutoff_scalarMomentum_test (α : ℝ) (i : Fin 2)
    (u v : SobolevEuclidean 2 1 2 StepΩ) (p f : Lp ℝ 2 μ[StepΩ])
    (hu : fn u =ᵐ[μ[StepΩ]] fun x ↦ stokesStepCutoffVelocity α x i)
    (hp : (p : V → ℝ) =ᵐ[μ[StepΩ]] stokesStepCutoffPressure α)
    (hf : (f : V → ℝ) =ᵐ[μ[StepΩ]] fun x ↦ stokesStepCutoffForce α x i)
    (φ : 𝓓(StepΩ, ℝ)) (hv : fn v =ᵐ[μ[StepΩ]] φ) :
    Elliptic.dirichletForm StepΩ u v - ⟪p, weakDeriv v (MultiIndexLE.single i)⟫_ℝ =
      Elliptic.load StepΩ f v := by
  let w : V → ℝ := fun x ↦ stokesStepCutoffVelocity α x i
  let P := stokesStepCutoffPressure α
  let d (j : Fin 2) (g : V → ℝ) := fun x ↦ fderiv ℝ g x (EuclideanSpace.single j 1)
  have hw : ContDiffOn ℝ 2 w stepDomain := stepCutoff_component_contDiff α i
  have hP : ContDiffOn ℝ 1 P stepDomain := fun x hx ↦
    (stepCutoffPressure_contDiffAt α (subset_closure hx) (stepDomain_ne_zero hx)).contDiffWithinAt
  have hdw (j : Fin 2) : ContDiffOn ℝ 1 (d j w) stepDomain :=
    (hw.fderiv_of_isOpen isOpen_stepDomain le_rfl).clm_apply contDiffOn_const
  have hvD (j : Fin 2) :=
    SobolevEuclidean.weakDeriv_single_ae_eq_fderiv v (φ.contDiff.of_le (by simp)) hv j
  have huD (j : Fin 2) :=
    SobolevEuclidean.weakDeriv_single_ae_eq u hu
      ((hw.of_le (by decide)).hasWeakIteratedLineDerivOn_single StepΩ j)
  have hA (j : Fin 2) :
      ⟪weakDeriv u (MultiIndexLE.single j), weakDeriv v (MultiIndexLE.single j)⟫_ℝ =
        -(∫ x in stepDomain, φ x * d j (d j w) x) := by
    rw [L2.inner_eq_integral_mul]
    calc
      _ = ∫ x in stepDomain, d j (φ : V → ℝ) x * d j w x := by
        apply integral_congr_ae
        filter_upwards [huD j, hvD j] with x hx hy
        rw [hx, hy, mul_comm]
      _ = _ := (hdw j).hasWeakIteratedLineDerivOn_single StepΩ j
        |>.integral_smul_eq_of_contDiff_one (φ.contDiff.of_le (by simp))
          φ.hasCompactSupport φ.tsupport_subset
  have hB :
      ⟪p, weakDeriv v (MultiIndexLE.single i)⟫_ℝ = -(∫ x in stepDomain, φ x * d i P x) := by
    rw [L2.inner_eq_integral_mul]
    calc
      _ = ∫ x in stepDomain, d i (φ : V → ℝ) x * P x := by
        apply integral_congr_ae
        filter_upwards [hp, hvD i] with x hx hy
        rw [hx, hy, mul_comm]
      _ = _ := hP.hasWeakIteratedLineDerivOn_single StepΩ i
        |>.integral_smul_eq_of_contDiff_one (φ.contDiff.of_le (by simp))
          φ.hasCompactSupport φ.tsupport_subset
  have hLC (j : Fin 2) : Integrable (fun x ↦ φ x * d j (d j w) x) μ[StepΩ] :=
    ((hdw j).hasWeakIteratedLineDerivOn_single StepΩ j |>.integrable_smul_weakDeriv φ).restrict
  have hLP : Integrable (fun x ↦ φ x * d i P x) μ[StepΩ] :=
    (hP.hasWeakIteratedLineDerivOn_single StepΩ i |>.integrable_smul_weakDeriv φ).restrict
  have hforce (x : V) (hx : x ∈ stepDomain) :
      stokesStepCutoffForce α x i = -(d 0 (d 0 w) x + d 1 (d 1 w) x) + d i P x := by
    have hh : ContDiffAt ℝ 2 (stokesStepCutoffVelocity α) x :=
      stepCutoffVelocity_contDiffAt α (subset_closure hx) (stepDomain_ne_zero hx)
    have hl : (Δ (stokesStepCutoffVelocity α) x) i = Δ w x :=
      (hh.laplacian_CLM_comp_left (l := EuclideanSpace.proj i)).symm
    change -(Δ (stokesStepCutoffVelocity α) x) i + (∇ P x) i = _
    rw [hl, gradient_coord, Elliptic.laplacian_eq_sum_fderiv_fderiv StepΩ hw hx,
      Fin.sum_univ_two]
  have hload : Elliptic.load StepΩ f v =
      -(∫ x in stepDomain, φ x * d 0 (d 0 w) x) -
        (∫ x in stepDomain, φ x * d 1 (d 1 w) x) + ∫ x in stepDomain, φ x * d i P x := by
    rw [Elliptic.load_apply]
    have he : (∫ x in stepDomain, f x * fn v x) =
        ∫ x in stepDomain, φ x * (-(d 0 (d 0 w) x + d 1 (d 1 w) x) + d i P x) := by
      apply integral_congr_ae
      filter_upwards [hf, hv, ae_restrict_mem isOpen_stepDomain.measurableSet] with x hx hy hxΩ
      rw [hx, hy, hforce x hxΩ, mul_comm]
    change (∫ x in stepDomain, f x * fn v x) = _
    rw [he]
    simp only [neg_add, mul_add, mul_neg]
    let g (j : Fin 2) := fun x ↦ φ x * d j (d j w) x
    let G := fun x ↦ φ x * d i P x
    change (∫ x, ((-g 0 + -g 1) + G) x ∂μ[StepΩ]) = _
    have hg₀ : Integrable (g 0) μ[StepΩ] := hLC 0
    have hg₁ : Integrable (g 1) μ[StepΩ] := hLC 1
    have hG : Integrable G μ[StepΩ] := hLP
    calc
      _ = (∫ x, (-g 0 + -g 1) x ∂μ[StepΩ]) + ∫ x, G x ∂μ[StepΩ] :=
        integral_add (hg₀.neg.add hg₁.neg) hG
      _ = _ := by
        have he := integral_add hg₀.neg hg₁.neg
        change (∫ x, (-g 0 + -g 1) x ∂μ[StepΩ]) =
          (∫ x, (-g 0) x ∂μ[StepΩ]) + ∫ x, (-g 1) x ∂μ[StepΩ] at he
        rw [he]
        simp only [Pi.neg_apply, integral_neg, sub_eq_add_neg]
        rfl
  rw [Elliptic.dirichletForm_apply_inner, Fin.sum_univ_two, hA 0, hA 1, hB, hload]
  ring

private theorem stepCutoff_scalarMomentum (α : ℝ) (i : Fin 2)
    (u v : SobolevEuclidean 2 1 2 StepΩ) (p f : Lp ℝ 2 μ[StepΩ])
    (hu : fn u =ᵐ[μ[StepΩ]] fun x ↦ stokesStepCutoffVelocity α x i)
    (hp : (p : V → ℝ) =ᵐ[μ[StepΩ]] stokesStepCutoffPressure α)
    (hf : (f : V → ℝ) =ᵐ[μ[StepΩ]] fun x ↦ stokesStepCutoffForce α x i)
    (hv : v ∈ SobolevEuclideanZero 2 1 2 StepΩ) :
    Elliptic.dirichletForm StepΩ u v - ⟪p, weakDeriv v (MultiIndexLE.single i)⟫_ℝ =
      Elliptic.load StepΩ f v := by
  let L : SobolevEuclidean 2 1 2 StepΩ →L[ℝ] ℝ :=
    Elliptic.dirichletForm StepΩ u -
      (innerSL ℝ p).comp (weakDerivL ℝ basis 1 2 StepΩ volume (MultiIndexLE.single i)) -
      Elliptic.load StepΩ f
  obtain ⟨w, φ, hφ, hw⟩ := SobolevMultiIndexZero.exists_seq_testFunction_tendsto hv
  have hw₀ (n : ℕ) : L (w n) = 0 := sub_eq_zero.mpr
    (stepCutoff_scalarMomentum_test α i u (w n) p f hu hp hf (φ n) (hφ n))
  have hL : L v = 0 := tendsto_nhds_unique ((L.continuous.tendsto v).comp hw)
    (tendsto_const_nhds.congr' (Eventually.of_forall fun n ↦ (hw₀ n).symm))
  exact sub_eq_zero.mp hL

private theorem stepCutoffForce_component_memLp (α : ℝ) (i : Fin 2) :
    MemLp (fun x ↦ stokesStepCutoffForce α x i) 2 μ[StepΩ] := by
  have hc : ContinuousOn (stokesStepCutoffForce α) stepDomain := fun x hx ↦
    (stepCutoffForce_continuousAt α (subset_closure hx) (stepDomain_ne_zero hx)).continuousWithinAt
  have hci := (EuclideanSpace.proj i : V →L[ℝ] ℝ).continuous.comp_continuousOn hc
  refine (stokesStepCutoffForce_memLp α).norm.mono'
    (hci.aestronglyMeasurable isOpen_stepDomain.measurableSet) ?_
  exact Eventually.of_forall fun x ↦ PiLp.norm_apply_le (stokesStepCutoffForce α x) i

/-- A manufactured finite-energy solution of the physical weak Stokes equations
on the step. The load is the (L^2) body force of the cutoff pair, and the
identity holds for all conforming homogeneous Dirichlet test velocities. -/
theorem stokesStepCutoff_weakSolution {α : ℝ} (hα : 0 < α) (hα₁ : α < 1) :
    ∃ (u : StokesVelocity StepΩ) (p : StokesPressure StepΩ) (f : Fin 2 → StokesPressure StepΩ),
      (∀ i, fn (u i) =ᵐ[μ[StepΩ]] fun x ↦ stokesStepCutoffVelocity α x i) ∧
      (∀ i, fn (u i) =ᵐ[μ[stepDomain ∩ Metric.ball (0 : V) (1 / 4)]]
        fun x ↦ stokesStepCornerVelocity α x i) ∧
      ((p : V → ℝ) =ᵐ[μ[StepΩ]] stokesStepCutoffPressure α) ∧
      (∀ i, (f i : V → ℝ) =ᵐ[μ[StepΩ]] fun x ↦ stokesStepCutoffForce α x i) ∧
      stokesDivergence StepΩ u = 0 ∧
      ∀ v : StokesVelocity StepΩ, (∀ i, v i ∈ SobolevEuclideanZero 2 1 2 StepΩ) →
        stokesVelocityForm StepΩ u v - stokesPressureForm StepΩ p v =
          ∑ i, Elliptic.load StepΩ (f i) (v i) := by
  obtain ⟨⟨u, hu⟩, hp⟩ := stokesStepCutoff_memH1_pressure_memLp hα hα₁
  let p := hp.toLp _
  let f (i : Fin 2) := (stepCutoffForce_component_memLp α i).toLp _
  have hf (i : Fin 2) : (f i : V → ℝ) =ᵐ[μ[StepΩ]] fun x ↦ stokesStepCutoffForce α x i :=
    (stepCutoffForce_component_memLp α i).coeFn_toLp
  have hlocal (i : Fin 2) : fn (u i) =ᵐ[μ[stepDomain ∩ Metric.ball (0 : V) (1 / 4)]]
      fun x ↦ stokesStepCornerVelocity α x i := by
    have hμ : μ[stepDomain ∩ Metric.ball (0 : V) (1 / 4)] ≤ μ[StepΩ] :=
      Measure.restrict_mono inter_subset_left le_rfl
    filter_upwards [ae_mono hμ (hu i),
      ae_restrict_mem (isOpen_stepDomain.inter Metric.isOpen_ball).measurableSet] with x hx hxΩ
    exact hx.trans (congrArg (fun w : V ↦ w i) (stokesStepCutoffVelocity_eq_mode α hxΩ))
  refine ⟨u, p, f, hu, hlocal, hp.coeFn_toLp, hf, stepCutoff_weakDivergence α u hu, fun v hv ↦ ?_⟩
  have hpressure :
      stokesPressureForm StepΩ p v = ∑ i, ⟪p, weakDeriv (v i) (MultiIndexLE.single i)⟫_ℝ := by
    change ⟪p, stokesDivergence StepΩ v⟫_ℝ = _
    rw [stokesDivergence_apply, inner_sum]
  rw [stokesVelocityForm_apply, hpressure, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ ↦
    stepCutoff_scalarMomentum α i (u i) (v i) p (f i) (hu i) hp.coeFn_toLp (hf i) (hv i)

private theorem stepPolar_repr (x : V) :
    Curvilinear.polarPoint frame ‖x‖ (stepComplex x).arg = x := by
  let θ := (stepComplex x).arg
  have he : stepComplex (Curvilinear.polarPoint frame ‖x‖ θ) =
      (‖x‖ : ℂ) * (Complex.cos (θ : ℂ) + Complex.sin (θ : ℂ) * Complex.I) := by
    apply Complex.ext <;>
      simp [stepComplex_re, stepComplex_im, Curvilinear.polarPoint,
        EuclideanSpace.basisFun_apply, Complex.mul_re, Complex.mul_im]
  apply stepComplex.injective
  rw [he, ← stepComplex.norm_map x]
  exact Complex.norm_mul_cos_add_sin_mul_I _

private theorem stepCornerStream_velocity_on_closure (α : ℝ) {x : V}
    (hx : x ∈ closure stepDomain) (hx₀ : x ≠ 0) :
    stokesStepCornerVelocity α x = EuclideanSpace.perp (∇ (stokesStepCornerStream α) x) := by
  let R := stokesStepCornerRotation
  obtain ⟨hu, _, hs⟩ := stokesCornerMode_contDiffAt_of_slit α (stepClosure_slit hx hx₀)
  have hu' : ContinuousAt (stokesStepCornerVelocity α) x :=
    R.symm.continuous.continuousAt.comp (hu.continuousAt.comp R.continuous.continuousAt)
  have hs' : ContDiffAt ℝ 2 (stokesStepCornerStream α) x :=
    (hs.of_le (by simp)).comp x R.contDiff.contDiffAt
  have hg : ContinuousAt (∇ (stokesStepCornerStream α)) x :=
    (toDual ℝ V).symm.continuous.continuousAt.comp (hs'.fderiv_right (m := 1) le_rfl).continuousAt
  have hright : ContinuousAt (EuclideanSpace.perp ∘ ∇ (stokesStepCornerStream α)) x :=
    (stepPerp_contDiff (n := 1)).continuous.continuousAt.comp hg
  have : (𝓝[stepDomain] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hx
  have he : stokesStepCornerVelocity α =ᶠ[𝓝[stepDomain] x]
      EuclideanSpace.perp ∘ ∇ (stokesStepCornerStream α) := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact stokesStepCornerStream_velocity α (stepDomain_subset_stokesStepCornerCone hy)
  have hrt : Tendsto (EuclideanSpace.perp ∘ ∇ (stokesStepCornerStream α)) (𝓝[stepDomain] x)
      (𝓝 (EuclideanSpace.perp (∇ (stokesStepCornerStream α) x))) := hright.continuousWithinAt
  exact tendsto_nhds_unique hu'.continuousWithinAt (hrt.congr' he.symm)

private theorem stepCutoff_noSlip_nonzero {α : ℝ}
    (ha : Real.sin (2 * (3 * Real.pi / 4) * α) = α) {x : V}
    (hx : x ∈ frontier stepDomain) (hx₀ : x ≠ 0) :
    stokesStepCutoffVelocity α x = 0 := by
  by_cases hr : 1 / 2 < ‖x‖
  · exact (stepCutoff_outer_nhds α hr).1.eq_of_nhds
  have hcl : x ∈ closure stepDomain := frontier_subset_closure hx
  have hcoord (i : Fin 2) : |x i| ≤ 1 / 2 := (PiLp.norm_apply_le x i).trans (le_of_not_gt hr)
  have hpos : ¬ (0 < x 0 ∨ 0 < x 1) := by
    intro h
    have hs : x ∈ stepDomain := by
      have h₀ := abs_le.mp (hcoord 0)
      have h₁ := abs_le.mp (hcoord 1)
      refine ⟨⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩, ?_⟩
      exact fun h' ↦ h.elim (fun h₀ ↦ (not_lt_of_ge h'.1) h₀)
        (fun h₁ ↦ (not_lt_of_ge h'.2) h₁)
    exact (isOpen_stepDomain.frontier_eq ▸ hx).2 hs
  let R := stokesStepCornerRotation
  let r := ‖R x‖
  have hR₀ : R x ≠ 0 := fun h ↦ hx₀ (R.injective (h.trans (map_zero R).symm))
  have hR : 0 < r := norm_pos_iff.mpr hR₀
  have hθ := stepRotation_arg_wall hx₀ (stepClosure_negative_wall hcl hx₀ hpos)
  have hp := stepPolar_repr (R x)
  obtain ⟨ha₀, ha₁, _, _⟩ := stokesCornerAngular_clamped ha
  obtain ⟨hu₀, hu₁⟩ := stokesCornerVelocity_noSlip ha hR
  have huv : stokesCornerVelocity α (R x) = 0 := by
    rcases hθ with h | h <;> rw [h] at hp
    · rwa [← hp]
    · rwa [← hp]
  have hψ : stokesStepCornerStream α x = 0 := by
    change ‖stepComplex (R x)‖ ^ (α + 1) * stokesCornerAngular α (stepComplex (R x)).arg = 0
    rcases hθ with h | h <;> rw [h]
    · rw [ha₁, mul_zero]
    · rw [ha₀, mul_zero]
  have hu : stokesStepCornerVelocity α x = 0 := by
    change R.symm (stokesCornerVelocity α (R x)) = 0
    rw [huv, map_zero]
  have hgrad : ∇ (stokesStepCornerStream α) x = 0 := by
    apply norm_eq_zero.mp
    rw [← EuclideanSpace.norm_perp, ← stepCornerStream_velocity_on_closure α hcl hx₀, hu, norm_zero]
  have hD : fderiv ℝ (stokesStepCornerStream α) x = 0 := by
    ext v
    rw [← inner_gradient_left, hgrad, inner_zero_left]
    rfl
  have hs : DifferentiableAt ℝ (stokesStepCornerStream α) x := by
    have h := (stokesCornerMode_contDiffAt_of_slit α (stepClosure_slit hcl hx₀)).2.2
    exact (h.differentiableAt (by simp)).comp x R.differentiableAt
  unfold stokesStepCutoffVelocity gradient
  rw [fderiv_fun_mul (stokesStepCornerBump.contDiff.differentiable one_ne_zero x) hs, hD, hψ]
  simp [EuclideanSpace.perp]

private def stepCutoffContinuousRep (α : ℝ) (x : V) : V :=
  if x = 0 then 0 else stokesStepCutoffVelocity α x

private theorem stepCutoffContinuousRep_continuousOn {α : ℝ} (hα : 0 < α) (hα₁ : α < 1) :
    ContinuousOn (stepCutoffContinuousRep α) (closure stepDomain) := by
  intro x hx
  by_cases hx₀ : x = 0
  · subst x
    obtain ⟨C, hC, h⟩ := stepCutoff_radial_bounds hα hα₁
    have hbound (y : V) (hy : y ∈ closure stepDomain) :
        ‖stepCutoffContinuousRep α y‖ ≤ C * ‖y‖ ^ α := by
      by_cases hy₀ : y = 0
      · simp [stepCutoffContinuousRep, hy₀, Real.zero_rpow hα.ne']
      · have : (𝓝[stepDomain] y).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hy
        have hcu := (stepCutoffVelocity_contDiffAt (n := 1) α hy hy₀).continuousAt.norm
        have hcv : ContinuousAt (fun z : V ↦ C * ‖z‖ ^ α) y :=
          continuousAt_const.mul (continuous_norm.continuousAt.rpow_const (.inr hα.le))
        have hb : ∀ᶠ z in 𝓝[stepDomain] y, ‖stokesStepCutoffVelocity α z‖ ≤ C * ‖z‖ ^ α := by
          filter_upwards [self_mem_nhdsWithin] with z hz
          exact (h z hz).1
        rw [stepCutoffContinuousRep, ite_eq_right hy₀]
        exact le_of_tendsto_of_tendsto hcu.continuousWithinAt hcv.continuousWithinAt hb
    have hcv : Tendsto (fun y : V ↦ C * ‖y‖ ^ α) (𝓝[closure stepDomain] 0) (𝓝 0) := by
      have hcc : ContinuousAt (fun y : V ↦ C * ‖y‖ ^ α) 0 :=
        continuousAt_const.mul (continuous_norm.continuousAt.rpow_const (.inr hα.le))
      have ht : Tendsto (fun y : V ↦ C * ‖y‖ ^ α) (𝓝[closure stepDomain] 0)
          (𝓝 (C * ‖(0 : V)‖ ^ α)) := hcc.continuousWithinAt
      simpa only [norm_zero, Real.zero_rpow hα.ne', mul_zero] using ht
    have hb : ∀ᶠ y in 𝓝[closure stepDomain] (0 : V),
        ‖stepCutoffContinuousRep α y‖ ≤ C * ‖y‖ ^ α := by
      filter_upwards [self_mem_nhdsWithin] with y hy
      exact hbound y hy
    have hn := squeeze_zero' (f := fun y ↦ ‖stepCutoffContinuousRep α y‖)
      (Eventually.of_forall fun _ ↦ norm_nonneg _) hb hcv
    change Tendsto (stepCutoffContinuousRep α) (𝓝[closure stepDomain] 0)
      (𝓝 (stepCutoffContinuousRep α 0))
    rw [show stepCutoffContinuousRep α 0 = 0 by simp [stepCutoffContinuousRep]]
    exact tendsto_zero_iff_norm_tendsto_zero.mpr hn
  · have he : stepCutoffContinuousRep α =ᶠ[𝓝 x] stokesStepCutoffVelocity α := by
      filter_upwards [isClosed_singleton.isOpen_compl.mem_nhds (show x ∈ ({0} : Set V)ᶜ from hx₀)]
        with y hy
      exact ite_eq_right hy
    exact ((stepCutoffVelocity_contDiffAt (n := 1) α hx hx₀).continuousAt.congr_of_eventuallyEq
      he).continuousWithinAt

/-- For a clamped exponent, the cutoff velocity has homogeneous Dirichlet
trace on the whole step boundary. -/
theorem stokesStepCutoff_memH1Zero {α : ℝ} (hα : 0 < α) (hα₁ : α < 1)
    (hroot : Real.sin (2 * (3 * Real.pi / 4) * α) = α) (u : StokesVelocity StepΩ)
    (hu : ∀ i, fn (u i) =ᵐ[μ[StepΩ]] fun x ↦ stokesStepCutoffVelocity α x i) :
    ∀ i, u i ∈ SobolevEuclideanZero 2 1 2 StepΩ := by
  intro i
  refine SobolevEuclideanZero.mem_of_continuousOn_closure_of_eqOn_frontier ENNReal.ofNat_ne_top
    (u i) (ũ := fun x ↦ stepCutoffContinuousRep α x i) ?_ ?_ ?_
  · (refine (hu i).trans ?_)
    filter_upwards [ae_restrict_mem isOpen_stepDomain.measurableSet] with x hx
    simp only [stepCutoffContinuousRep, ite_eq_right (stepDomain_ne_zero hx)]
  · exact (EuclideanSpace.proj i).continuous.comp_continuousOn
      (stepCutoffContinuousRep_continuousOn hα hα₁)
  · intro x hx
    change stepCutoffContinuousRep α x i = 0
    by_cases h : x = 0
    · simp [stepCutoffContinuousRep, h]
    · simp [stepCutoffContinuousRep, h, stepCutoff_noSlip_nonzero hroot hx h]

set_option maxHeartbeats 800000 in
-- Specialize the weak solution and the fitted energy bound to the same corner root.
/-- A homogeneous Dirichlet manufactured Stokes solution on the actual fitted
step exhibits the corner lower bound. Its physical body force is the cutoff
force, which vanishes off the annulus. -/
theorem remark_3_10_step_manufactured_corner :
    ∃ α : ℝ, 1 / 2 < α ∧ α < 5 / 9 ∧ Real.sin (2 * (3 * Real.pi / 4) * α) = α ∧
      ∃ (u : StokesVelocity StepΩ) (p : StokesPressure StepΩ) (f : Fin 2 → StokesPressure StepΩ),
        (∀ i, u i ∈ SobolevEuclideanZero 2 1 2 StepΩ) ∧
        (∀ i, (f i : V → ℝ) =ᵐ[μ[StepΩ]] fun x ↦ stokesStepCutoffForce α x i) ∧
        stokesDivergence StepΩ u = 0 ∧
        (∀ v : StokesVelocity StepΩ, (∀ i, v i ∈ SobolevEuclideanZero 2 1 2 StepΩ) →
          stokesVelocityForm StepΩ u v - stokesPressureForm StepΩ p v =
            ∑ i, Elliptic.load StepΩ (f i) (v i)) ∧
        ∃ j : Fin 2, ∀ k : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ v : ℕ → StokesVelocity StepΩ,
          (∀ᶠ m in atTop, ∃ q : restrictTotalDegree (Fin 2) ℝ k,
            fn (v m j) =ᵐ[μ[stokesStepWidth m • (K₀ : Set V)]]
              fun x ↦ evalBasis basis q.1 ((stokesStepWidth m)⁻¹ • x)) →
          (∀ᶠ m in atTop, c * stokesStepWidth m ^ α ≤
            Real.sqrt (stokesVelocityForm StepΩ (u - v m) (u - v m))) ∧
          ¬ (fun m ↦ Real.sqrt (stokesVelocityForm StepΩ (u - v m) (u - v m))) =O[atTop]
            stokesStepWidth := by
  obtain ⟨α, hlo, hhi, hroot⟩ := stokesCornerExponent_exists
  have hα : 0 < α := by linarith
  have hα₁ : α < 1 := by linarith
  obtain ⟨u, p, f, hu, hlocal, _, hf, hdiv, hweak⟩ := stokesStepCutoff_weakSolution hα hα₁
  exact ⟨α, hlo, hhi, hroot, u, p, f, stokesStepCutoff_memH1Zero hα hα₁ hroot u hu,
    hf, hdiv, hweak,
    remark_3_10_step_exact_corner_mode_lower hα hα₁ u (ε := 1 / 4) (by norm_num) hlocal⟩

/-- The physical cutoff velocity and pressure equal the original pair locally in the inner patch. -/
theorem stokesStepCutoff_eq_mode_nhds (α : ℝ) {x : V}
    (hx : x ∈ stepDomain ∩ Metric.ball (0 : V) (1 / 4)) :
    stokesStepCutoffVelocity α =ᶠ[𝓝 x] stokesStepCornerVelocity α ∧
      stokesStepCutoffPressure α =ᶠ[𝓝 x] stokesStepCornerPressure α :=
  stepCutoff_eq_mode_nhds α hx

/-- Both cutoff fields are smooth up to the closed physical step away from its vertex. -/
theorem stokesStepCutoff_velocityPressure_contDiffAt {n : ℕ∞} (α : ℝ) {x : V}
    (hx : x ∈ closure stepDomain) (hx₀ : x ≠ 0) :
    ContDiffAt ℝ n (stokesStepCutoffVelocity α) x ∧
      ContDiffAt ℝ n (stokesStepCutoffPressure α) x :=
  ⟨stepCutoffVelocity_contDiffAt α hx hx₀, stepCutoffPressure_contDiffAt α hx hx₀⟩

/-- The cutoff velocity and pressure vanish locally outside the outer cutoff circle. -/
theorem stokesStepCutoff_outer_nhds (α : ℝ) {x : V} (hx : 1 / 2 < ‖x‖) :
    stokesStepCutoffVelocity α =ᶠ[𝓝 x] 0 ∧ stokesStepCutoffPressure α =ᶠ[𝓝 x] 0 :=
  stepCutoff_outer_nhds α hx

/-- The physical cutoff velocity vanishes on the step boundary away from the vertex. -/
theorem stokesStepCutoff_noSlip_nonzero {α : ℝ}
    (ha : Real.sin (2 * (3 * Real.pi / 4) * α) = α) {x : V}
    (hx : x ∈ frontier stepDomain) (hx₀ : x ≠ 0) :
    stokesStepCutoffVelocity α x = 0 :=
  stepCutoff_noSlip_nonzero ha hx hx₀

end

end ElmanSilvesterWathen.Chapter03
