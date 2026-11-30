/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Numlib.Analysis.Calculus.VectorField.CurvilinearLaplacian
import Numlib.Analysis.Sobolev.WeakDeriv.RemovableSingularity
import NumlibSurface.ElmanSilvesterWathen.Chapter03.PoiseuilleSquareTrace
import NumlibSurface.ElmanSilvesterWathen.Chapter06.BoundaryLayerCompatibility

/-!
# Elman, Silvester and Wathen, Chapter 6: Harmonic lifts of the two Dirichlet jumps in the tilted square problem

This module accompanies Chapter 6 of [elman2014finite]. The inlet jump has a bounded harmonic angle
lift in the upper half-plane above the bottom edge, centered at the inflow jump $(0,-1)$.
-/

namespace ElmanSilvesterWathen.Chapter06

open Chapter01 Chapter03 Complex Filter InnerProductSpace MeasureTheory Metric Set
open scoped ContDiff ENNReal Laplacian Topology

noncomputable section

local notation "V" => FlowSpace 2
local notation "S" => squareStokesDomain
local notation "cplane" => Complex.orthonormalBasisOneI.repr.symm

private def inletAnglePoint (z : ℂ) : ℂ := -I * (z + I)

private def cornerAnglePoint (z : ℂ) : ℂ := 1 + I - z

private theorem inletAnglePoint_re (x : V) : (inletAnglePoint (cplane x)).re = x 1 + 1 := by
  simp [inletAnglePoint, Complex.mul_re]

private theorem inletAnglePoint_im (x : V) : (inletAnglePoint (cplane x)).im = -x 0 := by
  simp [inletAnglePoint, Complex.mul_im]

private theorem cornerAnglePoint_re (x : V) : (cornerAnglePoint (cplane x)).re = 1 - x 0 := by
  simp [cornerAnglePoint]

private theorem cornerAnglePoint_im (x : V) : (cornerAnglePoint (cplane x)).im = 1 - x 1 := by
  simp [cornerAnglePoint]

/-- The inlet jump has a bounded harmonic angle lift in the upper half-plane
above the bottom edge, centered at the inflow jump $(0,-1)$. -/
def example613InletJumpLift (x : V) : ℝ := 1 / 2 - (inletAnglePoint (cplane x)).arg / Real.pi

/-- The Dirichlet jump between the top and right walls has a bounded harmonic
angle lift in the interior quadrant at $(1,1)$. -/
def example613CornerJumpLift (x : V) : ℝ := (2 / Real.pi) * (cornerAnglePoint (cplane x)).arg

private theorem analytic_inletAnglePoint (z : ℂ) : AnalyticAt ℂ inletAnglePoint z := by
  unfold inletAnglePoint
  fun_prop

private theorem analytic_cornerAnglePoint (z : ℂ) : AnalyticAt ℂ cornerAnglePoint z := by
  unfold cornerAnglePoint
  fun_prop

private theorem harmonicAt_plane {F : ℂ → ℝ} {x : V}
    (h : HarmonicAt F (cplane x)) : HarmonicAt (F ∘ cplane) x := by
  refine ⟨h.1.comp x (cplane).contDiff.contDiffAt, ?_⟩
  have he := (cplane).continuous.continuousAt.preimage_mem_nhds h.2
  filter_upwards [he] with y hy
  rw [(cplane).laplacian_comp_right]
  exact hy

private theorem inletAngle_harmonic {x : V} (hx : x ∈ (S : Set V)) :
    HarmonicAt (fun y : V => (inletAnglePoint (cplane y)).arg) x := by
  have hy : -1 < x 1 := hx.2.1
  have hz : inletAnglePoint (cplane x) ∈ slitPlane := Or.inl
    (inletAnglePoint_re x ▸ by linarith)
  have h := (analyticAt_clog hz).comp (analytic_inletAnglePoint (cplane x))
  exact harmonicAt_plane (by simpa only [Function.comp_apply, log_im] using h.harmonicAt_im)

private theorem cornerAngle_harmonic {x : V} (hx : x ∈ (S : Set V)) :
    HarmonicAt (fun y : V => (cornerAnglePoint (cplane y)).arg) x := by
  have hy : x 0 < 1 := hx.1.2
  have hz : cornerAnglePoint (cplane x) ∈ slitPlane := Or.inl
    (cornerAnglePoint_re x ▸ by linarith)
  have h := (analyticAt_clog hz).comp (analytic_cornerAnglePoint (cplane x))
  exact harmonicAt_plane (by simpa only [Function.comp_apply, log_im] using h.harmonicAt_im)

/-- Both exact jump lifts are harmonic on the physical open square. -/
theorem example613_jumpLifts_harmonic :
    HarmonicOnNhd example613InletJumpLift (S : Set V) ∧
      HarmonicOnNhd example613CornerJumpLift (S : Set V) := by
  constructor
  · intro x hx
    have he : example613InletJumpLift =
        (fun _ : V => (1 / 2 : ℝ)) -
          Real.pi⁻¹ • (fun y : V => (inletAnglePoint (cplane y)).arg) := by
      funext y
      simp only [example613InletJumpLift, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]
    rw [he]
    exact (harmonicAt_const (x := x) (1 / 2 : ℝ)).sub ((inletAngle_harmonic hx).const_smul)
  · intro x hx
    exact (cornerAngle_harmonic hx).const_smul

private theorem square_inletAnglePoint_slit {x : V} (hx : x ∈ closure (S : Set V))
    (hne : x ≠ referenceSquareFacePoint .bottom 0) :
    inletAnglePoint (cplane x) ∈ slitPlane := by
  obtain ⟨_, hy⟩ := (mem_closure_squareDomain_iff x).mp hx
  rw [mem_slitPlane_iff]
  rw [inletAnglePoint_re, inletAnglePoint_im]
  by_contra! hn
  have hxy : x 0 = 0 ∧ x 1 = -1 := ⟨by linarith [hn.2], by linarith [hy.1, hn.1]⟩
  apply hne
  ext i
  fin_cases i <;> simp [referenceSquareFacePoint, hxy]

private theorem square_cornerAnglePoint_slit {x : V} (hx : x ∈ closure (S : Set V))
    (hne : x ≠ referenceSquareFacePoint .top 1) :
    cornerAnglePoint (cplane x) ∈ slitPlane := by
  obtain ⟨hx₀, _⟩ := (mem_closure_squareDomain_iff x).mp hx
  rw [mem_slitPlane_iff, cornerAnglePoint_re, cornerAnglePoint_im]
  by_contra! hn
  have hxy : x 0 = 1 ∧ x 1 = 1 := ⟨by linarith [hx₀.2, hn.1], by linarith [hn.2]⟩
  apply hne
  ext i
  fin_cases i <;> simp [referenceSquareFacePoint, hxy]

/-- Each lift is continuous up to every boundary point except its own jump. -/
theorem example613_jumpLifts_continuousAt (x : V) (hx : x ∈ closure (S : Set V)) :
    (x ≠ referenceSquareFacePoint .bottom 0 → ContinuousAt example613InletJumpLift x) ∧
      (x ≠ referenceSquareFacePoint .top 1 → ContinuousAt example613CornerJumpLift x) := by
  constructor
  · intro hn
    have h₀ : Continuous (fun y : V => inletAnglePoint (cplane y)) := by
      unfold inletAnglePoint
      fun_prop
    have h : ContinuousAt (fun y : V => (inletAnglePoint (cplane y)).arg) x :=
      ContinuousAt.comp (x := x) (f := fun y : V => inletAnglePoint (cplane y))
        (continuousAt_arg (square_inletAnglePoint_slit hx hn)) h₀.continuousAt
    exact continuousAt_const.sub (h.div_const _)
  · intro hn
    have h₀ : Continuous (fun y : V => cornerAnglePoint (cplane y)) := by
      unfold cornerAnglePoint
      fun_prop
    have h : ContinuousAt (fun y : V => (cornerAnglePoint (cplane y)).arg) x :=
      ContinuousAt.comp (x := x) (f := fun y : V => cornerAnglePoint (cplane y))
        (continuousAt_arg (square_cornerAnglePoint_slit hx hn)) h₀.continuousAt
    exact h.const_mul _

/-- The harmonic inlet lift takes the exact zero and one values to the left
and right of the bottom jump. -/
theorem example613_inletJumpLift_bottom {s : ℝ} (hs : s ≠ 0) :
    example613InletJumpLift (referenceSquareFacePoint .bottom s) =
      if 0 < s then 1 else 0 := by
  let x := referenceSquareFacePoint .bottom s
  have hr : (inletAnglePoint (cplane x)).re = 0 := by
    rw [inletAnglePoint_re]
    norm_num [x, referenceSquareFacePoint]
  have hi : (inletAnglePoint (cplane x)).im = -s := by
    rw [inletAnglePoint_im]
    rfl
  change example613InletJumpLift x = _
  rcases lt_or_gt_of_ne hs with hn | hp
  · rw [show (if 0 < s then (1 : ℝ) else 0) = 0 by simp [hn.not_gt], example613InletJumpLift,
      arg_eq_pi_div_two_iff.mpr ⟨hr, hi ▸ neg_pos.mpr hn⟩]
    field_simp [Real.pi_ne_zero]
    norm_num
  · rw [show (if 0 < s then (1 : ℝ) else 0) = 1 by simp [hp], example613InletJumpLift,
      arg_eq_neg_pi_div_two_iff.mpr ⟨hr, hi ▸ neg_lt_zero.mpr hp⟩]
    field_simp [Real.pi_ne_zero]
    ring

/-- The harmonic corner lift vanishes on the top edge and equals one on the
right edge, away from their common jump. -/
theorem example613_cornerJumpLift_faces {s : ℝ} (hs : s < 1) :
    example613CornerJumpLift (referenceSquareFacePoint .top s) = 0 ∧
      example613CornerJumpLift (referenceSquareFacePoint .right s) = 1 := by
  have ht : (cornerAnglePoint (cplane (referenceSquareFacePoint .top s))).arg = 0 := by
    apply arg_eq_zero_iff.mpr
    rw [cornerAnglePoint_re, cornerAnglePoint_im]
    exact ⟨sub_nonneg.mpr hs.le, by norm_num [referenceSquareFacePoint]⟩
  have hr : (cornerAnglePoint (cplane (referenceSquareFacePoint .right s))).arg =
      Real.pi / 2 := by
    apply arg_eq_pi_div_two_iff.mpr
    rw [cornerAnglePoint_re, cornerAnglePoint_im]
    exact ⟨by norm_num [referenceSquareFacePoint], sub_pos.mpr hs⟩
  constructor
  · rw [example613CornerJumpLift, ht, mul_zero]
  · rw [example613CornerJumpLift, hr]
    field_simp [Real.pi_ne_zero]

/-- The two singular lifts take values between zero and one in the square. -/
theorem example613_jumpLifts_mem_Icc {x : V} (hx : x ∈ (S : Set V)) :
    example613InletJumpLift x ∈ Icc (0 : ℝ) 1 ∧
      example613CornerJumpLift x ∈ Icc (0 : ℝ) 1 := by
  have hI : |(inletAnglePoint (cplane x)).arg| ≤ Real.pi / 2 :=
    abs_arg_le_pi_div_two_iff.mpr (by rw [inletAnglePoint_re]; linarith [hx.2.1])
  have hC₁ : 0 ≤ (cornerAnglePoint (cplane x)).arg :=
    arg_nonneg_iff.mpr (by rw [cornerAnglePoint_im]; linarith [hx.2.2])
  have hC₂ : (cornerAnglePoint (cplane x)).arg ≤ Real.pi / 2 :=
    arg_le_pi_div_two_iff.mpr (Or.inl (by rw [cornerAnglePoint_re]; linarith [hx.1.2]))
  obtain ⟨hI₁, hI₂⟩ := abs_le.mp hI
  have hI₁' := (le_div_iff₀ Real.pi_pos).mpr
    (show -(1 / 2 : ℝ) * Real.pi ≤ (inletAnglePoint (cplane x)).arg by linarith)
  have hI₂' := (div_le_iff₀ Real.pi_pos).mpr
    (show (inletAnglePoint (cplane x)).arg ≤ (1 / 2 : ℝ) * Real.pi by linarith)
  constructor
  · constructor <;> unfold example613InletJumpLift <;> linarith only [hI₁', hI₂']
  · refine ⟨mul_nonneg (by positivity) hC₁, ?_⟩
    unfold example613CornerJumpLift
    rw [div_mul_eq_mul_div, div_le_iff₀ Real.pi_pos]
    linarith only [hC₂]

section Localized

private def jumpCutoff (s : ℝ) : ℝ := Real.smoothTransition (2 - 16 * s ^ 2)

@[fun_prop]
private theorem jumpCutoff_smooth : ContDiff ℝ ∞ jumpCutoff := by
  unfold jumpCutoff
  exact Real.smoothTransition.contDiff.comp (by fun_prop)

private theorem jumpCutoff_zero {s : ℝ} (h : 1 / 2 ≤ |s|) : jumpCutoff s = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  have hs := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) h 2
  rw [sq_abs] at hs
  nlinarith

private theorem jumpCutoff_one {s : ℝ} (h : |s| ≤ 1 / 4) : jumpCutoff s = 1 := by
  apply Real.smoothTransition.one_of_one_le
  have hs := pow_le_pow_left₀ (abs_nonneg s) h 2
  rw [sq_abs] at hs
  nlinarith

private theorem jumpCutoff_mem_Icc (s : ℝ) : jumpCutoff s ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

private def inletCutoff (x : V) : ℝ := jumpCutoff (x 0) * jumpCutoff (x 1 + 1)

private def cornerCutoff (x : V) : ℝ := jumpCutoff (x 0 - 1) * jumpCutoff (x 1 - 1)

private def bottomContinuousDatum (s : ℝ) : ℝ := if 0 < s then 1 - jumpCutoff s else 0

private def rightContinuousDatum (s : ℝ) : ℝ := 1 - jumpCutoff (s - 1)

private theorem bottomContinuousDatum_smooth : ContDiff ℝ ∞ bottomContinuousDatum := by
  rw [contDiff_iff_contDiffAt]
  intro x
  rcases lt_trichotomy x 0 with h | rfl | h
  · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds h] with t ht
    simp [bottomContinuousDatum, ht.not_gt]
  · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    have hn : ∀ᶠ t : ℝ in 𝓝 0, |t| < 1 / 4 := by
      exact continuous_abs.continuousAt (gt_mem_nhds (by norm_num : |(0 : ℝ)| < 1 / 4))
    filter_upwards [hn] with t ht
    simp [bottomContinuousDatum, jumpCutoff_one ht.le]
  · have hc : ContDiff ℝ ∞ (fun t => 1 - jumpCutoff t) := contDiff_const.sub jumpCutoff_smooth
    apply hc.contDiffAt.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds h] with t ht
    simp [bottomContinuousDatum, ht]

private def example613SmoothLift (x : V) : ℝ :=
  ((1 - x 1) / 2) * bottomContinuousDatum (x 0) +
    ((1 + x 0) / 2) * rightContinuousDatum (x 1) -
    ((1 - x 1) / 2) * ((1 + x 0) / 2)

private theorem example613SmoothLift_smooth : ContDiff ℝ ∞ example613SmoothLift := by
  have hcoord : ContDiff ℝ ∞ (fun x : V => x 0) := by fun_prop
  have hb : ContDiff ℝ ∞ (fun x : V => bottomContinuousDatum (x 0)) :=
    bottomContinuousDatum_smooth.comp hcoord
  have hr : ContDiff ℝ ∞ (fun x : V => rightContinuousDatum (x 1)) := by
    unfold rightContinuousDatum
    fun_prop
  unfold example613SmoothLift
  fun_prop

/-- Localized harmonic jumps plus a smooth extension of the remaining data.
This lift takes the exact discontinuous Dirichlet data of Example 6.1.3. -/
def example613BoundaryLift (x : V) : ℝ :=
  inletCutoff x * example613InletJumpLift x +
    cornerCutoff x * example613CornerJumpLift x + example613SmoothLift x

private theorem jumpCutoff_at_zero : jumpCutoff 0 = 1 := jumpCutoff_one (by norm_num)
private theorem jumpCutoff_at_one : jumpCutoff 1 = 0 := jumpCutoff_zero (by norm_num)
private theorem jumpCutoff_at_minus_one : jumpCutoff (-1) = 0 := jumpCutoff_zero (by norm_num)
private theorem jumpCutoff_at_two : jumpCutoff 2 = 0 := jumpCutoff_zero (by norm_num)
private theorem jumpCutoff_at_minus_two : jumpCutoff (-2) = 0 := jumpCutoff_zero (by norm_num)

private theorem bottomContinuousDatum_one : bottomContinuousDatum 1 = 1 := by
  norm_num [bottomContinuousDatum, jumpCutoff_at_one]

private theorem bottomContinuousDatum_minus_one : bottomContinuousDatum (-1) = 0 := by
  norm_num [bottomContinuousDatum]

private theorem rightContinuousDatum_one : rightContinuousDatum 1 = 0 := by
  norm_num [rightContinuousDatum, jumpCutoff_at_zero]

private theorem rightContinuousDatum_minus_one : rightContinuousDatum (-1) = 1 := by
  norm_num [rightContinuousDatum, jumpCutoff_at_minus_two]

/-- The localized lift agrees with the prescribed constant wall data and the
piecewise constant inlet datum, away from the two jumps. -/
theorem example613BoundaryLift_face_values {s : ℝ} (hs : s < 1) :
    example613BoundaryLift (referenceSquareFacePoint .left s) = 0 ∧
    example613BoundaryLift (referenceSquareFacePoint .right s) = 1 ∧
    example613BoundaryLift (referenceSquareFacePoint .top s) = 0 ∧
    (s ≠ 0 → example613BoundaryLift (referenceSquareFacePoint .bottom s) =
      if 0 < s then 1 else 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · norm_num [example613BoundaryLift, inletCutoff, cornerCutoff, example613SmoothLift,
      referenceSquareFacePoint, jumpCutoff_at_minus_one, jumpCutoff_at_minus_two,
      bottomContinuousDatum_minus_one]
  · rw [example613BoundaryLift, (example613_cornerJumpLift_faces hs).2]
    norm_num [inletCutoff, cornerCutoff, example613SmoothLift, referenceSquareFacePoint,
      jumpCutoff_at_one, jumpCutoff_at_zero, bottomContinuousDatum_one, rightContinuousDatum]
  · rw [example613BoundaryLift, (example613_cornerJumpLift_faces hs).1]
    norm_num [inletCutoff, example613SmoothLift, referenceSquareFacePoint, jumpCutoff_at_two,
      rightContinuousDatum_one]
  · intro hne
    rw [example613BoundaryLift, example613_inletJumpLift_bottom hne]
    norm_num [inletCutoff, cornerCutoff, example613SmoothLift, referenceSquareFacePoint,
      jumpCutoff_at_zero, jumpCutoff_at_minus_two, rightContinuousDatum_minus_one]
    by_cases h : 0 < s <;> simp [bottomContinuousDatum, h]

private theorem inletCutoff_smooth : ContDiff ℝ ∞ inletCutoff := by
  unfold inletCutoff
  fun_prop

private theorem cornerCutoff_smooth : ContDiff ℝ ∞ cornerCutoff := by
  unfold cornerCutoff
  fun_prop

/-- The exact Dirichlet lift is twice continuously differentiable in the interior. -/
theorem example613BoundaryLift_contDiffOn :
    ContDiffOn ℝ 2 example613BoundaryLift (S : Set V) := by
  have hb : ContDiff ℝ 2 inletCutoff := inletCutoff_smooth.of_le (by simp)
  have hc : ContDiff ℝ 2 cornerCutoff := cornerCutoff_smooth.of_le (by simp)
  exact ((hb.contDiffOn.mul example613_jumpLifts_harmonic.1.contDiffOn).add
    (hc.contDiffOn.mul example613_jumpLifts_harmonic.2.contDiffOn)).add
    (example613SmoothLift_smooth.of_le (by simp)).contDiffOn

/-- The full lift is continuous on the closed square away from the two
Dirichlet jumps. -/
theorem example613BoundaryLift_continuousAt {x : V} (hx : x ∈ closure (S : Set V))
    (hb : x ≠ referenceSquareFacePoint .bottom 0) (hc : x ≠ referenceSquareFacePoint .top 1) :
    ContinuousAt example613BoundaryLift x := by
  have h := example613_jumpLifts_continuousAt x hx
  exact ((inletCutoff_smooth.continuous.continuousAt.mul (h.1 hb)).add
    (cornerCutoff_smooth.continuous.continuousAt.mul (h.2 hc))).add
    example613SmoothLift_smooth.continuous.continuousAt

private theorem mul_le_one_of_mem_Icc {a b : ℝ} (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1) :
    a * b ≤ 1 := (mul_le_mul_of_nonneg_left hb.2 ha.1).trans (by simpa using ha.2)

/-- The localized singular lift remains bounded throughout the square. -/
theorem example613BoundaryLift_bounded :
    ∃ M : ℝ, ∀ x ∈ (S : Set V), |example613BoundaryLift x| ≤ M := by
  have hK : IsCompact (closure (S : Set V)) := squareStokesBoundaryData.isBounded.isCompact_closure
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn
    example613SmoothLift_smooth.continuous.continuousOn
  refine ⟨2 + C, fun x hx => ?_⟩
  have hi : inletCutoff x ∈ Icc (0 : ℝ) 1 := by
    unfold inletCutoff
    exact ⟨mul_nonneg (jumpCutoff_mem_Icc _).1 (jumpCutoff_mem_Icc _).1,
      mul_le_one_of_mem_Icc (jumpCutoff_mem_Icc _) (jumpCutoff_mem_Icc _)⟩
  have hc : cornerCutoff x ∈ Icc (0 : ℝ) 1 := by
    unfold cornerCutoff
    exact ⟨mul_nonneg (jumpCutoff_mem_Icc _).1 (jumpCutoff_mem_Icc _).1,
      mul_le_one_of_mem_Icc (jumpCutoff_mem_Icc _) (jumpCutoff_mem_Icc _)⟩
  obtain ⟨hb, ha⟩ := example613_jumpLifts_mem_Icc hx
  unfold example613BoundaryLift
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans ?_) ?_)
  · rw [abs_of_nonneg (mul_nonneg hi.1 hb.1), abs_of_nonneg (mul_nonneg hc.1 ha.1)]
    exact (add_le_add (mul_le_one_of_mem_Icc hi hb) (mul_le_one_of_mem_Icc hc ha)).trans_eq
      (by norm_num)
  · simpa only [Real.norm_eq_abs] using hC x (subset_closure hx)

end Localized

section Gradient

private theorem norm_fderiv_complexIm {f : ℂ → ℂ} {d : ℂ} {x : V}
    (h : HasDerivAt f d (cplane x)) :
    ‖fderiv ℝ (fun y : V => (f (cplane y)).im) x‖ ≤ ‖d‖ := by
  have h₁ := (h.hasFDerivAt.restrictScalars ℝ).comp x
    (cplane).toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt
  have h₂ := Complex.imCLM.hasFDerivAt.comp x h₁
  change HasFDerivAt (fun y : V => (f (cplane y)).im) _ x at h₂
  rw [h₂.fderiv]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro v
  change ‖((cplane v) * d).im‖ ≤ ‖d‖ * ‖v‖
  rw [Real.norm_eq_abs]
  exact (Complex.abs_im_le_norm _).trans_eq (by rw [norm_mul, (cplane).norm_map, mul_comm])

private theorem inletAnglePoint_norm (x : V) :
    ‖inletAnglePoint (cplane x)‖ = ‖x - referenceSquareFacePoint .bottom 0‖ := by
  have he : cplane (referenceSquareFacePoint .bottom 0) = -I := by
    rw [Complex.orthonormalBasisOneI_repr_symm_apply]
    norm_num [referenceSquareFacePoint]
  calc
    ‖inletAnglePoint (cplane x)‖ = ‖cplane x + I‖ := by
      simp [inletAnglePoint]
    _ = ‖cplane (x - referenceSquareFacePoint .bottom 0)‖ := by rw [map_sub, he, sub_neg_eq_add]
    _ = _ := (cplane).norm_map _

private theorem cornerAnglePoint_norm (x : V) :
    ‖cornerAnglePoint (cplane x)‖ = ‖x - referenceSquareFacePoint .top 1‖ := by
  have he : cplane (referenceSquareFacePoint .top 1) = 1 + I := by
    rw [Complex.orthonormalBasisOneI_repr_symm_apply]
    norm_num [referenceSquareFacePoint]
  calc
    ‖cornerAnglePoint (cplane x)‖ = ‖cplane (referenceSquareFacePoint .top 1 - x)‖ := by
      rw [map_sub, he]
      rfl
    _ = _ := ((cplane).norm_map _).trans (norm_sub_rev _ _)

private theorem inletAngle_norm_fderiv {x : V} (hx : x ∈ (S : Set V)) :
    ‖fderiv ℝ (fun y : V => (inletAnglePoint (cplane y)).arg) x‖ ≤
      ‖x - referenceSquareFacePoint .bottom 0‖⁻¹ := by
  let z := cplane x
  have hz : inletAnglePoint z ∈ slitPlane := Or.inl (inletAnglePoint_re x ▸ by linarith [hx.2.1])
  have h : HasDerivAt inletAnglePoint (-I) z := by
    change HasDerivAt (fun t : ℂ => -I * (t + I)) (-I) z
    simpa only [mul_one, id_eq] using
      (((hasDerivAt_id z).add_const I).const_mul (-I))
  have hnorm := norm_fderiv_complexIm (x := x) (h.clog hz)
  rw [norm_div, norm_neg, norm_I, inletAnglePoint_norm, one_div] at hnorm
  simpa only [log_im] using hnorm

private theorem cornerAngle_norm_fderiv {x : V} (hx : x ∈ (S : Set V)) :
    ‖fderiv ℝ (fun y : V => (cornerAnglePoint (cplane y)).arg) x‖ ≤
      ‖x - referenceSquareFacePoint .top 1‖⁻¹ := by
  let z := cplane x
  have hz : cornerAnglePoint z ∈ slitPlane :=
    Or.inl (cornerAnglePoint_re x ▸ by linarith [hx.1.2])
  have h : HasDerivAt cornerAnglePoint (-1) z := by
    exact (hasDerivAt_id z).const_sub (1 + I)
  have hnorm := norm_fderiv_complexIm (x := x) (h.clog hz)
  rw [norm_div, norm_neg, norm_one, cornerAnglePoint_norm, one_div] at hnorm
  simpa only [log_im] using hnorm

/-- The gradients have an inverse-distance singularity at the respective
Dirichlet jumps. The bound is pointwise on the open physical square. -/
theorem example613_jumpLifts_norm_fderiv {x : V} (hx : x ∈ (S : Set V)) :
    ‖fderiv ℝ example613InletJumpLift x‖ ≤
      Real.pi⁻¹ * ‖x - referenceSquareFacePoint .bottom 0‖⁻¹ ∧
    ‖fderiv ℝ example613CornerJumpLift x‖ ≤
      (2 / Real.pi) * ‖x - referenceSquareFacePoint .top 1‖⁻¹ := by
  let f (y : V) := (inletAnglePoint (cplane y)).arg
  let g (y : V) := (cornerAnglePoint (cplane y)).arg
  have hf : DifferentiableAt ℝ f x := (inletAngle_harmonic hx).1.differentiableAt (by decide)
  have hg : DifferentiableAt ℝ g x := (cornerAngle_harmonic hx).1.differentiableAt (by decide)
  have hInlet : example613InletJumpLift = (fun _ : V => (1 / 2 : ℝ)) - Real.pi⁻¹ • f := by
    funext y
    simp only [example613InletJumpLift, f, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]
  have hCorner : example613CornerJumpLift = (2 / Real.pi) • g := rfl
  constructor
  · rw [hInlet, fderiv_sub (differentiableAt_const _) (hf.const_smul _),
      fderiv_const_apply, zero_sub, fderiv_const_smul hf, norm_neg, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr Real.pi_pos.le)]
    exact mul_le_mul_of_nonneg_left (inletAngle_norm_fderiv hx) (inv_nonneg.mpr Real.pi_pos.le)
  · rw [hCorner, fderiv_const_smul hg, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (by norm_num) Real.pi_pos.le)]
    exact mul_le_mul_of_nonneg_left (cornerAngle_norm_fderiv hx)
      (div_nonneg (by norm_num) Real.pi_pos.le)

end Gradient

section LaplacianBound

private theorem inletJump_contDiffAt {x : V} (hz : inletAnglePoint (cplane x) ∈ slitPlane) :
    ContDiffAt ℝ 2 example613InletJumpLift x := by
  have h := (analyticAt_clog hz).comp (analytic_inletAnglePoint (cplane x))
  have ha : HarmonicAt (fun z : ℂ => (inletAnglePoint z).arg) (cplane x) := by
    simpa only [Function.comp_apply, log_im] using h.harmonicAt_im
  have hh := harmonicAt_plane ha
  exact contDiffAt_const.sub (hh.1.div_const _)

private theorem cornerJump_contDiffAt {x : V} (hz : cornerAnglePoint (cplane x) ∈ slitPlane) :
    ContDiffAt ℝ 2 example613CornerJumpLift x := by
  have h := (analyticAt_clog hz).comp (analytic_cornerAnglePoint (cplane x))
  have ha : HarmonicAt (fun z : ℂ => (cornerAnglePoint z).arg) (cplane x) := by
    simpa only [Function.comp_apply, log_im] using h.harmonicAt_im
  have hh := harmonicAt_plane ha
  exact contDiffAt_const.mul hh.1

/-- The exact lift is twice continuously differentiable in a neighborhood of
every point of the closed square where the boundary data match. -/
theorem example613BoundaryLift_contDiffAt {x : V} (hx : x ∈ closure (S : Set V))
    (hb : x ≠ referenceSquareFacePoint .bottom 0) (hc : x ≠ referenceSquareFacePoint .top 1) :
    ContDiffAt ℝ 2 example613BoundaryLift x := by
  have h₁ := inletJump_contDiffAt (square_inletAnglePoint_slit hx hb)
  have h₂ := cornerJump_contDiffAt (square_cornerAnglePoint_slit hx hc)
  exact (((inletCutoff_smooth.of_le (by simp)).contDiffAt.mul h₁).add
    ((cornerCutoff_smooth.of_le (by simp)).contDiffAt.mul h₂)).add
    (example613SmoothLift_smooth.of_le (by simp)).contDiffAt

private theorem continuousAt_laplacian_plane {f : V → ℝ} {x : V}
    (hf : ContDiffAt ℝ 2 f x) : ContinuousAt (Δ f) x := by
  rw [show Δ f = fun y => ∑ i : Fin 2,
    fderiv ℝ (fderiv ℝ f) y (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)
    from funext (EuclideanSpace.laplacian_eq_sum_fderiv_fderiv_single f)]
  have hd := (hf.fderiv_right (m := 1) (by decide)).fderiv_right (m := 0) (by decide)
  simp only [Fin.sum_univ_two]
  have he (i : Fin 2) :
      ContinuousAt (fun y : V =>
        fderiv ℝ (fderiv ℝ f) y (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)) x :=
    (hd.continuousAt.clm_apply continuousAt_const).clm_apply continuousAt_const
  exact (he 0).add (he 1)

private def inletJumpNeighborhood : Set V :=
  {x | |x 0| < 1 / 4 ∧ |x 1 + 1| < 1 / 4}

private def cornerJumpNeighborhood : Set V :=
  {x | |x 0 - 1| < 1 / 4 ∧ |x 1 - 1| < 1 / 4}

private theorem isOpen_inletJumpNeighborhood : IsOpen inletJumpNeighborhood := by
  have h₁ : Continuous (fun x : V => |x 0|) := by fun_prop
  have h₂ : Continuous (fun x : V => |x 1 + 1|) := by fun_prop
  exact (isOpen_lt h₁ continuous_const).inter (isOpen_lt h₂ continuous_const)

private theorem isOpen_cornerJumpNeighborhood : IsOpen cornerJumpNeighborhood := by
  have h₁ : Continuous (fun x : V => |x 0 - 1|) := by fun_prop
  have h₂ : Continuous (fun x : V => |x 1 - 1|) := by fun_prop
  exact (isOpen_lt h₁ continuous_const).inter (isOpen_lt h₂ continuous_const)

private theorem boundaryLift_eq_inlet {x : V} (hx : x ∈ inletJumpNeighborhood) :
    example613BoundaryLift x = example613InletJumpLift x + example613SmoothLift x := by
  have h₀ : |x 0| < 1 / 4 := hx.1
  have h₁ : |x 1 + 1| < 1 / 4 := hx.2
  have hfar : 1 / 2 ≤ |x 0 - 1| := by
    have h := (le_abs_self (1 - x 0))
    rw [show (1 - x 0 : ℝ) = -(x 0 - 1) by ring, abs_neg] at h
    linarith [h, le_abs_self (x 0)]
  simp only [example613BoundaryLift, inletCutoff, cornerCutoff, jumpCutoff_one h₀.le,
    jumpCutoff_one h₁.le, jumpCutoff_zero hfar, one_mul, zero_mul, add_zero]

private theorem boundaryLift_eq_corner {x : V} (hx : x ∈ cornerJumpNeighborhood) :
    example613BoundaryLift x = example613CornerJumpLift x + example613SmoothLift x := by
  have h₀ : |x 0 - 1| < 1 / 4 := hx.1
  have h₁ : |x 1 - 1| < 1 / 4 := hx.2
  have hfar : 1 / 2 ≤ |x 0| := by
    linarith [(abs_lt.mp h₀).1, le_abs_self (x 0)]
  simp only [example613BoundaryLift, inletCutoff, cornerCutoff, jumpCutoff_one h₀.le,
    jumpCutoff_one h₁.le, jumpCutoff_zero hfar, one_mul, zero_mul, zero_add]

set_option maxHeartbeats 900000 in
-- The angle terms are harmonic where their cutoff is one.
/-- Although its first derivatives are singular at the jumps, the full
Dirichlet lift has a bounded classical Laplacian in the interior. -/
theorem example613BoundaryLift_laplacian_bounded :
    ∃ M : ℝ, ∀ x ∈ (S : Set V), |Δ example613BoundaryLift x| ≤ M := by
  let U := inletJumpNeighborhood ∪ cornerJumpNeighborhood
  let K := closure (S : Set V) \ U
  have hK₀ : IsCompact (closure (S : Set V)) := squareStokesBoundaryData.isBounded.isCompact_closure
  have hU : IsOpen U := isOpen_inletJumpNeighborhood.union isOpen_cornerJumpNeighborhood
  have hK : IsCompact K := hK₀.diff hU
  have hb : referenceSquareFacePoint .bottom 0 ∈ U := Or.inl (by
    norm_num [inletJumpNeighborhood, referenceSquareFacePoint])
  have hc : referenceSquareFacePoint .top 1 ∈ U := Or.inr (by
    norm_num [cornerJumpNeighborhood, referenceSquareFacePoint])
  have hCD : ∀ x ∈ K, ContDiffAt ℝ 2 example613BoundaryLift x := by
    rintro x ⟨hx, hxu⟩
    have hb' := inletJump_contDiffAt (square_inletAnglePoint_slit hx fun h => hxu (h ▸ hb))
    have hc' := cornerJump_contDiffAt (square_cornerAnglePoint_slit hx fun h => hxu (h ▸ hc))
    exact ((inletCutoff_smooth.contDiffAt.of_le (by simp)).mul hb').add
      ((cornerCutoff_smooth.contDiffAt.of_le (by simp)).mul hc') |>.add
        (example613SmoothLift_smooth.contDiffAt.of_le (by simp))
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn
    (fun x hx => (continuousAt_laplacian_plane (hCD x hx)).continuousWithinAt)
  have hLs : Continuous (Δ example613SmoothLift) :=
    continuous_iff_continuousAt.2 fun _ =>
      continuousAt_laplacian_plane (example613SmoothLift_smooth.contDiffAt.of_le (by simp))
  obtain ⟨D, hD⟩ := hK₀.exists_bound_of_continuousOn hLs.continuousOn
  refine ⟨max C D, fun x hx => ?_⟩
  by_cases hn : x ∈ U
  · obtain ⟨hi, hj⟩ := example613_jumpLifts_harmonic
    have hL : ContDiffAt ℝ 2 example613SmoothLift x :=
      example613SmoothLift_smooth.contDiffAt.of_le (by simp)
    have heq : Δ example613BoundaryLift x = Δ example613SmoothLift x := by
      rcases hn with hb' | hc'
      · have h := hi x hx
        have he : example613BoundaryLift =ᶠ[𝓝 x]
            example613InletJumpLift + example613SmoothLift :=
          eventually_of_mem (isOpen_inletJumpNeighborhood.mem_nhds hb') fun _ hy =>
            boundaryLift_eq_inlet hy
        have hz : Δ example613InletJumpLift x = 0 := h.2.eq_of_nhds
        rw [(laplacian_congr_nhds he).eq_of_nhds, h.1.laplacian_add hL, hz, zero_add]
      · have h := hj x hx
        have he : example613BoundaryLift =ᶠ[𝓝 x]
            example613CornerJumpLift + example613SmoothLift :=
          eventually_of_mem (isOpen_cornerJumpNeighborhood.mem_nhds hc') fun _ hy =>
            boundaryLift_eq_corner hy
        have hz : Δ example613CornerJumpLift x = 0 := h.2.eq_of_nhds
        rw [(laplacian_congr_nhds he).eq_of_nhds, h.1.laplacian_add hL, hz, zero_add]
    rw [heq, ← Real.norm_eq_abs]
    exact (hD x (subset_closure hx)).trans (le_max_right _ _)
  · rw [← Real.norm_eq_abs]
    exact (hC x ⟨subset_closure hx, hn⟩).trans (le_max_left _ _)

end LaplacianBound

section Integrability

local notation "μS" => (volume.restrict (S : Set V))
local notation "p" => (4 / 3 : ℝ≥0∞)

private theorem memLp_jump_inverse_distance (z : V) :
    MemLp (fun x : V => ‖x - z‖⁻¹) p μS := by
  obtain ⟨R, hR⟩ := squareStokesBoundaryData.isBounded.subset_ball z
  let shift := MeasurableEquiv.addRight (-z)
  have hm : MeasurePreserving shift (volume : Measure V) volume :=
    measurePreserving_add_right (volume : Measure V) (-z)
  have hb : shift ⁻¹' ball 0 R = ball z R := by
    ext x
    change dist (x + -z) 0 < R ↔ dist x z < R
    simp only [dist_eq_norm, sub_eq_add_neg, neg_zero, add_zero]
  have h0 : IntegrableOn (fun x : V => ‖x‖ ^ (-(4 / 3) : ℝ)) (ball 0 R) volume :=
    integrableOn_norm_rpow_ball_zero (μ := volume)
      (by simp [FlowSpace]) (by
        simp only [FlowSpace, finrank_euclideanSpace_fin]
        norm_num) R
  have ht := (hm.integrableOn_comp_preimage shift.measurableEmbedding).2 h0
  rw [hb] at ht
  have hInt : IntegrableOn (fun x : V => ‖x - z‖ ^ (-(4 / 3) : ℝ)) (S : Set V) volume :=
    ht.mono_set hR
  have hM : AEStronglyMeasurable (fun x : V => ‖x - z‖⁻¹) μS :=
    ((continuous_id.sub continuous_const).norm.measurable.inv).aestronglyMeasurable
  have hp₀ : p ≠ 0 := by norm_num
  have hp_top : p ≠ ⊤ := by finiteness
  refine (memLp_norm_rpow_iff hM hp₀ hp_top).mp ?_
  rw [ENNReal.div_self hp₀ hp_top, memLp_one_iff_integrable]
  refine hInt.congr_fun (fun x _ => ?_) (S).isOpen.measurableSet
  rw [ENNReal.toReal_div, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    ← Real.rpow_neg_eq_inv_rpow]
  norm_num

private theorem localized_norm_fderiv_le {f g : V → ℝ} {x : V}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (hF : f x ∈ Icc (0 : ℝ) 1) (hG : g x ∈ Icc (0 : ℝ) 1) :
    ‖fderiv ℝ (fun y => f y * g y) x‖ ≤ ‖fderiv ℝ f x‖ + ‖fderiv ℝ g x‖ := by
  rw [fderiv_fun_mul hf hg]
  refine (norm_add_le _ _).trans ?_
  simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg hF.1, abs_of_nonneg hG.1]
  have h₁ := mul_le_of_le_one_left (norm_nonneg (fderiv ℝ f x)) hG.2
  have h₂ := mul_le_of_le_one_left (norm_nonneg (fderiv ℝ g x)) hF.2
  linarith

private theorem jumpCutoffs_bounds (x : V) :
    inletCutoff x ∈ Icc (0 : ℝ) 1 ∧ cornerCutoff x ∈ Icc (0 : ℝ) 1 := by
  have hmul {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
      a * b ∈ Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg ha.1 hb.1, mul_le_one_of_mem_Icc ha hb⟩
  exact ⟨hmul (jumpCutoff_mem_Icc _) (jumpCutoff_mem_Icc _),
    hmul (jumpCutoff_mem_Icc _) (jumpCutoff_mem_Icc _)⟩

private theorem memLp_fderiv_smooth {f : V → ℝ} (hf : ContDiff ℝ ∞ f) :
    MemLp (fderiv ℝ f) p μS :=
  (hf.fderiv_right (m := 1) (by simp)).continuous.memLp_restrict_of_isBounded
    squareStokesBoundaryData.isBounded p

set_option maxHeartbeats 900000 in
-- An inverse-distance singularity in two dimensions is integrable to power 4/3.
/-- The physical derivative of the exact Dirichlet lift belongs to $L^{4/3}$ on
the square. This is the dual exponent to the $L^4$ norm of an $H^1$ test. -/
theorem example613BoundaryLift_fderiv_memLp :
    MemLp (fderiv ℝ example613BoundaryLift) p μS := by
  let rb (x : V) := Real.pi⁻¹ * ‖x - referenceSquareFacePoint .bottom 0‖⁻¹
  let rc (x : V) := (2 / Real.pi) * ‖x - referenceSquareFacePoint .top 1‖⁻¹
  let h (x : V) :=
    (‖fderiv ℝ inletCutoff x‖ + rb x) + (‖fderiv ℝ cornerCutoff x‖ + rc x) +
      ‖fderiv ℝ example613SmoothLift x‖
  have hb := (memLp_jump_inverse_distance (referenceSquareFacePoint .bottom 0)).const_mul
    Real.pi⁻¹
  have hc := (memLp_jump_inverse_distance (referenceSquareFacePoint .top 1)).const_mul
    (2 / Real.pi)
  have hLp : MemLp h p μS :=
    (((memLp_fderiv_smooth inletCutoff_smooth).norm.add hb).add
      ((memLp_fderiv_smooth cornerCutoff_smooth).norm.add hc)).add
        (memLp_fderiv_smooth example613SmoothLift_smooth).norm
  have hf := example613BoundaryLift_contDiffOn
  have hcont := (hf.fderiv_of_isOpen (S).isOpen (m := 1) le_rfl).continuousOn
  refine hLp.of_le (hcont.aestronglyMeasurable (S).isOpen.measurableSet) ?_
  filter_upwards [ae_restrict_mem (S).isOpen.measurableSet] with x hx
  obtain ⟨hi, hj⟩ := example613_jumpLifts_harmonic
  have hi' := (hi x hx).1.differentiableAt (by decide)
  have hj' := (hj x hx).1.differentiableAt (by decide)
  have hb' := inletCutoff_smooth.differentiable (by simp) x
  have hc' := cornerCutoff_smooth.differentiable (by simp) x
  have hL' := example613SmoothLift_smooth.differentiable (by simp) x
  obtain ⟨hBI, hCI⟩ := jumpCutoffs_bounds x
  obtain ⟨hI, hC⟩ := example613_jumpLifts_mem_Icc hx
  obtain ⟨hdB, hdC⟩ := example613_jumpLifts_norm_fderiv hx
  have e₀ := localized_norm_fderiv_le hb' hi' hBI hI
  have e₁ := localized_norm_fderiv_le hc' hj' hCI hC
  have h₀ : ‖fderiv ℝ (fun y => inletCutoff y * example613InletJumpLift y) x‖ ≤
      ‖fderiv ℝ inletCutoff x‖ + rb x := e₀.trans (add_le_add le_rfl hdB)
  have h₁ : ‖fderiv ℝ (fun y => cornerCutoff y * example613CornerJumpLift y) x‖ ≤
      ‖fderiv ℝ cornerCutoff x‖ + rc x := e₁.trans (add_le_add le_rfl hdC)
  have h₂ : ‖fderiv ℝ example613BoundaryLift x‖ ≤ h x := by
    let f := fun y => inletCutoff y * example613InletJumpLift y
    let g := fun y => cornerCutoff y * example613CornerJumpLift y
    change ‖fderiv ℝ (f + g + example613SmoothLift) x‖ ≤ h x
    have hf' : DifferentiableAt ℝ f x := hb'.mul hi'
    have hg' : DifferentiableAt ℝ g x := hc'.mul hj'
    rw [fderiv_add (hf'.add hg') hL', fderiv_add hf' hg']
    exact (norm_add_le _ _).trans
      (add_le_add ((norm_add_le _ _).trans (add_le_add h₀ h₁)) le_rfl)
  exact h₂.trans (Real.le_norm_self _)

end Integrability

section RegularizedLift

private def shiftedInletAngle (δ : ℝ) (z : ℂ) : ℂ := inletAnglePoint z + δ

private def shiftedCornerAngle (δ : ℝ) (z : ℂ) : ℂ := cornerAnglePoint z + δ

private def regularizedInletLift (δ : ℝ) (x : V) : ℝ :=
  1 / 2 - (shiftedInletAngle δ (cplane x)).arg / Real.pi

private def regularizedCornerLift (δ : ℝ) (x : V) : ℝ :=
  (2 / Real.pi) * (shiftedCornerAngle δ (cplane x)).arg

/-- Smooth lift approximants formed by moving the two angle singularities
outward from their boundary faces. -/
def example613RegularizedLift (δ : ℝ) (x : V) : ℝ :=
  inletCutoff x * regularizedInletLift δ x +
    cornerCutoff x * regularizedCornerLift δ x + example613SmoothLift x

/-- At zero outward displacement the regularization recovers the exact lift. -/
theorem example613RegularizedLift_zero :
    example613RegularizedLift 0 = example613BoundaryLift := by
  funext x
  simp [example613RegularizedLift, regularizedInletLift, regularizedCornerLift, shiftedInletAngle,
    shiftedCornerAngle, example613BoundaryLift, example613InletJumpLift, example613CornerJumpLift]

private theorem shiftedInletAngle_re (δ : ℝ) (x : V) :
    (shiftedInletAngle δ (cplane x)).re = x 1 + 1 + δ := by
  rw [shiftedInletAngle, Complex.add_re, inletAnglePoint_re, Complex.ofReal_re]

private theorem shiftedCornerAngle_re (δ : ℝ) (x : V) :
    (shiftedCornerAngle δ (cplane x)).re = 1 - x 0 + δ := by
  rw [shiftedCornerAngle, Complex.add_re, cornerAnglePoint_re, Complex.ofReal_re]

private theorem shiftedCornerAngle_im (δ : ℝ) (x : V) :
    (shiftedCornerAngle δ (cplane x)).im = 1 - x 1 := by
  rw [shiftedCornerAngle, Complex.add_im, cornerAnglePoint_im, Complex.ofReal_im, add_zero]

private theorem regularizedLift_angles_pos {δ : ℝ} (hδ : 0 < δ) {x : V}
    (hx : x ∈ closure (S : Set V)) :
    0 < (shiftedInletAngle δ (cplane x)).re ∧ 0 < (shiftedCornerAngle δ (cplane x)).re := by
  obtain ⟨hx₀, hx₁⟩ := (mem_closure_squareDomain_iff x).mp hx
  rw [shiftedInletAngle_re, shiftedCornerAngle_re]
  exact ⟨by linarith [hx₁.1], by linarith [hx₀.2]⟩

private theorem harmonic_shiftedInlet {δ : ℝ} {x : V}
    (hx : shiftedInletAngle δ (cplane x) ∈ slitPlane) :
    HarmonicAt (fun y : V => (shiftedInletAngle δ (cplane y)).arg) x := by
  have hu := (analytic_inletAnglePoint (cplane x)).add (analyticAt_const (v := (δ : ℂ)))
  have hs : AnalyticAt ℂ (shiftedInletAngle δ) (cplane x) := hu
  have ha : HarmonicAt (fun z : ℂ => (shiftedInletAngle δ z).arg) (cplane x) := by
    simpa only [Function.comp_apply, log_im] using ((analyticAt_clog hx).comp hs).harmonicAt_im
  exact harmonicAt_plane ha

private theorem harmonic_shiftedCorner {δ : ℝ} {x : V}
    (hx : shiftedCornerAngle δ (cplane x) ∈ slitPlane) :
    HarmonicAt (fun y : V => (shiftedCornerAngle δ (cplane y)).arg) x := by
  have hu := (analytic_cornerAnglePoint (cplane x)).add (analyticAt_const (v := (δ : ℂ)))
  have hs : AnalyticAt ℂ (shiftedCornerAngle δ) (cplane x) := hu
  have ha : HarmonicAt (fun z : ℂ => (shiftedCornerAngle δ z).arg) (cplane x) := by
    simpa only [Function.comp_apply, log_im] using ((analyticAt_clog hx).comp hs).harmonicAt_im
  exact harmonicAt_plane ha

/-- Each displaced lift is twice continuously differentiable in a
neighborhood of every point of the closed square. -/
theorem example613RegularizedLift_contDiffAt {δ : ℝ} (hδ : 0 < δ) {x : V}
    (hx : x ∈ closure (S : Set V)) :
    ContDiffAt ℝ 2 (example613RegularizedLift δ) x := by
  obtain ⟨h₁, h₂⟩ := regularizedLift_angles_pos hδ hx
  have hIn := (harmonic_shiftedInlet (Or.inl h₁)).1
  have hCorner := (harmonic_shiftedCorner (Or.inl h₂)).1
  have hi : ContDiffAt ℝ 2 (regularizedInletLift δ) x :=
    contDiffAt_const.sub (hIn.div_const _)
  have hc : ContDiffAt ℝ 2 (regularizedCornerLift δ) x := contDiffAt_const.mul hCorner
  exact (((inletCutoff_smooth.contDiffAt.of_le (by simp)).mul hi).add
    ((cornerCutoff_smooth.contDiffAt.of_le (by simp)).mul hc)).add
      (example613SmoothLift_smooth.contDiffAt.of_le (by simp))

/-- Each positive displacement yields a classical lift on the closed square. -/
theorem example613RegularizedLift_contDiffOnClosure {δ : ℝ} (hδ : 0 < δ) :
    ContDiffOnClosure ℝ 2 (example613RegularizedLift δ) (S : Set V) := by
  refine ⟨fun x hx =>
    (example613RegularizedLift_contDiffAt hδ (subset_closure hx)).contDiffWithinAt,
    fun m hm => ⟨iteratedFDeriv ℝ m (example613RegularizedLift δ), ?_, fun _ _ => rfl⟩⟩
  exact fun x hx =>
    ((example613RegularizedLift_contDiffAt hδ hx).continuousAt_iteratedFDeriv hm).continuousWithinAt

private theorem regularizedInletLift_mem_Icc {δ : ℝ} {x : V}
    (h : 0 ≤ (shiftedInletAngle δ (cplane x)).re) :
    regularizedInletLift δ x ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨hl, hr⟩ := abs_le.mp (abs_arg_le_pi_div_two_iff.mpr h)
  have hL := (le_div_iff₀ Real.pi_pos).2
    (show -(1 / 2 : ℝ) * Real.pi ≤ (shiftedInletAngle δ (cplane x)).arg by linarith)
  have hR := (div_le_iff₀ Real.pi_pos).2
    (show (shiftedInletAngle δ (cplane x)).arg ≤ (1 / 2 : ℝ) * Real.pi by linarith)
  constructor <;> unfold regularizedInletLift <;> linarith only [hL, hR]

private theorem regularizedCornerLift_mem_Icc {δ : ℝ} {x : V}
    (hr : 0 ≤ (shiftedCornerAngle δ (cplane x)).re)
    (hi : 0 ≤ (shiftedCornerAngle δ (cplane x)).im) :
    regularizedCornerLift δ x ∈ Icc (0 : ℝ) 1 := by
  have h₁ := arg_nonneg_iff.mpr hi
  have h₂ := arg_le_pi_div_two_iff.mpr (Or.inl hr)
  refine ⟨mul_nonneg (by positivity) h₁, ?_⟩
  unfold regularizedCornerLift
  rw [div_mul_eq_mul_div, div_le_iff₀ Real.pi_pos]
  linarith only [h₂]

private theorem regularizedLift_mem_Icc_on_sides {δ : ℝ} (hδ : 0 < δ) {s : ℝ}
    (hs : s ∈ Icc (-1 : ℝ) 1) :
    regularizedInletLift δ (referenceSquareFacePoint .bottom s) ∈ Icc (0 : ℝ) 1 ∧
      regularizedCornerLift δ (referenceSquareFacePoint .right s) ∈ Icc (0 : ℝ) 1 := by
  constructor
  · apply regularizedInletLift_mem_Icc
    rw [shiftedInletAngle_re]
    norm_num [referenceSquareFacePoint, hδ.le]
  · apply regularizedCornerLift_mem_Icc
    · rw [shiftedCornerAngle_re]
      norm_num [referenceSquareFacePoint, hδ.le]
    · rw [shiftedCornerAngle_im]
      exact sub_nonneg.mpr hs.2

/-- The smoothed Dirichlet values are between zero and one on the whole
physical boundary, including at the original jumps. -/
theorem example613RegularizedLift_boundary_mem_Icc {δ : ℝ} (hδ : 0 < δ)
    {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) (face : ReferenceSquareFace) :
    example613RegularizedLift δ (referenceSquareFacePoint face s) ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨hB, hR⟩ := regularizedLift_mem_Icc_on_sides hδ hs
  cases face
  · let a := regularizedInletLift δ (referenceSquareFacePoint .bottom s)
    have h : example613RegularizedLift δ (referenceSquareFacePoint .bottom s) =
        jumpCutoff s * a + bottomContinuousDatum s := by
      norm_num [example613RegularizedLift, inletCutoff, cornerCutoff, example613SmoothLift,
        referenceSquareFacePoint, jumpCutoff_at_zero, jumpCutoff_at_minus_two,
        rightContinuousDatum_minus_one, a]
    rw [h]
    by_cases hs' : 0 < s
    · simp only [bottomContinuousDatum, hs', ↓reduceIte]
      have hδ := jumpCutoff_mem_Icc s
      exact ⟨add_nonneg (mul_nonneg hδ.1 hB.1) (sub_nonneg.mpr hδ.2),
        by linarith [mul_le_of_le_one_right hδ.1 hB.2]⟩
    · simp only [bottomContinuousDatum, hs', ↓reduceIte, add_zero]
      exact ⟨mul_nonneg (jumpCutoff_mem_Icc _).1 hB.1,
        mul_le_one_of_mem_Icc (jumpCutoff_mem_Icc _) hB⟩
  · have hc : regularizedCornerLift δ (referenceSquareFacePoint .top s) = 0 := by
      have harg : (shiftedCornerAngle δ (cplane (referenceSquareFacePoint .top s))).arg = 0 := by
        apply arg_eq_zero_iff.mpr
        rw [shiftedCornerAngle_re, shiftedCornerAngle_im]
        exact ⟨add_nonneg (sub_nonneg.mpr hs.2) hδ.le, by norm_num [referenceSquareFacePoint]⟩
      rw [regularizedCornerLift, harg, mul_zero]
    rw [example613RegularizedLift, hc]
    norm_num [inletCutoff, example613SmoothLift, referenceSquareFacePoint, jumpCutoff_at_two,
      rightContinuousDatum_one]
  · norm_num [example613RegularizedLift, inletCutoff, cornerCutoff, example613SmoothLift,
      referenceSquareFacePoint, jumpCutoff_at_minus_one, jumpCutoff_at_minus_two,
      bottomContinuousDatum_minus_one]
  · let a := regularizedCornerLift δ (referenceSquareFacePoint .right s)
    have h : example613RegularizedLift δ (referenceSquareFacePoint .right s) =
        jumpCutoff (s - 1) * a + (1 - jumpCutoff (s - 1)) := by
      norm_num [example613RegularizedLift, inletCutoff, cornerCutoff, example613SmoothLift,
        referenceSquareFacePoint, jumpCutoff_at_one, jumpCutoff_at_zero, bottomContinuousDatum_one,
        rightContinuousDatum, a]
    rw [h]
    have hδ := jumpCutoff_mem_Icc (s - 1)
    exact ⟨add_nonneg (mul_nonneg hδ.1 hR.1) (sub_nonneg.mpr hδ.2),
      by linarith [mul_le_of_le_one_right hδ.1 hR.2]⟩

private theorem regularizedLift_joint_contDiffAt {q : ℝ × V}
    (hb : shiftedInletAngle q.1 (cplane q.2) ∈ slitPlane)
    (hc : shiftedCornerAngle q.1 (cplane q.2) ∈ slitPlane) :
    ContDiffAt ℝ 2 (fun t : ℝ × V => example613RegularizedLift t.1 t.2) q := by
  let zB (t : ℝ × V) := shiftedInletAngle t.1 (cplane t.2)
  let zC (t : ℝ × V) := shiftedCornerAngle t.1 (cplane t.2)
  have hplane : ContDiff ℝ 2 (fun t : ℝ × V => cplane t.2) :=
    (cplane).contDiff.comp contDiff_snd
  have hdisp : ContDiff ℝ 2 (fun t : ℝ × V => (t.1 : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp contDiff_fst
  have hB : ContDiff ℝ 2 zB :=
    ((contDiff_const.mul (hplane.add contDiff_const)).add hdisp)
  have hC : ContDiff ℝ 2 zC :=
    ((contDiff_const.sub hplane).add hdisp)
  have harg {z : (ℝ × V) → ℂ} (hz : ContDiff ℝ 2 z) (hq : z q ∈ slitPlane) :
      ContDiffAt ℝ 2 (fun t => (z t).arg) q := by
    have hlog : ContDiffAt ℝ 2 Complex.log (z q) :=
      ((analyticAt_clog hq).contDiffAt (n := 2)).restrict_scalars ℝ
    have hcl := (hlog.comp q hz.contDiffAt).continuousLinearMap_comp Complex.imCLM
    change ContDiffAt ℝ 2 (fun t => (Complex.log (z t)).im) q at hcl
    simpa only [log_im] using hcl
  have hi : ContDiffAt ℝ 2 (fun t : ℝ × V => regularizedInletLift t.1 t.2) q :=
    contDiffAt_const.sub ((harg hB hb).div_const _)
  have hj : ContDiffAt ℝ 2 (fun t : ℝ × V => regularizedCornerLift t.1 t.2) q :=
    contDiffAt_const.mul (harg hC hc)
  have hBn : ContDiffAt ℝ 2 (fun t : ℝ × V => inletCutoff t.2) q :=
    (inletCutoff_smooth.of_le (by simp)).contDiffAt.comp q contDiffAt_snd
  have hCn : ContDiffAt ℝ 2 (fun t : ℝ × V => cornerCutoff t.2) q :=
    (cornerCutoff_smooth.of_le (by simp)).contDiffAt.comp q contDiffAt_snd
  have hL : ContDiffAt ℝ 2 (fun t : ℝ × V => example613SmoothLift t.2) q :=
    (example613SmoothLift_smooth.of_le (by simp)).contDiffAt.comp q contDiffAt_snd
  exact ((hBn.mul hi).add (hCn.mul hj)).add hL

private theorem contDiffAt_joint_fderiv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → V → F} {q : ℝ × V} {m n : WithTop ℕ∞}
    (hf : ContDiffAt ℝ n (fun t : ℝ × V => f t.1 t.2) q) (hm : m + 1 ≤ n) :
    ContDiffAt ℝ m (fun t : ℝ × V => fderiv ℝ (f t.1) t.2) q := by
  let g (p : ℝ × V) (y : V) := f p.1 y
  apply ContDiffAt.fderiv (f := g) _ (g := Prod.snd) contDiffAt_snd hm
  have hmap : ContDiff ℝ n (fun t : (ℝ × V) × V => (t.1.1, t.2)) := by fun_prop
  exact hf.comp (q, q.2) hmap.contDiffAt

private theorem regularizedLift_joint_continuous_laplacian {q : ℝ × V}
    (hb : shiftedInletAngle q.1 (cplane q.2) ∈ slitPlane)
    (hc : shiftedCornerAngle q.1 (cplane q.2) ∈ slitPlane) :
    ContinuousAt (fun t : ℝ × V => Δ (example613RegularizedLift t.1) t.2) q := by
  have h₁ := contDiffAt_joint_fderiv (f := example613RegularizedLift) (m := 1) (n := 2)
    (regularizedLift_joint_contDiffAt hb hc) (by decide)
  have h₂ := contDiffAt_joint_fderiv (f := fun δ => fderiv ℝ (example613RegularizedLift δ))
    (m := 0) (n := 1) h₁ (by decide)
  have he (i : Fin 2) :
      ContinuousAt (fun t : ℝ × V =>
        fderiv ℝ (fderiv ℝ (example613RegularizedLift t.1)) t.2
          (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)) q :=
    (h₂.continuousAt.clm_apply continuousAt_const).clm_apply continuousAt_const
  have hrep : (fun t : ℝ × V => Δ (example613RegularizedLift t.1) t.2) =
      fun t => fderiv ℝ (fderiv ℝ (example613RegularizedLift t.1)) t.2
          (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) +
        fderiv ℝ (fderiv ℝ (example613RegularizedLift t.1)) t.2
          (EuclideanSpace.single 1 1) (EuclideanSpace.single 1 1) := by
    funext t
    rw [EuclideanSpace.laplacian_eq_sum_fderiv_fderiv_single, Fin.sum_univ_two]
  rw [hrep]
  exact (he 0).add (he 1)

private theorem tendsto_slice {A : Type*} [TopologicalSpace A] {F : ℝ × V → A}
    {x : V} (h : ContinuousAt F ((0 : ℝ), x)) :
    Tendsto (fun δ : ℝ => F (δ, x)) (𝓝 0) (𝓝 (F (0, x))) := by
  have ht : Continuous (fun δ : ℝ => (δ, x)) := continuous_id.prodMk continuous_const
  exact h.tendsto.comp (ht.tendsto 0)

/-- The displaced lift, its spatial derivative and its spatial Laplacian
converge pointwise at every interior point as the pole displacement vanishes. -/
theorem example613RegularizedLift_tendsto {x : V} (hx : x ∈ (S : Set V)) :
    Tendsto (fun δ : ℝ => example613RegularizedLift δ x) (𝓝 0) (𝓝 (example613BoundaryLift x)) ∧
      Tendsto (fun δ : ℝ => fderiv ℝ (example613RegularizedLift δ) x)
        (𝓝 0) (𝓝 (fderiv ℝ example613BoundaryLift x)) ∧
      Tendsto (fun δ : ℝ => Δ (example613RegularizedLift δ) x)
        (𝓝 0) (𝓝 (Δ example613BoundaryLift x)) := by
  have hb : shiftedInletAngle 0 (cplane x) ∈ slitPlane :=
    Or.inl (by rw [shiftedInletAngle_re]; linarith only [hx.2.1])
  have hc : shiftedCornerAngle 0 (cplane x) ∈ slitPlane :=
    Or.inl (by rw [shiftedCornerAngle_re]; linarith only [hx.1.2])
  have h₁ : ContinuousAt (fun t : ℝ × V => example613RegularizedLift t.1 t.2) ((0 : ℝ), x) :=
    (regularizedLift_joint_contDiffAt (q := (0, x)) hb hc).continuousAt
  have h₂ : ContinuousAt (fun t : ℝ × V => fderiv ℝ (example613RegularizedLift t.1) t.2)
      ((0 : ℝ), x) :=
    (contDiffAt_joint_fderiv (f := example613RegularizedLift) (m := 1) (n := 2)
      (regularizedLift_joint_contDiffAt (q := (0, x)) hb hc) (by decide)).continuousAt
  have h₃ : ContinuousAt (fun t : ℝ × V => Δ (example613RegularizedLift t.1) t.2) ((0 : ℝ), x) :=
    regularizedLift_joint_continuous_laplacian (q := (0, x)) hb hc
  refine ⟨?_, ?_, ?_⟩
  · have h := tendsto_slice h₁
    rwa [example613RegularizedLift_zero] at h
  · have h := tendsto_slice h₂
    rwa [example613RegularizedLift_zero] at h
  · have h := tendsto_slice h₃
    rwa [example613RegularizedLift_zero] at h

private theorem slitPlane_add_nonneg {z : ℂ} (hz : z ∈ slitPlane) {δ : ℝ} (hδ : 0 ≤ δ) :
    z + δ ∈ slitPlane := by
  rw [mem_slitPlane_iff, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    add_zero]
  rcases hz with h | h
  · exact Or.inl (add_pos_of_pos_of_nonneg h hδ)
  · exact Or.inr h

private theorem regularizedInlet_harmonic {δ : ℝ} {x : V}
    (hx : shiftedInletAngle δ (cplane x) ∈ slitPlane) :
    HarmonicAt (regularizedInletLift δ) x := by
  have he : regularizedInletLift δ = (fun _ : V => (1 / 2 : ℝ)) -
      Real.pi⁻¹ • (fun y : V => (shiftedInletAngle δ (cplane y)).arg) := by
    funext y
    simp only [regularizedInletLift, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]
  rw [he]
  exact (harmonicAt_const _).sub ((harmonic_shiftedInlet hx).const_smul)

private theorem regularizedCorner_harmonic {δ : ℝ} {x : V}
    (hx : shiftedCornerAngle δ (cplane x) ∈ slitPlane) :
    HarmonicAt (regularizedCornerLift δ) x :=
  (harmonic_shiftedCorner hx).const_smul

private theorem regularizedLift_eq_inlet (δ : ℝ) {x : V} (hx : x ∈ inletJumpNeighborhood) :
    example613RegularizedLift δ x = regularizedInletLift δ x + example613SmoothLift x := by
  have h₀ : |x 0| < 1 / 4 := hx.1
  have h₁ : |x 1 + 1| < 1 / 4 := hx.2
  have hfar : 1 / 2 ≤ |x 0 - 1| := by
    have h := le_abs_self (1 - x 0)
    rw [show (1 - x 0 : ℝ) = -(x 0 - 1) by ring, abs_neg] at h
    linarith [h, le_abs_self (x 0)]
  simp only [example613RegularizedLift, inletCutoff, cornerCutoff, jumpCutoff_one h₀.le,
    jumpCutoff_one h₁.le, jumpCutoff_zero hfar, one_mul, zero_mul, add_zero]

private theorem regularizedLift_eq_corner (δ : ℝ) {x : V} (hx : x ∈ cornerJumpNeighborhood) :
    example613RegularizedLift δ x = regularizedCornerLift δ x + example613SmoothLift x := by
  have h₀ : |x 0 - 1| < 1 / 4 := hx.1
  have h₁ : |x 1 - 1| < 1 / 4 := hx.2
  have hfar : 1 / 2 ≤ |x 0| := by linarith [(abs_lt.mp h₀).1, le_abs_self (x 0)]
  simp only [example613RegularizedLift, inletCutoff, cornerCutoff, jumpCutoff_one h₀.le,
    jumpCutoff_one h₁.le, jumpCutoff_zero hfar, one_mul, zero_mul, zero_add]

set_option maxHeartbeats 1100000 in
-- Each angle remains harmonic in the neighborhood where its cutoff is one.
/-- The full lift and its displaced approximants have a common bound on
the spatial Laplacian, for displacements between zero and one. -/
theorem example613RegularizedLift_laplacian_uniform :
    ∃ M : ℝ, ∀ δ ∈ Icc (0 : ℝ) 1, ∀ x ∈ (S : Set V),
      |Δ (example613RegularizedLift δ) x| ≤ M := by
  let U := inletJumpNeighborhood ∪ cornerJumpNeighborhood
  let K := (Icc (0 : ℝ) 1 ×ˢ closure (S : Set V)) \ Prod.snd ⁻¹' U
  have hK₀ : IsCompact (closure (S : Set V)) :=
    squareStokesBoundaryData.isBounded.isCompact_closure
  have hU : IsOpen U := isOpen_inletJumpNeighborhood.union isOpen_cornerJumpNeighborhood
  have hK : IsCompact K := (isCompact_Icc.prod hK₀).diff (hU.preimage continuous_snd)
  have hbot : referenceSquareFacePoint .bottom 0 ∈ U := Or.inl (by
    norm_num [inletJumpNeighborhood, referenceSquareFacePoint])
  have htop : referenceSquareFacePoint .top 1 ∈ U := Or.inr (by
    norm_num [cornerJumpNeighborhood, referenceSquareFacePoint])
  have hCD : ContinuousOn (fun t : ℝ × V => Δ (example613RegularizedLift t.1) t.2) K := by
    rintro ⟨δ, x⟩ ⟨⟨hδ, hx⟩, hxu⟩
    change x ∉ U at hxu
    have hb : shiftedInletAngle δ (cplane x) ∈ slitPlane := slitPlane_add_nonneg
      (square_inletAnglePoint_slit hx (fun h => hxu (by change x = _ at h; rwa [h]))) hδ.1
    have hc : shiftedCornerAngle δ (cplane x) ∈ slitPlane := slitPlane_add_nonneg
      (square_cornerAnglePoint_slit hx (fun h => hxu (by change x = _ at h; rwa [h]))) hδ.1
    exact (regularizedLift_joint_continuous_laplacian (q := (δ, x)) hb hc).continuousWithinAt
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hCD
  have hLs : Continuous (Δ example613SmoothLift) :=
    continuous_iff_continuousAt.2 fun _ =>
      continuousAt_laplacian_plane (example613SmoothLift_smooth.contDiffAt.of_le (by simp))
  obtain ⟨D, hD⟩ := hK₀.exists_bound_of_continuousOn hLs.continuousOn
  refine ⟨max C D, fun δ hδ x hx => ?_⟩
  by_cases hn : x ∈ U
  · have hL : ContDiffAt ℝ 2 example613SmoothLift x :=
      example613SmoothLift_smooth.contDiffAt.of_le (by simp)
    have heq : Δ (example613RegularizedLift δ) x = Δ example613SmoothLift x := by
      rcases hn with hb' | hc'
      · have hz : shiftedInletAngle δ (cplane x) ∈ slitPlane :=
          Or.inl (by rw [shiftedInletAngle_re]; linarith only [hδ.1, hx.2.1])
        have h := regularizedInlet_harmonic hz
        have he : example613RegularizedLift δ =ᶠ[𝓝 x]
            regularizedInletLift δ + example613SmoothLift :=
          eventually_of_mem (isOpen_inletJumpNeighborhood.mem_nhds hb') fun _ hy =>
            regularizedLift_eq_inlet δ hy
        have hzero : Δ (regularizedInletLift δ) x = 0 := h.2.eq_of_nhds
        rw [(laplacian_congr_nhds he).eq_of_nhds, h.1.laplacian_add hL, hzero, zero_add]
      · have hz : shiftedCornerAngle δ (cplane x) ∈ slitPlane :=
          Or.inl (by rw [shiftedCornerAngle_re]; linarith only [hδ.1, hx.1.2])
        have h := regularizedCorner_harmonic hz
        have he : example613RegularizedLift δ =ᶠ[𝓝 x]
            regularizedCornerLift δ + example613SmoothLift :=
          eventually_of_mem (isOpen_cornerJumpNeighborhood.mem_nhds hc') fun _ hy =>
            regularizedLift_eq_corner δ hy
        have hzero : Δ (regularizedCornerLift δ) x = 0 := h.2.eq_of_nhds
        rw [(laplacian_congr_nhds he).eq_of_nhds, h.1.laplacian_add hL, hzero, zero_add]
    rw [heq, ← Real.norm_eq_abs]
    exact (hD x (subset_closure hx)).trans (le_max_right _ _)
  · rw [← Real.norm_eq_abs]
    exact (hC (δ, x) ⟨⟨hδ, subset_closure hx⟩, hn⟩).trans (le_max_left _ _)

private theorem norm_le_norm_add_shift {z : ℂ} (hz : 0 ≤ z.re) {δ : ℝ} (hδ : 0 ≤ δ) :
    ‖z‖ ≤ ‖z + δ‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply,
    Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, add_zero]
  nlinarith [mul_nonneg hz hδ, sq_nonneg δ]

private theorem norm_fderiv_shifted_arg {F : ℂ → ℂ} {d : ℂ} {x : V}
    (hF : HasDerivAt F d (cplane x)) (hd : ‖d‖ = 1)
    (hx : 0 < (F (cplane x)).re) {δ : ℝ} (hδ : 0 ≤ δ) :
    ‖fderiv ℝ (fun y : V => (F (cplane y) + (δ : ℂ)).arg) x‖ ≤ ‖F (cplane x)‖⁻¹ := by
  have hslit : F (cplane x) + (δ : ℂ) ∈ slitPlane := slitPlane_add_nonneg (Or.inl hx) hδ
  have h := norm_fderiv_complexIm (x := x) ((hF.add_const (δ : ℂ)).clog hslit)
  rw [norm_div, hd, one_div] at h
  have hne : F (cplane x) ≠ 0 := fun he => by rw [he, Complex.zero_re] at hx; exact (lt_irrefl 0) hx
  have hpos : 0 < ‖F (cplane x)‖ := norm_pos_iff.mpr hne
  exact (by simpa only [log_im] using h :
    ‖fderiv ℝ (fun y : V => (F (cplane y) + (δ : ℂ)).arg) x‖ ≤
      ‖F (cplane x) + (δ : ℂ)‖⁻¹).trans
        (inv_anti₀ hpos (norm_le_norm_add_shift hx.le hδ))

private theorem shiftedAngles_norm_fderiv {x : V} (hx : x ∈ (S : Set V))
    {δ : ℝ} (hδ : 0 ≤ δ) :
    ‖fderiv ℝ (regularizedInletLift δ) x‖ ≤
      Real.pi⁻¹ * ‖x - referenceSquareFacePoint .bottom 0‖⁻¹ ∧
    ‖fderiv ℝ (regularizedCornerLift δ) x‖ ≤
      (2 / Real.pi) * ‖x - referenceSquareFacePoint .top 1‖⁻¹ := by
  let z := cplane x
  have hB : HasDerivAt inletAnglePoint (-I) z := by
    change HasDerivAt (fun t : ℂ => -I * (t + I)) (-I) z
    simpa only [mul_one, id_eq] using (((hasDerivAt_id z).add_const I).const_mul (-I))
  have hC : HasDerivAt cornerAnglePoint (-1) z := (hasDerivAt_id z).const_sub (1 + I)
  have hBp : 0 < (inletAnglePoint z).re := by rw [inletAnglePoint_re]; linarith only [hx.2.1]
  have hCp : 0 < (cornerAnglePoint z).re := by rw [cornerAnglePoint_re]; linarith only [hx.1.2]
  have hdB := norm_fderiv_shifted_arg hB (by simp) hBp hδ
  have hdC := norm_fderiv_shifted_arg hC (by simp) hCp hδ
  rw [inletAnglePoint_norm] at hdB
  rw [cornerAnglePoint_norm] at hdC
  let f (y : V) := (shiftedInletAngle δ (cplane y)).arg
  let g (y : V) := (shiftedCornerAngle δ (cplane y)).arg
  have hf : DifferentiableAt ℝ f x :=
    (harmonic_shiftedInlet (slitPlane_add_nonneg (Or.inl hBp) hδ)).1.differentiableAt (by decide)
  have hg : DifferentiableAt ℝ g x :=
    (harmonic_shiftedCorner (slitPlane_add_nonneg (Or.inl hCp) hδ)).1.differentiableAt (by decide)
  have hInlet : regularizedInletLift δ = (fun _ : V => (1 / 2 : ℝ)) - Real.pi⁻¹ • f := by
    funext y
    simp only [regularizedInletLift, f, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]
  have hCorner : regularizedCornerLift δ = (2 / Real.pi) • g := rfl
  constructor
  · rw [hInlet, fderiv_sub (differentiableAt_const _) (hf.const_smul _),
      fderiv_const_apply, zero_sub, fderiv_const_smul hf, norm_neg, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr Real.pi_pos.le)]
    exact mul_le_mul_of_nonneg_left hdB (inv_nonneg.mpr Real.pi_pos.le)
  · rw [hCorner, fderiv_const_smul hg, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (by norm_num) Real.pi_pos.le)]
    exact mul_le_mul_of_nonneg_left hdC (div_nonneg (by norm_num) Real.pi_pos.le)

set_option maxHeartbeats 1000000 in
-- The product rules involve derivatives in the concrete Euclidean plane.
/-- The displacements share a single spatial-gradient majorant in
$L^{4/3}$, including zero displacement. -/
theorem example613RegularizedLift_fderiv_majorant :
    ∃ G : V → ℝ, MemLp G (4 / 3 : ℝ≥0∞) (volume.restrict (S : Set V)) ∧
      ∀ δ ≥ 0, ∀ x ∈ (S : Set V), ‖fderiv ℝ (example613RegularizedLift δ) x‖ ≤ G x := by
  let rb (x : V) := Real.pi⁻¹ * ‖x - referenceSquareFacePoint .bottom 0‖⁻¹
  let rc (x : V) := (2 / Real.pi) * ‖x - referenceSquareFacePoint .top 1‖⁻¹
  let G (x : V) :=
    (‖fderiv ℝ inletCutoff x‖ + rb x) + (‖fderiv ℝ cornerCutoff x‖ + rc x) +
      ‖fderiv ℝ example613SmoothLift x‖
  have hb := (memLp_jump_inverse_distance (referenceSquareFacePoint .bottom 0)).const_mul Real.pi⁻¹
  have hc := (memLp_jump_inverse_distance (referenceSquareFacePoint .top 1)).const_mul (2 / Real.pi)
  refine ⟨G, (((memLp_fderiv_smooth inletCutoff_smooth).norm.add hb).add
    ((memLp_fderiv_smooth cornerCutoff_smooth).norm.add hc)).add
      (memLp_fderiv_smooth example613SmoothLift_smooth).norm, ?_⟩
  intro δ hδ x hx
  have hB : 0 < (shiftedInletAngle δ (cplane x)).re := by
    rw [shiftedInletAngle_re]
    linarith only [hx.2.1, hδ]
  have hC : 0 < (shiftedCornerAngle δ (cplane x)).re := by
    rw [shiftedCornerAngle_re]
    linarith only [hx.1.2, hδ]
  have hi' := (regularizedInlet_harmonic (Or.inl hB)).1.differentiableAt (by decide)
  have hj' := (regularizedCorner_harmonic (Or.inl hC)).1.differentiableAt (by decide)
  have hb' := inletCutoff_smooth.differentiable (by simp) x
  have hc' := cornerCutoff_smooth.differentiable (by simp) x
  have hL' := example613SmoothLift_smooth.differentiable (by simp) x
  obtain ⟨hBI, hCI⟩ := jumpCutoffs_bounds x
  have hi := regularizedInletLift_mem_Icc hB.le
  have hj := regularizedCornerLift_mem_Icc hC.le (by
    rw [shiftedCornerAngle_im]
    exact sub_nonneg.mpr hx.2.2.le)
  obtain ⟨hdB, hdC⟩ := shiftedAngles_norm_fderiv hx hδ
  let f := fun y => inletCutoff y * regularizedInletLift δ y
  let g := fun y => cornerCutoff y * regularizedCornerLift δ y
  have hf : ‖fderiv ℝ f x‖ ≤ ‖fderiv ℝ inletCutoff x‖ + rb x :=
    (localized_norm_fderiv_le hb' hi' hBI hi).trans (add_le_add le_rfl hdB)
  have hg : ‖fderiv ℝ g x‖ ≤ ‖fderiv ℝ cornerCutoff x‖ + rc x :=
    (localized_norm_fderiv_le hc' hj' hCI hj).trans (add_le_add le_rfl hdC)
  have hf' : DifferentiableAt ℝ f x := hb'.mul hi'
  have hg' : DifferentiableAt ℝ g x := hc'.mul hj'
  change ‖fderiv ℝ (f + g + example613SmoothLift) x‖ ≤ G x
  rw [fderiv_add (hf'.add hg') hL', fderiv_add hf' hg']
  exact (norm_add_le _ _).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add hf hg)) le_rfl)

end RegularizedLift

end

end ElmanSilvesterWathen.Chapter06
