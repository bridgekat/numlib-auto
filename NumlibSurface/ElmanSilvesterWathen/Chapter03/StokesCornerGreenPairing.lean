/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import NumlibSurface.ElmanSilvesterWathen.Chapter03.StokesStepCornerMode

/-!
# The dual stream Green pairing at the step corner

The reciprocal stream exponents are `1 + α` and `1 - α`. For their common
clamped angular profile the radius-weighted Green pairing has a strictly
negative, radius-independent normalization.

## Deviations from the source

* **Remark 3.10** of [elman2014finite]. The normalization is a local prerequisite
  for extracting a coefficient. The transport of the pairing to the prescribed
  inlet data and the nonzero moment of those data are separate problems.
-/

namespace ElmanSilvesterWathen.Chapter03

open Filter InnerProductSpace MeasureTheory Set intervalIntegral
open scoped ContDiff Interval Laplacian Topology

noncomputable section

local notation "β" => (3 * Real.pi / 4)
local notation "F" => stokesCornerAngular

private theorem cornerGreen_contDiff (α : ℝ) : ContDiff ℝ ∞ (F α) := by
  unfold stokesCornerAngular
  fun_prop

/-- Changing the sign of the velocity exponent negates the even angular
profile. The dual stream can therefore be normalized with the primal profile. -/
theorem stokesCornerAngular_negExponent (α : ℝ) : F (-α) = fun θ ↦ -F α θ := by
  funext θ
  unfold stokesCornerAngular
  rw [show -α - 1 = -(α + 1) by ring, show -α + 1 = -(α - 1) by ring]
  simp only [neg_mul, Real.cos_neg]
  ring

/-- A negative root supplies a clamped dual Stokes mode on the same wedge. -/
theorem stokesCornerDual_stokesEquations {α : ℝ}
    (hroot : Real.sin (2 * β * α) = α) :
    StokesEquations stokesCornerWedge (stokesCornerVelocity (-α)) (stokesCornerPressure (-α)) 0 ∧
      ∀ r : ℝ, 0 < r →
        stokesCornerVelocity (-α) (Curvilinear.polarPoint (EuclideanSpace.basisFun (Fin 2) ℝ)
          r (-β)) = 0 ∧
        stokesCornerVelocity (-α) (Curvilinear.polarPoint (EuclideanSpace.basisFun (Fin 2) ℝ)
          r β) = 0 := by
  have hneg : Real.sin (2 * β * (-α)) = -α := by
    rw [mul_neg, Real.sin_neg, hroot]
  exact ⟨stokesCornerMode_stokesEquations (-α), fun _ hr ↦ stokesCornerVelocity_noSlip hneg hr⟩

/-- The angular factor of the Laplacian of a separated stream of degree `q`. -/
def stokesCornerAngularLap (q : ℝ) (f : ℝ → ℝ) (θ : ℝ) : ℝ :=
  deriv (deriv f) θ + q ^ 2 * f θ

/-- Polar circle traces of a separated stream and its radial derivative. -/
def stokesCornerCircleStream (q : ℝ) (f : ℝ → ℝ) (r θ : ℝ) : ℝ :=
  r ^ q * f θ

/-- Polar circle traces of the separated Laplacian. -/
def stokesCornerCircleLap (q : ℝ) (f : ℝ → ℝ) (r θ : ℝ) : ℝ :=
  r ^ (q - 2) * stokesCornerAngularLap q f θ

/-- Green's fourth-order boundary expression with outward radial orientation
and the physical arclength factor `r`. The four radial derivatives are
ordinary derivatives along the polar curves. -/
def stokesCornerCircleGreenPairing (q s : ℝ) (f g : ℝ → ℝ) (r : ℝ) : ℝ :=
  ∫ θ in (-β)..β, r *
    (stokesCornerCircleStream s g r θ * deriv (fun t ↦ stokesCornerCircleLap q f t θ) r -
      stokesCornerCircleLap q f r θ * deriv (fun t ↦ stokesCornerCircleStream s g t θ) r -
      stokesCornerCircleStream q f r θ * deriv (fun t ↦ stokesCornerCircleLap s g t θ) r +
      stokesCornerCircleLap s g r θ * deriv (fun t ↦ stokesCornerCircleStream q f t θ) r)

private theorem cornerGreen_deriv_rpow (q c : ℝ) {r : ℝ} (hr : 0 < r) :
    deriv (fun t : ℝ ↦ t ^ q * c) r = q * r ^ (q - 1) * c :=
  ((Real.hasDerivAt_rpow_const (p := q) (.inl hr.ne')).mul_const c).deriv

/-- The Green expression for separated streams scales as `r ^ (q+s-2)`. -/
theorem stokesCornerCircleGreenPairing_scale {r : ℝ} (hr : 0 < r)
    (q s : ℝ) (f g : ℝ → ℝ) :
    stokesCornerCircleGreenPairing q s f g r =
      r ^ (q + s - 2) *
        ∫ θ in (-β)..β,
          (q - s - 2) * g θ * stokesCornerAngularLap q f θ +
            (q - s + 2) * f θ * stokesCornerAngularLap s g θ := by
  unfold stokesCornerCircleGreenPairing
  rw [← intervalIntegral.integral_const_mul]
  apply integral_congr
  intro θ _
  simp only [stokesCornerCircleStream, stokesCornerCircleLap, cornerGreen_deriv_rpow _ _ hr]
  have h₁ : r * r ^ s * r ^ (q - 2 - 1) = r ^ (q + s - 2) := by
    calc
      _ = r ^ (1 : ℝ) * r ^ s * r ^ (q - 2 - 1) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hr, ← Real.rpow_add hr]; congr 1; ring
  have h₂ : r * r ^ (q - 2) * r ^ (s - 1) = r ^ (q + s - 2) := by
    calc
      _ = r ^ (1 : ℝ) * r ^ (q - 2) * r ^ (s - 1) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hr, ← Real.rpow_add hr]; congr 1; ring
  have h₃ : r * r ^ q * r ^ (s - 2 - 1) = r ^ (q + s - 2) := by
    calc
      _ = r ^ (1 : ℝ) * r ^ q * r ^ (s - 2 - 1) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hr, ← Real.rpow_add hr]; congr 1; ring
  have h₄ : r * r ^ (s - 2) * r ^ (q - 1) = r ^ (q + s - 2) := by
    calc
      _ = r ^ (1 : ℝ) * r ^ (s - 2) * r ^ (q - 1) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hr, ← Real.rpow_add hr]; congr 1; ring
  linear_combination (q - 2) * g θ * stokesCornerAngularLap q f θ * h₁ -
    s * g θ * stokesCornerAngularLap q f θ * h₂ -
    (s - 2) * f θ * stokesCornerAngularLap s g θ * h₃ +
    q * f θ * stokesCornerAngularLap s g θ * h₄

/-- The nonzero normalization of the reciprocal stream modes. -/
theorem stokesCornerCircleGreenPairing_normalization {α r : ℝ}
    (hroot : Real.sin (2 * β * α) = α) (hr : 0 < r) :
    stokesCornerCircleGreenPairing (1 + α) (1 - α) (F α) (F α) r =
      -4 * α * ((∫ θ in (-β)..β, (deriv (F α) θ) ^ 2) +
        (1 - α ^ 2) * ∫ θ in (-β)..β, (F α θ) ^ 2) := by
  let f := F α
  have hs : ContDiff ℝ ∞ f := cornerGreen_contDiff α
  have hd : ContDiff ℝ ∞ (deriv f) := (contDiff_infty_iff_deriv.mp hs).2
  have hdd : Continuous (deriv (deriv f)) := hd.continuous_deriv (by simp)
  obtain ⟨h₁, h₂, _, _⟩ := stokesCornerAngular_clamped hroot
  have hparts := integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := -β) (b := β) hs.continuous.continuousOn hd.continuous.continuousOn
    (fun t _ ↦ (hs.differentiable (by simp) t).hasDerivAt)
    (fun t _ ↦ (hd.differentiable (by simp) t).hasDerivAt)
    (hd.continuous.intervalIntegrable _ _) (hdd.intervalIntegrable _ _)
  change f (-β) = 0 at h₁
  change f β = 0 at h₂
  rw [h₁, h₂, zero_mul, zero_mul, sub_self, zero_sub] at hparts
  rw [stokesCornerCircleGreenPairing_scale hr, show 1 + α + (1 - α) - 2 = 0 by ring,
    Real.rpow_zero, one_mul]
  change _ = -4 * α * ((∫ θ in (-β)..β, (deriv f θ) ^ 2) + (1 - α ^ 2) *
    ∫ θ in (-β)..β, (f θ) ^ 2)
  have he : (fun θ ↦ (1 + α - (1 - α) - 2) * f θ * stokesCornerAngularLap (1 + α) f θ +
        (1 + α - (1 - α) + 2) * f θ * stokesCornerAngularLap (1 - α) f θ) =
      fun θ ↦ 4 * α * (f θ * deriv (deriv f) θ + (α ^ 2 - 1) * (f θ) ^ 2) := by
    funext θ
    unfold stokesCornerAngularLap
    ring
  change (∫ θ in (-β)..β, (1 + α - (1 - α) - 2) * f θ * stokesCornerAngularLap (1 + α) f θ +
      (1 + α - (1 - α) + 2) * f θ * stokesCornerAngularLap (1 - α) f θ) = _
  have hA : IntervalIntegrable (fun t ↦ f t * deriv (deriv f) t) volume (-β) β :=
    (hs.continuous.mul hdd).intervalIntegrable _ _
  have hB : IntervalIntegrable (fun t ↦ (α ^ 2 - 1) * f t ^ 2) volume (-β) β :=
    (continuous_const.mul (hs.continuous.pow 2)).intervalIntegrable _ _
  rw [he, intervalIntegral.integral_const_mul, intervalIntegral.integral_add hA hB,
    intervalIntegral.integral_const_mul, hparts]
  simp only [pow_two]
  ring

/-- The reciprocal normalization has strictly negative sign for the sublinear
positive root, at every positive radius. -/
theorem stokesCornerCircleGreenPairing_neg {α r : ℝ} (hα : 0 < α) (hα₁ : α < 1)
    (hroot : Real.sin (2 * β * α) = α) (hr : 0 < r) :
    stokesCornerCircleGreenPairing (1 + α) (1 - α) (F α) (F α) r < 0 := by
  have hβ : 0 < β := by linarith [Real.pi_pos]
  have hab : -β < β := by linarith
  have hs := cornerGreen_contDiff α
  have hf : 0 < ∫ θ in (-β)..β, (F α θ) ^ 2 :=
    integral_pos hab (hs.continuous.pow 2).continuousOn (fun t _ ↦ sq_nonneg _)
      ⟨0, ⟨(neg_nonpos.mpr hβ.le), hβ.le⟩, sq_pos_of_pos (stokesCornerAngular_zero_pos hα hα₁)⟩
  have hd : 0 ≤ ∫ θ in (-β)..β, (deriv (F α) θ) ^ 2 :=
    integral_nonneg hab.le (fun t _ ↦ sq_nonneg _)
  have he : 0 < 1 - α ^ 2 := by nlinarith
  rw [stokesCornerCircleGreenPairing_normalization hroot hr]
  exact mul_neg_of_neg_of_pos (by linarith) (add_pos_of_nonneg_of_pos hd (mul_pos he hf))

/-- The small positive-radius excision arc with the step bisector at `π/4`
lies in the actual physical step interior between its wall endpoints. -/
theorem stokesStepCornerGreenArc_mem {r θ : ℝ} (hr : 0 < r) (hr₁ : r < 1)
    (hθ : θ ∈ Ioo (-β) β) :
    Curvilinear.polarPoint (EuclideanSpace.basisFun (Fin 2) ℝ) r
      (θ + Real.pi / 4) ∈ stepDomain := by
  let t := θ + Real.pi / 4
  let x := Curvilinear.polarPoint (EuclideanSpace.basisFun (Fin 2) ℝ) r t
  have ht₀ : -(Real.pi / 2) < t := by dsimp only [t]; linarith [hθ.1]
  have ht₁ : t < Real.pi := by dsimp only [t]; linarith [hθ.2]
  have hx₀ : x 0 = r * Real.cos t := by
    simp [x, Curvilinear.polarPoint, EuclideanSpace.basisFun_apply, PiLp.smul_apply]
  have hx₁ : x 1 = r * Real.sin t := by
    simp [x, Curvilinear.polarPoint, EuclideanSpace.basisFun_apply, PiLp.smul_apply]
  have hx₀' : |x 0| ≤ r := by
    rw [hx₀, abs_mul, abs_of_pos hr]
    exact mul_le_of_le_one_right hr.le (Real.abs_cos_le_one _)
  have hx₁' : |x 1| ≤ r := by
    rw [hx₁, abs_mul, abs_of_pos hr]
    exact mul_le_of_le_one_right hr.le (Real.abs_sin_le_one _)
  have hpos : 0 < x 0 ∨ 0 < x 1 := by
    by_cases h : t < Real.pi / 2
    · exact Or.inl (hx₀ ▸ mul_pos hr (Real.cos_pos_of_mem_Ioo ⟨ht₀, h⟩))
    · exact Or.inr (hx₁ ▸ mul_pos hr
        (Real.sin_pos_of_pos_of_lt_pi (Real.pi_div_two_pos.trans_le (le_of_not_gt h)) ht₁))
  refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩
  · linarith [(abs_le.mp hx₀').1]
  · linarith [(abs_le.mp hx₀').2]
  · linarith [(abs_le.mp hx₁').1]
  · linarith [(abs_le.mp hx₁').2]
  · intro h
    exact hpos.elim (fun h' ↦ (not_lt_of_ge h.1) h') (fun h' ↦ (not_lt_of_ge h.2) h')

local notation "V" => FlowSpace 2
local notation "point" => Curvilinear.polarPoint (EuclideanSpace.basisFun (Fin 2) ℝ)
local notation "arc" => fun r θ ↦ point r (θ + Real.pi / 4)

private def greenComplex : V ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm

private theorem greenComplex_polar (r θ : ℝ) :
    greenComplex (point r θ) = (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
  apply Complex.ext <;>
    simp [greenComplex, Complex.orthonormalBasisOneI_repr_symm_apply, Curvilinear.polarPoint,
      EuclideanSpace.basisFun_apply, Complex.exp_mul_I, Complex.mul_re, Complex.mul_im]

private theorem cornerGreen_rotate (r θ : ℝ) :
    stokesStepCornerRotation (arc r θ) = point r θ := by
  apply greenComplex.injective
  have he : greenComplex (stokesStepCornerRotation (arc r θ)) =
      (Circle.exp (-(Real.pi / 4)) : ℂ) * greenComplex (arc r θ) := by
    change greenComplex (greenComplex.symm
      (rotation (Circle.exp (-(Real.pi / 4))) (greenComplex (arc r θ)))) = _
    rw [LinearIsometryEquiv.apply_symm_apply, rotation_apply]
  change _ = greenComplex (point r θ)
  rw [he]
  change _ * greenComplex (point r (θ + Real.pi / 4)) = _
  rw [greenComplex_polar, greenComplex_polar, Circle.coe_exp, mul_left_comm, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- The Cartesian stream Green flux on the physical corner arc of the step.
The radial derivative evaluates the actual Cartesian Laplacian along the circle family. -/
def stokesStepStreamGreenFlux (u v : V → ℝ) (r : ℝ) : ℝ :=
  ∫ θ in (-β)..β, r *
    (v (arc r θ) * deriv (fun t ↦ Δ u (arc t θ)) r -
      Δ u (arc r θ) * deriv (fun t ↦ v (arc t θ)) r -
      u (arc r θ) * deriv (fun t ↦ Δ v (arc t θ)) r +
      Δ v (arc r θ) * deriv (fun t ↦ u (arc t θ)) r)

/-- The physical step stream and its Cartesian Laplacian have the separated polar traces. -/
theorem stokesStepCornerStream_polar_traces (α : ℝ) {r θ : ℝ} (hr : 0 < r)
    (hθ : θ ∈ Ioo (-Real.pi) Real.pi) :
    stokesStepCornerStream α (arc r θ) = stokesCornerCircleStream (1 + α) (F α) r θ ∧
      Δ (stokesStepCornerStream α) (arc r θ) = stokesCornerCircleLap (1 + α) (F α) r θ := by
  have hs := stokesCornerStream_polar_traces α hr hθ
  constructor
  · rw [stokesStepCornerStream, cornerGreen_rotate]
    exact hs.1
  · change Δ (stokesCornerStream α ∘ stokesStepCornerRotation) (arc r θ) = _
    rw [stokesStepCornerRotation.laplacian_comp_right, cornerGreen_rotate]
    exact hs.2

/-- The physical step Green flux of the reciprocal pair equals the normalized
separated pairing. The minus sign fixes the dual to the primal angular profile. -/
theorem stokesStepStreamGreenFlux_eq_pairing (α : ℝ) {r : ℝ} (hr : 0 < r) :
    stokesStepStreamGreenFlux (stokesStepCornerStream α) (-stokesStepCornerStream (-α)) r =
      stokesCornerCircleGreenPairing (1 + α) (1 - α) (F α) (F α) r := by
  unfold stokesStepStreamGreenFlux stokesCornerCircleGreenPairing
  apply integral_congr
  intro θ hθ
  have hβ : 0 < β := by linarith [Real.pi_pos]
  rw [uIcc_of_le (by linarith : -β ≤ β)] at hθ
  have ht : θ ∈ Ioo (-Real.pi) Real.pi :=
    ⟨lt_of_lt_of_le (by linarith [Real.pi_pos]) hθ.1, hθ.2.trans_lt (by linarith [Real.pi_pos])⟩
  have hU : (fun t ↦ stokesStepCornerStream α (arc t θ)) =ᶠ[𝓝 r]
      (fun t ↦ stokesCornerCircleStream (1 + α) (F α) t θ) := by
    filter_upwards [Ioi_mem_nhds hr] with t hp
    exact (stokesStepCornerStream_polar_traces α hp ht).1
  have hΔU : (fun t ↦ Δ (stokesStepCornerStream α) (arc t θ)) =ᶠ[𝓝 r]
      (fun t ↦ stokesCornerCircleLap (1 + α) (F α) t θ) := by
    filter_upwards [Ioi_mem_nhds hr] with t hp
    exact (stokesStepCornerStream_polar_traces α hp ht).2
  have hV : (fun t ↦ (-stokesStepCornerStream (-α)) (arc t θ)) =ᶠ[𝓝 r]
      (fun t ↦ stokesCornerCircleStream (1 - α) (F α) t θ) := by
    filter_upwards [Ioi_mem_nhds hr] with t hp
    have hs := (stokesStepCornerStream_polar_traces (-α) hp ht).1
    rw [stokesCornerAngular_negExponent, ← sub_eq_add_neg] at hs
    rw [Pi.neg_apply, hs]
    simp [stokesCornerCircleStream]
  have hΔV : (fun t ↦ Δ (-stokesStepCornerStream (-α)) (arc t θ)) =ᶠ[𝓝 r]
      (fun t ↦ stokesCornerCircleLap (1 - α) (F α) t θ) := by
    filter_upwards [Ioi_mem_nhds hr] with t hp
    have hs := (stokesStepCornerStream_polar_traces (-α) hp ht).2
    rw [stokesCornerAngular_negExponent, ← sub_eq_add_neg] at hs
    rw [laplacian_neg, Pi.neg_apply, hs]
    simp only [stokesCornerCircleLap, stokesCornerAngularLap,
      show (fun θ ↦ -F α θ) = -(F α) from rfl]
    have hd : deriv (-(F α)) = -(deriv (F α)) := funext fun _ ↦ deriv.neg
    rw [hd, deriv.neg]
    ring
  simp only [hU.deriv_eq, hΔU.deriv_eq, hV.deriv_eq, hΔV.deriv_eq,
    hU.eq_of_nhds, hΔU.eq_of_nhds, hV.eq_of_nhds, hΔV.eq_of_nhds]

/-- The reciprocal Cartesian flux on the step arcs is strictly negative. -/
theorem stokesStepStreamGreenFlux_neg {α r : ℝ} (hα : 0 < α) (hα₁ : α < 1)
    (hroot : Real.sin (2 * β * α) = α) (hr : 0 < r) :
    stokesStepStreamGreenFlux (stokesStepCornerStream α) (-stokesStepCornerStream (-α)) r < 0 := by
  rw [stokesStepStreamGreenFlux_eq_pairing α hr]
  exact stokesCornerCircleGreenPairing_neg hα hα₁ hroot hr

/-- An observed flux and a bound on its residual give a quantitative certificate
for the leading coefficient. The radius is restricted to the physical step arcs. -/
theorem stokesStepStreamGreenFlux_coefficient_bound {α a r ε : ℝ}
    (hα : 0 < α) (hα₁ : α < 1) (hroot : Real.sin (2 * β * α) = α)
    (hr : 0 < r) (_hr₁ : r < 1) (u : V → ℝ)
    (hres : |stokesStepStreamGreenFlux u (-stokesStepCornerStream (-α)) r -
      a * stokesStepStreamGreenFlux (stokesStepCornerStream α) (-stokesStepCornerStream (-α)) r|
      ≤ ε) :
    (|stokesStepStreamGreenFlux u (-stokesStepCornerStream (-α)) r| - ε) /
      |stokesStepStreamGreenFlux (stokesStepCornerStream α) (-stokesStepCornerStream (-α)) r|
      ≤ |a| := by
  let v := -stokesStepCornerStream (-α)
  let G := stokesStepStreamGreenFlux (stokesStepCornerStream α) v r
  let M := stokesStepStreamGreenFlux u v r
  have hG : 0 < |G| := abs_pos.mpr (stokesStepStreamGreenFlux_neg hα hα₁ hroot hr).ne
  have ht : |M| ≤ ε + |a| * |G| := by
    calc
      |M| = |(M - a * G) + a * G| := by rw [sub_add_cancel]
      _ ≤ |M - a * G| + |a * G| := abs_add_le _ _
      _ ≤ _ := by rw [abs_mul]; exact add_le_add_left hres _
  exact (div_le_iff₀ hG).mpr (by linarith)

/-- The moment of the horizontal component of a candidate dual traction
on the actual unit-height inlet. The coordinate `y` is arclength. -/
def stokesStepInletDualMoment (t : V → V) : ℝ :=
  ∫ y in (0 : ℝ)..1, y * (1 - y) * t (planeVector (-1) y) 0

/-- The prescribed inlet contribution in Example 3.1.2 is exactly the
parabolic moment, with amplitude factor `4 * A`. -/
theorem example_3_1_2_inletDualLoad (A : ℝ) (t : V → V) :
    (∫ y in (0 : ℝ)..1, ⟪(example_3_1_2 A).wallVelocity (planeVector (-1) y),
      t (planeVector (-1) y)⟫_ℝ) = 4 * A * stokesStepInletDualMoment t := by
  rw [stokesStepInletDualMoment, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro y hy
  rw [uIcc_of_le zero_le_one] at hy
  have hw : (example_3_1_2 A).wallVelocity (planeVector (-1) y) =
      planeVector (4 * A * y * (1 - y)) 0 := by
    simp only [example_3_1_2, planeVector_zero_coord, planeVector_one_coord, true_and, hy, ite_true]
  simp only [hw, EuclideanSpace.real_inner_eq_sum, Fin.sum_univ_two,
    planeVector_zero_coord, planeVector_one_coord]
  ring

end

end ElmanSilvesterWathen.Chapter03
