/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.StokesEstimatorPolynomialMoments
import NumlibSurface.ElmanSilvesterWathen.Chapter03.StokesLocalEstimator

/-! # Divergence controls the mixed bilinear velocity coefficients -/

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 EuclideanSpace MeasureTheory Set SobolevMultiIndex TopologicalSpace

noncomputable section

local notation "V" => FlowSpace 2
local notation "H₂[" T "]" => SobolevEuclidean 2 2 2 T
local notation "μ[" T "]" => volume.restrict (T : Set V)

private def divergenceSlopeLength (T : PoissonRectangle) : Fin 2 → ℝ :=
  ![T.height, T.width]

private theorem divergenceSlopeLength_pos (T : PoissonRectangle) (k : Fin 2) :
    0 < divergenceSlopeLength T k := by
  fin_cases k
  · exact T.height_pos
  · exact T.width_pos

private theorem sideLength_sq_le_area (T : PoissonRectangle) {ρ : ℝ}
    (hρ : T.aspect ≤ ρ) (a : Fin 4) :
    poissonRectangleSideLength T a ^ 2 ≤ ρ * (T.width * T.height) := by
  have hw := (div_le_iff₀ T.height_pos).mp ((le_max_left _ _).trans hρ)
  have hh := (div_le_iff₀ T.width_pos).mp ((le_max_right _ _).trans hρ)
  have hw' := mul_le_mul_of_nonneg_right hw T.width_pos.le
  have hh' := mul_le_mul_of_nonneg_right hh T.height_pos.le
  fin_cases a
  · change T.width ^ 2 ≤ _
    nlinarith only [hw']
  · change T.height ^ 2 ≤ _
    nlinarith only [hh']
  · change T.width ^ 2 ≤ _
    nlinarith only [hw']
  · change T.height ^ 2 ≤ _
    nlinarith only [hh']

private theorem sideLength_le_divergenceSlopeLength (T : PoissonRectangle) {ρ : ℝ}
    (hρ : T.aspect ≤ ρ) (a : Fin 4) (k : Fin 2) :
    poissonRectangleSideLength T a ≤ ρ * divergenceSlopeLength T k := by
  have hρ₁ := T.one_le_aspect.trans hρ
  have hw : T.width ≤ ρ * T.height :=
    (div_le_iff₀ T.height_pos).mp ((le_max_left _ _).trans hρ)
  have hh : T.height ≤ ρ * T.width :=
    (div_le_iff₀ T.width_pos).mp ((le_max_right _ _).trans hρ)
  have hw' : T.width ≤ ρ * T.width := le_mul_of_one_le_left T.width_pos.le hρ₁
  have hh' : T.height ≤ ρ * T.height := le_mul_of_one_le_left T.height_pos.le hρ₁
  fin_cases a <;> fin_cases k <;> first | exact hw | exact hh | exact hw' | exact hh'

private theorem areaScaled_mixedSq_le (T : PoissonRectangle)
    (u : Fin 2 → H₂[T.cell]) (a b c d : Fin 2 → ℝ)
    (hu : ∀ k, fn (u k) =ᵐ[μ[T.cell]] Chapter06.rectangularQ1 (a k) (b k) (c k) (d k))
    (k : Fin 2) :
    T.width * T.height * (divergenceSlopeLength T k * d k / 2) ^ 2 / 3 ≤
      ‖stokesDivergence T.cell (stokesVelocityOfH2 T.cell u)‖ ^ 2 := by
  let z (x : V) := T.linearPart.symm (x - T.center)
  let A := b 0 + c 1 + d 1 * T.center 0 + d 0 * T.center 1
  let B := T.width * d 1 / 2
  let C := T.height * d 0 / 2
  let q := stokesDivergence T.cell (stokesVelocityOfH2 T.cell u)
  have hx (x : V) : x 0 = T.center 0 + (T.width / 2) * z x 0 := by
    have h := PoissonRectangle.linearPart_apply T (z x) 0
    change T.linearPart (T.linearPart.symm (x - T.center)) 0 = _ at h
    rw [ContinuousLinearEquiv.apply_symm_apply] at h
    change x 0 - T.center 0 = (T.width / 2) * z x 0 at h
    linarith only [h]
  have hy (x : V) : x 1 = T.center 1 + (T.height / 2) * z x 1 := by
    have h := PoissonRectangle.linearPart_apply T (z x) 1
    change T.linearPart (T.linearPart.symm (x - T.center)) 1 = _ at h
    rw [ContinuousLinearEquiv.apply_symm_apply] at h
    change x 1 - T.center 1 = (T.height / 2) * z x 1 at h
    linarith only [h]
  have hq : (q : V → ℝ) =ᵐ[μ[T.cell]] fun x => A + B * z x 0 + C * z x 1 := by
    filter_upwards [Chapter08.navierStokesRectangularQ1_divergence_ae u a b c d hu]
      with x hxq
    rw [hxq, hx x, hy x]
    dsimp only [A, B, C]
    ring
  have hnorm : ‖q‖ ^ 2 = T.width * T.height * (A ^ 2 + B ^ 2 / 3 + C ^ 2 / 3) := by
    rw [L2.norm_sq_eq_integral_sq,
      integral_congr_ae (hq.mono fun _ hx' => congrArg (fun y : ℝ => y ^ 2) hx')]
    exact stokesRectangleAffineCell_integral_sq T A B C
  change T.width * T.height * (divergenceSlopeLength T k * d k / 2) ^ 2 / 3 ≤ ‖q‖ ^ 2
  rw [hnorm, mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg T.width_pos.le T.height_pos.le)
  fin_cases k
  · change C ^ 2 / 3 ≤ _
    nlinarith only [sq_nonneg A, sq_nonneg B]
  · change B ^ 2 / 3 ≤ _
    nlinarith only [sq_nonneg A, sq_nonneg C]

set_option maxHeartbeats 1700000 in
-- The physical edge length and divergence slope use different coordinate directions.
/-- The scaled odd coefficient of a single cell's normal derivative is
bounded by its divergence energy, uniformly under the aspect bound. -/
theorem stokesRectangle_q1_sideSlope_sq_le_divergence (T : PoissonRectangle)
    {ρ : ℝ} (hρ : T.aspect ≤ ρ)
    (u : Fin 2 → H₂[T.cell]) (a b c d : Fin 2 → ℝ)
    (hu : ∀ k, fn (u k) =ᵐ[μ[T.cell]] Chapter06.rectangularQ1 (a k) (b k) (c k) (d k))
    (side : Fin 4) (k : Fin 2) :
    (poissonRectangleSideLength T side * (poissonRectangleSideLength T side * d k / 2)) ^ 2 / 3 ≤
      ρ ^ 3 * ‖stokesDivergence T.cell (stokesVelocityOfH2 T.cell u)‖ ^ 2 := by
  let ℓ := poissonRectangleSideLength T side
  let W := divergenceSlopeLength T k
  let A := T.width * T.height
  have hρ₀ : 0 ≤ ρ := zero_le_one.trans (T.one_le_aspect.trans hρ)
  have hℓ : 0 ≤ ℓ := (poissonRectangleSideLength_pos _ _).le
  have hW : 0 ≤ W := (divergenceSlopeLength_pos _ _).le
  have hL : ℓ ^ 2 ≤ (ρ * W) ^ 2 :=
    pow_le_pow_left₀ hℓ (sideLength_le_divergenceSlopeLength T hρ side k) 2
  have hs : ℓ ^ 2 * ℓ ^ 2 ≤ (ρ * A) * (ρ * W) ^ 2 :=
    mul_le_mul (sideLength_sq_le_area T hρ side) hL (sq_nonneg _)
      (mul_nonneg hρ₀ (mul_nonneg T.width_pos.le T.height_pos.le))
  calc
    _ = (ℓ ^ 2 * ℓ ^ 2) * ((d k / 2) ^ 2 / 3) := by ring
    _ ≤ ((ρ * A) * (ρ * W) ^ 2) * ((d k / 2) ^ 2 / 3) :=
      mul_le_mul_of_nonneg_right hs (by positivity)
    _ = ρ ^ 3 * (T.width * T.height * (W * d k / 2) ^ 2 / 3) := by dsimp only [A]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (areaScaled_mixedSq_le T u a b c d hu k) (by positivity)

end

end ElmanSilvesterWathen.Chapter03
