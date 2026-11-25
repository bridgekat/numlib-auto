/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter01.RectangleEdgeBubbleBounds
import NumlibSurface.ElmanSilvesterWathen.Chapter03.RectangularDiscontinuousCellRows

/-! # Polynomial norm identities for the rectangular Stokes estimator -/

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 EuclideanSpace MeasureTheory Set SobolevMultiIndex TopologicalSpace

noncomputable section

local notation "V" => FlowSpace 2
local notation "μ[" T "]" => volume.restrict (T : Set V)

private theorem affine_square_integral (a b : ℝ) :
    (∫ t in (0 : ℝ)..1, (a + b * (2 * t - 1)) ^ 2) = a ^ 2 + b ^ 2 / 3 := by
  let F (t : ℝ) := (a ^ 2 / 2) * (2 * t - 1) + (a * b / 2) * (2 * t - 1) ^ 2 +
    (b ^ 2 / 6) * (2 * t - 1) ^ 3
  have hF (t : ℝ) : HasDerivAt F ((a + b * (2 * t - 1)) ^ 2) t := by
    have h := ((hasDerivAt_id t).const_mul 2).sub_const 1
    have h₀ := h.const_mul (a ^ 2 / 2)
    have h₁ := (h.pow 2).const_mul (a * b / 2)
    have h₂ := (h.pow 3).const_mul (b ^ 2 / 6)
    apply ((h₀.add h₁).add h₂).congr_deriv
    simp only [id_eq, mul_one, Nat.cast_ofNat]
    ring
  have hC : Continuous (fun t : ℝ => (a + b * (2 * t - 1)) ^ 2) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hF x) (hC.intervalIntegrable _ _)]
  dsimp only [F]
  ring

private theorem affine_midpoint_integral (a b : ℝ) :
    (∫ t in (0 : ℝ)..1, (a + b * (2 * t - 1)) * (4 * t * (1 - t))) = 2 / 3 * a := by
  let F (t : ℝ) := (a / 2) * ((2 * t - 1) - (2 * t - 1) ^ 3 / 3) +
    (b / 2) * ((2 * t - 1) ^ 2 / 2 - (2 * t - 1) ^ 4 / 4)
  have hF (t : ℝ) : HasDerivAt F ((a + b * (2 * t - 1)) * (4 * t * (1 - t))) t := by
    have h := ((hasDerivAt_id t).const_mul 2).sub_const 1
    have h₀ := (h.sub ((h.pow 3).div_const 3)).const_mul (a / 2)
    have h₁ := (((h.pow 2).div_const 2).sub ((h.pow 4).div_const 4)).const_mul (b / 2)
    apply (h₀.add h₁).congr_deriv
    simp only [id_eq, mul_one, Nat.cast_ofNat]
    ring
  have hC : Continuous (fun t : ℝ => (a + b * (2 * t - 1)) * (4 * t * (1 - t))) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hF x) (hC.intervalIntegrable _ _)]
  dsimp only [F]
  ring

private theorem norm_chord (T : PoissonRectangle) (a : Fin 4) :
    ‖T.vertex (PoissonRectangle.edgeEnd a) - T.vertex (PoissonRectangle.edgeStart a)‖ =
      poissonRectangleSideLength T a := by
  rw [poissonRectangle_side_chord_eq_tangent, norm_smul, EuclideanSpace.single, PiLp.norm_single,
    norm_one, mul_one, Real.norm_eq_abs, abs_of_pos (poissonRectangleSideLength_pos T a)]

set_option maxHeartbeats 1700000 in
-- The arclength calculation uses both continuous and L² representatives.
/-- The scaled L² norm of an affine side residual splits exactly into the
midpoint stress moment and the odd affine contribution. -/
theorem stokesRectangleAffineSide_scaledNorm_sq (T : PoissonRectangle) (a : Fin 4)
    (F : V → ℝ) (hF : Continuous F) (c d : ℝ)
    (hline : ∀ t : ℝ, F (AffineMap.lineMap (T.vertex (PoissonRectangle.edgeStart a))
      (T.vertex (PoissonRectangle.edgeEnd a)) t) = c + d * (2 * t - 1))
    (r : Lp ℝ 2 (edgeMeasure (T.vertex (PoissonRectangle.edgeStart a))
      (T.vertex (PoissonRectangle.edgeEnd a))))
    (hr : (r : V → ℝ) =ᵐ[edgeMeasure (T.vertex (PoissonRectangle.edgeStart a))
      (T.vertex (PoissonRectangle.edgeEnd a))] F) :
    let σ := edgeMeasure (T.vertex (PoissonRectangle.edgeStart a))
      (T.vertex (PoissonRectangle.edgeEnd a))
    let m := ∫ x, r x * poissonRectangleBubble T (some a) x ∂σ
    poissonRectangleSideLength T a * ‖r‖ ^ 2 =
      (9 / 4) * m ^ 2 + (poissonRectangleSideLength T a * d) ^ 2 / 3 := by
  dsimp only
  let ℓ := poissonRectangleSideLength T a
  let σ := edgeMeasure (T.vertex (PoissonRectangle.edgeStart a))
    (T.vertex (PoissonRectangle.edgeEnd a))
  let φ := poissonRectangleBubble T (some a)
  have hφ : Continuous φ :=
    ((referenceTensorShape_contDiff q2Axis _ 1).comp
      (T.linearPart.symm.contDiff.comp (contDiff_id.sub contDiff_const))).continuous
  have hm : (∫ x, r x * φ x ∂σ) = ℓ * (2 / 3 * c) := by
    have he : (∫ x, r x * φ x ∂σ) = ∫ x, (F * φ) x ∂σ :=
      integral_congr_ae (hr.mul Filter.EventuallyEq.rfl)
    rw [he, integral_edgeMeasure (hF.mul hφ).continuousOn, norm_chord]
    simp only [Pi.mul_apply]
    have h (t : ℝ) : φ (AffineMap.lineMap (T.vertex (PoissonRectangle.edgeStart a))
        (T.vertex (PoissonRectangle.edgeEnd a)) t) = 4 * t * (1 - t) := by
      simpa only [ite_true] using poissonRectangleBubble_on_side T (some a) a t
    simp_rw [hline, h, affine_midpoint_integral]
    rfl
  have hn : ‖r‖ ^ 2 = ℓ * (c ^ 2 + d ^ 2 / 3) := by
    have he : (∫ x, (r x) ^ 2 ∂σ) = ∫ x, (F x) ^ 2 ∂σ :=
      integral_congr_ae (hr.mono fun _ hx => congrArg (fun y : ℝ => y ^ 2) hx)
    rw [L2.norm_sq_eq_integral_sq, he]
    change (∫ x, (F ^ 2) x ∂σ) = _
    rw [integral_edgeMeasure (hF.pow 2).continuousOn, norm_chord]
    simp only [Pi.pow_apply]
    simp_rw [hline, affine_square_integral]
    rfl
  change ℓ * ‖r‖ ^ 2 = (9 / 4) * (∫ x, r x * φ x ∂σ) ^ 2 + (ℓ * d) ^ 2 / 3
  rw [hm, hn]
  ring

private theorem odd_integral : (∫ t in Ioo (-1 : ℝ) 1, t) = 0 := by
  have hF (t : ℝ) : HasDerivAt (fun x : ℝ => x ^ 2 / 2) t t := by
    convert ((hasDerivAt_id t).pow 2).div_const 2 using 1
    · funext x
      rfl
    · change t = (2 : ℝ) * t ^ (2 - 1) * 1 / 2
      norm_num
  have h := rectangleReferenceInterval_integral_eq_sub (f := fun t : ℝ => t) continuous_id hF
  rw [h]
  norm_num

private theorem interval_one : (∫ _ : ℝ in Ioo (-1 : ℝ) 1, (1 : ℝ)) = 2 := by
  norm_num [MeasureTheory.measureReal_def, Real.volume_Ioo]

set_option maxHeartbeats 1800000 in
-- The three separable terms carry different factors under the physical pullback.
/-- The L² energy of an affine function in the centered reference
coordinates on a physical rectangle. -/
theorem stokesRectangleAffineCell_integral_sq (T : PoissonRectangle) (a b c : ℝ) :
    (∫ x in (T.cell : Set V),
      (a + b * T.linearPart.symm (x - T.center) 0 +
        c * T.linearPart.symm (x - T.center) 1) ^ 2) =
      T.width * T.height * (a ^ 2 + b ^ 2 / 3 + c ^ 2 / 3) := by
  let z (x : V) := T.linearPart.symm (x - T.center)
  let f (x : V) := (a + b * z x 0) ^ 2 * 1
  let g (x : V) := (2 * c * (a + b * z x 0)) * z x 1
  let h (x : V) := (1 : ℝ) * (c * z x 1) ^ 2
  let ν := μ[T.cell]
  have hz : Continuous z := T.linearPart.symm.continuous.comp (continuous_id.sub continuous_const)
  have hf : Continuous f := by dsimp only [f]; fun_prop
  have hg : Continuous g := by dsimp only [g]; fun_prop
  have hh : Continuous h := by dsimp only [h]; fun_prop
  have hI (q : V → ℝ) (hq : Continuous q) : Integrable q ν := by
    exact memLp_one_iff_integrable.mp
      (hq.memLp_restrict_of_isCompact_closure
        ((stokesRectangleCellBoundaryData T).isBounded.isCompact_closure))
  have he : (fun x : V => (a + b * z x 0 + c * z x 1) ^ 2) =
      (fun x => f x + g x + h x) := by
    funext x
    dsimp only [f, g, h]
    ring
  change (∫ x, (a + b * z x 0 + c * z x 1) ^ 2 ∂ν) = _
  rw [he]
  change (∫ x, (f + g) x + h x ∂ν) = _
  rw [integral_add ((hI _ hf).add (hI _ hg)) (hI _ hh)]
  change (∫ x, f x + g x ∂ν) + (∫ x, h x ∂ν) = _
  rw [integral_add (hI _ hf) (hI _ hg)]
  have hfint : (∫ x, f x ∂ν) =
      T.width * T.height / 4 * ((2 * a ^ 2 + (2 / 3) * b ^ 2) * 2) := by
    rw [poissonRectangle_integral_separable T (fun t => (a + b * t) ^ 2) (fun _ => 1),
      affineSideResidual_square_integral, interval_one]
  have hgint : (∫ x, g x ∂ν) = 0 := by
    change (∫ x in (T.cell : Set V),
      (2 * c * (a + b * T.linearPart.symm (x - T.center) 0)) *
        id (T.linearPart.symm (x - T.center) 1)) = 0
    rw [poissonRectangle_integral_separable T (fun t => 2 * c * (a + b * t)) id,
      show (∫ t in Ioo (-1 : ℝ) 1, id t) = 0 from odd_integral, mul_zero, mul_zero]
  have hhint : (∫ x, h x ∂ν) =
      T.width * T.height / 4 * (2 * ((2 / 3) * c ^ 2)) := by
    rw [poissonRectangle_integral_separable T (fun _ => 1) (fun t => (c * t) ^ 2), interval_one]
    have h' := affineSideResidual_square_integral 0 c
    simp only [zero_add, zero_pow (by decide : 2 ≠ 0), mul_zero] at h'
    rw [h']
  rw [hfint, hgint, hhint]
  ring

end

end ElmanSilvesterWathen.Chapter03
