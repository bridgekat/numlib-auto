/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Deriv
import Numlib.Analysis.Calculus.FDeriv.Bouligand.LowerBound
import Numlib.Analysis.Calculus.FDeriv.Semismooth.Basic

/-!
# Semismoothness of finite-dimensional convex functions
-/

open Asymptotics Filter Metric Set Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {f : E → ℝ} {U : Set E} {a : E}

omit [FiniteDimensional ℝ E] in
private theorem lineMap_apply_add_smul (x d : E) (t : ℝ) :
    AffineMap.lineMap x (x + d) t = x + t • d := by
  rw [AffineMap.lineMap_apply_module', add_sub_cancel_left, add_comm]

/-- A finite convex function on an open finite-dimensional domain has a
Bouligand derivative at each point of the domain. -/
theorem ConvexOn.bouligandDifferentiableAt_of_isOpen
    (hf : ConvexOn ℝ U f) (hU : IsOpen U) (ha : a ∈ U) : BouligandDifferentiableAt f a := by
  obtain ⟨K, W, hW, hL⟩ := hf.locallyLipschitzOn hU ha
  rw [nhdsWithin_eq_nhds.mpr (hU.mem_nhds ha)] at hW
  refine ⟨bouligandDerivative f a, ⟨K, W, hW, hL⟩, fun d ↦ ?_⟩
  let p : ℝ →ᵃ[ℝ] E := AffineMap.lineMap a (a + d)
  have hconv := hf.comp_affineMap p
  have hPo : IsOpen (p ⁻¹' U) := hU.preimage AffineMap.lineMap_continuous
  have hp0 : (0 : ℝ) ∈ interior (p ⁻¹' U) := by
    rw [hPo.interior_eq]
    simpa only [mem_preimage, p, AffineMap.lineMap_apply_zero] using ha
  have hd := hconv.hasDerivWithinAt_rightDeriv_of_mem_interior hp0
  rw [hasDerivWithinAt_Ioi_iff_Ici] at hd
  have he : f ∘ p = (fun t : ℝ ↦ f (a + t • d)) := by
    funext t
    exact congrArg f (lineMap_apply_add_smul a d t)
  have hRight : HasRightLineDerivAt f (derivWithin (f ∘ p) (Ioi 0) 0) a d := by
    exact he ▸ hd
  exact hRight.bouligandDerivative_eq ▸ hRight

/-- A finite convex function on an open finite-dimensional domain is semismooth. -/
theorem ConvexOn.isSemismoothAt_of_isOpen
    (hf : ConvexOn ℝ U f) (hU : IsOpen U) (ha : a ∈ U) : IsSemismoothAt f a := by
  have hB := hf.bouligandDifferentiableAt_of_isOpen hU ha
  have hNear : ∀ᶠ x in 𝓝 a, x ∈ U := hU.mem_nhds ha
  refine ⟨hNear.mono (fun x hx ↦ hf.bouligandDifferentiableAt_of_isOpen hU hx),
    IsLittleO.of_bound fun ε hε ↦ ?_⟩
  let twice (x : E) := a + (2 : ℝ) • (x - a)
  have htwa : twice a = a := by simp [twice]
  have hTw : Tendsto twice (𝓝 a) (𝓝 a) := by
    have h : Continuous twice := by dsimp [twice]; fun_prop
    simpa only [htwa] using h.continuousAt (x := a) |>.tendsto
  let D := bouligandDerivative f a
  have hsmall : ∀ᶠ x in 𝓝 a, ‖radialFunctionError f a x‖ ≤ ε / 3 * ‖x - a‖ :=
    hB.hasBouligandDerivativeAt.isLittleO_error.bound (by positivity)
  filter_upwards [hNear, hTw.eventually hNear, hsmall, hTw.eventually hsmall]
    with x hx htwx hEx hEt
  let d := x - a
  let p : ℝ →ᵃ[ℝ] E := AffineMap.lineMap a x
  let J := p ⁻¹' U
  let g := f ∘ p
  have hJ : IsOpen J := hU.preimage AffineMap.lineMap_continuous
  have hg : ConvexOn ℝ J g := hf.comp_affineMap p
  have hpEq (t : ℝ) : p t = a + t • d := by
    change AffineMap.lineMap a x t = _
    rw [AffineMap.lineMap_apply_module', add_comm]
  have hgp : g = fun t : ℝ ↦ f (a + t • d) := funext fun t ↦ congrArg f (hpEq t)
  have hz : (0 : ℝ) ∈ interior J := by
    rw [hJ.interior_eq]
    simpa only [J, p, mem_preimage, AffineMap.lineMap_apply_zero] using ha
  have ho : (1 : ℝ) ∈ interior J := by
    rw [hJ.interior_eq]
    simpa only [J, p, mem_preimage, AffineMap.lineMap_apply_one] using hx
  have ht : (2 : ℝ) ∈ J := by
    change p 2 ∈ U
    rw [hpEq]
    exact htwx
  have hDAt (t : ℝ) (hpU : p t ∈ U) :
      derivWithin g (Ioi t) t = bouligandDerivative f (p t) d := by
    have h := (hf.bouligandDifferentiableAt_of_isOpen hU hpU)
    rw [hpEq] at h ⊢
    have hd := h.hasDerivWithinAt_on_ray
    rw [← hasDerivWithinAt_Ioi_iff_Ici, ← hgp] at hd
    exact hd.derivWithin (uniqueDiffWithinAt_Ioi t)
  have hD0 : derivWithin g (Ioi (0 : ℝ)) 0 = D d := by
    have h := hDAt 0 (by simpa only [p, AffineMap.lineMap_apply_zero] using ha)
    simpa only [p, AffineMap.lineMap_apply_zero] using h
  have hD1 : derivWithin g (Ioi (1 : ℝ)) 1 = bouligandDerivative f x d := by
    have h := hDAt 1 (by simpa only [p, AffineMap.lineMap_apply_one] using hx)
    simpa only [p, AffineMap.lineMap_apply_one] using h
  have hlo : derivWithin g (Ioi (0 : ℝ)) 0 ≤ derivWithin g (Ioi 1) 1 :=
    hg.monotoneOn_rightDeriv hz ho zero_le_one
  rw [hD0, hD1] at hlo
  have hup := hg.rightDeriv_le_slope_of_mem_interior ho ht (by norm_num : (1 : ℝ) < 2)
  have hsec : slope g (1 : ℝ) 2 = f (twice x) - f x := by
    have he : p 2 = twice x := hpEq 2
    norm_num [slope_def_field, g, he, p]
  rw [hD1, hsec] at hup
  have htwsub : twice x - a = (2 : ℝ) • d := add_sub_cancel_left _ _
  have hdev : bouligandDerivative f a (twice x - a) = 2 * D d := by
    rw [htwsub, hB.hasBouligandDerivativeAt.map_nonneg_smul (by norm_num : (0 : ℝ) ≤ 2)]
    rfl
  have hEt' : ‖radialFunctionError f a (twice x)‖ ≤ ε / 3 * (2 * ‖d‖) := by
    rw [htwsub, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at hEt
    exact hEt
  rw [radialDerivativeError, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hlo)]
  calc
    _ ≤ radialFunctionError f a (twice x) - radialFunctionError f a x := by
      simp only [radialFunctionError, hdev]
      change bouligandDerivative f x d - D d ≤ _
      linarith only [hup]
    _ ≤ ‖radialFunctionError f a (twice x)‖ + ‖radialFunctionError f a x‖ := by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_eq_add_neg]
      exact add_le_add (le_abs_self _) (neg_le_abs _)
    _ ≤ _ := (add_le_add hEt' hEx).trans_eq (by ring)
