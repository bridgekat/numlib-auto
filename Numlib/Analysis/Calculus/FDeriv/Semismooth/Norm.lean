/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.InnerProductSpace.Calculus
import Numlib.Analysis.Calculus.FDeriv.Semismooth.Calculus
import Numlib.Analysis.Calculus.FDeriv.Semismooth.Convex

/-!
# Strong semismoothness of the Hilbert norm
-/

open Filter Set Topology
open scoped NNReal

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F}

/-- A positively homogeneous Lipschitz map that is Bouligand differentiable
near the origin has zero radial derivative error about the origin. -/
theorem LipschitzWith.isStronglySemismoothAt_zero_of_posHomogeneous
    {K : ℝ≥0} (hL : LipschitzWith K f)
    (hh : ∀ (t : ℝ), 0 ≤ t → ∀ d : E, f (t • d) = t • f d)
    (hd : ∀ᶠ x in 𝓝 (0 : E), BouligandDifferentiableAt f x) :
    IsStronglySemismoothAt f 0 := by
  have h0 := (hL.hasBouligandDerivativeAt_zero_of_posHomogeneous hh).bouligandDerivative_eq
  refine ⟨hd, 0, le_rfl, Eventually.of_forall fun x ↦ ?_⟩
  have hline : HasRightLineDerivAt f (f x) x x := by
    change HasDerivWithinAt (fun t : ℝ ↦ f (x + t • x)) (f x) (Ici 0) 0
    have h := ((hasDerivAt_id (0 : ℝ)).const_add 1).smul_const (f x)
    have h' : HasDerivWithinAt (fun t : ℝ ↦ (1 + t) • f x) (f x) (Ici 0) 0 := by
      simpa only [id_eq, one_smul] using h.hasDerivWithinAt (s := Ici 0)
    refine h'.congr (fun t ht ↦ ?_) ?_
    · rw [show x + t • x = (1 + t) • x by rw [add_smul, one_smul]]
      exact hh (1 + t) (by have ht' := mem_Ici.mp ht; positivity) x
    · simp
  simp only [radialDerivativeError, sub_zero, hline.bouligandDerivative_eq, h0, sub_self,
    norm_zero, zero_mul, le_refl]

/-- Every finite-dimensional norm is strongly semismooth at the origin. -/
theorem isStronglySemismoothAt_norm_zero [FiniteDimensional ℝ E] :
    IsStronglySemismoothAt (fun x : E ↦ ‖x‖) 0 := by
  apply lipschitzWith_one_norm.isStronglySemismoothAt_zero_of_posHomogeneous
  · intro t ht d
    rw [norm_smul, Real.norm_of_nonneg ht, smul_eq_mul]
  · exact Eventually.of_forall fun x ↦
      (convexOn_norm convex_univ).bouligandDifferentiableAt_of_isOpen isOpen_univ (mem_univ x)

/-- The norm of a real inner-product space is strongly semismooth. -/
theorem isStronglySemismoothAt_norm {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (a : H) : IsStronglySemismoothAt (fun x : H ↦ ‖x‖) a := by
  have hhom (t : ℝ) (ht : 0 ≤ t) (d : H) : ‖t • d‖ = t • ‖d‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht, smul_eq_mul]
  by_cases ha : a = 0
  · subst a
    apply lipschitzWith_one_norm.isStronglySemismoothAt_zero_of_posHomogeneous hhom
    exact Eventually.of_forall fun x ↦ by
      by_cases hx : x = 0
      · subst x
        exact ⟨_, lipschitzWith_one_norm.hasBouligandDerivativeAt_zero_of_posHomogeneous hhom⟩
      · exact (contDiffAt_norm ℝ hx).bouligandDifferentiableAt (n := 1) one_ne_zero
  · have h₂ : ContDiffAt ℝ 2 (fun x : H ↦ ‖x‖) a := contDiffAt_norm ℝ ha
    have h₁ : ContDiffAt ℝ 1 (fun x : H ↦ ‖x‖) a := h₂.of_le (by norm_num)
    have hd : ContDiffAt ℝ 1 (fderiv ℝ (fun x : H ↦ ‖x‖)) a :=
      h₂.fderiv_right (by norm_num)
    obtain ⟨K, U, hU, hL⟩ := hd.exists_lipschitzOnWith
    exact h₁.isStronglySemismoothAt_of_lipschitzOnWith_fderiv hU hL
