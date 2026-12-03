/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Calculus.FDeriv.Bouligand

/-!
# Isolated level points of Bouligand differentiable functions

A Bouligand derivative that vanishes only at zero is bounded away from zero on
the unit sphere of a finite-dimensional domain. This prevents other points of
the same level from approaching the base point.
-/

open Filter Metric Set
open scoped Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ E]
  {f : E → F} {D : E → F} {x : E}

/-- If the Bouligand derivative has only the zero direction in its zero set, no
distinct point sufficiently close to the base point takes the same function value. -/
theorem HasBouligandDerivativeAt.eventually_ne_of_eq_zero_imp
    (h : HasBouligandDerivativeAt f D x) (hD : ∀ d, D d = 0 → d = 0) :
    ∀ᶠ y in 𝓝[≠] x, f y ≠ f x := by
  have hunit (y : E) (hy : y ≠ x) : ‖y - x‖⁻¹ • (y - x) ∈ sphere (0 : E) 1 := by
    have hpos : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hy)
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos,
      inv_mul_cancel₀ hpos.ne']
  rcases (sphere (0 : E) 1).eq_empty_or_nonempty with hs | hs
  · filter_upwards [self_mem_nhdsWithin (a := x) (s := {x}ᶜ)] with y hy
    have hmem := hunit y hy
    rw [hs] at hmem
    exact hmem.elim
  obtain ⟨K, s, hs', hLip⟩ := h.1
  have hc : Continuous D := (h.lipschitzWith hs' hLip).continuous
  obtain ⟨d, hd, hmin⟩ := (isCompact_sphere (0 : E) 1).exists_isMinOn hs hc.norm.continuousOn
  have hdne : d ≠ 0 := by
    rw [mem_sphere_zero_iff_norm] at hd
    rintro rfl
    norm_num at hd
  have hpos : 0 < ‖D d‖ := norm_pos_iff.mpr fun hz => hdne (hD d hz)
  have ht := Metric.tendsto_nhds.mp h.tendsto_normalized_error ‖D d‖ hpos
  filter_upwards [ht, self_mem_nhdsWithin (a := x) (s := {x}ᶜ)] with y hsmall hy hey
  have hbound := hmin (hunit y hy)
  change ‖D d‖ ≤ ‖D (‖y - x‖⁻¹ • (y - x))‖ at hbound
  rw [h.map_nonneg_smul (by positivity)] at hbound
  rw [hey, sub_self, zero_sub, smul_neg, dist_zero_right, norm_neg] at hsmall
  exact hsmall.not_ge hbound
