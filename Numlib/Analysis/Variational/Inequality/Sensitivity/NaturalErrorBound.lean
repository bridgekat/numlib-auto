/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Sensitivity.SetStability

/-!
# Semistability and natural residual bounds
-/

open Metric Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {K : Set E} {F : E → E}

/-- A uniform linear error bound on a positive norm sublevel of the natural VI map. -/
def HasLocalNaturalErrorBound (K : Set E) (F : E → E) : Prop :=
  ∃ c > (0 : ℝ), ∃ ε > (0 : ℝ), ∀ x, ‖variationalInequalityNaturalMap K F x‖ ≤ ε →
    infDist x {y | IsVariationalInequalitySolution F 0 0 K y} ≤
      c * ‖variationalInequalityNaturalMap K F x‖

variable [CompleteSpace E]

/-- The natural map at a projected point is bounded by the normal map at the input. -/
theorem norm_naturalMap_bestApprox_le_norm_normalMap
    (hne : K.Nonempty) (hcl : IsClosed K) (hK : Convex ℝ K) (z : E) :
    ‖variationalInequalityNaturalMap K F (bestApprox K z)‖ ≤
      ‖variationalInequalityNormalMap K F z‖ := by
  let x := bestApprox K z
  have he := norm_bestApprox_sub_bestApprox_le hne hcl hK z (x - F x)
  change ‖x - bestApprox K (x - F x)‖ ≤ ‖F x + z - x‖
  rw [show F x + z - x = z - (x - F x) by abel]
  exact he

/-- A local linear error bound using the natural map implies VI semistability. -/
theorem isVariationalInequalitySemistable_of_hasLocalNaturalErrorBound
    (hne : K.Nonempty) (hcl : IsClosed K) (hK : Convex ℝ K) (hF : Continuous F)
    (h : HasLocalNaturalErrorBound K F) : IsVariationalInequalitySemistable K F := by
  have ht := variationalInequalitySemistable_tfae hne hcl hK hF
  apply (ht.out 3 1).mp
  obtain ⟨c, hc, ε, hε, h⟩ := h
  refine ⟨c, hc, ε, hε, fun z hz => ?_⟩
  have hn := norm_naturalMap_bestApprox_le_norm_normalMap (F := F) hne hcl hK z
  exact (h _ (hn.trans hz.le)).trans (mul_le_mul_of_nonneg_left hn hc.le)

/-- Semistability implies the natural-map estimate when field increments based at
any feasible point are uniformly Lipschitz for sufficiently small displacements. -/
theorem hasLocalNaturalErrorBound_of_isVariationalInequalitySemistable
    (hne : K.Nonempty) (hcl : IsClosed K) (hK : Convex ℝ K) (hF : Continuous F)
    (h : IsVariationalInequalitySemistable K F) {L δ : ℝ} (hL : 0 < L) (hδ : 0 < δ)
    (hlip : ∀ x ∈ K, ∀ v, ‖v‖ ≤ δ → ‖F (x + v) - F x‖ ≤ L * ‖v‖) :
    HasLocalNaturalErrorBound K F := by
  have ht := variationalInequalitySemistable_tfae hne hcl hK hF
  obtain ⟨c, hc, ε, hε, hb⟩ := (ht.out 1 3).mp h
  have hL1 : 0 < L + 1 := by positivity
  refine ⟨1 + c * (L + 1), by positivity, min δ (ε / (2 * (L + 1))),
    lt_min hδ (div_pos hε (by positivity)), fun x hx => ?_⟩
  let z := x - F x
  let y := bestApprox K z
  let r := x - y
  have hδ' : ‖r‖ ≤ δ := hx.trans (min_le_left _ _)
  have hyK := bestApprox_mem hne hcl hK z
  have hLr : ‖F x - F y‖ ≤ L * ‖r‖ := by
    have he : y + r = x := by dsimp only [r]; abel
    exact he ▸ (hlip y hyK r hδ')
  have hnorm : ‖variationalInequalityNormalMap K F z‖ ≤ (L + 1) * ‖r‖ := by
    change ‖F y + z - y‖ ≤ _
    rw [show F y + z - y = F y - F x + r by dsimp only [z, r]; abel]
    calc
      ‖F y - F x + r‖ ≤ ‖F y - F x‖ + ‖r‖ := norm_add_le _ _
      _ ≤ L * ‖r‖ + ‖r‖ := add_le_add (by rwa [norm_sub_rev]) le_rfl
      _ = (L + 1) * ‖r‖ := by ring
  have hrε : (L + 1) * ‖r‖ < ε := by
    have hr : ‖r‖ ≤ ε / (2 * (L + 1)) := hx.trans (min_le_right _ _)
    have hh := (le_div_iff₀ (mul_pos zero_lt_two hL1)).mp hr
    linarith only [hh, hε]
  have hdist := hb z (hnorm.trans_lt hrε)
  let S := {y | IsVariationalInequalitySolution F 0 0 K y}
  change infDist x S ≤ (1 + c * (L + 1)) * ‖r‖
  calc
    infDist x S ≤ infDist y S + dist x y := infDist_le_infDist_add_dist
    _ ≤ c * ‖variationalInequalityNormalMap K F z‖ + ‖r‖ := by
      rw [dist_eq_norm]; exact add_le_add hdist le_rfl
    _ ≤ c * ((L + 1) * ‖r‖) + ‖r‖ := add_le_add (mul_le_mul_of_nonneg_left hnorm hc.le) le_rfl
    _ = (1 + c * (L + 1)) * ‖r‖ := by ring
