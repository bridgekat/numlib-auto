/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.CriticalCone.Growth
import Numlib.Analysis.Variational.Inequality.Projection

/-!
# Uniform isolation along a variational inequality homotopy

Critical-cone positivity gives a common solution neighborhood for the straight-line
homotopy from a translated identity to the original field. The natural map has the
same isolated zero throughout the homotopy. The normal map's zero remains isolated
as well, by nonexpansiveness of the projector.
-/

open ConvexAnalysis Metric Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {F D : E → E} {K : Set E} {x : E}

/-- The straight-line homotopy from $y\mapsto y-(x-F(x))$ to $F$. Every field in the
homotopy agrees with $F$ at the base point $x$. -/
noncomputable def variationalInequalityIsolatingHomotopy (F : E → E) (x : E) (t : ℝ) (y : E) : E :=
  t • F y + (1 - t) • (y - (x - F x))

private theorem variationalInequalityIsolatingHomotopy_apply_base (t : ℝ) :
    variationalInequalityIsolatingHomotopy F x t x = F x := by
  rw [variationalInequalityIsolatingHomotopy, sub_sub_cancel, ← add_smul]
  rw [show t + (1 - t) = 1 by ring, one_smul]

/-- Positivity on the critical cone gives a single neighborhood where every VI in the
straight-line homotopy has precisely the base solution. -/
theorem exists_pos_ball_unique_isolatingHomotopySolution [FiniteDimensional ℝ E]
    (hx : IsVariationalInequalitySolution F 0 0 K x) (hF : HasBouligandDerivativeAt F D x)
    (hpos : ∀ d ∈ criticalConeAt K x (-F x), d ≠ 0 → 0 < inner ℝ (D d) d) :
    ∃ r > 0, ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ ball x r,
      IsVariationalInequalitySolution (variationalInequalityIsolatingHomotopy F x t) 0 0 K y ↔
        y = x := by
  obtain ⟨r, hr, c, hc, hgrowth⟩ := exists_pos_ball_mul_norm_sq_le_inner_of_criticalPos hx hF hpos
  obtain ⟨hxK, hxVI⟩ := isVariationalInequalitySolution_zero_zero_iff.mp hx
  refine ⟨r, hr, fun t ht y hy ↦ ⟨fun hs ↦ ?_, ?_⟩⟩
  · obtain ⟨hyK, hyVI⟩ := isVariationalInequalitySolution_zero_zero_iff.mp hs
    have hupper := hyVI x hxK
    rw [← neg_sub y x, inner_neg_right, neg_nonneg] at hupper
    have hFbound := hgrowth y ⟨hyK, hy⟩
    have hid : ‖y - x‖ ^ 2 ≤ inner ℝ (y - (x - F x)) (y - x) := by
      rw [show y - (x - F x) = (y - x) + F x by abel, inner_add_left, real_inner_self_eq_norm_sq]
      exact le_add_of_nonneg_right (hxVI y hyK)
    have ht' : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    have hmin : 0 < min c 1 := lt_min hc zero_lt_one
    have hleft : min c 1 * ‖y - x‖ ^ 2 ≤ inner ℝ (F y) (y - x) :=
      (mul_le_mul_of_nonneg_right (min_le_left c 1) (sq_nonneg _)).trans hFbound
    have hright : min c 1 * ‖y - x‖ ^ 2 ≤ inner ℝ (y - (x - F x)) (y - x) := by
      calc
        min c 1 * ‖y - x‖ ^ 2 ≤ 1 * ‖y - x‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (min_le_right c 1) (sq_nonneg _)
        _ ≤ _ := by rwa [one_mul]
    have hnonpos : min c 1 * ‖y - x‖ ^ 2 ≤ 0 := by
      simp only [variationalInequalityIsolatingHomotopy, inner_add_left,
        real_inner_smul_left] at hupper
      linarith only [hupper, mul_le_mul_of_nonneg_left hleft ht.1,
        mul_le_mul_of_nonneg_left hright ht']
    by_contra hne
    exact (mul_pos hmin (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)))).not_ge hnonpos
  · rintro rfl
    refine isVariationalInequalitySolution_zero_zero_iff.mpr ⟨hxK, fun w hw ↦ ?_⟩
    rw [variationalInequalityIsolatingHomotopy_apply_base]
    exact hxVI w hw

/-- The natural and normal maps have only their respective base zeros in open balls of a
common positive radius, uniformly along the straight-line homotopy. -/
theorem exists_pos_ball_unique_isolatingHomotopy_zeros [FiniteDimensional ℝ E]
    (hK : IsClosed K) (hconv : Convex ℝ K) (hx : IsVariationalInequalitySolution F 0 0 K x)
    (hF : HasBouligandDerivativeAt F D x)
    (hpos : ∀ d ∈ criticalConeAt K x (-F x), d ≠ 0 → 0 < inner ℝ (D d) d) :
    ∃ r > 0, ∀ t ∈ Icc (0 : ℝ) 1,
      (∀ y ∈ ball x r,
        variationalInequalityNaturalMap K (variationalInequalityIsolatingHomotopy F x t) y = 0 ↔
          y = x) ∧
      (∀ z ∈ ball (x - F x) r,
        variationalInequalityNormalMap K (variationalInequalityIsolatingHomotopy F x t) z = 0 ↔
          z = x - F x) := by
  obtain ⟨r, hr, hloc⟩ := exists_pos_ball_unique_isolatingHomotopySolution hx hF hpos
  let z₀ := x - F x
  have hne : K.Nonempty := ⟨x, (isVariationalInequalitySolution_zero_zero_iff.mp hx).1⟩
  have hp : x = bestApprox K z₀ := sub_eq_zero.mp
    ((isVariationalInequalitySolution_iff_naturalMap_eq_zero hne hK hconv).mp hx)
  have hLip := lipschitzWith_bestApprox hne hK hconv
  refine ⟨r, hr, fun t ht ↦ ⟨fun y hy ↦ ?_, fun z hz ↦ ?_⟩⟩
  · rw [← isVariationalInequalitySolution_iff_naturalMap_eq_zero hne hK hconv]
    exact hloc t ht y hy
  · rw [variationalInequalityNormalMap_eq_zero_iff hne hK hconv]
    have hpball : bestApprox K z ∈ ball x r := by
      have hd : dist (bestApprox K z) (bestApprox K z₀) ≤ dist z z₀ := by
        simpa only [NNReal.coe_one, one_mul] using hLip.dist_le_mul z z₀
      rw [← hp] at hd
      exact hd.trans_lt (mem_ball.mp hz)
    rw [hloc t ht _ hpball]
    constructor
    · rintro ⟨he, hz'⟩
      rwa [he, variationalInequalityIsolatingHomotopy_apply_base] at hz'
    · rintro rfl
      exact ⟨hp.symm, by rw [← hp, variationalInequalityIsolatingHomotopy_apply_base]⟩
