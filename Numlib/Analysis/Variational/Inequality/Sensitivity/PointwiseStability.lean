/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Projection

/-!
# Pointwise semistability and the natural residual
-/

open Filter Metric Set
open scoped NNReal Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {K : Set E} {F : E → E} {a : E}

/-- A semistable solution has a local linear displacement bound under uniformly
small continuous perturbations of the field. -/
def IsVISemistableSolution (K : Set E) (F : E → E) (a : E) : Prop :=
  IsVariationalInequalitySolution F 0 0 K a ∧
    ∃ c > (0 : ℝ), ∃ R > (0 : ℝ), ∃ ε > (0 : ℝ), ∀ G : E → E, Continuous G →
      (∀ x ∈ K ∩ closedBall a R, ‖G x - F x‖ < ε) →
      ∀ x ∈ ball a R, IsVariationalInequalitySolution G 0 0 K x →
        ‖x - a‖ ≤ c * ‖G x - F x‖

/-- A semiregular solution has a local linear displacement bound under small
constant shifts of the field. -/
def IsVISemiregularSolution (K : Set E) (F : E → E) (a : E) : Prop :=
  IsVariationalInequalitySolution F 0 0 K a ∧
    ∃ c > (0 : ℝ), ∃ R > (0 : ℝ), ∃ ε > (0 : ℝ), ∀ q : E, ‖q‖ < ε →
      ∀ x ∈ ball a R, IsVariationalInequalitySolution (fun y => q + F y) 0 0 K x →
        ‖x - a‖ ≤ c * ‖q‖

/-- For displacement estimates, the error in a field perturbation can be
replaced by its value at the perturbed solution. -/
theorem isVISemistableSolution_iff_isVISemiregularSolution (hF : Continuous F) :
    IsVISemistableSolution K F a ↔ IsVISemiregularSolution K F a := by
  constructor
  · rintro ⟨ha, c, hc, R, hR, ε, hε, h⟩
    refine ⟨ha, c, hc, R, hR, ε, hε, fun q hq x hx hsol => ?_⟩
    have hsmall : ∀ y ∈ K ∩ closedBall a R, ‖q + F y - F y‖ < ε := by
      intro y _
      simpa only [add_sub_cancel_right] using hq
    simpa only [add_sub_cancel_right] using
      h (fun y => q + F y) (continuous_const.add hF) hsmall x hx hsol
  · rintro ⟨ha, c, hc, R, hR, ε, hε, h⟩
    refine ⟨ha, c, hc, R, hR, ε, hε, fun G _ hsmall x hx hsol => ?_⟩
    let q := G x - F x
    have he : q + F x = G x := sub_add_cancel _ _
    have hshift : IsVariationalInequalitySolution (fun y => q + F y) 0 0 K x := by
      rw [isVariationalInequalitySolution_zero_zero_iff] at hsol ⊢
      simpa only [he] using hsol
    have hxK := (isVariationalInequalitySolution_zero_zero_iff.mp hsol).1
    exact h q (hsmall x ⟨hxK, ball_subset_closedBall hx⟩) x hx hshift

/-- A semiregular solution is isolated among the solutions of the base VI. -/
theorem IsVISemiregularSolution.eventually_eq_of_isVariationalInequalitySolution
    (h : IsVISemiregularSolution K F a) :
    ∀ᶠ x in 𝓝 a, IsVariationalInequalitySolution F 0 0 K x → x = a := by
  obtain ⟨_, c, _, R, hR, ε, hε, h⟩ := h
  filter_upwards [ball_mem_nhds a hR] with x hx hsol
  have hx0 := h 0 (by simpa only [norm_zero] using hε) x hx
    (by simpa only [zero_add] using hsol)
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (by simpa only [norm_zero, mul_zero] using hx0)
    (norm_nonneg _)))

/-- For a locally Lipschitz field, pointwise semistability is equivalent to a
local linear error bound using the natural residual. -/
theorem isVISemistableSolution_iff_eventually_norm_sub_le_mul_norm_naturalMap
    [CompleteSpace E] (hcl : IsClosed K) (hK : Convex ℝ K) (hF : Continuous F)
    (ha : IsVariationalInequalitySolution F 0 0 K a) {δ : ℝ} (hδ : 0 < δ)
    {L : ℝ≥0} (hlip : LipschitzOnWith L F (ball a δ)) :
    IsVISemistableSolution K F a ↔
      ∃ c > (0 : ℝ), ∀ᶠ x in 𝓝 a, ‖x - a‖ ≤ c * ‖variationalInequalityNaturalMap K F x‖ := by
  have hne : K.Nonempty := ⟨a, (isVariationalInequalitySolution_zero_zero_iff.mp ha).1⟩
  rw [isVISemistableSolution_iff_isVISemiregularSolution hF]
  let z (x : E) := x - F x
  let y (x : E) := bestApprox K (z x)
  let r (x : E) := x - y x
  have hz : Continuous z := continuous_id.sub hF
  have hy : Continuous y := (lipschitzWith_bestApprox hne hcl hK).continuous.comp hz
  have hr : Continuous r := continuous_id.sub hy
  have haN := (isVariationalInequalitySolution_iff_naturalMap_eq_zero hne hcl hK).mp ha
  have hya : y a = a := (sub_eq_zero.mp haN).symm
  constructor
  · rintro ⟨_, c, hc, R, hR, ε, hε, h⟩
    let q (x : E) := F x - F (y x) - r x
    have hq : Continuous q := (hF.sub (hF.comp hy)).sub hr
    have hqa : q a = 0 := by simp [q, r, hya]
    have hnear (s : ℝ) (hs : 0 < s) : ∀ᶠ x in 𝓝 a, y x ∈ ball a s := by
      refine hy.continuousAt.eventually ?_
      change ball a s ∈ 𝓝 (y a)
      rw [hya]
      exact ball_mem_nhds a hs
    have hqnear : ∀ᶠ x in 𝓝 a, ‖q x‖ < ε := by
      have hev : ∀ᶠ v in 𝓝 (q a), ‖v‖ < ε := by
        rw [hqa]
        filter_upwards [ball_mem_nhds (0 : E) hε] with v hv
        simpa only [mem_ball, dist_zero_right] using hv
      exact (show Tendsto q (𝓝 a) (𝓝 (q a)) from hq.continuousAt).eventually hev
    refine ⟨1 + c * ((L : ℝ) + 1), by positivity, ?_⟩
    filter_upwards [ball_mem_nhds a hδ, hnear δ hδ, hnear R hR, hqnear]
      with x hxδ hyδ hyR hqε
    have hshift :
        IsVariationalInequalitySolution (fun v => q x + F v) 0 0 K (y x) := by
      apply (isVariationalInequalitySolution_iff_naturalMap_eq_zero hne hcl hK).mpr
      have he : y x - (q x + F (y x)) = z x := by dsimp only [z, q, r]; abel
      rw [variationalInequalityNaturalMap, he, show bestApprox K (z x) = y x from rfl, sub_self]
    have hqbound : ‖q x‖ ≤ ((L : ℝ) + 1) * ‖r x‖ := by
      have hv := hlip.dist_le_mul x hxδ (y x) hyδ
      rw [dist_eq_norm, dist_eq_norm] at hv
      calc
        ‖q x‖ ≤ ‖F x - F (y x)‖ + ‖r x‖ := norm_sub_le _ _
        _ ≤ (L : ℝ) * ‖r x‖ + ‖r x‖ := add_le_add hv le_rfl
        _ = ((L : ℝ) + 1) * ‖r x‖ := by ring
    change ‖x - a‖ ≤ (1 + c * ((L : ℝ) + 1)) * ‖r x‖
    calc
      ‖x - a‖ ≤ ‖r x‖ + ‖y x - a‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ ‖r x‖ + c * ‖q x‖ := add_le_add le_rfl (h _ hqε _ hyR hshift)
      _ ≤ ‖r x‖ + c * (((L : ℝ) + 1) * ‖r x‖) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hqbound hc.le)
      _ = _ := by ring
  · rintro ⟨c, hc, h⟩
    obtain ⟨R, hR, hb⟩ := Metric.eventually_nhds_iff_ball.mp h
    refine ⟨ha, c, hc, R, hR, 1, zero_lt_one, fun q _ x hx hsol => ?_⟩
    have he : x = bestApprox K (x - (q + F x)) :=
      sub_eq_zero.mp ((isVariationalInequalitySolution_iff_naturalMap_eq_zero hne hcl hK).mp hsol)
    have hp : ‖r x‖ ≤ ‖q‖ := by
      have hp := norm_bestApprox_sub_bestApprox_le hne hcl hK (x - (q + F x)) (z x)
      rw [← he, show x - (q + F x) - z x = -q by dsimp only [z]; abel, norm_neg] at hp
      exact hp
    exact (hb x hx).trans (mul_le_mul_of_nonneg_left hp hc.le)

/-- Near an isolated solution, distance to the solution set equals distance
to the designated solution. -/
theorem eventually_infDist_solutionSet_eq_dist_of_isolated_solution
    (ha : IsVariationalInequalitySolution F 0 0 K a)
    (hi : ∀ᶠ x in 𝓝 a, IsVariationalInequalitySolution F 0 0 K x → x = a) :
    ∀ᶠ x in 𝓝 a, infDist x {y | IsVariationalInequalitySolution F 0 0 K y} = dist x a := by
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff_ball.mp hi
  filter_upwards [ball_mem_nhds a (half_pos hε)] with x hx
  refine le_antisymm (infDist_le_dist_of_mem ha) ((le_infDist ⟨a, ha⟩).mpr ?_)
  intro w hw
  by_cases hwa : w = a
  · simp only [hwa, le_refl]
  have hwn : w ∉ ball a ε := fun h => hwa (hb w h hw)
  rw [mem_ball, not_lt] at hwn
  have hxa := mem_ball.mp hx
  have ht := dist_triangle w x a
  rw [dist_comm w x] at ht
  linarith only [hwn, hxa, ht]
