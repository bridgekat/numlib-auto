/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Calculus.FDeriv.Bouligand
import Numlib.Analysis.InnerProductSpace.Coercive
import Numlib.Optimization.Optimality.ConstrainedMeasure

/-!
# Quadratically regularized directional subproblems
-/

open Filter Metric Set Topology
open scoped InnerProductSpace

namespace Optimization
namespace LineSearch

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {f : E → ℝ} {D : E → ℝ} {X : Set E} {x d : E} {H : E →L[ℝ] E}

/-- The directional objective with quadratic regularization. -/
noncomputable def directionalQuadratic (D : E → ℝ) (H : E →L[ℝ] E) (v : E) : ℝ :=
  D v + ⟪H v, v⟫_ℝ / 2

/-- The minimizing feasible displacements for the directional subproblem. -/
def DirectionalQuadraticMinimizer (D : E → ℝ) (H : E →L[ℝ] E) (X : Set E) (x d : E) : Prop :=
  d ∈ feasibleSteps X x ∧ IsMinOn (directionalQuadratic D H) (feasibleSteps X x) d

private theorem bouligand_zero (hD : HasBouligandDerivativeAt f D x) : D 0 = 0 := by
  simpa using hD.map_nonneg_smul (a := 0) le_rfl (0 : E)

private theorem norm_bouligand_le (hD : HasBouligandDerivativeAt f D x)
    {L : NNReal} (hL : LipschitzWith L D) (v : E) : ‖D v‖ ≤ (L : ℝ) * ‖v‖ := by
  simpa only [dist_eq_norm, bouligand_zero hD, sub_zero] using hL.dist_le_mul v 0

/-- A positive quadratic coefficient bounds every minimizer by twice the
Lipschitz constant of the directional derivative divided by that coefficient. -/
theorem DirectionalQuadraticMinimizer.norm_le (hd : DirectionalQuadraticMinimizer D H X x d)
    (hx : x ∈ X) (hD : HasBouligandDerivativeAt f D x) {L : NNReal} (hL : LipschitzWith L D)
    {c : ℝ} (hc : 0 < c) (hH : ∀ v, c * ‖v‖ ^ 2 ≤ ⟪H v, v⟫_ℝ) :
    ‖d‖ ≤ 2 * (L : ℝ) / c := by
  have hm := isMinOn_iff.mp hd.2 0 (zero_mem_feasibleSteps.mpr hx)
  simp only [directionalQuadratic, bouligand_zero hD, map_zero, inner_zero_right,
    zero_div, add_zero]
    at hm
  have hn : -(L : ℝ) * ‖d‖ ≤ D d := by
    have hval := (neg_le_abs (D d)).trans (norm_bouligand_le hD hL d)
    linarith
  by_contra! hb
  have hnpos : 0 < ‖d‖ := lt_of_le_of_lt (div_nonneg (by positivity) hc.le) hb
  have hprod := mul_pos (sub_pos.mpr ((div_lt_iff₀ hc).mp hb)) hnpos
  nlinarith only [hH d, hm, hn, hprod]

/-- A positive quadratic form ensures that the subproblem on a closed
feasible set attains its minimum. -/
theorem exists_directionalQuadraticMinimizer [ProperSpace E] (hX : IsClosed X) (hx : x ∈ X)
    (hD : HasBouligandDerivativeAt f D x) {c : ℝ} (hc : 0 < c)
    (hH : ∀ v, c * ‖v‖ ^ 2 ≤ ⟪H v, v⟫_ℝ) :
    ∃ d, DirectionalQuadraticMinimizer D H X x d := by
  obtain ⟨L, U, hU, hLip⟩ := hD.1
  have hL := hD.lipschitzWith hU hLip
  have hcont : Continuous (directionalQuadratic D H) :=
    hL.continuous.add ((H.continuous.inner continuous_id).div_const 2)
  apply hcont.continuousOn.exists_isMinOn' (isClosed_feasibleSteps hX x)
    (zero_mem_feasibleSteps.mpr hx)
  apply Filter.Eventually.filter_mono inf_le_left
  filter_upwards [(tendsto_norm_cocompact_atTop (E := E)).eventually_ge_atTop (2 * (L : ℝ) / c)]
    with v hv
  simp only [directionalQuadratic, bouligand_zero hD, map_zero, inner_zero_right,
    zero_div, add_zero]
  have hv' := (div_le_iff₀ hc).mp hv
  have hval := (neg_le_abs (D v)).trans (norm_bouligand_le hD hL v)
  nlinarith only [hval, hH v, mul_nonneg (sub_nonneg.mpr hv') (norm_nonneg v)]

/-- The minimum value is nonpositive and is zero exactly when all feasible
directional derivatives are nonnegative. -/
theorem DirectionalQuadraticMinimizer.value_nonpos_and_eq_zero_iff
    (hd : DirectionalQuadraticMinimizer D H X x d) (hX : Convex ℝ X) (hx : x ∈ X)
    (hD : HasBouligandDerivativeAt f D x) (hH : ∀ v, 0 ≤ ⟪H v, v⟫_ℝ) :
    directionalQuadratic D H d ≤ 0 ∧
      (directionalQuadratic D H d = 0 ↔ ∀ v ∈ feasibleSteps X x, 0 ≤ D v) := by
  have hm := isMinOn_iff.mp hd.2
  have hmin : directionalQuadratic D H d ≤ 0 := by
    simpa [directionalQuadratic, bouligand_zero hD] using hm 0 (zero_mem_feasibleSteps.mpr hx)
  refine ⟨hmin, ?_, fun h ↦
    le_antisymm hmin (add_nonneg (h d hd.1) (div_nonneg (hH d) zero_le_two))⟩
  intro hz v hv
  have hl : Tendsto (fun t : ℝ ↦ D v + t * ⟪H v, v⟫_ℝ / 2) (𝓝[>] 0) (𝓝 (D v)) :=
    (by
      have hc : Continuous (fun t : ℝ ↦ D v + t * ⟪H v, v⟫_ℝ / 2) := by fun_prop
      have hh := (hc.continuousAt (x := (0 : ℝ))).continuousWithinAt (s := Ioi (0 : ℝ))
      simpa only [zero_mul, zero_div, add_zero] using hh.tendsto)
  apply ge_of_tendsto hl
  filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
  have hp : 0 ≤ directionalQuadratic D H (t • v) :=
    hz ▸ hm _ (smul_mem_feasibleSteps hX hx hv ht.1.le ht.2)
  rw [directionalQuadratic, hD.map_nonneg_smul ht.1.le, map_smul, real_inner_smul_left,
    real_inner_smul_right, smul_eq_mul] at hp
  exact nonneg_of_mul_nonneg_right (by nlinarith only [hp]) ht.1

/-- Along a convergent sequence of base points of a locally Lipschitz
objective, the directional derivatives have a common Lipschitz constant. -/
theorem exists_uniform_lipschitzWith_bouligand_of_tendsto
    {u : ℕ → E} {a : E} {Dseq : ℕ → E → ℝ} (hu : Tendsto u atTop (𝓝 a))
    (ha : ∃ L : NNReal, ∃ U ∈ 𝓝 a, LipschitzOnWith L f U)
    (hD : ∀ k, HasBouligandDerivativeAt f (Dseq k) (u k)) :
    ∃ L : NNReal, ∀ k, LipschitzWith L (Dseq k) := by
  obtain ⟨L₀, U₀, hU₀, hLip₀⟩ := ha
  obtain ⟨V, hVU, hV, haV⟩ := _root_.mem_nhds_iff.mp hU₀
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hu.eventually (hV.mem_nhds haV))
  choose L U hU hLip using fun k ↦ (hD k).1
  refine ⟨L₀ + ∑ k ∈ Finset.range N, L k, fun k ↦ ?_⟩
  by_cases hk : N ≤ k
  · exact ((hD k).lipschitzWith (mem_of_superset (hV.mem_nhds (hN k hk)) hVU) hLip₀).weaken
      (le_add_of_nonneg_right zero_le)
  · have hs : L k ≤ ∑ j ∈ Finset.range N, L j :=
      Finset.single_le_sum (fun _ _ ↦ zero_le) (Finset.mem_range.mpr (lt_of_not_ge hk))
    exact ((hD k).lipschitzWith (hU k) (hLip k)).weaken (hs.trans (le_add_of_nonneg_left zero_le))

end LineSearch
end Optimization
