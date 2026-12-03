/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.InnerProductSpace.MonotoneRelation.ForwardBackwardModified
import Numlib.Optimization.LineSearch.Dini

/-!
# Backtracking in modified forward–backward splitting

At a nonsolution in the backward domain, the closed backward graph
bounds the scaled trial displacement away from zero.
-/

open Filter LineSearch Metric Set
open scoped InnerProductSpace Topology

namespace ConvexAnalysis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {A : SetRel E E} {B : E → E}

/-- A candidate half-step in the modified forward–backward line search. -/
noncomputable def modifiedForwardBackwardTrial
    (hA : IsMaximalMonotoneRel (innerₗ E) A) (B : E → E) (x : E) (i : ℕ) : E :=
  hA.resolvent (dyadicStep_pos i) (x - dyadicStep i • B x)

omit [FiniteDimensional ℝ E] in
/-- The scaled displacement at a resolvent trial gives an exact backward
graph value after subtracting the forward field at the starting point. -/
theorem scaled_displacement_mem_of_resolventRel {c : ℝ} {x p : E}
    (hc : 0 < c) (hp : (x - c • B x, p) ∈ resolventRel A c) :
    (p, c⁻¹ • (x - p) - B x) ∈ A := by
  obtain ⟨u, hu, he⟩ := hp
  change x - c • B x = p + c • u at he
  have hu' : u = c⁻¹ • (x - p) - B x := by
    apply (smul_right_injective E hc.ne')
    change c • u = c • (c⁻¹ • (x - p) - B x)
    rw [smul_sub, smul_smul, mul_inv_cancel₀ hc.ne', one_smul]
    calc
      c • u = (x - c • B x) - p := by rw [he, add_sub_cancel_left]
      _ = x - p - c • B x := by abel
  simpa only [hu'] using hu

/-- The trial satisfies the modified forward–backward line-search
criterion if its scaled forward-field change is small enough. -/
def modifiedForwardBackwardAccepts (hA : IsMaximalMonotoneRel (innerₗ E) A)
    (B : E → E) (γ : ℝ) (x : E) (i : ℕ) : Prop :=
  let p := modifiedForwardBackwardTrial hA B x i
  dyadicStep i * ‖B p - B x‖ ≤ γ * ‖p - x‖

set_option maxHeartbeats 700000 in
-- The proof uses the distance of a point from the closed backward graph.
/-- Every sufficiently small dyadic step is acceptable at a nonsolution
where the forward field is continuous along the backward domain. -/
theorem eventually_modifiedForwardBackwardAccepts
    (hA : IsMaximalMonotoneRel (innerₗ E) A) {x : E} {γ : ℝ} (hγ : 0 < γ)
    (hx : x ∈ Prod.fst '' (A : Set (E × E)))
    (hB : ContinuousOn B (Prod.fst '' (A : Set (E × E))))
    (hzero : (x, 0) ∉ addOperatorRel A B) :
    ∀ᶠ i in atTop, modifiedForwardBackwardAccepts hA B γ x i := by
  let p := modifiedForwardBackwardTrial hA B x
  let r (i : ℕ) := (dyadicStep i)⁻¹ • (x - p i)
  have hp (i : ℕ) : (x - dyadicStep i • B x, p i) ∈ resolventRel A (dyadicStep i) :=
    (hA.mem_resolventRel_iff (dyadicStep_pos i) _ _).mpr rfl
  have hpr (i : ℕ) : (p i, r i - B x) ∈ A :=
    scaled_displacement_mem_of_resolventRel (dyadicStep_pos i) (hp i)
  obtain ⟨⟨a, v⟩, hv, rfl⟩ := hx
  have hv' : (a, v + B a) ∈ addOperatorRel A B := by
    change (a, v + B a - B a) ∈ A
    rwa [add_sub_cancel_right]
  have hclim : Tendsto dyadicStep atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by norm_num)
  have hpB (i : ℕ) : dist (p i) a ≤ dyadicStep i * ‖v + B a‖ := by
    have hh := norm_forwardBackward_step_le_of_mem hA (dyadicStep_pos i) hv'
    change (dyadicStep i)⁻¹ * ‖p i - a‖ ≤ ‖v + B a‖ at hh
    rw [← div_eq_inv_mul, div_le_iff₀ (dyadicStep_pos i), mul_comm] at hh
    simpa only [dist_eq_norm] using hh
  have hplim : Tendsto p atTop (𝓝 a) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg)
      (Eventually.of_forall hpB) ?_
    simpa only [zero_mul] using hclim.mul_const ‖v + B a‖
  have ha : a ∈ Prod.fst '' (A : Set (E × E)) := ⟨(a, v), hv, rfl⟩
  have hpD (i : ℕ) : p i ∈ Prod.fst '' (A : Set (E × E)) :=
    ⟨(p i, r i - B a), hpr i, rfl⟩
  have hBlim : Tendsto (fun i ↦ B (p i)) atTop (𝓝 (B a)) :=
    (hB a ha).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hplim, Eventually.of_forall hpD⟩)
  have hnot : (a, -B a) ∉ A := fun hn ↦ hzero (mem_addOperatorRel_zero_iff.mpr hn)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hA.isClosed.isOpen_compl
    (a, -B a) hnot
  have hrlower : ∀ᶠ i in atTop, ε ≤ ‖r i‖ := by
    filter_upwards [hplim.eventually (ball_mem_nhds a hε)] with i hpi
    by_contra! hri
    have hd : dist (p i, r i - B a) (a, -B a) < ε := by
      rw [Prod.dist_eq]
      refine max_lt hpi ?_
      simpa only [dist_eq_norm, sub_neg_eq_add, sub_add_cancel] using hri
    exact hball hd (hpr i)
  filter_upwards [hrlower, hBlim.eventually (ball_mem_nhds (B a) (mul_pos hγ hε))]
    with i hri hBi
  have hB' : ‖B (p i) - B a‖ ≤ γ * ‖r i‖ :=
    (by simpa only [mem_ball, dist_eq_norm] using (show dist (B (p i)) (B a) < γ * ε from hBi) :
      ‖B (p i) - B a‖ < γ * ε).le.trans (mul_le_mul_of_nonneg_left hri hγ.le)
  have he : dyadicStep i * ‖r i‖ = ‖p i - a‖ := by
    dsimp only [r]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (dyadicStep_pos i).le),
      ← mul_assoc, mul_inv_cancel₀ (dyadicStep_pos i).ne', one_mul, norm_sub_rev]
  change dyadicStep i * ‖B (p i) - B a‖ ≤ γ * ‖p i - a‖
  rw [← he]
  linarith only [mul_le_mul_of_nonneg_left hB' (dyadicStep_pos i).le]

/-- The halving search has a unique first accepted index at every nonsolution
in the backward domain. -/
theorem existsUnique_modifiedForwardBackwardIndex
    (hA : IsMaximalMonotoneRel (innerₗ E) A) {x : E} {γ : ℝ} (hγ : 0 < γ)
    (hx : x ∈ Prod.fst '' (A : Set (E × E)))
    (hB : ContinuousOn B (Prod.fst '' (A : Set (E × E))))
    (hzero : (x, 0) ∉ addOperatorRel A B) :
    ∃! i, IsLeast {j | modifiedForwardBackwardAccepts hA B γ x j} i := by
  classical
  have he := (eventually_modifiedForwardBackwardAccepts hA hγ hx hB hzero).exists
  refine ⟨Nat.find he, ⟨Nat.find_spec he, fun j hj ↦ Nat.find_min' he hj⟩, ?_⟩
  intro j hj
  exact le_antisymm (hj.2 (Nat.find_spec he)) (Nat.find_min' he hj.1)

end ConvexAnalysis
