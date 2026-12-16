/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Topology.DiscreteSubset
import Numlib.Analysis.Variational.Inequality.Sensitivity.PointwiseStability
import Numlib.Analysis.Variational.Inequality.Sensitivity.SetStability

/-!
# Semistability and boundedness of nearby VI solutions
-/

open Bornology Filter Metric Set
open scoped BigOperators Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {K : Set E} {F : E → E}

/-- The union of the solution sets for constant field shifts of norm below
the specified threshold. -/
def variationalInequalityShiftedSolutionUnion (K : Set E) (F : E → E) (ε : ℝ) : Set E :=
  {x | ∃ q : E, ‖q‖ < ε ∧ IsVariationalInequalitySolution (fun y => q + F y) 0 0 K x}

/-- The solution graph for constant shifts of a continuous field over a
closed feasible set is closed. -/
theorem isClosed_variationalInequalityShiftedSolutionGraph
    (hcl : IsClosed K) (hF : Continuous F) :
    IsClosed {p : E × E | IsVariationalInequalitySolution (fun y => p.1 + F y) 0 0 K p.2} := by
  have he : {p : E × E | IsVariationalInequalitySolution (fun y => p.1 + F y) 0 0 K p.2} =
      Prod.snd ⁻¹' K ∩ ⋂ y : K, {p | 0 ≤ inner ℝ (p.1 + F p.2) ((y : E) - p.2)} := by
    ext p
    rw [mem_ofPred_eq, isVariationalInequalitySolution_zero_zero_iff, mem_inter_iff, mem_iInter]
    refine and_congr_right fun _ => ⟨fun h y => h y y.2, fun h y hy => h ⟨y, hy⟩⟩
  rw [he]
  exact (hcl.preimage continuous_snd).inter (isClosed_iInter fun y =>
    isClosed_le continuous_const
      ((continuous_fst.add (hF.comp continuous_snd)).inner (continuous_const.sub continuous_snd)))

/-- Semistability of a nonempty, bounded solution set gives a uniform bound
on solutions of all sufficiently small constant shifts. -/
theorem IsVariationalInequalitySemistable.exists_pos_isBounded_shiftedSolutionUnion
    [CompleteSpace E] (hcl : IsClosed K) (hK : Convex ℝ K) (hF : Continuous F)
    (hne : {x | IsVariationalInequalitySolution F 0 0 K x}.Nonempty)
    (hb : IsBounded {x | IsVariationalInequalitySolution F 0 0 K x})
    (h : IsVariationalInequalitySemistable K F) :
    ∃ ε > (0 : ℝ), IsBounded (variationalInequalityShiftedSolutionUnion K F ε) := by
  have hKne := hne.mono fun _ hx => (isVariationalInequalitySolution_zero_zero_iff.mp hx).1
  obtain ⟨c, hc, ε, hε, hq⟩ := ((variationalInequalitySemistable_tfae hKne hcl hK hF).out 1 2).mp h
  obtain ⟨R, hR⟩ := hb.exists_norm_le
  refine ⟨ε, hε, isBounded_iff_forall_norm_le.mpr ⟨R + (c * ε + 1), ?_⟩⟩
  rintro x ⟨q, hqε, hsol⟩
  have hx := (hq q hqε x hsol).trans (mul_le_mul_of_nonneg_left hqε.le hc.le)
  obtain ⟨y, hy, hxy⟩ := (infDist_lt_iff hne).mp (hx.trans_lt (lt_add_one _))
  rw [dist_eq_norm] at hxy
  calc
    ‖x‖ = ‖y + (x - y)‖ := by rw [add_comm y, sub_add_cancel]
    _ ≤ ‖y‖ + ‖x - y‖ := norm_add_le _ _
    _ ≤ R + (c * ε + 1) := add_le_add (hR y hy) hxy.le

/-- If a neighborhood of shifts has uniformly bounded solutions and
every base solution is semiregular, the base solution set is finite and
the VI is semistable. -/
theorem finite_solutions_and_isVariationalInequalitySemistable_of_isBounded_shiftedSolutionUnion
    [FiniteDimensional ℝ E] (hcl : IsClosed K) (hK : Convex ℝ K) (hF : Continuous F)
    (hne : {x | IsVariationalInequalitySolution F 0 0 K x}.Nonempty)
    {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hb : IsBounded (variationalInequalityShiftedSolutionUnion K F ε₀))
    (hs : ∀ a, IsVariationalInequalitySolution F 0 0 K a → IsVISemiregularSolution K F a) :
    {x | IsVariationalInequalitySolution F 0 0 K x}.Finite ∧
      IsVariationalInequalitySemistable K F := by
  classical
  let _ := FiniteDimensional.completeSpace ℝ E
  let S := {x | IsVariationalInequalitySolution F 0 0 K x}
  let B := variationalInequalityShiftedSolutionUnion K F ε₀
  have hSB : S ⊆ B := by
    intro x hx
    change IsVariationalInequalitySolution F 0 0 K x at hx
    exact ⟨0, by simpa only [norm_zero] using hε₀, by simpa only [zero_add] using hx⟩
  have hSc : IsCompact S :=
    isCompact_of_isClosed_isBounded
      (isClosed_setOf_isVariationalInequalitySolution_zero_zero hcl hF.continuousOn) (hb.subset hSB)
  have hSd : IsDiscrete S := by
    apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
    intro a ha
    obtain ⟨R, hR, h⟩ := Metric.eventually_nhds_iff_ball.mp
      (hs a ha).eventually_eq_of_isVariationalInequalitySolution
    refine ⟨ball a R, isOpen_ball, ?_⟩
    ext x
    exact ⟨fun hx => mem_singleton_iff.mpr (h x hx.1 hx.2), fun hx => by
      rw [mem_singleton_iff.mp hx]
      exact ⟨mem_ball_self hR, ha⟩⟩
  have hfin := hSc.finite hSd
  refine ⟨hfin, ?_⟩
  let : Fintype S := hfin.fintype
  have hnear (a : S) := (hs a a.2).2
  choose d hd R hR η hη hbound using hnear
  let U := ⋃ a : S, ball (a : E) (R a)
  have ho : IsOpen U := isOpen_iUnion fun _ => isOpen_ball
  have hSU : S ⊆ U := fun a ha => mem_iUnion.mpr ⟨⟨a, ha⟩, mem_ball_self (hR ⟨a, ha⟩)⟩
  let G := {p : E × E | IsVariationalInequalitySolution (fun y => p.1 + F y) 0 0 K p.2}
  let D := (closedBall (0 : E) ε₀ ×ˢ closure B) ∩ (G ∩ Prod.snd ⁻¹' Uᶜ)
  have hD : IsCompact D := ((isCompact_closedBall _ _).prod hb.isCompact_closure).inter_right
    ((isClosed_variationalInequalityShiftedSolutionGraph hcl hF).inter
      (ho.isClosed_compl.preimage continuous_snd))
  have hno : 0 ∉ Prod.fst '' D := by
    rintro ⟨⟨q, x⟩, hx, hq⟩
    change q = 0 at hq
    subst q
    have hxs : x ∈ S := by
      have hm : IsVariationalInequalitySolution (fun y => (0 : E) + F y) 0 0 K x := hx.2.1
      change IsVariationalInequalitySolution F 0 0 K x
      simpa only [zero_add] using hm
    exact hx.2.2 (hSU hxs)
  have hclosed : IsClosed (Prod.fst '' D) := (hD.image continuous_fst).isClosed
  have hlocal : ∀ᶠ q in 𝓝 (0 : E), q ∉ Prod.fst '' D := hclosed.isOpen_compl.mem_nhds hno
  have hsmall : ∀ᶠ q in 𝓝 (0 : E), ∀ a : S, ‖q‖ < η a := by
    refine eventually_all.mpr fun a => ?_
    filter_upwards [ball_mem_nhds (0 : E) (hη a)] with q hq
    simpa only [mem_ball, dist_zero_right] using hq
  obtain ⟨ε, hε, hεb⟩ := Metric.eventually_nhds_iff_ball.mp (hlocal.and hsmall)
  have hKne := hne.mono fun _ hx => (isVariationalInequalitySolution_zero_zero_iff.mp hx).1
  apply ((variationalInequalitySemistable_tfae hKne hcl hK hF).out 2 1).mp
  let c := 1 + ∑ a : S, d a
  have hc : 0 < c := add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg fun a _ => (hd a).le)
  refine ⟨c, hc, min ε₀ ε, lt_min hε₀ hε, fun q hq x hsol => ?_⟩
  have hqε₀ := hq.trans_le (min_le_left _ _)
  have hqε : q ∈ ball (0 : E) ε := by
    rw [mem_ball, dist_zero_right]
    exact hq.trans_le (min_le_right _ _)
  obtain ⟨hqD, hqη⟩ := hεb q hqε
  have hxU : x ∈ U := by
    by_contra hxU
    apply hqD
    refine ⟨(q, x), ⟨⟨?_, subset_closure (show x ∈ B from ⟨q, hqε₀, hsol⟩)⟩, hsol, hxU⟩, rfl⟩
    simpa only [mem_closedBall, dist_zero_right] using hqε₀.le
  obtain ⟨a, hxa⟩ := mem_iUnion.mp hxU
  have hdc : d a ≤ c := by
    have hsum := Finset.single_le_sum (f := d) (fun j _ => (hd j).le) (Finset.mem_univ a)
    dsimp only [c]
    linarith only [hsum]
  calc
    infDist x S ≤ dist x a := infDist_le_dist_of_mem a.2
    _ ≤ d a * ‖q‖ := by rw [dist_eq_norm]; exact hbound a q (hqη a) x hxa hsol
    _ ≤ c * ‖q‖ := mul_le_mul_of_nonneg_right hdc (norm_nonneg _)
