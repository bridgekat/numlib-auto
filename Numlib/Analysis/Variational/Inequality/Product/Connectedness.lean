/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Product.NaturalMap
import Numlib.Topology.WeakUnivalence

/-!
# Connectedness and stability of product VI solutions

A globally P₀ field on a finite product gives a natural map approximated by
open embeddings. Localizing its zero and nearby fibers yields connectedness,
uniqueness when a solution is isolated, and stability under constant shifts.
-/

open Bornology Metric Set

namespace ProductVI

variable {ι : Type*} [Fintype ι] {E : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
  [∀ i, FiniteDimensional ℝ (E i)]

local notation "V" => PiLp 2 E

private abbrev solutions (K : ∀ i, Set (E i)) (F : V → V) : Set V :=
  {x | IsVariationalInequalitySolution F 0 0 (feasible K) x}

variable {K : ∀ i, Set (E i)} {F : PiLp 2 E → PiLp 2 E}

omit [∀ i, FiniteDimensional ℝ (E i)] in
private theorem feasible_nonempty_of_solutions_nonempty (hne : (solutions K F).Nonempty) :
    (feasible K).Nonempty := by
  obtain ⟨x, hx⟩ := hne
  exact ⟨x, (isVariationalInequalitySolution_zero_zero_iff.mp hx).1⟩

private theorem naturalMap_zeroSet_eq_solutions (hne : (feasible K).Nonempty)
    (hcl : ∀ i, IsClosed (K i)) (hc : ∀ i, Convex ℝ (K i)) :
    variationalInequalityNaturalMap (feasible K) F ⁻¹' {0} = solutions K F := by
  let := FiniteDimensional.completeSpace ℝ V
  ext x
  exact (isVariationalInequalitySolution_iff_naturalMap_eq_zero hne
    (isClosed_feasible hcl) (convex_feasible hc)).symm

/-- A nonempty compact solution set for a continuous globally P₀ field on a
closed convex product is connected. -/
theorem IsPZeroOn.isConnected_solutions_of_isCompact
    (hP : IsPZeroOn F univ) (hF : Continuous F)
    (hcl : ∀ i, IsClosed (K i)) (hc : ∀ i, Convex ℝ (K i))
    (hne : (solutions K F).Nonempty) (hcomp : IsCompact (solutions K F)) :
    IsConnected (solutions K F) := by
  let := FiniteDimensional.completeSpace ℝ V
  have hneK := feasible_nonempty_of_solutions_nonempty hne
  have he := naturalMap_zeroSet_eq_solutions hneK hcl hc (F := F)
  rw [← he] at hne hcomp ⊢
  obtain ⟨G, hG, hlim⟩ := hP.exists_openEmbedding_approximation_naturalMap hF hneK hcl hc
  exact isConnected_zeroSet_of_openEmbedding_approximation
    (continuous_naturalMap hneK (isClosed_feasible hcl) (convex_feasible hc) hF)
    hG hlim hne hcomp

/-- An isolated solution for a continuous globally P₀ field on a closed convex
product is the unique solution. -/
theorem IsPZeroOn.solutions_eq_singleton_of_isolated_solution
    (hP : IsPZeroOn F univ) (hF : Continuous F)
    (hcl : ∀ i, IsClosed (K i)) (hc : ∀ i, Convex ℝ (K i)) {a : V}
    (ha : a ∈ solutions K F)
    (hiso : IsOpen ((Subtype.val : solutions K F → V) ⁻¹' {a})) :
    solutions K F = {a} := by
  let := FiniteDimensional.completeSpace ℝ V
  have hneK := feasible_nonempty_of_solutions_nonempty ⟨a, ha⟩
  have he := naturalMap_zeroSet_eq_solutions hneK hcl hc (F := F)
  rw [← he] at ha hiso ⊢
  obtain ⟨G, hG, hlim⟩ := hP.exists_openEmbedding_approximation_naturalMap hF hneK hcl hc
  exact zeroSet_eq_of_compact_clopen_of_openEmbedding_approximation
    (continuous_naturalMap hneK (isClosed_feasible hcl) (convex_feasible hc) hF)
    hG hlim (singleton_nonempty a) isCompact_singleton (singleton_subset_iff.mpr ha) hiso

/-- If the solution set is nonempty and compact, a positive closed natural
residual sublevel is bounded. -/
theorem IsPZeroOn.exists_pos_isBounded_naturalMap_sublevel
    (hP : IsPZeroOn F univ) (hF : Continuous F)
    (hcl : ∀ i, IsClosed (K i)) (hc : ∀ i, Convex ℝ (K i))
    (hne : (solutions K F).Nonempty) (hcomp : IsCompact (solutions K F)) :
    ∃ η > (0 : ℝ), IsBounded
      {x | ‖variationalInequalityNaturalMap (feasible K) F x‖ ≤ η} := by
  let := FiniteDimensional.completeSpace ℝ V
  let f := variationalInequalityNaturalMap (feasible K) F
  have hneK := feasible_nonempty_of_solutions_nonempty hne
  have he : f ⁻¹' {0} = solutions K F := naturalMap_zeroSet_eq_solutions hneK hcl hc
  have hf : Continuous f :=
    continuous_naturalMap hneK (isClosed_feasible hcl) (convex_feasible hc) hF
  obtain ⟨U, hU, hUb, hUS, r, hr, hbd⟩ :=
    exists_ball_clearance_zeroSet hf (he.symm ▸ hcomp.isBounded)
  obtain ⟨a, ha⟩ := hne
  have haMem : a ∈ f ⁻¹' {0} := he.symm ▸ ha
  have ha0 : f a = 0 := haMem
  obtain ⟨G, hG, hlim⟩ := hP.exists_openEmbedding_approximation_naturalMap hF hneK hcl hc
  have hloc := ball_subset_image_and_preimage_subset_of_openEmbedding_approximation
    hf hG hlim hU hUb (hUS ha0) hr (by simpa only [ha0, norm_zero] using hr)
    (fun x hx => by linarith only [hbd x hx, hr])
  refine ⟨r / 2, by positivity, hUb.subset fun x hx => hloc.2 ?_⟩
  exact mem_ball_zero_iff.mpr (lt_of_le_of_lt hx (half_lt_self hr))

/-- Small constant shifts preserve nonempty compact solution sets for continuous
globally P₀ fields on closed convex products. -/
theorem IsPZeroOn.exists_compact_nonempty_solutions_add_const
    (hP : IsPZeroOn F univ) (hF : Continuous F)
    (hcl : ∀ i, IsClosed (K i)) (hc : ∀ i, Convex ℝ (K i))
    (hne : (solutions K F).Nonempty) (hcomp : IsCompact (solutions K F)) :
    ∃ ε > (0 : ℝ), ∀ q : V, ‖q‖ < ε →
      (solutions K (fun x => q + F x)).Nonempty ∧ IsCompact (solutions K (fun x => q + F x)) := by
  let := FiniteDimensional.completeSpace ℝ V
  let f := variationalInequalityNaturalMap (feasible K) F
  have hneK := feasible_nonempty_of_solutions_nonempty hne
  have he : f ⁻¹' {0} = solutions K F := naturalMap_zeroSet_eq_solutions hneK hcl hc
  have hf : Continuous f :=
    continuous_naturalMap hneK (isClosed_feasible hcl) (convex_feasible hc) hF
  obtain ⟨U, hU, hUb, hUS, r, hr, hbd⟩ :=
    exists_ball_clearance_zeroSet hf (he.symm ▸ hcomp.isBounded)
  obtain ⟨a, ha⟩ := hne
  have haMem : a ∈ f ⁻¹' {0} := he.symm ▸ ha
  have ha0 : f a = 0 := haMem
  refine ⟨r, hr, fun q hq => ?_⟩
  let Fq : V → V := fun x => q + F x
  let g := variationalInequalityNaturalMap (feasible K) Fq
  have hFq : Continuous Fq := continuous_const.add hF
  have hg : Continuous g :=
    continuous_naturalMap hneK (isClosed_feasible hcl) (convex_feasible hc) hFq
  have hd (x : V) : dist (g x) (f x) ≤ ‖q‖ := by
    refine (dist_naturalMap_le hneK (isClosed_feasible hcl) (convex_feasible hc) x).trans_eq ?_
    change dist (q + F x) (F x) = ‖q‖
    rw [dist_eq_norm, add_sub_cancel_right]
  have hga : ‖g a‖ < r := by
    have ht := (hd a).trans_lt hq
    simpa only [ha0, dist_zero_right] using ht
  have hbd' (x : V) (hx : x ∈ frontier U) : 3 * r ≤ ‖g x‖ := by
    have ht := dist_triangle (f x) (g x) 0
    rw [dist_zero_right, dist_zero_right, dist_comm (f x) (g x)] at ht
    linarith only [hbd x hx, ht, hd x, hq]
  obtain ⟨G, hG, hlim⟩ := (hP.add_const q).exists_openEmbedding_approximation_naturalMap
    hFq hneK hcl hc
  obtain ⟨him, hpre⟩ := ball_subset_image_and_preimage_subset_of_openEmbedding_approximation
    hg hG hlim hU hUb (hUS ha0) hr hga hbd'
  obtain ⟨y, _, hy⟩ := him (mem_ball_self hr)
  have hB : IsBounded (g ⁻¹' {0}) := by
    apply hUb.subset
    intro x hx
    apply hpre
    change g x ∈ ball (0 : V) r
    rw [show g x = 0 from hx]
    exact mem_ball_self hr
  have hgS : g ⁻¹' {0} = solutions K Fq := naturalMap_zeroSet_eq_solutions hneK hcl hc
  rw [← hgS]
  exact ⟨⟨y, hy⟩, isCompact_of_isClosed_isBounded (isClosed_singleton.preimage hg) hB⟩

end ProductVI
