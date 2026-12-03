/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Coercivity
import Numlib.Analysis.Variational.Inequality.Product

/-!
# Blockwise coercivity for variational inequalities

On the product of finitely many closed convex sets, a single nonnegative
radial pairing in a changed block rules out boundary solutions of the
preterminal radial homotopy. This gives existence, and boundedness of the
weak blockwise radial sublevel implies compactness of the solution set.
-/

open Set Metric Bornology

namespace ProductVI

variable {ι : Type*} [Fintype ι] {E : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]

local notation "V" => PiLp 2 E

/-- The feasible product in the Hilbert product space. -/
def feasible (K : ∀ i, Set (E i)) : Set V := {x | ∀ i, x i ∈ K i}

omit [Fintype ι] [∀ i, InnerProductSpace ℝ (E i)] in
/-- A product of closed sets is closed. -/
theorem isClosed_feasible {K : ∀ i, Set (E i)} (hK : ∀ i, IsClosed (K i)) :
    IsClosed (feasible K) := by
  have he : feasible K = ⋂ i, (fun x : V => x i) ⁻¹' K i := by
    ext x
    simp [feasible]
  rw [he]
  exact isClosed_iInter fun i => (hK i).preimage (PiLp.continuous_apply 2 E i)

omit [Fintype ι] in
/-- A product of convex sets is convex. -/
theorem convex_feasible {K : ∀ i, Set (E i)} (hK : ∀ i, Convex ℝ (K i)) :
    Convex ℝ (feasible K) := by
  intro x hx y hy a b ha hb hab i
  exact hK i (hx i) (hy i) ha hb hab

/-- The strict radial sublevel consists of feasible points whose pairing is negative
in every block where the point differs from the reference point. -/
def strictRadialSublevel (K : ∀ i, Set (E i)) (F : V → V) (u : V) : Set V :=
  {x ∈ feasible K | ∀ i, x i ≠ u i → inner ℝ (F x i) (x i - u i) < 0}

/-- The weak radial sublevel consists of feasible points whose pairing is nonpositive
in every block. -/
def weakRadialSublevel (K : ∀ i, Set (E i)) (F : V → V) (u : V) : Set V :=
  {x ∈ feasible K | ∀ i, inner ℝ (F x i) (x i - u i) ≤ 0}

omit [Fintype ι] in
/-- The strict blockwise sublevel is contained in the weak blockwise sublevel. -/
theorem strictRadialSublevel_subset_weak (K : ∀ i, Set (E i)) (F : V → V) (u : V) :
    strictRadialSublevel K F u ⊆ weakRadialSublevel K F u := by
  intro x hx
  refine ⟨hx.1, fun i => ?_⟩
  by_cases h : x i = u i
  · simp [h]
  · exact (hx.2 i h).le

/-- Testing each block against the reference point puts every solution in its weak
blockwise radial sublevel. -/
theorem solution_mem_weakRadialSublevel {K : ∀ i, Set (E i)} {F : V → V} {u x : V}
    (hu : u ∈ feasible K) (hx : IsVariationalInequalitySolution F 0 0 (feasible K) x) :
    x ∈ weakRadialSublevel K F u := by
  have h := isVariationalInequalitySolution_zero_zero_pi_iff.mp hx
  refine ⟨fun i => (h i).1, fun i => ?_⟩
  have ht := (h i).2 (u i) (hu i)
  rwa [show u i - x i = -(x i - u i) by abel, inner_neg_right, neg_nonneg] at ht

omit [Fintype ι] in
/-- A bounded strict blockwise radial sublevel yields a bounded open neighborhood of
the reference point with a nonnegative radial pairing in a changed block on its frontier. -/
theorem exists_open_of_isBounded_strictRadialSublevel [Finite ι]
    {K : ∀ i, Set (E i)} {F : V → V} {u : V} (_hu : u ∈ feasible K)
    (hb : Bornology.IsBounded (strictRadialSublevel K F u)) :
    ∃ Ω : Set V, IsOpen Ω ∧ Bornology.IsBounded Ω ∧ u ∈ Ω ∧
      ∀ x ∈ feasible K, x ∈ frontier Ω →
        ∃ i, x i ≠ u i ∧ 0 ≤ inner ℝ (F x i) (x i - u i) := by
  classical
  let := Fintype.ofFinite ι
  obtain ⟨r, hr, hball⟩ := hb.subset_ball_lt 0 u
  refine ⟨ball u r, isOpen_ball, isBounded_ball, mem_ball_self hr, fun x hx hfront => ?_⟩
  by_contra! he
  have hlt : x ∈ strictRadialSublevel K F u := ⟨hx, he⟩
  have heq : interior (ball u r) = ball u r := isOpen_ball.interior_eq
  exact hfront.2 (heq.symm ▸ hball hlt)

variable [∀ i, FiniteDimensional ℝ (E i)]

/-- A nonnegative radial pairing in any changed block at each feasible frontier point
gives a solution of the product VI in the closure of the bounded open set. -/
theorem exists_solution_of_block_frontier {K : ∀ i, Set (E i)} {F : V → V} {u : V} {Ω : Set V}
    (hcl : ∀ i, IsClosed (K i)) (hc : ∀ i, Convex ℝ (K i)) (hF : ContinuousOn F (feasible K))
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hu : u ∈ feasible K) (huΩ : u ∈ Ω)
    (hrad : ∀ x ∈ feasible K, x ∈ frontier Ω →
      ∃ i, x i ≠ u i ∧ 0 ≤ inner ℝ (F x i) (x i - u i)) :
    ∃ x ∈ closure Ω, IsVariationalInequalitySolution F 0 0 (feasible K) x := by
  refine exists_isVariationalInequalitySolution_of_no_radialHomotopy_frontier
    (isClosed_feasible hcl) (convex_feasible hc) hF hΩ hb hu huΩ ?_
  intro x hfront t ht hsol
  have htest := isVariationalInequalitySolution_zero_zero_pi_iff.mp hsol
  obtain ⟨i, hi, hrad'⟩ := hrad x (fun j => (htest j).1) hfront
  have h := (htest i).2 (u i) (hu i)
  change 0 ≤ inner ℝ ((t • F x + (1 - t) • (x - u)) i) (u i - x i) at h
  rw [show u i - x i = -(x i - u i) by abel, inner_neg_right, neg_nonneg] at h
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, inner_add_left,
    real_inner_smul_left] at h
  have hpos := mul_pos (sub_pos.mpr ht.2) (real_inner_self_pos.mpr (sub_ne_zero.mpr hi))
  linarith only [h, hpos, mul_nonneg ht.1 hrad']

/-- If the weak blockwise radial sublevel is bounded, a continuous product VI has
a nonempty compact solution set. -/
theorem compact_nonempty_solutions_of_isBounded_weakRadialSublevel
    {K : ∀ i, Set (E i)} {F : V → V} {u : V}
    (hcl : ∀ i, IsClosed (K i)) (hc : ∀ i, Convex ℝ (K i)) (hF : ContinuousOn F (feasible K))
    (hu : u ∈ feasible K) (hb : Bornology.IsBounded (weakRadialSublevel K F u)) :
    {x | IsVariationalInequalitySolution F 0 0 (feasible K) x}.Nonempty ∧
      IsCompact {x | IsVariationalInequalitySolution F 0 0 (feasible K) x} := by
  obtain ⟨Ω, hΩ, hΩb, huΩ, hrad⟩ := exists_open_of_isBounded_strictRadialSublevel
    hu (hb.subset (strictRadialSublevel_subset_weak K F u))
  obtain ⟨x, _, hx⟩ := exists_solution_of_block_frontier hcl hc hF hΩ hΩb hu huΩ hrad
  exact ⟨⟨x, hx⟩, isCompact_of_isClosed_isBounded
    (isClosed_setOf_isVariationalInequalitySolution_zero_zero (isClosed_feasible hcl) hF)
    (hb.subset fun _ hy => solution_mem_weakRadialSublevel hu hy)⟩

end ProductVI
