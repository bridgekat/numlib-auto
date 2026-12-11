/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Product.PFunctions
import NumlibSurface.Texts.FacchineiPang.Chapter03.Section05.Coercivity

/-!
# P properties and solution uniqueness

The P properties in Section 3.5.2 of [facchinei2003finite] exploit the block
structure. They yield solution uniqueness and give coercivity criteria
for the existence of solutions.
-/

open Set

namespace FacchineiPang.Chapter03

variable {N : ℕ} {d : Fin N → ℕ}

local notation "Blocks" => (fun i : Fin N => EuclideanSpace ℝ (Fin (d i)))
local notation "Profile" => PiLp 2 Blocks

/-- **Definition 3.5.8(a)** of [facchinei2003finite]. -/
abbrev definition_3_5_8_a (K : ∀ i, Set (Blocks i)) (F : Profile → Profile) : Prop :=
  ProductVI.IsPZeroOn F (equation_3_5_1 K)

/-- **Definition 3.5.8(b)** of [facchinei2003finite]. The positive part of each block
pairing contributes to the sum, so this equals the sum over the strictly positive blocks. -/
abbrev definition_3_5_8_b (K : ∀ i, Set (Blocks i)) (F : Profile → Profile) (σ : ℝ) : Prop :=
  ProductVI.IsPStarOnWith F (equation_3_5_1 K) σ

/-- **Definition 3.5.8(c)** of [facchinei2003finite]. -/
abbrev definition_3_5_8_c (K : ∀ i, Set (Blocks i)) (F : Profile → Profile) : Prop :=
  ProductVI.IsPOn F (equation_3_5_1 K)

/-- **Definition 3.5.8(d)** of [facchinei2003finite]. -/
abbrev definition_3_5_8_d (K : ∀ i, Set (Blocks i)) (F : Profile → Profile) : Prop :=
  ProductVI.IsUniformlyPOn F (equation_3_5_1 K)

/-- **Proposition 3.5.10(a)** of [facchinei2003finite]. A P field gives at most one solution. -/
theorem proposition_3_5_10_a {K : ∀ i, Set (Blocks i)} {F : Profile → Profile}
    (h : definition_3_5_8_c K F) :
    {x | IsVariationalInequalitySolution F 0 0 (equation_3_5_1 K) x}.Subsingleton :=
  h.subsingleton_solutions

/-- **Proposition 3.5.10(b)** of [facchinei2003finite]. A continuous uniformly P field
on a nonempty closed convex product gives exactly one solution. Nonempty feasibility
is necessary and is implicit in the use of a feasible reference point in the source. -/
theorem proposition_3_5_10_b {K : ∀ i, Set (Blocks i)} {F : Profile → Profile}
    (h : definition_3_5_8_d K F) (hne : (equation_3_5_1 K).Nonempty)
    (hcl : ∀ i, IsClosed (K i)) (hc : ∀ i, Convex ℝ (K i))
    (hF : ContinuousOn F (equation_3_5_1 K)) :
    ∃! x, IsVariationalInequalitySolution F 0 0 (equation_3_5_1 K) x :=
  h.existsUnique_solution hne hcl hc hF

/-- **Theorem 3.5.11** of [facchinei2003finite]. For a continuous P₀ field on a
closed convex product, the three conditions in Proposition 3.5.1 are equivalent.
For a reference solution, the strict radial sublevel contains just the reference
solution itself. -/
theorem theorem_3_5_11 {K : ∀ i, Set (Blocks i)} {F : Profile → Profile}
    (h : definition_3_5_8_a K F) (hcl : ∀ i, IsClosed (K i)) (hc : ∀ i, Convex ℝ (K i))
    (hF : ContinuousOn F (equation_3_5_1 K)) :
    let a := ∃ u ∈ equation_3_5_1 K, Bornology.IsBounded (ProductVI.strictRadialSublevel K F u)
    let b := ∃ Ω : Set Profile, IsOpen Ω ∧ Bornology.IsBounded Ω ∧
      ∃ u ∈ equation_3_5_1 K ∩ Ω, ∀ x ∈ equation_3_5_1 K, x ∈ frontier Ω →
        ∃ i, x i ≠ u i ∧ 0 ≤ inner ℝ (F x i) (x i - u i)
    let c := ∃ x, IsVariationalInequalitySolution F 0 0 (equation_3_5_1 K) x
    (a ↔ b) ∧ (a ↔ c) := by
  dsimp only
  obtain ⟨hab, hbc⟩ := proposition_3_5_1 hcl hc hF
  have hca : (∃ x, IsVariationalInequalitySolution F 0 0 (equation_3_5_1 K) x) →
      ∃ u ∈ equation_3_5_1 K, Bornology.IsBounded (ProductVI.strictRadialSublevel K F u) := by
    rintro ⟨u, hu⟩
    refine ⟨u, (isVariationalInequalitySolution_zero_zero_iff.mp hu).1, ?_⟩
    rw [h.strictRadialSublevel_eq_singleton_of_solution hu]
    exact Bornology.isBounded_singleton
  exact ⟨⟨hab, fun hb => hca (hbc hb)⟩, ⟨fun ha => hbc (hab ha), hca⟩⟩

end FacchineiPang.Chapter03
