/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Optimization.Constrained.ConstraintQualification
import NumlibSurface.Texts.FacchineiPang.Chapter01.Section03.KKT

/-!
# Constraint qualifications

Section 3.2 of [facchinei2003finite] defines several qualifications for a set specified
by equality and inequality constraints. The Mangasarian–Fromovitz conditions concern
independence and strict descent for different groups of constraint gradients.
-/

open Set Constrained
open FacchineiPang.Chapter01

namespace FacchineiPang.Chapter03

variable {n p m : ℕ}

local notation "Rⁿ" => EuclideanSpace ℝ (Fin n)

/-- The Mangasarian–Fromovitz constraint qualification in §3.2 of [facchinei2003finite]. -/
abbrev SatisfiesMFCQ (h : Fin p → Rⁿ → ℝ) (g : Fin m → Rⁿ → ℝ) (x : Rⁿ) : Prop :=
  IsMFCQPoint h g x

/-- The strict Mangasarian–Fromovitz constraint qualification in §3.2 of
[facchinei2003finite], at a feasible vector and a complementary inequality multiplier. -/
abbrev SatisfiesSMFCQ (h : Fin p → Rⁿ → ℝ) (g : Fin m → Rⁿ → ℝ) (x : Rⁿ)
    (lam : Fin m → ℝ) : Prop :=
  IsSMFCQPoint h g x lam

/-- The linear independence constraint qualification in §3.2 of [facchinei2003finite]. -/
abbrev SatisfiesLICQ (h : Fin p → Rⁿ → ℝ) (g : Fin m → Rⁿ → ℝ) (x : Rⁿ) : Prop :=
  IsLICQPoint h g x

/-- **Proposition 3.2.1(a)** of [facchinei2003finite]. The strict Mangasarian–Fromovitz
qualification implies Mangasarian–Fromovitz at the same point. -/
theorem proposition_3_2_1_a {h : Fin p → Rⁿ → ℝ} {g : Fin m → Rⁿ → ℝ}
    {x : Rⁿ} {lam : Fin m → ℝ} (hq : SatisfiesSMFCQ h g x lam) :
    SatisfiesMFCQ h g x :=
  hq.isMFCQPoint

/-- **Proposition 3.2.1(c)** of [facchinei2003finite]. At a KKT multiplier, strict
Mangasarian–Fromovitz is equivalent to uniqueness of the multiplier pair. -/
theorem proposition_3_2_1_c {h : Fin p → Rⁿ → ℝ} {g : Fin m → Rⁿ → ℝ}
    {F : Rⁿ → Rⁿ} {x : Rⁿ} {μ : Fin p → ℝ} {lam : Fin m → ℝ}
    (hk : (μ, lam) ∈ viKKTMultiplierSet h g F x) :
    SatisfiesSMFCQ h g x lam ↔ viKKTMultiplierSet h g F x = {(μ, lam)} :=
  isSMFCQPoint_iff_kktMultiplierSet_eq_singleton hk

/-- **Proposition 3.2.7** of [facchinei2003finite]. For a nonempty feasible set with affine
equalities and smooth convex inequalities, MFCQ at one feasible point is equivalent to
MFCQ at every feasible point. Nonempty feasibility is needed for the reverse implication. -/
theorem proposition_3_2_7 {a : Fin p → Rⁿ →ᵃ[ℝ] ℝ} {g : Fin m → Rⁿ → ℝ}
    (hK : (equation_1_3_4 (fun i => a i) g).Nonempty)
    (hc : ∀ j, ConvexOn ℝ univ (g j)) (hg : ∀ j, ContDiff ℝ 1 (g j)) :
    (∃ x ∈ equation_1_3_4 (fun i => a i) g, SatisfiesMFCQ (fun i => a i) g x) ↔
      ∀ x ∈ equation_1_3_4 (fun i => a i) g, SatisfiesMFCQ (fun i => a i) g x := by
  have hd (i : Fin m) := (hg i).differentiable one_ne_zero
  refine ⟨?_, fun h => let ⟨x, hx⟩ := hK; ⟨x, hx, h x hx⟩⟩
  rintro ⟨y, hy, hq⟩ x hx
  exact (isMFCQPoint_affine_iff hx hc hd).mpr ((isMFCQPoint_affine_iff hy hc hd).mp hq)

/-- The inequality-only clause of **Proposition 3.2.7** of [facchinei2003finite].
An MFCQ point exists exactly when a strict Slater point exists. -/
theorem proposition_3_2_7_no_equalities (g : Fin m → Rⁿ → ℝ)
    (hc : ∀ j, ConvexOn ℝ univ (g j)) (hg : ∀ j, ContDiff ℝ 1 (g j)) :
    (∃ x : Rⁿ, SatisfiesMFCQ (fun i : Fin 0 => Fin.elim0 i) g x) ↔
      ∃ z : Rⁿ, ∀ j, g j z < 0 := by
  let a : Fin 0 → Rⁿ →ᵃ[ℝ] ℝ := fun i => Fin.elim0 i
  have ha : (fun i : Fin 0 => (a i : Rⁿ → ℝ)) = fun i => Fin.elim0 i :=
    funext fun i => Fin.elim0 i
  rw [← ha]
  have hd (i : Fin m) := (hg i).differentiable one_ne_zero
  constructor
  · rintro ⟨x, hq⟩
    have hx : x ∈ feasible (fun i => a i) g := hq.1
    obtain ⟨_, z, _, hz⟩ := (isMFCQPoint_affine_iff hx hc hd).mp hq
    exact ⟨z, hz⟩
  · rintro ⟨z, hz⟩
    have hz' : z ∈ feasible (fun i => a i) g := ⟨fun i => Fin.elim0 i, fun j => (hz j).le⟩
    exact ⟨z, (isMFCQPoint_affine_iff hz' hc hd).mpr
      ⟨linearIndependent_empty_type, z, fun i => Fin.elim0 i, hz⟩⟩

end FacchineiPang.Chapter03
