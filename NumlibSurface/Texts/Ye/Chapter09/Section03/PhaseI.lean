/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.LinearAlgebra.Matrix.Notation
import NumlibSurface.Texts.Ye.Chapter09.Section02
import NumlibSurface.Texts.Ye.Chapter09.Section03.ProjectedStep

/-!
# Ye, Section 9.3.3: Maximal feasibility in GLCP Phase I

A strictly complementary pair for the zero-objective linear program
identifies exactly the coordinates forced to vanish.

## Deviations from the source

* **§9.3.3, removal of Assumption 9.6** (correction). The printed reduction can leave an unbounded
  third block, so the printed proof does not establish the claim; no counterexample to the
  conclusion is known. See `Ye.glcpPhaseI_promotion_unbounded`.
-/

open Matrix

namespace Ye

variable {m n d : Type*} [Fintype n] [Fintype d]

/-- **§9.3.3** of [ye1997interior]. Phase I tests the joint affine
constraints and nonnegativity in the packed primal coordinates. -/
def glcpPhaseIProgram (A B : Matrix m n ℝ) (C : Matrix m d ℝ) (q : m → ℝ) :
    LinearProgram m (n ⊕ n ⊕ d) :=
  ⟨glcpPotentialConstraint A B C, q, 0⟩

/-- **§9.3.3** of [ye1997interior]. Packing coordinates identifies GLCP
feasibility with primal feasibility of the Phase I linear program. -/
theorem glcpPhaseIProgram_feasible_iff {A B : Matrix m n ℝ} {C : Matrix m d ℝ}
    {q : m → ℝ} {p : GlcpPotentialPoint n d} :
    glcpPotentialCoordinates p ∈ (glcpPhaseIProgram A B C q).primalFeasible ↔
      p ∈ glcpFeasible A B C q := by
  have ha : glcpPotentialConstraint A B C *ᵥ glcpPotentialCoordinates p =
      A *ᵥ p.1 + B *ᵥ p.2.1 + C *ᵥ p.2.2 := by
    ext i
    simp [glcpPotentialConstraint, glcpPotentialCoordinates, fromCols, mulVec, dotProduct,
      Fintype.sum_sum_type, add_assoc]
  have hn : 0 ≤ glcpPotentialCoordinates p ↔ 0 ≤ p.1 ∧ 0 ≤ p.2.1 ∧ 0 ≤ p.2.2 := by
    constructor
    · intro h
      exact ⟨fun i ↦ h (Sum.inl i), fun i ↦ h (Sum.inr (Sum.inl i)),
        fun i ↦ h (Sum.inr (Sum.inr i))⟩
    · rintro ⟨hx, hs, hz⟩ (i | (i | i))
      · exact hx i
      · exact hs i
      · exact hz i
  change (glcpPotentialConstraint A B C *ᵥ glcpPotentialCoordinates p = q ∧ _) ↔ _
  rw [ha, hn]
  rfl

private def unpackPhaseICoordinates (u : n ⊕ n ⊕ d → ℝ) : GlcpPotentialPoint n d :=
  (fun i ↦ u (Sum.inl i), fun i ↦ u (Sum.inr (Sum.inl i)), fun i ↦ u (Sum.inr (Sum.inr i)))

omit [Fintype n] [Fintype d] in
private theorem pack_unpackPhaseICoordinates (u : n ⊕ n ⊕ d → ℝ) :
    glcpPotentialCoordinates (unpackPhaseICoordinates u) = u := by
  funext i
  rcases i with i | (i | i) <;> rfl

/-- **§9.3.3** of [ye1997interior]. A single maximal feasible point
identifies every coordinate forced to be zero throughout the feasible set. -/
theorem glcpPhaseI_exists_maximal_support [Finite m] {A B : Matrix m n ℝ} {C : Matrix m d ℝ}
    {q : m → ℝ} (hne : (glcpFeasible A B C q).Nonempty) :
    ∃ p ∈ glcpFeasible A B C q, ∀ i, glcpPotentialCoordinates p i = 0 ↔
      ∀ v ∈ glcpFeasible A B C q, glcpPotentialCoordinates v i = 0 := by
  let := Fintype.ofFinite m
  let P := glcpPhaseIProgram A B C q
  obtain ⟨p₀, hp₀⟩ := hne
  have hP : P.primalFeasible.Nonempty := ⟨_, glcpPhaseIProgram_feasible_iff.mpr hp₀⟩
  have hD : P.dualFeasible.Nonempty := ⟨(0, 0), by
    simp [P, glcpPhaseIProgram, LinearProgram.dualFeasible]⟩
  obtain ⟨u, ys, hu⟩ := (P.strict_complementarity_theorem_1_14 hP hD).1
  let p := unpackPhaseICoordinates u
  have hpu : glcpPotentialCoordinates p = u := pack_unpackPhaseICoordinates u
  have hp : p ∈ glcpFeasible A B C q := glcpPhaseIProgram_feasible_iff.mp (hpu.symm ▸ hu.1)
  refine ⟨p, hp, fun i ↦ ⟨?_, fun h ↦ h p hp⟩⟩
  intro hi v hv
  have hizi : u i = 0 := by simpa only [hpu] using hi
  have hsi : 0 < ys.2 i := by simpa only [hizi, zero_add] using hu.2.2.2 i
  let w := glcpPotentialCoordinates v
  have hw : w ∈ P.primalFeasible := glcpPhaseIProgram_feasible_iff.mpr hv
  have heu := (P.objective_eq_iff_complementary hu.1 hu.2.1).mpr hu.2.2.1
  have hew : P.primalObjective w = P.primalObjective u := by
    simp [P, glcpPhaseIProgram, LinearProgram.primalObjective]
  have hprod := (P.objective_eq_iff_complementary hw hu.2.1).mp (hew.trans heu) i
  exact (mul_eq_zero.mp hprod).resolve_right hsi.ne'

/-- **§9.3.3** of [ye1997interior]. Retain the columns of the Phase I
system belonging to the selected coordinate support. -/
def glcpPhaseIRestrictedProgram (A B : Matrix m n ℝ) (C : Matrix m d ℝ) (q : m → ℝ)
    (J : Finset (n ⊕ n ⊕ d)) : LinearProgram m J :=
  ⟨(glcpPotentialConstraint A B C).submatrix id Subtype.val, q, 0⟩

/-- **§9.3.3** of [ye1997interior]. Recover the full Phase I coordinate
vector by placing zeros in the deleted coordinates. -/
noncomputable def glcpPhaseIZeroExtend (J : Finset (n ⊕ n ⊕ d)) (v : J → ℝ) :
    n ⊕ n ⊕ d → ℝ := by
  classical
  exact fun i ↦ if h : i ∈ J then v ⟨i, h⟩ else 0

/-- **§9.3.3** of [ye1997interior]. The column-restricted system has
exactly the feasible vectors whose zero extensions solve Phase I. -/
theorem glcpPhaseIRestrictedProgram_feasible_iff
    (A B : Matrix m n ℝ) (C : Matrix m d ℝ) (q : m → ℝ)
    (J : Finset (n ⊕ n ⊕ d)) (v : J → ℝ) :
    v ∈ (glcpPhaseIRestrictedProgram A B C q J).primalFeasible ↔
      glcpPhaseIZeroExtend J v ∈ (glcpPhaseIProgram A B C q).primalFeasible := by
  classical
  let E := glcpPotentialConstraint A B C
  let z := glcpPhaseIZeroExtend J v
  have he : E *ᵥ z = E.submatrix id Subtype.val *ᵥ v := by
    ext i
    change (∑ j, E i j * z j) = ∑ j : J, E i j * v j
    calc
      _ = ∑ j ∈ J, E i j * z j :=
        (Finset.sum_subset (Finset.subset_univ J) (fun j _ hj ↦ by
          simp [z, glcpPhaseIZeroExtend, hj])).symm
      _ = ∑ j : J, E i j * v j := by
        rw [Finset.sum_subtype (p := fun j ↦ j ∈ J) J (fun _ ↦ Iff.rfl)]
        exact Finset.sum_congr rfl fun j _ ↦ by simp [z, glcpPhaseIZeroExtend, j.property]
  have hn : 0 ≤ z ↔ 0 ≤ v := by
    constructor
    · intro h j
      simpa [z, glcpPhaseIZeroExtend, j.property] using h j.val
    · intro h i
      by_cases hi : i ∈ J
      · simpa [z, glcpPhaseIZeroExtend, hi] using h ⟨i, hi⟩
      · simp [z, glcpPhaseIZeroExtend, hi]
  change (E.submatrix id Subtype.val *ᵥ v = q ∧ 0 ≤ v) ↔ (E *ᵥ z = q ∧ 0 ≤ z)
  rw [he, hn]

/-- **§9.3.3** of [ye1997interior]. Deleting the forced zeros leaves a
strictly feasible system. Its feasible set lifts exactly to the full
system by inserting those zeros. -/
theorem glcpPhaseI_exists_strict_restriction [Finite m]
    {A B : Matrix m n ℝ} {C : Matrix m d ℝ} {q : m → ℝ}
    (hne : (glcpFeasible A B C q).Nonempty) :
    ∃ J : Finset (n ⊕ n ⊕ d), (glcpPhaseIRestrictedProgram A B C q J).primalInterior.Nonempty ∧
      ∀ u ∈ (glcpPhaseIProgram A B C q).primalFeasible,
        ∃ v ∈ (glcpPhaseIRestrictedProgram A B C q J).primalFeasible,
          glcpPhaseIZeroExtend J v = u := by
  classical
  obtain ⟨p, hp, hs⟩ := glcpPhaseI_exists_maximal_support hne
  let pvec := glcpPotentialCoordinates p
  let J := Finset.univ.filter fun i ↦ 0 < pvec i
  have hpvec := glcpPhaseIProgram_feasible_iff.mpr hp
  have hlift (u : n ⊕ n ⊕ d → ℝ) (hu : u ∈ (glcpPhaseIProgram A B C q).primalFeasible) :
      glcpPhaseIZeroExtend J (fun i ↦ u i.val) = u := by
    let v := unpackPhaseICoordinates u
    have hvu : glcpPotentialCoordinates v = u := pack_unpackPhaseICoordinates u
    have hv := glcpPhaseIProgram_feasible_iff.mp (hvu.symm ▸ hu)
    funext i
    by_cases hi : i ∈ J
    · simp [glcpPhaseIZeroExtend, hi]
    · have hi' : ¬ 0 < pvec i := by simpa [J] using hi
      have hpi : pvec i = 0 := le_antisymm (not_lt.mp hi') (hpvec.2 i)
      have hui : u i = 0 := hvu ▸ (hs i).1 hpi v hv
      simp [glcpPhaseIZeroExtend, hi, hui]
  have hfeas (u : n ⊕ n ⊕ d → ℝ) (hu : u ∈ (glcpPhaseIProgram A B C q).primalFeasible) :
      (fun i : J ↦ u i.val) ∈ (glcpPhaseIRestrictedProgram A B C q J).primalFeasible :=
    (glcpPhaseIRestrictedProgram_feasible_iff A B C q J _).mpr ((hlift u hu).symm ▸ hu)
  refine ⟨J, ?_, fun u hu ↦ ⟨fun i ↦ u i.val, hfeas u hu, hlift u hu⟩⟩
  refine ⟨fun i : J ↦ pvec i.val, (LinearProgram.mem_primalInterior _).mpr
    ⟨(hfeas pvec hpvec).1, fun i ↦ ?_⟩⟩
  exact (Finset.mem_filter.mp i.property).2

omit [Fintype d] in
/-- **§9.3.3** of [ye1997interior]. After forced-zero deletion, only
coordinates with both complementary partners retained contribute to
the objective. An unpaired coordinate can be placed in the third block. -/
theorem glcpObjective_eq_sum_of_retained_pairs [DecidableEq n] [DecidableEq d]
    {J : Finset (n ⊕ n ⊕ d)} {v : J → ℝ} {p : GlcpPotentialPoint n d}
    (hp : glcpPotentialCoordinates p = glcpPhaseIZeroExtend J v) :
    glcpObjective p =
      ∑ i ∈ Finset.univ.filter (fun i : n ↦ Sum.inl i ∈ J ∧ Sum.inr (Sum.inl i) ∈ J),
        p.1 i * p.2.1 i := by
  classical
  unfold glcpObjective dotProduct
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro i _ hi
  have hnot : ¬ (Sum.inl i ∈ J ∧ Sum.inr (Sum.inl i) ∈ J) := by simpa using hi
  by_cases hx : Sum.inl i ∈ J
  · have hs : Sum.inr (Sum.inl i) ∉ J := fun hs ↦ hnot ⟨hx, hs⟩
    have hsi : p.2.1 i = 0 := by
      simpa [glcpPotentialCoordinates, glcpPhaseIZeroExtend, hs] using
        congrFun hp (Sum.inr (Sum.inl i))
    rw [hsi, mul_zero]
  · have hxi : p.1 i = 0 := by
      simpa [glcpPotentialCoordinates, glcpPhaseIZeroExtend, hx] using
        congrFun hp (Sum.inl i)
    rw [hxi, zero_mul]

/-- **§9.3.3** of [ye1997interior]. For the zero row-sufficient matrix with shift $(0,1)$, moving
the partner of the first slack to the third block produces a strictly feasible reduced system with
an unbounded third block.

**Correction.** The source removes Assumption 9.6 by a Phase I reduction that moves the partner of a
variable that vanishes on the feasible set into the third block, and concludes that Theorems 9.23
and 9.24 hold without the assumption. This example shows that the moved block can be unbounded, so
the printed argument does not establish Assumption 9.6 for the reduced system. No counterexample to
the conclusion is known; the library bounds the additional block by a dominating sum cap instead,
see `Ye.glcpSumCap_exists_dominating` and `Ye.glcpPhaseI_capped_run`. -/
theorem glcpPhaseI_promotion_unbounded :
    IsRowSufficient (0 : Matrix (Fin 2) (Fin 2) ℝ) ∧
      (∀ x s, LinearComplementarityFeasible (0 : Matrix (Fin 2) (Fin 2) ℝ) ![0, 1] x s →
        s 0 = 0 ∧ s 1 = 1) ∧
      ∀ R : ℝ, ∃ p : GlcpPotentialPoint Unit Unit,
        glcpInteriorStart (0 : Matrix Unit Unit ℝ) (-1) 0 (-1) p ∧
        LinearComplementarityFeasible (0 : Matrix (Fin 2) (Fin 2) ℝ) ![0, 1]
          ![p.2.2 (), p.1 ()] ![0, p.2.1 ()] ∧ R < p.2.2 () := by
  refine ⟨?_, ?_, fun R ↦ ?_⟩
  · intro ξ _ i
    simp
  · intro x s hs
    have he : s = ![0, 1] := by simpa using hs.1
    simp [he]
  · let r := max 1 (R + 1)
    have hr : 0 < r := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hR : R < r := (lt_add_of_pos_right R zero_lt_one).trans_le (le_max_right _ _)
    refine ⟨(1, 1, fun _ ↦ r), ?_, ?_, hR⟩
    · have hn : (0 : Unit → ℝ) ≤ (fun _ ↦ r) := fun _ ↦ hr.le
      simp [glcpInteriorStart, hr, hn, neg_mulVec, one_mulVec]
    · refine ⟨by simp, ?_, ?_⟩
      · intro i
        fin_cases i <;> simp [hr.le]
      · intro i
        fin_cases i <;> simp

end Ye
