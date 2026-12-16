/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter01.Section03

/-!
# Ye, Section 10.7: Exercise 10.3, stability of optimal bases under data perturbations

This module proves Exercise 10.3 of [ye1997interior]. For each basis, the right-hand sides and
objectives for which it is optimal form a closed polyhedral set. Hence a neighborhood of the data
$(b, c)$ excludes every basis that is not optimal for $(b, c)$, and every optimal basis of a nearby
LP is optimal for the original.

## Main results

* Exercise 10.3, `Ye.optimalBasis_stable_nearby`: a radius $\zeta > 0$ such that optimal bases of
  data within $\zeta$ are optimal for the original data.

## Deviations from the source

* **Exercise 10.3** (generalization). The radius is uniform over all bases of $A$. See
  `Ye.optimalBasis_stable_nearby`.
-/

namespace Ye

open Matrix Set ConvexAnalysis

variable {m n : Type*} [Fintype m] [Fintype n]

/-- A basis is optimal when it has feasible primal and dual basic
solutions. The dual slacks of its basic indices vanish. -/
def LinearProgram.IsOptimalBasis (P : LinearProgram m n) (B : Set n) : Prop :=
  ∃ x, P.IsOptimalBasic B x

/-- Right-hand-side and cost pairs for which the fixed column set gives an
optimal basis of the LP with matrix $A$. -/
def optimalBasisData (A : Matrix m n ℝ) (B : Set n) : Set ((m → ℝ) × (n → ℝ)) :=
  {p | (LinearProgram.mk A p.1 p.2).IsOptimalBasis B}

omit [Fintype n] in
private theorem polyhedral_nonnegative_face [Finite n] (Z : Set n) :
    Polyhedral {x : n → ℝ | 0 ≤ x ∧ ∀ j ∈ Z, x j = 0} := by
  let _ := Fintype.ofFinite n
  let f (j : n) : (n → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj j
  have he : {x : n → ℝ | 0 ≤ x ∧ ∀ j ∈ Z, x j = 0} =
      (⋂ j : n, {x | (-f j) x ≤ 0}) ∩ (⋂ j : Z, {x | f j x ≤ 0}) := by
    ext x
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, LinearMap.neg_apply, neg_nonpos]
    change (∀ j, 0 ≤ x j) ∧ (∀ j ∈ Z, x j = 0) ↔
      (∀ j, 0 ≤ x j) ∧ (∀ j : Z, x j ≤ 0)
    constructor
    · rintro ⟨hx, hz⟩
      exact ⟨hx, fun j ↦ (hz j j.2).le⟩
    · rintro ⟨hx, hz⟩
      exact ⟨hx, fun j hj ↦ le_antisymm (hz ⟨j, hj⟩) (hx j)⟩
  rw [he]
  exact (polyhedral_iInter fun j : n ↦ polyhedral_halfSpace (-f j) 0).inter
    (polyhedral_iInter fun j : Z ↦ polyhedral_halfSpace (f j) 0)

/-- The data pairs making a particular column set optimal form a polyhedron.
The primal and dual data arise as linear images of orthant faces. -/
theorem polyhedral_optimalBasisData (A : Matrix m n ℝ) (B : Set n) :
    Polyhedral (optimalBasisData A B) := by
  let P₀ : LinearProgram m n := ⟨A, 0, 0⟩
  let P : Set (n → ℝ) := {x | 0 ≤ x ∧ ∀ j ∈ Bᶜ, x j = 0}
  let S : Set (n → ℝ) := {s | 0 ≤ s ∧ ∀ j ∈ B, s j = 0}
  let L : ((m → ℝ) × (n → ℝ)) →ₗ[ℝ] (n → ℝ) :=
    Aᵀ.mulVecLin.comp (LinearMap.fst ℝ _ _) + LinearMap.snd ℝ _ _
  by_cases hB : P₀.IsColumnBasis B
  · have he : optimalBasisData A B = (A.mulVecLin '' P) ×ˢ (L '' (univ ×ˢ S)) := by
      ext p
      rcases p with ⟨b, c⟩
      constructor
      · rintro ⟨x, ⟨_, hx, hxb⟩, ⟨y, s⟩, hys, hsb⟩
        have hxp := (LinearProgram.mem_primalFeasible (P := ⟨A, b, c⟩)).mp hx
        have hsp := (LinearProgram.mem_dualFeasible (P := ⟨A, b, c⟩)).mp hys
        exact ⟨⟨x, ⟨hxp.2, hxb⟩, hxp.1⟩,
          ⟨(y, s), ⟨mem_univ _, ⟨hsp.2, hsb⟩⟩, hsp.1⟩⟩
      · rintro ⟨⟨x, ⟨hx, hxb⟩, hAx⟩, ⟨⟨y, s⟩, ⟨_, ⟨hs, hsb⟩⟩, hL⟩⟩
        exact ⟨x, ⟨hB, ⟨hAx, hx⟩, hxb⟩, (y, s), ⟨hL, hs⟩, hsb⟩
    rw [he]
    exact ((polyhedral_nonnegative_face Bᶜ).image A.mulVecLin).prod
      ((polyhedral_univ.prod (polyhedral_nonnegative_face B)).image L)
  · have he : optimalBasisData A B = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      rintro ⟨b, c⟩ ⟨x, hx, _⟩
      exact hB hx.1
    let f : ((m → ℝ) × (n → ℝ)) →ₗ[ℝ] ℝ := 0
    have hZ : {p | f p ≤ -1} = ∅ := by
      ext p
      simp [f]
    rw [he, ← hZ]
    exact polyhedral_halfSpace _ _

/-- **Exercise 10.3** of [ye1997interior]. For an LP with data $(A, b, c)$ there is $\zeta > 0$ such
that for all $b'$, $c'$ with $\|b' - b\| < \zeta$ and $\|c' - c\| < \zeta$, every optimal basis of
the LP with data $(A, b', c')$ is an optimal basis of the original LP.

**Generalization.** The source fixes the basis $B$ before choosing $\zeta$. Here one $\zeta$ serves
all bases. -/
theorem optimalBasis_stable_nearby (P : LinearProgram m n) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (b : m → ℝ) (c : n → ℝ),
      ‖b - P.b‖ < ε → ‖c - P.c‖ < ε → ∀ B : Set n,
        (LinearProgram.mk P.A b c).IsOptimalBasis B → P.IsOptimalBasis B := by
  let bad : Set (Set n) := {B | ¬ P.IsOptimalBasis B}
  let F : Set ((m → ℝ) × (n → ℝ)) := ⋃ B ∈ bad, optimalBasisData P.A B
  have hF : IsClosed F := (Set.toFinite bad).isClosed_biUnion fun B _ ↦
    (polyhedral_optimalBasisData P.A B).isClosed
  have hnot : (P.b, P.c) ∈ Fᶜ := by
    intro h
    obtain ⟨B, hb, hB⟩ := Set.mem_iUnion₂.mp h
    exact hb hB
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hF.isOpen_compl _ hnot
  refine ⟨ε, hε, fun b c hb hc B hB ↦ ?_⟩
  by_contra hn
  have hm : ((b, c) : (m → ℝ) × (n → ℝ)) ∈ Metric.ball (P.b, P.c) ε := by
    rw [Metric.mem_ball, Prod.dist_eq, dist_eq_norm, dist_eq_norm, max_lt_iff]
    exact ⟨hb, hc⟩
  exact (hball hm) (Set.mem_iUnion₂.mpr ⟨B, hn, hB⟩)

/-- As the perturbed data converge, every optimal basis of the perturbed
program is eventually optimal for the original program. -/
theorem optimalBasis_stable_of_tendsto (P : LinearProgram m n)
    {b : ℕ → m → ℝ} {c : ℕ → n → ℝ}
    (hb : Filter.Tendsto b Filter.atTop (nhds P.b))
    (hc : Filter.Tendsto c Filter.atTop (nhds P.c)) :
    ∀ᶠ k in Filter.atTop, ∀ B : Set n,
      (LinearProgram.mk P.A (b k) (c k)).IsOptimalBasis B → P.IsOptimalBasis B := by
  obtain ⟨ε, hε, hp⟩ := optimalBasis_stable_nearby P
  have hb' := (Metric.tendsto_nhds.mp hb) ε hε
  have hc' := (Metric.tendsto_nhds.mp hc) ε hε
  filter_upwards [hb', hc'] with k hbk hck
  exact hp (b k) (c k) (by simpa only [dist_eq_norm] using hbk)
    (by simpa only [dist_eq_norm] using hck)

end Ye
