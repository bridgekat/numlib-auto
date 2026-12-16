/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Convex.Polyhedral.NonnegativeCore
import NumlibSurface.Texts.Ye.Chapter09.Section03.ApproximateLinearization
import NumlibSurface.Texts.Ye.Chapter09.Section03.SumCap
import NumlibSurface.Texts.Ye.Chapter09.Section03.Run

/-!
# Ye, Section 9.3.3: A cap that preserves the linearized objectives

The cap is chosen above a compact set of dominated feasible points.
Therefore the linearized objective bound on the cap also holds
throughout the original feasible set.

This is a real feasibility and certificate recovery result. The cap
is obtained existentially from polyhedral geometry.
-/

open Matrix

namespace Ye

variable {m n d : Type*} [Fintype n] [Fintype d]

/-- A cap is dominating if every feasible point dominates a feasible
competitor with coordinate sum strictly below the cap. -/
def glcpSumCapDominates (A B : Matrix m n ℝ) (C : Matrix m d ℝ) (q : m → ℝ) (R : ℝ) : Prop :=
  ∀ p ∈ glcpFeasible A B C q, ∃ u ∈ glcpFeasible A B C q,
    glcpPotentialCoordinates u ≤ glcpPotentialCoordinates p ∧ glcpSumCapTotal u < R

private theorem glcpSumCapTotal_eq_packed (p : GlcpPotentialPoint n d) :
    glcpSumCapTotal p = ∑ j, glcpPotentialCoordinates p j := by
  simp [glcpSumCapTotal, glcpPotentialCoordinates, Fintype.sum_sum_type, add_assoc]

/-- **§9.3.3** of [ye1997interior]. For a feasible point $p_0$ there is a cap $R > 0$ above the
coordinate sum of $p_0$ such that every feasible point dominates a feasible point with coordinate
sum below $R$. -/
theorem glcpSumCap_exists_dominating [Finite m]
    {A B : Matrix m n ℝ} {C : Matrix m d ℝ} {q : m → ℝ} {p₀ : GlcpPotentialPoint n d}
    (hp₀ : p₀ ∈ glcpFeasible A B C q) :
    ∃ R > 0, glcpSumCapTotal p₀ < R ∧ glcpSumCapDominates A B C q R := by
  let P := glcpPhaseIProgram A B C q
  let f := fun v : n ⊕ n ⊕ d → ℝ ↦ ∑ j, v j
  have hpack : glcpPotentialCoordinates p₀ ∈ P.primalFeasible :=
    glcpPhaseIProgram_feasible_iff.mpr hp₀
  obtain ⟨H, hH, hc, hdom⟩ :=
    P.polyhedral_primalFeasible.exists_compact_dominating_subset_nonnegative
      ⟨_, hpack⟩ (fun _ hv ↦ hv.2)
  have hf : Continuous f := continuous_finsetSum Finset.univ fun j _ ↦ continuous_apply j
  obtain ⟨w, hw, hwmax⟩ := hc.exists_isMaxOn ((hdom _ hpack).imp fun _ hu ↦ hu.1) hf.continuousOn
  let R := max (max (f w) (glcpSumCapTotal p₀)) 0 + 1
  have hR (v : ℝ) (hv : v ≤ max (f w) (glcpSumCapTotal p₀)) : v < R :=
    (hv.trans (le_max_left _ _)).trans_lt (lt_add_of_pos_right _ zero_lt_one)
  refine ⟨R, (le_max_right _ _).trans_lt (lt_add_of_pos_right _ zero_lt_one),
    hR _ (le_max_right _ _), ?_⟩
  intro p hp
  obtain ⟨u, hu, hu_le⟩ := hdom _ (glcpPhaseIProgram_feasible_iff.mpr hp)
  let z : GlcpPotentialPoint n d := (fun i ↦ u (Sum.inl i),
    fun i ↦ u (Sum.inr (Sum.inl i)), fun i ↦ u (Sum.inr (Sum.inr i)))
  have hzu : glcpPotentialCoordinates z = u := by
    funext i
    rcases i with i | (i | i) <;> rfl
  have hz : z ∈ glcpFeasible A B C q :=
    glcpPhaseIProgram_feasible_iff.mp (hzu.symm ▸ hH hu)
  refine ⟨z, hz, hzu.symm ▸ hu_le, ?_⟩
  rw [glcpSumCapTotal_eq_packed, hzu]
  exact hR (f u) ((hwmax hu).trans (le_max_left _ _))

/-- Any original feasible point satisfying the sum cap extends to a
feasible point of the augmented problem. -/
theorem glcpSumCapLift_feasible {A B : Matrix m n ℝ} {C : Matrix m d ℝ}
    {q : m → ℝ} {R : ℝ} {p : GlcpPotentialPoint n d}
    (hp : p ∈ glcpFeasible A B C q) (hR : glcpSumCapTotal p ≤ R) :
    glcpSumCapLift R p ∈ glcpFeasible (glcpSumCapBlock A) (glcpSumCapBlock B)
      (glcpSumCapFreeBlock C) (glcpSumCapRhs q R) := by
  apply (glcpSumCap_feasible_iff A B C q R _).mpr
  have he : glcpSumCapDrop (glcpSumCapLift R p) = p := by
    rcases p with ⟨x, s, z⟩
    rfl
  rw [he]
  change _ ∧ 0 ≤ R - glcpSumCapTotal p ∧ glcpSumCapTotal p + (R - glcpSumCapTotal p) = R
  exact ⟨hp, sub_nonneg.mpr hR, by ring⟩

variable [Fintype m]

/-- **§9.3.3** of [ye1997interior], certificate recovery. The original
problem has a relative KKT certificate at the projected point after
solving its own linearized dual. -/
theorem glcpSumCap_drop_approxKKT {A B : Matrix m n ℝ} {C : Matrix m d ℝ}
    {q : m → ℝ} {R ε : ℝ} {p : GlcpPotentialPoint n (d ⊕ Unit)} {y : m ⊕ Unit → ℝ}
    (hdom : glcpSumCapDominates A B C q R)
    (hp : IsApproxGlcpKKTPoint (glcpSumCapBlock A) (glcpSumCapBlock B)
      (glcpSumCapFreeBlock C) (glcpSumCapRhs q R) p y ε) :
    ∃ π, IsApproxGlcpKKTPoint A B C q (glcpSumCapDrop p) π ε := by
  let A' := glcpSumCapBlock A
  let B' := glcpSumCapBlock B
  let C' := glcpSumCapFreeBlock C
  let q' := glcpSumCapRhs q R
  let z := glcpSumCapDrop p
  have hz : z ∈ glcpFeasible A B C q := (glcpSumCap_feasible_iff A B C q R p).mp hp.1 |>.1
  have hΔ : 0 < glcpObjective p := hp.2.2.2.2.1
  have hlin := (exists_isApproxGlcpKKTPoint_iff_linearized
    (A := A') (B := B') (C := C') (q := q') hp.1 hΔ).1 ⟨y, hp⟩
  apply (exists_isApproxGlcpKKTPoint_iff_linearized hz (show 0 < glcpObjective z from hΔ)).2
  intro w hw
  obtain ⟨u, hu, hu_le, hcap⟩ := hdom w hw
  have hcu := glcpSumCapLift_feasible hu hcap.le
  have hh : glcpLinearizedObjective z z - ε * glcpObjective z ≤ glcpLinearizedObjective z u :=
    hlin (glcpSumCapLift R u) hcu
  apply hh.trans
  unfold glcpLinearizedObjective dotProduct
  have hx (i : n) : u.1 i ≤ w.1 i := hu_le (Sum.inl i)
  have hs (i : n) : u.2.1 i ≤ w.2.1 i := hu_le (Sum.inr (Sum.inl i))
  exact add_le_add
    (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hx i) (hz.2.2.1 i))
    (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hs i) (hz.2.1 i))

/-- **§9.3.3** of [ye1997interior]. From a supplied strictly feasible
start, a dominating cap permits the actual projected run, and both
stopping certificates recover to the original problem. -/
theorem glcpSumCap_termination [Nonempty n] [DecidableEq m] [DecidableEq n] [DecidableEq d]
    {A B : Matrix m n ℝ} {C : Matrix m d ℝ} {q : m → ℝ} {p₀ : GlcpPotentialPoint n d} {ε : ℝ}
    (hp₀ : glcpInteriorStart A B C q p₀) (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    ∃ R : ℝ, 0 < R ∧ glcpSumCapTotal p₀ < R ∧ glcpSumCapDominates A B C q R ∧
      let N : ℝ := 2 * Fintype.card n + Fintype.card (d ⊕ Unit)
      let ρ := (N + Real.sqrt N) / ε - Fintype.card n
      let start := glcpSumCapLift R p₀
      let p := glcpPotentialIterate (glcpSumCapBlock A) (glcpSumCapBlock B)
        (glcpSumCapFreeBlock C) start ρ
      ∃ k ≤ glcpPotentialIterationBound start ρ R ε,
        let z := glcpSumCapDrop (p k)
        z ∈ glcpFeasible A B C q ∧ (glcpObjective z < ε ∨
          ∃ π, IsApproxGlcpKKTPoint A B C q z π ε) := by
  obtain ⟨R, hR, hcap, hdom⟩ := glcpSumCap_exists_dominating hp₀.1
  refine ⟨R, hR, hcap, hdom, ?_⟩
  let N : ℝ := 2 * Fintype.card n + Fintype.card (d ⊕ Unit)
  let ρ := (N + Real.sqrt N) / ε - Fintype.card n
  have hstart := glcpSumCapLift_interior hp₀ hcap
  have hbound := glcpSumCap_freeBlockBound A B C q R
  have hparameter : (Fintype.card n : ℝ) + ρ = (N + Real.sqrt N) / ε := by
    dsimp only [ρ]
    ring
  obtain ⟨k, hk, hp, hstop, _⟩ := theorem_9_23 hstart hbound hε hε₁ hparameter
  refine ⟨k, hk, (glcpSumCap_feasible_iff A B C q R _).mp hp.1 |>.1, ?_⟩
  rcases hstop with hgap | hcert
  · exact Or.inl hgap
  · exact Or.inr (glcpSumCap_drop_approxKKT hdom hcert.2.2.2.2)

end Ye
