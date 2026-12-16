/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter09.Section03.PhaseIFace
import NumlibSurface.Texts.Ye.Chapter09.Section03.SumCapStationarity

/-!
# Ye, Section 9.3.3: Phase I with a dominating cap and certificate recovery

The reordered Phase I face has a strictly feasible point. A dominating
sum cap makes its additional coordinates bounded. Relative stationarity
lifts through both changes by preserving the linearized value.

## Deviations from the source

* **§9.3.3, removal of Assumption 9.6** (correction). A dominating sum cap replaces the printed
  reduction, which can leave an unbounded block (`Ye.glcpPhaseI_promotion_unbounded`). See
  `Ye.glcpPhaseI_capped_run`.
-/

namespace Ye

variable {m n d : Type*} [Fintype m] [Fintype n] [Fintype d]

open Classical in
/-- **§9.3.3** of [ye1997interior]. After a maximal-support reduction,
relative stationarity lifts back to the full feasible face. -/
theorem glcpPhaseIFace_recover_approxKKT
    {A B : Matrix m n ℝ} {C : Matrix m d ℝ} {q : m → ℝ}
    {p₀ : GlcpPotentialPoint n d} {u : GlcpPotentialPoint (GlcpPhaseIPaired p₀) (GlcpPhaseIFree p₀)}
    {π : m → ℝ} {ε : ℝ} (hp₀ : p₀ ∈ glcpFeasible A B C q)
    (hmax : ∀ i, glcpPotentialCoordinates p₀ i = 0 →
      ∀ z ∈ glcpFeasible A B C q, glcpPotentialCoordinates z i = 0)
    (hu : IsApproxGlcpKKTPoint (glcpPhaseIPairedMatrix p₀ A) (glcpPhaseIPairedMatrix p₀ B)
      (glcpPhaseIFreeMatrix p₀ A B C) q u π ε) :
    ∃ π, IsApproxGlcpKKTPoint A B C q (glcpPhaseIFaceRecover p₀ u) π ε := by
  let v := glcpPhaseIFaceRecover p₀ u
  have hv : v ∈ glcpFeasible A B C q := (glcpPhaseIFace_feasible_iff p₀ A B C q u).1 hu.1
  have hΔ : 0 < glcpObjective v := glcpPhaseIFace_objective p₀ u ▸ hu.2.2.2.2.1
  have hlin := (exists_isApproxGlcpKKTPoint_iff_linearized hu.1 hu.2.2.2.2.1).1 ⟨π, hu⟩
  refine (exists_isApproxGlcpKKTPoint_iff_linearized hv hΔ).2 fun w hw ↦ ?_
  let w' := glcpPhaseIFaceRestrict p₀ w
  have hw'eq : glcpPhaseIFaceRecover p₀ w' = w := glcpPhaseIFaceRecover_restrict hp₀ hmax hw
  have hw' : w' ∈ glcpFeasible (glcpPhaseIPairedMatrix p₀ A) (glcpPhaseIPairedMatrix p₀ B)
      (glcpPhaseIFreeMatrix p₀ A B C) q :=
    (glcpPhaseIFace_feasible_iff p₀ A B C q w').2 (hw'eq.symm ▸ hw)
  change glcpLinearizedObjective (glcpPhaseIFaceRecover p₀ u) (glcpPhaseIFaceRecover p₀ u) -
    ε * glcpObjective (glcpPhaseIFaceRecover p₀ u) ≤
      glcpLinearizedObjective (glcpPhaseIFaceRecover p₀ u) w
  rw [← hw'eq, glcpPhaseIFace_linearizedObjective, glcpPhaseIFace_linearizedObjective,
    glcpPhaseIFace_objective]
  exact hlin w' hw'

open Classical in
/-- **§9.3.3** of [ye1997interior], real termination after Phase I. The maximal-support reduction
either leaves no complementary pair, or its capped projected run reaches the absolute gap or
relative KKT test for the original feasible problem.

**Correction.** The printed reduction of §9.3.3 can leave an unbounded third block
(`Ye.glcpPhaseI_promotion_unbounded`), so the printed proof does not establish that Theorem 9.23
applies after Phase I; no counterexample to that conclusion is known. The declaration adds a
dominating cap on the coordinate sum, which preserves the linearized objectives, and recovers the
stopping certificates for the original problem. -/
theorem glcpPhaseI_capped_run {A B : Matrix m n ℝ} {C : Matrix m d ℝ} {q : m → ℝ} {ε : ℝ}
    (hne : (glcpFeasible A B C q).Nonempty) (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    ∃ p₀ ∈ glcpFeasible A B C q,
      (∀ i, glcpPotentialCoordinates p₀ i = 0 →
        ∀ z ∈ glcpFeasible A B C q, glcpPotentialCoordinates z i = 0) ∧
      ((IsEmpty (GlcpPhaseIPaired p₀) ∧ GlcpSolution A B C q p₀) ∨
        let A' := glcpPhaseIPairedMatrix p₀ A
        let B' := glcpPhaseIPairedMatrix p₀ B
        let C' := glcpPhaseIFreeMatrix p₀ A B C
        let start := glcpPhaseIFaceRestrict p₀ p₀
        ∃ R : ℝ, 0 < R ∧ glcpSumCapTotal start < R ∧ glcpSumCapDominates A' B' C' q R ∧
          let N : ℝ := 2 * Fintype.card (GlcpPhaseIPaired p₀) +
            Fintype.card (GlcpPhaseIFree p₀ ⊕ Unit)
          let ρ := (N + Real.sqrt N) / ε - Fintype.card (GlcpPhaseIPaired p₀)
          let start' := glcpSumCapLift R start
          let p := glcpPotentialIterate (glcpSumCapBlock A') (glcpSumCapBlock B')
            (glcpSumCapFreeBlock C') start' ρ
          ∃ k ≤ glcpPotentialIterationBound start' ρ R ε,
            let z := glcpPhaseIFaceRecover p₀ (glcpSumCapDrop (p k))
            z ∈ glcpFeasible A B C q ∧ (glcpObjective z < ε ∨
              ∃ π, IsApproxGlcpKKTPoint A B C q z π ε)) := by
  obtain ⟨p₀, hp₀, hs⟩ := glcpPhaseI_exists_maximal_support hne
  have hmax (i : n ⊕ n ⊕ d) := (hs i).1
  refine ⟨p₀, hp₀, hmax, ?_⟩
  rcases isEmpty_or_nonempty (GlcpPhaseIPaired p₀) with he | hpair
  · let := he
    left
    refine ⟨he, hp₀, ?_⟩
    have hh := glcpPhaseIFace_objective p₀ (glcpPhaseIFaceRestrict p₀ p₀)
    rw [glcpPhaseIFaceRecover_restrict hp₀ hmax hp₀] at hh
    simpa [glcpObjective, dotProduct] using hh
  · let := hpair
    right
    have hI := glcpPhaseIFaceRestrict_interior hp₀ hmax
    obtain ⟨R, hR, hcap, hdom, k, hk, hz, hstop⟩ := glcpSumCap_termination hI hε hε₁
    refine ⟨R, hR, hcap, hdom, k, hk, (glcpPhaseIFace_feasible_iff p₀ A B C q _).1 hz, ?_⟩
    rcases hstop with hgap | ⟨π, hcert⟩
    · exact Or.inl ((glcpPhaseIFace_objective p₀ _).symm ▸ hgap)
    · exact Or.inr (glcpPhaseIFace_recover_approxKKT hp₀ hmax hcert)

end Ye
