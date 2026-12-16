/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter09.Section03.PhaseI

/-!
# Ye, Section 9.3: Relative stationarity as linearized suboptimality

The approximate KKT test bounds the suboptimality of the current point
in its own linearization. LP duality recovers a multiplier from such a
bound on all feasible competitors.
-/

open Matrix

namespace Ye

variable {m n d : Type*} [Fintype m] [Fintype n] [Fintype d]

omit [Fintype m] [Fintype d] in
/-- **§9.3** of [ye1997interior]. The value at a trial point of the
linearized complementarity objective at the current triple. -/
noncomputable def glcpLinearizedObjective (p w : GlcpPotentialPoint n d) : ℝ :=
  p.2.1 ⬝ᵥ w.1 + p.1 ⬝ᵥ w.2.1

omit [Fintype m] [Fintype d] in
/-- The linearized value at the current point is twice its complementarity gap. -/
theorem glcpLinearizedObjective_self (p : GlcpPotentialPoint n d) :
    glcpLinearizedObjective p p = 2 * glcpObjective p := by
  simp only [glcpLinearizedObjective, glcpObjective, dotProduct_comm p.2.1 p.1, two_mul]

omit [Fintype m] [Fintype n] [Fintype d] in
private theorem glcpPotentialCoordinates_nonneg_iff (p : GlcpPotentialPoint n d) :
    0 ≤ glcpPotentialCoordinates p ↔ 0 ≤ p.1 ∧ 0 ≤ p.2.1 ∧ 0 ≤ p.2.2 := by
  constructor
  · intro h
    exact ⟨fun i ↦ h (Sum.inl i), fun i ↦ h (Sum.inr (Sum.inl i)),
      fun i ↦ h (Sum.inr (Sum.inr i))⟩
  · rintro ⟨hx, hs, hz⟩ (i | (i | i))
    · exact hx i
    · exact hs i
    · exact hz i

/-- **§9.3** of [ye1997interior]. A feasible positive-gap point has a
relative KKT certificate exactly when its linearized objective is at
most $\epsilon\Delta$ above the value of every feasible competitor. -/
theorem exists_isApproxGlcpKKTPoint_iff_linearized
    {A B : Matrix m n ℝ} {C : Matrix m d ℝ} {q : m → ℝ} {p : GlcpPotentialPoint n d} {ε : ℝ}
    (hp : p ∈ glcpFeasible A B C q) (hΔ : 0 < glcpObjective p) :
    (∃ π, IsApproxGlcpKKTPoint A B C q p π ε) ↔
      ∀ w ∈ glcpFeasible A B C q, glcpLinearizedObjective p p - ε * glcpObjective p ≤
        glcpLinearizedObjective p w := by
  let P : LinearProgram m (n ⊕ n ⊕ d) :=
    { glcpPhaseIProgram A B C q with c := glcpPotentialCoordinates (p.2.1, p.1, 0) }
  have hfeas (w : GlcpPotentialPoint n d) :
      glcpPotentialCoordinates w ∈ P.primalFeasible ↔ w ∈ glcpFeasible A B C q :=
    glcpPhaseIProgram_feasible_iff
  have hobj (w : GlcpPotentialPoint n d) :
      P.primalObjective (glcpPotentialCoordinates w) = glcpLinearizedObjective p w := by
    simp [P, LinearProgram.primalObjective, glcpLinearizedObjective, glcpPotentialCoordinates,
      dotProduct, Fintype.sum_sum_type]
  have hsl (π : m → ℝ) :
      glcpPotentialCoordinates (glcpLinearizedDualSlacks A B C p.1 p.2.1 π) =
        P.c - P.Aᵀ *ᵥ π := by
    funext i
    rcases i with i | (i | i) <;>
      simp [P, glcpPhaseIProgram, glcpPotentialConstraint, glcpPotentialCoordinates,
        glcpLinearizedDualSlacks, fromCols, Matrix.mulVec, Function.swap]
  constructor
  · rintro ⟨π, hπ⟩ w hw
    let s := glcpLinearizedDualSlacks A B C p.1 p.2.1 π
    have hd : (π, glcpPotentialCoordinates s) ∈ P.dualFeasible := by
      refine ⟨?_, (glcpPotentialCoordinates_nonneg_iff s).mpr ⟨hπ.2.1, hπ.2.2.1, hπ.2.2.2.1⟩⟩
      change P.Aᵀ *ᵥ π + glcpPotentialCoordinates s = P.c
      rw [hsl π, add_sub_cancel]
    have hweak := LinearProgram.weak_duality_theorem_1_11 ((hfeas w).mpr hw) hd
    change q ⬝ᵥ π ≤ P.primalObjective (glcpPotentialCoordinates w) at hweak
    rw [hobj] at hweak
    have hgap := (div_le_iff₀ hΔ).mp hπ.2.2.2.2.2
    rw [glcpLinearizedObjective_self]
    rw [glcpLinearizedGap_eq hp] at hgap
    linarith only [hgap, hweak]
  · intro h
    have hP : P.primalFeasible.Nonempty := ⟨_, (hfeas p).mpr hp⟩
    have hc : 0 ≤ P.c := (glcpPotentialCoordinates_nonneg_iff _).mpr
      ⟨hp.2.2.1, hp.2.1, le_rfl⟩
    have hd : P.dualFeasible.Nonempty := ⟨(0, P.c), ⟨by simp, hc⟩⟩
    obtain ⟨u, hu, ys, hys, he⟩ := P.lp_duality_theorem_1_13 hP hd
    let w : GlcpPotentialPoint n d := (fun i ↦ u (Sum.inl i),
      fun i ↦ u (Sum.inr (Sum.inl i)), fun i ↦ u (Sum.inr (Sum.inr i)))
    have hwu : glcpPotentialCoordinates w = u := by
      funext i
      rcases i with i | (i | i) <;> rfl
    have hw : w ∈ glcpFeasible A B C q := (hfeas w).mp (hwu.symm ▸ hu.1)
    have hdualeq :
        glcpPotentialCoordinates (glcpLinearizedDualSlacks A B C p.1 p.2.1 ys.1) = ys.2 := by
      have hd' : P.Aᵀ *ᵥ ys.1 + ys.2 = P.c := hys.1.1
      rw [hsl, ← hd', add_sub_cancel_left]
    have hs := (glcpPotentialCoordinates_nonneg_iff _).mp (hdualeq.symm ▸ hys.1.2)
    have hob : glcpLinearizedObjective p w = q ⬝ᵥ ys.1 := by
      rw [← hobj, hwu]
      exact he
    refine ⟨ys.1, hp, hs.1, hs.2.1, hs.2.2, hΔ, (div_le_iff₀ hΔ).2 ?_⟩
    have hh := h w hw
    rw [glcpLinearizedGap_eq hp]
    rw [hob, glcpLinearizedObjective_self] at hh
    linarith only [hh]

end Ye
