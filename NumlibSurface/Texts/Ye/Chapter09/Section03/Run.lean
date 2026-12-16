/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter09.Section03.Descent
import NumlibSurface.Texts.Ye.Chapter09.Section03.Nonpositive

/-!
# Ye, Section 9.3.2: GLCP potential algorithm termination

The exact iteration bound uses the starting potential and the
threshold of (9.28), together with the decrement of (9.29).

## Deviations from the source

* **Theorem 9.23** (reading). The output is the printed disjunction of an absolute gap and a
  relative KKT certificate, and the count retains the initial potential. See `Ye.theorem_9_23`.
* **Theorem 9.24** (reading). "Generates a solution" is read as reaching gap below $\epsilon$; an
  exact solution exists by attainment. See `Ye.theorem_9_24` and `Ye.theorem_9_24_exists_solution`.
-/

open Matrix WithLp

namespace Ye

variable {m n d : Type*} [Fintype m] [Fintype n] [Fintype d]

/-- **§9.3.1** of [ye1997interior]. Repeated application of the actual
projected step yields the iterates tested by the two stopping criteria. -/
noncomputable def glcpPotentialIterate [DecidableEq m] [DecidableEq n] [DecidableEq d]
    (A B : Matrix m n ℝ) (C : Matrix m d ℝ) (p₀ : GlcpPotentialPoint n d) (ρ : ℝ) :
    ℕ → GlcpPotentialPoint n d
  | 0 => p₀
  | k + 1 => glcpPotentialStep A B C (glcpPotentialIterate A B C p₀ ρ k) ρ

/-- **§9.3.1** of [ye1997interior]. The projected potential algorithm stays
strictly feasible from a strictly feasible start. -/
theorem glcpPotentialIterate_interior [DecidableEq m] [DecidableEq n] [DecidableEq d]
    {A B : Matrix m n ℝ} {C : Matrix m d ℝ} {q : m → ℝ} {p₀ : GlcpPotentialPoint n d} {ρ : ℝ}
    (hp₀ : glcpInteriorStart A B C q p₀) (hν : 0 ≤ (Fintype.card n : ℝ) + ρ) (k : ℕ) :
    glcpInteriorStart A B C q (glcpPotentialIterate A B C p₀ ρ k) := by
  induction k with
  | zero => exact hp₀
  | succ k ih =>
    have hα := glcpPotentialRadius_mem_Icc A B C (glcpPotentialIterate A B C p₀ ρ k) ρ hν
    exact glcpPotentialStep_interior ih hα.1 (hα.2.trans_lt (by norm_num))

/-- **§9.3.2** of [ye1997interior]. The exact iteration budget includes the
initial potential and the strict absolute gap threshold. -/
noncomputable def glcpPotentialIterationBound (p₀ : GlcpPotentialPoint n d) (ρ R ε : ℝ) : ℕ :=
  let budget := glcpPotential ρ p₀ - ((Fintype.card n : ℝ) * Real.log (Fintype.card n : ℝ) -
    (Fintype.card d : ℝ) * Real.log R + ρ * Real.log ε)
  ⌈budget / (1 / (2 * ((Fintype.card n : ℝ) + ρ + 2)))⌉₊ + 1

/-- **§9.3.2** of [ye1997interior]. The first iterate meeting the absolute
gap or small projected norm test occurs within the potential budget. -/
theorem glcpPotentialIterate_stops [Nonempty n] [DecidableEq m] [DecidableEq n] [DecidableEq d]
    {A B : Matrix m n ℝ} {C : Matrix m d ℝ} {q : m → ℝ} {p₀ : GlcpPotentialPoint n d}
    {ρ R ε : ℝ} (hp₀ : glcpInteriorStart A B C q p₀) (hbound : glcpFreeBlockBound A B C q R)
    (hρ : 0 < ρ) (hε : 0 < ε) :
    let p := glcpPotentialIterate A B C p₀ ρ
    let small := fun k ↦ ‖(toLp 2 (glcpPotentialProjectedGradient A B C (p k) ρ) :
      EuclideanSpace ℝ (n ⊕ n ⊕ d))‖ < 1
    ∃ k ≤ glcpPotentialIterationBound p₀ ρ R ε,
      (glcpObjective (p k) < ε ∨ small k) ∧
        ∀ j < k, ε ≤ glcpObjective (p j) ∧ ¬small j := by
  let p := glcpPotentialIterate A B C p₀ ρ
  let Φ : GlcpPotentialPoint n d → ℝ := glcpPotential ρ
  let δ : ℝ := 1 / (2 * ((Fintype.card n : ℝ) + ρ + 2))
  let T := (Fintype.card n : ℝ) * Real.log (Fintype.card n : ℝ) -
    (Fintype.card d : ℝ) * Real.log R + ρ * Real.log ε
  let K := glcpPotentialIterationBound p₀ ρ R ε
  let G := fun k ↦ ‖(toLp 2 (glcpPotentialProjectedGradient A B C (p k) ρ) :
    EuclideanSpace ℝ (n ⊕ n ⊕ d))‖
  let stop := fun k ↦ glcpObjective (p k) < ε ∨ G k < 1
  have hν : 0 ≤ (Fintype.card n : ℝ) + ρ := by positivity
  have hδ : 0 < δ := by positivity
  have hfeas (k : ℕ) := glcpPotentialIterate_interior hp₀ hν k
  have hdec (k : ℕ) (hG : 1 ≤ G k) : Φ (p (k + 1)) - Φ (p k) ≤ -δ := by
    have hs := glcpPotentialStep_decrease (hfeas k) hν
    have hG2 : 1 ≤ G k ^ 2 := by nlinarith only [hG, sq_nonneg (G k - 1)]
    have hD : 0 ≤ 2 * ((Fintype.card n : ℝ) + ρ + 2) := by positivity
    have hmin : min (G k ^ 2 / (2 * ((Fintype.card n : ℝ) + ρ + 2))) δ = δ :=
      min_eq_right (div_le_div_of_nonneg_right hG2 hD)
    change _ ≤ -min (G k ^ 2 / _) δ at hs
    rwa [hmin] at hs
  have hK : Φ p₀ - T < (K : ℝ) * δ := by
    have hceil := Nat.le_ceil ((Φ p₀ - T) / δ)
    have hK' : (Φ p₀ - T) / δ < (K : ℝ) := by
      change _ < ((⌈(Φ p₀ - T) / δ⌉₊ + 1 : ℕ) : ℝ)
      push_cast
      linarith only [hceil]
    exact (div_lt_iff₀ hδ).mp hK'
  have hstop : ∃ k ≤ K, stop k := by
    by_contra! hnone
    have hdrop (k : ℕ) (hk : k ≤ K) : Φ (p k) - Φ p₀ ≤ -(k : ℝ) * δ := by
      induction k with
      | zero => simp [p, glcpPotentialIterate]
      | succ k ih =>
        have hi := ih (Nat.le_of_succ_le hk)
        have ht : 1 ≤ G k := le_of_not_gt (fun hs ↦ hnone k (Nat.le_of_succ_le hk) (Or.inr hs))
        have hd := hdec k ht
        push_cast
        linarith only [hi, hd]
    have hpot : Φ (p K) < T := by linarith only [hdrop K le_rfl, hK]
    have hp := hfeas K
    have hgap : glcpObjective (p K) < ε :=
      glcpObjective_lt_of_potential_lt hρ hε hp.2.1 hp.2.2.1 hp.2.2.2 (hbound _ hp.1) hpot
    exact hnone K le_rfl (Or.inl hgap)
  have hex : ∃ k, stop k := ⟨hstop.choose, hstop.choose_spec.2⟩
  refine ⟨Nat.find hex, (Nat.find_min' hex hstop.choose_spec.2).trans hstop.choose_spec.1,
    Nat.find_spec hex, ?_⟩
  intro j hj
  have hbad := Nat.find_min hex hj
  exact ⟨not_lt.mp (fun h ↦ hbad (Or.inl h)), fun h ↦ hbad (Or.inr h)⟩

/-- **Theorem 9.23** of [ye1997interior]. The GLCP algorithm reaches absolute objective tolerance or
gives a strict relative KKT certificate at its first stopping iterate.

**Reading.** The source calls the output an $\epsilon$-KKT point in both cases. In the case $x^T s
\le \epsilon$ the source takes $\pi = 0$, which gives relative gap $2$ in (9.27), so the declaration
states the printed disjunction: an absolute gap below $\epsilon$ or a relative KKT certificate. The
source also assumes $\psi(x^0,s^0,z^0) \le O(n \log n)$; the explicit count
`Ye.glcpPotentialIterationBound` retains the initial potential. -/
theorem theorem_9_23 [Nonempty n] [DecidableEq m] [DecidableEq n] [DecidableEq d]
    {A B : Matrix m n ℝ} {C : Matrix m d ℝ} {q : m → ℝ} {p₀ : GlcpPotentialPoint n d}
    {ρ R ε : ℝ} (hp₀ : glcpInteriorStart A B C q p₀) (hbound : glcpFreeBlockBound A B C q R)
    (hε : 0 < ε) (hε' : ε ≤ 1)
    (hparameter : let N : ℝ := 2 * Fintype.card n + Fintype.card d
      (Fintype.card n : ℝ) + ρ = (N + Real.sqrt N) / ε) :
    let p := glcpPotentialIterate A B C p₀ ρ
    ∃ k ≤ glcpPotentialIterationBound p₀ ρ R ε,
      glcpInteriorStart A B C q (p k) ∧
      (glcpObjective (p k) < ε ∨
        let π := glcpPotentialMultiplier A B C (p k) ρ
        let w := glcpLinearizedDualSlacks A B C (p k).1 (p k).2.1 π
        (∀ i, 0 < w.1 i) ∧ (∀ i, 0 < w.2.1 i) ∧ (∀ i, 0 < w.2.2 i) ∧
          glcpLinearizedGap A B C (p k) π / glcpObjective (p k) < ε ∧
          IsApproxGlcpKKTPoint A B C q (p k) π ε) ∧
      ∀ j < k, ε ≤ glcpObjective (p j) ∧
        1 ≤ ‖(toLp 2 (glcpPotentialProjectedGradient A B C (p j) ρ) :
          EuclideanSpace ℝ (n ⊕ n ⊕ d))‖ := by
  let N : ℝ := 2 * Fintype.card n + Fintype.card d
  let ν : ℝ := Fintype.card n + ρ
  have hcard : 0 < (Fintype.card n : ℝ) := by exact_mod_cast Fintype.card_pos
  have hcardd : 0 ≤ (Fintype.card d : ℝ) := Nat.cast_nonneg _
  have hN : 0 < N := by dsimp [N]; linarith
  have hsum : 0 < N + Real.sqrt N := add_pos_of_pos_of_nonneg hN (Real.sqrt_nonneg N)
  have hparam : ν * ε = N + Real.sqrt N := (eq_div_iff hε.ne').mp hparameter
  have hν : 0 < ν := by
    change ν = (N + Real.sqrt N) / ε at hparameter
    rw [hparameter]
    exact div_pos hsum hε
  have hρ : 0 < ρ := by
    have hmul := mul_nonneg hν.le (sub_nonneg.mpr hε')
    dsimp [ν] at hparam hmul
    nlinarith only [hparam, hmul, hcard, hcardd, Real.sqrt_nonneg N,
      show N = 2 * (Fintype.card n : ℝ) + Fintype.card d from rfl]
  obtain ⟨k, hk, hstop, hprev⟩ := glcpPotentialIterate_stops hp₀ hbound hρ hε
  have hp := glcpPotentialIterate_interior hp₀ hν.le k
  refine ⟨k, hk, hp, ?_, fun j hj ↦ ⟨(hprev j hj).1, not_lt.mp (hprev j hj).2⟩⟩
  rcases hstop with hgap | hsmall
  · exact Or.inl hgap
  · right
    obtain ⟨hw₁, hw₂, hw₃, _, hupper⟩ := lemma_9_22 hp hν hsmall
    have hratio : (N + Real.sqrt N) / ν = ε := (div_eq_iff hν.ne').mpr
      (by rw [mul_comm, hparam])
    have hΔ := glcpObjective_pos hp.2.1 hp.2.2.1
    rw [hratio] at hupper
    have hrelative := (div_lt_iff₀ hΔ).2 hupper
    exact ⟨hw₁, hw₂, hw₃, hrelative,
      hp.1, fun i ↦ (hw₁ i).le, fun i ↦ (hw₂ i).le, fun i ↦ (hw₃ i).le,
      hΔ, hrelative.le⟩

/-- **Theorem 9.24** of [ye1997interior]. Under the nonpositive quadratic form condition, the
algorithm reaches the absolute GLCP objective tolerance.

**Reading.** The source states that the algorithm "generates a solution" within the iteration bound.
The declaration states that it reaches objective gap below $\epsilon$ within that bound; existence
of an exact solution is `Ye.theorem_9_24_exists_solution`. -/
theorem theorem_9_24 [Nonempty n] [DecidableEq m] [DecidableEq n] [DecidableEq d]
    {A B : Matrix m n ℝ} {C : Matrix m d ℝ} {q : m → ℝ} {p₀ : GlcpPotentialPoint n d}
    {R ε : ℝ} (hp₀ : glcpInteriorStart A B C q p₀) (hbound : glcpFreeBlockBound A B C q R)
    (hBAt : ∀ y : m → ℝ, y ⬝ᵥ ((B * Aᵀ) *ᵥ y) ≤ 0) (hε : 0 < ε) :
    let ρ : ℝ := Fintype.card n + Fintype.card d +
      Real.sqrt (2 * (Fintype.card n : ℝ) + Fintype.card d)
    let p := glcpPotentialIterate A B C p₀ ρ
    ∃ k ≤ glcpPotentialIterationBound p₀ ρ R ε,
      glcpInteriorStart A B C q (p k) ∧ glcpObjective (p k) < ε ∧
      ∀ j < k, ε ≤ glcpObjective (p j) := by
  let N : ℝ := 2 * Fintype.card n + Fintype.card d
  let ρ : ℝ := Fintype.card n + Fintype.card d + Real.sqrt N
  have hρ : 0 < ρ := by
    have hcard : 0 < (Fintype.card n : ℝ) := by exact_mod_cast Fintype.card_pos
    dsimp [ρ]
    positivity
  have hν : 0 ≤ (Fintype.card n : ℝ) + ρ := by positivity
  have hparameter : N + Real.sqrt N ≤ (Fintype.card n : ℝ) + ρ := by
    dsimp [ρ]
    linarith only [show N = 2 * (Fintype.card n : ℝ) + Fintype.card d from rfl]
  obtain ⟨k, hk, hs, hprev⟩ := glcpPotentialIterate_stops hp₀ hbound hρ hε
  have hp := glcpPotentialIterate_interior hp₀ hν k
  refine ⟨k, hk, hp, hs.resolve_right ?_, fun j hj ↦ (hprev j hj).1⟩
  exact not_lt.mpr (glcpProjectedGradient_norm_ge_one_of_nonpositive hp hBAt hparameter)

/-- **Theorem 9.24** of [ye1997interior]. Because the minimum is attained,
arbitrarily small GLCP objective tolerances imply an exact complementary solution. -/
theorem theorem_9_24_exists_solution [Nonempty n]
    {A B : Matrix m n ℝ} {C : Matrix m d ℝ} {q : m → ℝ} {p₀ : GlcpPotentialPoint n d}
    {R : ℝ} (hp₀ : glcpInteriorStart A B C q p₀) (hbound : glcpFreeBlockBound A B C q R)
    (hBAt : ∀ y : m → ℝ, y ⬝ᵥ ((B * Aᵀ) *ᵥ y) ≤ 0) :
    ∃ p, GlcpSolution A B C q p := by
  classical
  obtain ⟨p, hp, hmin⟩ := exists_glcp_globalMinimizer ⟨p₀, hp₀.1⟩
  refine ⟨p, hp, le_antisymm ?_ ?_⟩
  · by_contra! hpos
    obtain ⟨k, _, hk, hgap, _⟩ := theorem_9_24 hp₀ hbound hBAt hpos
    exact hgap.not_ge (isMinOn_iff.mp hmin _ hk.1)
  · exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hp.2.1 i) (hp.2.2.1 i)

end Ye
