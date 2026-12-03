/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Complementarity

/-!
# Symmetric Markov perfect equilibria

In an alternating-move game, the reward on a player's turn satisfies the Bellman
maximum. The reward on the opponent's turn is evaluated against the opponent's
reaction probabilities. With positive payoffs and a discount factor in $(0,1)$,
these conditions agree with the complementarity system of [facchinei2003finite].
-/

open Set

namespace MarkovPerfect

variable {ι : Type*} [Fintype ι]

/-- The expected reward in a row, with the player who controls the move receiving
the payoff indexed by the chosen action and then the previous action. -/
def movingReward (P : Matrix ι ι ℝ) (δ : ℝ) (X : Matrix ι ι ℝ) (w : ι → ℝ) (i : ι) : ℝ :=
  ∑ j, X i j * (P j i + δ * w j)

/-- The expected passive reward under the other player's reaction probabilities. -/
def waitingReward (P : Matrix ι ι ℝ) (δ : ℝ) (X : Matrix ι ι ℝ) (v : ι → ℝ) (i : ι) : ℝ :=
  ∑ j, X i j * (P i j + δ * v j)

/-- A reaction matrix and two reward vectors form a symmetric equilibrium if each row
is a probability vector, its moving reward attains the best-response value, and the
waiting reward is the expectation against the same transition matrix. -/
def IsEquilibrium (P : Matrix ι ι ℝ) (δ : ℝ) (X : Matrix ι ι ℝ) (v w : ι → ℝ) : Prop :=
  (∀ i j, 0 ≤ X i j) ∧ (∀ i, ∑ j, X i j = 1) ∧
    (∀ i j, P j i + δ * w j ≤ v i) ∧
    (∀ i, v i = movingReward P δ X w i) ∧
    (∀ i, w i = waitingReward P δ X v i)

/-- The strategy entries and the two reward vectors, packed as an orthant vector. -/
noncomputable def pack (X : Matrix ι ι ℝ) (v w : ι → ℝ) :
    EuclideanSpace ℝ ((ι × ι) ⊕ (ι ⊕ ι)) :=
  WithLp.toLp 2 (Sum.elim (fun ij => X ij.1 ij.2) (Sum.elim v w))

/-- The three residual blocks are the moving Bellman slack, the row-sum residual,
and the residual in evaluation of the waiting reward. -/
noncomputable def residual (P : Matrix ι ι ℝ) (δ : ℝ)
    (z : EuclideanSpace ℝ ((ι × ι) ⊕ (ι ⊕ ι))) :
    EuclideanSpace ℝ ((ι × ι) ⊕ (ι ⊕ ι)) :=
  let X (i j : ι) := z (Sum.inl (i, j))
  let v (i : ι) := z (Sum.inr (Sum.inl i))
  let w (i : ι) := z (Sum.inr (Sum.inr i))
  pack (fun i j => v i - (P j i + δ * w j)) (fun i => (∑ j, X i j) - 1)
    (fun i => w i - waitingReward P δ X v i)

private theorem sum_movingSlack (P X : Matrix ι ι ℝ) (δ : ℝ) (v w : ι → ℝ)
    (i : ι) (hrow : ∑ j, X i j = 1) :
    (∑ j, X i j * (v i - (P j i + δ * w j))) = v i - movingReward P δ X w i := by
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hrow, one_mul, movingReward]

/-- The reward of the player choosing an action is the greatest of the action values.
At least one action has positive probability, and every such action has zero Bellman slack. -/
theorem IsEquilibrium.isGreatest_moving {P : Matrix ι ι ℝ} {δ : ℝ}
    {X : Matrix ι ι ℝ} {v w : ι → ℝ} (h : IsEquilibrium P δ X v w) (i : ι) :
    IsGreatest (range (fun j => P j i + δ * w j)) (v i) := by
  obtain ⟨hX, hrow, hup, hve, _⟩ := h
  have hzero : ∑ j, X i j * (v i - (P j i + δ * w j)) = 0 := by
    rw [sum_movingSlack P X δ v w i (hrow i), ← hve i, sub_self]
  have hex : ∃ j, 0 < X i j := by
    by_contra! hno
    have hs := Finset.sum_nonpos (s := Finset.univ) (fun j _ => hno j)
    linarith [hrow i]
  obtain ⟨j, hj⟩ := hex
  have hs := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ =>
    mul_nonneg (hX i k) (sub_nonneg.mpr (hup i k)))).mp hzero j (Finset.mem_univ _)
  refine ⟨⟨j, (sub_eq_zero.mp ((mul_eq_zero.mp hs).resolve_left hj.ne')).symm⟩, ?_⟩
  rintro _ ⟨k, rfl⟩
  exact hup i k

/-- A positive payoff game has positive equilibrium rewards with discount below one.
Each reward is an average of positive immediate payoffs plus discounted rewards. -/
private theorem rewards_pos {P : Matrix ι ι ℝ} {δ : ℝ} {X : Matrix ι ι ℝ} {v w : ι → ℝ}
    (hP : ∀ i j, 0 < P i j) (hδ : 0 ≤ δ) (hδ₁ : δ < 1)
    (h : IsEquilibrium P δ X v w) : (∀ i, 0 < v i) ∧ ∀ i, 0 < w i := by
  classical
  cases isEmpty_or_nonempty ι with
  | inl hi => exact ⟨fun i => (hi.false i).elim, fun i => (hi.false i).elim⟩
  | inr hi =>
    have : Nonempty ι := hi
    let R : ι ⊕ ι → ℝ := Sum.elim v w
    obtain ⟨k, _, hk⟩ := (Finset.univ : Finset (ι ⊕ ι)).exists_min_image R Finset.univ_nonempty
    have hb (i : ι) : R k ≤ v i ∧ R k ≤ w i :=
      ⟨hk (Sum.inl i) (Finset.mem_univ _), hk (Sum.inr i) (Finset.mem_univ _)⟩
    have hpay (Q : Matrix ι ι ℝ) (hQ : ∀ i j, 0 < Q i j) (i : ι) :
        0 < ∑ j, X i j * Q i j := by
      have hex : ∃ j, 0 < X i j := by
        by_contra! hno
        have hs := Finset.sum_nonpos (s := Finset.univ) (fun j _ => hno j)
        linarith [h.2.1 i]
      obtain ⟨j, hj⟩ := hex
      exact Finset.sum_pos' (fun k _ => mul_nonneg (h.1 i k) (hQ i k).le)
        ⟨j, Finset.mem_univ _, mul_pos hj (hQ i j)⟩
    have hmono (f : ι → ℝ) (i : ι) (hl : ∀ j, R k ≤ f j) :
        δ * R k ≤ ∑ j, X i j * (δ * f j) := by
      calc
        _ = ∑ j, X i j * (δ * R k) := by rw [← Finset.sum_mul, h.2.1 i, one_mul]
        _ ≤ _ := Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hl j) hδ) (h.1 i j)
    have hlt : δ * R k < R k := by
      cases k with
      | inl i =>
        change δ * R (Sum.inl i) < v i
        rw [h.2.2.2.1 i, movingReward]
        simp only [mul_add, Finset.sum_add_distrib]
        have hq : 0 < ∑ j, X i j * P j i := hpay P.transpose (fun i j => hP j i) i
        linarith [hq, hmono w i (fun j => (hb j).2)]
      | inr i =>
        change δ * R (Sum.inr i) < w i
        rw [h.2.2.2.2 i, waitingReward]
        simp only [mul_add, Finset.sum_add_distrib]
        linarith [hpay P hP i, hmono v i (fun j => (hb j).1)]
    have hR : 0 < R k := (mul_pos_iff_of_pos_left (sub_pos.mpr hδ₁)).mp (by linarith)
    exact ⟨fun i => hR.trans_le (hb i).1, fun i => hR.trans_le (hb i).2⟩

/-- A symmetric alternating-move equilibrium is equivalent to the nonlinear
complementarity formulation. -/
theorem isEquilibrium_iff_isNonlinearSolution {P : Matrix ι ι ℝ} {δ : ℝ}
    {X : Matrix ι ι ℝ} {v w : ι → ℝ} (hP : ∀ i j, 0 < P i j) (hδ : 0 ≤ δ) (hδ₁ : δ < 1) :
    IsEquilibrium P δ X v w ↔ Complementarity.IsNonlinearSolution (residual P δ) (pack X v w) := by
  rw [Complementarity.isNonlinearSolution_iff]
  simp only [Sum.forall, Prod.forall]
  change IsEquilibrium P δ X v w ↔
    (∀ i j, 0 ≤ X i j ∧ 0 ≤ v i - (P j i + δ * w j) ∧ X i j * (v i - (P j i + δ * w j)) = 0) ∧
    (∀ i, 0 ≤ v i ∧ 0 ≤ (∑ j, X i j) - 1 ∧ v i * ((∑ j, X i j) - 1) = 0) ∧
    ∀ i, 0 ≤ w i ∧ 0 ≤ w i - waitingReward P δ X v i ∧
      w i * (w i - waitingReward P δ X v i) = 0
  constructor
  · intro h
    obtain ⟨hv, hw⟩ := rewards_pos hP hδ hδ₁ h
    obtain ⟨hX, hrow, hup, hve, hwe⟩ := h
    have hzero (i : ι) : ∑ j, X i j * (v i - (P j i + δ * w j)) = 0 := by
      rw [sum_movingSlack P X δ v w i (hrow i), ← hve i, sub_self]
    refine ⟨fun i j => ⟨hX i j, sub_nonneg.mpr (hup i j), ?_⟩, fun i => ?_, fun i => ?_⟩
    · exact (Finset.sum_eq_zero_iff_of_nonneg (fun k _ =>
        mul_nonneg (hX i k) (sub_nonneg.mpr (hup i k)))).mp (hzero i) j (Finset.mem_univ _)
    · rw [hrow i, sub_self, mul_zero]
      exact ⟨(hv i).le, le_rfl, rfl⟩
    · rw [← hwe i, sub_self, mul_zero]
      exact ⟨(hw i).le, le_rfl, rfl⟩
  · rintro ⟨hX, hv, hw⟩
    have hrow (i : ι) : ∑ j, X i j = 1 := by
      have hup := sub_nonneg.mp (hX i i).2.1
      have hpos := (add_pos_of_pos_of_nonneg (hP i i) (mul_nonneg hδ (hw i).1)).trans_le hup
      exact sub_eq_zero.mp ((mul_eq_zero.mp (hv i).2.2).resolve_left hpos.ne')
    refine ⟨fun i j => (hX i j).1, hrow, fun i j => sub_nonneg.mp (hX i j).2.1, ?_, ?_⟩
    · intro i
      have hz : ∑ j, X i j * (v i - (P j i + δ * w j)) = 0 :=
        Finset.sum_eq_zero fun j _ => (hX i j).2.2
      rwa [sum_movingSlack P X δ v w i (hrow i), sub_eq_zero] at hz
    · intro i
      have hpos : 0 < waitingReward P δ X v i := by
        have hex : ∃ j, 0 < X i j := by
          by_contra! hno
          have hs := Finset.sum_nonpos (s := Finset.univ) (fun j _ => hno j)
          linarith [hrow i]
        obtain ⟨j, hj⟩ := hex
        have hp (k : ι) := add_pos_of_pos_of_nonneg (hP i k) (mul_nonneg hδ (hv k).1)
        exact Finset.sum_pos' (fun k _ => mul_nonneg (hX i k).1 (hp k).le)
          ⟨j, Finset.mem_univ _, mul_pos hj (hp j)⟩
      have hwp := hpos.trans_le (sub_nonneg.mp (hw i).2.1)
      exact sub_eq_zero.mp ((mul_eq_zero.mp (hw i).2.2).resolve_left hwp.ne')

end MarkovPerfect
