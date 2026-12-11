/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.LinearAlgebra.Eigenspace.SymmetricPencil
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter02.ModifiedCholesky
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter07.SquareP1Transport

/-!
# Elman, Silvester and Wathen, Chapter 2: Row-sum-preserving IC(0) for the five-point square

The ordering is ascending in each grid coordinate. Each pivot has at most two successors, and the
only dropped fill edge joins them. In the modified factorization its weight is carried to the
diagonals of the successors. This material accompanies Chapter 2 of [elman2014finite].
-/

namespace ElmanSilvesterWathen.Chapter02

open Matrix
open scoped Kronecker Matrix

noncomputable section

private abbrev MICNode (n : ℕ) := Fin n × Fin n

private def micDegree (n i j : ℕ) : ℝ :=
  (if i + 1 < n then 1 else 0) + (if j + 1 < n then 1 else 0)

/-- Diagonal pivots for the row-sum-preserving incomplete factorization.
A predecessor contributes once for its retained edge and once for its
dropped fill if it has a second successor. -/
def poissonMICPivot (n : ℕ) (i j : ℕ) : ℝ :=
  4 - (if h : i = 0 then 0 else micDegree n (i - 1) j / poissonMICPivot n (i - 1) j) -
    (if h : j = 0 then 0 else micDegree n i (j - 1) / poissonMICPivot n i (j - 1))
termination_by i + j
decreasing_by all_goals omega

private theorem micDegree_bounds (n i j : ℕ) : 0 ≤ micDegree n i j ∧ micDegree n i j ≤ 2 := by
  unfold micDegree
  split <;> split <;> norm_num

private theorem poissonMICPivot_lower (n i j : ℕ) :
    2 + 2 / ((i : ℝ) + j + 1) ≤ poissonMICPivot n i j := by
  rw [poissonMICPivot]
  by_cases hsum : i + j = 0
  · have hi : i = 0 := by omega
    have hj : j = 0 := by omega
    norm_num [hi, hj]
  have hz : 0 < (i : ℝ) + j := by
    exact_mod_cast (show 0 < i + j by omega)
  let t := (i : ℝ) + j
  have hbound (a b : ℕ) (hab : a + b + 1 = i + j)
      (hp : 2 + 2 / ((a : ℝ) + b + 1) ≤ poissonMICPivot n a b) :
      micDegree n a b / poissonMICPivot n a b ≤ t / (t + 1) := by
    have ht : (a : ℝ) + b + 1 = t := by
      dsimp [t]
      exact_mod_cast hab
    rw [ht] at hp
    have hpos : 0 < 2 + 2 / t := by dsimp [t] at *; positivity
    calc
      _ ≤ 2 / poissonMICPivot n a b :=
        div_le_div_of_nonneg_right (micDegree_bounds n a b).2 (hpos.trans_le hp).le
      _ ≤ 2 / (2 + 2 / t) := div_le_div_of_nonneg_left (by norm_num) hpos hp
      _ = _ := by
        dsimp [t] at hz ⊢
        field_simp
  have hpred₁ : (if h : i = 0 then 0 else
      micDegree n (i - 1) j / poissonMICPivot n (i - 1) j) ≤ t / (t + 1) := by
    split
    · dsimp [t]
      positivity
    · exact hbound (i - 1) j (by omega) (poissonMICPivot_lower n (i - 1) j)
  have hpred₂ : (if h : j = 0 then 0 else
      micDegree n i (j - 1) / poissonMICPivot n i (j - 1)) ≤ t / (t + 1) := by
    split
    · dsimp [t]
      positivity
    · exact hbound i (j - 1) (by omega) (poissonMICPivot_lower n i (j - 1))
  change 2 + 2 / (t + 1) ≤ _
  have he : 2 + 2 / (t + 1) = 4 - t / (t + 1) - t / (t + 1) := by
    dsimp [t] at hz ⊢
    field_simp
    ring
  rw [he]
  exact sub_le_sub (sub_le_sub_left hpred₁ 4) hpred₂
termination_by i + j
decreasing_by all_goals omega

/-- The strict pivot margin on an $n$ by $n$ grid above the limiting pivot two. -/
theorem poissonMICPivot_grid_lower {n : ℕ} (p : MICNode n) :
    2 + 2 / (2 * (n : ℝ) - 1) ≤ poissonMICPivot n p.1.val p.2.val := by
  have hsum : (p.1.val : ℝ) + p.2.val + 1 ≤ 2 * (n : ℝ) - 1 := by
    have hNat : p.1.val + p.2.val + 2 ≤ 2 * n := by
      have := p.1.isLt
      have := p.2.isLt
      omega
    have hReal : (p.1.val : ℝ) + p.2.val + 2 ≤ 2 * (n : ℝ) := by exact_mod_cast hNat
    linarith
  exact (add_le_add_right (div_le_div_of_nonneg_left (by norm_num) (by positivity) hsum) 2).trans
    (poissonMICPivot_lower n _ _)

private def micFinForward {n : ℕ} (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  if hi : i.val + 1 < n then x ⟨i.val + 1, hi⟩ else 0

private def micFinBackward {n : ℕ} (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  if 0 < i.val then x ⟨i.val - 1, (Nat.sub_le ..).trans_lt i.isLt⟩ else 0

private theorem micFinBackward_sum {n : ℕ} (a b : Fin n → ℝ) :
    (∑ i, micFinBackward a i * b i) = ∑ i, a i * micFinForward b i := by
  cases n with
  | zero => simp
  | succ n =>
    rw [Fin.sum_univ_succ (f := fun i => micFinBackward a i * b i),
      Fin.sum_univ_castSucc (f := fun i => a i * micFinForward b i)]
    have h (i : Fin n) : i.val + 1 < n + 1 := Nat.succ_lt_succ i.isLt
    simp [micFinBackward, micFinForward, h, Fin.val_succ, Fin.val_castSucc,
      show ∀ i : Fin n, (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (n + 1)) = i.castSucc
          from fun _ => rfl,
      show ∀ i : Fin n, (⟨i.val + 1, h i⟩ : Fin (n + 1)) = i.succ from fun _ => rfl]

private def micSwap {n : ℕ} (x : MICNode n → ℝ) (p : MICNode n) : ℝ := x p.swap

private def micForwardX {n : ℕ} (x : MICNode n → ℝ) (p : MICNode n) : ℝ :=
  micFinForward (fun i => x (i, p.2)) p.1

private def micBackwardX {n : ℕ} (x : MICNode n → ℝ) (p : MICNode n) : ℝ :=
  micFinBackward (fun i => x (i, p.2)) p.1

private def micForwardY {n : ℕ} (x : MICNode n → ℝ) : MICNode n → ℝ :=
  micSwap (micForwardX (micSwap x))

private def micBackwardY {n : ℕ} (x : MICNode n → ℝ) : MICNode n → ℝ :=
  micSwap (micBackwardX (micSwap x))

private theorem micFlip_sum {n : ℕ} (x : MICNode n → ℝ) : ∑ p, micSwap x p = ∑ p, x p :=
  Equiv.sum_comp (Equiv.prodComm (Fin n) (Fin n)) x

private theorem micBackwardX_sum {n : ℕ} (a b : MICNode n → ℝ) :
    (∑ p, micBackwardX a p * b p) = ∑ p, a p * micForwardX b p := by
  simp only [Fintype.sum_prod_type, micBackwardX, micForwardX]
  rw [Finset.sum_comm]
  simp_rw [micFinBackward_sum]
  rw [Finset.sum_comm]

private theorem micBackwardY_sum {n : ℕ} (a b : MICNode n → ℝ) :
    (∑ p, micBackwardY a p * b p) = ∑ p, a p * micForwardY b p := by
  rw [← micFlip_sum (fun p => micBackwardY a p * b p),
    ← micFlip_sum (fun p => a p * micForwardY b p)]
  exact micBackwardX_sum (micSwap a) (micSwap b)

private theorem micForwardX_square {n : ℕ} (x : MICNode n → ℝ) (p : MICNode n) :
    micForwardX (fun q => x q ^ 2) p = (micForwardX x p) ^ 2 := by
  unfold micForwardX micFinForward
  split <;> simp

private theorem micForwardY_square {n : ℕ} (x : MICNode n → ℝ) (p : MICNode n) :
    micForwardY (fun q => x q ^ 2) p = (micForwardY x p) ^ 2 :=
  micForwardX_square (micSwap x) p.swap

private theorem micForwardX_square_sum_le {n : ℕ} (x : MICNode n → ℝ) :
    (∑ p, (micForwardX x p) ^ 2) ≤ ∑ p, x p ^ 2 := by
  simp_rw [← micForwardX_square]
  have h := (micBackwardX_sum (fun _ : MICNode n => 1) (fun p => x p ^ 2)).symm
  simp only [one_mul] at h
  rw [h]
  refine Finset.sum_le_sum fun p _ => ?_
  unfold micBackwardX micFinBackward
  split
  · simp
  · simpa using sq_nonneg (x p)

private theorem micForwardY_square_sum_le {n : ℕ} (x : MICNode n → ℝ) :
    (∑ p, (micForwardY x p) ^ 2) ≤ ∑ p, x p ^ 2 := by
  rw [← micFlip_sum (fun p => (micForwardY x p) ^ 2),
    ← micFlip_sum (fun p => x p ^ 2)]
  exact micForwardX_square_sum_le (micSwap x)

private def micUpperX (n : ℕ) : Matrix (MICNode n) (MICNode n) ℝ :=
  of fun p q => if p.1.val + 1 = q.1.val ∧ p.2 = q.2 then 1 else 0

private def micUpperY (n : ℕ) : Matrix (MICNode n) (MICNode n) ℝ :=
  (micUpperX n).submatrix Prod.swap Prod.swap

private theorem micUpperX_mulVec {n : ℕ} (x : MICNode n → ℝ) (p : MICNode n) :
    (micUpperX n *ᵥ x) p = micForwardX x p := by
  classical
  unfold micForwardX micFinForward
  by_cases hp : p.1.val + 1 < n
  · rw [dite_eq_left hp, Matrix.mulVec, dotProduct]
    let q : MICNode n := (⟨p.1.val + 1, hp⟩, p.2)
    have he (z : MICNode n) : p.1.val + 1 = z.1.val ∧ p.2 = z.2 ↔ z = q := by
      constructor
      · rintro ⟨h₁, h₂⟩
        exact Prod.ext (Fin.ext h₁.symm) h₂.symm
      · rintro rfl
        exact ⟨rfl, rfl⟩
    simp only [micUpperX, of_apply, he, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    rfl
  · rw [dite_eq_right hp, Matrix.mulVec, dotProduct]
    apply Finset.sum_eq_zero
    intro q _
    simp [micUpperX, show ¬ p.1.val + 1 = q.1.val from fun e => hp (e ▸ q.1.isLt)]

private theorem micUpperY_mulVec {n : ℕ} (x : MICNode n → ℝ) (p : MICNode n) :
    (micUpperY n *ᵥ x) p = micForwardY x p := by
  rw [micUpperY, micForwardY, micSwap, ← micUpperX_mulVec, Matrix.mulVec, dotProduct,
    Matrix.mulVec, dotProduct]
  exact micFlip_sum (fun q => micUpperX n p.swap q * x q.swap)

private theorem micStencil_eq (n : ℕ) :
    Chapter07.squareP1StiffnessStencil n =
      (4 : ℝ) • (1 : Matrix (MICNode n) (MICNode n) ℝ) -
        micUpperX n - micUpperY n - (micUpperX n)ᵀ - (micUpperY n)ᵀ := by
  classical
  ext p q
  obtain ⟨i, j⟩ := p
  obtain ⟨k, l⟩ := q
  simp only [Chapter07.squareP1StiffnessStencil, Matrix.add_apply, Matrix.kroneckerMap_apply,
    symmTridiagonalToeplitz_apply', Matrix.one_apply, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.transpose_apply, micUpperY, Matrix.submatrix_apply, micUpperX,
    Matrix.of_apply, Prod.fst_swap, Prod.snd_swap, Prod.mk.injEq]
  by_cases hi : i = k <;> by_cases hj : j = l
  · subst k
    subst l
    simp
    norm_num
  · subst k
    simp [hj]
    by_cases h₁ : j.val + 1 = l.val <;> by_cases h₂ : l.val + 1 = j.val <;>
      simp_all <;> omega
  · subst l
    simp [hi]
    by_cases h₁ : i.val + 1 = k.val <;> by_cases h₂ : k.val + 1 = i.val <;>
      simp_all <;> omega
  · simp [hi, hj, Ne.symm hi, Ne.symm hj]

private def micPivotGrid (n : ℕ) (p : MICNode n) : ℝ :=
  poissonMICPivot n p.1.val p.2.val

private theorem micPivotGrid_pos {n : ℕ} (p : MICNode n) : 0 < micPivotGrid n p := by
  have hp := poissonMICPivot_lower n p.1.val p.2.val
  exact lt_of_lt_of_le (by positivity) hp

private def micWeight {n : ℕ} (p : MICNode n) : ℝ :=
  micDegree n p.1.val p.2.val / micPivotGrid n p

private theorem micPivotGrid_eq {n : ℕ} (p : MICNode n) :
    micPivotGrid n p = 4 - micBackwardX micWeight p - micBackwardY micWeight p := by
  rw [micPivotGrid, poissonMICPivot]
  simp only [micBackwardX, micBackwardY, micSwap, micFinBackward, micWeight, micPivotGrid]
  rcases p with ⟨i, j⟩
  simp only [Prod.fst_swap, Prod.snd_swap]
  by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0 <;>
    simp [hi, hj, Nat.pos_of_ne_zero]

/-- Row-sum-preserving IC(0) preconditioner for the Dirichlet five-point stiffness.
In ascending lexicographic order it has the form $F^T D^{-1}F$, with
$F=D-U$ and $U$ the strict upper nearest-neighbor stencil. -/
def poissonMIC (n : ℕ) : Matrix (MICNode n) (MICNode n) ℝ :=
  let F := diagonal (micPivotGrid n) - micUpperX n - micUpperY n
  Fᵀ * diagonal (fun p => (micPivotGrid n p)⁻¹) * F

private theorem micPoissonQuadratic {n : ℕ} (x : MICNode n → ℝ) :
    x ⬝ᵥ (Chapter07.squareP1StiffnessStencil n *ᵥ x) =
      ∑ p, (4 * x p ^ 2 - 2 * x p * (micForwardX x p + micForwardY x p)) := by
  have ht (U : Matrix (MICNode n) (MICNode n) ℝ) :
      x ⬝ᵥ (Uᵀ *ᵥ x) = x ⬝ᵥ (U *ᵥ x) := by
    rw [dotProduct_transpose_mulVec, dotProduct_comm]
  rw [micStencil_eq]
  simp only [sub_mulVec, dotProduct_sub, ht, smul_mulVec, one_mulVec,
    dotProduct_smul, smul_eq_mul]
  simp only [dotProduct, micUpperX_mulVec, micUpperY_mulVec]
  simp only [Finset.sum_sub_distrib, mul_assoc, mul_add, Finset.sum_add_distrib,
    ← Finset.mul_sum, pow_two]
  ring

private theorem micQuadratic {n : ℕ} (x : MICNode n → ℝ) :
    x ⬝ᵥ (poissonMIC n *ᵥ x) =
      ∑ p, (micPivotGrid n p * x p - micForwardX x p - micForwardY x p) ^ 2 /
        micPivotGrid n p := by
  let F := diagonal (micPivotGrid n) - micUpperX n - micUpperY n
  let D := diagonal (fun p => (micPivotGrid n p)⁻¹)
  change x ⬝ᵥ ((Fᵀ * D * F) *ᵥ x) = _
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_transpose_mulVec]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [F, D, sub_mulVec, Pi.sub_apply, mulVec_diagonal, micUpperX_mulVec,
    micUpperY_mulVec, div_eq_mul_inv]
  ring

private theorem micWeightedPivots_sum {n : ℕ} (x : MICNode n → ℝ) :
    (∑ p, (4 - micPivotGrid n p) * x p ^ 2) =
      ∑ p, micWeight p * ((micForwardX x p) ^ 2 + (micForwardY x p) ^ 2) := by
  calc
    _ = (∑ p, micBackwardX micWeight p * x p ^ 2) +
        ∑ p, micBackwardY micWeight p * x p ^ 2 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [micPivotGrid_eq p]
      ring
    _ = _ := by
      rw [micBackwardX_sum, micBackwardY_sum, ← Finset.sum_add_distrib]
      simp only [micForwardX_square, micForwardY_square, mul_add]

/-- Weighted square of the difference between two forward neighbors, when both exist. -/
def poissonMICDroppedEnergy {n : ℕ} (x : MICNode n → ℝ) (p : MICNode n) : ℝ :=
  if p.1.val + 1 < n ∧ p.2.val + 1 < n then
    (micForwardX x p - micForwardY x p) ^ 2 / micPivotGrid n p
  else 0

private theorem micDroppedEnergy_nonneg {n : ℕ} (x : MICNode n → ℝ) (p : MICNode n) :
    0 ≤ poissonMICDroppedEnergy x p := by
  unfold poissonMICDroppedEnergy
  split
  · exact div_nonneg (sq_nonneg _) (micPivotGrid_pos p).le
  · exact le_rfl

private theorem micDroppedEnergy_eq {n : ℕ} (x : MICNode n → ℝ) (p : MICNode n) :
    micWeight p * ((micForwardX x p) ^ 2 + (micForwardY x p) ^ 2) -
      (micForwardX x p + micForwardY x p) ^ 2 / micPivotGrid n p = poissonMICDroppedEnergy x p := by
  have hp := (micPivotGrid_pos p).ne'
  unfold micWeight micDegree poissonMICDroppedEnergy
  by_cases h₁ : p.1.val + 1 < n <;> by_cases h₂ : p.2.val + 1 < n <;>
    simp [micForwardX, micForwardY, micSwap, micFinForward, h₁, h₂] <;>
    field_simp <;> ring

/-- The energy removed by modified IC(0) is exactly the weighted difference squared
between the two forward neighbors of each interior elimination corner. -/
theorem poissonMIC_dropped_energy {n : ℕ} (x : MICNode n → ℝ) :
    x ⬝ᵥ (Chapter07.squareP1StiffnessStencil n *ᵥ x) - x ⬝ᵥ (poissonMIC n *ᵥ x) =
      ∑ p, poissonMICDroppedEnergy x p := by
  rw [micPoissonQuadratic, micQuadratic]
  calc
    _ = (∑ p, (4 - micPivotGrid n p) * x p ^ 2) -
        ∑ p, (micForwardX x p + micForwardY x p) ^ 2 / micPivotGrid n p := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      field_simp [(micPivotGrid_pos p).ne']
      ring
    _ = _ := by
      rw [micWeightedPivots_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun p _ => micDroppedEnergy_eq x p

private theorem micForwardEdgeEnergy_le {n : ℕ} (x : MICNode n → ℝ) :
    (∑ p, ((x p - micForwardX x p) ^ 2 + (x p - micForwardY x p) ^ 2)) ≤
      x ⬝ᵥ (Chapter07.squareP1StiffnessStencil n *ᵥ x) := by
  rw [micPoissonQuadratic]
  let c (p : MICNode n) := 2 * x p ^ 2 - 2 * x p * (micForwardX x p + micForwardY x p)
  have h₁ := micForwardX_square_sum_le x
  have h₂ := micForwardY_square_sum_le x
  have hL :
      (∑ p, ((x p - micForwardX x p) ^ 2 + (x p - micForwardY x p) ^ 2)) =
        (∑ p, c p) + (∑ p, (micForwardX x p) ^ 2) + ∑ p, (micForwardY x p) ^ 2 := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    dsimp [c]
    ring
  have hR :
      (∑ p, (4 * x p ^ 2 - 2 * x p * (micForwardX x p + micForwardY x p))) =
        (∑ p, c p) + (∑ p, x p ^ 2) + ∑ p, x p ^ 2 := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    dsimp [c]
    ring
  rw [hL, hR]
  linarith

private theorem micDroppedEnergy_le {n : ℕ} (x : MICNode n → ℝ) (p : MICNode n) :
    poissonMICDroppedEnergy x p ≤ (1 - (2 * (n : ℝ))⁻¹) *
      ((x p - micForwardX x p) ^ 2 + (x p - micForwardY x p) ^ 2) := by
  have hn : (1 : ℝ) ≤ n := by
    exact_mod_cast (show 1 ≤ n from Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) p.1.isLt))
  have hcoef : 0 ≤ 1 - (2 * (n : ℝ))⁻¹ := by
    rw [sub_nonneg]
    exact inv_le_one_of_one_le₀ (by linarith)
  unfold poissonMICDroppedEnergy
  split
  · let s := (x p - micForwardX x p) ^ 2 + (x p - micForwardY x p) ^ 2
    have hs : 0 ≤ s := add_nonneg (sq_nonneg _) (sq_nonneg _)
    have h₁ : (micForwardX x p - micForwardY x p) ^ 2 ≤ 2 * s := by
      dsimp [s]
      nlinarith only [sq_nonneg ((x p - micForwardX x p) + (x p - micForwardY x p))]
    have h₂ : 2 / micPivotGrid n p ≤ 1 - (2 * (n : ℝ))⁻¹ := by
      have hp := poissonMICPivot_grid_lower p
      change 2 + 2 / (2 * (n : ℝ) - 1) ≤ micPivotGrid n p at hp
      have hden : 0 < 2 * (n : ℝ) - 1 := by linarith
      have hn' : 0 < 2 * (n : ℝ) := by linarith
      calc
        _ ≤ 2 / (2 + 2 / (2 * (n : ℝ) - 1)) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) hp
        _ = _ := by
          field_simp
          ring
    calc
      _ ≤ (2 * s) / micPivotGrid n p :=
        div_le_div_of_nonneg_right h₁ (micPivotGrid_pos p).le
      _ = (2 / micPivotGrid n p) * s := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h₂ hs
  · exact mul_nonneg hcoef (add_nonneg (sq_nonneg _) (sq_nonneg _))

/-- On a nonempty Dirichlet $n$ by $n$ square grid, the row-sum-preserving incomplete
factor quadratic lies between $1/(2n)$ and one times the Poisson quadratic. -/
theorem poissonMIC_quadratic_bounds {n : ℕ} (hn : 0 < n) (x : MICNode n → ℝ) :
    (2 * (n : ℝ))⁻¹ * (x ⬝ᵥ (Chapter07.squareP1StiffnessStencil n *ᵥ x)) ≤
        x ⬝ᵥ (poissonMIC n *ᵥ x) ∧
      x ⬝ᵥ (poissonMIC n *ᵥ x) ≤ x ⬝ᵥ (Chapter07.squareP1StiffnessStencil n *ᵥ x) := by
  have h := poissonMIC_dropped_energy x
  have hpos := Finset.sum_nonneg (fun p (_ : p ∈ Finset.univ) => micDroppedEnergy_nonneg x p)
  refine ⟨?_, by linarith⟩
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n from hn)
  have hcoef : 0 ≤ 1 - (2 * (n : ℝ))⁻¹ := by
    rw [sub_nonneg]
    exact inv_le_one_of_one_le₀ (by linarith)
  have hle := calc
    (∑ p, poissonMICDroppedEnergy x p) ≤ ∑ p, (1 - (2 * (n : ℝ))⁻¹) *
        ((x p - micForwardX x p) ^ 2 + (x p - micForwardY x p) ^ 2) :=
      Finset.sum_le_sum (fun p _ => micDroppedEnergy_le x p)
    _ ≤ (1 - (2 * (n : ℝ))⁻¹) * (x ⬝ᵥ (Chapter07.squareP1StiffnessStencil n *ᵥ x)) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (micForwardEdgeEnergy_le x) hcoef
  linarith

private theorem micStencil_posDef (n : ℕ) : (Chapter07.squareP1StiffnessStencil n).PosDef := by
  let K := symmTridiagonalToeplitz n (-1 : ℝ) 2
  change (K ⊕ₖ K).PosDef
  have hK := posDef_symmTridiagonalToeplitz_neg_one_two n
  exact posDef_kroneckerSum hK hK

private theorem poissonMIC_isHermitian (n : ℕ) : (poissonMIC n).IsHermitian := by
  rw [poissonMIC, Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial,
    transpose_mul, transpose_mul, transpose_transpose, diagonal_transpose, Matrix.mul_assoc]

/-- The row-sum-preserving five-point preconditioner is positive definite. -/
theorem poissonMIC_posDef {n : ℕ} (hn : 0 < n) : (poissonMIC n).PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨poissonMIC_isHermitian n, ?_⟩
  intro x hx
  simp only [star_trivial]
  have h := (micStencil_posDef n).dotProduct_mulVec_pos hx
  rw [star_trivial] at h
  exact (mul_pos (by positivity) h).trans_le (poissonMIC_quadratic_bounds hn x).1

/-- The actual modified five-point factor preserves the original Poisson row sums. -/
theorem poissonMIC_mulVec_one (n : ℕ) :
    poissonMIC n *ᵥ (1 : MICNode n → ℝ) = Chapter07.squareP1StiffnessStencil n *ᵥ 1 := by
  let R := Chapter07.squareP1StiffnessStencil n - poissonMIC n
  have hR : R.PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      ((micStencil_posDef n).1.sub (poissonMIC_isHermitian n)) (fun x => ?_)
    simp only [R, star_trivial, sub_mulVec, dotProduct_sub, poissonMIC_dropped_energy]
    exact Finset.sum_nonneg fun p _ => micDroppedEnergy_nonneg x p
  have hzero : (1 : MICNode n → ℝ) ⬝ᵥ (R *ᵥ 1) = 0 := by
    rw [show R = Chapter07.squareP1StiffnessStencil n - poissonMIC n from rfl,
      sub_mulVec, dotProduct_sub, poissonMIC_dropped_energy]
    apply Finset.sum_eq_zero
    intro p _
    by_cases h : p.1.val + 1 < n ∧ p.2.val + 1 < n
    · simp [poissonMICDroppedEnergy, h, micForwardX, micForwardY, micSwap, micFinForward]
    · simp [poissonMICDroppedEnergy, h]
  have hz : R *ᵥ (1 : MICNode n → ℝ) = 0 := by
    rw [← hR.dotProduct_mulVec_zero_iff, star_trivial]
    exact hzero
  rw [show R = Chapter07.squareP1StiffnessStencil n - poissonMIC n from rfl,
    sub_mulVec, sub_eq_zero] at hz
  exact hz.symm

/-- The eigenvalues of the modified IC(0)-preconditioned Dirichlet five-point square
lie in $[1,2n]$. Thus the spectral condition number is at most $2n$, of order $h^{-1}$. -/
theorem poissonMIC_spectrum_bounds {n : ℕ} (hn : 0 < n) :
    spectrum ℂ (complexify ((poissonMIC n)⁻¹ * Chapter07.squareP1StiffnessStencil n)) ⊆
      Complex.ofReal '' Set.Icc 1 (2 * (n : ℝ)) := by
  refine spectrum_inv_mul_subset_of_posDef (micStencil_posDef n).1 (poissonMIC_posDef hn)
    (fun x => ?_) (fun x => ?_)
  · rw [one_mul, dotProduct_comm _ x, dotProduct_comm _ x]
    exact (poissonMIC_quadratic_bounds hn x).2
  · simp only [dotProduct_comm _ x]
    exact (inv_mul_le_iff₀ (by positivity : 0 < 2 * (n : ℝ))).mp
      (poissonMIC_quadratic_bounds hn x).1

private def micDroppedRow {n : ℕ} (p : MICNode n) : MICNode n → ℝ :=
  if hx : p.1.val + 1 < n then
    if hy : p.2.val + 1 < n then
      Pi.single (⟨p.1.val + 1, hx⟩, p.2) 1 - Pi.single (p.1, ⟨p.2.val + 1, hy⟩) 1
    else 0
  else 0

private def micDroppedMatrix (n : ℕ) : Matrix (MICNode n) (MICNode n) ℝ :=
  ∑ p : MICNode n, (micPivotGrid n p)⁻¹ • vecMulVec (micDroppedRow p) (micDroppedRow p)

private theorem micDroppedMatrix_quadratic {n : ℕ} (x : MICNode n → ℝ) :
    x ⬝ᵥ (micDroppedMatrix n *ᵥ x) = ∑ p, poissonMICDroppedEnergy x p := by
  rw [micDroppedMatrix, sum_mulVec, dotProduct_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [smul_mulVec, dotProduct_smul, vecMulVec_mulVec, dotProduct_smul]
  by_cases hx : p.1.val + 1 < n <;> by_cases hy : p.2.val + 1 < n <;>
    simp [micDroppedRow, poissonMICDroppedEnergy, hx, hy, micForwardX, micForwardY, micFinForward,
      micSwap, dotProduct_sub, sub_dotProduct, div_eq_mul_inv, pow_two]
  ring

private theorem micDroppedMatrix_symm (n : ℕ) : (micDroppedMatrix n).IsHermitian := by
  rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial, micDroppedMatrix, transpose_sum]
  simp only [transpose_smul, transpose_vecMulVec]

private theorem micDroppedMatrix_eq (n : ℕ) :
    Chapter07.squareP1StiffnessStencil n - poissonMIC n = micDroppedMatrix n := by
  let C := Chapter07.squareP1StiffnessStencil n - poissonMIC n - micDroppedMatrix n
  have hzero (x : MICNode n → ℝ) : star x ⬝ᵥ (C *ᵥ x) = 0 := by
    simp only [C, star_trivial, sub_mulVec, dotProduct_sub, poissonMIC_dropped_energy,
      micDroppedMatrix_quadratic, sub_self]
  have hC : C.PosSemidef := Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (((micStencil_posDef n).1.sub (poissonMIC_isHermitian n)).sub (micDroppedMatrix_symm n))
    (fun x => (hzero x).ge)
  have hm (x : MICNode n → ℝ) : C *ᵥ x = 0 :=
    (hC.dotProduct_mulVec_zero_iff).mp (hzero x)
  have hz : C = 0 := by
    ext i j
    have h := congrFun (hm (Pi.single j 1)) i
    simpa only [mulVec_single_one, Matrix.col, transpose_apply, Pi.zero_apply, Matrix.zero_apply]
      using h
  exact sub_eq_zero.mp hz

private theorem micDroppedMatrix_offdiag_zero {n : ℕ} {i j : MICNode n} (hij : i ≠ j)
    (hm : i.1 = j.1 ∨ i.2 = j.2) : micDroppedMatrix n i j = 0 := by
  classical
  rw [micDroppedMatrix, Matrix.sum_apply]
  refine Finset.sum_eq_zero fun p _ => ?_
  simp only [Matrix.smul_apply, smul_eq_mul, vecMulVec_apply]
  suffices micDroppedRow p i * micDroppedRow p j = 0 by rw [this, mul_zero]
  unfold micDroppedRow
  split
  · rename_i hx
    split
    · rename_i hy
      let e : MICNode n := (⟨p.1.val + 1, hx⟩, p.2)
      let f : MICNode n := (p.1, ⟨p.2.val + 1, hy⟩)
      let v : MICNode n → ℝ := Pi.single e 1 - Pi.single f 1
      have hz (q : MICNode n) (he : q ≠ e) (hf : q ≠ f) : v q = 0 := by
        simp [v, Pi.single_eq_of_ne he, Pi.single_eq_of_ne hf]
      have hsep : ¬(e.1 = f.1 ∨ e.2 = f.2) := by
        rcases p with ⟨s, t⟩
        intro h
        rcases h with h | h
        · have h' := congrArg Fin.val h
          change s.val + 1 = s.val at h'
          omega
        · have h' := congrArg Fin.val h
          change t.val = t.val + 1 at h'
          omega
      change v i * v j = 0
      by_cases hi : i = e ∨ i = f
      · by_cases hj : j = e ∨ j = f
        · rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
          · exact (hij rfl).elim
          · exact (hsep hm).elim
          · exact (hsep (hm.elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm))).elim
          · exact (hij rfl).elim
        · rw [hz j (fun h => hj (Or.inl h)) (fun h => hj (Or.inr h)), mul_zero]
      · rw [hz i (fun h => hi (Or.inl h)) (fun h => hi (Or.inr h)), zero_mul]
    · simp
  · simp

private theorem micStencil_entry_offdiag {n : ℕ} {i j : MICNode n} (hij : i ≠ j) :
    Chapter07.squareP1StiffnessStencil n i j =
      - micUpperX n i j - micUpperY n i j - micUpperX n j i - micUpperY n j i := by
  rw [micStencil_eq]
  simp [hij]

private def micLinearIndex (n : ℕ) : MICNode n ≃ Fin (n * n) :=
  finProdFinEquiv

/-- Positive-diagonal Cholesky factor of the modified five-point preconditioner. -/
def poissonMICLowerFactor (n : ℕ) : Matrix (MICNode n) (MICNode n) ℝ :=
  (diagonal (micPivotGrid n) - micUpperX n - micUpperY n)ᵀ *
    diagonal (fun p => (Real.sqrt (micPivotGrid n p))⁻¹)

/-- The positive-coordinate lower factor reconstructs the modified preconditioner. -/
theorem poissonMICLowerFactor_gram (n : ℕ) :
    poissonMICLowerFactor n * (poissonMICLowerFactor n)ᵀ = poissonMIC n := by
  let F := diagonal (micPivotGrid n) - micUpperX n - micUpperY n
  let D := diagonal (fun p => (Real.sqrt (micPivotGrid n p))⁻¹)
  change Fᵀ * D * (Fᵀ * D)ᵀ = _
  have hd : Dᵀ = D := diagonal_transpose _
  rw [transpose_mul, transpose_transpose, hd, Matrix.mul_assoc _ _ (D * F),
    ← Matrix.mul_assoc D D F]
  unfold D
  rw [diagonal_mul_diagonal, ← Matrix.mul_assoc]
  change Fᵀ * diagonal _ * F = Fᵀ * diagonal _ * F
  congr 3
  funext p
  rw [← mul_inv, Real.mul_self_sqrt (micPivotGrid_pos p).le]

private theorem poissonMICLowerFactor_diag {n : ℕ} (p : MICNode n) :
    poissonMICLowerFactor n p p = Real.sqrt (micPivotGrid n p) := by
  have h := Real.mul_self_sqrt (micPivotGrid_pos p).le
  rw [poissonMICLowerFactor, mul_diagonal, transpose_apply]
  change ((diagonal (micPivotGrid n)) p p - micUpperX n p p - micUpperY n p p) * _ = _
  rw [diagonal_apply_eq]
  have hx : micUpperX n p p = 0 := by simp [micUpperX]
  have hy : micUpperY n p p = 0 := by simp [micUpperY, micUpperX]
  rw [hx, hy, sub_zero, sub_zero]
  calc
    _ = (Real.sqrt (micPivotGrid n p) * Real.sqrt (micPivotGrid n p)) *
        (Real.sqrt (micPivotGrid n p))⁻¹ := congrArg (fun a : ℝ => a * _) h.symm
    _ = _ := by
      rw [mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.2 (micPivotGrid_pos p)).ne', mul_one]

private theorem micUpper_eq_zero_of_order {n : ℕ} {i j : MICNode n}
    (h : micLinearIndex n j ≤ micLinearIndex n i) :
    micUpperX n i j = 0 ∧ micUpperY n i j = 0 := by
  have hn : ¬ micLinearIndex n i < micLinearIndex n j := not_lt_of_ge h
  rcases i with ⟨i, k⟩
  rcases j with ⟨j, l⟩
  change ¬finProdFinEquiv (i, k) < finProdFinEquiv (j, l) at hn
  rw [finProdFinEquiv_lt_finProdFinEquiv_iff] at hn
  constructor
  · have h₁ : ¬ i.val + 1 = j.val := fun h₁ => hn (Or.inl (show i.val < j.val by omega))
    simp [micUpperX, h₁]
  · have h₂ : ¬ (k.val + 1 = l.val ∧ i = j) :=
      fun h₂ => hn (Or.inr ⟨h₂.2, show k.val < l.val by omega⟩)
    simp [micUpperY, micUpperX, h₂]

private theorem micLowerFactor_eq_zero_of_drop {n : ℕ} {i j : MICNode n}
    (hij : i ≠ j) (ha : Chapter07.squareP1StiffnessStencil n i j = 0) :
    poissonMICLowerFactor n i j = 0 := by
  have h := (micStencil_entry_offdiag hij).symm.trans ha
  have hx (p q : MICNode n) : 0 ≤ micUpperX n p q := by
    simp only [micUpperX, Matrix.of_apply]
    split <;> norm_num
  have hy (p q : MICNode n) : 0 ≤ micUpperY n p q := hx p.swap q.swap
  have hx0 : micUpperX n j i = 0 := by linarith [hx i j, hx j i, hy i j, hy j i]
  have hy0 : micUpperY n j i = 0 := by linarith [hx i j, hx j i, hy i j, hy j i]
  rw [poissonMICLowerFactor, mul_diagonal, transpose_apply]
  change ((diagonal (micPivotGrid n)) j i - micUpperX n j i - micUpperY n j i) * _ = 0
  rw [Matrix.diagonal_apply_ne _ hij.symm, hx0, hy0, sub_zero, sub_zero, zero_mul]

private theorem micOffdiag_preserved {n : ℕ} {i j : MICNode n}
    (hij : i ≠ j) (ha : Chapter07.squareP1StiffnessStencil n i j ≠ 0) :
    poissonMIC n i j = Chapter07.squareP1StiffnessStencil n i j := by
  have hm : i.1 = j.1 ∨ i.2 = j.2 := by
    by_contra h
    push Not at h
    apply ha
    rw [micStencil_entry_offdiag hij]
    simp [micUpperX, micUpperY, h.1, h.2, Ne.symm h.1, Ne.symm h.2]
  have hz := micDroppedMatrix_offdiag_zero hij hm
  rw [← micDroppedMatrix_eq] at hz
  exact ((sub_eq_zero.mp hz : _ = _)).symm

/-- With the natural positional index, the library's modified IC(0) recurrence
returns the five-point square factor analyzed here, without pivot breakdown. -/
theorem modifiedIC0Factor_square_poisson (n : ℕ) :
    let e := (finProdFinEquiv : MICNode n ≃ Fin (n * n)).symm
    modifiedIC0Factor ((Chapter07.squareP1StiffnessStencil n).submatrix e e) =
      .ok ((poissonMICLowerFactor n).submatrix e e) := by
  intro e
  let A := Chapter07.squareP1StiffnessStencil n
  let G := poissonMICLowerFactor n
  let M := poissonMIC n
  have hGram : ic0PreconditionerMatrix (G.submatrix e e) = M.submatrix e e := by
    rw [ic0PreconditionerMatrix, transpose_submatrix, submatrix_mul_equiv _ _ _ e,
      poissonMICLowerFactor_gram]
  have hA : (A.submatrix e e).IsSymm := by
    unfold Matrix.IsSymm
    ext i j
    exact (micStencil_posDef n).1.isSymm.apply (e i) (e j)
  apply modifiedIC0Factor_eq_of_spec hA
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro i j hij
      have hlt : (i : Fin (n * n)) < j := hij
      have hij' : e i ≠ e j := fun hf => hlt.ne (e.injective hf)
      have hle : micLinearIndex n (e i) ≤ micLinearIndex n (e j) := by
        change finProdFinEquiv (finProdFinEquiv.symm i) ≤
          finProdFinEquiv (finProdFinEquiv.symm j)
        simpa only [Equiv.apply_symm_apply] using hlt.le
      obtain ⟨hx, hy⟩ := micUpper_eq_zero_of_order hle
      rw [submatrix_apply, poissonMICLowerFactor, mul_diagonal, transpose_apply]
      change ((diagonal (micPivotGrid n)) (e j) (e i) -
        micUpperX n (e j) (e i) - micUpperY n (e j) (e i)) * _ = 0
      rw [Matrix.diagonal_apply_ne _ hij'.symm, hx, hy, sub_zero, sub_zero, zero_mul]
    · intro i j hij
      change A (e i) (e j) = 0 ∧ i ≠ j at hij
      exact micLowerFactor_eq_zero_of_drop (fun hf => hij.2 (e.injective hf)) hij.1
    · intro i j hij ha
      rw [hGram]
      exact micOffdiag_preserved (fun hf => hij (e.injective hf)) (fun hf => ha ⟨hf, hij⟩)
    · rw [hGram, submatrix_mulVec_equiv _ _ _ e, submatrix_mulVec_equiv _ _ _ e]
      change (M *ᵥ 1) ∘ e = (A *ᵥ 1) ∘ e
      rw [poissonMIC_mulVec_one]
  · intro i
    rw [submatrix_apply, poissonMICLowerFactor_diag]
    exact Real.sqrt_pos.2 (micPivotGrid_pos (e i))

/-- The real pencil eigenvalues of the square-grid modified IC(0) preconditioner
are bounded below by one and above by $2n$. -/
theorem poissonMIC_pencilEigenvalues_interval {n : ℕ} (hn : 0 < n) :
    let A := Chapter07.squareP1StiffnessStencil n
    let hM := poissonMIC_posDef hn
    let hA : A.IsHermitian := (micStencil_posDef n).1
    ∀ i, pencilEigenvalues hA hM i ∈ Set.Icc 1 (2 * (n : ℝ)) := by
  intro A hM hA i
  let M := poissonMIC n
  let t := pencilEigenvalues hA hM i
  have hm : t ∈ pencilSpectrum A M := by
    rw [pencilSpectrum_eq_range_pencilEigenvalues hA hM]
    exact ⟨i, rfl⟩
  obtain ⟨v, hv, he⟩ := (mem_pencilSpectrum_iff_exists A M t).mp hm
  have hvM : 0 < v ⬝ᵥ (M *ᵥ v) := by
    simpa only [star_trivial] using hM.dotProduct_mulVec_pos hv
  have hq : v ⬝ᵥ (A *ᵥ v) = t * (v ⬝ᵥ (M *ᵥ v)) := by
    rw [he, dotProduct_smul, smul_eq_mul]
  obtain ⟨hlo, hhi⟩ := poissonMIC_quadratic_bounds hn v
  change (2 * (n : ℝ))⁻¹ * (v ⬝ᵥ (A *ᵥ v)) ≤ v ⬝ᵥ (M *ᵥ v) at hlo
  change v ⬝ᵥ (M *ᵥ v) ≤ v ⬝ᵥ (A *ᵥ v) at hhi
  have hupper := (inv_mul_le_iff₀ (by positivity : 0 < 2 * (n : ℝ))).mp hlo
  rw [hq] at hupper hhi
  refine ⟨?_, (mul_le_mul_iff_left₀ hvM).mp hupper⟩
  exact (mul_le_mul_iff_left₀ hvM).mp (by simpa only [one_mul] using hhi)

private theorem micCard_pos {n : ℕ} (hn : 0 < n) : 0 < Fintype.card (MICNode n) := by
  rw [Fintype.card_prod, Fintype.card_fin]
  exact Nat.mul_pos hn hn

/-- The ratio of the largest to the smallest modified IC(0) eigenvalue is at most
$2n$. For the unit square this is at most $2/h$, where $h=1/(n+1)$. -/
theorem poissonMIC_spectralCondition_le {n : ℕ} (hn : 0 < n) :
    let A := Chapter07.squareP1StiffnessStencil n
    let hM := poissonMIC_posDef hn
    let hA : A.IsHermitian := (micStencil_posDef n).1
    let N := Fintype.card (MICNode n)
    pencilEigenvalues hA hM ⟨0, micCard_pos hn⟩ /
        pencilEigenvalues hA hM ⟨N - 1, Nat.sub_lt (micCard_pos hn) Nat.one_pos⟩
      ≤ 2 * (n : ℝ) := by
  intro A hM hA N
  have hlo := (poissonMIC_pencilEigenvalues_interval hn
    ⟨N - 1, Nat.sub_lt (micCard_pos hn) Nat.one_pos⟩).1
  have hhi := (poissonMIC_pencilEigenvalues_interval hn ⟨0, micCard_pos hn⟩).2
  have htwo : 0 ≤ 2 * (n : ℝ) := by positivity
  apply (div_le_iff₀ (zero_lt_one.trans_le hlo)).mpr
  exact hhi.trans (le_mul_of_one_le_right htwo hlo)

end

end ElmanSilvesterWathen.Chapter02
