/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter01.Section03

/-!
# Ye, Section 6.2: Homogeneous linear feasibility and its Phase I program

This module sets up Section 6.2 of [ye1997interior], the random-problem analysis of the
homogeneous feasibility problem
$$Ax = 0, \quad x \ge 0, \quad x \ne 0 \qquad (6.5)$$
and its alternative $s = -A^T y \ge 0$, $s \ne 0$ (6.11). The problem is solved through the Phase I
linear program (6.6), which adds the column $-Ae$ and the normalization $e^T x = 1$. The module
proves the correspondence between (6.5) and a zero Phase I value, Farkas' alternative, the
strictly feasible standard start, and the certificate given by a positive dual objective.

## Main definitions

* Equation (6.5), `Ye.homogeneousLinearFeasibility`: a nonzero nonnegative kernel vector exists.
* Equation (6.6), `Ye.homogeneousFeasibilityLP`: the Phase I linear program.
* Equation (6.11), `Ye.dualHomogeneousFeasibility`: a nonzero nonnegative vector in the range of
  $-A^T$ exists.
-/

open Matrix Set
open scoped Matrix

namespace Ye

variable {m n : Type*} [Fintype m] [Fintype n]

/-- Equation (6.5). Find a nonzero nonnegative vector in the kernel. -/
def homogeneousLinearFeasibility (A : Matrix m n ℝ) : Prop :=
  ∃ x : n → ℝ, A *ᵥ x = 0 ∧ 0 ≤ x ∧ x ≠ 0

/-- Equation (6.11). Find a nonzero nonnegative vector in the range of
the transposed matrix. -/
def dualHomogeneousFeasibility (A : Matrix m n ℝ) : Prop :=
  ∃ y : m → ℝ, 0 ≤ Aᵀ *ᵥ y ∧ Aᵀ *ᵥ y ≠ 0

/-- Equation (6.6). The extra column is `-A e`, the extra row sets the
original coordinates to sum to one, and the cost is the extra coordinate. -/
def homogeneousFeasibilityLP (A : Matrix m n ℝ) : LinearProgram (Option m) (Option n) where
  A
    | none, none => 0
    | none, some _ => 1
    | some i, none => -(A *ᵥ (fun _ ↦ 1)) i
    | some i, some j => A i j
  b
    | none => 1
    | some _ => 0
  c
    | none => 1
    | some _ => 0

omit [Fintype m] in
/-- The Phase I program has objective value given by its added coordinate. -/
theorem homogeneousFeasibilityLP_primalObjective (A : Matrix m n ℝ) (x : Option n → ℝ) :
    (homogeneousFeasibilityLP A).primalObjective x = x none := by
  simp [LinearProgram.primalObjective, dotProduct, Fintype.sum_option, homogeneousFeasibilityLP]

/-- The dual objective is the multiplier on the normalization equation. -/
theorem homogeneousFeasibilityLP_dualObjective (A : Matrix m n ℝ)
    (ys : (Option m → ℝ) × (Option n → ℝ)) :
    (homogeneousFeasibilityLP A).dualObjective ys = ys.1 none := by
  simp [LinearProgram.dualObjective, dotProduct, Fintype.sum_option, homogeneousFeasibilityLP]

omit [Fintype m] in
/-- The augmented primal constraints are precisely Equation (6.6). -/
theorem homogeneousFeasibilityLP_primalFeasible_iff (A : Matrix m n ℝ) {x : Option n → ℝ} :
    x ∈ (homogeneousFeasibilityLP A).primalFeasible ↔
      A *ᵥ (fun j ↦ x (some j)) = x none • (A *ᵥ (fun _ ↦ 1)) ∧
        (∑ j : n, x (some j)) = 1 ∧ 0 ≤ x := by
  rw [LinearProgram.mem_primalFeasible]
  constructor
  · rintro ⟨h, hx⟩
    refine ⟨funext (fun i ↦ ?_), ?_, hx⟩
    · have hi := congrFun h (some i)
      simp only [mulVec, dotProduct, Fintype.sum_option, homogeneousFeasibilityLP] at hi
      change (∑ j : n, A i j * x (some j)) = x none * (∑ j : n, A i j * 1)
      nlinarith only [hi]
    · simpa [mulVec, dotProduct, Fintype.sum_option, homogeneousFeasibilityLP] using
        congrFun h none
  · rintro ⟨h, hsum, hx⟩
    refine ⟨funext (fun i ↦ ?_), hx⟩
    cases i with
    | none => simpa [mulVec, dotProduct, Fintype.sum_option, homogeneousFeasibilityLP] using hsum
    | some i =>
      have hi : (∑ j : n, A i j * x (some j)) = x none * (∑ j : n, A i j * 1) :=
        congrFun h i
      simp only [mulVec, dotProduct, Fintype.sum_option, homogeneousFeasibilityLP]
      nlinarith only [hi]

/-- The augmented dual constraints give the displayed slack formulas in
Equation (6.7). -/
theorem homogeneousFeasibilityLP_dualFeasible_iff (A : Matrix m n ℝ)
    {y : Option m → ℝ} {s : Option n → ℝ} :
    (y, s) ∈ (homogeneousFeasibilityLP A).dualFeasible ↔
      (∀ j : n, s (some j) = -(Aᵀ *ᵥ (fun i ↦ y (some i))) j - y none) ∧
      s none = 1 + (A *ᵥ (fun _ ↦ 1)) ⬝ᵥ (fun i ↦ y (some i)) ∧ 0 ≤ s := by
  have hsome (j : n) : ((homogeneousFeasibilityLP A).Aᵀ *ᵥ y) (some j) =
      y none + (Aᵀ *ᵥ (fun i ↦ y (some i))) j := by
    change (∑ i : Option m, (homogeneousFeasibilityLP A).A i (some j) * y i) = _
    rw [Fintype.sum_option]
    change 1 * y none + (∑ i : m, A i j * y (some i)) = _
    rw [one_mul]
    rfl
  have hnone : ((homogeneousFeasibilityLP A).Aᵀ *ᵥ y) none =
      -((A *ᵥ (fun _ ↦ 1)) ⬝ᵥ (fun i ↦ y (some i))) := by
    change (∑ i : Option m, (homogeneousFeasibilityLP A).A i none * y i) = _
    rw [Fintype.sum_option]
    change 0 * y none + (∑ i : m, -(A *ᵥ (fun _ ↦ 1)) i * y (some i)) = _
    simp only [zero_mul, zero_add, neg_mul, Finset.sum_neg_distrib, dotProduct]
  rw [LinearProgram.mem_dualFeasible]
  constructor
  · rintro ⟨h, hs⟩
    refine ⟨fun j ↦ ?_, ?_, hs⟩
    · have hj : ((homogeneousFeasibilityLP A).Aᵀ *ᵥ y) (some j) + s (some j) = 0 :=
        congrFun h (some j)
      rw [hsome] at hj
      linarith only [hj]
    · have hz : ((homogeneousFeasibilityLP A).Aᵀ *ᵥ y) none + s none = 1 := congrFun h none
      rw [hnone] at hz
      linarith only [hz]
  · rintro ⟨h, hz, hs⟩
    refine ⟨funext (fun j ↦ ?_), hs⟩
    cases j with
    | none =>
        change ((homogeneousFeasibilityLP A).Aᵀ *ᵥ y) none + s none = 1
        rw [hnone]
        linarith only [hz]
    | some j =>
        change ((homogeneousFeasibilityLP A).Aᵀ *ᵥ y) (some j) + s (some j) = 0
        rw [hsome]
        linarith only [h j]

omit [Fintype m] in
/-- A nonnegative nonzero vector can be normalized so that its coordinates sum to one. -/
theorem homogeneousLinearFeasibility_iff_normalized (A : Matrix m n ℝ) :
    homogeneousLinearFeasibility A ↔
      ∃ x : n → ℝ, A *ᵥ x = 0 ∧ 0 ≤ x ∧ (∑ i, x i) = 1 := by
  constructor
  · rintro ⟨x, hAx, hx, hne⟩
    let r := ∑ i, x i
    have hr : 0 < r := by
      apply lt_of_le_of_ne (Finset.sum_nonneg (fun j _ ↦ hx j))
      intro h
      have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ hx j)).mp h.symm
      exact hne (funext (fun j ↦ hz j (Finset.mem_univ j)))
    refine ⟨r⁻¹ • x, ?_, fun i ↦ mul_nonneg (inv_nonneg.mpr hr.le) (hx i), ?_⟩
    · rw [mulVec_smul, hAx, smul_zero]
    · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
      exact inv_mul_cancel₀ hr.ne'
  · rintro ⟨x, hAx, hx, hsum⟩
    refine ⟨x, hAx, hx, ?_⟩
    rintro rfl
    simp at hsum

omit [Fintype m] in
/-- A normalized feasible kernel vector exists exactly when the Phase I
program has an attained objective value of zero. -/
theorem homogeneousLinearFeasibility_iff_phaseOne_zero (A : Matrix m n ℝ) :
    homogeneousLinearFeasibility A ↔
      ∃ x ∈ (homogeneousFeasibilityLP A).primalFeasible,
        (homogeneousFeasibilityLP A).primalObjective x = 0 := by
  rw [homogeneousLinearFeasibility_iff_normalized]
  constructor
  · rintro ⟨x, hAx, hx, hsum⟩
    let w : Option n → ℝ := fun i ↦ i.elim 0 x
    refine ⟨w, (homogeneousFeasibilityLP_primalFeasible_iff A).2 ⟨?_, hsum, ?_⟩, ?_⟩
    · simp [w, hAx]
    · intro i
      cases i with
      | none => exact le_rfl
      | some i => exact hx i
    · rw [homogeneousFeasibilityLP_primalObjective]
      rfl
  · rintro ⟨x, hx, hz⟩
    rw [homogeneousFeasibilityLP_primalObjective] at hz
    obtain ⟨hAx, hsum, hx⟩ := (homogeneousFeasibilityLP_primalFeasible_iff A).1 hx
    rw [hz, zero_smul] at hAx
    exact ⟨fun i ↦ x (some i), hAx, fun i ↦ hx (some i), hsum⟩

/-- Farkas’ alternative for the homogeneous feasibility system. -/
theorem not_homogeneousLinearFeasibility_iff_positive_dual (A : Matrix m n ℝ) :
    ¬ homogeneousLinearFeasibility A ↔ ∃ y : m → ℝ, ∀ i, 0 < (Aᵀ *ᵥ y) i := by
  constructor
  · intro h
    let c : n → ℝ := fun _ ↦ -1
    have hf : ∀ x : n → ℝ, A *ᵥ x = 0 → 0 ≤ x → 0 ≤ c ⬝ᵥ x := by
      intro x hAx hx
      have he : x = 0 := by
        by_contra hx'
        exact h ⟨x, hAx, hx, hx'⟩
      simp [he]
    obtain ⟨y, hy⟩ := (farkas_inequality_theorem_1_10 A c).2 hf
    refine ⟨-y, fun i ↦ ?_⟩
    have hi : (Aᵀ *ᵥ y) i ≤ -1 := hy i
    rw [mulVec_neg]
    change 0 < -(Aᵀ *ᵥ y) i
    linarith only [hi]
  · rintro ⟨y, hy⟩ ⟨x, hAx, hx, hne⟩
    have hdot : x ⬝ᵥ (Aᵀ *ᵥ y) = 0 := by
      rw [dotProduct_transpose_mulVec, hAx, dotProduct_zero]
    have hi : ∃ j, 0 < x j := by
      by_contra! h
      exact hne (funext (fun j ↦ le_antisymm (h j) (hx j)))
    obtain ⟨j, hj⟩ := hi
    have ht : 0 < x ⬝ᵥ (Aᵀ *ᵥ y) := by
      unfold dotProduct
      exact Finset.sum_pos' (fun i _ ↦ mul_nonneg (hx i) (hy i).le)
        ⟨j, Finset.mem_univ j, mul_pos hj (hy j)⟩
    rw [hdot] at ht
    exact (lt_irrefl 0) ht

/-- The standard strictly feasible Phase I start uses `1/n` for every
primal coordinate, zero original multipliers, and normalization multiplier `-1`. -/
theorem homogeneousFeasibilityLP_standardStart (A : Matrix m n ℝ) [Nonempty n] :
    (fun _ ↦ (Fintype.card n : ℝ)⁻¹) ∈ (homogeneousFeasibilityLP A).primalInterior ∧
    (fun i ↦ i.elim (-1) 0, fun _ ↦ 1) ∈ (homogeneousFeasibilityLP A).dualInterior := by
  have hn : 0 < (Fintype.card n : ℝ) := by exact_mod_cast Fintype.card_pos
  let t := (Fintype.card n : ℝ)⁻¹
  have ht : 0 < t := inv_pos.mpr hn
  refine ⟨?_, ?_⟩
  · apply (LinearProgram.mem_primalInterior _).2
    refine ⟨((LinearProgram.mem_primalFeasible _).1 ?_).1, fun _ ↦ ht⟩
    have hf : (fun _ : n ↦ t) = t • (fun _ : n ↦ (1 : ℝ)) := by
      funext i
      change t = t * 1
      rw [mul_one]
    have hm : A *ᵥ (fun _ : n ↦ t) = t • (A *ᵥ (fun _ ↦ 1)) := by
      conv_lhs => rw [hf, mulVec_smul]
    apply (homogeneousFeasibilityLP_primalFeasible_iff A).2
    refine ⟨hm, ?_, fun _ ↦ ht.le⟩
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ hn.ne'
  · apply (LinearProgram.mem_dualInterior _).2
    refine ⟨((LinearProgram.mem_dualFeasible _).1 ?_).1, fun _ ↦ zero_lt_one⟩
    apply (homogeneousFeasibilityLP_dualFeasible_iff A).2
    refine ⟨?_, ?_, fun _ ↦ zero_le_one⟩
    · intro j
      change (1 : ℝ) = -(Aᵀ *ᵥ (0 : m → ℝ)) j - (-1)
      simp
    · change (1 : ℝ) = 1 + (A *ᵥ (fun _ ↦ 1)) ⬝ᵥ (0 : m → ℝ)
      rw [dotProduct_zero, add_zero]

/-- Both feasible interiors of the Phase I program are nonempty. -/
theorem homogeneousFeasibilityLP_exists_strict (A : Matrix m n ℝ) [Nonempty n] :
    (homogeneousFeasibilityLP A).primalInterior.Nonempty ∧
    (homogeneousFeasibilityLP A).dualInterior.Nonempty :=
  ⟨⟨_, (homogeneousFeasibilityLP_standardStart A).1⟩,
    ⟨_, (homogeneousFeasibilityLP_standardStart A).2⟩⟩

omit [Fintype m] in
/-- If the original matrix has independent rows, so does the Phase I matrix. -/
theorem homogeneousFeasibilityLP_linearIndependent [Finite m] (A : Matrix m n ℝ) [Nonempty n]
    (hA : LinearIndependent ℝ A) : LinearIndependent ℝ (homogeneousFeasibilityLP A).A := by
  let : Fintype m := Fintype.ofFinite m
  let P := homogeneousFeasibilityLP A
  have hker (y : Option m → ℝ) (hy : P.Aᵀ *ᵥ y = 0) : y = 0 := by
    have hdual : (y, P.c) ∈ P.dualFeasible :=
      ⟨by rw [hy, zero_add], fun i ↦ by cases i <;> norm_num [P, homogeneousFeasibilityLP]⟩
    obtain ⟨h, hn, _⟩ := (homogeneousFeasibilityLP_dualFeasible_iff A).1 hdual
    have hs (j : n) : (Aᵀ *ᵥ (fun i ↦ y (some i))) j = -y none := by
      have hj := h j
      change 0 = -(Aᵀ *ᵥ (fun i ↦ y (some i))) j - y none at hj
      linarith only [hj]
    change 1 = 1 + (A *ᵥ (fun _ ↦ 1)) ⬝ᵥ (fun i ↦ y (some i)) at hn
    have hd : (A *ᵥ (fun _ ↦ 1)) ⬝ᵥ (fun i ↦ y (some i)) = 0 := by linarith only [hn]
    rw [dotProduct_comm, ← dotProduct_transpose_mulVec,
      show Aᵀ *ᵥ (fun i ↦ y (some i)) = fun _ ↦ -y none from funext hs] at hd
    simp only [dotProduct, one_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hd
    have hc : (Fintype.card n : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    have hy₀ : y none = 0 := neg_eq_zero.mp ((mul_eq_zero.mp hd).resolve_left hc)
    have hinj : Function.Injective (fun u : m → ℝ ↦ Aᵀ *ᵥ u) := by
      simpa only [Matrix.mulVec_transpose] using Matrix.vecMul_injective_iff.2 hA
    have hyS : (fun i ↦ y (some i)) = (0 : m → ℝ) := by
      apply hinj
      change Aᵀ *ᵥ (fun i ↦ y (some i)) = Aᵀ *ᵥ (0 : m → ℝ)
      rw [Matrix.mulVec_zero]
      exact funext (fun j ↦ by simp [hs, hy₀])
    funext i
    cases i with
    | none => exact hy₀
    | some j => exact congrFun hyS j
  change LinearIndependent ℝ (Matrix.row P.A)
  apply Matrix.vecMul_injective_iff.1
  intro y z hyz
  have ht : P.Aᵀ *ᵥ y = P.Aᵀ *ᵥ z := by
    simpa only [Matrix.mulVec_transpose] using hyz
  exact sub_eq_zero.mp (hker (y - z) (by rw [Matrix.mulVec_sub, ht, sub_self]))

/-- Any positive dual objective in Phase I certifies infeasibility of
the original homogeneous system through its unaugmented multiplier. -/
theorem homogeneousFeasibilityLP_positiveDual_certificate (A : Matrix m n ℝ)
    {y : Option m → ℝ} {s : Option n → ℝ}
    (h : (y, s) ∈ (homogeneousFeasibilityLP A).dualFeasible) (hy : 0 < y none) :
    ∀ j, 0 < (Aᵀ *ᵥ (fun i ↦ -y (some i))) j := by
  obtain ⟨hs, _, hnn⟩ := (homogeneousFeasibilityLP_dualFeasible_iff A).1 h
  intro j
  have hj : 0 ≤ s (some j) := hnn (some j)
  change 0 < (Aᵀ *ᵥ -(fun i ↦ y (some i))) j
  rw [Matrix.mulVec_neg]
  change 0 < -(Aᵀ *ᵥ (fun i ↦ y (some i))) j
  linarith only [hj, hs j, hy]

end Ye
