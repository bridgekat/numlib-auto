/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter01.Section03
import NumlibSurface.Texts.Ye.Chapter01.Section05

/-!
# Ye, Section 10.1: Presolver

This module formalizes the presolve rules of Section 10.1 of [ye1997interior] as exact identities of
feasible sets and objectives. Zero rows and singleton equations are removed, a zero column either
certifies an unbounded descent ray or is fixed at zero, a row on a box $0 \le x \le u$ is bounded by
the sums (10.1)–(10.2) of its negative and positive contributions, and invertible row
transformations (10.3) and dependent rows preserve the feasible set. A certified reduction comes
with postsolve maps that recover optima and infeasibility certificates of the original LP.

## Main definitions

* `Ye.PresolveReduction`: a certified reduction with primal and dual postsolve maps.
* Equation (10.1), `Ye.presolveBoxLower` and `Ye.presolveBoxUpper`: the bounds of a row on a box.

## Main results

* `Ye.presolveSingletonRow`, `Ye.presolveZeroColumn`, `Ye.presolveDependentRow`: the presolve rules.
* `Ye.presolveBoxInequality` and `Ye.presolveBoxInequality_feasible`: redundancy and feasibility of
  a row inequality on a box.

## Deviations from the source

* **§10.1, box bounds** (typo). The infeasibility test compares the right-hand side with the lower
  bound $\underline b_i$; the printed comparisons have lost their bars. See
  `Ye.presolveBoxInequality_feasible`.
-/

namespace Ye

open Matrix Set

variable {m n : Type*} [Fintype n]

/-- The reduced LP obtained by omitting one constraint row. -/
def presolveDropRow (P : LinearProgram m n) (i : m) : LinearProgram {r : m // r ≠ i} n :=
  ⟨P.A.submatrix Subtype.val id, P.b ∘ Subtype.val, P.c⟩

/-- **§10.1** of [ye1997interior]. An all-zero row is redundant when its right-hand
side is zero. Otherwise no point satisfies the original constraints. -/
theorem presolveZeroRow (P : LinearProgram m n) (i : m) (hzero : ∀ j, P.A i j = 0) :
    P.primalFeasible = {x ∈ (presolveDropRow P i).primalFeasible | P.b i = 0} := by
  classical
  ext x
  have hz : (P.A *ᵥ x) i = 0 := by simp [Matrix.mulVec, dotProduct, hzero]
  constructor
  · intro hx
    refine ⟨⟨funext fun r ↦ congrFun hx.1 r.val, hx.2⟩, ?_⟩
    exact (congrFun hx.1 i).symm.trans hz
  · rintro ⟨hx, hb⟩
    refine ⟨funext fun r ↦ ?_, hx.2⟩
    by_cases hr : r = i
    · subst r
      exact hz.trans hb.symm
    · exact congrFun hx.1 ⟨r, hr⟩

/-- Substitute the fixed variable in a singleton equation, then omit its row and column.
The cost of that fixed variable is a constant offset outside the reduced objective. -/
noncomputable def presolveSingletonReduced (P : LinearProgram m n) (i : m) (j : n) :
    LinearProgram {r : m // r ≠ i} {k : n // k ≠ j} :=
  ⟨P.A.submatrix Subtype.val Subtype.val, P.A.pivotRhs P.b i j, P.c ∘ Subtype.val⟩

/-- **§10.1** of [ye1997interior]. A singleton equation fixes its lone variable.
Feasibility is equivalent to assigning the required nonnegative value and
satisfying the reduced program after substitution. -/
theorem presolveSingletonRow [DecidableEq n] (P : LinearProgram m n) (i : m) (j : n)
    (hp : P.A i j ≠ 0) (hzero : ∀ k, k ≠ j → P.A i k = 0) (x : n → ℝ) :
    x ∈ P.primalFeasible ↔
      x j = P.b i / P.A i j ∧ 0 ≤ x j ∧
        (fun k : {k : n // k ≠ j} ↦ x k.val) ∈ (presolveSingletonReduced P i j).primalFeasible := by
  have hrow : (P.A *ᵥ x) i = P.A i j * x j := by
    rw [Matrix.mulVec_apply, dotProduct]
    exact Finset.sum_eq_single j (fun k _ hk ↦ by simp [hzero k hk]) (by simp)
  have hfix : (P.A *ᵥ x) i = P.b i ↔ x j = P.b i / P.A i j := by
    rw [hrow, eq_div_iff hp, mul_comm (P.A i j)]
  have hA : (gaussianPivot P.A P.b i j).1 = (presolveSingletonReduced P i j).A := by
    ext r k
    simp [gaussianPivot, presolveSingletonReduced, Matrix.pivotComplement, hzero _ k.property]
  have hsys := gaussianPivot_equivalent P.A P.b x i j hp
  rw [hfix, hA] at hsys
  change (P.A *ᵥ x = P.b ∧ 0 ≤ x) ↔ _
  rw [hsys]
  constructor
  · rintro ⟨⟨hj, hred⟩, hpos⟩
    exact ⟨hj, hpos j, ⟨hred, fun k ↦ hpos k.val⟩⟩
  · rintro ⟨hj, hpos, hred⟩
    refine ⟨⟨hj, hred.1⟩, fun k ↦ ?_⟩
    by_cases hk : k = j
    · rwa [hk]
    · exact hred.2 ⟨k, hk⟩

/-- A singleton row requiring a negative coordinate is an infeasibility certificate. -/
theorem presolveSingletonRow_eq_empty_of_neg (P : LinearProgram m n)
    (i : m) (j : n) (hp : P.A i j ≠ 0) (hzero : ∀ k, k ≠ j → P.A i k = 0)
    (hneg : P.b i / P.A i j < 0) : P.primalFeasible = ∅ := by
  classical
  apply not_nonempty_iff_eq_empty.mp
  rintro ⟨x, hx⟩
  obtain ⟨he, hpos, _⟩ := (presolveSingletonRow P i j hp hzero x).mp hx
  exact hneg.not_ge (he ▸ hpos)

/-- **§10.1** of [ye1997interior]. A zero column with negative cost yields a primal
descent ray from every feasible point. For nonnegative cost, zeroing that coordinate
preserves feasibility and cannot increase the objective. -/
theorem presolveZeroColumn (P : LinearProgram m n) (j : n)
    (hzero : ∀ i, P.A i j = 0) :
    (P.c j < 0 → P.primalFeasible.Nonempty →
      ∀ r : ℝ, ∃ x ∈ P.primalFeasible, P.primalObjective x < r) ∧
    (0 ≤ P.c j → ∀ x ∈ P.primalFeasible,
      ∃ z ∈ P.primalFeasible, z j = 0 ∧ P.primalObjective z ≤ P.primalObjective x) := by
  classical
  let e : n → ℝ := Pi.single j 1
  have hA : P.A *ᵥ e = 0 := by
    ext i
    rw [show P.A *ᵥ e = P.A.col j from Matrix.mulVec_single_one _ _]
    exact hzero i
  have hobj : P.c ⬝ᵥ e = P.c j := dotProduct_single_one _ _
  constructor
  · rintro hc ⟨x₀, hx₀⟩ r
    let t := max 0 ((r - P.primalObjective x₀) / P.c j + 1)
    let x := x₀ + t • e
    have ht : 0 ≤ t := le_max_left _ _
    have he : 0 ≤ e := by simp [e, Pi.single_nonneg]
    have hx : x ∈ P.primalFeasible := by
      refine ⟨?_, add_nonneg hx₀.2 (smul_nonneg ht he)⟩
      change P.A *ᵥ (x₀ + t • e) = P.b
      simp [mulVec_add, mulVec_smul, hA, hx₀.1]
    refine ⟨x, hx, ?_⟩
    change P.c ⬝ᵥ (x₀ + t • e) < r
    rw [dotProduct_add, dotProduct_smul, hobj, smul_eq_mul]
    have hle := mul_le_mul_of_nonpos_right (le_max_right (0 : ℝ)
      ((r - P.primalObjective x₀) / P.c j + 1)) hc.le
    rw [add_mul, div_mul_cancel₀ _ hc.ne, one_mul] at hle
    change P.primalObjective x₀ + t * P.c j < r
    linarith only [hle, hc]
  · intro hc x hx
    let z := x - x j • e
    have hz : z ∈ P.primalFeasible := by
      refine ⟨?_, fun k ↦ ?_⟩
      · change P.A *ᵥ (x - x j • e) = P.b
        simp [mulVec_sub, mulVec_smul, hA, hx.1]
      · by_cases hk : k = j
        · subst k
          simp [z, e]
        · simpa [z, e, Pi.single_apply, hk] using hx.2 k
    refine ⟨z, hz, by simp [z, e], ?_⟩
    change P.c ⬝ᵥ (x - x j • e) ≤ P.c ⬝ᵥ x
    rw [dotProduct_sub, dotProduct_smul, hobj, smul_eq_mul]
    exact sub_le_self _ (mul_nonneg (hx.2 j) hc)

/-- **§10.1** of [ye1997interior]. A certified reduction supplies primal and dual
postsolve maps and a common constant objective offset. It also reflects primal feasibility. -/
structure PresolveReduction {m n : Type*} [Fintype m] [Fintype n] (P : LinearProgram m n)
    (r k : Type*) [Fintype r] [Fintype k] where
  /-- The reduced program. -/
  reduced : LinearProgram r k
  /-- Recover an original primal point. -/
  liftPrimal : (k → ℝ) → n → ℝ
  /-- Recover an original equality multiplier and slack pair. -/
  liftDual : ((r → ℝ) × (k → ℝ)) → (m → ℝ) × (n → ℝ)
  /-- The objective term eliminated by the reduction. -/
  offset : ℝ
  /-- Primal feasibility of the reduced program is equivalent to original feasibility. -/
  primalFeasible_iff : reduced.primalFeasible.Nonempty ↔ P.primalFeasible.Nonempty
  /-- The primal postsolve map takes feasible points to feasible points. -/
  liftPrimal_feasible : ∀ x ∈ reduced.primalFeasible, liftPrimal x ∈ P.primalFeasible
  /-- The dual postsolve map takes feasible pairs to feasible pairs. -/
  liftDual_feasible : ∀ ys ∈ reduced.dualFeasible, liftDual ys ∈ P.dualFeasible
  /-- The same offset is added to the primal objective. -/
  liftPrimal_objective : ∀ x ∈ reduced.primalFeasible,
    P.primalObjective (liftPrimal x) = reduced.primalObjective x + offset
  /-- The same offset is added to the dual objective. -/
  liftDual_objective : ∀ ys ∈ reduced.dualFeasible,
    P.dualObjective (liftDual ys) = reduced.dualObjective ys + offset

/-- Postsolve recovers primal and dual optima from a feasible zero-gap pair of the reduced LP. -/
theorem PresolveReduction.lift_optimal_of_gap_zero {m n r k : Type*}
    [Fintype m] [Fintype n] [Fintype r] [Fintype k] {P : LinearProgram m n}
    (R : PresolveReduction P r k) {x : k → ℝ} {ys : (r → ℝ) × (k → ℝ)}
    (hx : x ∈ R.reduced.primalFeasible) (hy : ys ∈ R.reduced.dualFeasible)
    (he : R.reduced.primalObjective x = R.reduced.dualObjective ys) :
    R.liftPrimal x ∈ P.primalOptimal ∧ R.liftDual ys ∈ P.dualOptimal := by
  have hxp := R.liftPrimal_feasible x hx
  have hyp := R.liftDual_feasible ys hy
  have hval : P.primalObjective (R.liftPrimal x) = P.dualObjective (R.liftDual ys) := by
    rw [R.liftPrimal_objective x hx, R.liftDual_objective ys hy, he]
  refine ⟨(P.strong_duality_theorem_1_12 _).mpr ⟨hxp, _, hyp, hval⟩,
    ⟨hyp, isMaxOn_iff.mpr fun ws hw ↦ ?_⟩⟩
  rw [← hval]
  exact LinearProgram.weak_duality_theorem_1_11 hxp hw

/-- A reduction proving primal infeasibility yields a Farkas certificate for the original LP. -/
theorem PresolveReduction.exists_primalInfeasibility_certificate {m n r k : Type*}
    [Fintype m] [Fintype n] [Fintype r] [Fintype k] {P : LinearProgram m n}
    (R : PresolveReduction P r k) (hempty : R.reduced.primalFeasible = ∅) :
    ∃ y, P.Aᵀ *ᵥ y ≤ 0 ∧ 0 < P.b ⬝ᵥ y := by
  classical
  have hn : ¬ ∃ x, P.A *ᵥ x = P.b ∧ 0 ≤ x := by
    rintro ⟨x, hx⟩
    have h := R.primalFeasible_iff.mpr ⟨x, hx⟩
    rw [hempty] at h
    exact h.elim fun _ h ↦ h.elim
  have h := mt (farkas_nonnegative_theorem_1_9 P.A P.b).mpr hn
  push Not at h
  exact h

private noncomputable def presolveLiftDeletedMultiplier {m : Type*} (i : m)
    (y : {r : m // r ≠ i} → ℝ) : m → ℝ := by
  classical
  exact fun r ↦ if h : r ≠ i then y ⟨r, h⟩ else 0

private theorem dotProduct_presolveLiftDeletedMultiplier {m : Type*} [Fintype m] [DecidableEq m]
    (f : m → ℝ) (i : m) (y : {r : m // r ≠ i} → ℝ) :
    f ⬝ᵥ presolveLiftDeletedMultiplier i y = (f ∘ Subtype.val) ⬝ᵥ y := by
  unfold dotProduct
  rw [← Finset.add_sum_erase _ (fun j ↦ f j * presolveLiftDeletedMultiplier i y j)
      (Finset.mem_univ i)]
  simp only [presolveLiftDeletedMultiplier, ne_self_iff_false, dite_false, mul_zero, zero_add]
  rw [Finset.sum_subtype (p := fun j ↦ j ≠ i) (Finset.univ.erase i) (by simp)]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [j.property]

/-- A redundant zero row gives a certified presolve reduction. The corresponding
multiplier in the recovered solution can be chosen to be zero. -/
noncomputable def presolveZeroRowReduction {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    (P : LinearProgram m n) (i : m) (hzero : ∀ j, P.A i j = 0) (hb : P.b i = 0) :
    PresolveReduction P {r : m // r ≠ i} n where
  reduced := presolveDropRow P i
  liftPrimal := id
  liftDual := fun ys ↦ (presolveLiftDeletedMultiplier i ys.1, ys.2)
  offset := 0
  primalFeasible_iff := by
    rw [presolveZeroRow P i hzero]
    simp [hb, LinearProgram.primalFeasible]
  liftPrimal_feasible := by
    intro x hx
    change x ∈ P.primalFeasible
    rw [presolveZeroRow P i hzero]
    exact ⟨hx, hb⟩
  liftDual_feasible := by
    intro ys hys
    refine ⟨funext fun j ↦ ?_, hys.2⟩
    change (fun r ↦ P.A r j) ⬝ᵥ presolveLiftDeletedMultiplier i ys.1 + ys.2 j = P.c j
    rw [dotProduct_presolveLiftDeletedMultiplier]
    exact congrFun hys.1 j
  liftPrimal_objective := by
    intro x _
    simp [presolveDropRow, LinearProgram.primalObjective]
  liftDual_objective := by
    intro ys _
    simp [presolveDropRow, LinearProgram.dualObjective, dotProduct_presolveLiftDeletedMultiplier]


/-- Equation (10.1) of [ye1997interior]. The least value of a row on a box
with nonnegative upper bounds. -/
noncomputable def presolveBoxLower (a u : n → ℝ) : ℝ :=
  ∑ j, if a j < 0 then a j * u j else 0

/-- Equation (10.1) of [ye1997interior]. The greatest value of a row on a box
with nonnegative upper bounds. -/
noncomputable def presolveBoxUpper (a u : n → ℝ) : ℝ :=
  ∑ j, if 0 < a j then a j * u j else 0

/-- Equations (10.1)–(10.2) of [ye1997interior]. Over a box, a row is bounded
by the contributions from its negative and positive coefficients, respectively. -/
theorem presolveBoxBounds (a u x : n → ℝ) (hx : 0 ≤ x) (hxu : x ≤ u) :
    presolveBoxLower a u ≤ a ⬝ᵥ x ∧ a ⬝ᵥ x ≤ presolveBoxUpper a u := by
  simp only [presolveBoxLower, presolveBoxUpper, dotProduct]
  constructor
  · apply Finset.sum_le_sum
    intro j _
    split_ifs with hj
    · exact mul_le_mul_of_nonpos_left (hxu j) hj.le
    · exact mul_nonneg (le_of_not_gt hj) (hx j)
  · apply Finset.sum_le_sum
    intro j _
    split_ifs with hj
    · exact mul_le_mul_of_nonneg_left (hxu j) hj.le
    · exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hj) (hx j)

/-- A row inequality is redundant on the whole box exactly when its upper
bound is at most the right-hand side. -/
theorem presolveBoxInequality (a u : n → ℝ) (hu : 0 ≤ u) (b : ℝ) :
    (∀ x : n → ℝ, 0 ≤ x → x ≤ u → a ⬝ᵥ x ≤ b) ↔ presolveBoxUpper a u ≤ b := by
  constructor
  · intro h
    let x (j : n) := if 0 < a j then u j else 0
    have hx : 0 ≤ x := fun j ↦ by
      dsimp [x]
      split
      · exact hu j
      · exact le_rfl
    have hxu : x ≤ u := fun j ↦ by
      dsimp [x]
      split
      · exact le_rfl
      · exact hu j
    have hval : a ⬝ᵥ x = presolveBoxUpper a u := by
      unfold dotProduct presolveBoxUpper
      exact Finset.sum_congr rfl fun j _ ↦ by simp [x, mul_ite]
    exact hval ▸ h x hx hxu
  · intro h x hx hxu
    exact (presolveBoxBounds a u x hx hxu).2.trans h

/-- **§10.1** of [ye1997interior], box bounds. Let $u \ge 0$. The row inequality $a^T x \le b$ has a
solution with $0 \le x \le u$ if and only if $\underline b \le b$, where $\underline b$ is the lower
bound (10.1) of $a^T x$ on the box.

**Typo.** The source prints "If $b_i > b_I$, then the problem is infeasible", with the bars of
$\underline b_i$ and $\bar b_i$ lost. The intended test is that the constraint $a_i^T x \le b_i$ is
infeasible when $b_i < \underline b_i$. -/
theorem presolveBoxInequality_feasible (a u : n → ℝ) (hu : 0 ≤ u) (b : ℝ) :
    (∃ x : n → ℝ, 0 ≤ x ∧ x ≤ u ∧ a ⬝ᵥ x ≤ b) ↔ presolveBoxLower a u ≤ b := by
  constructor
  · rintro ⟨x, hx, hxu, hb⟩
    exact (presolveBoxBounds a u x hx hxu).1.trans hb
  · intro h
    let x (j : n) := if a j < 0 then u j else 0
    have hx : 0 ≤ x := fun j ↦ by
      dsimp [x]
      split
      · exact hu j
      · exact le_rfl
    have hxu : x ≤ u := fun j ↦ by
      dsimp [x]
      split
      · exact le_rfl
      · exact hu j
    have hval : a ⬝ᵥ x = presolveBoxLower a u := by
      unfold dotProduct presolveBoxLower
      exact Finset.sum_congr rfl fun j _ ↦ by simp [x, mul_ite]
    exact ⟨x, hx, hxu, hval.symm ▸ h⟩

/-- **§10.1** of [ye1997interior]. The sign of a singleton row coefficient
determines the direction of the resulting variable bound. -/
theorem presolveSingletonInequality (a x b : ℝ) :
    (0 < a → (a * x ≤ b ↔ x ≤ b / a)) ∧
    (a < 0 → (a * x ≤ b ↔ b / a ≤ x)) := by
  constructor
  · intro ha
    simpa only [mul_comm a x] using (le_div_iff₀ ha (a := x) (b := b)).symm
  · intro ha
    exact (div_le_iff_of_neg' ha (a := x) (b := b)).symm

/-- Equation (10.3) of [ye1997interior]. An invertible row transformation
preserves the primal feasible set. -/
theorem presolveRowTransform [Fintype m] [DecidableEq m] (P : LinearProgram m n)
    (M : Matrix m m ℝ) (hM : IsUnit M) :
    (LinearProgram.mk (M * P.A) (M *ᵥ P.b) P.c).primalFeasible = P.primalFeasible := by
  ext x
  simp only [LinearProgram.mem_primalFeasible, ← mulVec_mulVec]
  exact and_congr_left' ⟨fun h ↦ (mulVec_injective_iff_isUnit.mpr hM) h, congrArg (M *ᵥ ·)⟩

/-- **§10.1** of [ye1997interior]. A row spanned by the other rows is redundant
when its right-hand side has the same linear relation. -/
theorem presolveDependentRow (P : LinearProgram m n) (i : m)
    [Fintype {r : m // r ≠ i}] (w : {r : m // r ≠ i} → ℝ)
    (hA : P.A i = w ᵥ* (presolveDropRow P i).A)
    (hb : P.b i = w ⬝ᵥ (presolveDropRow P i).b) :
    P.primalFeasible = (presolveDropRow P i).primalFeasible := by
  classical
  ext x
  constructor
  · intro hx
    exact ⟨funext fun r ↦ congrFun hx.1 r.val, hx.2⟩
  · intro hx
    refine ⟨funext fun r ↦ ?_, hx.2⟩
    by_cases hr : r = i
    · subst r
      change P.A i ⬝ᵥ x = P.b i
      rw [hA, ← dotProduct_mulVec, hx.1, ← hb]
    · exact congrFun hx.1 ⟨r, hr⟩

end Ye
