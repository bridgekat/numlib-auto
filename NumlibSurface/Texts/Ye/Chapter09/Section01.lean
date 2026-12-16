/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Matrix.Mul

/-!
# Ye, Section 9.1: The von Neumann economic growth problem

The nonnegative matrices $A$ and $B$ give the inputs and outputs of a collection
of productive processes. A growth factor $\gamma$ is feasible if a nonzero
nonnegative intensity vector yields the component inequalities
$(B-\gamma A)y\geq 0$. For each fixed factor, its normalized level set is cut out
by linear inequalities [ye1997interior].

## Main definitions

* `Ye.growthFactors` and `Ye.dualGrowthFactors`: attainable primal and dual factors.
* Equation (9.1), `Ye.growthLevelSet`: normalized feasible intensities.
* `Ye.strictGrowthLevelSet`: normalized intensities with all inequalities strict.
* Assumptions 9.1–9.4, `Ye.growthNoZeroInputColumn`,
  `Ye.growthNoZeroOutputRow`, `Ye.growthIrreducible` and
  `Ye.growthPositiveOptimalActivity`: model conditions on inputs, outputs and optimal activity.
* `Ye.growthBarrier` and `Ye.growthMaxPotential`: the logarithmic barrier and its best value.

## Main results

* Proposition 9.5, `Ye.proposition_9_5`: the Euclidean norms of the row and
  column sums of a nonnegative matrix are bounded by the sum of all entries.
-/

open Matrix
open scoped BigOperators Matrix

namespace Ye

variable {m n : Type*}

/-- **Section 9.1** of [ye1997interior]. The **growth factors** for input
matrix $A$ and output matrix $B$ are the scalars $\gamma$ admitting a
nonzero $y\geq 0$ with $(B-\gamma A)y\geq 0$. -/
def growthFactors [Fintype n] (A B : Matrix m n ℝ) : Set ℝ :=
  {γ | ∃ y : n → ℝ, y ≠ 0 ∧ (∀ j, 0 ≤ y j) ∧ ∀ i, 0 ≤ ((B - γ • A) *ᵥ y) i}

/-- **Section 9.1** of [ye1997interior]. The **dual growth factors** for
input matrix $A$ and output matrix $B$ are the scalars $\eta$ admitting
a nonzero $x\geq 0$ with $(\eta A-B)^T x\geq 0$. -/
def dualGrowthFactors [Fintype m] (A B : Matrix m n ℝ) : Set ℝ :=
  {η | ∃ x : m → ℝ, x ≠ 0 ∧ (∀ i, 0 ≤ x i) ∧ ∀ j, 0 ≤ ((η • A - B)ᵀ *ᵥ x) j}

/-- **Equation (9.1)** of [ye1997interior]. The **growth level set**
$\Gamma(\gamma)$ consists of intensity vectors $y\geq 0$ satisfying
$\sum_j y_j=1$ and $(B-\gamma A)y\geq 0$. -/
def growthLevelSet [Fintype n] (A B : Matrix m n ℝ) (γ : ℝ) : Set (n → ℝ) :=
  {y | (∑ j, y j) = 1 ∧ (∀ j, 0 ≤ y j) ∧ ∀ i, 0 ≤ ((B - γ • A) *ᵥ y) i}

/-- **Section 9.1** of [ye1997interior]. A normalized intensity vector $y$ is
in the **strict growth level set** at $\gamma$ when $y>0$ and
$(B-\gamma A)y>0$ coordinatewise. -/
def strictGrowthLevelSet [Fintype n] (A B : Matrix m n ℝ) (γ : ℝ) : Set (n → ℝ) :=
  {y | (∑ j, y j) = 1 ∧ (∀ j, 0 < y j) ∧ ∀ i, 0 < ((B - γ • A) *ᵥ y) i}

/-- **Assumption 9.1** of [ye1997interior]. Each input column has a nonzero entry. -/
def growthNoZeroInputColumn (A : Matrix m n ℝ) : Prop :=
  ∀ j, ∃ i, A i j ≠ 0

/-- **Assumption 9.2** of [ye1997interior]. Each output row has a nonzero entry. -/
def growthNoZeroOutputRow (B : Matrix m n ℝ) : Prop :=
  ∀ i, ∃ j, B i j ≠ 0

/-- **Assumption 9.3** of [ye1997interior]. There is no proper subset $S$ of goods
and subset $T$ of processes such that every entry of $A_{S,T}$ vanishes and every
good outside $S$ is output by at least one process in $T$. -/
def growthIrreducible (A B : Matrix m n ℝ) : Prop :=
  ¬ ∃ (S : Set m) (T : Set n), S ≠ Set.univ ∧
    (∀ i ∈ S, ∀ j ∈ T, A i j = 0) ∧ (∀ i ∉ S, ∃ j ∈ T, 0 < B i j)

/-- **Assumption 9.4** of [ye1997interior]. At the given optimal growth factor $\gamma^*$,
some normalized feasible intensity $y^*$ satisfies $(B+A)y^*>0$ in every coordinate. -/
def growthPositiveOptimalActivity [Fintype n] (A B : Matrix m n ℝ) (γstar : ℝ) : Prop :=
  ∃ y ∈ growthLevelSet A B γstar, ∀ i, 0 < ((B + A) *ᵥ y) i

/-- **Section 9.1.1** of [ye1997interior]. The **growth barrier** is the sum of
the logarithms of the coordinates of $y$ and $(B-\gamma A)y$. -/
noncomputable def growthBarrier [Fintype m] [Fintype n]
    (A B : Matrix m n ℝ) (γ : ℝ) (y : n → ℝ) : ℝ :=
  (∑ i, Real.log (((B - γ • A) *ᵥ y) i)) + (∑ j, Real.log (y j))

/-- **Section 9.1.1** of [ye1997interior]. The **growth max-potential** is the
supremum of the growth barrier over strictly feasible normalized intensities
at $\gamma$. -/
noncomputable def growthMaxPotential [Fintype m] [Fintype n]
    (A B : Matrix m n ℝ) (γ : ℝ) : ℝ :=
  sSup (growthBarrier A B γ '' strictGrowthLevelSet A B γ)

/-- The Euclidean norm of a nonnegative vector is at most its coordinate sum. -/
private theorem euclidean_norm_le_sum_of_nonneg {ι : Type*} [Fintype ι]
    (v : ι → ℝ) (hv : ∀ i, 0 ≤ v i) :
    ‖(WithLp.toLp 2 v : EuclideanSpace ℝ ι)‖ ≤ ∑ i, v i := by
  rw [EuclideanSpace.norm_eq]
  apply (Real.sqrt_le_iff).mpr
  exact ⟨Finset.sum_nonneg (fun i _ => hv i), by
    simpa only [WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs] using
      Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) (fun i _ => hv i)⟩

/-- **Proposition 9.5** of [ye1997interior]. For entrywise nonnegative real $H$,
the Euclidean norms of the row sums $He$ and column sums $H^Te$ are bounded
by their respective coordinate sums, which coincide. Here $e$ denotes the
vector of all ones of the appropriate dimension. -/
theorem proposition_9_5 [Fintype m] [Fintype n]
    (H : Matrix m n ℝ) (hH : ∀ i j, 0 ≤ H i j) :
    ‖(WithLp.toLp 2 (H *ᵥ (fun _ => 1)) : EuclideanSpace ℝ m)‖ ≤
        (∑ i, (H *ᵥ (fun _ => 1)) i) ∧
      ‖(WithLp.toLp 2 (Hᵀ *ᵥ (fun _ => 1)) : EuclideanSpace ℝ n)‖ ≤
        (∑ j, (Hᵀ *ᵥ (fun _ => 1)) j) ∧
      (∑ j, (Hᵀ *ᵥ (fun _ => 1)) j) = (∑ i, (H *ᵥ (fun _ => 1)) i) := by
  have hrows (i : m) : (H *ᵥ (fun _ => 1)) i = ∑ j, H i j := by
    simp [mulVec, dotProduct]
  have hcols (j : n) : (Hᵀ *ᵥ (fun _ => 1)) j = ∑ i, H i j := by
    simp [mulVec, dotProduct]
  refine ⟨euclidean_norm_le_sum_of_nonneg _ (fun i => ?_),
    euclidean_norm_le_sum_of_nonneg _ (fun j => ?_), ?_⟩
  · rw [hrows]
    exact Finset.sum_nonneg fun j _ => hH i j
  · rw [hcols]
    exact Finset.sum_nonneg fun i _ => hH i j
  · simp only [hrows, hcols, Finset.sum_comm]

end Ye
