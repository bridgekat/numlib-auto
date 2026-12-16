/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter04.Section01.ObjectiveLevel
import NumlibSurface.Texts.Ye.Chapter02.Section04
import NumlibSurface.Texts.Ye.Chapter03.Section03.PotentialSteps

/-!
# Ye, Section 4.1: Extended Karmarkar projective transformation

The extended projective transformation of [ye1997interior] sends the current strictly
feasible primal iterate to the analytic center of the canonical simplex.

## Main definitions

* `Ye.lpKarmarkarSimplex` is the canonical feasible region.
* `Ye.lpKarmarkarProjectiveMap` and `Ye.lpKarmarkarInverse` are the projective coordinates
  and their inverse on the positive-last-coordinate chart.

## Main results

* `Ye.lpKarmarkarSimplex_analyticCenter` identifies the all-ones point as the analytic center.
* `Ye.lpKarmarkarProjectiveMap_potential_difference` proves invariance of potential differences.

## Deviations from the source

* **Projective map** (typo). The source prints different factors for the two blocks; both
  blocks are scaled by $(n+1)/(1+\sum_i x_i/x_i^k)$. See `Ye.lpKarmarkarProjectiveMap_eq`.
* **Inverse projective map** (reading). The inverse formula is used where $x'_{n+1}>0$. See
  `Ye.lpKarmarkarInverse_mem`.
-/

open Matrix
open scoped BigOperators Matrix

namespace Ye

variable {m n : Type*} [Fintype n]

/-- Append the unit coordinate in the affine chart of the canonical simplex. -/
def lpKarmarkarLift (x : n → ℝ) : (n ⊕ Unit) → ℝ :=
  Sum.elim x (fun _ ↦ 1)

omit [Fintype n] in
/-- The lifted vector is strictly positive when its primal coordinates are positive. -/
theorem lpKarmarkarLift_pos {x : n → ℝ} (hx : ∀ i, 0 < x i) :
    ∀ j, 0 < lpKarmarkarLift x j := by
  rintro (i | ⟨⟩)
  · exact hx i
  · exact zero_lt_one

/-- The lifted vector has homogeneous residual equal to the original primal residual. -/
theorem lpObjectiveLevelMatrix_mulVec_lpKarmarkarLift (P : LinearProgram m n) (x : n → ℝ) :
    lpObjectiveLevelMatrix P Unit *ᵥ lpKarmarkarLift x = P.A *ᵥ x - P.b := by
  rw [lpObjectiveLevelMatrix_mulVec]
  simp [lpKarmarkarLift]

/-- The lifted objective equals the primal objective gap above the threshold. -/
theorem lpObjectiveLevelCost_dotProduct_lpKarmarkarLift (P : LinearProgram m n) (z : ℝ)
    (x : n → ℝ) :
    lpObjectiveLevelCost P Unit z ⬝ᵥ lpKarmarkarLift x = P.primalObjective x - z := by
  rw [lpObjectiveLevelCost_dotProduct]
  simp [lpKarmarkarLift]

/-- The one-sided LP potential with weight $n+1$ is the homogeneous potential
of the lifted vector $(x,1)$. -/
theorem lpKarmarkarLift_potential (P : LinearProgram m n) (z : ℝ) (x : n → ℝ) :
    primalAnalyticPotential (lpObjectiveLevelCost P Unit z) (lpKarmarkarLift x) =
      lpPrimalPotential P 1 z x := by
  rw [primalAnalyticPotential, lpObjectiveLevelCost_dotProduct_lpKarmarkarLift]
  simp [lpPrimalPotential, dualAnalyticPotential, lpKarmarkarLift, Fintype.sum_sum_type,
    Fintype.card_sum]

/-- **Section 4.1** of [ye1997interior]. The matrix $A^k=(AX^k,-b)$ in canonical coordinates. -/
def lpKarmarkarMatrix [DecidableEq n] (P : LinearProgram m n) (x₀ : n → ℝ) :
    Matrix m (n ⊕ Unit) ℝ :=
  lpObjectiveLevelMatrix P Unit * diagonal (lpKarmarkarLift x₀)

/-- The objective vector $c^k=(X^k c,-z)$ in canonical coordinates. -/
def lpKarmarkarCost (P : LinearProgram m n) (x₀ : n → ℝ) (z : ℝ) : (n ⊕ Unit) → ℝ :=
  fun j ↦ lpKarmarkarLift x₀ j * lpObjectiveLevelCost P Unit z j

/-- The canonical feasible set is the section of the nonnegative orthant
by $A^kx'=0$ and $e^Tx'=n+1$. -/
def lpKarmarkarSimplex [DecidableEq n] (P : LinearProgram m n) (x₀ : n → ℝ) :
    Set ((n ⊕ Unit) → ℝ) :=
  {u | lpKarmarkarMatrix P x₀ *ᵥ u = 0 ∧ (∑ j, u j) = Fintype.card n + 1 ∧ 0 ≤ u}

/-- **Section 4.1** of [ye1997interior], the extended Karmarkar projective transformation
$T$. It applies the simplex normalization to $(x_j/x^k_j,1)$, so that the coordinate sum is
$n+1$. -/
noncomputable def lpKarmarkarProjectiveMap (x₀ x : n → ℝ) : (n ⊕ Unit) → ℝ :=
  karmarkarProjectiveMap (lpKarmarkarLift x₀) (lpKarmarkarLift x)

/-- **Section 4.1** of [ye1997interior], the inverse projective map
$T^{-1}(x')=X^kx'[n]/x'_{n+1}$. At $x'_{n+1}=0$ the value is $0$, by the Lean convention
$a/0=0$. -/
noncomputable def lpKarmarkarInverse (x₀ : n → ℝ) (u : (n ⊕ Unit) → ℝ) : n → ℝ :=
  fun i ↦ x₀ i * u (.inl i) / u (.inr ())

/-- The projective transformation sends its base point to the all-ones vector. -/
theorem lpKarmarkarProjectiveMap_self {x₀ : n → ℝ} (hx₀ : ∀ i, 0 < x₀ i) :
    lpKarmarkarProjectiveMap x₀ x₀ = (fun _ ↦ 1) :=
  karmarkarProjectiveMap_self (lpKarmarkarLift_pos hx₀)

/-- Projective coordinates change the Karmarkar potential by the constant
$\sum_j\log x^k_j$. -/
theorem lpKarmarkarProjectiveMap_potential (P : LinearProgram m n) {x₀ x : n → ℝ} {z : ℝ}
    (hx₀ : ∀ i, 0 < x₀ i) (hx : ∀ i, 0 < x i) (hgap : z < P.primalObjective x) :
    primalAnalyticPotential (lpKarmarkarCost P x₀ z) (lpKarmarkarProjectiveMap x₀ x) =
      lpPrimalPotential P 1 z x + dualAnalyticPotential x₀ := by
  have hg : 0 < lpObjectiveLevelCost P Unit z ⬝ᵥ lpKarmarkarLift x := by
    rw [lpObjectiveLevelCost_dotProduct_lpKarmarkarLift]
    exact sub_pos.mpr hgap
  unfold lpKarmarkarCost lpKarmarkarProjectiveMap
  rw [karmarkarProjectiveMap_potential (lpKarmarkarLift_pos hx₀) (lpKarmarkarLift_pos hx) hg,
    lpKarmarkarLift_potential]
  simp [lpKarmarkarLift, dualAnalyticPotential, Fintype.sum_sum_type]

/-- **Section 4.1** of [ye1997interior], explicit formula for the extended projective map:
$$T(x)=\frac{n+1}{1+\sum_i x_i/x^k_i}\,\bigl((X^k)^{-1}x,\,1\bigr).$$

**Typo.** The printed formula has the numerator $(n+1)(X^k)^{-1}x$ over
$1+e^T(X^4)^{-1}x$ in the first block and $(n+1)^{-1}$ over $1+e^T(X^2)^{-1}x$ in the last
coordinate. The common factor is the one that normalizes the coordinate sum to $n+1$ and
sends $x^k$ to the all-ones point, as the text requires. -/
theorem lpKarmarkarProjectiveMap_eq (x₀ x : n → ℝ) :
    lpKarmarkarProjectiveMap x₀ x =
      ((Fintype.card n + 1) / (1 + ∑ i, x i / x₀ i)) •
        lpKarmarkarLift (fun i ↦ x i / x₀ i) := by
  have hquot : (fun j ↦ lpKarmarkarLift x j / lpKarmarkarLift x₀ j) =
      lpKarmarkarLift (fun i ↦ x i / x₀ i) := by
    funext j
    cases j <;> simp [lpKarmarkarLift]
  unfold lpKarmarkarProjectiveMap karmarkarProjectiveMap
  rw [hquot]
  simp [lpKarmarkarLift, Fintype.card_sum, Fintype.sum_sum_type, add_comm]

/-- A nonnegative feasible point maps into the canonical simplex and lies
in its affine chart. -/
theorem lpKarmarkarProjectiveMap_mem [DecidableEq n] (P : LinearProgram m n)
    {x₀ x : n → ℝ} (hx₀ : ∀ j, 0 < x₀ j) (hx : x ∈ P.primalFeasible) :
    lpKarmarkarProjectiveMap x₀ x ∈ lpKarmarkarSimplex P x₀ ∧
      0 < lpKarmarkarProjectiveMap x₀ x (.inr ()) := by
  let w := lpKarmarkarLift (fun j ↦ x j / x₀ j)
  let t : ℝ := 1 + ∑ j, x j / x₀ j
  let a : ℝ := (Fintype.card n + 1) / t
  have ht : 0 < t := by
    exact add_pos_of_pos_of_nonneg zero_lt_one
      (Finset.sum_nonneg fun j _ ↦ div_nonneg (hx.2 j) (hx₀ j).le)
  have ha : 0 < a := div_pos (by positivity) ht
  have hw : 0 ≤ w := by
    rintro (j | ⟨⟩)
    · exact div_nonneg (hx.2 j) (hx₀ j).le
    · exact zero_le_one
  have hD : diagonal (lpKarmarkarLift x₀) *ᵥ w = lpKarmarkarLift x := by
    funext j
    cases j with
    | inl j =>
      rw [mulVec_diagonal]
      change x₀ j * (x j / x₀ j) = x j
      field_simp [(hx₀ j).ne']
    | inr j => simp [mulVec_diagonal, w, lpKarmarkarLift]
  have hsum : ∑ j, w j = t := by
    simp [w, t, lpKarmarkarLift, Fintype.sum_sum_type, add_comm]
  rw [lpKarmarkarProjectiveMap_eq]
  change (a • w) ∈ lpKarmarkarSimplex P x₀ ∧ 0 < a * 1
  refine ⟨⟨?_, ?_, fun j ↦ mul_nonneg ha.le (hw j)⟩, mul_pos ha zero_lt_one⟩
  · rw [lpKarmarkarMatrix, ← mulVec_mulVec, mulVec_smul, hD, mulVec_smul,
      lpObjectiveLevelMatrix_mulVec_lpKarmarkarLift, hx.1, sub_self, smul_zero]
  · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hsum, a]
    exact div_mul_cancel₀ _ ht.ne'

/-- The inverse recovers every feasible original vector from its projective image. -/
theorem lpKarmarkarInverse_projectiveMap (P : LinearProgram m n)
    {x₀ x : n → ℝ} (hx₀ : ∀ j, 0 < x₀ j) (hx : x ∈ P.primalFeasible) :
    lpKarmarkarInverse x₀ (lpKarmarkarProjectiveMap x₀ x) = x := by
  let a : ℝ := (Fintype.card n + 1) / (1 + ∑ j, x j / x₀ j)
  have ha : 0 < a := div_pos (by positivity) (add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg fun j _ ↦ div_nonneg (hx.2 j) (hx₀ j).le))
  rw [lpKarmarkarProjectiveMap_eq]
  funext j
  change x₀ j * (a * (x j / x₀ j)) / (a * 1) = x j
  field_simp [(hx₀ j).ne', ha.ne']

/-- **Section 4.1** of [ye1997interior]. A point $x'$ of the canonical simplex with
$x'_{n+1}>0$ dehomogenizes to a feasible point $T^{-1}(x')$ of the original problem.

**Reading.** The source states that every feasible $x'$ maps back to a feasible point. The
inverse formula divides by $x'_{n+1}$, so the statement is read for $x'_{n+1}>0$. -/
theorem lpKarmarkarInverse_mem [DecidableEq n] (P : LinearProgram m n)
    {x₀ : n → ℝ} {u : (n ⊕ Unit) → ℝ} (hx₀ : ∀ j, 0 < x₀ j)
    (hu : u ∈ lpKarmarkarSimplex P x₀) (ht : 0 < u (.inr ())) :
    lpKarmarkarInverse x₀ u ∈ P.primalFeasible := by
  let t := u (.inr ())
  let x := lpKarmarkarInverse x₀ u
  have hD : diagonal (lpKarmarkarLift x₀) *ᵥ u = t • lpKarmarkarLift x := by
    funext j
    rw [mulVec_diagonal]
    cases j with
    | inl j =>
      change x₀ j * u (.inl j) = t * (x₀ j * u (.inl j) / t)
      rw [mul_comm t, div_mul_cancel₀ _ (show t ≠ 0 from ht.ne')]
    | inr j => cases j; simp [lpKarmarkarLift, t]
  have hker := hu.1
  rw [lpKarmarkarMatrix, ← mulVec_mulVec, hD, mulVec_smul,
    lpObjectiveLevelMatrix_mulVec_lpKarmarkarLift, smul_eq_zero, sub_eq_zero] at hker
  refine ⟨hker.resolve_left ht.ne', fun j ↦ ?_⟩
  exact div_nonneg (mul_nonneg (hx₀ j).le (hu.2.2 (.inl j))) ht.le

/-- Every point in the affine chart of the canonical simplex is the
projective image of its dehomogenization. -/
theorem lpKarmarkarProjectiveMap_inverse [DecidableEq n] (P : LinearProgram m n)
    {x₀ : n → ℝ} {u : (n ⊕ Unit) → ℝ} (hx₀ : ∀ j, 0 < x₀ j)
    (hu : u ∈ lpKarmarkarSimplex P x₀) (ht : 0 < u (.inr ())) :
    lpKarmarkarProjectiveMap x₀ (lpKarmarkarInverse x₀ u) = u := by
  let t := u (.inr ())
  have hw : lpKarmarkarLift (fun i ↦ lpKarmarkarInverse x₀ u i / x₀ i) = t⁻¹ • u := by
    funext j
    cases j with
    | inl j =>
      change (x₀ j * u (.inl j) / t) / x₀ j = t⁻¹ * u (.inl j)
      field_simp [ht.ne', (hx₀ j).ne']
    | inr j =>
      cases j
      change 1 = t⁻¹ * t
      rw [inv_mul_cancel₀ ht.ne']
  have hsum :
      1 + ∑ i, lpKarmarkarInverse x₀ u i / x₀ i = t⁻¹ * (Fintype.card n + 1) := by
    have h := congrArg (fun w : (n ⊕ Unit) → ℝ ↦ ∑ j, w j) hw
    simpa [lpKarmarkarLift, Fintype.sum_sum_type, add_comm, ← Finset.mul_sum, hu.2.1] using h
  have hcard : (Fintype.card n : ℝ) + 1 ≠ 0 := by positivity
  rw [lpKarmarkarProjectiveMap_eq, hw, hsum, smul_smul]
  have hinv : (Fintype.card n + 1) / (t⁻¹ * (Fintype.card n + 1)) * t⁻¹ = 1 := by
    field_simp [show t ≠ 0 from ht.ne', hcard]
  rw [hinv, one_smul]

/-- Positive canonical coordinates dehomogenize to a strictly feasible primal point. -/
theorem lpKarmarkarInverse_mem_interior [DecidableEq n] (P : LinearProgram m n)
    {x₀ : n → ℝ} {u : (n ⊕ Unit) → ℝ} (hx₀ : ∀ j, 0 < x₀ j)
    (hu : u ∈ lpKarmarkarSimplex P x₀) (hpos : ∀ j, 0 < u j) :
    lpKarmarkarInverse x₀ u ∈ P.primalInterior :=
  ⟨lpKarmarkarInverse_mem P hx₀ hu (hpos (.inr ())),
    fun j ↦ div_pos (mul_pos (hx₀ j) (hpos (.inl j))) (hpos (.inr ()))⟩

/-- The canonical matrix has blocks $AX^k$ and $-b$. -/
theorem lpKarmarkarMatrix_eq [DecidableEq n] (P : LinearProgram m n) (x₀ : n → ℝ) :
    lpKarmarkarMatrix P x₀ =
      Matrix.fromCols (P.A * diagonal x₀) (Matrix.of fun i (_ : Unit) ↦ -P.b i) := by
  ext i j
  cases j <;> simp [lpKarmarkarMatrix, lpObjectiveLevelMatrix, lpKarmarkarLift, mul_diagonal]

omit [Fintype n] in
/-- The canonical cost has blocks $X^k c$ and $-z$. -/
theorem lpKarmarkarCost_eq (P : LinearProgram m n) (x₀ : n → ℝ) (z : ℝ) :
    lpKarmarkarCost P x₀ z = Sum.elim (fun i ↦ x₀ i * P.c i) (fun _ ↦ -z) := by
  funext j
  cases j <;> simp [lpKarmarkarCost, lpKarmarkarLift, lpObjectiveLevelCost]

/-- The all-ones point is the unique maximizer of the log barrier on the positive part of
the canonical simplex, so the current iterate maps to its analytic center. -/
theorem lpKarmarkarSimplex_analyticCenter [DecidableEq n] (P : LinearProgram m n) {x₀ : n → ℝ}
    (hx₀ : x₀ ∈ P.primalInterior) :
    let e : (n ⊕ Unit) → ℝ := fun _ ↦ 1
    e ∈ lpKarmarkarSimplex P x₀ ∧
      ∀ u ∈ lpKarmarkarSimplex P x₀, (∀ j, 0 < u j) → u ≠ e →
        dualAnalyticPotential u < dualAnalyticPotential e := by
  intro e
  have hxpos := (P.mem_primalInterior.mp hx₀).2
  have he : e ∈ lpKarmarkarSimplex P x₀ := by
    have hmap := (lpKarmarkarProjectiveMap_mem P hxpos hx₀.1).1
    rwa [lpKarmarkarProjectiveMap_self hxpos] at hmap
  refine ⟨he, fun u hu hpos hne ↦ ?_⟩
  have h := Real.sum_log_sub_sum_log_lt_sum_div_sub_one
    (fun _ : n ⊕ Unit ↦ zero_lt_one) hpos hne
  have hsum : ∑ j : n ⊕ Unit, (u j / 1 - 1) = 0 := by
    simp [Finset.sum_sub_distrib, hu.2.1, Fintype.card_sum]
  change dualAnalyticPotential u - dualAnalyticPotential e < _ at h
  rw [hsum] at h
  exact sub_neg.mp h

/-- Differences of primal potential values are invariant under the extended projective map. -/
theorem lpKarmarkarProjectiveMap_potential_difference (P : LinearProgram m n)
    {x₀ x₁ x₂ : n → ℝ} {z : ℝ} (hx₀ : ∀ i, 0 < x₀ i) (hx₁ : ∀ i, 0 < x₁ i)
    (hx₂ : ∀ i, 0 < x₂ i) (hg₁ : z < P.primalObjective x₁)
    (hg₂ : z < P.primalObjective x₂) :
    primalAnalyticPotential (lpKarmarkarCost P x₀ z) (lpKarmarkarProjectiveMap x₀ x₂) -
      primalAnalyticPotential (lpKarmarkarCost P x₀ z) (lpKarmarkarProjectiveMap x₀ x₁) =
        lpPrimalPotential P 1 z x₂ - lpPrimalPotential P 1 z x₁ := by
  rw [lpKarmarkarProjectiveMap_potential P hx₀ hx₂ hg₂,
    lpKarmarkarProjectiveMap_potential P hx₀ hx₁ hg₁]
  ring

end Ye
