/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter09.Section05.BoxRelaxation

/-!
# Ye, Section 9.5: Homogenizing the linear objective term

Adding a scalar in $[-1,1]$ converts the affine quadratic objective into a
homogeneous quadratic form. The symmetry of diagonal constraints lets an
optimizer be recovered at either scalar endpoint.
-/

open Matrix Set

namespace Ye

variable {m n : Type*} [Fintype n]

/-- **§9.5** of [ye1997interior]. The original objective with linear term
$c^Tx$, together with the quadratic term $x^TQx$. -/
def quadraticBoxLinearObjective (Q : Matrix n n ℝ) (c x : n → ℝ) : ℝ :=
  x ⬝ᵥ (Q *ᵥ x) + c ⬝ᵥ x

/-- **§9.5** of [ye1997interior]. Homogenize the linear term by multiplying
it by the new scalar variable. -/
def quadraticBoxHomogeneousObjective (Q : Matrix n n ℝ) (c : n → ℝ)
    (p : (n → ℝ) × ℝ) : ℝ :=
  p.1 ⬝ᵥ (Q *ᵥ p.1) + p.2 * (c ⬝ᵥ p.1)

/-- **§9.5** of [ye1997interior]. A homogeneous feasible point extends a
quadratic-box feasible vector by one scalar in $[-1,1]$. -/
def quadraticBoxHomogeneousFeasible (A : Matrix m n ℝ) (b : m → ℝ) :
    Set ((n → ℝ) × ℝ) :=
  quadraticBoxFeasible A b ×ˢ Icc (-1) 1

/-- The diagonal quadratic equalities and coordinate bounds are invariant
under vector sign reversal. -/
theorem quadraticBoxFeasible_neg {A : Matrix m n ℝ} {b : m → ℝ} {x : n → ℝ}
    (hx : x ∈ quadraticBoxFeasible A b) : -x ∈ quadraticBoxFeasible A b := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro j
    have hu : x j ≤ 1 := hx.1.2 j
    change -1 ≤ -x j
    linarith only [hu]
  · intro j
    have hl : -1 ≤ x j := hx.1.1 j
    change -x j ≤ 1
    linarith only [hl]
  · change A *ᵥ (fun j ↦ (-x j) ^ 2) = b
    simpa only [neg_sq] using hx.2

/-- At $t = 1$ the homogenized objective is the original objective at $x$. -/
@[simp]
theorem quadraticBoxHomogeneousObjective_one (Q : Matrix n n ℝ) (c x : n → ℝ) :
    quadraticBoxHomogeneousObjective Q c (x, 1) = quadraticBoxLinearObjective Q c x := by
  simp [quadraticBoxHomogeneousObjective, quadraticBoxLinearObjective]

/-- At $t = -1$ the homogenized objective is the original objective at $-x$. -/
@[simp]
theorem quadraticBoxHomogeneousObjective_neg_one (Q : Matrix n n ℝ) (c x : n → ℝ) :
    quadraticBoxHomogeneousObjective Q c (x, -1) = quadraticBoxLinearObjective Q c (-x) := by
  simp [quadraticBoxHomogeneousObjective, quadraticBoxLinearObjective, Matrix.mulVec_neg,
    dotProduct_neg, neg_dotProduct]

private theorem quadraticBoxHomogeneous_endpoint_le {A : Matrix m n ℝ} {b : m → ℝ}
    (Q : Matrix n n ℝ) (c : n → ℝ) {p : (n → ℝ) × ℝ}
    (hp : p ∈ quadraticBoxHomogeneousFeasible A b) :
    ∃ x ∈ quadraticBoxFeasible A b,
      quadraticBoxLinearObjective Q c x ≤ quadraticBoxHomogeneousObjective Q c p := by
  obtain ⟨x, t⟩ := p
  by_cases hg : 0 ≤ c ⬝ᵥ x
  · refine ⟨-x, quadraticBoxFeasible_neg hp.1, ?_⟩
    rw [← quadraticBoxHomogeneousObjective_neg_one]
    exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_right hp.2.1 hg)
  · refine ⟨x, hp.1, ?_⟩
    rw [← quadraticBoxHomogeneousObjective_one]
    exact add_le_add (le_refl _) (mul_le_mul_of_nonpos_right hp.2.2 (le_of_not_ge hg))

/-- **§9.5** of [ye1997interior]. A feasible problem with a linear objective
term has an optimizer whose extension at $t=1$ minimizes the homogeneous
objective at the same value. -/
theorem quadraticBoxHomogeneous_exists_endpoint_min {A : Matrix m n ℝ} {b : m → ℝ}
    (hfeas : (quadraticBoxFeasible A b).Nonempty) (Q : Matrix n n ℝ) (c : n → ℝ) :
    ∃ x ∈ quadraticBoxFeasible A b,
      IsMinOn (quadraticBoxLinearObjective Q c) (quadraticBoxFeasible A b) x ∧
      (x, 1) ∈ quadraticBoxHomogeneousFeasible A b ∧
      IsMinOn (quadraticBoxHomogeneousObjective Q c) (quadraticBoxHomogeneousFeasible A b) (x, 1) ∧
      quadraticBoxHomogeneousObjective Q c (x, 1) = quadraticBoxLinearObjective Q c x := by
  have hcont : Continuous (quadraticBoxLinearObjective Q c) := by
    change Continuous (fun x : n → ℝ ↦ (∑ i, x i * ∑ j, Q i j * x j) + ∑ j, c j * x j)
    fun_prop
  obtain ⟨x, hx, hmin⟩ := (isCompact_quadraticBoxFeasible A b).exists_isMinOn
    hfeas hcont.continuousOn
  have hpoint : (x, 1) ∈ quadraticBoxHomogeneousFeasible A b := ⟨hx, by norm_num⟩
  refine ⟨x, hx, hmin, hpoint, isMinOn_iff.mpr fun p hp ↦ ?_,
    quadraticBoxHomogeneousObjective_one ..⟩
  obtain ⟨z, hz, hle⟩ := quadraticBoxHomogeneous_endpoint_le Q c hp
  rw [quadraticBoxHomogeneousObjective_one]
  exact (isMinOn_iff.mp hmin z hz).trans hle

/-- **§9.5** of [ye1997interior]. Homogenization preserves the minimum
objective value. -/
theorem quadraticBoxHomogeneous_minimum_eq {A : Matrix m n ℝ} {b : m → ℝ}
    (hfeas : (quadraticBoxFeasible A b).Nonempty) (Q : Matrix n n ℝ) (c : n → ℝ) :
    sInf (quadraticBoxHomogeneousObjective Q c '' quadraticBoxHomogeneousFeasible A b) =
      sInf (quadraticBoxLinearObjective Q c '' quadraticBoxFeasible A b) := by
  obtain ⟨x, hx, hmin, hp, hmin', hval⟩ := quadraticBoxHomogeneous_exists_endpoint_min hfeas Q c
  have hleast : IsLeast (quadraticBoxLinearObjective Q c '' quadraticBoxFeasible A b)
      (quadraticBoxLinearObjective Q c x) := by
    refine ⟨⟨x, hx, rfl⟩, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact isMinOn_iff.mp hmin y hy
  have hleast' : IsLeast
      (quadraticBoxHomogeneousObjective Q c '' quadraticBoxHomogeneousFeasible A b)
      (quadraticBoxHomogeneousObjective Q c (x, 1)) := by
    refine ⟨⟨(x, 1), hp, rfl⟩, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact isMinOn_iff.mp hmin' y hy
  rw [hleast'.csInf_eq, hleast.csInf_eq, hval]

/-- **§9.5** of [ye1997interior]. A homogeneous minimizer at $t=1$ recovers
the original optimizer at $x$, and one at $t=-1$ recovers it at $-x$. -/
theorem quadraticBoxHomogeneous_minimum_sign_recovery {A : Matrix m n ℝ} {b : m → ℝ}
    {Q : Matrix n n ℝ} {c x : n → ℝ} {t : ℝ}
    (hx : (x, t) ∈ quadraticBoxHomogeneousFeasible A b)
    (hmin : IsMinOn (quadraticBoxHomogeneousObjective Q c)
      (quadraticBoxHomogeneousFeasible A b) (x, t)) :
    (t = 1 → IsMinOn (quadraticBoxLinearObjective Q c) (quadraticBoxFeasible A b) x) ∧
    (t = -1 → -x ∈ quadraticBoxFeasible A b ∧
      IsMinOn (quadraticBoxLinearObjective Q c) (quadraticBoxFeasible A b) (-x)) := by
  have htest (y : n → ℝ) (hy : y ∈ quadraticBoxFeasible A b) :
      quadraticBoxHomogeneousObjective Q c (x, t) ≤ quadraticBoxLinearObjective Q c y := by
    rw [← quadraticBoxHomogeneousObjective_one]
    exact isMinOn_iff.mp hmin (y, 1) ⟨hy, by norm_num⟩
  constructor
  · intro ht
    subst t
    exact isMinOn_iff.mpr fun y hy ↦ quadraticBoxHomogeneousObjective_one Q c x ▸ htest y hy
  · intro ht
    subst t
    exact ⟨quadraticBoxFeasible_neg hx.1, isMinOn_iff.mpr fun y hy ↦
      quadraticBoxHomogeneousObjective_neg_one Q c x ▸ htest y hy⟩

end Ye
