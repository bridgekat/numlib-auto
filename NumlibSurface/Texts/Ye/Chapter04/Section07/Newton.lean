/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter01.Section03.QuadraticProgram
import NumlibSurface.Texts.Ye.Chapter03.Section04.Newton
import Mathlib.Data.Matrix.Block

/-!
# Ye, Section 4.7: Newton directions for mixed monotone complementarity

The affine system in [ye1997interior] has a complementary block and unrestricted
variables with zero slack on the free block. Monotonicity makes the direction's
primal–slack pairing nonnegative and ensures solvability of the Newton equations.

## Main definitions

* Equation (4.39), `Ye.IsMonotoneNewtonDirection` and `Ye.monotoneNewtonDirection`.
* Equation (1.6), `Ye.quadraticProgramComplementarityMatrix`, the quadratic-program
  block matrix.

## Main results

* `Ye.monotoneNewtonDirection_dot_nonneg` gives the directional pairing.
* `Ye.exists_monotoneNewtonDirection` gives solvability with free variables, including
  systems with redundant free-variable equations.
-/

open Matrix
open scoped BigOperators Matrix

namespace Ye

variable {n m : Type*} [Fintype n] [Fintype m]

/-- **Equation (4.39)** of [ye1997interior]. The mixed Newton direction preserves
the affine complementarity system, with free variables in the second block and zero
slack on that block. Its first equation linearizes each complementary product. -/
structure IsMonotoneNewtonDirection (M : Matrix (n ⊕ m) (n ⊕ m) ℝ)
    (x s : n → ℝ) (target : ℝ) (d : PrimalDualAnalyticNewtonDirections m n) : Prop where
  /-- The linearized complementary products have the common target. -/
  complementarity : ∀ i, s i * d.primal i + x i * d.slack i = target - x i * s i
  /-- The direction stays in the homogeneous mixed affine system. -/
  affine : M *ᵥ Sum.elim d.primal d.multiplier = Sum.elim d.slack (fun _ ↦ 0)

/-- **Section 4.7** of [ye1997interior]. Monotonicity of $M$ gives a nonnegative
primal–slack dot product even when the multiplier contains free variables. -/
theorem monotoneNewtonDirection_dot_nonneg {M : Matrix (n ⊕ m) (n ⊕ m) ℝ}
    (hM : ∀ w, 0 ≤ w ⬝ᵥ M *ᵥ w) {x s : n → ℝ} {t : ℝ}
    {d : PrimalDualAnalyticNewtonDirections m n} (hd : IsMonotoneNewtonDirection M x s t d) :
    0 ≤ d.primal ⬝ᵥ d.slack := by
  simpa only [hd.affine, sumElim_dotProduct_sumElim, show (fun _ : m ↦ (0 : ℝ)) = 0 from rfl,
    dotProduct_zero, add_zero] using
    hM (Sum.elim d.primal d.multiplier)

/-- The mixed Newton equations have a solution for positive complementary coordinates.
Any left null vector of the reduced matrix has zero complementary block, so redundant
free-variable equations do not obstruct solvability. -/
theorem exists_monotoneNewtonDirection (M : Matrix (n ⊕ m) (n ⊕ m) ℝ)
    (hM : ∀ w, 0 ≤ w ⬝ᵥ M *ᵥ w) {x s : n → ℝ}
    (hx : ∀ i, 0 < x i) (hs : ∀ i, 0 < s i) (t : ℝ) :
    ∃ d, IsMonotoneNewtonDirection M x s t d := by
  classical
  let a : (n ⊕ m) → ℝ := Sum.elim (fun i ↦ s i / x i) (fun _ ↦ 0)
  let D := diagonal a
  let B := M + D
  let b : (n ⊕ m) → ℝ := Sum.elim (fun i ↦ t / x i - s i) (fun _ ↦ 0)
  have hsolvable : ∃ w, B *ᵥ w = b := by
    apply (linear_system_iff_theorem_1_8 B b).2
    intro v hv
    have hv' : Mᵀ *ᵥ v + D *ᵥ v = 0 := by
      simpa only [B, transpose_add, D, diagonal_transpose, add_mulVec] using hv
    have hmon : 0 ≤ v ⬝ᵥ Mᵀ *ᵥ v := by
      rw [dotProduct_transpose_mulVec]
      exact hM v
    have hdot : v ⬝ᵥ D *ᵥ v = ∑ i, (s i / x i) * (v (.inl i)) ^ 2 := by
      simp only [dotProduct, D, mulVec_diagonal, Fintype.sum_sum_type, a, Sum.elim_inl,
        Sum.elim_inr, zero_mul, mul_zero, Finset.sum_const_zero, add_zero]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hsum : 0 ≤ ∑ i, (s i / x i) * (v (.inl i)) ^ 2 :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (div_pos (hs i) (hx i)).le (sq_nonneg _)
    have hzero : v ⬝ᵥ Mᵀ *ᵥ v + v ⬝ᵥ D *ᵥ v = 0 := by
      rw [← dotProduct_add, hv', dotProduct_zero]
    rw [hdot] at hzero
    have hV : ∀ i : n, v (.inl i) = 0 := by
      have hsum0 : ∑ i, (s i / x i) * (v (.inl i)) ^ 2 = 0 := by linarith only [hzero, hmon, hsum]
      intro i
      have hi := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
        mul_nonneg (div_pos (hs j) (hx j)).le (sq_nonneg _)).mp hsum0 i (Finset.mem_univ i)
      have hz := (mul_eq_zero.mp hi).resolve_left (div_pos (hs i) (hx i)).ne'
      exact mul_self_eq_zero.mp (by simpa only [pow_two] using hz)
    simp [dotProduct, b, Fintype.sum_sum_type, hV]
  obtain ⟨w, hw⟩ := hsolvable
  let dx : n → ℝ := fun i ↦ w (.inl i)
  let dy : m → ℝ := fun i ↦ w (.inr i)
  let ds : n → ℝ := fun i ↦ (t / x i - s i) - (s i / x i) * dx i
  refine ⟨⟨dx, dy, ds⟩, fun i ↦ ?_, ?_⟩
  · change s i * dx i + x i * ds i = _
    dsimp only [ds]
    field_simp [(hx i).ne']
    ring
  · have he : Sum.elim dx dy = w := by
      funext j
      cases j <;> rfl
    change M *ᵥ Sum.elim dx dy = Sum.elim ds (fun _ ↦ 0)
    rw [he]
    have hr : M *ᵥ w = b - D *ᵥ w := by
      rw [eq_sub_iff_add_eq, ← add_mulVec]
      exact hw
    rw [hr]
    funext j
    cases j <;> simp [b, D, a, mulVec_diagonal, ds, dx]

/-- A chosen solution of the mixed Newton equations (4.39). -/
noncomputable def monotoneNewtonDirection (M : Matrix (n ⊕ m) (n ⊕ m) ℝ)
    (hM : ∀ w, 0 ≤ w ⬝ᵥ M *ᵥ w) {x s : n → ℝ}
    (hx : ∀ i, 0 < x i) (hs : ∀ i, 0 < s i) (t : ℝ) :
    PrimalDualAnalyticNewtonDirections m n :=
  Classical.choose (exists_monotoneNewtonDirection M hM hx hs t)

/-- The chosen direction solves (4.39) with the requested target. -/
theorem monotoneNewtonDirection_spec (M : Matrix (n ⊕ m) (n ⊕ m) ℝ)
    (hM : ∀ w, 0 ≤ w ⬝ᵥ M *ᵥ w) {x s : n → ℝ}
    (hx : ∀ i, 0 < x i) (hs : ∀ i, 0 < s i) (t : ℝ) :
    IsMonotoneNewtonDirection M x s t (monotoneNewtonDirection M hM hx hs t) :=
  Classical.choose_spec (exists_monotoneNewtonDirection M hM hx hs t)

/-- **Equation (1.6)** of [ye1997interior]. The mixed matrix of the quadratic program
with Hessian $Q$ and equality matrix $A$. -/
def quadraticProgramComplementarityMatrix (Q : Matrix n n ℝ) (A : Matrix m n ℝ) :
    Matrix (n ⊕ m) (n ⊕ m) ℝ :=
  Matrix.fromBlocks Q (-Aᵀ) A 0

/-- The block matrix of the convex quadratic program is monotone because the
off-diagonal contributions cancel in its quadratic form. -/
theorem quadraticProgramComplementarityMatrix_monotone (Q : Matrix n n ℝ) (A : Matrix m n ℝ)
    (hQ : ∀ u, 0 ≤ u ⬝ᵥ Q *ᵥ u) (w : (n ⊕ m) → ℝ) :
    0 ≤ w ⬝ᵥ quadraticProgramComplementarityMatrix Q A *ᵥ w := by
  let x := w ∘ Sum.inl
  let y := w ∘ Sum.inr
  have h : w = Sum.elim x y := by funext j; cases j <;> rfl
  rw [h, quadraticProgramComplementarityMatrix, fromBlocks_mulVec, sumElim_dotProduct_sumElim]
  change 0 ≤
    x ⬝ᵥ (Q *ᵥ x + (-Aᵀ) *ᵥ y) + y ⬝ᵥ (A *ᵥ x + (0 : Matrix m m ℝ) *ᵥ y)
  rw [zero_mulVec, add_zero, neg_mulVec, dotProduct_add, dotProduct_neg,
    dotProduct_transpose_mulVec]
  linarith only [hQ x]

/-- The affine equations of the mixed quadratic program are its equality constraints
and stationarity equations. -/
theorem quadraticProgramComplementarityMatrix_affine_iff (Q : Matrix n n ℝ)
    (A : Matrix m n ℝ) (b y : m → ℝ) (c x s : n → ℝ) :
    quadraticProgramComplementarityMatrix Q A *ᵥ Sum.elim x y + Sum.elim c (-b) =
      Sum.elim s (fun _ ↦ 0) ↔
      A *ᵥ x = b ∧ Aᵀ *ᵥ y + s = Q *ᵥ x + c := by
  rw [quadraticProgramComplementarityMatrix, fromBlocks_mulVec]
  change Sum.elim (Q *ᵥ x + (-Aᵀ) *ᵥ y) (A *ᵥ x + (0 : Matrix m m ℝ) *ᵥ y) +
    Sum.elim c (-b) = Sum.elim s (fun _ ↦ 0) ↔ _
  simp only [zero_mulVec, add_zero, neg_mulVec]
  constructor
  · intro h
    constructor
    · funext j
      have he := congrFun h (.inr j)
      change (A *ᵥ x) j - b j = 0 at he
      exact sub_eq_zero.mp he
    · funext j
      have he := congrFun h (.inl j)
      change (Q *ᵥ x) j - (Aᵀ *ᵥ y) j + c j = s j at he
      change (Aᵀ *ᵥ y) j + s j = (Q *ᵥ x) j + c j
      linarith only [he]
  · rintro ⟨hAx, hstat⟩
    funext j
    cases j with
    | inl j =>
      have he := congrFun hstat j
      change (Q *ᵥ x) j - (Aᵀ *ᵥ y) j + c j = s j
      change (Aᵀ *ᵥ y) j + s j = (Q *ᵥ x) j + c j at he
      linarith only [he]
    | inr j =>
      change (A *ᵥ x) j - b j = 0
      rw [hAx, sub_self]

end Ye
