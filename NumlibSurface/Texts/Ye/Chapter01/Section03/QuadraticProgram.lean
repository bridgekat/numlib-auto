/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter01.Section03

/-!
# Ye, Section 1.3.6: Quadratic programming

For a symmetric quadratic objective, any minimizer also minimizes the linearized objective
on the same feasible set. Positive semidefiniteness gives the converse. Linear programming
duality then supplies the multipliers in the quadratic program's KKT conditions.
This is §1.3.6 of [ye1997interior].
-/

namespace Ye

open Matrix Set

variable {m n : Type*} [Fintype m] [Fintype n]

/-- **§1.3.6** of [ye1997interior]. The feasible set of the standard-form quadratic program. -/
def quadraticProgramFeasible (A : Matrix m n ℝ) (b : m → ℝ) : Set (n → ℝ) :=
  {x | A *ᵥ x = b ∧ 0 ≤ x}

omit [Fintype m] in
/-- Membership in the primal feasible set is the conjunction $Ax=b$ and $x\ge0$. -/
@[simp]
theorem mem_quadraticProgramFeasible {A : Matrix m n ℝ} {b : m → ℝ} {x : n → ℝ} :
    x ∈ quadraticProgramFeasible A b ↔ A *ᵥ x = b ∧ 0 ≤ x :=
  Iff.rfl

/-- **§1.3.6** of [ye1997interior]. The quadratic dual objective $b^Ty - x^TQx/2$. -/
noncomputable def quadraticProgramDualObjective (Q : Matrix n n ℝ) (b y : m → ℝ) (x : n → ℝ) : ℝ :=
  b ⬝ᵥ y - (1 / 2) * (x ⬝ᵥ (Q *ᵥ x))

/-- **§1.3.6** of [ye1997interior]. Feasibility for the quadratic dual problem. -/
def QuadraticProgramDualFeasible (Q : Matrix n n ℝ) (A : Matrix m n ℝ) (c x : n → ℝ)
    (y : m → ℝ) (s : n → ℝ) : Prop :=
  Aᵀ *ᵥ y + s = Q *ᵥ x + c ∧ 0 ≤ x ∧ 0 ≤ s

/-- **Equation (1.3)** of [ye1997interior]. Primal feasibility, dual feasibility, and the
coordinatewise complementarity equations for a quadratic program. -/
def QuadraticProgramKKT (Q : Matrix n n ℝ) (A : Matrix m n ℝ) (b : m → ℝ) (c x : n → ℝ)
    (y : m → ℝ) (s : n → ℝ) : Prop :=
  x ∈ quadraticProgramFeasible A b ∧ QuadraticProgramDualFeasible Q A c x y s ∧
    ∀ j, x j * s j = 0

/-- **§1.3.6** of [ye1997interior]. The feasible minimizers of the quadratic objective. -/
def quadraticProgramOptimal (Q : Matrix n n ℝ) (A : Matrix m n ℝ) (b : m → ℝ)
    (c : n → ℝ) : Set (n → ℝ) :=
  {x ∈ quadraticProgramFeasible A b |
    IsMinOn (quadraticProgramObjective Q c) (quadraticProgramFeasible A b) x}

omit [Fintype m] in
/-- Membership in the optimal set requires feasibility and minimization on the feasible set. -/
theorem mem_quadraticProgramOptimal {Q : Matrix n n ℝ} {A : Matrix m n ℝ}
    {b : m → ℝ} {c x : n → ℝ} :
    x ∈ quadraticProgramOptimal Q A b c ↔ x ∈ quadraticProgramFeasible A b ∧
      IsMinOn (quadraticProgramObjective Q c) (quadraticProgramFeasible A b) x :=
  Iff.rfl

private theorem quadraticProgramObjective_add_smul (Q : Matrix n n ℝ) (hQ : Q.IsSymm)
    (c x d : n → ℝ) (t : ℝ) :
    quadraticProgramObjective Q c (x + t • d) = quadraticProgramObjective Q c x +
      t * ((Q *ᵥ x + c) ⬝ᵥ d) + (t ^ 2 / 2) * (d ⬝ᵥ (Q *ᵥ d)) := by
  have hcross : x ⬝ᵥ (Q *ᵥ d) = (Q *ᵥ x) ⬝ᵥ d := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hQ.eq]
  simp only [quadraticProgramObjective, mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add,
    smul_dotProduct, dotProduct_smul, smul_eq_mul, hcross]
  rw [dotProduct_comm d (Q *ᵥ x)]
  ring

omit [Fintype m] in
private theorem quadraticProgramFeasible_add_smul_sub (A : Matrix m n ℝ) (b : m → ℝ)
    {x z : n → ℝ} (hx : x ∈ quadraticProgramFeasible A b) (hz : z ∈ quadraticProgramFeasible A b)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) : x + t • (z - x) ∈ quadraticProgramFeasible A b := by
  refine ⟨?_, fun i ↦ ?_⟩
  · simp only [mulVec_add, mulVec_smul, mulVec_sub, hx.1, hz.1, sub_self, smul_zero, add_zero]
  · change 0 ≤ x i + t * (z i - x i)
    calc
      0 ≤ (1 - t) * x i + t * z i :=
        add_nonneg (mul_nonneg (sub_nonneg.mpr ht') (hx.2 i)) (mul_nonneg ht (hz.2 i))
      _ = _ := by ring

private def quadraticProgramLinearization (Q : Matrix n n ℝ) (A : Matrix m n ℝ)
    (b : m → ℝ) (c x : n → ℝ) : LinearProgram m n :=
  ⟨A, b, Q *ᵥ x + c⟩

omit [Fintype m] in
/-- **§1.3.6** of [ye1997interior]. A minimizer for a symmetric quadratic objective has
nonnegative first variation along every feasible segment. -/
theorem quadraticProgram_firstOrder_of_optimal {Q : Matrix n n ℝ} (hQ : Q.IsSymm)
    {A : Matrix m n ℝ} {b : m → ℝ} {c x z : n → ℝ}
    (hx : x ∈ quadraticProgramOptimal Q A b c) (hz : z ∈ quadraticProgramFeasible A b) :
    0 ≤ (Q *ᵥ x + c) ⬝ᵥ (z - x) := by
  let d := z - x
  let g := (Q *ᵥ x + c) ⬝ᵥ d
  let q := d ⬝ᵥ (Q *ᵥ d)
  change 0 ≤ g
  by_contra! hg
  have hden : 0 < |q| + 1 := by positivity
  let t := min 1 (-g / (|q| + 1))
  have ht : 0 < t := lt_min zero_lt_one (div_pos (neg_pos.mpr hg) hden)
  have ht' : t ≤ 1 := min_le_left _ _
  have hsmall : t * (|q| + 1) ≤ -g := (le_div_iff₀ hden).mp (min_le_right _ _)
  have hqt : t * q ≤ -g := calc
    t * q ≤ t * |q| := mul_le_mul_of_nonneg_left (le_abs_self q) ht.le
    _ ≤ t * (|q| + 1) := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) ht.le
    _ ≤ -g := hsmall
  have hm := isMinOn_iff.mp hx.2 _ (quadraticProgramFeasible_add_smul_sub A b hx.1 hz ht.le ht')
  change quadraticProgramObjective Q c x ≤ quadraticProgramObjective Q c (x + t • d) at hm
  rw [quadraticProgramObjective_add_smul Q hQ] at hm
  change quadraticProgramObjective Q c x ≤ quadraticProgramObjective Q c x + t * g +
    (t ^ 2 / 2) * q at hm
  have hprod : 0 ≤ t * (g + t * q / 2) := by nlinarith only [hm]
  have hlin : 0 ≤ g + t * q / 2 := nonneg_of_mul_nonneg_right hprod ht
  linarith only [hlin, hqt, hg]

private theorem quadraticProgramKKT_iff_linearization {Q : Matrix n n ℝ} {A : Matrix m n ℝ}
    {b : m → ℝ} {c x : n → ℝ} :
    (∃ y s, QuadraticProgramKKT Q A b c x y s) ↔
      x ∈ (quadraticProgramLinearization Q A b c x).primalOptimal := by
  let P := quadraticProgramLinearization Q A b c x
  change (∃ y s, QuadraticProgramKKT Q A b c x y s) ↔ x ∈ P.primalOptimal
  rw [P.strong_duality_theorem_1_12]
  constructor
  · rintro ⟨y, s, hx, hy, hs⟩
    have hy' : (y, s) ∈ P.dualFeasible := ⟨hy.1, hy.2.2⟩
    exact ⟨hx, (y, s), hy', (LinearProgram.objective_eq_iff_complementary hx hy').mpr hs⟩
  · rintro ⟨hx, ⟨y, s⟩, hy, hval⟩
    exact ⟨y, s, hx, ⟨hy.1, hx.2, hy.2⟩,
      (LinearProgram.objective_eq_iff_complementary hx hy).mp hval⟩

/-- **§1.3.6** of [ye1997interior]. A minimizer of a symmetric quadratic program satisfies
its KKT conditions, without a constraint qualification for the affine constraints. -/
theorem quadraticProgram_kkt_of_optimal {Q : Matrix n n ℝ} (hQ : Q.IsSymm)
    {A : Matrix m n ℝ} {b : m → ℝ} {c x : n → ℝ} (hx : x ∈ quadraticProgramOptimal Q A b c) :
    ∃ y s, QuadraticProgramKKT Q A b c x y s := by
  apply quadraticProgramKKT_iff_linearization.mpr
  refine ⟨hx.1, isMinOn_iff.mpr fun z hz ↦ ?_⟩
  have h := quadraticProgram_firstOrder_of_optimal hQ hx hz
  rw [dotProduct_sub, sub_nonneg] at h
  exact h

/-- **§1.3.6** of [ye1997interior]. For a positive semidefinite quadratic cost, a primal point
is optimal exactly when it satisfies the KKT conditions with some equality and slack multipliers. -/
theorem quadraticProgram_min_iff_kkt {Q : Matrix n n ℝ} (hQ : Q.PosSemidef)
    {A : Matrix m n ℝ} {b : m → ℝ} {c x : n → ℝ} :
    x ∈ quadraticProgramOptimal Q A b c ↔ ∃ y s, QuadraticProgramKKT Q A b c x y s := by
  have hsym := hQ.isHermitian.isSymm
  refine ⟨quadraticProgram_kkt_of_optimal hsym, fun hk ↦ ?_⟩
  have hx := quadraticProgramKKT_iff_linearization.mp hk
  refine ⟨hx.1, isMinOn_iff.mpr fun z hz ↦ ?_⟩
  have hlin := isMinOn_iff.mp hx.2 z hz
  change (Q *ᵥ x + c) ⬝ᵥ x ≤ (Q *ᵥ x + c) ⬝ᵥ z at hlin
  have hq : 0 ≤ (z - x) ⬝ᵥ (Q *ᵥ (z - x)) := by
    simpa only [star_trivial] using hQ.dotProduct_mulVec_nonneg (z - x)
  have he := quadraticProgramObjective_add_smul Q hsym c x (z - x) 1
  rw [one_smul, add_sub_cancel, dotProduct_sub] at he
  rw [he]
  norm_num only [one_mul, one_pow]
  linarith only [hlin, hq]

/-- **§1.3.6** of [ye1997interior]. At a primal feasible point and a quadratic dual feasible
triple with the same quadratic variable, the objective gap is the complementarity product. -/
theorem quadraticProgram_gap_eq_dotProduct {Q : Matrix n n ℝ} {A : Matrix m n ℝ}
    {b y : m → ℝ} {c x s : n → ℝ} (hx : x ∈ quadraticProgramFeasible A b)
    (hd : QuadraticProgramDualFeasible Q A c x y s) :
    quadraticProgramObjective Q c x - quadraticProgramDualObjective Q b y x = x ⬝ᵥ s := by
  have hAy : x ⬝ᵥ (Aᵀ *ᵥ y) = b ⬝ᵥ y := by
    rw [dotProduct_mulVec, ← mulVec_transpose, transpose_transpose, hx.1]
  have he := congrArg (fun v : n → ℝ ↦ x ⬝ᵥ v) hd.1
  simp only [dotProduct_add, hAy, dotProduct_comm x c] at he
  unfold quadraticProgramObjective quadraticProgramDualObjective
  linarith only [he]

omit [Fintype m] in
/-- **§1.3.6** of [ye1997interior]. For a positive semidefinite cost matrix, an optimum $x$
determines linear equations that characterize every optimum on the primal feasible set. -/
theorem quadraticProgram_optimal_eq_affineSlice {Q : Matrix n n ℝ} (hQ : Q.PosSemidef)
    {A : Matrix m n ℝ} {b : m → ℝ} {c x : n → ℝ} (hx : x ∈ quadraticProgramOptimal Q A b c) :
    quadraticProgramOptimal Q A b c =
      {z ∈ quadraticProgramFeasible A b | Q *ᵥ z = Q *ᵥ x ∧
        (Q *ᵥ x + c) ⬝ᵥ z = (Q *ᵥ x + c) ⬝ᵥ x} := by
  ext z
  change (z ∈ quadraticProgramFeasible A b ∧
    IsMinOn (quadraticProgramObjective Q c) (quadraticProgramFeasible A b) z) ↔ _
  constructor
  · rintro ⟨hz, hmin⟩
    have hv : quadraticProgramObjective Q c z = quadraticProgramObjective Q c x :=
      le_antisymm (isMinOn_iff.mp hmin x hx.1) (isMinOn_iff.mp hx.2 z hz)
    have hlin := quadraticProgram_firstOrder_of_optimal hQ.isHermitian.isSymm hx hz
    have hq : 0 ≤ (z - x) ⬝ᵥ (Q *ᵥ (z - x)) := by
      simpa only [star_trivial] using hQ.dotProduct_mulVec_nonneg (z - x)
    have he := quadraticProgramObjective_add_smul Q hQ.isHermitian.isSymm c x (z - x) 1
    rw [one_smul, add_sub_cancel, hv] at he
    norm_num only [one_mul, one_pow] at he
    have hq0 : (z - x) ⬝ᵥ (Q *ᵥ (z - x)) = 0 := by linarith only [he, hlin, hq]
    have hlin0 : (Q *ᵥ x + c) ⬝ᵥ (z - x) = 0 := by linarith only [he, hq0]
    have hkernel := hQ.dotProduct_mulVec_zero_iff.mp (by simpa only [star_trivial] using hq0)
    refine ⟨hz, sub_eq_zero.mp ?_, sub_eq_zero.mp ?_⟩
    · rwa [← mulVec_sub]
    · rwa [← dotProduct_sub]
  · rintro ⟨hz, hQz, hlin⟩
    have he := quadraticProgramObjective_add_smul Q hQ.isHermitian.isSymm c x (z - x) 1
    rw [one_smul, add_sub_cancel, mulVec_sub, hQz, sub_self, dotProduct_zero, dotProduct_sub,
      hlin, sub_self] at he
    simp only [mul_zero, add_zero] at he
    refine ⟨hz, isMinOn_iff.mpr fun w hw ↦ ?_⟩
    rw [he]
    exact isMinOn_iff.mp hx.2 w hw

omit [Fintype m] in
/-- **§1.3.6** of [ye1997interior]. With zero quadratic term, the optimal set is the
standard-form linear program's optimal set. -/
theorem quadraticProgram_optimal_zero (P : LinearProgram m n) :
    quadraticProgramOptimal 0 P.A P.b P.c = P.primalOptimal := by
  have hobj : quadraticProgramObjective (0 : Matrix n n ℝ) P.c = P.primalObjective := by
    funext x
    simp [quadraticProgramObjective, LinearProgram.primalObjective]
  unfold quadraticProgramOptimal LinearProgram.primalOptimal
  rw [hobj]
  rfl

end Ye
