/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Data.Matrix.Block
import Numlib.Analysis.Convex.Polyhedral.NonnegativeMinimum
import NumlibSurface.Texts.Ye.Chapter01.Section03.QuadraticProgram

/-!
# Ye, Section 1.3.7 and Section 9.3: Extensions of linear complementarity

The block complementarity system with free equality multipliers represents
quadratic-programming KKT conditions. Generalized linear complementarity
minimizes a bilinear objective on a nonnegative affine slice.
This is §1.3.7 and §9.3 of [ye1997interior].
-/

namespace Ye

open Matrix Set

variable {m n d : Type*} [Fintype m] [Fintype n] [Fintype d]

/-- **Equation (1.5)** of [ye1997interior]. The $y$ block is free and is paired with
zero slack. The nonnegative $x$ and $s$ blocks satisfy the complementarity equations. -/
def FreeLinearComplementaritySolution (M : Matrix (n ⊕ m) (n ⊕ m) ℝ) (q : n ⊕ m → ℝ)
    (x s : n → ℝ) (y : m → ℝ) : Prop :=
  M *ᵥ Sum.elim x y - Sum.elim s 0 = -q ∧ 0 ≤ x ∧ 0 ≤ s ∧ ∀ i, x i * s i = 0

private theorem quadraticBlock_eq_iff (Q : Matrix n n ℝ) (A : Matrix m n ℝ)
    (b y : m → ℝ) (c x s : n → ℝ) :
    Matrix.fromBlocks Q (-Aᵀ) A 0 *ᵥ Sum.elim x y - Sum.elim s 0 = -(Sum.elim c (-b)) ↔
      A *ᵥ x = b ∧ Aᵀ *ᵥ y + s = Q *ᵥ x + c := by
  rw [Matrix.fromBlocks_mulVec]
  constructor
  · intro h
    constructor
    · funext i
      simpa using congrFun h (Sum.inr i)
    · funext j
      have hj := congrFun h (Sum.inl j)
      change (Q *ᵥ x) j + ((-Aᵀ) *ᵥ y) j - s j = -c j at hj
      rw [neg_mulVec, Pi.neg_apply] at hj
      change (Aᵀ *ᵥ y) j + s j = (Q *ᵥ x) j + c j
      linarith only [hj]
  · rintro ⟨hA, hS⟩
    funext i
    rcases i with j | j
    · have hj := congrFun hS j
      change (Q *ᵥ x) j + ((-Aᵀ) *ᵥ y) j - s j = -c j
      rw [neg_mulVec, Pi.neg_apply]
      change (Aᵀ *ᵥ y) j + s j = (Q *ᵥ x) j + c j at hj
      linarith only [hj]
    · simp [hA]

/-- **Equation (1.6)** of [ye1997interior]. The quadratic-programming KKT system is the
free-variable complementarity system with matrix $\begin{pmatrix}Q&-A^T\\A&0\end{pmatrix}$
and right-hand vector $(c,-b)$. The linear program is obtained at $Q=0$. -/
theorem quadraticProgramKKT_iff_freeLinearComplementaritySolution (Q : Matrix n n ℝ)
    (A : Matrix m n ℝ) (b y : m → ℝ) (c x s : n → ℝ) :
    QuadraticProgramKKT Q A b c x y s ↔ FreeLinearComplementaritySolution
      (Matrix.fromBlocks Q (-Aᵀ) A 0) (Sum.elim c (-b)) x s y := by
  unfold FreeLinearComplementaritySolution
  rw [quadraticBlock_eq_iff]
  constructor
  · rintro ⟨⟨hA, hx⟩, ⟨hS, _, hs⟩, hc⟩
    exact ⟨⟨hA, hS⟩, hx, hs, hc⟩
  · rintro ⟨⟨hA, hS⟩, hx, hs, hc⟩
    exact ⟨⟨hA, hx⟩, ⟨hS, hx, hs⟩, hc⟩

/-- **§1.3.7** and **§9.3** of [ye1997interior]. A feasible generalized linear
complementarity triple is nonnegative and satisfies the joint affine constraint. -/
def glcpFeasible (A B : Matrix m n ℝ) (C : Matrix m d ℝ) (q : m → ℝ) :
    Set ((n → ℝ) × (n → ℝ) × (d → ℝ)) :=
  {p | A *ᵥ p.1 + B *ᵥ p.2.1 + C *ᵥ p.2.2 = q ∧ 0 ≤ p.1 ∧ 0 ≤ p.2.1 ∧ 0 ≤ p.2.2}

omit [Fintype m] in
/-- Feasibility is the affine equation together with nonnegativity of all three blocks. -/
@[simp] theorem mem_glcpFeasible {A B : Matrix m n ℝ} {C : Matrix m d ℝ}
    {q : m → ℝ} {x s : n → ℝ} {z : d → ℝ} :
    (x, s, z) ∈ glcpFeasible A B C q ↔
      A *ᵥ x + B *ᵥ s + C *ᵥ z = q ∧ 0 ≤ x ∧ 0 ≤ s ∧ 0 ≤ z :=
  Iff.rfl

omit [Fintype m] [Fintype d] in
/-- **§9.3** of [ye1997interior]. The generalized complementarity objective is the pairing
$x^Ts$ of the first two blocks. -/
noncomputable def glcpObjective (p : (n → ℝ) × (n → ℝ) × (d → ℝ)) : ℝ :=
  p.1 ⬝ᵥ p.2.1

/-- **§9.3** of [ye1997interior]. A generalized complementarity solution is a feasible triple
with zero complementarity objective. -/
def GlcpSolution (A B : Matrix m n ℝ) (C : Matrix m d ℝ) (q : m → ℝ)
    (p : (n → ℝ) × (n → ℝ) × (d → ℝ)) : Prop :=
  p ∈ glcpFeasible A B C q ∧ glcpObjective p = 0

/-- **§9.3** of [ye1997interior]. The dual slacks for the linearization of the generalized
complementarity problem at $(x,s,z)$. -/
def glcpLinearizedDualSlacks (A B : Matrix m n ℝ) (C : Matrix m d ℝ)
    (x s : n → ℝ) (π : m → ℝ) : (n → ℝ) × (n → ℝ) × (d → ℝ) :=
  (s - Aᵀ *ᵥ π, x - Bᵀ *ᵥ π, -(Cᵀ *ᵥ π))

/-- **§9.3** of [ye1997interior]. A KKT certificate consists of a primal feasible triple and
a multiplier whose linearized dual slacks are nonnegative and complementary. -/
def IsGlcpKKTPoint (A B : Matrix m n ℝ) (C : Matrix m d ℝ) (q : m → ℝ)
    (p : (n → ℝ) × (n → ℝ) × (d → ℝ)) (π : m → ℝ) : Prop :=
  let w := glcpLinearizedDualSlacks A B C p.1 p.2.1 π
  p ∈ glcpFeasible A B C q ∧ 0 ≤ w.1 ∧ 0 ≤ w.2.1 ∧ 0 ≤ w.2.2 ∧
    p.1 ⬝ᵥ w.1 = 0 ∧ p.2.1 ⬝ᵥ w.2.1 = 0 ∧ p.2.2 ⬝ᵥ w.2.2 = 0

/-- **Equation (9.27)** of [ye1997interior]. The linearized gap pairs each primal block
with its linearized dual slack. -/
noncomputable def glcpLinearizedGap (A B : Matrix m n ℝ) (C : Matrix m d ℝ)
    (p : (n → ℝ) × (n → ℝ) × (d → ℝ)) (π : m → ℝ) : ℝ :=
  let w := glcpLinearizedDualSlacks A B C p.1 p.2.1 π
  p.1 ⬝ᵥ w.1 + p.2.1 ⬝ᵥ w.2.1 + p.2.2 ⬝ᵥ w.2.2

/-- **Equations (9.26)–(9.27)** of [ye1997interior]. When the complementarity objective
is positive, the approximate KKT test bounds the relative linearized primal-dual gap. -/
def IsApproxGlcpKKTPoint (A B : Matrix m n ℝ) (C : Matrix m d ℝ) (q : m → ℝ)
    (p : (n → ℝ) × (n → ℝ) × (d → ℝ)) (π : m → ℝ) (ε : ℝ) : Prop :=
  let w := glcpLinearizedDualSlacks A B C p.1 p.2.1 π
  p ∈ glcpFeasible A B C q ∧ 0 ≤ w.1 ∧ 0 ≤ w.2.1 ∧ 0 ≤ w.2.2 ∧
    0 < glcpObjective p ∧ glcpLinearizedGap A B C p π / glcpObjective p ≤ ε

/-- **Assumption 9.5** of [ye1997interior]. An interior start is a feasible triple
with each coordinate of each block strictly positive. -/
def glcpInteriorStart (A B : Matrix m n ℝ) (C : Matrix m d ℝ) (q : m → ℝ)
    (p : (n → ℝ) × (n → ℝ) × (d → ℝ)) : Prop :=
  p ∈ glcpFeasible A B C q ∧ (∀ i, 0 < p.1 i) ∧ (∀ i, 0 < p.2.1 i) ∧ ∀ i, 0 < p.2.2 i

/-- **Assumption 9.6** of [ye1997interior]. Every coordinate of the third block is
bounded above by the same scalar throughout the feasible set. -/
def glcpFreeBlockBound (A B : Matrix m n ℝ) (C : Matrix m d ℝ) (q : m → ℝ) (R : ℝ) : Prop :=
  ∀ p ∈ glcpFeasible A B C q, ∀ i, p.2.2 i ≤ R

/-- **§9.3** of [ye1997interior]. A generalized complementarity solution gives a KKT
certificate by taking the equality multiplier equal to zero. -/
theorem GlcpSolution.isGlcpKKTPoint_zero {A B : Matrix m n ℝ} {C : Matrix m d ℝ}
    {q : m → ℝ} {p : (n → ℝ) × (n → ℝ) × (d → ℝ)} (h : GlcpSolution A B C q p) :
    IsGlcpKKTPoint A B C q p 0 := by
  rcases p with ⟨x, s, z⟩
  have hfeas := mem_glcpFeasible.mp h.1
  have he : x ⬝ᵥ s = 0 := h.2
  simp [IsGlcpKKTPoint, glcpLinearizedDualSlacks, h.1, hfeas.2.1, hfeas.2.2.1, he,
    dotProduct_comm s x]

/-- **Equation (9.27)** of [ye1997interior]. At a feasible triple the numerator is
exactly the difference of the linearized primal and dual objectives. -/
theorem glcpLinearizedGap_eq {A B : Matrix m n ℝ} {C : Matrix m d ℝ} {q π : m → ℝ}
    {p : (n → ℝ) × (n → ℝ) × (d → ℝ)} (hp : p ∈ glcpFeasible A B C q) :
    glcpLinearizedGap A B C p π = 2 * glcpObjective p - q ⬝ᵥ π := by
  rcases p with ⟨x, s, z⟩
  have h := congrArg (fun u : m → ℝ ↦ u ⬝ᵥ π) (mem_glcpFeasible.mp hp).1
  rw [add_dotProduct, add_dotProduct] at h
  simp only [glcpLinearizedGap, glcpObjective, glcpLinearizedDualSlacks, dotProduct_sub,
    dotProduct_neg, dotProduct_comm s x]
  rw [dotProduct_transpose_mulVec A x π, dotProduct_transpose_mulVec B s π,
    dotProduct_transpose_mulVec C z π, dotProduct_comm π (A *ᵥ x),
    dotProduct_comm π (B *ᵥ s), dotProduct_comm π (C *ᵥ z)]
  linarith only [h]

private def glcpPack (p : (n → ℝ) × (n → ℝ) × (d → ℝ)) : n ⊕ n ⊕ d → ℝ :=
  Sum.elim p.1 (Sum.elim p.2.1 p.2.2)

private def glcpLinearizedProgram (A B : Matrix m n ℝ) (C : Matrix m d ℝ)
    (q : m → ℝ) (p : (n → ℝ) × (n → ℝ) × (d → ℝ)) : LinearProgram m (n ⊕ n ⊕ d) :=
  ⟨Matrix.fromCols A (Matrix.fromCols B C), q, Sum.elim p.2.1 (Sum.elim p.1 0)⟩

omit [Fintype m] [Fintype n] [Fintype d] in
private theorem glcpPack_nonneg_iff (p : (n → ℝ) × (n → ℝ) × (d → ℝ)) :
    0 ≤ glcpPack p ↔ 0 ≤ p.1 ∧ 0 ≤ p.2.1 ∧ 0 ≤ p.2.2 := by
  constructor
  · exact fun h ↦ ⟨fun i ↦ h (Sum.inl i), fun i ↦ h (Sum.inr (Sum.inl i)),
      fun i ↦ h (Sum.inr (Sum.inr i))⟩
  · rintro ⟨hx, hs, hz⟩ (i | i)
    · exact hx i
    · cases i with
      | inl i => exact hs i
      | inr i => exact hz i

omit [Fintype m] in
private theorem glcpLinearizedProgram_mem_primalFeasible (A B : Matrix m n ℝ)
    (C : Matrix m d ℝ) (q : m → ℝ) (p w : (n → ℝ) × (n → ℝ) × (d → ℝ)) :
    glcpPack w ∈ (glcpLinearizedProgram A B C q p).primalFeasible ↔
      w ∈ glcpFeasible A B C q := by
  have hA : (glcpLinearizedProgram A B C q p).A *ᵥ glcpPack w =
      A *ᵥ w.1 + B *ᵥ w.2.1 + C *ᵥ w.2.2 := by
    ext i
    simp [glcpLinearizedProgram, glcpPack, fromCols, Matrix.mulVec, dotProduct,
      Fintype.sum_sum_type, add_assoc]
  rw [LinearProgram.mem_primalFeasible, hA, glcpPack_nonneg_iff]
  rfl

omit [Fintype m] in
private theorem glcpLinearizedProgram_objective (A B : Matrix m n ℝ) (C : Matrix m d ℝ)
    (q : m → ℝ) (p w : (n → ℝ) × (n → ℝ) × (d → ℝ)) :
    (glcpLinearizedProgram A B C q p).primalObjective (glcpPack w) =
      p.2.1 ⬝ᵥ w.1 + p.1 ⬝ᵥ w.2.1 := by
  simp [glcpLinearizedProgram, glcpPack, LinearProgram.primalObjective, dotProduct,
    Fintype.sum_sum_type]

omit [Fintype n] [Fintype d] in
private theorem glcpLinearizedProgram_slacks (A B : Matrix m n ℝ) (C : Matrix m d ℝ)
    (q π : m → ℝ) (p : (n → ℝ) × (n → ℝ) × (d → ℝ)) :
    glcpPack (glcpLinearizedDualSlacks A B C p.1 p.2.1 π) =
      (glcpLinearizedProgram A B C q p).c - (glcpLinearizedProgram A B C q p).Aᵀ *ᵥ π := by
  funext i
  rcases i with i | i
  · simp [glcpLinearizedProgram, glcpLinearizedDualSlacks, glcpPack, fromCols, Matrix.mulVec,
      Function.swap]
  · rcases i with i | i <;>
      simp [glcpLinearizedProgram, glcpLinearizedDualSlacks, glcpPack, fromCols, Matrix.mulVec,
        Function.swap]

/-- **§9.3** of [ye1997interior]. A feasible generalized complementarity triple has
an equality multiplier satisfying the KKT system exactly when it minimizes its
linearized objective on the same feasible set. -/
theorem exists_IsGlcpKKTPoint_iff_min_linearized {A B : Matrix m n ℝ} {C : Matrix m d ℝ}
    {q : m → ℝ} {p : (n → ℝ) × (n → ℝ) × (d → ℝ)} (hp : p ∈ glcpFeasible A B C q) :
    (∃ π, IsGlcpKKTPoint A B C q p π) ↔
      ∀ w ∈ glcpFeasible A B C q, p.2.1 ⬝ᵥ p.1 + p.1 ⬝ᵥ p.2.1 ≤
        p.2.1 ⬝ᵥ w.1 + p.1 ⬝ᵥ w.2.1 := by
  let P := glcpLinearizedProgram A B C q p
  have hfeas : glcpPack p ∈ P.primalFeasible :=
    (glcpLinearizedProgram_mem_primalFeasible A B C q p p).mpr hp
  have hobj : P.primalObjective (glcpPack p) = 2 * glcpObjective p := by
    rw [glcpLinearizedProgram_objective]
    unfold glcpObjective
    rw [dotProduct_comm p.2.1 p.1]
    ring
  constructor
  · rintro ⟨π, hπ⟩ w hw
    let s := glcpLinearizedDualSlacks A B C p.1 p.2.1 π
    have hs : 0 ≤ glcpPack s := (glcpPack_nonneg_iff s).mpr ⟨hπ.2.1, hπ.2.2.1, hπ.2.2.2.1⟩
    have hd : (π, glcpPack s) ∈ P.dualFeasible := by
      refine ⟨?_, hs⟩
      change P.Aᵀ *ᵥ π + glcpPack s = P.c
      rw [show glcpPack s = P.c - P.Aᵀ *ᵥ π from glcpLinearizedProgram_slacks A B C q π p]
      abel
    have hgap : glcpLinearizedGap A B C p π = 0 := by
      change p.1 ⬝ᵥ s.1 + p.2.1 ⬝ᵥ s.2.1 + p.2.2 ⬝ᵥ s.2.2 = 0
      rw [hπ.2.2.2.2.1, hπ.2.2.2.2.2.1, hπ.2.2.2.2.2.2, zero_add, zero_add]
    have hval := glcpLinearizedGap_eq hp (π := π)
    have he : P.primalObjective (glcpPack p) = P.dualObjective (π, glcpPack s) := by
      rw [hobj]
      rw [hgap] at hval
      exact sub_eq_zero.mp hval.symm
    have hineq := LinearProgram.weak_duality_theorem_1_11
      ((glcpLinearizedProgram_mem_primalFeasible A B C q p w).mpr hw) hd
    rw [← he] at hineq
    change P.primalObjective (glcpPack p) ≤ P.primalObjective (glcpPack w) at hineq
    exact (glcpLinearizedProgram_objective A B C q p p).symm.le.trans
      (hineq.trans (glcpLinearizedProgram_objective A B C q p w).le)
  · intro hmin
    have h : glcpPack p ∈ P.primalOptimal := by
      refine ⟨hfeas, isMinOn_iff.mpr fun v hv ↦ ?_⟩
      let w : (n → ℝ) × (n → ℝ) × (d → ℝ) :=
        (fun i ↦ v (Sum.inl i), fun i ↦ v (Sum.inr (Sum.inl i)), fun i ↦ v (Sum.inr (Sum.inr i)))
      have hvw : glcpPack w = v := by
        funext i
        rcases i with i | i
        · rfl
        · cases i <;> rfl
      rw [← hvw] at hv ⊢
      rw [glcpLinearizedProgram_objective, glcpLinearizedProgram_objective]
      exact hmin w ((glcpLinearizedProgram_mem_primalFeasible A B C q p w).mp hv)
    obtain ⟨_, ⟨π, v⟩, hv, hval⟩ := (P.strong_duality_theorem_1_12 (glcpPack p)).mp h
    let s := glcpLinearizedDualSlacks A B C p.1 p.2.1 π
    have hvs : v = glcpPack s := by
      rw [show glcpPack s = P.c - P.Aᵀ *ᵥ π from glcpLinearizedProgram_slacks A B C q π p]
      exact eq_sub_iff_add_eq.mpr (by simpa only [add_comm] using hv.1)
    have hs := (glcpPack_nonneg_iff s).mp (hvs ▸ hv.2)
    change P.primalObjective (glcpPack p) = q ⬝ᵥ π at hval
    rw [hobj] at hval
    have hgap : glcpLinearizedGap A B C p π = 0 := by
      rw [glcpLinearizedGap_eq hp, hval, sub_self]
    change p.1 ⬝ᵥ s.1 + p.2.1 ⬝ᵥ s.2.1 + p.2.2 ⬝ᵥ s.2.2 = 0 at hgap
    have hf : 0 ≤ p.1 ∧ 0 ≤ p.2.1 ∧ 0 ≤ p.2.2 := hp.2
    have hx := dotProduct_nonneg_of_nonneg hf.1 hs.1
    have hs' := dotProduct_nonneg_of_nonneg hf.2.1 hs.2.1
    have hz := dotProduct_nonneg_of_nonneg hf.2.2 hs.2.2
    exact ⟨π, hp, hs.1, hs.2.1, hs.2.2,
      by linarith only [hgap, hx, hs', hz], by linarith only [hgap, hx, hs', hz],
      by linarith only [hgap, hx, hs', hz]⟩

private def glcpUnpack (v : n ⊕ n ⊕ d → ℝ) : (n → ℝ) × (n → ℝ) × (d → ℝ) :=
  (fun i ↦ v (Sum.inl i), fun i ↦ v (Sum.inr (Sum.inl i)), fun i ↦ v (Sum.inr (Sum.inr i)))

omit [Fintype m] [Fintype n] [Fintype d] in
private theorem glcpPack_unpack (v : n ⊕ n ⊕ d → ℝ) : glcpPack (glcpUnpack v) = v := by
  funext i
  rcases i with i | i
  · rfl
  · cases i <;> rfl

omit [Fintype m] [Fintype n] [Fintype d] in
private theorem glcpUnpack_pack (p : (n → ℝ) × (n → ℝ) × (d → ℝ)) :
    glcpUnpack (glcpPack p) = p :=
  rfl

omit [Fintype m] in
/-- **§9.3** of [ye1997interior]. If the generalized complementarity feasible set is
nonempty, the bilinear complementarity objective attains its minimum. -/
theorem exists_glcp_globalMinimizer [Finite m] {A B : Matrix m n ℝ}
    {C : Matrix m d ℝ} {q : m → ℝ}
    (hne : (glcpFeasible A B C q).Nonempty) :
    ∃ p ∈ glcpFeasible A B C q, IsMinOn glcpObjective (glcpFeasible A B C q) p := by
  obtain ⟨p₀, hp₀⟩ := hne
  let P := glcpLinearizedProgram A B C q p₀
  let f := fun v : n ⊕ n ⊕ d → ℝ ↦ glcpObjective (glcpUnpack v)
  have hfeas (p : (n → ℝ) × (n → ℝ) × (d → ℝ)) :
      glcpPack p ∈ P.primalFeasible ↔ p ∈ glcpFeasible A B C q :=
    glcpLinearizedProgram_mem_primalFeasible A B C q p₀ p
  have hcontinuous : Continuous f := by
    unfold f glcpObjective glcpUnpack dotProduct
    fun_prop
  have hmono : MonotoneOn f (Ici 0) := by
    intro v hv w hw hvw
    exact Finset.sum_le_sum fun j _ ↦ mul_le_mul (hvw (Sum.inl j)) (hvw (Sum.inr (Sum.inl j)))
      (hv (Sum.inr (Sum.inl j))) (hw (Sum.inl j))
  obtain ⟨v, hv, hmin⟩ := P.polyhedral_primalFeasible.exists_isMinOn_of_subset_nonnegative
    ⟨glcpPack p₀, (hfeas p₀).mpr hp₀⟩ (fun _ hw ↦ hw.2) hcontinuous.continuousOn hmono
  have hf₀ : glcpUnpack v ∈ glcpFeasible A B C q :=
    (hfeas _).mp ((glcpPack_unpack v).symm ▸ hv)
  refine ⟨glcpUnpack v, hf₀, isMinOn_iff.mpr fun p hp ↦ ?_⟩
  have h := isMinOn_iff.mp hmin (glcpPack p) ((hfeas p).mpr hp)
  simpa only [f, glcpUnpack_pack] using h

private noncomputable def glcpQuadraticPart (n d : Type*) : Matrix (n ⊕ n ⊕ d) (n ⊕ n ⊕ d) ℝ := by
  classical
  let I := Matrix.fromCols (1 : Matrix n n ℝ) (0 : Matrix n d ℝ)
  exact Matrix.fromBlocks 0 I Iᵀ 0

omit [Fintype m] [Fintype n] [Fintype d] in
private theorem glcpQuadraticPart_isSymm : (glcpQuadraticPart n d).IsSymm := by
  classical
  change (glcpQuadraticPart n d)ᵀ = glcpQuadraticPart n d
  simp [glcpQuadraticPart, Matrix.fromBlocks_transpose]

omit [Fintype m] in
private theorem glcpQuadraticPart_mulVec_pack (p : (n → ℝ) × (n → ℝ) × (d → ℝ)) :
    glcpQuadraticPart n d *ᵥ glcpPack p = Sum.elim p.2.1 (Sum.elim p.1 0) := by
  classical
  rw [glcpQuadraticPart, Matrix.fromBlocks_mulVec]
  funext i
  rcases i with i | i
  · simp [glcpPack, fromCols, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply,
      Function.swap]
  · rcases i with i | i <;>
      simp [glcpPack, fromCols, Matrix.mulVec, dotProduct, Matrix.one_apply, Function.swap]

omit [Fintype m] in
private theorem glcpQuadraticPart_objective (p : (n → ℝ) × (n → ℝ) × (d → ℝ)) :
    quadraticProgramObjective (glcpQuadraticPart n d) 0 (glcpPack p) = glcpObjective p := by
  rw [quadraticProgramObjective, glcpQuadraticPart_mulVec_pack]
  simp only [glcpPack, glcpObjective, add_zero, dotProduct, Fintype.sum_sum_type,
    Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, mul_zero, zero_mul, Finset.sum_const_zero]
  rw [show (∑ i, p.2.1 i * p.1 i) = ∑ i, p.1 i * p.2.1 i from
    Finset.sum_congr rfl (fun i _ ↦ mul_comm _ _)]
  ring

/-- **§9.3** of [ye1997interior]. A feasible generalized linear complementarity problem
has a KKT certificate. A global minimizer exists and its first-order optimality yields the
certificate from its linearized program. -/
theorem exists_glcp_kkt_of_feasible {A B : Matrix m n ℝ} {C : Matrix m d ℝ} {q : m → ℝ}
    (hne : (glcpFeasible A B C q).Nonempty) :
    ∃ p π, IsGlcpKKTPoint A B C q p π := by
  obtain ⟨p, hp, hpmin⟩ := exists_glcp_globalMinimizer hne
  let P := glcpLinearizedProgram A B C q p
  let Q := glcpQuadraticPart n d
  have hF (w : (n → ℝ) × (n → ℝ) × (d → ℝ)) :
      glcpPack w ∈ quadraticProgramFeasible P.A q ↔ w ∈ glcpFeasible A B C q :=
    glcpLinearizedProgram_mem_primalFeasible A B C q p w
  have hpQ : glcpPack p ∈ quadraticProgramOptimal Q P.A q 0 := by
    refine ⟨(hF p).mpr hp, isMinOn_iff.mpr fun v hv ↦ ?_⟩
    let w := glcpUnpack v
    have hvw : glcpPack w = v := glcpPack_unpack v
    rw [← hvw] at hv ⊢
    change quadraticProgramObjective (glcpQuadraticPart n d) 0 (glcpPack p) ≤
      quadraticProgramObjective (glcpQuadraticPart n d) 0 (glcpPack w)
    rw [glcpQuadraticPart_objective, glcpQuadraticPart_objective]
    exact isMinOn_iff.mp hpmin w ((hF w).mp hv)
  refine ⟨p, (exists_IsGlcpKKTPoint_iff_min_linearized hp).mpr fun w hw ↦ ?_⟩
  have h := quadraticProgram_firstOrder_of_optimal glcpQuadraticPart_isSymm hpQ ((hF w).mpr hw)
  change 0 ≤ (glcpQuadraticPart n d *ᵥ glcpPack p + 0) ⬝ᵥ (glcpPack w - glcpPack p) at h
  rw [add_zero, dotProduct_sub, sub_nonneg, glcpQuadraticPart_mulVec_pack] at h
  change P.primalObjective (glcpPack p) ≤ P.primalObjective (glcpPack w) at h
  exact (glcpLinearizedProgram_objective A B C q p p).symm.le.trans
    (h.trans (glcpLinearizedProgram_objective A B C q p w).le)

end Ye
