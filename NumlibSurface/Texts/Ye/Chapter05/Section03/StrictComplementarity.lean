/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter05.Section03.Optimum
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Ye, Section 5.3.1: Strict complementarity in the homogeneous embedding

Theorem 5.6 of [ye1997interior]. Splitting each free variable of (HSDP) into two nonnegative
variables gives an ordinary linear program, whose strictly complementary solution (Theorem 1.14)
yields a strictly self-complementary solution of (HSDP): an optimal solution with $\theta^* = 0$,
$x^* + s^* > 0$ and $\tau^* + \kappa^* > 0$. This module proves part (v) and collects all five
parts.

## Main results

* Theorem 5.6(v), `Ye.exists_homogeneousSelfDual_strictlySelfComplementary`: a strictly
  self-complementary solution exists.
* Theorem 5.6, `Ye.theorem_5_6`: the five parts of the theorem.

## Deviations from the source

* **Theorem 5.6(iii)** (correction). The bound on the free multiplier $y$ assumes independent rows
  of $A$; no counterexample has been formalized. See `Ye.theorem_5_6`.
-/

namespace Ye

open Matrix Set

variable {f k : Type*} [Fintype f] [Fintype k]

private noncomputable def mixedSkewStandard (H : Matrix (f ⊕ k) (f ⊕ k) ℝ) (b : f ⊕ k → ℝ) :
    LinearProgram (f ⊕ k) ((f ⊕ k) ⊕ (f ⊕ k)) := by
  classical
  exact ⟨fromCols H (fromCols (-(H.submatrix id Sum.inl))
    (-((1 : Matrix (f ⊕ k) (f ⊕ k) ℝ).submatrix id Sum.inr))),
    b, Sum.elim (-b) (Sum.elim (b ∘ Sum.inl) (0 : k → ℝ))⟩

private def mixedSkewPrimalPoint (u : (f ⊕ k) ⊕ (f ⊕ k) → ℝ) : f ⊕ k → ℝ :=
  (u ∘ Sum.inl) - Sum.elim (fun i ↦ u (Sum.inr (Sum.inl i))) (0 : k → ℝ)

private def mixedSkewPrimalSlack (u : (f ⊕ k) ⊕ (f ⊕ k) → ℝ) : k → ℝ :=
  fun i ↦ u (Sum.inr (Sum.inr i))

private theorem mixedSkewStandard_mulVec
    (H : Matrix (f ⊕ k) (f ⊕ k) ℝ) (b : f ⊕ k → ℝ)
    (u : (f ⊕ k) ⊕ (f ⊕ k) → ℝ) :
    (mixedSkewStandard H b).A *ᵥ u =
      H *ᵥ mixedSkewPrimalPoint u - Sum.elim (0 : f → ℝ) (mixedSkewPrimalSlack u) := by
  classical
  unfold mixedSkewStandard mixedSkewPrimalPoint mixedSkewPrimalSlack
  dsimp only
  rw [fromCols_mulVec, fromCols_mulVec, neg_mulVec, neg_mulVec, mulVec_sub]
  have hleft (a : f → ℝ) :
      H *ᵥ Sum.elim a (0 : k → ℝ) = H.submatrix id Sum.inl *ᵥ a := by
    ext i
    simp [Matrix.mulVec, dotProduct, Matrix.submatrix, Fintype.sum_sum_type, id]
  have hright (a : k → ℝ) :
      ((1 : Matrix (f ⊕ k) (f ⊕ k) ℝ).submatrix id Sum.inr) *ᵥ a = Sum.elim (0 : f → ℝ) a := by
    have h : (1 : Matrix (f ⊕ k) (f ⊕ k) ℝ) *ᵥ Sum.elim (0 : f → ℝ) a =
        ((1 : Matrix (f ⊕ k) (f ⊕ k) ℝ).submatrix id Sum.inr) *ᵥ a := by
      ext i
      simp [Matrix.mulVec, dotProduct, Matrix.submatrix, Fintype.sum_sum_type]
      rfl
    rwa [one_mulVec, eq_comm] at h
  rw [hleft, hright]
  abel

private theorem mixedSkewStandard_primalObjective
    (H : Matrix (f ⊕ k) (f ⊕ k) ℝ) (b : f ⊕ k → ℝ)
    (u : (f ⊕ k) ⊕ (f ⊕ k) → ℝ) :
    (mixedSkewStandard H b).primalObjective u = (-b) ⬝ᵥ mixedSkewPrimalPoint u := by
  simp [LinearProgram.primalObjective, mixedSkewStandard, mixedSkewPrimalPoint, dotProduct,
    Fintype.sum_sum_type, mul_sub, neg_mul, Finset.sum_add_distrib, Finset.sum_neg_distrib]

private theorem mixedSkewStandard_transpose_inl
    (H : Matrix (f ⊕ k) (f ⊕ k) ℝ) (b y : f ⊕ k → ℝ) (i : f ⊕ k) :
    ((mixedSkewStandard H b).Aᵀ *ᵥ y) (Sum.inl i) = (Hᵀ *ᵥ y) i := rfl

private theorem mixedSkewStandard_transpose_free
    (H : Matrix (f ⊕ k) (f ⊕ k) ℝ) (b y : f ⊕ k → ℝ) (i : f) :
    ((mixedSkewStandard H b).Aᵀ *ᵥ y) (Sum.inr (Sum.inl i)) = -(Hᵀ *ᵥ y) (Sum.inl i) := by
  change ((-(H.submatrix id Sum.inl))ᵀ *ᵥ y) i = _
  rw [transpose_neg, neg_mulVec]
  rfl

private theorem mixedSkewStandard_transpose_slack
    (H : Matrix (f ⊕ k) (f ⊕ k) ℝ) (b y : f ⊕ k → ℝ) (i : k) :
    ((mixedSkewStandard H b).Aᵀ *ᵥ y) (Sum.inr (Sum.inr i)) = -y (Sum.inr i) := by
  classical
  change ((-((1 : Matrix (f ⊕ k) (f ⊕ k) ℝ).submatrix id Sum.inr))ᵀ *ᵥ y) i = _
  rw [transpose_neg, neg_mulVec, Pi.neg_apply, neg_inj]
  change ((1 : Matrix (f ⊕ k) (f ⊕ k) ℝ)ᵀ *ᵥ y) (Sum.inr i) = _
  simp

private theorem mixedSkewStandard_dual_lift
    {H : Matrix (f ⊕ k) (f ⊕ k) ℝ} (hH : Hᵀ = -H)
    {b y : f ⊕ k → ℝ} {s : k → ℝ} (h : H *ᵥ y = b + Sum.elim (0 : f → ℝ) s)
    (hy : ∀ i, 0 ≤ y (Sum.inr i)) (hs : 0 ≤ s) :
    (y, Sum.elim (Sum.elim (0 : f → ℝ) s) (Sum.elim (0 : f → ℝ) (y ∘ Sum.inr))) ∈
      (mixedSkewStandard H b).dualFeasible := by
  rw [LinearProgram.mem_dualFeasible]
  refine ⟨funext fun i ↦ ?_, fun i ↦ ?_⟩
  · cases i with
    | inl i =>
      change ((mixedSkewStandard H b).Aᵀ *ᵥ y) (Sum.inl i) + Sum.elim (0 : f → ℝ) s i = -b i
      rw [mixedSkewStandard_transpose_inl, hH, neg_mulVec, h, Pi.neg_apply, Pi.add_apply]
      abel
    | inr i =>
      cases i with
      | inl i =>
        change ((mixedSkewStandard H b).Aᵀ *ᵥ y) (Sum.inr (Sum.inl i)) + 0 = b (Sum.inl i)
        rw [mixedSkewStandard_transpose_free, hH, neg_mulVec, h, Pi.neg_apply, Pi.add_apply]
        simp
      | inr i =>
        change ((mixedSkewStandard H b).Aᵀ *ᵥ y) (Sum.inr (Sum.inr i)) + y (Sum.inr i) = 0
        rw [mixedSkewStandard_transpose_slack, neg_add_cancel]
  · rcases i with (i | i) <;> rcases i with (i | i)
    · exact le_rfl
    · exact hs i
    · exact le_rfl
    · exact hy i

private theorem mixedSkewStandard_dual_project
    {H : Matrix (f ⊕ k) (f ⊕ k) ℝ} (hH : Hᵀ = -H)
    {b y : f ⊕ k → ℝ} {w : (f ⊕ k) ⊕ (f ⊕ k) → ℝ}
    (h : (y, w) ∈ (mixedSkewStandard H b).dualFeasible) :
    H *ᵥ y = b + Sum.elim (0 : f → ℝ) (fun i ↦ w (Sum.inl (Sum.inr i))) ∧
      (∀ i, 0 ≤ y (Sum.inr i)) := by
  have hm (i : f ⊕ k) : (H *ᵥ y) i = b i + w (Sum.inl i) := by
    have h₁ := congrFun h.1 (Sum.inl i)
    change ((mixedSkewStandard H b).Aᵀ *ᵥ y) (Sum.inl i) + w (Sum.inl i) = -b i at h₁
    rw [mixedSkewStandard_transpose_inl, hH, neg_mulVec, Pi.neg_apply] at h₁
    linarith only [h₁]
  constructor
  · ext i
    cases i with
    | inl i =>
      have h₁ := congrFun h.1 (Sum.inr (Sum.inl i))
      change ((mixedSkewStandard H b).Aᵀ *ᵥ y) (Sum.inr (Sum.inl i)) +
        w (Sum.inr (Sum.inl i)) = b (Sum.inl i) at h₁
      rw [mixedSkewStandard_transpose_free, hH, neg_mulVec, Pi.neg_apply, neg_neg, hm] at h₁
      have hpos₁ : 0 ≤ w (Sum.inl (Sum.inl i)) := h.2 _
      have hpos₂ : 0 ≤ w (Sum.inr (Sum.inl i)) := h.2 _
      change (H *ᵥ y) (Sum.inl i) = b (Sum.inl i) + 0
      linarith only [hm (Sum.inl i), h₁, hpos₁, hpos₂]
    | inr i => exact hm (Sum.inr i)
  · intro i
    have h₁ := congrFun h.1 (Sum.inr (Sum.inr i))
    change ((mixedSkewStandard H b).Aᵀ *ᵥ y) (Sum.inr (Sum.inr i)) +
      w (Sum.inr (Sum.inr i)) = 0 at h₁
    rw [mixedSkewStandard_transpose_slack] at h₁
    have hpos : 0 ≤ w (Sum.inr (Sum.inr i)) := h.2 _
    linarith only [h₁, hpos]

private theorem mixedSkewObjective_nonneg
    {H : Matrix (f ⊕ k) (f ⊕ k) ℝ} (hH : Hᵀ = -H)
    {b z : f ⊕ k → ℝ} {s : k → ℝ} (h : H *ᵥ z = b + Sum.elim (0 : f → ℝ) s)
    (hz : ∀ i, 0 ≤ z (Sum.inr i)) (hs : 0 ≤ s) :
    0 ≤ (-b) ⬝ᵥ z := by
  have he : z ⬝ᵥ (Hᵀ *ᵥ z) = z ⬝ᵥ (H *ᵥ z) := by
    rw [dotProduct_transpose_mulVec, dotProduct_comm]
  rw [hH, neg_mulVec, dotProduct_neg, h, dotProduct_add] at he
  have hp : 0 ≤ z ⬝ᵥ Sum.elim (0 : f → ℝ) s := by
    unfold dotProduct
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add]
    exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hz i) (hs i)
  rw [neg_dotProduct, dotProduct_comm b]
  linarith only [he, hp]

/-- A feasible mixed skew-symmetric linear program has a zero-objective point
whose nonnegative primal coordinates and surpluses are strictly complementary. -/
theorem exists_mixedSkew_strictlySelfComplementary
    {H : Matrix (f ⊕ k) (f ⊕ k) ℝ} (hH : Hᵀ = -H)
    {b z₀ : f ⊕ k → ℝ} {s₀ : k → ℝ} (h₀ : H *ᵥ z₀ = b + Sum.elim (0 : f → ℝ) s₀)
    (hz₀ : ∀ i, 0 ≤ z₀ (Sum.inr i)) (hs₀ : 0 ≤ s₀) :
    ∃ z : f ⊕ k → ℝ, ∃ s : k → ℝ,
      H *ᵥ z = b + Sum.elim (0 : f → ℝ) s ∧ 0 ≤ s ∧ (-b) ⬝ᵥ z = 0 ∧
        (∀ i, 0 ≤ z (Sum.inr i)) ∧ ∀ i, 0 < z (Sum.inr i) + s i := by
  let P := mixedSkewStandard H b
  let u₀ : (f ⊕ k) ⊕ (f ⊕ k) → ℝ :=
    Sum.elim (Sum.elim (fun i ↦ max (z₀ (Sum.inl i)) 0) (z₀ ∘ Sum.inr))
      (Sum.elim (fun i ↦ max (-z₀ (Sum.inl i)) 0) s₀)
  have hzu : mixedSkewPrimalPoint u₀ = z₀ := by
    ext (i | i)
    · change max (z₀ (Sum.inl i)) 0 - max (-z₀ (Sum.inl i)) 0 = z₀ (Sum.inl i)
      rcases le_total 0 (z₀ (Sum.inl i)) with hp | hn
      · rw [max_eq_left hp, max_eq_right (neg_nonpos.mpr hp), sub_zero]
      · rw [max_eq_right hn, max_eq_left (neg_nonneg.mpr hn), zero_sub, neg_neg]
    · change z₀ (Sum.inr i) - 0 = z₀ (Sum.inr i)
      exact sub_zero _
  have hp : P.primalFeasible.Nonempty := by
    refine ⟨u₀, ?_, ?_⟩
    · change (mixedSkewStandard H b).A *ᵥ u₀ = b
      rw [mixedSkewStandard_mulVec, hzu, h₀]
      exact add_sub_cancel_right _ _
    · rintro ((i | i) | (i | i))
      · exact le_max_right _ _
      · exact hz₀ i
      · exact le_max_right _ _
      · exact hs₀ i
  have hd : P.dualFeasible.Nonempty :=
    ⟨_, mixedSkewStandard_dual_lift hH h₀ hz₀ hs₀⟩
  obtain ⟨u, ⟨y, w⟩, hcompl⟩ := (P.strict_complementarity_theorem_1_14 hp hd).1
  let p := mixedSkewPrimalPoint u
  let s := mixedSkewPrimalSlack u
  let t (i : k) := w (Sum.inl (Sum.inr i))
  have hp₁ : H *ᵥ p = b + Sum.elim (0 : f → ℝ) s := by
    have h := hcompl.1.1
    change (mixedSkewStandard H b).A *ᵥ u = b at h
    rw [mixedSkewStandard_mulVec] at h
    exact sub_eq_iff_eq_add.mp h
  obtain ⟨hy₁, hy₂⟩ := mixedSkewStandard_dual_project hH hcompl.2.1
  have hp₂ (i : k) : 0 ≤ p (Sum.inr i) := by
    change 0 ≤ u (Sum.inl (Sum.inr i)) - 0
    rw [sub_zero]
    exact hcompl.1.2 (Sum.inl (Sum.inr i))
  have hs : 0 ≤ s := fun i ↦ hcompl.1.2 (Sum.inr (Sum.inr i))
  have ht : 0 ≤ t := fun i ↦ hcompl.2.1.2 (Sum.inl (Sum.inr i))
  have hcost := (P.objective_eq_iff_complementary hcompl.1 hcompl.2.1).mpr hcompl.2.2.1
  change (mixedSkewStandard H b).primalObjective u = b ⬝ᵥ y at hcost
  rw [mixedSkewStandard_primalObjective] at hcost
  have hp₀ : (-b) ⬝ᵥ p = 0 := by
    have h := mixedSkewObjective_nonneg hH hy₁ hy₂ ht
    rw [neg_dotProduct] at h
    exact le_antisymm (hcost ▸ neg_nonneg.mp h) (mixedSkewObjective_nonneg hH hp₁ hp₂ hs)
  have hy₀ : (-b) ⬝ᵥ y = 0 := by
    rw [neg_dotProduct, ← hcost, hp₀, neg_zero]
  refine ⟨(1 / 2 : ℝ) • (p + y), (1 / 2 : ℝ) • (s + t), ?_, ?_, ?_, ?_, ?_⟩
  · rw [mulVec_smul, mulVec_add, hp₁, hy₁]
    ext (i | i) <;> simp only [Pi.smul_apply, Pi.add_apply, Sum.elim_inl, Sum.elim_inr,
      smul_eq_mul, Pi.zero_apply] <;> ring
  · exact smul_nonneg (by norm_num) (add_nonneg hs ht)
  · rw [dotProduct_smul, dotProduct_add, hp₀, hy₀, add_zero, smul_zero]
  · intro i
    change 0 ≤ (1 / 2 : ℝ) * (p (Sum.inr i) + y (Sum.inr i))
    exact mul_nonneg (by norm_num) (add_nonneg (hp₂ i) (hy₂ i))
  · intro i
    have he := hcompl.2.2.2 (Sum.inl (Sum.inr i))
    change 0 < u (Sum.inl (Sum.inr i)) + t i at he
    have hp : p (Sum.inr i) = u (Sum.inl (Sum.inr i)) := sub_zero _
    rw [← hp] at he
    change 0 < (1 / 2 : ℝ) * (p (Sum.inr i) + y (Sum.inr i)) +
      (1 / 2 : ℝ) * (s i + t i)
    have hs₁ : 0 ≤ s i := hs i
    linarith only [he, hs₁, hy₂ i]

variable {m n : Type*} [Fintype m] [Fintype n]

local notation "I" => (m ⊕ Unit) ⊕ (n ⊕ Unit)

/-- The skew constraint matrix of the homogeneous embedding, with free
multipliers and the artificial coordinate ordered before the positive blocks. -/
def homogeneousSelfDualSkewMatrix (P : LinearProgram m n)
    (o : HomogeneousSelfDualOffsets m n) : Matrix I I ℝ
  | .inl (.inl _), .inl (.inl _) => 0
  | .inl (.inl i), .inl (.inr _) => o.b i
  | .inl (.inr _), .inl (.inl i) => -o.b i
  | .inl (.inr _), .inl (.inr _) => 0
  | .inl (.inl i), .inr (.inl j) => P.A i j
  | .inl (.inl i), .inr (.inr _) => -P.b i
  | .inl (.inr _), .inr (.inl j) => o.c j
  | .inl (.inr _), .inr (.inr _) => -o.z
  | .inr (.inl j), .inl (.inl i) => -P.A i j
  | .inr (.inl j), .inl (.inr _) => -o.c j
  | .inr (.inr _), .inl (.inl i) => P.b i
  | .inr (.inr _), .inl (.inr _) => o.z
  | .inr (.inl _), .inr (.inl _) => 0
  | .inr (.inl j), .inr (.inr _) => P.c j
  | .inr (.inr _), .inr (.inl j) => -P.c j
  | .inr (.inr _), .inr (.inr _) => 0

omit [Fintype m] [Fintype n] in
/-- The affine equations of the homogeneous embedding have skew-symmetric coefficients. -/
theorem homogeneousSelfDualSkewMatrix_transpose (P : LinearProgram m n)
    (o : HomogeneousSelfDualOffsets m n) :
    (homogeneousSelfDualSkewMatrix P o)ᵀ = -homogeneousSelfDualSkewMatrix P o := by
  ext i j
  rcases i with ((i | i) | (i | i)) <;> rcases j with ((j | j) | (j | j)) <;>
    simp [homogeneousSelfDualSkewMatrix, Matrix.transpose_apply, Matrix.neg_apply]

/-- Collect the two free and the two nonnegative primal blocks of the skew system. -/
def homogeneousSelfDualSkewPrimal (q : HomogeneousSelfDualPoint m n) : I → ℝ :=
  Sum.elim (Sum.elim q.y (fun _ ↦ q.theta)) (Sum.elim q.x (fun _ ↦ q.tau))

/-- Collect the nonnegative surplus blocks of the skew system. -/
def homogeneousSelfDualSkewSlack (q : HomogeneousSelfDualPoint m n) : n ⊕ Unit → ℝ :=
  Sum.elim q.s (fun _ ↦ q.kappa)

/-- The skew system has a single inhomogeneous normalization row. -/
def homogeneousSelfDualSkewRhs (o : HomogeneousSelfDualOffsets m n) : I → ℝ :=
  Sum.elim (Sum.elim (0 : m → ℝ) (fun _ ↦ -o.gap)) (0 : n ⊕ Unit → ℝ)

/-- Recover the embedded point from its skew-system primal and surplus blocks. -/
def homogeneousSelfDualOfSkewCoordinates (z : I → ℝ) (s : n ⊕ Unit → ℝ) :
    HomogeneousSelfDualPoint m n :=
  ⟨fun i ↦ z (Sum.inl (Sum.inl i)), fun j ↦ z (Sum.inr (Sum.inl j)),
    z (Sum.inr (Sum.inr ())), z (Sum.inl (Sum.inr ())), fun j ↦ s (Sum.inl j), s (Sum.inr ())⟩

omit [Fintype m] [Fintype n] in
/-- Recovering a point preserves the original skew primal coordinates. -/
@[simp]
theorem homogeneousSelfDualSkewPrimal_ofSkewCoordinates (z : I → ℝ) (s : n ⊕ Unit → ℝ) :
    homogeneousSelfDualSkewPrimal (homogeneousSelfDualOfSkewCoordinates z s) = z := by
  funext i
  rcases i with ((i | ⟨⟩) | (i | ⟨⟩)) <;> rfl

omit [Fintype m] [Fintype n] in
/-- Recovering a point preserves the original skew surplus coordinates. -/
@[simp]
theorem homogeneousSelfDualSkewSlack_ofSkewCoordinates (z : I → ℝ) (s : n ⊕ Unit → ℝ) :
    homogeneousSelfDualSkewSlack (homogeneousSelfDualOfSkewCoordinates z s) = s := by
  funext i
  rcases i with (i | ⟨⟩) <;> rfl

private theorem homogeneousSelfDualSkewMatrix_mulVec (P : LinearProgram m n)
    (o : HomogeneousSelfDualOffsets m n) (q : HomogeneousSelfDualPoint m n) :
    homogeneousSelfDualSkewMatrix P o *ᵥ homogeneousSelfDualSkewPrimal q =
      Sum.elim
        (Sum.elim (P.A *ᵥ q.x - q.tau • P.b + q.theta • o.b)
          (fun _ ↦ -(o.b ⬝ᵥ q.y) + o.c ⬝ᵥ q.x - o.z * q.tau))
        (Sum.elim (-(P.Aᵀ *ᵥ q.y) + q.tau • P.c - q.theta • o.c)
          (fun _ ↦ P.b ⬝ᵥ q.y - P.c ⬝ᵥ q.x + o.z * q.theta)) := by
  ext i
  rcases i with ((i | i) | (i | i)) <;>
    simp [homogeneousSelfDualSkewMatrix, homogeneousSelfDualSkewPrimal, Matrix.mulVec, dotProduct,
      Fintype.sum_sum_type, Matrix.transpose_apply, smul_eq_mul,
      Finset.sum_neg_distrib, neg_mul] <;>
    ring

/-- The skew matrix equation with explicit surpluses is equivalent to the
four affine equations of the homogeneous embedding. -/
theorem homogeneousSelfDualSkewMatrix_feasible (P : LinearProgram m n)
    (o : HomogeneousSelfDualOffsets m n) (q : HomogeneousSelfDualPoint m n) :
    homogeneousSelfDualSkewMatrix P o *ᵥ homogeneousSelfDualSkewPrimal q =
      homogeneousSelfDualSkewRhs o + Sum.elim (0 : m ⊕ Unit → ℝ) (homogeneousSelfDualSkewSlack q) ↔
    homogeneousSelfDualAffine P o q (-o.gap) := by
  rw [homogeneousSelfDualSkewMatrix_mulVec]
  constructor
  · intro h
    refine ⟨funext fun i ↦ ?_, funext fun j ↦ ?_, ?_, ?_⟩
    · simpa [homogeneousSelfDualSkewRhs, homogeneousSelfDualSkewSlack] using
        congrFun h (Sum.inl (Sum.inl i))
    · simpa [homogeneousSelfDualSkewRhs, homogeneousSelfDualSkewSlack] using
        congrFun h (Sum.inr (Sum.inl j))
    · simpa [homogeneousSelfDualSkewRhs, homogeneousSelfDualSkewSlack] using
        congrFun h (Sum.inr (Sum.inr ()))
    · simpa [homogeneousSelfDualSkewRhs, homogeneousSelfDualSkewSlack] using
        congrFun h (Sum.inl (Sum.inr ()))
  · rintro ⟨h₁, h₂, h₃, h₄⟩
    rw [h₁, h₂, h₃, h₄]
    ext i
    rcases i with ((i | i) | (i | i)) <;>
      simp [homogeneousSelfDualSkewRhs, homogeneousSelfDualSkewSlack]

private theorem homogeneousSelfDualSkewMatrix_objective (o : HomogeneousSelfDualOffsets m n)
    (q : HomogeneousSelfDualPoint m n) :
    (-homogeneousSelfDualSkewRhs o) ⬝ᵥ homogeneousSelfDualSkewPrimal q =
      homogeneousSelfDualObjective o q := by
  simp [homogeneousSelfDualSkewRhs, homogeneousSelfDualSkewPrimal, homogeneousSelfDualObjective,
    dotProduct, Fintype.sum_sum_type]


/-- **Theorem 5.6(v)** of [ye1997interior]. The homogeneous embedding has a
zero-objective point with strictly complementary coordinates. -/
theorem exists_homogeneousSelfDual_strictlySelfComplementary (P : LinearProgram m n)
    (x₀ : n → ℝ) (y₀ : m → ℝ) (s₀ : n → ℝ)
    (hx₀ : ∀ i, 0 < x₀ i) (hs₀ : ∀ i, 0 < s₀ i) :
    let o := homogeneousSelfDualOffsets P x₀ y₀ s₀
    ∃ q ∈ homogeneousSelfDualLP P o, q.theta = 0 ∧
      (∀ i, 0 < q.x i + q.s i) ∧ 0 < q.tau + q.kappa := by
  let o := homogeneousSelfDualOffsets P x₀ y₀ s₀
  let q₀ : HomogeneousSelfDualPoint m n := ⟨y₀, x₀, 1, 1, s₀, 1⟩
  have h₀ := (homogeneousSelfDualSkewMatrix_feasible P o q₀).mpr
    (homogeneousSelfDualStart_affine P x₀ y₀ s₀)
  have hx (i : n ⊕ Unit) : 0 ≤ homogeneousSelfDualSkewPrimal q₀ (Sum.inr i) := by
    cases i with
    | inl i => exact (hx₀ i).le
    | inr _ => exact zero_le_one
  have hs : 0 ≤ homogeneousSelfDualSkewSlack q₀ := by
    rintro (i | i)
    · exact (hs₀ i).le
    · exact zero_le_one
  obtain ⟨z, s, he, hnonnegS, hcost, hnonnegX, hstrict⟩ :=
    exists_mixedSkew_strictlySelfComplementary
      (homogeneousSelfDualSkewMatrix_transpose P o) h₀ hx hs
  let q := homogeneousSelfDualOfSkewCoordinates z s
  have hz : homogeneousSelfDualSkewPrimal q = z :=
    homogeneousSelfDualSkewPrimal_ofSkewCoordinates z s
  have hs' : homogeneousSelfDualSkewSlack q = s :=
    homogeneousSelfDualSkewSlack_ofSkewCoordinates z s
  have hq : q ∈ homogeneousSelfDualLP P o := by
    refine ⟨(homogeneousSelfDualSkewMatrix_feasible P o q).mp ?_,
      (fun j ↦ hnonnegX (Sum.inl j)), hnonnegX (Sum.inr ()),
      (fun j ↦ hnonnegS (Sum.inl j)), hnonnegS (Sum.inr ())⟩
    rwa [hz, hs']
  have hN : 0 < o.gap := add_pos_of_nonneg_of_pos
    (dotProduct_nonneg_of_nonneg (fun j ↦ (hx₀ j).le) (fun j ↦ (hs₀ j).le)) one_pos
  have hθ : q.theta = 0 := by
    rw [← hz, homogeneousSelfDualSkewMatrix_objective, homogeneousSelfDualObjective] at hcost
    exact (mul_eq_zero.mp hcost).resolve_left hN.ne'
  exact ⟨q, hq, hθ, fun j ↦ hstrict (Sum.inl j), hstrict (Sum.inr ())⟩

/-- **Theorem 5.6** of [ye1997interior]. The homogeneous embedding is
self-dual, admits its prescribed strictly feasible start, attains zero, and
has a strictly self-complementary optimum. Independent original constraint
rows bound the free multipliers on the optimal set.

**Correction.** The source asserts in part (iii) that the optimal solution set of (HSDP) is
bounded, with no assumption on $A$. Its proof (by self-duality) does not bound the free
multiplier $y$, which can move along $\ker A^T$ when the rows of $A$ are dependent. Here the
bound on $y$ assumes independent rows of $A$, and the four nonnegative blocks are bounded
without this assumption. The printed form is not established here, and no counterexample has
been formalized. -/
theorem theorem_5_6 (P : LinearProgram m n) (x₀ : n → ℝ)
    (y₀ : m → ℝ) (s₀ : n → ℝ) (hx₀ : ∀ i, 0 < x₀ i) (hs₀ : ∀ i, 0 < s₀ i) :
    let o := homogeneousSelfDualOffsets P x₀ y₀ s₀
    homogeneousSelfDualDual P o = homogeneousSelfDualLP P o ∧
      (⟨y₀, x₀, 1, 1, s₀, 1⟩ : HomogeneousSelfDualPoint m n) ∈ homogeneousSelfDualInterior P o ∧
      (∃ q ∈ homogeneousSelfDualLP P o, homogeneousSelfDualObjective o q = 0 ∧
        IsMinOn (homogeneousSelfDualObjective o) (homogeneousSelfDualLP P o) q) ∧
      (∀ q ∈ homogeneousSelfDualLP P o,
        q.x ⬝ᵥ q.s + q.tau * q.kappa = homogeneousSelfDualObjective o q) ∧
      (∀ q ∈ homogeneousSelfDualLP P o,
        IsMinOn (homogeneousSelfDualObjective o) (homogeneousSelfDualLP P o) q →
        q.tau ≤ o.gap ∧ q.kappa ≤ o.gap ∧
          (∀ i, q.x i ≤ o.gap / s₀ i) ∧ ∀ i, q.s i ≤ o.gap / x₀ i) ∧
      (LinearIndependent ℝ P.A → ∀ i, ∃ M : ℝ, ∀ q ∈ homogeneousSelfDualLP P o,
        IsMinOn (homogeneousSelfDualObjective o) (homogeneousSelfDualLP P o) q → |q.y i| ≤ M) ∧
      ∃ q ∈ homogeneousSelfDualLP P o, q.theta = 0 ∧
        (∀ i, 0 < q.x i + q.s i) ∧ 0 < q.tau + q.kappa := by
  dsimp only
  refine ⟨homogeneousSelfDualDual_eq _ _, homogeneousSelfDualStart_mem_interior P x₀ y₀ s₀ hx₀ hs₀,
    homogeneousSelfDual_has_minimum_zero P x₀ y₀ s₀ hx₀ hs₀,
    fun _ hq ↦ homogeneousSelfDual_gap hq.1, ?_, ?_,
    exists_homogeneousSelfDual_strictlySelfComplementary P x₀ y₀ s₀ hx₀ hs₀⟩
  · intro q hq hopt
    exact homogeneousSelfDual_zero_coordinate_bounds hx₀ hs₀ hq
      ((homogeneousSelfDual_isMinOn_iff_theta_eq_zero hx₀ hs₀ hq).mp hopt)
  · intro hA i
    obtain ⟨M, hM⟩ := homogeneousSelfDual_zero_multiplier_bound P hA hx₀ hs₀ i
    exact ⟨M, fun q hq hopt ↦ hM q hq
      ((homogeneousSelfDual_isMinOn_iff_theta_eq_zero hx₀ hs₀ hq).mp hopt)⟩

end Ye
