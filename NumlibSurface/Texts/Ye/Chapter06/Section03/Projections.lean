/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.LinearAlgebra.Matrix.LeastSquares.Constrained
import NumlibSurface.Texts.Ye.Chapter06.Section03.Threshold
import NumlibSurface.Texts.Ye.Chapter07.Section02.DirectionBlocks

/-!
# Ye, Section 6.3.1: Exact projection and certification for the termination test

This module defines the termination scheme of Section 6.3.1 of [ye1997interior]. From the current
iterate, the proposed primal support $P$ consists of the columns with $x_j^k > s_j^k$. The
projections (PP1) and (DP1) are Euclidean least-squares problems that move $x_P$ and $s_Z$ onto the
affine equations of the LP with the current homogenizing coordinate; (PP2) and (DP2) handle the
zero-scale branch. The module proves attainment of the projections and the optimality certificates
they give.
-/

open Matrix Set
open scoped BigOperators Matrix

namespace Ye

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

private abbrev euclid {ι : Type*} (u : ι → ℝ) : EuclideanSpace ℝ ι := WithLp.toLp 2 u

/-- The proposed original primal support, obtained by comparing the current
original primal and slack variables. -/
noncomputable def homogeneousProjectionSupport (a : HomogeneousSelfDualPoint m n) : Finset n :=
  Finset.univ.filter fun i ↦ a.s i < a.x i

omit [Fintype m] [DecidableEq n] in
/-- A column $i$ belongs to the proposed primal support exactly when $s_i < x_i$ at the iterate. -/
@[simp] theorem mem_homogeneousProjectionSupport {a : HomogeneousSelfDualPoint m n} {i : n} :
    i ∈ homogeneousProjectionSupport a ↔ a.s i < a.x i := by
  simp [homogeneousProjectionSupport]

/-- PP1 and DP1 use the current positive homogenizing coordinate. PP2 and DP2
use scale zero. -/
noncomputable def homogeneousProjectionScale (a : HomogeneousSelfDualPoint m n) : ℝ :=
  if a.kappa < a.tau then a.tau else 0

/-- The projected primal coordinates on the proposed support and the
projected free dual multiplier. -/
structure HomogeneousTerminationProjection (I : Finset n) where
  primalBlock : I → ℝ
  multiplier : m → ℝ

/-- Extend the projected primal block by zero. -/
def HomogeneousTerminationProjection.primal {I : Finset n}
    (p : HomogeneousTerminationProjection (m := m) I) : n → ℝ :=
  fun j ↦ if hj : j ∈ I then p.primalBlock ⟨j, hj⟩ else 0

/-- Recover the original slack from the projected multiplier and scale. -/
def HomogeneousTerminationProjection.slack (P : LinearProgram m n) {I : Finset n}
    (p : HomogeneousTerminationProjection (m := m) I) (t : ℝ) : n → ℝ :=
  t • P.c - P.Aᵀ *ᵥ p.multiplier

/-- The candidate scalar slack in the zero-scale branch. -/
def HomogeneousTerminationProjection.margin (P : LinearProgram m n) {I : Finset n}
    (p : HomogeneousTerminationProjection (m := m) I) : ℝ :=
  P.b ⬝ᵥ p.multiplier - P.c ⬝ᵥ p.primal

/-- **§6.3.1** of [ye1997interior]. The two Euclidean least-squares problems
(PP1, DP1) at scale $\tau$, or (PP2, DP2) at scale zero. The sign change in
the dual residual leaves its Euclidean norm unchanged. -/
def IsHomogeneousTerminationProjection (P : LinearProgram m n)
    (a : HomogeneousSelfDualPoint m n) (I : Finset n) (t : ℝ)
    (p : HomogeneousTerminationProjection (m := m) I) : Prop :=
  open Classical in
  let B := lpColumnBlock P.A I
  let C := lpColumnBlock P.A Iᶜ
  IsLSESolution (1 : Matrix I I ℝ) (euclid (fun j : I ↦ a.x j))
    B (euclid (t • P.b)) (euclid p.primalBlock) ∧
  IsLSESolution Cᵀ (euclid (t • (fun j : ↥(Iᶜ) ↦ P.c j) - (fun j : ↥(Iᶜ) ↦ a.s j)))
    Bᵀ (euclid (t • (fun j : I ↦ P.c j))) (euclid p.multiplier)

/-- **§6.3.1** of [ye1997interior]. Attempt both projection problems on the
support and scale selected by the current iterate. -/
noncomputable def homogeneousTerminationProjections (P : LinearProgram m n)
    (a : HomogeneousSelfDualPoint m n) :
    Option (HomogeneousTerminationProjection (m := m) (homogeneousProjectionSupport a)) :=
  open Classical in
  if h : ∃ p, IsHomogeneousTerminationProjection P a (homogeneousProjectionSupport a)
      (homogeneousProjectionScale a) p then
    some (Classical.choose h)
  else none

/-- The two constrained minima are attained whenever the primal and dual
projection equations are consistent. -/
theorem exists_homogeneousTerminationProjection (P : LinearProgram m n)
    (a : HomogeneousSelfDualPoint m n) (I : Finset n) (t : ℝ)
    (hp : ∃ x : I → ℝ, lpColumnBlock P.A I *ᵥ x = t • P.b)
    (hd : ∃ y : m → ℝ, (lpColumnBlock P.A I)ᵀ *ᵥ y = t • (fun j : I ↦ P.c j)) :
    ∃ p, IsHomogeneousTerminationProjection P a I t p := by
  classical
  let B := lpColumnBlock P.A I
  let C := lpColumnBlock P.A Iᶜ
  obtain ⟨x, hx⟩ := hp
  obtain ⟨y, hy⟩ := hd
  obtain ⟨u, hu⟩ := (existsUnique_isLSESolution (A := (1 : Matrix I I ℝ))
    (b := euclid (fun j : I ↦ a.x j)) (B := B)
    (d := euclid (t • P.b)) ⟨euclid x, congrArg euclid hx⟩).1
  obtain ⟨v, hv⟩ := (existsUnique_isLSESolution (A := Cᵀ)
    (b := euclid (t • (fun j : ↥(Iᶜ) ↦ P.c j) - (fun j : ↥(Iᶜ) ↦ a.s j)))
    (B := Bᵀ) (d := euclid (t • (fun j : I ↦ P.c j))) ⟨euclid y, congrArg euclid hy⟩).1
  exact ⟨⟨u.ofLp, v.ofLp⟩, by
    simpa only [IsHomogeneousTerminationProjection, WithLp.toLp_ofLp] using And.intro hu hv⟩

/-- The attempted projection returns certified minimizers precisely when the
two minimizers exist on the selected branch. -/
theorem homogeneousTerminationProjections_spec {P : LinearProgram m n}
    {a : HomogeneousSelfDualPoint m n} :
    (∃ p, homogeneousTerminationProjections P a = some p ∧
      IsHomogeneousTerminationProjection P a (homogeneousProjectionSupport a)
        (homogeneousProjectionScale a) p) ↔
    ∃ p, IsHomogeneousTerminationProjection P a (homogeneousProjectionSupport a)
      (homogeneousProjectionScale a) p := by
  classical
  constructor
  · rintro ⟨p, _, hp⟩
    exact ⟨p, hp⟩
  · intro h
    exact ⟨Classical.choose h, dite_eq_left h, Classical.choose_spec h⟩

namespace IsHomogeneousTerminationProjection

variable {P : LinearProgram m n} {a : HomogeneousSelfDualPoint m n}
  {I : Finset n} {t : ℝ} {p : HomogeneousTerminationProjection (m := m) I}

/-- The primal and multiplier coordinates satisfy both affine constraints. -/
theorem affine (h : IsHomogeneousTerminationProjection P a I t p) :
    lpColumnBlock P.A I *ᵥ p.primalBlock = t • P.b ∧
      (lpColumnBlock P.A I)ᵀ *ᵥ p.multiplier = t • (fun j : I ↦ P.c j) :=
  by
    classical
    exact ⟨congrArg WithLp.ofLp h.1.feasible, congrArg WithLp.ofLp h.2.feasible⟩

/-- The projected primal displacement is smallest in Euclidean norm. -/
theorem primal_norm_le (h : IsHomogeneousTerminationProjection P a I t p)
    {x : I → ℝ} (hx : lpColumnBlock P.A I *ᵥ x = t • P.b) :
    ‖euclid (p.primalBlock - fun j : I ↦ a.x j)‖ ≤
      ‖euclid (x - fun j : I ↦ a.x j)‖ := by
  classical
  have he := h.1.le (euclid x) (congrArg euclid hx)
  simpa only [toEuclideanLin_one_apply, WithLp.toLp_sub] using he

/-- The projected slack displacement on the complementary support is
smallest in Euclidean norm. -/
theorem slack_norm_le (h : IsHomogeneousTerminationProjection P a I t p)
    {y : m → ℝ} (hy : (lpColumnBlock P.A I)ᵀ *ᵥ y = t • (fun j : I ↦ P.c j)) :
    let C := lpColumnBlock P.A Iᶜ
    let c : ↥(Iᶜ) → ℝ := fun j ↦ P.c j
    let s : ↥(Iᶜ) → ℝ := fun j ↦ a.s j
    ‖euclid ((fun j : ↥(Iᶜ) ↦ p.slack P t j) - s)‖ ≤ ‖euclid (t • c - Cᵀ *ᵥ y - s)‖ := by
  classical
  intro C c s
  have he := h.2.le (euclid y) (congrArg euclid hy)
  have hp : (fun j : ↥(Iᶜ) ↦ p.slack P t j) - s = -(Cᵀ *ᵥ p.multiplier - (t • c - s)) := by
    rw [lpColumnBlock_transpose_mulVec]
    change t • c - (fun j : ↥(Iᶜ) ↦ (P.Aᵀ *ᵥ p.multiplier) j) - s = _
    abel
  have hy' : t • c - Cᵀ *ᵥ y - s = -(Cᵀ *ᵥ y - (t • c - s)) := by abel
  unfold euclid
  rw [hp, hy', WithLp.toLp_neg, WithLp.toLp_neg, norm_neg, norm_neg]
  simpa only [toEuclideanLin_apply, WithLp.toLp_sub] using he

/-- After extending the two projected blocks, the primal and dual equations
hold at the chosen scale, with slack zero on the primal support. -/
theorem scaled_feasible (h : IsHomogeneousTerminationProjection P a I t p) :
    P.A *ᵥ p.primal = t • P.b ∧ P.Aᵀ *ᵥ p.multiplier + p.slack P t = t • P.c ∧
      ∀ j ∈ I, p.slack P t j = 0 := by
  have hxI : (fun j : I ↦ p.primal j) = p.primalBlock := by
    funext j
    simp only [HomogeneousTerminationProjection.primal, dite_eq_left j.2]
  have hxZ : (fun j : ↥(Iᶜ) ↦ p.primal j) = 0 := by
    funext j
    simp only [HomogeneousTerminationProjection.primal, dite_eq_right (Finset.mem_compl.mp j.2),
      Pi.zero_apply]
  refine ⟨?_, add_sub_cancel _ _, ?_⟩
  · have he := lpColumnBlock_mulVec_add_compl P.A I p.primal
    rw [hxI, hxZ, mulVec_zero, add_zero, h.affine.1] at he
    exact he.symm
  · intro j hj
    have hEq := congrFun h.affine.2 ⟨j, hj⟩
    change (P.Aᵀ *ᵥ p.multiplier) j = t * P.c j at hEq
    change t * P.c j - (P.Aᵀ *ᵥ p.multiplier) j = 0
    exact sub_eq_zero.mpr hEq.symm

private theorem nonnegative (h : IsHomogeneousTerminationProjection P a I t p)
    (hx : ∀ j : I, 0 ≤ p.primalBlock j) (hs : ∀ j : ↥(Iᶜ), 0 ≤ p.slack P t j) :
    0 ≤ p.primal ∧ 0 ≤ p.slack P t ∧ ∀ j, p.primal j * p.slack P t j = 0 := by
  refine ⟨fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_⟩
  · change 0 ≤ p.primal j
    by_cases hj : j ∈ I
    · simpa only [HomogeneousTerminationProjection.primal, dite_eq_left hj] using hx ⟨j, hj⟩
    · simp only [HomogeneousTerminationProjection.primal, dite_eq_right hj, le_refl]
  · change 0 ≤ p.slack P t j
    by_cases hj : j ∈ I
    · rw [h.scaled_feasible.2.2 j hj]
    · exact hs ⟨j, Finset.mem_compl.mpr hj⟩
  · by_cases hj : j ∈ I
    · rw [h.scaled_feasible.2.2 j hj, mul_zero]
    · simp only [HomogeneousTerminationProjection.primal, dite_eq_right hj, zero_mul]

/-- **§6.3.1, Case 1** of [ye1997interior]. Nonnegative projected variables at
positive scale give exact original primal and dual optima after division. -/
theorem optimal (h : IsHomogeneousTerminationProjection P a I t p) (ht : 0 < t)
    (hx : ∀ j : I, 0 ≤ p.primalBlock j) (hs : ∀ j : ↥(Iᶜ), 0 ≤ p.slack P t j) :
    t⁻¹ • p.primal ∈ P.primalOptimal ∧
      (t⁻¹ • p.multiplier, t⁻¹ • p.slack P t) ∈ P.dualOptimal := by
  obtain ⟨hAx, hAy, _⟩ := h.scaled_feasible
  obtain ⟨hxp, hsp, hzero⟩ := h.nonnegative hx hs
  have hf : t⁻¹ • p.primal ∈ P.primalFeasible := by
    refine ⟨?_, smul_nonneg (inv_nonneg.mpr ht.le) hxp⟩
    rw [mulVec_smul, hAx, smul_smul, inv_mul_cancel₀ ht.ne', one_smul]
  have hd : (t⁻¹ • p.multiplier, t⁻¹ • p.slack P t) ∈ P.dualFeasible := by
    refine ⟨?_, smul_nonneg (inv_nonneg.mpr ht.le) hsp⟩
    change P.Aᵀ *ᵥ (t⁻¹ • p.multiplier) + t⁻¹ • p.slack P t = P.c
    rw [mulVec_smul, ← smul_add, hAy, smul_smul, inv_mul_cancel₀ ht.ne', one_smul]
  have hobj := (P.objective_eq_iff_complementary hf hd).mpr (fun j ↦ by
    change (t⁻¹ * p.primal j) * (t⁻¹ * p.slack P t j) = 0
    rw [show (t⁻¹ * p.primal j) * (t⁻¹ * p.slack P t j) =
      t⁻¹ ^ 2 * (p.primal j * p.slack P t j) by ring, hzero, mul_zero])
  refine ⟨(P.strong_duality_theorem_1_12 _).mpr ⟨hf, _, hd, hobj⟩, ⟨hd, ?_⟩⟩
  intro ys hys
  exact (P.weak_duality_theorem_1_11 hf hys).trans hobj.le

/-- **§6.3.1, Case 2** of [ye1997interior]. A positive combined margin of the
nonnegative zero-scale projection gives an original Farkas certificate. -/
theorem certificate (h : IsHomogeneousTerminationProjection P a I 0 p)
    (hx : ∀ j : I, 0 ≤ p.primalBlock j) (hs : ∀ j : ↥(Iᶜ), 0 ≤ p.slack P 0 j)
    (hκ : 0 < p.margin P) :
    (P.Aᵀ *ᵥ p.multiplier ≤ 0 ∧ 0 < P.b ⬝ᵥ p.multiplier) ∨
      (P.A *ᵥ p.primal = 0 ∧ 0 ≤ p.primal ∧ P.c ⬝ᵥ p.primal < 0) := by
  obtain ⟨hAx, hAy, _⟩ := h.scaled_feasible
  obtain ⟨hxp, hsp, _⟩ := h.nonnegative hx hs
  by_cases hb : 0 < P.b ⬝ᵥ p.multiplier
  · left
    refine ⟨fun j ↦ ?_, hb⟩
    change (P.Aᵀ *ᵥ p.multiplier) j ≤ 0
    have he := congrFun hAy j
    simp only [Pi.add_apply, zero_smul, Pi.zero_apply] at he
    have hsj : 0 ≤ p.slack P 0 j := hsp j
    linarith only [he, hsj]
  · right
    refine ⟨by simpa only [zero_smul] using hAx, hxp, ?_⟩
    unfold HomogeneousTerminationProjection.margin at hκ
    linarith only [hκ, le_of_not_gt hb]

end IsHomogeneousTerminationProjection

end Ye
