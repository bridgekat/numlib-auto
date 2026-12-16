/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.LinearAlgebra.Matrix.LeastSquares.Constrained
import NumlibSurface.Texts.Ye.Chapter05.Section02.Support

/-!
# Ye, Section 5.2.2: Projecting an interior point onto the optimal face

Section 5.2.2 of [ye1997interior] guesses the partition $P = \{j : x_j \ge s_j\}$, $Z$ its
complement, and solves the least-squares problems
$$\text{(PP)} \quad \min \|X_P^{-1}(x_P - x_P^k)\| \ \text{s.t.}\ A_Px_P = b, \qquad
\text{(DP)} \quad \min \|S_Z^{-1}A_Z^T(y - y^k)\| \ \text{s.t.}\ A_P^Ty = c_P.$$
If both relative corrections have norm less than one, the projected pair is strictly complementary
and optimal. This module defines the projection and the condition number $\zeta(A, b, c)$, using the
Moore–Penrose inverse so that $A_P$ may have dependent rows, and bounds the corrections by $\zeta$
times the size of the discarded block.

## Main definitions

* §5.2.2, `Ye.projectionConditionBound`: the condition number $\zeta$.
* §5.2.2, `Ye.IsLPOptimalFaceProjection`: the problems (PP) and (DP) in displacement form.
* §5.2.2, `Ye.projectOntoOptimalFace`: the projection for a proposed partition.

## Main results

* §5.2.2 and Exercise 5.2, `Ye.IsLPOptimalFaceProjection.strictlyComplementary`: corrections of norm
  less than one give a strictly complementary pair.
* §5.2.2, `Ye.IsLPOptimalFaceProjection.norm_le`: the corrections are bounded by $\zeta$ times the
  size of the discarded block divided by the smallest retained coordinate.

## Deviations from the source

* **§5.2.2, the estimate of the corrections** (reading). All norms are Euclidean, and the tolerance
  carries a factor $\sqrt n$. See `Ye.IsLPOptimalFaceProjection.norm_le`.
-/

open Matrix
open scoped Matrix Matrix.Norms.L2Operator

namespace Ye

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

private abbrev enVec {ι : Type*} (v : ι → ℝ) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 v

/-- **§5.2.2** of [ye1997interior]. The condition number bounds the Euclidean
operator mapping a residual from the complementary block to a correction on the
primal support. The Moore–Penrose expression also works with dependent block rows. -/
noncomputable def projectionConditionBound (A : Matrix m n ℝ) (I : Finset n) : ℝ :=
  open Classical in max 1 ‖(lpColumnBlock A I).pinv * lpColumnBlock A Iᶜ‖

/-- The projection condition bound is at least one. -/
theorem one_le_projectionConditionBound (A : Matrix m n ℝ) (I : Finset n) :
    1 ≤ projectionConditionBound A I := le_max_left _ _

/-- For a full-row-rank primal block, the projection condition number has the
inverse form of §5.2.2 of [ye1997interior]. -/
theorem projectionConditionBound_eq_fullRowRank [DecidableEq m]
    (A : Matrix m n ℝ) (I : Finset n) (hI : LinearIndependent ℝ (lpColumnBlock A I)) :
    projectionConditionBound A I =
      max 1 ‖(lpColumnBlock A I)ᵀ * (lpColumnBlock A I * (lpColumnBlock A I)ᵀ)⁻¹ *
        lpColumnBlock A Iᶜ‖ := by
  unfold projectionConditionBound
  rw [pinv_eq_conjTranspose_mul_inv_self_mul_conjTranspose hI]
  simp only [conjTranspose_eq_transpose_of_trivial]

/-- Relative primal displacement on the proposed positive support and the dual
multiplier displacement in the PP and DP problems of §5.2.2 of [ye1997interior]. -/
structure LPOptimalFaceDisplacement (I : Finset n) where
  primal : I → ℝ
  multiplier : m → ℝ

/-- **§5.2.2** of [ye1997interior]. This specifies both least-squares problems
(PP) and (DP) in displacement form, with the Euclidean objective norms. -/
def IsLPOptimalFaceProjection {P : LinearProgram m n}
    (q : PrimalDualPotentialState P) (I : Finset n) (d : LPOptimalFaceDisplacement (m := m) I) :
    Prop :=
  open Classical in
  let B := lpColumnBlock P.A I
  let C := lpColumnBlock P.A Iᶜ
  let X := Matrix.diagonal (fun i : I ↦ q.x i)
  let W := Matrix.diagonal (fun i : ↥(Iᶜ) ↦ (q.ys.2 i)⁻¹)
  IsLSESolution (1 : Matrix I I ℝ) 0 (B * X)
    (enVec (C *ᵥ (fun i : ↥(Iᶜ) ↦ q.x i))) (enVec d.primal) ∧
    IsLSESolution (W * Cᵀ) 0 Bᵀ (enVec (fun i : I ↦ q.ys.2 i)) (enVec d.multiplier)

/-- **§5.2.2** of [ye1997interior]. Solve PP and DP for a proposed partition and
return their minimizing displacements if the equations are consistent. -/
noncomputable def projectOntoOptimalFace {P : LinearProgram m n}
    (q : PrimalDualPotentialState P) (I : Finset n) :
    Option (LPOptimalFaceDisplacement (m := m) I) :=
  open Classical in
  if h : ∃ d, IsLPOptimalFaceProjection q I d then some (Classical.choose h) else none

/-- For a coordinate in the primal support, apply the relative displacement.
Coordinates in the complementary block are set to zero. -/
def LPOptimalFaceDisplacement.primalPoint {P : LinearProgram m n}
    {I : Finset n} (q : PrimalDualPotentialState P) (d : LPOptimalFaceDisplacement (m := m) I) :
    n → ℝ :=
  fun j ↦ if h : j ∈ I then q.x j * (1 + d.primal ⟨j, h⟩) else 0

/-- Add the dual displacement to the multiplier and compute the implied slack. -/
def LPOptimalFaceDisplacement.dualPoint {P : LinearProgram m n}
    {I : Finset n} (q : PrimalDualPotentialState P) (d : LPOptimalFaceDisplacement (m := m) I) :
    (m → ℝ) × (n → ℝ) :=
  (q.ys.1 + d.multiplier, P.c - P.Aᵀ *ᵥ (q.ys.1 + d.multiplier))

private theorem mulVec_pinv_of_exists {a b : Type*} [Fintype a] [Fintype b] [DecidableEq b]
    (A : Matrix a b ℝ) {r : a → ℝ} (h : ∃ v, A *ᵥ v = r) :
    A *ᵥ (A.pinv *ᵥ r) = r := by
  classical
  obtain ⟨v, rfl⟩ := h
  rw [mulVec_mulVec, mulVec_mulVec, mul_pinv_mul_self]

private theorem exactBlock_rhs_feasible {P : LinearProgram m n}
    (q : PrimalDualPotentialState P) (I : Finset n)
    {x : n → ℝ} {ys : (m → ℝ) × (n → ℝ)} (h : P.strictlyComplementary x ys)
    (hI : (↑I : Set n) = {j | 0 < x j}) :
    (∃ v : I → ℝ, lpColumnBlock P.A I *ᵥ v =
      lpColumnBlock P.A Iᶜ *ᵥ (fun j : ↥(Iᶜ) ↦ q.x j)) ∧
    (∃ u : m → ℝ, (lpColumnBlock P.A I)ᵀ *ᵥ u = fun j : I ↦ q.ys.2 j) := by
  let B := lpColumnBlock P.A I
  let C := lpColumnBlock P.A Iᶜ
  have hz (j : ↥(Iᶜ)) : x j = 0 := by
    apply le_antisymm _ ((P.mem_primalFeasible.mp h.1).2 j)
    apply le_of_not_gt
    intro hj
    apply Finset.mem_compl.mp j.2
    change (j : n) ∈ (↑I : Set n)
    rw [hI]
    exact hj
  have hxj (j : I) : 0 < x j := by
    have hj : (j : n) ∈ (↑I : Set n) := j.2
    rwa [hI] at hj
  have hx : B *ᵥ (fun j : I ↦ x j) = P.b := by
    have e := lpColumnBlock_mulVec_add_compl P.A I x
    rw [show (fun j : ↥(Iᶜ) ↦ x j) = 0 from funext hz, mulVec_zero, add_zero,
      (P.mem_primalFeasible.mp h.1).1] at e
    exact e
  have hq : B *ᵥ (fun j : I ↦ q.x j) + C *ᵥ (fun j : ↥(Iᶜ) ↦ q.x j) = P.b :=
    (lpColumnBlock_mulVec_add_compl P.A I q.x).trans q.primalInterior.1.1
  refine ⟨⟨(fun j : I ↦ x j) - (fun j : I ↦ q.x j), ?_⟩, ⟨ys.1 - q.ys.1, ?_⟩⟩
  · change B *ᵥ _ = _
    rw [mulVec_sub, hx, ← hq, add_sub_cancel_left]
  · rw [mulVec_sub, lpColumnBlock_transpose_mulVec, lpColumnBlock_transpose_mulVec]
    funext j
    have hjz := (mul_eq_zero.mp (h.2.2.1 j)).resolve_left (hxj j).ne'
    have he := congrFun h.2.1.1 j
    have hqe := congrFun q.dualInterior.1.1 j
    simp only [Pi.add_apply, hjz, add_zero] at he
    simp only [Pi.add_apply] at hqe
    simp only [Pi.sub_apply]
    linarith only [he, hqe]

/-- **§5.2.2** of [ye1997interior]. Both least-squares problems have a solution
when the proposed partition equals the strict complementarity partition. -/
theorem exists_isLPOptimalFaceProjection {P : LinearProgram m n}
    (q : PrimalDualPotentialState P) (I : Finset n)
    {x : n → ℝ} {ys : (m → ℝ) × (n → ℝ)} (h : P.strictlyComplementary x ys)
    (hI : (↑I : Set n) = {j | 0 < x j}) : ∃ d, IsLPOptimalFaceProjection q I d := by
  classical
  let B := lpColumnBlock P.A I
  let C := lpColumnBlock P.A Iᶜ
  let X := Matrix.diagonal (fun i : I ↦ q.x i)
  let W := Matrix.diagonal (fun i : ↥(Iᶜ) ↦ (q.ys.2 i)⁻¹)
  obtain ⟨⟨v, hv⟩, ⟨u, hu⟩⟩ := exactBlock_rhs_feasible q I h hI
  have hv' : (B * X) *ᵥ (fun i : I ↦ v i / q.x i) = C *ᵥ (fun i : ↥(Iᶜ) ↦ q.x i) := by
    rw [← mulVec_mulVec, ← hv]
    congr 1
    funext i
    rw [mulVec_diagonal, div_eq_mul_inv, mul_comm (v i), ← mul_assoc,
      mul_inv_cancel₀ (q.primalInterior.2 i).ne', one_mul]
  obtain ⟨z, hz⟩ := (existsUnique_isLSESolution (A := (1 : Matrix I I ℝ)) (b := 0)
    (B := B * X) (d := enVec (C *ᵥ (fun i : ↥(Iᶜ) ↦ q.x i)))
    ⟨enVec (fun i : I ↦ v i / q.x i), by
      simpa only [toEuclideanLin_apply] using congrArg enVec hv'⟩).1
  obtain ⟨w, hw⟩ := (existsUnique_isLSESolution (A := W * Cᵀ) (b := 0)
    (B := Bᵀ) (d := enVec (fun i : I ↦ q.ys.2 i))
    ⟨enVec u, by simpa only [toEuclideanLin_apply] using congrArg enVec hu⟩).1
  exact ⟨⟨z.ofLp, w.ofLp⟩, by
    simpa only [IsLPOptimalFaceProjection, WithLp.toLp_ofLp] using And.intro hz hw⟩

/-- **§5.2.2** of [ye1997interior]. Every returned displacement satisfies PP
and DP. If the proposed support is correct, the projection returns a displacement. -/
theorem projectOntoOptimalFace_some_iff {P : LinearProgram m n}
    (q : PrimalDualPotentialState P) (I : Finset n) :
    (∃ d, projectOntoOptimalFace q I = some d ∧ IsLPOptimalFaceProjection q I d) ↔
      ∃ d, IsLPOptimalFaceProjection q I d := by
  classical
  constructor
  · rintro ⟨d, _, hd⟩
    exact ⟨d, hd⟩
  · intro h
    exact ⟨Classical.choose h, dite_eq_left h, Classical.choose_spec h⟩


/-- **§5.2.2** of [ye1997interior]. A projected pair is strictly complementary
whenever both relative corrections have Euclidean norm less than one.
The dual positivity test acts on the complementary slack block.
Equality at one permits zero coordinates. -/
theorem IsLPOptimalFaceProjection.strictlyComplementary {P : LinearProgram m n}
    {q : PrimalDualPotentialState P} {I : Finset n} {d : LPOptimalFaceDisplacement (m := m) I}
    (h : IsLPOptimalFaceProjection q I d)
    (hx : ‖enVec d.primal‖ < 1)
    (hs : ‖enVec (fun j : ↥(Iᶜ) ↦ ((lpColumnBlock P.A Iᶜ)ᵀ *ᵥ d.multiplier) j /
      q.ys.2 j)‖ < 1) :
    P.strictlyComplementary (d.primalPoint q) (d.dualPoint q) ∧
      (↑I : Set n) = {j | 0 < d.primalPoint q j} := by
  classical
  let B := lpColumnBlock P.A I
  let C := lpColumnBlock P.A Iᶜ
  let X := Matrix.diagonal (fun i : I ↦ q.x i)
  have hPP : (B * X) *ᵥ d.primal = C *ᵥ (fun j : ↥(Iᶜ) ↦ q.x j) :=
    congrArg WithLp.ofLp h.1.feasible
  have hDP : Bᵀ *ᵥ d.multiplier = fun j : I ↦ q.ys.2 j :=
    congrArg WithLp.ofLp h.2.feasible
  have hxI (j : I) :
      d.primalPoint q j = q.x j + (X *ᵥ d.primal) j := by
    simp only [LPOptimalFaceDisplacement.primalPoint, dite_eq_left j.2, X, mulVec_diagonal]
    ring
  have hxZ (j : ↥(Iᶜ)) : d.primalPoint q j = 0 := by
    simp only [LPOptimalFaceDisplacement.primalPoint, dite_eq_right (Finset.mem_compl.mp j.2)]
  have hxpos (j : I) : 0 < d.primalPoint q j := by
    have hj := (PiLp.norm_apply_le (enVec d.primal) j).trans_lt hx
    change ‖d.primal j‖ < 1 at hj
    rw [Real.norm_eq_abs, abs_lt] at hj
    simpa only [LPOptimalFaceDisplacement.primalPoint, dite_eq_left j.2] using
      mul_pos (q.primalInterior.2 j) (by linarith only [hj.1] : 0 < 1 + d.primal j)
  have hAx : P.A *ᵥ d.primalPoint q = P.b := by
    rw [← lpColumnBlock_mulVec_add_compl P.A I (d.primalPoint q)]
    rw [show (fun j : ↥(Iᶜ) ↦ d.primalPoint q j) = 0 from funext hxZ, mulVec_zero, add_zero]
    erw [show (fun j : I ↦ d.primalPoint q j) =
      (fun j : I ↦ q.x j) + X *ᵥ d.primal from funext hxI]
    rw [mulVec_add, mulVec_mulVec, hPP]
    exact (lpColumnBlock_mulVec_add_compl P.A I q.x).trans q.primalInterior.1.1
  have hslack (j : n) :
      (d.dualPoint q).2 j = q.ys.2 j - (P.Aᵀ *ᵥ d.multiplier) j := by
    have hj := congrFun q.dualInterior.1.1 j
    simp only [Pi.add_apply] at hj
    simp only [LPOptimalFaceDisplacement.dualPoint, mulVec_add, Pi.sub_apply, Pi.add_apply]
    linarith only [hj]
  have hsI (j : I) : (d.dualPoint q).2 j = 0 := by
    rw [hslack]
    rw [lpColumnBlock_transpose_mulVec] at hDP
    rw [congrFun hDP j, sub_self]
  have hspos (j : ↥(Iᶜ)) : 0 < (d.dualPoint q).2 j := by
    have hj := (PiLp.norm_apply_le
      (enVec (fun k : ↥(Iᶜ) ↦ (Cᵀ *ᵥ d.multiplier) k / q.ys.2 k)) j).trans_lt hs
    change ‖(Cᵀ *ᵥ d.multiplier) j / q.ys.2 j‖ < 1 at hj
    rw [Real.norm_eq_abs, abs_lt] at hj
    have hj' := (div_lt_iff₀ (q.dualInterior.2 j)).mp hj.2
    rw [one_mul, lpColumnBlock_transpose_mulVec] at hj'
    rw [hslack]
    exact sub_pos.mpr hj'
  have hAy : P.Aᵀ *ᵥ (d.dualPoint q).1 + (d.dualPoint q).2 = P.c := by
    simp only [LPOptimalFaceDisplacement.dualPoint, add_sub_cancel]
  refine ⟨⟨P.mem_primalFeasible.mpr ⟨hAx, ?_⟩, P.mem_dualFeasible.mpr ⟨hAy, ?_⟩, ?_, ?_⟩, ?_⟩
  · intro j
    by_cases hj : j ∈ I
    · exact (hxpos ⟨j, hj⟩).le
    · rw [hxZ ⟨j, Finset.mem_compl.mpr hj⟩]
      exact le_rfl
  · intro j
    by_cases hj : j ∈ I
    · rw [hsI ⟨j, hj⟩]
      exact le_rfl
    · exact (hspos ⟨j, Finset.mem_compl.mpr hj⟩).le
  · intro j
    by_cases hj : j ∈ I
    · rw [hsI ⟨j, hj⟩, mul_zero]
    · rw [hxZ ⟨j, Finset.mem_compl.mpr hj⟩, zero_mul]
  · intro j
    by_cases hj : j ∈ I
    · rw [hsI ⟨j, hj⟩, add_zero]
      exact hxpos ⟨j, hj⟩
    · rw [hxZ ⟨j, Finset.mem_compl.mpr hj⟩, zero_add]
      exact hspos ⟨j, Finset.mem_compl.mpr hj⟩
  · ext j
    change j ∈ I ↔ 0 < d.primalPoint q j
    refine ⟨fun hj ↦ hxpos ⟨j, hj⟩, fun hj ↦ ?_⟩
    by_contra hn
    rw [hxZ ⟨j, Finset.mem_compl.mpr hn⟩] at hj
    exact (lt_irrefl _ hj).elim


private theorem norm_invDiagonal_mulVec_le {a : Type*} [Fintype a] [DecidableEq a]
    {v w : a → ℝ} {t : ℝ} (ht : 0 < t) (hw : ∀ j, t ≤ w j) :
    ‖enVec (Matrix.diagonal (fun j ↦ (w j)⁻¹) *ᵥ v)‖ ≤ t⁻¹ * ‖enVec v‖ := by
  have h := (Matrix.diagonal (fun j ↦ (w j)⁻¹)).norm_toEuclideanLin_apply_le (enVec v)
  rw [l2_opNorm_diagonal] at h
  apply h.trans
  gcongr
  refine (pi_norm_le_iff_of_nonneg (inv_nonneg.mpr ht.le)).mpr fun j ↦ ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (ht.le.trans (hw j)))]
  exact inv_anti₀ ht (hw j)

private theorem norm_mulVec_le_of_bounds {a b : Type*} [Fintype a] [Fintype b] [DecidableEq b]
    (M : Matrix a b ℝ) (u : b → ℝ) {ζ R : ℝ} (hζ : 0 ≤ ζ) (hM : ‖M‖ ≤ ζ)
    (hU : ‖enVec u‖ ≤ R) : ‖enVec (M *ᵥ u)‖ ≤ ζ * R :=
  (M.norm_toEuclideanLin_apply_le (enVec u)).trans
    (mul_le_mul hM hU (norm_nonneg _) hζ)

private theorem norm_invDiagonal_mulVec_le_div {a : Type*} [Fintype a] [DecidableEq a]
    (u f : a → ℝ) {t D : ℝ} (ht : 0 < t) (hf : ∀ j, t ≤ f j) (hu : ‖enVec u‖ ≤ D) :
    ‖enVec (Matrix.diagonal (fun j ↦ (f j)⁻¹) *ᵥ u)‖ ≤ D / t := by
  calc
    _ ≤ t⁻¹ * ‖enVec u‖ := norm_invDiagonal_mulVec_le ht hf
    _ ≤ t⁻¹ * D := mul_le_mul_of_nonneg_left hu (inv_nonneg.mpr ht.le)
    _ = D / t := by rw [div_eq_mul_inv, mul_comm]

/-- **§5.2.2** of [ye1997interior]. Both projected relative displacements are
bounded by the projection condition number times the Euclidean size of the discarded
block divided by the lower bound on retained entries.

**Reading.** The source does not name the matrix norm in $\zeta(A, b, c)$, and its estimate
of $\|d_x^*\|_\infty$ combines that norm with $\infty$-norms of vectors. Here every norm is
Euclidean and $\zeta$ is `Ye.projectionConditionBound`. The tolerance
`Ye.lpProjectionTolerance` carries the resulting factor $\sqrt n$. -/
theorem IsLPOptimalFaceProjection.norm_le {P : LinearProgram m n}
    {q : PrimalDualPotentialState P} {I : Finset n} {d : LPOptimalFaceDisplacement (m := m) I}
    (h : IsLPOptimalFaceProjection q I d)
    {x : n → ℝ} {ys : (m → ℝ) × (n → ℝ)} (ho : P.strictlyComplementary x ys)
    (hI : (↑I : Set n) = {j | 0 < x j}) {t R : ℝ} (ht : 0 < t)
    (hx : ∀ j : I, t ≤ q.x j) (hs : ∀ j : ↥(Iᶜ), t ≤ q.ys.2 j)
    (hRx : ‖enVec (fun j : ↥(Iᶜ) ↦ q.x j)‖ ≤ R)
    (hRs : ‖enVec (fun j : I ↦ q.ys.2 j)‖ ≤ R) :
    ‖enVec d.primal‖ ≤ projectionConditionBound P.A I * R / t ∧
    ‖enVec (fun j : ↥(Iᶜ) ↦ ((lpColumnBlock P.A Iᶜ)ᵀ *ᵥ d.multiplier) j /
      q.ys.2 j)‖ ≤ projectionConditionBound P.A I * R / t := by
  classical
  let B := lpColumnBlock P.A I
  let C := lpColumnBlock P.A Iᶜ
  let X := Matrix.diagonal (fun j : I ↦ q.x j)
  let Xi := Matrix.diagonal (fun j : I ↦ (q.x j)⁻¹)
  let W := Matrix.diagonal (fun j : ↥(Iᶜ) ↦ (q.ys.2 j)⁻¹)
  let v : ↥(Iᶜ) → ℝ := fun j ↦ q.x j
  let w : I → ℝ := fun j ↦ q.ys.2 j
  let T := B.pinv * C
  let ζ := projectionConditionBound P.A I
  have hζ : ‖T‖ ≤ ζ := le_max_right _ _
  have hζ0 : 0 ≤ ζ := (zero_le_one : (0 : ℝ) ≤ 1).trans (le_max_left _ _)
  obtain ⟨hfv, hfw⟩ := exactBlock_rhs_feasible q I ho hI
  have hB : B *ᵥ (T *ᵥ v) = C *ᵥ v := by
    dsimp only [T]
    rw [← mulVec_mulVec]
    exact mulVec_pinv_of_exists B hfv
  have hBT : Bᵀ *ᵥ (Bᵀ.pinv *ᵥ w) = w := mulVec_pinv_of_exists Bᵀ hfw
  have hXXi : X * Xi = 1 := by
    simp only [X, Xi, diagonal_mul_diagonal]
    exact congrArg Matrix.diagonal (funext fun j ↦ mul_inv_cancel₀ (q.primalInterior.2 j).ne')
  have hPv : (B * X) *ᵥ (Xi *ᵥ (T *ᵥ v)) = C *ᵥ v := by
    rw [mulVec_mulVec, Matrix.mul_assoc, hXXi, Matrix.mul_one, hB]
  have hD : Cᵀ * Bᵀ.pinv = Tᵀ := by
    have hp := B.pinv_conjTranspose
    simp only [conjTranspose_eq_transpose_of_trivial] at hp
    rw [hp, transpose_mul]
  have hDT : ‖Cᵀ * Bᵀ.pinv‖ ≤ ζ := by
    rw [hD, ← conjTranspose_eq_transpose_of_trivial, l2_opNorm_conjTranspose]
    exact hζ
  have hp := h.1.le (enVec (Xi *ᵥ (T *ᵥ v))) (congrArg enVec hPv)
  simp only [toEuclideanLin_one_apply, sub_zero] at hp
  have hd := h.2.le (enVec (Bᵀ.pinv *ᵥ w)) (congrArg enVec hBT)
  simp only [toEuclideanLin_apply, sub_zero, ← mulVec_mulVec] at hd
  have hd' : ‖enVec (W *ᵥ (Cᵀ *ᵥ d.multiplier))‖ ≤ ζ * R / t := by
    apply hd.trans
    change ‖enVec (W *ᵥ (Cᵀ *ᵥ (Bᵀ.pinv *ᵥ w)))‖ ≤ ζ * R / t
    rw [mulVec_mulVec w Cᵀ Bᵀ.pinv]
    exact norm_invDiagonal_mulVec_le_div _ _ ht hs
      (norm_mulVec_le_of_bounds (Cᵀ * Bᵀ.pinv) w hζ0 hDT hRs)
  refine ⟨hp.trans (norm_invDiagonal_mulVec_le_div _ _ ht hx
    (norm_mulVec_le_of_bounds T v hζ0 hζ hRx)), ?_⟩
  have he : (fun j : ↥(Iᶜ) ↦ (Cᵀ *ᵥ d.multiplier) j / q.ys.2 j) =
      W *ᵥ (Cᵀ *ᵥ d.multiplier) := by
    funext j
    simp only [W, mulVec_diagonal, div_eq_mul_inv]
    exact mul_comm _ _
  change ‖enVec (fun j : ↥(Iᶜ) ↦ (Cᵀ *ᵥ d.multiplier) j / q.ys.2 j)‖ ≤ _
  rwa [he]

end Ye
