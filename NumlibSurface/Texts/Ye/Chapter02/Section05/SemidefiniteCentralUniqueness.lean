/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter02.Section05.SemidefiniteCentralExistence

/-!
# Ye, Section 2.5: Uniqueness of the semidefinite central point

Corollary 2.20 of [ye1997interior] gives uniqueness at each positive
parameter. Affine feasibility makes the two differences orthogonal in
the trace pairing, and matrix inverse monotonicity forces the slack
difference to vanish.

## Deviations from the source

* **Corollary 2.20, existence and uniqueness** (reading). The constraint matrices are assumed
  linearly independent, for the uniqueness of $y$. See `Ye.corollary_2_20_existsUnique`.
-/

open Matrix
open scoped Matrix

namespace Ye

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

private theorem IsPSPCentralPoint.eq_smul_invSlack {P : SemidefiniteProgram m n} {μ : ℝ}
    {X : Matrix n n ℝ} {ys : (m → ℝ) × Matrix n n ℝ}
    (h : IsPSPCentralPoint P μ X ys) : X = μ • ys.2⁻¹ := by
  have hS := h.2.1.1
  have hSdet := (Matrix.isUnit_iff_isUnit_det _).mp hS.isUnit
  have he := congrArg (· * ys.2⁻¹) h.2.2.2
  rwa [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hSdet, Matrix.mul_one, Matrix.smul_mul,
    Matrix.one_mul] at he

/-- The negative matrix inverse is strictly monotone in the trace pairing on
positive definite matrices. -/
theorem trace_mul_inv_diff_nonpos_and_eq {S T : Matrix n n ℝ}
    (hS : S.PosDef) (hT : T.PosDef) :
    ((S - T) * (S⁻¹ - T⁻¹)).trace ≤ 0 ∧
      (((S - T) * (S⁻¹ - T⁻¹)).trace = 0 ↔ S = T) := by
  let D := S - T
  have hD : D.IsHermitian := hS.isHermitian.sub hT.isHermitian
  have hDtrans : Dᵀ = D := hD.isSymm.eq
  have hSdet := (Matrix.isUnit_iff_isUnit_det _).mp hS.isUnit
  have hTdet := (Matrix.isUnit_iff_isUnit_det _).mp hT.isUnit
  have hd : S⁻¹ - T⁻¹ = -(S⁻¹ * D * T⁻¹) := by
    rw [show D = S - T from rfl, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.nonsing_inv_mul _ hSdet, Matrix.one_mul, Matrix.mul_assoc S⁻¹ T,
      Matrix.mul_nonsing_inv _ hTdet, Matrix.mul_one, neg_sub]
  have hsem : (D * S⁻¹ * D).PosSemidef := by
    have hs := hS.inv.posSemidef.conjTranspose_mul_mul_same D
    rwa [hD.eq] at hs
  have hnonpos : ((S - T) * (S⁻¹ - T⁻¹)).trace ≤ 0 := by
    change (D * (S⁻¹ - T⁻¹)).trace ≤ 0
    rw [hd, Matrix.mul_neg, trace_neg, neg_nonpos, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    exact hsem.trace_mul_nonneg hT.inv.posSemidef
  refine ⟨hnonpos, ⟨?_, ?_⟩⟩
  swap
  · rintro rfl
    simp
  intro h
  have htrace : (D * S⁻¹ * D * T⁻¹).trace = 0 := by
    change (D * (S⁻¹ - T⁻¹)).trace = 0 at h
    rw [hd, Matrix.mul_neg, trace_neg, neg_eq_zero, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc] at h
    exact h
  have hzero : D * S⁻¹ * D = 0 := by
    have hz := (hsem.trace_mul_eq_zero_iff hT.inv.posSemidef).mp htrace
    exact hT.inv.isUnit.mul_right_cancel (hz.trans (zero_mul _).symm)
  have hDmul (v : n → ℝ) : D *ᵥ v = 0 := by
    by_contra hn
    have hpos := hS.inv.dotProduct_mulVec_pos hn
    rw [star_trivial] at hpos
    have he := dotProduct_transpose_mulVec D (S⁻¹ *ᵥ (D *ᵥ v)) v
    rw [hDtrans, dotProduct_comm (S⁻¹ *ᵥ (D *ᵥ v)), mulVec_mulVec,
      mulVec_mulVec, ← Matrix.mul_assoc, hzero, zero_mulVec, dotProduct_zero] at he
    rw [← mulVec_mulVec] at he
    exact hpos.ne' he
  apply sub_eq_zero.mp
  change D = 0
  ext i j
  have hj := congrFun (hDmul (Pi.single j 1)) i
  simpa [Matrix.mulVec_single] using hj

private theorem IsPSPCentralPoint.eq_at_same_parameter {P : SemidefiniteProgram m n}
    (hA : LinearIndependent ℝ P.A) {μ : ℝ} {X Y : Matrix n n ℝ}
    {ys zs : (m → ℝ) × Matrix n n ℝ}
    (h₁ : IsPSPCentralPoint P μ X ys) (h₂ : IsPSPCentralPoint P μ Y zs) :
    (X, ys) = (Y, zs) := by
  let S := ys.2
  let T := zs.2
  have hS : S.PosDef := h₁.2.1.1
  have hT : T.PosDef := h₂.2.1.1
  have hcross : matrixInner S X + matrixInner T Y = matrixInner S Y + matrixInner T X := calc
    _ = matrixInner T X + matrixInner S Y :=
      (semidefinite_cross_trace ⟨h₁.1.1.posSemidef, h₁.1.2⟩ ⟨h₂.1.1.posSemidef, h₂.1.2⟩
        ⟨hS.posSemidef, h₁.2.1.2⟩ ⟨hT.posSemidef, h₂.2.1.2⟩).symm
    _ = _ := add_comm _ _
  have htrace : ((S - T) * (X - Y)).trace = 0 := by
    simp only [matrixInner, hS.isHermitian.isSymm.eq, hT.isHermitian.isSymm.eq] at hcross
    simp only [Matrix.mul_sub, Matrix.sub_mul, trace_sub]
    linarith only [hcross]
  have hx : X = μ • S⁻¹ := h₁.eq_smul_invSlack
  have hy : Y = μ • T⁻¹ := h₂.eq_smul_invSlack
  rw [hx, hy, ← smul_sub, Matrix.mul_smul, trace_smul, smul_eq_mul] at htrace
  have hST := (trace_mul_inv_diff_nonpos_and_eq hS hT).2.mp
    ((mul_eq_zero.mp htrace).resolve_left h₁.2.2.1.ne')
  have hEq : ys.2 = zs.2 := hST
  have hmul : (∑ i, ys.1 i • P.A i) = ∑ i, zs.1 i • P.A i := by
    have h₁₂ := h₁.2.1.2
    have h₂₂ := h₂.2.1.2
    rw [hEq] at h₁₂
    exact add_right_cancel (h₁₂.trans h₂₂.symm)
  refine Prod.ext ?_ (Prod.ext (hA.fintypeLinearCombination_injective hmul) hEq)
  rw [hx, hy, hST]

/-- **Corollary 2.20** of [ye1997interior], existence and uniqueness of
the central triple for every positive parameter.

**Reading.** The source states no rank assumption. Uniqueness of $y$ needs linearly
independent constraint matrices, the assumption of Theorem 1.17, which the statement makes. -/
theorem corollary_2_20_existsUnique [Nonempty n] {P : SemidefiniteProgram m n}
    (hA : LinearIndependent ℝ P.A) (hp : P.primalInterior.Nonempty)
    (hd : P.dualInterior.Nonempty) {μ : ℝ} (hμ : 0 < μ) :
    ∃! p : Matrix n n ℝ × ((m → ℝ) × Matrix n n ℝ), IsPSPCentralPoint P μ p.1 p.2 := by
  obtain ⟨X, ys, h⟩ := exists_isPSPCentralPoint hA hp hd hμ
  exact ⟨(X, ys), h, fun p hp ↦ hp.eq_at_same_parameter hA h⟩

end Ye
