/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter02.Section04.SemidefinitePotentialClosure
import NumlibSurface.Texts.Ye.Chapter02.Section05.SemidefiniteCentralUniqueness

/-!
# Ye, Section 2.5: Semidefinite central-path bounds and monotonicity

The first two clauses of Corollary 2.20 of [ye1997interior] follow from
bounded-gap compactness and the strict monotonicity of the negative matrix
inverse in the trace pairing.

## Deviations from the source

* **Corollary 2.20(i)** (reading). The constraint matrices are assumed linearly independent. See
  `Ye.corollary_2_20_i`.
* **Corollary 2.20(ii)** (correction). The source prints strict monotonicity. The library proves
  non-strict monotonicity, strict exactly when the matrices change; no counterexample is
  formalized. See `Ye.corollary_2_20_ii`.
-/

open Matrix Set
open scoped Matrix Matrix.Norms.Elementwise

namespace Ye

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- The central equations identify each matrix inverse with the other
matrix divided by the central parameter. -/
theorem IsPSPCentralPoint.inv_pair {P : SemidefiniteProgram m n} {μ : ℝ}
    {X : Matrix n n ℝ} {ys : (m → ℝ) × Matrix n n ℝ} (h : IsPSPCentralPoint P μ X ys) :
    X⁻¹ = μ⁻¹ • ys.2 ∧ ys.2⁻¹ = μ⁻¹ • X := by
  have hX := h.1.1
  have hS := h.2.1.1
  have hXd := (Matrix.isUnit_iff_isUnit_det _).mp hX.isUnit
  have hSd := (Matrix.isUnit_iff_isUnit_det _).mp hS.isUnit
  have h₁ := congrArg (X⁻¹ * ·) h.2.2.2
  have h₂ := congrArg (· * ys.2⁻¹) h.2.2.2
  rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hXd, Matrix.one_mul,
    Matrix.mul_smul, Matrix.mul_one] at h₁
  rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hSd, Matrix.mul_one,
    Matrix.smul_mul, Matrix.one_mul] at h₂
  constructor
  · rw [h₁, smul_smul, inv_mul_cancel₀ h.2.2.1.ne', one_smul]
  · rw [h₂, smul_smul, inv_mul_cancel₀ h.2.2.1.ne', one_smul]

/-- **Corollary 2.20(i)** of [ye1997interior]. The semidefinite central pairs
are bounded when the positive central parameter is bounded above.

**Reading.** The source states no rank assumption. The statement assumes that the constraint
matrices are linearly independent, the assumption of Theorem 1.17. -/
theorem corollary_2_20_i [Nonempty n] {P : SemidefiniteProgram m n}
    (hA : LinearIndependent ℝ P.A) (hp : P.primalInterior.Nonempty)
    (hd : P.dualInterior.Nonempty) (μ₀ : ℝ) :
    Bornology.IsBounded {p : Matrix n n ℝ × Matrix n n ℝ |
      ∃ μ ≤ μ₀, ∃ y : m → ℝ, IsPSPCentralPoint P μ p.1 (y, p.2)} := by
  let f : Matrix n n ℝ × ((m → ℝ) × Matrix n n ℝ) → Matrix n n ℝ × Matrix n n ℝ :=
    fun p ↦ (p.1, p.2.2)
  have hslack : LipschitzWith 1 (fun p : Matrix n n ℝ × ((m → ℝ) × Matrix n n ℝ) ↦ p.2.2) := by
    simpa only [mul_one, Function.comp_def] using
      (show LipschitzWith 1 (@Prod.snd (m → ℝ) (Matrix n n ℝ)) from LipschitzWith.prod_snd).comp
        (show LipschitzWith 1 (@Prod.snd (Matrix n n ℝ) ((m → ℝ) × Matrix n n ℝ)) from
          LipschitzWith.prod_snd)
  have hf : LipschitzWith 1 f := by
    simpa only [max_self, f] using LipschitzWith.prod_fst.prodMk hslack
  refine (hf.isBounded_image (isBounded_pspGapSublevel hA hp hd (Fintype.card n * μ₀))).subset ?_
  rintro ⟨X, S⟩ ⟨μ, hμ, y, h⟩
  refine ⟨(X, y, S), ⟨⟨h.1.1.posSemidef, h.1.2⟩, ⟨h.2.1.1.posSemidef, h.2.1.2⟩, ?_⟩, rfl⟩
  change (X * S).trace ≤ Fintype.card n * μ₀
  exact h.trace_gap.trans_le (mul_le_mul_of_nonneg_left hμ (Nat.cast_nonneg _))

omit [DecidableEq n] in
private theorem trace_mul_primal_diff_eq {P : SemidefiniteProgram m n}
    {X Y : Matrix n n ℝ} {ys : (m → ℝ) × Matrix n n ℝ}
    (hX : X ∈ P.primalFeasible) (hY : Y ∈ P.primalFeasible) (hys : ys ∈ P.dualFeasible) :
    (ys.2 * (X - Y)).trace = P.primalObjective X - P.primalObjective Y := by
  rw [Matrix.mul_sub, trace_sub, ← hys.1.1.isSymm.eq, ← matrixInner, ← matrixInner,
    ← SemidefiniteProgram.dualityGap_eq_matrixInner hX hys,
    ← SemidefiniteProgram.dualityGap_eq_matrixInner hY hys]
  ring

omit [DecidableEq n] in
private theorem trace_mul_slack_diff_eq {P : SemidefiniteProgram m n}
    {X : Matrix n n ℝ} {ys zs : (m → ℝ) × Matrix n n ℝ}
    (hX : X ∈ P.primalFeasible) (hys : ys ∈ P.dualFeasible) (hzs : zs ∈ P.dualFeasible) :
    ((ys.2 - zs.2) * X).trace = P.dualObjective zs - P.dualObjective ys := by
  rw [Matrix.sub_mul, trace_sub, ← hys.1.1.isSymm.eq, ← hzs.1.1.isSymm.eq,
    ← matrixInner, ← matrixInner,
    ← SemidefiniteProgram.dualityGap_eq_matrixInner hX hys,
    ← SemidefiniteProgram.dualityGap_eq_matrixInner hX hzs]
  ring

/-- **Corollary 2.20(ii)** of [ye1997interior]. As the positive central
parameter decreases, the primal objective does not increase and the dual
objective does not decrease. Each is strict precisely when the corresponding
primal matrix or dual slack changes.

**Correction.** The source prints strict inequalities. The statement has non-strict
inequalities and characterizes when they are strict. The printed strict form is not established;
no counterexample is formalized. -/
theorem corollary_2_20_ii {P : SemidefiniteProgram m n}
    {μ ν : ℝ} {X Y : Matrix n n ℝ} {ys zs : (m → ℝ) × Matrix n n ℝ}
    (hν : IsPSPCentralPoint P ν X ys) (hμ : IsPSPCentralPoint P μ Y zs) (hνμ : ν < μ) :
    P.primalObjective X ≤ P.primalObjective Y ∧ P.dualObjective zs ≤ P.dualObjective ys ∧
      (P.primalObjective X < P.primalObjective Y ↔ X ≠ Y) ∧
      (P.dualObjective zs < P.dualObjective ys ↔ ys.2 ≠ zs.2) := by
  have hcoef : 0 < ν⁻¹ - μ⁻¹ :=
    sub_pos.mpr ((inv_lt_inv₀ hμ.2.2.1 hν.2.2.1).mpr hνμ)
  have hX : X ∈ P.primalFeasible := ⟨hν.1.1.posSemidef, hν.1.2⟩
  have hY : Y ∈ P.primalFeasible := ⟨hμ.1.1.posSemidef, hμ.1.2⟩
  have hys : ys ∈ P.dualFeasible := ⟨hν.2.1.1.posSemidef, hν.2.1.2⟩
  have hzs : zs ∈ P.dualFeasible := ⟨hμ.2.1.1.posSemidef, hμ.2.1.2⟩
  have hxp :
      ((X - Y) * (X⁻¹ - Y⁻¹)).trace =
        (ν⁻¹ - μ⁻¹) * (P.primalObjective X - P.primalObjective Y) := by
    rw [hν.inv_pair.1, hμ.inv_pair.1, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul,
      trace_sub, trace_smul, trace_smul, smul_eq_mul, smul_eq_mul,
      trace_mul_comm (X - Y) ys.2, trace_mul_comm (X - Y) zs.2,
      trace_mul_primal_diff_eq hX hY hys, trace_mul_primal_diff_eq hX hY hzs]
    ring
  have hsp :
      ((ys.2 - zs.2) * (ys.2⁻¹ - zs.2⁻¹)).trace =
        (ν⁻¹ - μ⁻¹) * (P.dualObjective zs - P.dualObjective ys) := by
    rw [hν.inv_pair.2, hμ.inv_pair.2, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul,
      trace_sub, trace_smul, trace_smul, smul_eq_mul, smul_eq_mul,
      trace_mul_slack_diff_eq hX hys hzs, trace_mul_slack_diff_eq hY hys hzs]
    ring
  have hxp' := trace_mul_inv_diff_nonpos_and_eq hν.1.1 hμ.1.1
  have hsp' := trace_mul_inv_diff_nonpos_and_eq hν.2.1.1 hμ.2.1.1
  rw [hxp] at hxp'
  rw [hsp] at hsp'
  have hp : P.primalObjective X ≤ P.primalObjective Y := sub_nonpos.mp
    (nonpos_of_mul_nonpos_right hxp'.1 hcoef)
  have hd : P.dualObjective zs ≤ P.dualObjective ys := sub_nonpos.mp
    (nonpos_of_mul_nonpos_right hsp'.1 hcoef)
  refine ⟨hp, hd, ?_, ?_⟩
  · exact ⟨fun h he ↦ h.ne (congrArg P.primalObjective he), fun h ↦
      lt_of_le_of_ne hp (fun he ↦ h (hxp'.2.mp (by rw [sub_eq_zero.mpr he, mul_zero])))⟩
  · exact ⟨fun h he ↦ h.ne (by
        have he' := hsp'.2.mpr he
        exact sub_eq_zero.mp ((mul_eq_zero.mp he').resolve_left hcoef.ne')),
      fun h ↦ lt_of_le_of_ne hd (fun he ↦
        h (hsp'.2.mp (by rw [sub_eq_zero.mpr he, mul_zero])))⟩

end Ye
