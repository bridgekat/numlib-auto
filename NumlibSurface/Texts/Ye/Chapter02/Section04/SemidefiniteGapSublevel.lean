/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.Bilinear
import NumlibSurface.Texts.Ye.Chapter02.Section04.SemidefinitePotentialGap

/-!
# Ye, Section 2.4: Bounded semidefinite complementarity-gap sublevels

Strict primal and dual feasibility bound both positive semidefinite matrix
variables whenever the gap is bounded. Independent constraint matrices
also bound the dual multiplier. This gives the boundedness assertion of
Corollary 2.15(iii) of [ye1997interior].

## Deviations from the source

* **Corollary 2.15(iii)** (reading). The constraint matrices are assumed linearly independent.
  See `Ye.corollary_2_15_iii_bounded`.
-/

open Matrix Set
open scoped Matrix Matrix.Norms.Elementwise

namespace Ye

variable {m n : Type*} [Fintype m] [Fintype n]

private def matrixPairingLinearMap (S : Matrix n n ℝ) : Matrix n n ℝ →ₗ[ℝ] ℝ :=
  (Matrix.traceLinearMap n ℝ ℝ).comp (mulLeftLinearMap n ℝ Sᵀ)

private theorem matrixPairing_trace_of_posSemidef {S : Matrix n n ℝ} (hS : S.PosSemidef)
    (X : Matrix n n ℝ) : matrixInner S X = (S * X).trace := by
  rw [matrixInner, hS.1.isSymm.eq]

omit [Fintype m] in
/-- A positive definite factor bounds the norm of a positive semidefinite
matrix by a positive multiple of its trace pairing. -/
theorem exists_mul_norm_le_matrixInner_of_posDef [Nonempty n] {S : Matrix n n ℝ}
    (hS : S.PosDef) : ∃ c > 0, ∀ X : Matrix n n ℝ, X.PosSemidef → c * ‖X‖ ≤ matrixInner S X := by
  classical
  let L := matrixPairingLinearMap S
  let U := {X : Matrix n n ℝ | X.PosSemidef} ∩ Metric.sphere 0 1
  have hcompact : IsCompact U :=
    (isCompact_sphere (0 : Matrix n n ℝ) 1).of_isClosed_subset
      (Matrix.posSemidef_is_closed.inter Metric.isClosed_sphere) inter_subset_right
  have hSzero : S ≠ 0 := hS.isUnit.ne_zero
  let T := ‖S‖⁻¹ • S
  have hT : T ∈ U := by
    refine ⟨hS.posSemidef.smul (inv_nonneg.mpr (norm_nonneg _)), ?_⟩
    rw [Metric.mem_sphere, dist_zero_right, show T = ‖S‖⁻¹ • S from rfl, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_pos_iff.mpr hSzero).ne']
  obtain ⟨Z, hZU, hmin⟩ := hcompact.exists_isMinOn ⟨T, hT⟩
    L.continuous_of_finiteDimensional.continuousOn
  have hZnorm : ‖Z‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using hZU.2
  have hZnz : Z ≠ 0 := by rintro rfl; simp at hZnorm
  let c := L Z
  have hc : 0 < c := by
    change 0 < matrixInner S Z
    rw [matrixPairing_trace_of_posSemidef hS.posSemidef, trace_mul_comm]
    exact hZU.1.trace_mul_pos_of_posDef hZnz hS
  refine ⟨c, hc, fun X hX ↦ ?_⟩
  by_cases hXzero : X = 0
  · subst X
    simp [matrixInner]
  have hnorm : 0 < ‖X‖ := norm_pos_iff.mpr hXzero
  let X' := ‖X‖⁻¹ • X
  have hX' : X' ∈ U := by
    refine ⟨hX.smul (inv_nonneg.mpr hnorm.le), ?_⟩
    rw [Metric.mem_sphere, dist_zero_right, show X' = ‖X‖⁻¹ • X from rfl, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hnorm.le), inv_mul_cancel₀ hnorm.ne']
  have h := isMinOn_iff.mp hmin X' hX'
  change c ≤ L (‖X‖⁻¹ • X) at h
  rw [map_smul, smul_eq_mul, ← div_eq_inv_mul] at h
  exact (le_div_iff₀ hnorm).mp h

/-- The two cross-pairings of feasible semidefinite pairs sum to their original gap sum. -/
theorem semidefinite_cross_trace {P : SemidefiniteProgram m n}
    {X X₀ : Matrix n n ℝ} {ys ys₀ : (m → ℝ) × Matrix n n ℝ}
    (hX : X ∈ P.primalFeasible) (hX₀ : X₀ ∈ P.primalFeasible)
    (hys : ys ∈ P.dualFeasible) (hys₀ : ys₀ ∈ P.dualFeasible) :
    matrixInner ys₀.2 X + matrixInner ys.2 X₀ =
      matrixInner ys.2 X + matrixInner ys₀.2 X₀ := by
  rw [← SemidefiniteProgram.dualityGap_eq_matrixInner hX hys₀,
    ← SemidefiniteProgram.dualityGap_eq_matrixInner hX₀ hys,
    ← SemidefiniteProgram.dualityGap_eq_matrixInner hX hys,
    ← SemidefiniteProgram.dualityGap_eq_matrixInner hX₀ hys₀]
  ring

/-- Every bounded complementarity-gap sublevel of a strictly feasible
semidefinite program with independent equality constraints is bounded. -/
theorem isBounded_pspGapSublevel [Nonempty n] {P : SemidefiniteProgram m n}
    (hA : LinearIndependent ℝ P.A)
    (hp : P.primalInterior.Nonempty) (hd : P.dualInterior.Nonempty) (D : ℝ) :
    Bornology.IsBounded {p : Matrix n n ℝ × ((m → ℝ) × Matrix n n ℝ) |
      p.1 ∈ P.primalFeasible ∧ p.2 ∈ P.dualFeasible ∧ (p.1 * p.2.2).trace ≤ D} := by
  obtain ⟨X₀, hX₀, hAX₀⟩ := hp
  obtain ⟨ys₀, hS₀, hAys₀⟩ := hd
  let B := D + matrixInner ys₀.2 X₀
  obtain ⟨εX, hεX, hboundX⟩ := exists_mul_norm_le_matrixInner_of_posDef hS₀
  obtain ⟨εS, hεS, hboundS⟩ := exists_mul_norm_le_matrixInner_of_posDef hX₀
  let L : (m → ℝ) →ₗ[ℝ] Matrix n n ℝ := Fintype.linearCombination ℝ P.A
  obtain ⟨K, -, hK⟩ := L.injective_iff_antilipschitz.mp hA.fintypeLinearCombination_injective
  refine (Metric.isBounded_iff_subset_closedBall 0).mpr
    ⟨max (B / εX) (max (K * (‖P.C‖ + B / εS)) (B / εS)), ?_⟩
  rintro ⟨X, ys⟩ ⟨hX, hys, hgap⟩
  have hcross := semidefinite_cross_trace hX ⟨hX₀.posSemidef, hAX₀⟩ hys ⟨hS₀.posSemidef, hAys₀⟩
  have hsum : matrixInner ys₀.2 X + matrixInner ys.2 X₀ ≤ B := by
    rw [hcross, matrixPairing_trace_of_posSemidef hys.1, trace_mul_comm ys.2 X]
    exact add_le_add_left hgap _
  have hn₁ : 0 ≤ matrixInner ys₀.2 X := by
    rw [matrixPairing_trace_of_posSemidef hS₀.posSemidef]
    exact hS₀.posSemidef.trace_mul_nonneg hX.1
  have hn₂ : 0 ≤ matrixInner ys.2 X₀ := by
    rw [matrixPairing_trace_of_posSemidef hys.1]
    exact hys.1.trace_mul_nonneg hX₀.posSemidef
  have hXnorm : ‖X‖ ≤ B / εX := (le_div_iff₀ hεX).mpr (by
    rw [mul_comm]
    exact (hboundX X hX.1).trans ((le_add_of_nonneg_right hn₂).trans hsum))
  have hSnorm : ‖ys.2‖ ≤ B / εS := (le_div_iff₀ hεS).mpr (by
    rw [mul_comm]
    have he : matrixInner X₀ ys.2 = matrixInner ys.2 X₀ := by
      rw [matrixPairing_trace_of_posSemidef hys.1,
        matrixPairing_trace_of_posSemidef hX₀.posSemidef, trace_mul_comm]
    exact (hboundS ys.2 hys.1).trans (he ▸ (le_add_of_nonneg_left hn₁).trans hsum))
  have hLy : L ys.1 = P.C - ys.2 := eq_sub_iff_add_eq.mpr hys.2
  have hynorm : ‖ys.1‖ ≤ K * (‖P.C‖ + B / εS) := calc
    ‖ys.1‖ ≤ K * ‖L ys.1‖ := ZeroHomClass.bound_of_antilipschitz L hK _
    _ ≤ _ := by
      rw [hLy]
      exact mul_le_mul_of_nonneg_left
        ((norm_sub_le _ _).trans (add_le_add_right hSnorm _)) K.coe_nonneg
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Prod.norm_def]
  exact max_le_max hXnorm (max_le_max hynorm hSnorm)

/-- **Corollary 2.15(iii)** of [ye1997interior], boundedness. The potential
gap bound gives bounded potential levels for strictly feasible SDP data
with independent equality constraints.

**Reading.** The statement assumes that the constraint matrices are linearly independent, the
assumption of Theorem 1.17, which makes the $y$-component bounded. -/
theorem corollary_2_15_iii_bounded [DecidableEq n] [Nonempty n] {P : SemidefiniteProgram m n}
    (hA : LinearIndependent ℝ P.A)
    (hp : P.primalInterior.Nonempty) (hd : P.dualInterior.Nonempty)
    {ρ : ℝ} (hρ : 0 < ρ) (δ : ℝ) :
    Bornology.IsBounded (pspPotentialLevelSet P ρ δ) := by
  let D := Real.exp ((δ - Fintype.card n * Real.log (Fintype.card n)) / ρ)
  refine (isBounded_pspGapSublevel hA hp hd D).subset ?_
  rintro ⟨X, ys⟩ ⟨hX, hys, hpot⟩
  refine ⟨⟨hX.1.posSemidef, hX.2⟩, ⟨hys.1.posSemidef, hys.2⟩, ?_⟩
  exact (gap_le_exp_pspPrimalDualPotential hX.1 hys.1 hρ).trans (Real.exp_le_exp.mpr
    (div_le_div_of_nonneg_right (sub_le_sub_right hpot _) hρ.le))

end Ye
