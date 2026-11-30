/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.InnerProductSpace.Energy
import Numlib.NumericalAnalysis.LinearAlgebra.Multigrid.ResidualCycle
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Residual smoothing by symmetric responses

For a symmetric residual response $B$ satisfying $BAB\le B$ and a
positive-definite stiffness $A$, a sweep expends at least $\langle Br,r\rangle$
of energy when its input residual is $r$. This weighted residual cannot
increase in a sweep. Summing the energy decrease gives both the residual
bound and the smoothing-loss bound used in recursive multigrid.
-/

namespace Multigrid

open Filter
open scoped InnerProductSpace Topology

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The operator assumptions for unit-step residual smoothing.
The last inequality compares the usual residual norm with its quadratic
form under the response. -/
structure SymmetricSmoother (A B : Module.End ℝ E) (C : ℝ) : Prop where
  /-- The stiffness defines a positive definite energy. -/
  stiffness : A.IsSymmetricCoercive
  /-- The response is symmetric in the original inner product. -/
  symmetric : B.IsSymmetric
  /-- The quadratic inequality $BAB\le B$. -/
  energy_bound : ∀ r, ⟪A (B r), B r⟫_ℝ ≤ ⟪B r, r⟫_ℝ
  /-- A nonnegative comparison constant. -/
  constant_nonneg : 0 ≤ C
  /-- The response quadratic form controls the squared residual norm. -/
  residual_bound : ∀ r, ‖r‖ ^ 2 ≤ C * ⟪B r, r⟫_ℝ

namespace SymmetricSmoother

variable {A B : Module.End ℝ E} {C : ℝ} (h : SymmetricSmoother A B C)

private theorem symmetric_quad_sub (T : Module.End ℝ E) (hT : T.IsSymmetric) (x y : E) :
    ⟪T (x - y), x - y⟫_ℝ =
      ⟪T x, x⟫_ℝ - 2 * ⟪T x, y⟫_ℝ + ⟪T y, y⟫_ℝ := by
  have hc : ⟪T y, x⟫_ℝ = ⟪T x, y⟫_ℝ := (hT y x).trans (real_inner_comm _ _)
  rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, hc]
  ring

/-- The inverse of a symmetric matrix that dominates the stiffness in
quadratic form gives a symmetric smoother. An upper quadratic bound in
the original norm gives the comparison constant for the squared residual. -/
theorem of_inverse {M : Module.End ℝ E}
    (hA : A.IsSymmetricCoercive) (hM : M.IsSymmetric) (hMB : ∀ r, M (B r) = r)
    (hC : 0 < C) (hlo : ∀ x, ⟪A x, x⟫_ℝ ≤ ⟪M x, x⟫_ℝ)
    (hhi : ∀ x, ⟪M x, x⟫_ℝ ≤ C * ‖x‖ ^ 2) : SymmetricSmoother A B C := by
  refine ⟨hA, ?_, ?_, hC.le, ?_⟩
  · intro r s
    calc
      ⟪B r, s⟫_ℝ = ⟪B r, M (B s)⟫_ℝ := by rw [hMB]
      _ = ⟪M (B r), B s⟫_ℝ := (hM _ _).symm
      _ = ⟪r, B s⟫_ℝ := by rw [hMB]
  · intro r
    exact (hlo (B r)).trans_eq (by rw [hMB, real_inner_comm])
  · intro r
    let z := B r - C⁻¹ • r
    have hz : 0 ≤ ⟪M z, z⟫_ℝ := by
      have hp : 0 ≤ ⟪A z, z⟫_ℝ := by
        have hq := hA.energyNorm_sq z
        rw [RCLike.re_to_real] at hq
        rw [← hq]
        exact sq_nonneg _
      exact hp.trans (hlo z)
    change 0 ≤ ⟪M (B r - C⁻¹ • r), B r - C⁻¹ • r⟫_ℝ at hz
    rw [symmetric_quad_sub M hM, hMB, real_inner_smul_right, real_inner_self_eq_norm_sq,
      map_smul, real_inner_smul_left, real_inner_smul_right] at hz
    have hb : C⁻¹ * (C⁻¹ * ⟪M r, r⟫_ℝ) ≤ C⁻¹ * ‖r‖ ^ 2 := calc
      _ = C⁻¹ ^ 2 * ⟪M r, r⟫_ℝ := by ring
      _ ≤ C⁻¹ ^ 2 * (C * ‖r‖ ^ 2) := mul_le_mul_of_nonneg_left (hhi r) (sq_nonneg _)
      _ = _ := by rw [pow_two, mul_assoc, ← mul_assoc C⁻¹ C, inv_mul_cancel₀ hC.ne', one_mul]
    have he : C⁻¹ * ‖r‖ ^ 2 ≤ ⟪B r, r⟫_ℝ := by
      rw [real_inner_comm]
      linarith only [hb, hz]
    rw [← div_eq_inv_mul] at he
    simpa only [mul_comm] using (div_le_iff₀ hC).mp he

include h

private theorem stiffness_energy_sq (x : E) : energyNorm A x ^ 2 = ⟪A x, x⟫_ℝ := by
  simpa only [RCLike.re_to_real] using h.stiffness.energyNorm_sq x

private theorem weighted_residual_le_energy (x : E) :
    ⟪B (A x), A x⟫_ℝ ≤ ⟪A x, x⟫_ℝ := by
  have hz := sq_nonneg (energyNorm A (x - B (A x)))
  rw [h.stiffness_energy_sq, symmetric_quad_sub _ h.stiffness.isSymmetric,
    show ⟪A x, B (A x)⟫_ℝ = ⟪B (A x), A x⟫_ℝ from real_inner_comm _ _] at hz
  linarith only [hz, h.energy_bound (A x)]

private theorem weighted_residual_nonneg (r : E) : 0 ≤ ⟪B r, r⟫_ℝ := by
  have hpos : 0 ≤ ⟪A (B r), B r⟫_ℝ := by
    rw [← h.stiffness_energy_sq]
    exact sq_nonneg _
  exact hpos.trans (h.energy_bound r)

private theorem one_sweep_loss (x : E) :
    ⟪B (A x), A x⟫_ℝ + energyNorm A (residualError A B x) ^ 2 ≤ energyNorm A x ^ 2 := by
  rw [residualError_apply, h.stiffness_energy_sq (x - B (A x)), h.stiffness_energy_sq x,
    symmetric_quad_sub _ h.stiffness.isSymmetric,
    show ⟪A x, B (A x)⟫_ℝ = ⟪B (A x), A x⟫_ℝ from real_inner_comm _ _]
  linarith only [h.energy_bound (A x)]

private theorem one_sweep_residual_le (x : E) :
    ⟪B (A (residualError A B x)), A (residualError A B x)⟫_ℝ ≤ ⟪B (A x), A x⟫_ℝ := by
  rw [residualError_apply, map_sub, symmetric_quad_sub B h.symmetric,
    show ⟪B (A x), A (B (A x))⟫_ℝ = ⟪A (B (A x)), B (A x)⟫_ℝ from real_inner_comm _ _]
  have hp := h.weighted_residual_le_energy (B (A x))
  have hq : 0 ≤ ⟪A (B (A x)), B (A x)⟫_ℝ := by
    rw [← h.stiffness_energy_sq]
    positivity
  linarith only [hp, hq]

/-- Any number of smoothing sweeps is nonexpansive in the stiffness energy. -/
theorem nonexpansive (k : ℕ) (x : E) :
    energyNorm A ((residualError A B ^ k) x) ≤ energyNorm A x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply]
    refine (sq_le_sq₀ (energyNorm_nonneg _ _) (energyNorm_nonneg _ _)).mp ?_
    let z := (residualError A B ^ k) x
    have hs := h.one_sweep_loss z
    have hn := h.weighted_residual_nonneg (A z)
    exact (by linarith only [hs, hn] : energyNorm A (residualError A B z) ^ 2 ≤
      energyNorm A z ^ 2).trans (pow_le_pow_left₀ (energyNorm_nonneg _ _) ih 2)

private theorem weighted_residual_loss (k : ℕ) (x : E) :
    let z := (residualError A B ^ k) x
    (k : ℝ) * ⟪B (A z), A z⟫_ℝ ≤ energyNorm A x ^ 2 - energyNorm A z ^ 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    let z := (residualError A B ^ k) x
    let z' := residualError A B z
    have hm : ⟪B (A z'), A z'⟫_ℝ ≤ ⟪B (A z), A z⟫_ℝ := h.one_sweep_residual_le z
    have hs := h.one_sweep_loss z
    change (k : ℝ) * ⟪B (A z), A z⟫_ℝ ≤ energyNorm A x ^ 2 - energyNorm A z ^ 2 at ih
    dsimp only
    rw [pow_succ', Module.End.mul_apply, Nat.cast_succ]
    change ((k : ℝ) + 1) * ⟪B (A z'), A z'⟫_ℝ ≤ energyNorm A x ^ 2 - energyNorm A z' ^ 2
    exact (mul_le_mul_of_nonneg_left hm (by positivity)).trans (by linarith only [ih, hs])

/-- The energy expended by $k$ sweeps controls the final residual with a
factor of order $1/k$. -/
theorem energy_loss (k : ℕ) (x : E) :
    let z := (residualError A B ^ k) x
    (k : ℝ) * ‖A z‖ ^ 2 ≤ C * (energyNorm A x ^ 2 - energyNorm A z ^ 2) := by
  let z := (residualError A B ^ k) x
  calc
    _ ≤ (k : ℝ) * (C * ⟪B (A z), A z⟫_ℝ) :=
      mul_le_mul_of_nonneg_left (h.residual_bound (A z)) (Nat.cast_nonneg _)
    _ = C * ((k : ℝ) * ⟪B (A z), A z⟫_ℝ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (h.weighted_residual_loss k x) h.constant_nonneg

/-- The residual after $k$ sweeps is bounded by the initial energy with
the factor $\sqrt{C/(k+1)}$. The same estimate applies at $k=0$. -/
theorem smoothing (k : ℕ) (x : E) :
    ‖A ((residualError A B ^ k) x)‖ ≤ Real.sqrt (C / ((k : ℝ) + 1)) * energyNorm A x := by
  let z := (residualError A B ^ k) x
  have hsum := h.weighted_residual_loss k x
  change (k : ℝ) * ⟪B (A z), A z⟫_ℝ ≤ energyNorm A x ^ 2 - energyNorm A z ^ 2 at hsum
  have hnext := h.one_sweep_loss z
  have hweighted : ((k : ℝ) + 1) * ⟪B (A z), A z⟫_ℝ ≤ energyNorm A x ^ 2 :=
    by linarith only [hsum, hnext, sq_nonneg (energyNorm A (residualError A B z))]
  have hk : 0 < (k : ℝ) + 1 := by positivity
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (energyNorm_nonneg _ _))).mp
  rw [mul_pow, Real.sq_sqrt (div_nonneg h.constant_nonneg hk.le), div_mul_eq_mul_div]
  apply (le_div_iff₀ hk).mpr
  calc
    _ = ((k : ℝ) + 1) * ‖A z‖ ^ 2 := by ring
    _ ≤ ((k : ℝ) + 1) * (C * ⟪B (A z), A z⟫_ℝ) :=
      mul_le_mul_of_nonneg_left (h.residual_bound (A z)) hk.le
    _ = C * (((k : ℝ) + 1) * ⟪B (A z), A z⟫_ℝ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hweighted h.constant_nonneg

end SymmetricSmoother

/-- The common smoothing factor tends to zero as the sweep count grows. -/
theorem sqrt_smoothingFactor_tendsto (C : ℝ) :
    Tendsto (fun k : ℕ => Real.sqrt (C / ((k : ℝ) + 1))) atTop (𝓝 0) := by
  have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul C
  have h' : Tendsto (fun k : ℕ => C / ((k : ℝ) + 1)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, one_mul, mul_zero] using h
  simpa only [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp h'

end
end Multigrid
