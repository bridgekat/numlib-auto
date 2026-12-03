/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.Deriv.Pow
import Numlib.Analysis.InnerProductSpace.Projection.MultiplierStability
import Numlib.Optimization.Constrained.MultiplierLimits

/-!
# Section 3.2. Constant rank restricted to feasible points
-/

open Filter InnerProductSpace Set Constrained
open scoped Topology

namespace FacchineiPang.Chapter03

local notation "hh" => (0 : Fin 0 → ℝ → ℝ)
local notation "gg" => (fun (_ : Fin 1) (y : ℝ) => y ^ 2)
local notation "FF" => (fun _ : ℝ => (1 : ℝ))

private theorem squareFeasible : feasible hh gg = {(0 : ℝ)} := by
  ext x
  rw [mem_feasible, mem_singleton_iff]
  constructor
  · intro hx
    exact sq_eq_zero_iff.mp (le_antisymm (hx.2 0) (sq_nonneg x))
  · rintro rfl
    exact ⟨fun i => Fin.elim0 i, fun _ => by norm_num⟩

private theorem squareGradient (x : ℝ) : gradient (fun y : ℝ => y ^ 2) x = 2 * x := by
  have hd : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
    simpa only [Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 by decide, pow_one] using hasDerivAt_pow 2 x
  apply (toDual ℝ ℝ).injective
  rw [toDual_gradient, hd.hasFDerivAt.fderiv]
  apply ContinuousLinearMap.ext
  intro y
  rw [toDual_apply_apply, Real.inner_apply]
  change y * (2 * x) = (2 * x) * y
  ring

private theorem squareCRCQ : IsInequalityCRCQPoint gg (0 : ℝ) := by
  have hset : inequalityFeasible gg = {(0 : ℝ)} := by
    ext x
    change (∀ i : Fin 1, x ^ 2 ≤ 0) ↔ x ∈ ({0} : Set ℝ)
    rw [mem_singleton_iff]
    constructor
    · intro hx
      exact sq_eq_zero_iff.mp (le_antisymm (hx 0) (sq_nonneg x))
    · rintro rfl _
      norm_num
  refine ⟨by rw [hset]; exact mem_singleton _, ?_⟩
  have hz : ∀ᶠ y : ℝ in 𝓝[inequalityFeasible gg] 0, y ∈ inequalityFeasible gg :=
    self_mem_nhdsWithin
  filter_upwards [hz] with y hy J _
  rw [hset, mem_singleton_iff] at hy
  rw [hy]

/-- The printed feasible-neighborhood CRCQ in **Lemma 3.2.8** of
[facchinei2003finite] does not imply the fixed-problem SBCQ.
The constraint (x^2 le 0) has one feasible point with zero gradient,
where the constant field has no multiplier. -/
theorem lemma_3_2_8_crcq_counterexample :
    (∀ j : Fin 1, ContDiff ℝ 2 (gg j)) ∧ IsInequalityCRCQPoint gg (0 : ℝ) ∧
      IsVariationalInequalitySolution FF 0 0 (feasible hh gg) 0 ∧
        ¬ HasFixedVISBCQAt FF hh gg 0 := by
  have hsol : IsVariationalInequalitySolution FF 0 0 (feasible hh gg) 0 := by
    rw [squareFeasible, isVariationalInequalitySolution_zero_zero_iff]
    refine ⟨mem_singleton _, fun y hy => ?_⟩
    rw [mem_singleton_iff.mp hy, sub_self, inner_zero_right]
  refine ⟨fun _ => contDiff_id.pow 2, squareCRCQ, hsol, fun hS => ?_⟩
  obtain ⟨p, _, hp⟩ := hS.2 (fun _ => 0) (fun _ => hsol) tendsto_const_nhds
  obtain ⟨k, hk⟩ := hp.exists
  have hs := (isVIKKTPoint_iff.mp hk).2.1
  simp only [vectorLagrangian, Fin.sum_univ_zero, add_zero, squareGradient, mul_zero,
    smul_zero, Finset.sum_const_zero, one_ne_zero] at hs

/-- For the same constraint, the ambient kernels do not converge along
nonzero points to their value at zero. This is the unrestricted limit
in condition (b) of **Proposition 3.2.9** of [facchinei2003finite]. -/
theorem proposition_3_2_9_ambient_kernel_counterexample :
    IsInequalityCRCQPoint gg (0 : ℝ) ∧
      (1 : ℝ) * gradient (gg 0) 0 = 0 ∧
      ∃ y : ℕ → ℝ, Tendsto y atTop (𝓝 0) ∧
        ∀ k (v : ℝ), v * gradient (gg 0) (y k) = 0 → v = 0 := by
  refine ⟨squareCRCQ, by rw [squareGradient, mul_zero, mul_zero], ?_⟩
  let y (k : ℕ) := (1 : ℝ) / ((k : ℝ) + 1)
  refine ⟨y, tendsto_one_div_add_atTop_nhds_zero_nat, fun k v hv => ?_⟩
  rw [squareGradient] at hv
  exact (mul_eq_zero.mp hv).resolve_right (by dsimp only [y]; positivity)

end FacchineiPang.Chapter03
