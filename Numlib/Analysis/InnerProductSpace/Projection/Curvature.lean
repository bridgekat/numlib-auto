/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Optimization.Constrained.KKTDirection

/-!
# Second variation of convex projection constraints at a limiting multiplier
-/

open Filter InnerProductSpace Set
open scoped Topology

namespace Constrained

variable {E ι κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype ι] [Fintype κ]
variable {h : ι → E →ᵃ[ℝ] ℝ} {g : κ → E → ℝ} {F : E → E} {x : E}

local notation "M" => ((ι → ℝ) × (κ → ℝ))
local notation "hh" => (fun i => (h i : E → ℝ))

set_option maxHeartbeats 800000 in
-- The finite sums are elaborated together with the second-order Taylor limit.
/-- For affine equalities, a limit of nearby KKT multipliers maximizes the
second variation in the limiting normalized displacement direction. -/
theorem kktMultiplier_maximizes_secondVariation_of_tendsto
    {u : ℕ → E} {r : ℕ → ℝ} {p : ℕ → M} {a b : M} {v : E}
    {J : ℕ → E → E} (hu : Tendsto u atTop (𝓝 x)) (ha : Tendsto p atTop (𝓝 a))
    (hr : ∀ k, 0 < r k) (hv : Tendsto (fun k => (r k)⁻¹ • (u k - x)) atTop (𝓝 v))
    (hK : ∀ᶠ k in atTop, IsVIKKTPoint (J k) hh g (u k) (p k).1 (p k).2)
    (haK : IsVIKKTPoint F hh g x a.1 a.2) (hbK : IsVIKKTPoint F hh g x b.1 b.2)
    (hg : ∀ j, ContDiffAt ℝ 2 (g j) x) :
    (∑ j, b.2 j * (iteratedFDeriv ℝ 2 (g j) x (fun _ => v) / 2)) ≤
      ∑ j, a.2 j * (iteratedFDeriv ℝ 2 (g j) x (fun _ => v) / 2) := by
  let R (j : κ) (k : ℕ) :=
    (g j (u k) - g j x - fderiv ℝ (g j) x (u k - x)) / r k ^ 2
  have hzero (j : κ) : ∀ᶠ k in atTop, a.2 j * g j (u k) = 0 := by
    by_cases hj : a.2 j = 0
    · simp [hj]
    have hjp := lt_of_le_of_ne (haK.nonneg j) (Ne.symm hj)
    have hpl := (((continuous_apply j).comp continuous_snd).tendsto a).comp ha
    filter_upwards [hK, hpl.eventually (lt_mem_nhds hjp)] with k hk hp
    have hp' : 0 < (p k).2 j := hp
    rw [(mul_eq_zero.mp (hk.complementary j)).resolve_left hp'.ne', mul_zero]
  have hzeroAll : ∀ᶠ k in atTop, ∀ j, a.2 j * g j (u k) = 0 :=
    eventually_all.mpr hzero
  have hR (j : κ) : Tendsto (R j) atTop
      (𝓝 (iteratedFDeriv ℝ 2 (g j) x (fun _ => v) / 2)) := by
    have hw : Tendsto (fun k => u k - x) atTop (𝓝 (0 : E)) := by
      simpa only [sub_self] using hu.sub_const x
    simpa only [R, add_sub_cancel] using Optimization.tendsto_sub_div_sq_of_contDiffAt
      (hg j) (Eventually.of_forall hr) hw hv
  have hR₂ (c : M) : Tendsto (fun k => ∑ j, c.2 j * R j k) atTop
      (𝓝 (∑ j, c.2 j * (iteratedFDeriv ℝ 2 (g j) x (fun _ => v) / 2))) :=
    tendsto_finsetSum Finset.univ fun j _ => (hR j).const_mul _
  apply le_of_tendsto_of_tendsto (hR₂ b) (hR₂ a)
  filter_upwards [hK, hzeroAll] with k hk hz
  have heq (i : ι) : fderiv ℝ (hh i) x (u k - x) = 0 := by
    rw [(h i).hasFDerivAt_of_finiteDimensional x |>.fderiv]
    change (h i).linear (u k - x) = 0
    rw [← vsub_eq_sub, (h i).linear_apply_vsub, vsub_eq_sub,
      hk.feasible_eq i, haK.feasible_eq i, sub_self]
  have hstatA := congrArg (fun L : E →L[ℝ] ℝ => L (u k - x)) haK.stationary
  have hstatB := congrArg (fun L : E →L[ℝ] ℝ => L (u k - x)) hbK.stationary
  simp only [add_apply, sum_apply, smul_apply, smul_eq_mul, heq,
    mul_zero, Finset.sum_const_zero, add_zero, zero_apply] at hstatA hstatB
  have hsame : (∑ j, b.2 j * fderiv ℝ (g j) x (u k - x)) =
      ∑ j, a.2 j * fderiv ℝ (g j) x (u k - x) := by
    linarith only [hstatA, hstatB]
  have heval (c : M) (hc : IsVIKKTPoint F hh g x c.1 c.2) :
       (∑ j, c.2 j * R j k) = ((∑ j, c.2 j * g j (u k)) -
        ∑ j, c.2 j * fderiv ℝ (g j) x (u k - x)) / (r k ^ 2) := by
    simp only [R, ← mul_div_assoc, ← Finset.sum_div, mul_sub, hc.complementary,
      sub_zero, Finset.sum_sub_distrib]
  rw [heval b hbK, heval a haK, hsame]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  apply sub_le_sub_right
  rw [Finset.sum_eq_zero (fun j _ => hz j)]
  exact Finset.sum_nonpos fun j _ => mul_nonpos_of_nonneg_of_nonpos (hbK.nonneg j)
    (hk.feasible_ineq j)

end Constrained
