/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Convex.Function.Gateaux
import Numlib.Optimization.Optimality.Approximate

/-!
# Nonnegative Hessian curvature of convex functions
-/

open Filter InnerProductSpace Set
open scoped Topology

namespace Optimization

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- A convex function's Hessian is positive semidefinite wherever the function
is twice continuously differentiable. -/
theorem inner_hessianOperator_nonneg_of_convexOn {f : E → ℝ} {x : E}
    (hc : ConvexOn ℝ univ f) (hf : ContDiffAt ℝ 2 f x) (d : E) :
    0 ≤ inner ℝ d (hessianOperator f x d) := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
    nhdsWithin_le_nhds
  have hp : ∀ᶠ (t : ℝ) in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have hw : Tendsto (fun t : ℝ => t • d) (𝓝[>] 0) (𝓝 (0 : E)) := by
    simpa only [zero_smul] using ht.smul (tendsto_const_nhds (x := d))
  have hv : Tendsto (fun t : ℝ => t⁻¹ • t • d) (𝓝[>] 0) (𝓝 d) := by
    refine tendsto_const_nhds.congr' (hp.mono fun t h => ?_)
    exact (inv_smul_smul₀ h.ne' d).symm
  have hlim := tendsto_sub_div_sq_of_contDiffAt hf hp hw hv
  have hnonneg := ge_of_tendsto hlim (hp.mono fun t _ => by
    apply div_nonneg _ (sq_nonneg _)
    have hh := hc.add_lineDeriv_le (mem_univ x) (mem_univ (x + t • d))
      (fun v => (hf.differentiableAt (by norm_num)).hasFDerivAt.hasLineDerivAt v)
    rw [add_sub_cancel_left] at hh
    linarith)
  have heq := inner_hessianOperator_apply hf d d
  have htup : (![d, d] : Fin 2 → E) = (fun _ => d) := by ext i; fin_cases i <;> rfl
  rw [htup] at heq
  linarith only [heq, hnonneg]

end Optimization
