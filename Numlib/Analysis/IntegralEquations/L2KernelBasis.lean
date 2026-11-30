/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.InnerProductSpace.l2Space
import Numlib.Analysis.IntegralEquations.L2Kernel

/-!
# Completeness of Hilbert basis products for square-integrable kernels
-/

open Filter MeasureTheory
open scoped ENNReal

namespace IntegralOperator

noncomputable section

variable {X ι : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
variable [MeasureTheory.IsSeparable μ]

/-- Products of the two copies of a complete one-variable Hilbert basis
separate square-integrable kernels. -/
theorem ae_eq_zero_of_integral_mul_basis_products {k : X × X → ℝ}
    (hk : MemLp k 2 (μ.prod μ)) (b : HilbertBasis ι ℝ (Lp ℝ 2 μ))
    (h : ∀ i j, (∫ p, k p * (b j p.2 * b i p.1) ∂(μ.prod μ)) = 0) :
    k =ᵐ[μ.prod μ] 0 := by
  let A := l2KernelCLM hk
  have hmatrix (i j : ι) :
      inner ℝ (b i) (A (b j)) = ∫ p, k p * (b j p.2 * b i p.1) ∂(μ.prod μ) := by
    have hF : Integrable (Function.uncurry fun x y => k (x, y) * (b j y * b i x))
        (μ.prod μ) := integrable_kernel_mul_prod hk (Lp.memLp (b j)) (Lp.memLp (b i))
    rw [L2.inner_eq_integral_mul, ← integral_integral hF]
    refine integral_congr_ae ?_
    filter_upwards [l2KernelCLM_apply_ae hk (b j)] with x hx
    change b i x * l2KernelCLM hk (b j) x = _
    rw [hx, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun y => by ring)
  have hz (j : ι) : A (b j) = 0 := by
    apply b.repr.injective
    ext i
    rw [b.repr_apply_apply, b.repr_apply_apply, inner_zero_right, hmatrix, h]
  refine ae_eq_zero_of_l2KernelCLM_eq_zero hk (ContinuousLinearMap.ext fun v => ?_)
  change A v = 0
  have hs := A.hasSum (b.hasSum_repr v)
  simp only [map_smul, hz, smul_zero] at hs
  have hzero : HasSum (fun _ : ι => (0 : Lp ℝ 2 μ)) 0 := hasSum_zero
  exact hs.unique hzero

end
end IntegralOperator
