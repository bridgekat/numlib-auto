/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Pairing integrals on a finite set of incidences -/

namespace MeasureTheory

open Filter

/-- If two paired incidences carry the same measure and test function, the
sum of the averaged flux pairings equals the sum of the original flux pairings.
Fixed incidences retain their full contribution. -/
theorem sum_integral_average_mul_eq {E X : Type*} [Fintype E] [MeasurableSpace X]
    (partner : E ≃ E) (μ : E → Measure X) (t v : E → X → ℝ)
    (hμ : ∀ e, μ (partner e) = μ e) (hv : ∀ e, v (partner e) =ᵐ[μ e] v e)
    (ht : ∀ e, MemLp (t e) 2 (μ e)) (hs : ∀ e, MemLp (v e) 2 (μ e)) :
    (∑ e, ∫ x, ((t e x + t (partner e) x) / 2) * v e x ∂μ e) =
      ∑ e, ∫ x, t e x * v e x ∂μ e := by
  let a (e : E) := ∫ x, t e x * v e x ∂μ e
  calc
    _ = ∑ e : E, (a e + a (partner e)) / 2 := by
      refine Finset.sum_congr rfl fun e _ => ?_
      have hm : MemLp (t (partner e)) 2 (μ e) := hμ e ▸ ht (partner e)
      have hc : (∫ x, t (partner e) x * v e x ∂μ e) = a (partner e) := by
        unfold a
        rw [hμ]
        exact integral_congr_ae (EventuallyEq.rfl.mul (hv e).symm)
      simp_rw [div_mul_eq_mul_div, add_mul]
      rw [integral_div]
      congr 1
      calc
        _ = a e + ∫ x, t (partner e) x * v e x ∂μ e :=
          integral_add ((ht e).integrable_mul (hs e)) (hm.integrable_mul (hs e))
        _ = _ := by rw [hc]
    _ = ∑ e : E, a e := by
      rw [← Finset.sum_div, Finset.sum_add_distrib, Equiv.sum_comp partner a]
      ring

end MeasureTheory
