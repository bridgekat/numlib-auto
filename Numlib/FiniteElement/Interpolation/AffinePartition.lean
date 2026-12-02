/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.FiniteElement.Conforming.AffineCellPartition
import Numlib.FiniteElement.Conforming.Triangulation

/-!
# Gradient estimates on affine cell partitions
-/

open MeasureTheory Set TopologicalSpace
open scoped ENNReal

namespace AffineCellPartition

noncomputable section

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)

/-- On a finite affine partition, the squared Sobolev seminorm is the sum
of the squared seminorms over the open cells. -/
theorem sobolevSeminorm_sq_eq_sum {Ω : Opens V} {I J : Type*} [Fintype I] [Finite J]
    (M : AffineCellPartition Ω I J) {m : ℕ} {u : V → ℝ} (hu : MemSobolev u m 2 Ω volume) :
    (sobolevSeminorm u m 2 Ω volume).toReal ^ 2 =
      ∑ i, (sobolevSeminorm u m 2 (M.cell i) volume).toReal ^ 2 := by
  have h := sobolevSeminorm_rpow_eq_sum ENNReal.ofNat_ne_top M.cell_le M.cell_disjoint
    M.iUnion_cell_ae_eq hu
  have hr : sobolevSeminorm u m 2 Ω volume ^ (2 : ℕ) =
      ∑ i, sobolevSeminorm u m 2 (M.cell i) volume ^ (2 : ℕ) := by
    simpa only [ENNReal.toReal_ofNat, ← Nat.cast_ofNat (R := ℝ) (n := 2), ENNReal.rpow_natCast]
      using h
  have hreal := congrArg ENNReal.toReal hr
  rw [ENNReal.toReal_sum (fun i _ => ENNReal.pow_ne_top
    (hu.mono_set (M.cell_le i)).sobolevSeminorm_ne_top)] at hreal
  simpa only [ENNReal.toReal_pow] using hreal

/-- Assemble a cellwise gradient error estimate with a common constant. -/
theorem gradient_error_le_of_cell {Ω : Opens V} {I J : Type*} [Finite I] [Finite J]
    (M : AffineCellPartition Ω I J) {m : ℕ} (hm : 1 ≤ m)
    {u v : V → ℝ} (hu : MemSobolev u m 2 Ω volume) (hv : MemSobolev v 1 2 Ω volume)
    (localInterp : I → V → ℝ)
    (he : ∀ i, EqOn v (localInterp i) (M.cell i : Set V)) {A : ℝ} (hA : 0 ≤ A)
    (hloc : ∀ i, sobolevSeminorm (u - localInterp i) 1 2 (M.cell i) volume ≤
      ENNReal.ofReal A * sobolevSeminorm u m 2 (M.cell i) volume) :
    (sobolevSeminorm (u - v) 1 2 Ω volume).toReal ≤
      A * (sobolevSeminorm u m 2 Ω volume).toReal := by
  let _ := Fintype.ofFinite I
  have hw : MemSobolev (u - v) 1 2 Ω volume := (hu.mono_order (by exact_mod_cast hm)).sub hv
  apply le_of_pow_le_pow_left₀ (n := 2) two_ne_zero (by positivity)
  rw [sobolevSeminorm_sq_eq_sum M hw, mul_pow, sobolevSeminorm_sq_eq_sum M hu, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have ha : (u - v) =ᵐ[volume.restrict (M.cell i : Set V)] u - localInterp i := by
    filter_upwards [ae_restrict_mem (M.cell i).isOpen.measurableSet] with x hx
    change u x - v x = u x - localInterp i x
    rw [he i hx]
  have hl := hloc i
  rw [← sobolevSeminorm_congr_ae ha] at hl
  have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (hu.mono_set (M.cell_le i)).sobolevSeminorm_ne_top) hl
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hA] at hreal
  simpa only [mul_pow] using pow_le_pow_left₀ ENNReal.toReal_nonneg hreal 2

end
end AffineCellPartition

namespace FiniteElement

/-- The affine interpolation factor with one inverse derivative is bounded
by a common shape ratio times the global mesh diameter to the approximation order. -/
theorem affineGradientFactor_le {k : ℕ} (C h β d ρ : ℝ)
    (hC : 0 ≤ C) (hd : 0 ≤ d) (hρ : 0 < ρ)
    (hh : d ≤ h) (hβ : d ≤ β * ρ) :
    C * d ^ (k + 1) / ρ ≤ C * β * h ^ k := by
  have hb : 0 ≤ β := (div_nonneg hd hρ.le).trans ((div_le_iff₀ hρ).2 hβ)
  have h₁ : d / ρ ≤ β := (div_le_iff₀ hρ).2 hβ
  have h₂ : d ^ k ≤ h ^ k := pow_le_pow_left₀ hd hh _
  calc
    _ = C * (d / ρ * d ^ k) := by rw [pow_succ, div_eq_mul_inv, div_eq_mul_inv]; ring
    _ ≤ C * (β * h ^ k) := mul_le_mul_of_nonneg_left
      (mul_le_mul h₁ h₂ (pow_nonneg hd _) hb) hC
    _ = _ := by ring
end FiniteElement
