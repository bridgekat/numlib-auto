/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Matrix.Function.Exp
import Numlib.LinearAlgebra.Matrix.Decomposition.Schur

/-!
# Asymptotic stability of matrix exponentials

A complex finite-dimensional linear evolution tends to zero in operator
norm exactly when every eigenvalue of its generator has negative real
part. The existing Schur bound controls the polynomial factors from
nonnormality. Spectral mapping gives the converse.
-/

open Filter NormedSpace
open scoped Topology Matrix.Norms.L2Operator

namespace Matrix

private theorem tendsto_exp_mul_pow_of_neg {a : ℝ} (ha : a < 0) (k : ℕ) :
    Tendsto (fun t : ℝ => Real.exp (a * t) * t ^ k) atTop (𝓝 0) := by
  have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp
    (tendsto_id.const_mul_atTop (neg_pos.mpr ha))
  have h' := h.const_mul ((-a) ^ k)⁻¹
  rw [mul_zero] at h'
  apply h'.congr
  intro t
  change ((-a) ^ k)⁻¹ * (((-a) * t) ^ k * Real.exp (-((-a) * t))) = _
  rw [show -((-a) * t) = a * t by ring, mul_pow]
  calc
    ((-a) ^ k)⁻¹ * ((-a) ^ k * t ^ k * Real.exp (a * t)) =
        (((-a) ^ k)⁻¹ * (-a) ^ k) * (t ^ k * Real.exp (a * t)) := by ring
    _ = _ := by
      rw [inv_mul_cancel₀ (pow_ne_zero _ (neg_ne_zero.mpr ha.ne)), one_mul, mul_comm]

/-- A finite-dimensional complex evolution tends to zero in operator norm
if all eigenvalues of its generator have strictly negative real part.
The Schur factor accounts for arbitrary nonnormal generators. -/
theorem tendsto_exp_smul_zero_of_spectrum_re_neg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (hA : ∀ z ∈ spectrum ℂ A, z.re < 0) :
    Tendsto (fun t : ℝ => exp (t • A)) atTop (𝓝 0) := by
  cases n with
  | zero =>
    have h : (fun t : ℝ => exp (t • A)) = fun _ => 0 :=
      funext fun _ => Subsingleton.elim _ _
    rw [h]
    exact tendsto_const_nhds
  | succ n =>
    classical
    let α := spectralAbscissa A
    obtain ⟨z, hz, hzα⟩ := exists_mem_spectrum_re_eq_spectralAbscissa
      (Matrix.finite_spectrum A).isCompact
      (spectrum.nonempty_of_isAlgClosed_of_finiteDimensional ℂ A)
    have hα : α < 0 := by
      change spectralAbscissa A < 0
      rw [← hzα]
      exact hA z hz
    obtain ⟨Q, hQ, hT, -⟩ := exists_unitary_conj_upperTriangular A
    let N := star Q * A * Q - diagonal fun i => (star Q * A * Q) i i
    refine squeeze_zero_norm' (a := fun t => Real.exp (α * t) * schurExpFactor Q A t) ?_ ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      exact l2_opNorm_exp_smul_le_of_schur hQ hT ht
    have hterm (k : ℕ) : Tendsto
        (fun t : ℝ => Real.exp (α * t) * (‖t • N‖ ^ k / (k.factorial : ℝ))) atTop (𝓝 0) := by
      have h := (tendsto_exp_mul_pow_of_neg hα k).const_mul (‖N‖ ^ k / (k.factorial : ℝ))
      rw [mul_zero] at h
      apply h.congr'
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      rw [norm_smul, Real.norm_of_nonneg ht, mul_pow]
      ring
    have hsum (s : Finset ℕ) : Tendsto
        (fun t : ℝ => ∑ k ∈ s, Real.exp (α * t) * (‖t • N‖ ^ k / (k.factorial : ℝ)))
        atTop (𝓝 0) := by
      induction s using Finset.induction_on with
      | empty => simp
      | insert k s hk ih =>
        simpa only [Finset.sum_insert hk, add_zero] using (hterm k).add ih
    simpa only [α, schurExpFactor, N, Finset.mul_sum] using
      hsum (Finset.range (Fintype.card (Fin (n + 1))))

/-- Decay of the full finite-dimensional evolution in operator norm is
equivalent to strict left-half-plane spectrum. -/
theorem tendsto_exp_smul_zero_iff_spectrum_re_neg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    Tendsto (fun t : ℝ => exp (t • A)) atTop (𝓝 0) ↔ ∀ z ∈ spectrum ℂ A, z.re < 0 := by
  refine ⟨fun h z hz => ?_, tendsto_exp_smul_zero_of_spectrum_re_neg A⟩
  have : Nonempty (Fin n) := by
    cases n with
    | zero => exact (hz (isUnit_of_subsingleton _)).elim
    | succ n => infer_instance
  by_contra! hz'
  have hbound : ∀ᶠ t : ℝ in atTop, (1 : ℝ) ≤ ‖exp (t • A)‖ := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have hmem : Complex.exp (t * z) ∈ spectrum ℂ (exp (t • A)) := by
      rw [Matrix.spectrum_exp_smul]
      exact ⟨z, hz, rfl⟩
    have hl := spectrum.norm_le_norm_of_mem hmem
    rw [Complex.norm_exp, Complex.re_ofReal_mul] at hl
    exact (Real.one_le_exp (mul_nonneg ht hz')).trans hl
  have hle := le_of_tendsto_of_tendsto tendsto_const_nhds
    (by simpa only [norm_zero] using h.norm) hbound
  exact (not_le_of_gt zero_lt_one) hle

end Matrix
