/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Analytic.Division.AnalyticEvaluation
import Numlib.Analysis.Analytic.Division.AnisotropicScale

/-!
# Algebraic identities for convergent bivariate power series
-/

open Set
open scoped BigOperators

namespace lp

private abbrev PlaneCoeffs := lp (fun _ : ℕ × ℕ ↦ ℝ) 1
private abbrev monomial (z : ℝ × ℝ) (ij : ℕ × ℕ) : ℝ :=
  z.1 ^ ij.1 * z.2 ^ ij.2

/-- Evaluation is additive on the closed unit bidisc. -/
theorem evaluatePlaneCoefficients_add (f g : PlaneCoeffs) {z : ℝ × ℝ}
    (hx : ‖z.1‖ ≤ 1) (hy : ‖z.2‖ ≤ 1) :
    evaluatePlaneCoefficients (f + g) z =
      evaluatePlaneCoefficients f z + evaluatePlaneCoefficients g z := by
  unfold evaluatePlaneCoefficients
  simp only [coeFn_add, Pi.add_apply, mul_add]
  exact (summable_planeCoefficients_eval f hx hy).of_norm.tsum_add
    (summable_planeCoefficients_eval g hx hy).of_norm

/-- Evaluation commutes with multiplication of all the coefficients by one scalar. -/
theorem evaluatePlaneCoefficients_smul (c : ℝ) (f : PlaneCoeffs) (z : ℝ × ℝ) :
    evaluatePlaneCoefficients (c • f) z = c * evaluatePlaneCoefficients f z := by
  unfold evaluatePlaneCoefficients
  simp only [coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_left_comm _ c, tsum_mul_left]

/-- Evaluating a single unit coefficient in vertical degree d gives the monomial of
degree d in the vertical coordinate. -/
theorem evaluatePlaneCoefficients_single_degree (d : ℕ) (z : ℝ × ℝ) :
    evaluatePlaneCoefficients (lp.single 1 (0, d) 1) z = z.2 ^ d := by
  unfold evaluatePlaneCoefficients
  rw [tsum_eq_single (0, d)]
  · simp
  · intro ij hij
    simp [hij]

private theorem monomial_add (z : ℝ × ℝ) (a b : ℕ × ℕ) :
    monomial z (a + b) = monomial z a * monomial z b := by
  change z.1 ^ (a.1 + b.1) * z.2 ^ (a.2 + b.2) = _
  rw [pow_add, pow_add]
  ring

private theorem weighted_mul_fiber {H : Type*} [AddMonoid H] [Finset.HasAntidiagonal H]
    (f g : lp (fun _ : H ↦ ℝ) 1) (w : H → ℝ) (hw : ∀ a b, w (a + b) = w a * w b) (k : H) :
    (∑' p : (fun p : H × H ↦ p.1 + p.2) ⁻¹' {k},
      (w p.1.1 * f p.1.1) * (w p.1.2 * g p.1.2)) =
      w k * coefficientConvolution f g k := by
  rw [coefficientConvolution_apply, Finset.mul_sum]
  let A := (fun p : H × H ↦ p.1 + p.2) ⁻¹' {k}
  have hA : A = (Finset.antidiagonal k : Set (H × H)) := by
    ext p
    simp [A, Finset.mem_antidiagonal]
  let e := Set.equivOfEq hA
  rw [← Finset.tsum_subtype]
  calc
    _ = ∑' p : A, w k * (f p.1.1 * g p.1.2) := by
      apply tsum_congr
      intro p
      have h := hw p.1.1 p.1.2
      have hp : p.1.1 + p.1.2 = k := p.2
      rw [hp] at h
      rw [h]
      ring
    _ = _ := e.tsum_eq (fun p ↦ w k * (f p.1.1 * g p.1.2))

/-- Evaluation against a multiplicative weight respects the Cauchy product whenever the
two weighted coefficient families converge absolutely. -/
theorem tsum_mul_coefficientConvolution_eq {H : Type*} [AddMonoid H] [Finset.HasAntidiagonal H]
    (f g : lp (fun _ : H ↦ ℝ) 1) (w : H → ℝ) (hw : ∀ a b, w (a + b) = w a * w b)
    (hf : Summable fun p ↦ ‖w p * f p‖) (hg : Summable fun p ↦ ‖w p * g p‖) :
    (∑' k, w k * coefficientConvolution f g k) = (∑' p, w p * f p) * ∑' p, w p * g p := by
  rw [tsum_mul_tsum_of_summable_norm hf hg]
  have h := (summable_mul_of_summable_norm hf hg).hasSum.tsum_fiberwise (fun p : H × H ↦ p.1 + p.2)
  rw [← h.tsum_eq]
  exact tsum_congr fun k ↦ (weighted_mul_fiber f g w hw k).symm

/-- On the closed unit bidisc, evaluating the Cauchy product gives the ordinary
product of the two evaluated analytic series. -/
theorem evaluatePlaneCoefficients_convolution (f g : PlaneCoeffs) {z : ℝ × ℝ}
    (hx : ‖z.1‖ ≤ 1) (hy : ‖z.2‖ ≤ 1) :
    evaluatePlaneCoefficients (coefficientConvolution f g) z =
      evaluatePlaneCoefficients f z * evaluatePlaneCoefficients g z :=
  tsum_mul_coefficientConvolution_eq f g (monomial z) (monomial_add z)
    (summable_planeCoefficients_eval f hx hy) (summable_planeCoefficients_eval g hx hy)

/-- Rescaling the coefficients has the same effect as rescaling the evaluation point. -/
theorem evaluatePlaneCoefficients_rescale (f : PlaneCoeffs) (r s : ℝ)
    (hr : r ∈ Icc 0 1) (hs : s ∈ Icc 0 1) (z : ℝ × ℝ) :
    evaluatePlaneCoefficients (rescalePlaneCoefficients f r s hr hs) z =
      evaluatePlaneCoefficients f (r * z.1, s * z.2) := by
  unfold evaluatePlaneCoefficients
  apply tsum_congr
  rintro ⟨i, j⟩
  simp only [rescalePlaneCoefficients_apply, mul_pow]
  ring

/-- A coefficient family supported in vertical degrees below d evaluates to a
polynomial in that variable with analytic horizontal coefficients. -/
theorem evaluatePlaneCoefficients_remainder (f : PlaneCoeffs) (d : ℕ)
    (hf : ∀ i j, d ≤ j → f (i, j) = 0)
    {z : ℝ × ℝ} (hx : ‖z.1‖ ≤ 1) (hy : ‖z.2‖ ≤ 1) :
    evaluatePlaneCoefficients f z =
      ∑ j ∈ Finset.range d, (∑' i, z.1 ^ i * f (i, j)) * z.2 ^ j := by
  have h := (summable_planeCoefficients_eval f hx hy).of_norm
  unfold evaluatePlaneCoefficients
  have hflip : (∑' ij : ℕ × ℕ, monomial z ij * f ij) =
      ∑' j, ∑' i, monomial z (i, j) * f (i, j) := by
    refine ((Equiv.prodComm ℕ ℕ).tsum_eq (fun ij ↦ monomial z ij * f ij)).symm.trans ?_
    exact h.prod_symm.tsum_prod
  change (∑' ij : ℕ × ℕ, monomial z ij * f ij) = _
  rw [hflip]
  rw [tsum_eq_sum (s := Finset.range d)]
  · apply Finset.sum_congr rfl
    intro j _
    rw [← tsum_mul_right]
    exact tsum_congr fun i ↦ by change z.1 ^ i * z.2 ^ j * f (i, j) = _; ring
  · intro j hj
    have hj' : d ≤ j := Nat.le_of_not_gt fun h ↦ hj (Finset.mem_range.mpr h)
    have hz : (fun i : ℕ ↦ monomial z (i, j) * f (i, j)) = 0 := by
      funext i
      simp [hf i j hj']
    rw [hz]
    change (∑' _ : ℕ, (0 : ℝ)) = 0
    exact tsum_zero

/-- Evaluation at the origin is the constant coefficient. -/
theorem evaluatePlaneCoefficients_at_zero (f : PlaneCoeffs) :
    evaluatePlaneCoefficients f (0, 0) = f (0, 0) := by
  unfold evaluatePlaneCoefficients
  rw [tsum_eq_single (0, 0)]
  · simp
  · rintro ⟨i, j⟩ h
    cases i <;> cases j <;> simp_all

end lp
