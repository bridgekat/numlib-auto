/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Analytic.Division.CoefficientConvolution

/-!
# Anisotropic scaling of a regular power series with a distinguished vertical index
-/

open scoped BigOperators

namespace lp

private abbrev DegreeCoeffs (H : Type*) := lp (fun _ : H × ℕ ↦ ℝ) 1

variable {H : Type*}

private theorem summable_norm_degreeCoeffs (f : (DegreeCoeffs H)) : Summable fun ij ↦ ‖f ij‖ := by
  simpa using (lp.memℓp f).summable (by simp : 0 < (1 : ENNReal).toReal)

private theorem weight_mem_Icc {r s : ℝ} (hr : r ∈ Set.Icc 0 1) (hs : s ∈ Set.Icc 0 1)
    (i j : ℕ) : r ^ i * s ^ j ∈ Set.Icc 0 1 := by
  refine ⟨mul_nonneg (pow_nonneg hr.1 _) (pow_nonneg hs.1 _), ?_⟩
  calc
    _ ≤ (1 : ℝ) * 1 :=
      mul_le_mul (pow_le_one₀ hr.1 hr.2) (pow_le_one₀ hs.1 hs.2) (pow_nonneg hs.1 _) zero_le_one
    _ = 1 := one_mul _

/-- Shrink the two coordinates of an absolutely summable coefficient family graded
in the horizontal index. -/
noncomputable def rescaleCoefficientsByDegree (degree : H → ℕ) (f : (DegreeCoeffs H))
    (r s : ℝ) (hr : r ∈ Set.Icc 0 1) (hs : s ∈ Set.Icc 0 1) : (DegreeCoeffs H) :=
  ⟨fun ij ↦ (r ^ degree ij.1 * s ^ ij.2) * f ij, by
    have h (ij : H × ℕ) : ‖(r ^ degree ij.1 * s ^ ij.2) * f ij‖ ≤ ‖f ij‖ := by
      have hw := weight_mem_Icc hr hs (degree ij.1) ij.2
      rw [norm_mul, Real.norm_of_nonneg hw.1]
      exact mul_le_of_le_one_left (norm_nonneg _) hw.2
    apply (memℓp_gen_iff (p := 1) (by simp)).mpr
    simpa only [ENNReal.toReal_one, Real.rpow_one] using
      (summable_norm_degreeCoeffs f).of_nonneg_of_le (fun _ ↦ norm_nonneg _) h⟩

/-- Formula for a rescaled coefficient. -/
@[simp] theorem rescaleCoefficientsByDegree_apply (degree : H → ℕ) (f : (DegreeCoeffs H))
    (r s : ℝ) (hr : r ∈ Set.Icc 0 1) (hs : s ∈ Set.Icc 0 1) (i : H) (j : ℕ) :
    rescaleCoefficientsByDegree degree f r s hr hs (i, j) = (r ^ degree i * s ^ j) * f (i, j) :=
  rfl

private theorem normalizing_factor_mul_scale {c s : ℝ} (hc : c ≠ 0) (hs : 0 < s)
    (d : ℕ) : ‖(c * s ^ d)⁻¹‖ * s ^ (d + 1) = s / ‖c‖ := by
  rw [norm_inv, norm_mul, Real.norm_of_nonneg (pow_nonneg hs.le _), pow_succ]
  field_simp [norm_ne_zero_iff.mpr hc, hs.ne']

/-- A regular series becomes a small coefficient perturbation of a monomial when the
horizontal radius shrinks one order faster than the leading vertical monomial. -/
theorem norm_regular_rescaleByDegree_sub_monomial_le [Zero H] [DecidableEq H]
    (degree : H → ℕ) (hdegree : ∀ i, degree i = 0 ↔ i = 0) (f : (DegreeCoeffs H)) (d : ℕ)
    (hlow : ∀ j < d, f (0, j) = 0) (hc : f (0, d) ≠ 0)
    {s : ℝ} (hs : 0 < s) (hs₁ : s ≤ 1)
    (hr : s ^ (d + 1) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨pow_nonneg hs.le _, pow_le_one₀ hs.le hs₁⟩) :
    ‖(f (0, d) * s ^ d)⁻¹ • rescaleCoefficientsByDegree degree f
      (s ^ (d + 1)) s hr ⟨hs.le, hs₁⟩ - lp.single 1 (0, d) 1‖ ≤
      s / ‖f (0, d)‖ * ‖f‖ := by
  let r := s ^ (d + 1)
  let g := (f (0, d) * s ^ d)⁻¹ • rescaleCoefficientsByDegree degree f r s hr ⟨hs.le, hs₁⟩
  let m : (DegreeCoeffs H) := lp.single 1 (0, d) 1
  let C := s / ‖f (0, d)‖
  have hC : 0 ≤ C := div_nonneg hs.le (norm_nonneg _)
  have hbound (i : H) (j : ℕ) : ‖(g - m) (i, j)‖ ≤ C * ‖f (i, j)‖ := by
    have hden : f (0, d) * s ^ d ≠ 0 := mul_ne_zero hc (pow_ne_zero _ hs.ne')
    have hgi : g (i, j) = (f (0, d) * s ^ d)⁻¹ * ((r ^ degree i * s ^ j) * f (i, j)) :=
      rfl
    by_cases hlead : (i, j) = (0, d)
    · have hij := Prod.mk.inj hlead
      obtain ⟨hi, hj⟩ := hij
      subst i
      subst j
      have hg₀ : g (0, d) = 1 := by
        rw [hgi, (hdegree 0).mpr rfl, pow_zero, one_mul, mul_comm (s ^ d), inv_mul_cancel₀ hden]
      have hm₀ : m (0, d) = 1 := by simp [m]
      change ‖g (0, d) - m (0, d)‖ ≤ _
      rw [hg₀, hm₀, sub_self, _root_.norm_zero]
      exact mul_nonneg hC (norm_nonneg _)
    change ‖g (i, j) - m (i, j)‖ ≤ _
    have hm : m (i, j) = 0 := by simp [m, hlead]
    rw [hm, sub_zero, hgi]
    by_cases hz : i = 0 ∧ j < d
    · rw [show f (i, j) = 0 by simpa [hz.1] using hlow j hz.2]
      simp
    have hw : r ^ degree i * s ^ j ≤ s ^ (d + 1) := by
      by_cases hi : i = 0
      · have hj : d + 1 ≤ j := by
          subst i
          have hj₁ : ¬ j < d := fun hj₁ ↦ hz ⟨rfl, hj₁⟩
          have hj₂ : j ≠ d := fun hj₂ ↦ hlead (Prod.ext rfl hj₂)
          omega
        simpa only [(hdegree i).mpr hi, pow_zero, one_mul] using pow_le_pow_of_le_one hs.le hs₁ hj
      · have hi₀ : 1 ≤ degree i := Nat.one_le_iff_ne_zero.mpr ((hdegree i).not.mpr hi)
        calc
          _ ≤ r ^ degree i * 1 :=
            mul_le_mul_of_nonneg_left (pow_le_one₀ hs.le hs₁) (pow_nonneg hr.1 _)
          _ = r ^ degree i := mul_one _
          _ ≤ r ^ 1 := pow_le_pow_of_le_one hr.1 hr.2 hi₀
          _ = s ^ (d + 1) := pow_one _
    rw [norm_mul, norm_mul, Real.norm_of_nonneg
      (mul_nonneg (pow_nonneg hr.1 _) (pow_nonneg hs.le _))]
    calc
      _ = (‖(f (0, d) * s ^ d)⁻¹‖ * (r ^ degree i * s ^ j)) * ‖f (i, j)‖ :=
        (mul_assoc _ _ _).symm
      _ ≤ (‖(f (0, d) * s ^ d)⁻¹‖ * s ^ (d + 1)) * ‖f (i, j)‖ := by gcongr
      _ = C * ‖f (i, j)‖ := by rw [normalizing_factor_mul_scale hc hs]
  change ‖g - m‖ ≤ C * ‖f‖
  rw [norm_eq_tsum_norm_one, norm_eq_tsum_norm_one f, ← tsum_mul_left]
  have hleft := summable_norm_degreeCoeffs (g - m)
  have hright := (summable_norm_degreeCoeffs f).mul_left C
  exact hleft.tsum_le_tsum (fun ij ↦ hbound ij.1 ij.2) hright

/-- Some sufficiently small anisotropic radii make the normalized regular germ a
strict perturbation of the distinguished monomial. -/
theorem exists_rescaleByDegree_norm_sub_monomial_lt_one [Zero H] [DecidableEq H]
    (degree : H → ℕ) (hdegree : ∀ i, degree i = 0 ↔ i = 0) (f : (DegreeCoeffs H)) (d : ℕ)
    (hlow : ∀ j < d, f (0, j) = 0) (hc : f (0, d) ≠ 0) :
    ∃ (s : ℝ) (hs : s ∈ Set.Ioo 0 1),
      ‖(f (0, d) * s ^ d)⁻¹ • rescaleCoefficientsByDegree degree f (s ^ (d + 1)) s
        ⟨pow_nonneg hs.1.le _, pow_le_one₀ hs.1.le hs.2.le⟩ ⟨hs.1.le, hs.2.le⟩ -
        lp.single 1 (0, d) 1‖ < 1 := by
  let a := ‖f (0, d)‖
  have ha : 0 < a := norm_pos_iff.mpr hc
  let s := min (1 / 2 : ℝ) (a / (2 * (‖f‖ + 1)))
  have hD : 0 < 2 * (‖f‖ + 1) := by positivity
  have hs : s ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_min (by norm_num) (div_pos ha hD), (min_le_left _ _).trans_lt (by norm_num)⟩
  refine ⟨s, hs, (norm_regular_rescaleByDegree_sub_monomial_le degree hdegree f d hlow hc
    hs.1 hs.2.le).trans_lt ?_⟩
  change s / a * ‖f‖ < 1
  have hb := (le_div_iff₀ hD).mp (min_le_right (1 / 2 : ℝ) (a / (2 * (‖f‖ + 1))))
  rw [div_mul_eq_mul_div, div_lt_iff₀ ha, one_mul]
  nlinarith only [hb, hs.1, ha]

/-- A regular graded coefficient family admits Cauchy division after anisotropic shrinking. -/
theorem exists_rescaled_coefficient_division_byDegree_of_regular
    [AddMonoid H] [Finset.HasAntidiagonal H]
    (degree : H → ℕ) (hdegree : ∀ i, degree i = 0 ↔ i = 0) (f g : (DegreeCoeffs H)) (d : ℕ)
    (hlow : ∀ j < d, f (0, j) = 0) (hc : f (0, d) ≠ 0) :
    ∃ (s : ℝ) (hs : s ∈ Set.Ioo 0 1),
      let r := s ^ (d + 1)
      let hr : r ∈ Set.Icc 0 1 := ⟨pow_nonneg hs.1.le _, pow_le_one₀ hs.1.le hs.2.le⟩
      let f' := (f (0, d) * s ^ d)⁻¹ •
        rescaleCoefficientsByDegree degree f r s hr ⟨hs.1.le, hs.2.le⟩
      let g' := rescaleCoefficientsByDegree degree g r s hr ⟨hs.1.le, hs.2.le⟩
      ∃! qr : (DegreeCoeffs H) × (DegreeCoeffs H),
        g' = coefficientConvolution f' qr.1 + qr.2 ∧ ∀ i n, d ≤ n → qr.2 (i, n) = 0 := by
  classical
  obtain ⟨s, hs, hn⟩ := exists_rescaleByDegree_norm_sub_monomial_lt_one degree hdegree f d hlow hc
  exact ⟨s, hs, existsUnique_coefficient_division_of_norm_sub_monomial_lt_one_indexed d _ _ hn⟩

private abbrev PlaneCoeffs := DegreeCoeffs ℕ

/-- Shrink the two coordinates of an absolutely summable bivariate coefficient family. -/
noncomputable def rescalePlaneCoefficients (f : PlaneCoeffs)
    (r s : ℝ) (hr : r ∈ Set.Icc 0 1) (hs : s ∈ Set.Icc 0 1) : PlaneCoeffs :=
  rescaleCoefficientsByDegree id f r s hr hs

/-- Formula for a rescaled coefficient. -/
@[simp] theorem rescalePlaneCoefficients_apply (f : PlaneCoeffs)
    (r s : ℝ) (hr : r ∈ Set.Icc 0 1) (hs : s ∈ Set.Icc 0 1) (i j : ℕ) :
    rescalePlaneCoefficients f r s hr hs (i, j) = (r ^ i * s ^ j) * f (i, j) :=
  rfl

/-- A regular series becomes a small coefficient perturbation of a monomial when the
horizontal radius shrinks one order faster than the leading vertical monomial. -/
theorem norm_regular_rescale_sub_monomial_le (f : PlaneCoeffs) (d : ℕ)
    (hlow : ∀ j < d, f (0, j) = 0) (hc : f (0, d) ≠ 0)
    {s : ℝ} (hs : 0 < s) (hs₁ : s ≤ 1)
    (hr : s ^ (d + 1) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨pow_nonneg hs.le _, pow_le_one₀ hs.le hs₁⟩) :
    ‖(f (0, d) * s ^ d)⁻¹ • rescalePlaneCoefficients f
      (s ^ (d + 1)) s hr ⟨hs.le, hs₁⟩ - lp.single 1 (0, d) 1‖ ≤
      s / ‖f (0, d)‖ * ‖f‖ :=
  norm_regular_rescaleByDegree_sub_monomial_le id (by simp) f d hlow hc hs hs₁ hr

/-- Some sufficiently small anisotropic radii make the normalized regular germ a
strict perturbation of the distinguished monomial. -/
theorem exists_rescale_norm_sub_monomial_lt_one (f : PlaneCoeffs) (d : ℕ)
    (hlow : ∀ j < d, f (0, j) = 0) (hc : f (0, d) ≠ 0) :
    ∃ (s : ℝ) (hs : s ∈ Set.Ioo 0 1),
      ‖(f (0, d) * s ^ d)⁻¹ • rescalePlaneCoefficients f (s ^ (d + 1)) s
        ⟨pow_nonneg hs.1.le _, pow_le_one₀ hs.1.le hs.2.le⟩ ⟨hs.1.le, hs.2.le⟩ -
        lp.single 1 (0, d) 1‖ < 1 :=
  exists_rescaleByDegree_norm_sub_monomial_lt_one id (by simp) f d hlow hc

/-- A regular absolutely summable bivariate series admits Cauchy division on a smaller
anisotropic bidisc, with a unique quotient and a remainder of lower vertical degree. -/
theorem exists_rescaled_coefficient_division_of_regular (f g : PlaneCoeffs) (d : ℕ)
    (hlow : ∀ j < d, f (0, j) = 0) (hc : f (0, d) ≠ 0) :
    ∃ (s : ℝ) (hs : s ∈ Set.Ioo 0 1),
      let r := s ^ (d + 1)
      let hr : r ∈ Set.Icc 0 1 := ⟨pow_nonneg hs.1.le _, pow_le_one₀ hs.1.le hs.2.le⟩
      let f' := (f (0, d) * s ^ d)⁻¹ • rescalePlaneCoefficients f r s hr ⟨hs.1.le, hs.2.le⟩
      let g' := rescalePlaneCoefficients g r s hr ⟨hs.1.le, hs.2.le⟩
      ∃! qr : PlaneCoeffs × PlaneCoeffs,
        g' = coefficientConvolution f' qr.1 + qr.2 ∧ ∀ i n, d ≤ n → qr.2 (i, n) = 0 :=
  exists_rescaled_coefficient_division_byDegree_of_regular id (by simp) f g d hlow hc

end lp
