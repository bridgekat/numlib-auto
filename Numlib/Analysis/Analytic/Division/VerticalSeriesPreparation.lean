/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Analytic.Division.VerticalEvaluation

/-!
# Analytic preparation of summable vertical series
-/

open Filter Metric Set
open scoped BigOperators Topology

namespace lp

variable {ι : Type*} [Fintype ι]
private abbrev Coordinates (ι : Type*) := (ι → ℝ) × ℝ
private abbrev Coeffs (ι : Type*) := lp (fun _ : (ι →₀ ℕ) × ℕ ↦ ℝ) 1

private theorem eventually_unit_bidisc :
    ∀ᶠ z : Coordinates ι in 𝓝 (0, 0), ‖z.1‖ ≤ 1 ∧ ‖z.2‖ ≤ 1 :=
  (show ∀ᶠ z : Coordinates ι in 𝓝 (0, 0), z ∈ ball 0 1 from ball_mem_nhds _ zero_lt_one).mono
    fun z hz ↦ ⟨((norm_fst_le z).trans_lt (mem_ball_zero_iff.mp hz)).le,
      ((norm_snd_le z).trans_lt (mem_ball_zero_iff.mp hz)).le⟩

omit [Fintype ι] in
private theorem horizontal_zero_of_sum_eq_zero {a b : ι →₀ ℕ} (h : a + b = 0) :
    a = 0 ∧ b = 0 := by
  have hz (i : ι) : a i + b i = 0 := congrArg (fun m : ι →₀ ℕ ↦ m i) h
  constructor <;> ext i <;> have hi := hz i <;> simp <;> omega

omit [Fintype ι] in
private theorem convolution_vertical_lt_order [DecidableEq ι] (f g : Coeffs ι) {d n : ℕ}
    (hf : ∀ j < d, f (0, j) = 0) (hn : n < d) :
    coefficientConvolution f g (0, n) = 0 := by
  rw [coefficientConvolution_apply]
  apply Finset.sum_eq_zero
  intro p hp
  have he := Finset.mem_antidiagonal.mp hp
  have h₁ : p.1.1 + p.2.1 = (0 : ι →₀ ℕ) := congrArg Prod.fst he
  have h₂ : p.1.2 + p.2.2 = n := congrArg Prod.snd he
  have hprod : p.1 = (0, p.1.2) := Prod.ext (horizontal_zero_of_sum_eq_zero h₁).1 rfl
  rw [hprod, hf p.1.2 (by omega), zero_mul]

omit [Fintype ι] in
private theorem convolution_vertical_eq_order [DecidableEq ι] (f g : Coeffs ι) (d : ℕ)
    (hf : ∀ j < d, f (0, j) = 0) :
    coefficientConvolution f g (0, d) = f (0, d) * g (0, 0) := by
  rw [coefficientConvolution_apply]
  have hmem : ((0, d), (0, 0)) ∈ Finset.antidiagonal ((0 : ι →₀ ℕ), d) := by
    simp [Finset.mem_antidiagonal]
  apply Finset.sum_eq_single_of_mem ((0, d), (0, 0)) hmem
  intro p hp hne
  have he := Finset.mem_antidiagonal.mp hp
  have h₁ : p.1.1 + p.2.1 = (0 : ι →₀ ℕ) := congrArg Prod.fst he
  have h₂ : p.1.2 + p.2.2 = d := congrArg Prod.snd he
  have hlt : p.1.2 < d := by
    by_contra! h
    apply hne
    obtain ⟨ha, hb⟩ := horizontal_zero_of_sum_eq_zero h₁
    have hc : p.1.2 = d := by omega
    have hd : p.2.2 = 0 := by omega
    exact Prod.ext (Prod.ext ha hc) (Prod.ext hb hd)
  have hprod : p.1 = (0, p.1.2) := Prod.ext (horizontal_zero_of_sum_eq_zero h₁).1 rfl
  rw [hprod, hf p.1.2 hlt, zero_mul]

/-- A regular absolutely convergent series with a vertical variable is the product of an
analytic unit and a distinguished monic polynomial. The lower coefficient germs of the
polynomial vanish at the origin. -/
theorem exists_analytic_preparation_evaluateVerticalCoefficients (f : Coeffs ι) (d : ℕ)
    (hlow : ∀ j < d, f (0, j) = 0) (hc : f (0, d) ≠ 0) :
    ∃ (u : Coordinates ι → ℝ) (a : ℕ → (ι → ℝ) → ℝ), AnalyticAt ℝ u (0, 0) ∧
      u (0, 0) = f (0, d) ∧ (∀ j, AnalyticAt ℝ (a j) 0) ∧ (∀ j < d, a j 0 = 0) ∧
      ∀ᶠ z in 𝓝 ((0, 0) : Coordinates ι), evaluateVerticalCoefficients f z =
        u z * (z.2 ^ d + ∑ j ∈ Finset.range d, a j z.1 * z.2 ^ j) := by
  classical
  obtain ⟨s, hs, hsmall⟩ := exists_rescaleByDegree_norm_sub_monomial_lt_one Finsupp.degree
    Finsupp.degree_eq_zero_iff f d hlow hc
  have hs₀ : 0 < s := hs.1
  have hsClosed : s ∈ Icc (0 : ℝ) 1 := ⟨hs₀.le, hs.2.le⟩
  let r := s ^ (d + 1)
  have hr₀ : 0 < r := pow_pos hs.1 _
  have hr : r ∈ Icc 0 1 := ⟨hr₀.le, pow_le_one₀ hs.1.le hs.2.le⟩
  let c := f (0, d) * s ^ d
  have hc' : c ≠ 0 := mul_ne_zero hc (pow_ne_zero _ hs.1.ne')
  let f' := c⁻¹ • rescaleCoefficientsByDegree Finsupp.degree f r s hr hsClosed
  let m : (Coeffs ι) := lp.single 1 (0, d) 1
  change ‖f' - m‖ < 1 at hsmall
  obtain ⟨⟨Q, R⟩, ⟨hEq, hR⟩, _⟩ :=
    existsUnique_coefficient_division_of_norm_sub_monomial_lt_one_indexed d f' m hsmall
  change m = coefficientConvolution f' Q + R at hEq
  have hF j : f' (0, j) = c⁻¹ * (s ^ j * f (0, j)) := by
    change c⁻¹ * ((r ^ 0 * s ^ j) * f (0, j)) = _
    rw [pow_zero, one_mul]
  have hf₀ (j : ℕ) (hj : j < d) : f' (0, j) = 0 := by
    simp [hF, hlow j hj]
  have hfd : f' (0, d) = 1 := by
    rw [hF, mul_comm (s ^ d)]
    exact inv_mul_cancel₀ hc'
  have hQ₀ : Q (0, 0) = 1 := by
    have he := congrArg (fun F : (Coeffs ι) ↦ F (0, d)) hEq
    change m (0, d) = coefficientConvolution f' Q (0, d) + R (0, d) at he
    rw [convolution_vertical_eq_order f' Q d hf₀, hfd, hR 0 d le_rfl, add_zero, one_mul] at he
    simpa [m, eq_comm] using he
  have hR₀ (j : ℕ) (hj : j < d) : R (0, j) = 0 := by
    have he := congrArg (fun F : (Coeffs ι) ↦ F (0, j)) hEq
    change m (0, j) = coefficientConvolution f' Q (0, j) + R (0, j) at he
    have hn : ((0, j) : (ι →₀ ℕ) × ℕ) ≠ (0, d) := fun h ↦ hj.ne (Prod.mk.inj h).2
    rw [convolution_vertical_lt_order f' Q hf₀ hj, zero_add] at he
    simpa [m, hn, eq_comm] using he
  let Φ (z : Coordinates ι) := (r⁻¹ • z.1, z.2 / s)
  have hΦ₁ : AnalyticAt ℝ (fun z : Coordinates ι ↦ r⁻¹ • z.1) (0, 0) :=
    (r⁻¹ • ContinuousLinearMap.fst ℝ (ι → ℝ) ℝ).analyticAt _
  have hΦ : AnalyticAt ℝ Φ (0, 0) :=
    hΦ₁.prod (analyticAt_snd.div analyticAt_const hs.1.ne')
  have hΦ₀ : Φ (0, 0) = (0, 0) := by simp [Φ]
  have hΦT : Tendsto Φ (𝓝 ((0, 0) : Coordinates ι)) (𝓝 (0, 0)) := by
    simpa only [hΦ₀] using hΦ.continuousAt.tendsto
  let q (z : Coordinates ι) := evaluateVerticalCoefficients Q (Φ z)
  have hq : AnalyticAt ℝ q (0, 0) :=
    (analyticAt_evaluateVerticalCoefficients Q).fun_comp_of_eq hΦ hΦ₀
  have hq₀ : q (0, 0) = 1 := by
    change evaluateVerticalCoefficients Q (Φ (0, 0)) = 1
    rw [hΦ₀]
    change evaluateVerticalCoefficients Q (0 : Coordinates ι) = 1
    rw [evaluateVerticalCoefficients_at_zero, hQ₀]
  let u (z : Coordinates ι) := f (0, d) / q z
  let a (j : ℕ) (x : ι → ℝ) :=
    -(s ^ d * s⁻¹ ^ j) * ∑' i, multiindexMonomial (r⁻¹ • x) i * R (i, j)
  have hu : AnalyticAt ℝ u (0, 0) := analyticAt_const.fun_div hq (by rw [hq₀]; norm_num)
  have hu₀ : u (0, 0) = f (0, d) := by simp [u, hq₀]
  have ha (j : ℕ) : AnalyticAt ℝ (a j) 0 := by
    have h : AnalyticAt ℝ (fun x : ι → ℝ ↦ r⁻¹ • x) 0 :=
      (r⁻¹ • ContinuousLinearMap.id ℝ (ι → ℝ)).analyticAt _
    exact analyticAt_const.mul ((analyticAt_verticalColumn R j).fun_comp_of_eq h (smul_zero _))
  have ha₀ (j : ℕ) (hj : j < d) : a j 0 = 0 := by
    simp only [a, smul_zero, verticalColumn_at_zero, hR₀ j hj, mul_zero]
  have hqN : ∀ᶠ z in 𝓝 ((0, 0) : Coordinates ι), q z ≠ 0 :=
    hq.continuousAt.eventually_mem (isClosed_singleton.isOpen_compl.mem_nhds (by simp [hq₀]))
  refine ⟨u, a, hu, hu₀, ha, ha₀, ?_⟩
  filter_upwards [hΦT.eventually eventually_unit_bidisc, hqN] with z hz hqz
  have hscale : (r • (Φ z).1, s * (Φ z).2) = z := by
    refine Prod.ext ?_ ?_
    · change r • (r⁻¹ • z.1) = z.1
      rw [smul_smul, mul_inv_cancel₀ hr₀.ne', one_smul]
    · change s * (z.2 / s) = z.2
      field_simp [hs₀.ne']
  have hfEval : evaluateVerticalCoefficients f' (Φ z) =
      c⁻¹ * evaluateVerticalCoefficients f z := by
    exact (evaluateVerticalCoefficients_smul _ _ _).trans
      (congrArg (fun t : ℝ ↦ _ * t)
        ((evaluateVerticalCoefficients_rescale f r s hr hsClosed (Φ z)).trans
          (congrArg (evaluateVerticalCoefficients f) hscale)))
  have he := congrArg (fun F : (Coeffs ι) ↦ evaluateVerticalCoefficients F (Φ z)) hEq
  rw [show m = lp.single 1 (0, d) 1 from rfl,
    evaluateVerticalCoefficients_single_degree, evaluateVerticalCoefficients_add _ _ hz.1 hz.2,
    evaluateVerticalCoefficients_convolution _ _ hz.1 hz.2, hfEval] at he
  change (z.2 / s) ^ d = c⁻¹ * evaluateVerticalCoefficients f z * q z +
    evaluateVerticalCoefficients R (Φ z) at he
  have hREval : (∑ j ∈ Finset.range d, a j z.1 * z.2 ^ j) =
      -(s ^ d) * evaluateVerticalCoefficients R (Φ z) := by
    rw [evaluateVerticalCoefficients_remainder R d hR hz.1 hz.2, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    dsimp [Φ, a]
    rw [div_eq_mul_inv z.2, mul_pow]
    ring
  rw [hREval]
  have hpow : z.2 ^ d = s ^ d * (z.2 / s) ^ d := by
    rw [div_pow]
    field_simp [pow_ne_zero d hs₀.ne']
  rw [hpow, he]
  have hcancel : s ^ d * (c⁻¹ * evaluateVerticalCoefficients f z * q z +
      evaluateVerticalCoefficients R (Φ z)) + -(s ^ d) * evaluateVerticalCoefficients R (Φ z) =
      (s ^ d * c⁻¹) * evaluateVerticalCoefficients f z * q z := by ring
  have hconstant : s ^ d * c⁻¹ = (f (0, d))⁻¹ := by
    dsimp [c]
    field_simp [hc, pow_ne_zero d hs₀.ne']
  rw [hcancel, hconstant]
  dsimp [u]
  field_simp [hc, hqz]

end lp
