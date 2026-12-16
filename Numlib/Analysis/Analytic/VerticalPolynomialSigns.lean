/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.Polynomial.Taylor
import Numlib.Analysis.Analytic.CenteredPolynomials

/-!
# Polynomial signs on one side of a vertical boundary
-/

open Filter Set Topology Polynomial
open scoped BigOperators Polynomial

namespace RealAnalyticGeometry

variable {E : Type*}

/-- The coefficient in the oriented vertical displacement from a point in an analytic
monic polynomial family. -/
noncomputable def verticalTaylorCoefficient (d : ℕ) (a : ℕ → E → ℝ) (σ ε : ℝ)
    (j : ℕ) (z : E × ℝ) : ℝ :=
  σ * (ε ^ j * (Polynomial.taylor z.2 (monicWithLowerCoefficients d (a · z.1))).coeff j)

private theorem verticalTaylorCoefficient_eq (d : ℕ) (a : ℕ → E → ℝ) (σ ε : ℝ)
    (j : ℕ) (z : E × ℝ) :
    verticalTaylorCoefficient d a σ ε j z =
      σ * (ε ^ j * (z.2 ^ (d - j) * (d.choose j : ℝ) +
        ∑ i ∈ Finset.range d, a i z.1 * (z.2 ^ (i - j) * (i.choose j : ℝ)))) := by
  simp only [verticalTaylorCoefficient, monicWithLowerCoefficients, taylor_apply,
    add_comp, pow_comp, X_comp, sum_comp, ← C_mul_X_pow_eq_monomial, mul_comp, C_comp,
    coeff_add, finsetSum_coeff, coeff_C_mul, coeff_X_add_C_pow]

/-- Oriented vertical Taylor coefficients of a locally analytic polynomial family
are analytic in the point at which the vertical translation is taken. -/
theorem verticalTaylorCoefficient_analyticAt [NormedAddCommGroup E] [NormedSpace ℝ E]
    (d : ℕ) (a : ℕ → E → ℝ) (σ ε : ℝ)
    (j : ℕ) {z : E × ℝ} (ha : ∀ i < d, AnalyticAt ℝ (a i) z.1) :
    AnalyticAt ℝ (verticalTaylorCoefficient d a σ ε j) z := by
  have hfun : verticalTaylorCoefficient d a σ ε j = fun z : E × ℝ =>
      σ * (ε ^ j * (z.2 ^ (d - j) * (d.choose j : ℝ) +
        ∑ i ∈ Finset.range d, a i z.1 * (z.2 ^ (i - j) * (i.choose j : ℝ)))) :=
    funext (verticalTaylorCoefficient_eq d a σ ε j)
  rw [hfun]
  have h1 : AnalyticAt ℝ (fun z : E × ℝ => z.2 ^ (d - j) * (d.choose j : ℝ)) z :=
    (analyticAt_snd.pow (d - j)).mul analyticAt_const
  have h2 : AnalyticAt ℝ (fun z : E × ℝ =>
      ∑ i ∈ Finset.range d, a i z.1 * (z.2 ^ (i - j) * (i.choose j : ℝ))) z := by
    refine Finset.analyticAt_fun_sum _ (fun i hi ↦ ?_)
    exact ((ha i (Finset.mem_range.mp hi)).fun_comp_of_eq analyticAt_fst rfl).mul
      ((analyticAt_snd.pow (i - j)).mul analyticAt_const)
  exact analyticAt_const.mul (analyticAt_const.mul (h1.fun_add h2))

/-- Evaluation after an oriented vertical displacement equals the finite sum of the
oriented Taylor coefficients times powers of the displacement. -/
theorem eval_monicWithLowerCoefficients_vertical_shift (d : ℕ) (a : ℕ → E → ℝ)
    (σ ε : ℝ) (z : E × ℝ) (s : ℝ) :
    σ * (monicWithLowerCoefficients d (a · z.1)).eval (z.2 + ε * s) =
      ∑ j ∈ Finset.range (d + 1), verticalTaylorCoefficient d a σ ε j z * s ^ j := by
  let p := monicWithLowerCoefficients d (a · z.1)
  let q := Polynomial.taylor z.2 p
  have hdeg : q.natDegree < d + 1 := by
    rw [show q.natDegree = p.natDegree from Polynomial.natDegree_taylor p z.2,
      natDegree_monicWithLowerCoefficients]
    exact Nat.lt_succ_self _
  have he : q.eval (ε * s) = p.eval (z.2 + ε * s) := by
    simp [q, taylor_apply, eval_comp, add_comm]
  change σ * p.eval (z.2 + ε * s) = _
  rw [← he, eval_eq_sum_range' hdeg, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  change σ * (q.coeff j * (ε * s) ^ j) = (σ * (ε ^ j * q.coeff j)) * s ^ j
  rw [mul_pow]
  ring

/-- If all finitely many strict inequalities hold at the end of a vertical segment
and at least one fails at its start, then the segment has a boundary point with a
vanishing inequality and an inward vertical side on which all inequalities are strict. -/
theorem exists_sided_boundary_on_vertical_segment {ι : Type*}
    (I : Finset ι) (g : ι → ℝ → ℝ) (hg : ∀ i ∈ I, Continuous (g i))
    {y : ℝ} (hy : ∀ i ∈ I, 0 < g i y) (hbad : ¬ ∀ i ∈ I, 0 < g i 0) :
    ∃ (t ε : ℝ), t ∈ Icc (0 : ℝ) 1 ∧ (ε = 1 ∨ ε = -1) ∧
      (∃ i ∈ I, g i (t * y) = 0) ∧
      ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ i ∈ I, 0 < g i (t * y + ε * s) := by
  let A : Set ℝ := ⋂ i ∈ I, (fun s : ℝ ↦ g i (s * y)) ⁻¹' Ioi (0 : ℝ)
  let B := Icc (0 : ℝ) 1 ∩ Aᶜ
  have hA : IsOpen A :=
    isOpen_biInter_finset fun i hi ↦
      isOpen_Ioi.preimage ((hg i hi).comp (continuous_id.mul continuous_const))
  have hB : IsCompact B := isCompact_Icc.inter_right hA.isClosed_compl
  have h0 : (0 : ℝ) ∈ B := by
    change (0 : ℝ) ∈ Icc 0 1 ∧ 0 ∉ A
    refine ⟨⟨le_rfl, zero_le_one⟩, ?_⟩
    simpa only [A, mem_iInter, mem_preimage, mem_Ioi, zero_mul] using hbad
  have h1 : (1 : ℝ) ∈ A := by
    simpa only [A, mem_iInter, mem_preimage, mem_Ioi, one_mul] using hy
  obtain ⟨t, ht, htmax⟩ := hB.exists_isGreatest ⟨0, h0⟩
  have ht1 : t < 1 := lt_of_le_of_ne ht.1.2 (fun ht1 ↦ ht.2 (ht1.symm ▸ h1))
  have hy0 : y ≠ 0 := fun hy0 ↦ hbad (hy0 ▸ hy)
  let ε : ℝ := if 0 < y then 1 else -1
  have hε : ε = 1 ∨ ε = -1 := by
    dsimp [ε]
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hyε : y = ε * |y| := by
    rcases lt_or_gt_of_ne hy0 with hn | hp
    · simp [ε, hn.not_gt, abs_of_neg hn]
    · simp [ε, hp, abs_of_pos hp]
  have hyabs : 0 < |y| := abs_pos.mpr hy0
  have hδ : 0 < (1 - t) * |y| := mul_pos (sub_pos.mpr ht1) hyabs
  have hn : ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ i ∈ I, 0 < g i (t * y + ε * s) := by
    have hnhds : ∀ᶠ s : ℝ in 𝓝[>] 0, s ∈ Ioc 0 ((1 - t) * |y|) :=
      Ioc_mem_nhdsGT hδ
    filter_upwards [hnhds] with s hs
    let r := t + s / |y|
    have hrt : t < r := lt_add_of_pos_right _ (div_pos hs.1 hyabs)
    have hr1 : r ≤ 1 := by
      have h := (div_le_iff₀ hyabs).mpr hs.2
      dsimp [r]
      linarith
    have hmem : r ∈ A := by
      by_contra hbad
      exact hrt.not_ge (htmax (show r ∈ B from ⟨⟨ht.1.1.trans hrt.le, hr1⟩, hbad⟩))
    have he : r * y = t * y + ε * s := by
      change (t + s / |y|) * y = t * y + ε * s
      rw [add_mul, congrArg (fun z : ℝ ↦ (s / |y|) * z) hyε]
      field_simp
    rw [← he]
    simpa only [A, mem_iInter, mem_preimage, mem_Ioi] using hmem
  have hfail : ∃ i ∈ I, g i (t * y) ≤ 0 := by
    have hno : t ∉ A := ht.2
    simp only [A, mem_iInter, mem_preimage, mem_Ioi] at hno
    push Not at hno
    exact hno
  obtain ⟨i, hi, hin⟩ := hfail
  have hnonneg : 0 ≤ g i (t * y) := by
    have hcont : Continuous (fun s : ℝ ↦ g i (t * y + ε * s)) :=
      (hg i hi).comp (continuous_const.add (continuous_const.mul continuous_id))
    have htend : Tendsto (fun s : ℝ ↦ g i (t * y + ε * s)) (𝓝[>] 0) (𝓝 (g i (t * y))) := by
      simpa only [mul_zero, add_zero] using
        (hcont.continuousAt (x := (0 : ℝ))).continuousWithinAt.tendsto (s := Ioi (0 : ℝ))
    exact isClosed_Ici.mem_of_tendsto htend (hn.mono fun _ hs ↦ (hs i hi).le)
  exact ⟨t, ε, ht.1, hε, ⟨i, hi, hin.antisymm hnonneg⟩, hn⟩

end RealAnalyticGeometry
