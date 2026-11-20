/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter07.VerticalJacobiFiniteMaximum

/-! # The fine-mesh vertical line Jacobi bound -/

open Asymptotics Filter
open scoped Asymptotics ENNReal Topology

namespace ElmanSilvesterWathen.Chapter07

private theorem cosine_sub_one_div_sq_tends {h : ℕ → ℝ} (hh : Tendsto h atTop (𝓝 0))
    (hpos : ∀ n, 0 < h n) :
    Tendsto (fun n => (Real.cos (Real.pi * h n) - 1) / (h n) ^ 2)
      atTop (𝓝 (-(Real.pi ^ 2 / 2))) := by
  let t (n : ℕ) := (Real.pi / 2) * h n
  have ht : Tendsto t atTop (𝓝[≠] (0 : ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨by simpa [t] using hh.const_mul (Real.pi / 2),
      .of_forall fun n => ne_of_gt (mul_pos (by positivity) (hpos n))⟩
  have hs := Real.tendsto_sin_div_nhdsNE_zero.comp ht
  have hlim := (hs.pow 2).const_mul (-(Real.pi ^ 2 / 2))
  simp only [one_pow, mul_one] at hlim
  refine hlim.congr fun n => ?_
  have ht' : t n ≠ 0 := ne_of_gt (mul_pos (by positivity) (hpos n))
  have he : Real.pi * h n = 2 * t n := by dsimp only [t]; ring
  rw [he, show Real.cos (2 * t n) = 1 - 2 * Real.sin (t n) ^ 2 by
    rw [Real.cos_two_mul']
    linarith only [Real.sin_sq_add_cos_sq (t n)]]
  change -(Real.pi ^ 2 / 2) * (Real.sin (t n) / t n) ^ 2 =
    (1 - 2 * Real.sin (t n) ^ 2 - 1) / (h n) ^ 2
  rw [div_pow]
  field_simp [ht', (hpos n).ne', Real.pi_ne_zero]
  dsimp [t]
  ring

/-- Equation (7.22) for the assembled vertical Galerkin line splitting.
For each fixed positive diffusion the remainder is little-o of the
squared mesh spacing (h^2), where (h=1/(n+1)). -/
theorem verticalJacobi_asymptoticUpper {ε : ℝ} (hε : 0 < ε) :
    let h (n : ℕ) := (n + 1 : ℝ)⁻¹
    ∃ r : ℕ → ℝ, r =o[atTop] (fun n => (h n) ^ 2) ∧
      ∀ᶠ n : ℕ in atTop,
        spectralRadius ℂ ((verticalQ1JacobiD n)⁻¹ * verticalQ1JacobiR n (h n / (2 * ε))) ≤
          ENNReal.ofReal
            (Real.sqrt (1 - (2 * Real.pi ^ 2 + (1 / (2 * ε)) ^ 2) * (h n) ^ 2) + r n) := by
  intro h
  let α : ℝ := 1 / (2 * ε)
  let p (n : ℕ) := h n / (2 * ε)
  let c (n : ℕ) := Real.cos (Real.pi / (n + 1 : ℝ))
  let N (n : ℕ) := verticalJacobiRadicand (p n) (c n) / (4 - c n) ^ 2
  let F (n : ℕ) := verticalJacobiRadicand (p n) (c n) * c n ^ 2 / (4 - c n) ^ 2
  let G (n : ℕ) := 1 - (2 * Real.pi ^ 2 + α ^ 2) * (h n) ^ 2
  let r (n : ℕ) := Real.sqrt (F n) - Real.sqrt (G n)
  have hpos (n : ℕ) : 0 < h n := by dsimp [h]; positivity
  have hh : Tendsto h atTop (𝓝 0) := by
    have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)
    have hlim : Tendsto (fun n : ℕ => (↑(n + 1) : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp ht
    simpa only [h, Nat.cast_add, Nat.cast_one] using hlim
  have hp : Tendsto p atTop (𝓝 0) := by simpa [p] using hh.div_const (2 * ε)
  have hcos' (n : ℕ) : c n = Real.cos (Real.pi * h n) := by simp [c, h, div_eq_mul_inv]
  have hc : Tendsto c atTop (𝓝 1) := by
    have ht : Tendsto (fun n => Real.pi * h n) atTop (𝓝 0) := by
      simpa only [mul_zero] using hh.const_mul Real.pi
    have hlim : Tendsto (fun n => Real.cos (Real.pi * h n)) atTop (𝓝 (Real.cos 0)) :=
      Real.continuous_cos.continuousAt.tendsto.comp ht
    simpa only [← hcos', Real.cos_zero] using hlim
  have hden : Tendsto (fun n => (4 - c n) ^ 2) atTop (𝓝 9) := by
    convert ((tendsto_const_nhds (x := (4 : ℝ))).sub hc).pow 2 using 1 <;> norm_num
  have hr : Tendsto (fun n => verticalJacobiRadicand (p n) (c n)) atTop (𝓝 9) := by
    unfold verticalJacobiRadicand
    have H := ((tendsto_const_nhds (x := (1 : ℝ))).sub ((hp.pow 2).const_mul 4)).add
      ((((tendsto_const_nhds (x := (1 : ℝ))).sub (hp.pow 2)).const_mul 4).mul hc)
    convert H.add (((tendsto_const_nhds (x := (4 : ℝ))).sub (hp.pow 2)).mul (hc.pow 2))
      using 1 <;> norm_num
  have hN : Tendsto N atTop (𝓝 1) := by
    convert hr.div hden (by norm_num : (9 : ℝ) ≠ 0) using 1 <;> norm_num
  have hF : Tendsto F atTop (𝓝 1) := by
    convert (hr.mul (hc.pow 2)).div hden (by norm_num : (9 : ℝ) ≠ 0) using 1 <;> norm_num
  have hG : Tendsto G atTop (𝓝 1) := by
    simpa [G] using (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((hh.pow 2).const_mul (2 * Real.pi ^ 2 + α ^ 2))
  refine ⟨r, ?_, ?_⟩
  · let A (n : ℕ) := 4 * (c n + 2) * (c n ^ 2 + 2) / (4 - c n) ^ 2
    let B (n : ℕ) := c n ^ 2 * (2 + c n) ^ 2 / (4 - c n) ^ 2
    have hA : Tendsto A atTop (𝓝 4) := by
      convert (((hc.add_const 2).const_mul 4).mul ((hc.pow 2).add_const 2)).div hden
        (by norm_num : (9 : ℝ) ≠ 0) using 1 <;> norm_num
    have hB : Tendsto B atTop (𝓝 1) := by
      convert ((hc.pow 2).mul ((hc.const_add 2).pow 2)).div hden
        (by norm_num : (9 : ℝ) ≠ 0) using 1 <;> norm_num
    have hcos := cosine_sub_one_div_sq_tends hh hpos
    have hexp :
        Tendsto (fun n => A n * ((Real.cos (Real.pi * h n) - 1) / (h n) ^ 2) -
          α ^ 2 * B n + (2 * Real.pi ^ 2 + α ^ 2)) atTop (𝓝 0) := by
      have hL := (((hA.mul hcos).sub (hB.const_mul (α ^ 2))).add_const
        (2 * Real.pi ^ 2 + α ^ 2))
      convert hL using 1
      congr 1
      ring
    have hQ : Tendsto (fun n => (F n - G n) / (h n) ^ 2) atTop (𝓝 0) := by
      refine hexp.congr fun n => ?_
      rw [← hcos']
      have hdc : 4 - c n ≠ 0 := by
        have hc₁ : c n ≤ 1 := Real.cos_le_one _
        linarith
      dsimp only [A, B, F, G, p, α, verticalJacobiRadicand]
      field_simp [(hpos n).ne', hε.ne', hdc]
      ring
    have hs : Tendsto (fun n => Real.sqrt (F n) + Real.sqrt (G n)) atTop (𝓝 2) := by
      convert ((Real.continuous_sqrt.continuousAt.tendsto.comp hF).add
        (Real.continuous_sqrt.continuousAt.tendsto.comp hG)) using 1 <;> norm_num
    apply (isLittleO_iff_tendsto (fun n hn => ((pow_ne_zero 2 (hpos n).ne') hn).elim)).mpr
    have hlim : Tendsto (fun n => ((F n - G n) / (h n) ^ 2) /
        (Real.sqrt (F n) + Real.sqrt (G n))) atTop (𝓝 0) := by
      have ht := hQ.div hs (two_ne_zero (α := ℝ))
      rw [zero_div] at ht
      exact ht
    refine hlim.congr' ?_
    filter_upwards [hF.eventually_const_lt zero_lt_one, hG.eventually_const_lt zero_lt_one]
      with n hn hm
    have hsum : 0 < Real.sqrt (F n) + Real.sqrt (G n) := by positivity
    have rid : r n * (Real.sqrt (F n) + Real.sqrt (G n)) = F n - G n := by
      calc
        _ = Real.sqrt (F n) ^ 2 - Real.sqrt (G n) ^ 2 := by dsimp only [r]; ring
        _ = _ := by rw [Real.sq_sqrt hn.le, Real.sq_sqrt hm.le]
    rw [← rid]
    field_simp [hsum.ne', (hpos n).ne']
  · filter_upwards [hp.eventually_lt_const zero_lt_one,
      hN.eventually_const_lt (by norm_num : (1 : ℝ) / 5 < 1)] with n hpn hNn
    have hp₀ : 0 ≤ p n := div_nonneg (hpos n).le (by positivity)
    have hbound := verticalQ1Jacobi_spectralRadius_le_first hp₀ hpn.le hNn.le
    change spectralRadius ℂ ((verticalQ1JacobiD n)⁻¹ * verticalQ1JacobiR n (p n)) ≤
      ENNReal.ofReal (Real.sqrt (G n) + r n)
    have he : Real.sqrt (G n) + r n = Real.sqrt (F n) := by dsimp only [r]; ring
    rw [he]
    exact hbound

end ElmanSilvesterWathen.Chapter07
