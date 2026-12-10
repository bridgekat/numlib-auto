/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.InnerProductSpace.PiL2
import Numlib.Analysis.Calculus.FDeriv.Semismooth.Norm

/-!
# Strong semismoothness of norms

**Proposition 7.4.8** of [facchinei2003finite] holds for the Euclidean
norm. The printed assertion for every exponent fails for $p=3/2$ at
the point $(1,0)$.
-/

open Asymptotics Filter Set Topology

namespace FacchineiPang.Chapter07

/-- The Euclidean case of **Proposition 7.4.8** of [facchinei2003finite]. -/
theorem proposition_7_4_8_euclidean {n : ℕ} (a : EuclideanSpace ℝ (Fin n)) :
    IsStronglySemismoothAt (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖) a :=
  isStronglySemismoothAt_norm a

/-- The $ell_{3/2}$ norm on the real plane. -/
noncomputable def lpThreeHalves (x : ℝ × ℝ) : ℝ :=
  (|x.1| ^ (3 / 2 : ℝ) + |x.2| ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ)

private theorem lpThreeHalves_bouligand_vertical (u : ℝ) :
    bouligandDerivative lpThreeHalves (1, 0) (0, u) = 0 := by
  have hi := (hasDerivAt_id (0 : ℝ)).mul_const u
  have hf : HasDerivAt (fun t : ℝ ↦ |t * u| ^ (3 / 2 : ℝ)) 0 0 := by
    have h0 : HasDerivAt (fun x : ℝ ↦ |x| ^ (3 / 2 : ℝ)) 0 0 := by
      simpa only [mul_zero] using hasDerivAt_abs_rpow (0 : ℝ) (by norm_num : (1 : ℝ) < 3 / 2)
    have h := h0.comp_of_eq 0 hi (by simp)
    convert h using 1
    · simp only [Function.comp_def, id_eq]
    · simp only [zero_mul]
  have hh := (hf.const_add 1).rpow_const (p := 2 / 3)
    (Or.inl (by simp [Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0)]))
  have hline : HasRightLineDerivAt lpThreeHalves 0 (1, 0) (0, u) := by
    have he : (fun t : ℝ ↦ lpThreeHalves ((1, 0) + t • (0, u))) =
        (fun t : ℝ ↦ (1 + |t * u| ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ)) := by
      funext t
      simp [lpThreeHalves, smul_eq_mul]
    rw [HasRightLineDerivAt, he]
    simpa only [zero_mul] using hh.hasDerivWithinAt (s := Ici 0)
  exact hline.bouligandDerivative_eq

/-- The exponent $p=3/2$ gives a counterexample to the all-exponent claim
in **Proposition 7.4.8** of [facchinei2003finite]. -/
theorem proposition_7_4_8_counterexample :
    ¬ IsStronglySemismoothAt lpThreeHalves (1, 0) := by
  intro h
  let a : ℝ × ℝ := (1, 0)
  let H (v : ℝ) := (1 + v) ^ (2 / 3 : ℝ)
  have hH : HasDerivAt H (2 / 3 : ℝ) 0 := by
    have hd := ((hasDerivAt_id (0 : ℝ)).const_add 1).rpow_const (p := 2 / 3)
      (Or.inl (by simp))
    simpa [H] using hd
  have hLow : ∀ᶠ v in 𝓝 (0 : ℝ), 0 ≤ v → v / 3 ≤ H v - 1 := by
    filter_upwards [hH.isLittleO.bound (by norm_num : 0 < (1 / 3 : ℝ))] with v hv hnonneg
    have hb : |H v - 1 - v * (2 / 3)| ≤ (1 / 3) * v := by
      simpa only [H, add_zero, Real.one_rpow, sub_zero, smul_eq_mul, Real.norm_eq_abs,
        abs_of_nonneg hnonneg] using hv
    have hr := (abs_le.mp hb).1
    linarith only [hr]
  obtain ⟨C, hC, hB⟩ := h.2
  have hQ := eventually_norm_radialFunctionError_le (k := 1) hC h.1 hB
  let y (s : ℝ) : ℝ × ℝ := (1, s ^ 2)
  have hy : Tendsto y (𝓝 0) (𝓝 a) := by
    have hc : Continuous y := continuous_const.prodMk (continuous_id.pow 2)
    simpa only [a, y, zero_pow (by decide : (2 : ℕ) ≠ 0)] using hc.continuousAt (x := 0) |>.tendsto
  have hv : Tendsto (fun s : ℝ ↦ s ^ 3) (𝓝 0) (𝓝 0) := by
    have hc : Continuous (fun s : ℝ ↦ s ^ 3) := continuous_id.pow 3
    simpa only [zero_pow (by decide : (3 : ℕ) ≠ 0)] using hc.continuousAt (x := (0 : ℝ)) |>.tendsto
  have hCsmall : ∀ᶠ s : ℝ in 𝓝 0, C * s < 1 / 3 := by
    have hc : Continuous (fun s : ℝ ↦ C * s) := continuous_const.mul continuous_id
    exact hc.continuousAt.eventually_lt continuousAt_const (by norm_num)
  have ht : ∀ᶠ s : ℝ in 𝓝[>] 0,
      s ∈ Ioi 0 ∧ ‖radialFunctionError lpThreeHalves a (y s)‖ ≤ C * ‖y s - a‖ ^ 2 ∧
      (0 ≤ s ^ 3 → s ^ 3 / 3 ≤ H (s ^ 3) - 1) ∧ C * s < 1 / 3 := by
    filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0),
      (hy.eventually hQ).filter_mono nhdsWithin_le_nhds,
      (hv.eventually hLow).filter_mono nhdsWithin_le_nhds,
      hCsmall.filter_mono nhdsWithin_le_nhds] with s hs hq hlow hsmall
    exact ⟨hs, hq, hlow, hsmall⟩
  obtain ⟨s, hs, hq, hlow, hcs⟩ := ht.exists
  have hs' : 0 < s := hs
  have hd : y s - a = (0, s ^ 2) := by simp [y, a]
  have hpow : |s ^ 2| ^ (3 / 2 : ℝ) = s ^ 3 := by
    rw [abs_of_nonneg (sq_nonneg _), ← Real.rpow_natCast, ← Real.rpow_mul hs'.le]
    norm_num [Real.rpow_natCast]
  have hval : lpThreeHalves (y s) = H (s ^ 3) := by
    simp only [lpThreeHalves, y, abs_one, Real.one_rpow, hpow, H]
  have hval0 : lpThreeHalves a = 1 := by
    norm_num [lpThreeHalves, a, Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0)]
  have hn : ‖y s - a‖ = s ^ 2 := by
    rw [hd, Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg _), Real.norm_eq_abs,
      abs_of_nonneg (sq_nonneg _)]
  rw [hn, radialFunctionError, hd, hval0, hval, lpThreeHalves_bouligand_vertical, sub_zero,
    Real.norm_eq_abs] at hq
  have hbound := (hlow (by positivity)).trans ((le_abs_self _).trans hq)
  have hp : 0 < s ^ 3 := by positivity
  have hbound' : (1 / 3 : ℝ) * s ^ 3 ≤ (C * s) * s ^ 3 := by
    convert hbound using 1 <;> ring
  exact hcs.not_ge ((mul_le_mul_iff_left₀ hp).mp hbound')

end FacchineiPang.Chapter07
