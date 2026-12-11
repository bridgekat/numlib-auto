/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Equation.RadialStability
import Numlib.Analysis.Variational.Inequality.Complementarity.MinSelection
import NumlibSurface.Texts.FacchineiPang.Chapter05.Section02.Regularity

/-!
# A stable but not strongly stable complementarity equation
-/

open Complementarity Filter Metric Set Topology

namespace FacchineiPang.Chapter05

local notation "E" => EuclideanSpace ℝ (Fin 2)

private def onesField (x : E) : E := WithLp.toLp 2 (fun _ : Fin 2 => x 0 + x 1)

private theorem inner_min_onesField (x : E) :
    (1 / 2 : ℝ) * ‖x‖ ^ 2 ≤ inner ℝ (minResidual id onesField x) x := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, PiLp.inner_apply, Fin.sum_univ_two]
  simp only [minResidual_apply, id_eq, RCLike.inner_apply, starRingEnd_apply, star_trivial]
  change (1 / 2 : ℝ) * (x 0 ^ 2 + x 1 ^ 2) ≤
    x 0 * min (x 0) (x 0 + x 1) + x 1 * min (x 1) (x 0 + x 1)
  rcases le_total 0 (x 0) with h₀ | h₀ <;> rcases le_total 0 (x 1) with h₁ | h₁
  · rw [min_eq_left (by linarith only [h₁]), min_eq_left (by linarith only [h₀])]
    nlinarith only [sq_nonneg (x 0), sq_nonneg (x 1)]
  · rw [min_eq_right (by linarith only [h₁]), min_eq_left (by linarith only [h₀])]
    nlinarith only [sq_nonneg (x 0 + x 1)]
  · rw [min_eq_left (by linarith only [h₁]), min_eq_right (by linarith only [h₀])]
    nlinarith only [sq_nonneg (x 0 + x 1)]
  · rw [min_eq_right (by linarith only [h₁]), min_eq_right (by linarith only [h₀])]
    nlinarith only [sq_nonneg (x 0), sq_nonneg (x 1), mul_nonneg_of_nonpos_of_nonpos h₀ h₁]

/-- **Example 5.2.11** of [facchinei2003finite]. The minimum equation of
the all-ones LCP has a unique stable zero. It fails strong stability
because small negative right-hand sides have distinct solutions on the
negative coordinate axes. -/
theorem example_5_2_11 :
    let H (x : E) := WithLp.toLp 2 (fun i : Fin 2 => min (x i) (x 0 + x 1))
    (∀ x, H x = 0 ↔ x = 0) ∧ definition_5_2_3_stable univ H 0 ∧
      ¬ definition_5_2_6 univ H 0 := by
  let H := minResidual id onesField
  change (∀ x, H x = 0 ↔ x = 0) ∧ definition_5_2_3_stable univ H 0 ∧
    ¬ definition_5_2_6 univ H 0
  have hC : ContinuousOn H univ := by
    have hF : Continuous onesField :=
      (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ =>
        (EuclideanSpace.proj (0 : Fin 2)).continuous.add
          (EuclideanSpace.proj (1 : Fin 2)).continuous)
    exact (isFiniteSelectionOn_minResidual continuousOn_id hF.continuousOn).1
  have h₀ : H 0 = 0 := by
    ext i
    simp [H, onesField]
  refine ⟨fun x => ⟨fun hx => ?_, fun hx => hx.symm ▸ h₀⟩, ?_, ?_⟩
  · have hg := inner_min_onesField x
    rw [show minResidual id onesField x = 0 from hx, inner_zero_left] at hg
    by_contra hne
    have hp := norm_pos_iff.mpr hne
    nlinarith only [hg, sq_pos_of_pos hp]
  · apply IsEquationStableZero.of_eventually_inner_lower_bound univ_mem hC h₀
      (c := 1 / 2) (by norm_num)
    exact Eventually.of_forall fun x => by simpa only [sub_zero] using inner_min_onesField x
  · intro hh
    have hReg := hh.isEquationStronglyRegularZero hC
    obtain ⟨U, hU⟩ := hReg.1.2
    obtain ⟨ε, hε, c, _, _, hp⟩ := hReg.2 U hU
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU.isOpen 0 hU.mem
    let t := min (r / 2) (ε / 4)
    have ht : 0 < t := lt_min (half_pos hr) (by positivity)
    have htr : t < r := (min_le_left _ _).trans_lt (half_lt_self hr)
    have htε : t + t < ε := by
      have ht' := min_le_right (r / 2) (ε / 4)
      change t ≤ ε / 4 at ht'
      linarith only [ht', hε]
    let x : E := EuclideanSpace.single 0 (-t)
    let y : E := EuclideanSpace.single 1 (-t)
    have hxN : ‖x‖ = t := by simp [x, PiLp.norm_single, Real.norm_eq_abs, abs_of_pos ht]
    have hyN : ‖y‖ = t := by simp [y, PiLp.norm_single, Real.norm_eq_abs, abs_of_pos ht]
    have hxU := hball (mem_ball_zero_iff.mpr (hxN.symm ▸ htr))
    have hyU := hball (mem_ball_zero_iff.mpr (hyN.symm ▸ htr))
    have hval (v : E) (i : Fin 2) : H v i = min (v i) (v 0 + v 1) := rfl
    have hx : H x = x + y := by
      ext i
      fin_cases i <;> rw [hval] <;>
        simp [x, y, min_eq_right (neg_nonpos.mpr ht.le)]
    have hy : H y = x + y := by
      ext i
      fin_cases i <;> rw [hval] <;>
        simp [x, y, min_eq_right (neg_nonpos.mpr ht.le)]
    have hq : ‖x + y‖ < ε := (norm_add_le _ _).trans_lt (by rwa [hxN, hyN])
    have hb := hp x hxU y hyU (hx.symm ▸ hq) (hy.symm ▸ hq)
    rw [hx, hy, sub_self, norm_zero, mul_zero, norm_le_zero_iff, sub_eq_zero] at hb
    have he := congrArg (fun w : E => w 0) hb
    exact (neg_ne_zero.mpr ht.ne') (by simpa [x, y, PiLp.single_apply] using he)

end FacchineiPang.Chapter05
