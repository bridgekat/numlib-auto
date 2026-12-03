/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Calculus.FDeriv.UniformRemainder
import Numlib.Nonlinear.Newton.ModelConvergence

/-!
# Model selection and exact Newton uniqueness

Even a strong nonsingular approximation can admit distinct exact Newton trajectories
from the same starting point when the models can be chosen independently.
-/

open Set Filter Metric Topology
open scoped NNReal

namespace FacchineiPang.Chapter07

private theorem mul_hasModelChart {c : ℝ} (hc : 1 ≤ c) :
    Newton.HasModelChart (fun d : ℝ ↦ c * d) 1 1 := by
  have hcpos : 0 < c := zero_lt_one.trans_le hc
  have hdist (x y : ℝ) : dist (c * x) (c * y) = c * dist x y := by
    rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg hcpos.le]
  refine ⟨univ, univ, isOpen_univ, isOpen_univ, subset_univ _, subset_univ _, ?_, ?_, ?_⟩
  · refine ⟨mapsTo_univ _ _, ?_, ?_⟩
    · intro x _ y _ h
      exact mul_left_cancel₀ hcpos.ne' h
    · intro y _
      exact ⟨y / c, mem_univ _, mul_div_cancel₀ _ hcpos.ne'⟩
  · exact ⟨⟨c, hcpos.le⟩, lipschitzOnWith_iff_dist_le_mul.mpr
      (fun x _ y _ ↦ (hdist x y).le)⟩
  · refine AntilipschitzWith.of_le_mul_dist fun x y ↦ ?_
    change dist (x : ℝ) (y : ℝ) ≤ (1 : ℝ) * dist (c * x) (c * y)
    rw [one_mul, hdist]
    exact le_mul_of_one_le_left dist_nonneg hc

/-- Different admissible model choices can generate different exact trajectories, even with
a strong nonsingular approximation to the identity on the real line and arbitrarily close
initial points. -/
theorem theorem_7_2_5_model_choices_counterexample :
    ∃ A : ℝ → Set (ℝ → ℝ), Newton.StrongApproximationAt id A (0 : ℝ) ∧
      Newton.NonsingularAt A (0 : ℝ) 1 1 ∧
      ∀ x : ℝ, x ≠ 0 → ∀ ε : ℝ, |x| < ε →
        ∃ u v : ℕ → ℝ, u ≠ v ∧
          Newton.IsInexactModelTrajectory id A ε (fun _ ↦ 0) x u ∧
          Newton.IsInexactModelTrajectory id A ε (fun _ ↦ 0) x v := by
  let A (x : ℝ) : Set (ℝ → ℝ) := {id, fun d ↦ (1 + |x|) * d}
  have hid (x : ℝ) : id ∈ A x := by simp [A]
  have hscaled (x : ℝ) : (fun d ↦ (1 + |x|) * d) ∈ A x := by simp [A]
  refine ⟨A, ?_, ?_, ?_⟩
  · refine ⟨1, one_pos, Eventually.of_forall fun x ↦ ⟨⟨id, hid x⟩, fun M hM ↦ ?_⟩⟩
    rcases (show M = id ∨ M = (fun d ↦ (1 + |x|) * d) from hM) with rfl | rfl
    · simpa using sq_nonneg x
    · refine ⟨mul_zero _, (le_of_eq ?_)⟩
      simp only [id_eq, sub_zero, zero_sub, one_mul, Real.norm_eq_abs]
      rw [show x + (1 + |x|) * -x = -( |x| * x) by ring, abs_neg, abs_mul, abs_abs, pow_two]
  · refine Eventually.of_forall fun x M hM ↦ ?_
    rcases (show M = id ∨ M = (fun d ↦ (1 + |x|) * d) from hM) with rfl | rfl
    · change Newton.HasModelChart (fun x : ℝ ↦ x) 1 1
      simpa only [one_mul] using mul_hasModelChart (c := 1) le_rfl
    · exact mul_hasModelChart (by linarith [abs_nonneg x])
  · intro x hx ε hε
    let c := 1 + |x|
    let d := -(x / c)
    let y := x + d
    have hc : 1 ≤ c := by dsimp [c]; linarith [abs_nonneg x]
    have hcpos : 0 < c := zero_lt_one.trans_le hc
    have hd : |d| ≤ |x| := by
      dsimp [d]
      rw [abs_neg, abs_div, abs_of_nonneg hcpos.le, div_le_iff₀ hcpos]
      exact le_mul_of_one_le_right (abs_nonneg x) hc
    have hy : |y| ≤ |x| := by
      have hfac : y = (|x| / c) * x := by dsimp [y, d, c]; field_simp; ring
      rw [hfac, abs_mul, abs_of_nonneg (div_nonneg (abs_nonneg _) hcpos.le)]
      exact mul_le_of_le_one_left (abs_nonneg x) ((div_le_one hcpos).mpr (by dsimp [c]; linarith))
    have hyne : y ≠ 0 := by
      intro h
      have h' : x * |x| = 0 := by
        have hh : y * c = x * |x| := by dsimp [y, d, c]; field_simp; ring
        simpa only [h, zero_mul] using hh.symm
      exact (mul_ne_zero hx (abs_ne_zero.mpr hx)) h'
    let u (k : ℕ) := if k = 0 then x else 0
    let v (k : ℕ) := if k = 0 then x else if k = 1 then y else 0
    have hε0 : 0 < ε := (abs_nonneg x).trans_lt hε
    have hexact (z : ℝ) (hz : |z| < ε) :
        Newton.IsInexactModelStep id id ε 0 z (-z) := by
      refine ⟨mem_ball_zero_iff.mpr (by simpa only [norm_neg, Real.norm_eq_abs] using hz), ?_⟩
      simp
    refine ⟨u, v, ?_, ⟨by simp [u], ?_⟩, ⟨by simp [v], ?_⟩⟩
    · intro h
      exact hyne (by simpa [u, v] using (congrFun h 1).symm)
    · intro k
      rcases k with _ | k
      · exact ⟨id, hid x, -x, hexact x hε, by simp [u]⟩
      · exact ⟨id, hid (u (k + 1)), -(u (k + 1)),
          hexact _ (by simpa [u] using hε0), by simp [u]⟩
    · intro k
      rcases k with _ | (_ | k)
      · refine ⟨_, hscaled x, d, ⟨mem_ball_zero_iff.mpr (hd.trans_lt hε), ?_⟩, by simp [v, y]⟩
        change ‖x + c * d‖ ≤ 0 * ‖x‖
        rw [show x + c * d = 0 by dsimp [d]; rw [mul_neg, mul_div_cancel₀ _ hcpos.ne',
          add_neg_cancel]]
        simp
      · exact ⟨id, hid (v 1), -(v 1), hexact _ (by simpa [v] using hy.trans_lt hε), by simp [v]⟩
      · have hvzero : v (k + 1 + 1) = 0 := by simp [v]
        refine ⟨id, hid _, -(v (k + 1 + 1)), hexact _ (by simpa [hvzero] using hε0), ?_⟩
        have hvnext : v (k + 1 + 1 + 1) = 0 := by simp [v]
        simp [hvzero, hvnext]

/-- On the whole real line, the cubic polynomial has unbounded Taylor remainders
for pairs of points at distance one. Proposition 7.2.9 therefore needs localization. -/
theorem proposition_7_2_9_unrestricted_neighborhood_counterexample :
    ContDiff ℝ 1 (fun x : ℝ ↦ x ^ 3) ∧
      (∀ x : ℝ, HasDerivAt (fun x : ℝ ↦ x ^ 3) (3 * x ^ 2) x) ∧
      ¬ ∃ Δ : ℝ → ℝ, ∀ x z : ℝ, |x ^ 3 + 3 * x ^ 2 * (z - x) - z ^ 3| ≤
        |x - z| * Δ |x - z| := by
  refine ⟨by fun_prop, fun x ↦ ?_, ?_⟩
  · simpa using (hasDerivAt_pow 3 x)
  · rintro ⟨Δ, hΔ⟩
    let x := |Δ 1|
    have hh := hΔ x (x + 1)
    rw [show x - (x + 1) = -1 by ring, abs_neg, abs_one, one_mul] at hh
    have hlower : 3 * x + 1 ≤ |x ^ 3 + 3 * x ^ 2 * (x + 1 - x) - (x + 1) ^ 3| := by
      rw [← show -(x ^ 3 + 3 * x ^ 2 * (x + 1 - x) - (x + 1) ^ 3) = 3 * x + 1 by ring]
      exact neg_le_abs _
    have hx : 0 ≤ x := abs_nonneg _
    have hΔx : Δ 1 ≤ x := le_abs_self _
    linarith

end FacchineiPang.Chapter07
