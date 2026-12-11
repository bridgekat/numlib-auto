/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Gap.LinearizedContinuity
import NumlibSurface.Texts.FacchineiPang.Chapter10.Section02.Regularized

/-!
# Continuity of the linearized merit function
-/

open Set Filter
open scoped Topology

namespace FacchineiPang.Chapter10

/-- A one-dimensional counterexample to the pointwise Lipschitz assertion printed in
Lemma 10.2.12 of [facchinei2003finite]. The constant constraint is strictly feasible,
and the regularized objective has a unique maximizing point at every input. -/
theorem counterexample_10_2_12_lipschitz :
    ∃ g : Unit → ℝ → ℝ,
      (∀ i, ConvexOn ℝ univ (g i) ∧ ContDiff ℝ 1 (g i)) ∧
      (∃ s, ∀ i, g i s < 0) ∧
      ∃ F y : ℝ → ℝ, Continuous F ∧
        (∀ x, y x ∈ LinearizedGap.linearizedFeasible g x ∧
          IsMaxOn (RegularizedGap.objective LinearMap.id F x)
            (LinearizedGap.linearizedFeasible g x) (y x)) ∧
        ¬ ∃ C : ℝ, ∀ᶠ x in 𝓝 (0 : ℝ), ‖y x - y 0‖ ≤ C * ‖x‖ := by
  let g : Unit → ℝ → ℝ := fun _ _ => -1
  let F (x : ℝ) := Real.sqrt |x|
  let y (x : ℝ) := x - F x
  have hL (x : ℝ) : LinearizedGap.linearizedFeasible g x = univ := by
    ext z
    simp [LinearizedGap.linearizedFeasible, g]
  refine ⟨g, fun i => ⟨convexOn_const _ (convex_univ), contDiff_const⟩,
    ⟨0, fun _ => by norm_num [g]⟩, F, y, Real.continuous_sqrt.comp continuous_abs, ?_, ?_⟩
  · intro x
    rw [hL]
    refine ⟨mem_univ _, isMaxOn_iff.mpr fun w _ => ?_⟩
    simp only [RegularizedGap.objective, Real.inner_apply, LinearMap.id_apply]
    change F x * (x - w) - (1 / 2 : ℝ) * ((x - w) * (x - w)) ≤
      F x * (x - (x - F x)) - (1 / 2 : ℝ) * ((x - (x - F x)) * (x - (x - F x)))
    nlinarith only [sq_nonneg ((x - w) - F x)]
  · rintro ⟨C, h⟩
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp h
    have hCp : 0 < max C 0 + 1 := by positivity
    obtain ⟨t, ht, htm⟩ := exists_between
      (lt_min (Real.sqrt_pos.mpr hr) (one_div_pos.mpr hCp))
    have ht₂ : t ^ 2 < r := by
      have ht' : t < Real.sqrt r := htm.trans_le (min_le_left _ _)
      nlinarith only [ht, ht', Real.sqrt_nonneg r, Real.sq_sqrt hr.le,
        mul_pos (sub_pos.mpr ht') (show 0 < Real.sqrt r + t by positivity)]
    have hmem : t ^ 2 ∈ Metric.ball (0 : ℝ) r := by
      simpa only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg t)]
        using ht₂
    have hy : y (t ^ 2) = t ^ 2 - t := by
      simp only [y, F, abs_of_nonneg (sq_nonneg t), Real.sqrt_sq ht.le]
    have hy₀ : y 0 = 0 := by simp [y, F]
    have hle := hball hmem
    change ‖y (t ^ 2) - y 0‖ ≤ C * ‖t ^ 2‖ at hle
    rw [hy, hy₀, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg t)] at hle
    have hneq := (neg_le_abs (t ^ 2 - t)).trans hle
    have ht'' : t < 1 / (max C 0 + 1) := htm.trans_le (min_le_right _ _)
    have hm : t * (max C 0 + 1) < 1 := (lt_div_iff₀ hCp).mp ht''
    have hl := mul_lt_mul_of_pos_right hm ht
    have hmax := mul_le_mul_of_nonneg_right (le_max_left C (0 : ℝ)) (sq_nonneg t)
    nlinarith only [hneq, hl, hmax]

variable {n m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "Mat" => Matrix (Fin n) (Fin n) ℝ

/-- **Lemma 10.2.12**, continuity conclusions, of [facchinei2003finite]. A Slater point
makes the linearized gap and its maximizer continuous. The stronger pointwise Lipschitz
estimate in the source fails with mere continuity of the field. For example, in dimension
one take the constant constraint `-1 ≤ 0`, regularization and metric equal to one, and
`F(x) = sqrt |x|`. The maximizer is `x - sqrt |x|`, whose difference quotient at zero
is unbounded along positive inputs. -/
theorem lemma_10_2_12_continuity {Ω : Set E} {F : E → E} {g : Fin m → E → ℝ}
    (hΩ : IsOpen Ω) (hF : ContinuousOn F Ω) (hg : ∀ j, ContDiffOn ℝ 1 (g j) Ω)
    (hcv : ∀ j, ConvexOn ℝ Ω (g j)) {s : E} (hs : s ∈ Ω) (hslater : ∀ j, g j s < 0)
    {c : ℝ} (hc : 0 < c) {G : Mat} (hG : G.PosDef) :
    let A := c • G.toEuclideanLin
    let hA := RegularizedGap.isCoercive_smul hG.isSymmetricCoercive_toEuclideanLin.2 hc
    ∃ hne : ∀ p : Ω, (LinearizedGap.linearizedFeasible g p).Nonempty,
      Continuous (fun p : Ω => RegularizedGap.maximizer (hne p)
        (LinearizedGap.isClosed_linearizedFeasible g p)
        (LinearizedGap.convex_linearizedFeasible g p) hA F p) ∧
      ContinuousOn (LinearizedGap.value g A F) Ω :=
  LinearizedGap.continuous_maximizer_and_value_of_slater
    ⟨RegularizedGap.isSymmetric_smul hG.isSymmetricCoercive_toEuclideanLin.1 c,
      RegularizedGap.isCoercive_smul hG.isSymmetricCoercive_toEuclideanLin.2 hc⟩
    hΩ hg hcv hF hs hslater

end FacchineiPang.Chapter10
