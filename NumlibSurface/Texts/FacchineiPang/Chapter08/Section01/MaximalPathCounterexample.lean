/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Real.Sqrt
import Numlib.Nonlinear.Newton.UniformApproximation
import Numlib.Topology.LocalHomeomorphism

/-!
# A maximal Newton lift with no Lipschitz constant
-/

open Metric Set Newton
open scoped NNReal

namespace FacchineiPang.Chapter08

private noncomputable def quadraticModel (d : ℝ) : ℝ := d + d ^ 2 / 4

private theorem quadraticModel_sub (d e : ℝ) :
    quadraticModel d - quadraticModel e = (d - e) * (1 + (d + e) / 4) := by
  unfold quadraticModel
  ring

private theorem quadraticModel_chart : HasModelChart quadraticModel (1 / 2) 2 := by
  let U := Ioo (-1 : ℝ) 1
  let V := Ioo (-3 / 4 : ℝ) (5 / 4)
  have hU : ball 0 (1 / 2 : ℝ) ⊆ U := by
    intro d hd
    rw [mem_ball, Real.dist_eq, sub_zero, abs_lt] at hd
    exact ⟨by linarith [hd.1], by linarith [hd.2]⟩
  have hV : ball 0 (1 / 2 : ℝ) ⊆ V := by
    intro d hd
    rw [mem_ball, Real.dist_eq, sub_zero, abs_lt] at hd
    exact ⟨by linarith [hd.1], by linarith [hd.2]⟩
  have hlow {d e : ℝ} (hd : d ∈ U) (he : e ∈ U) : 1 / 2 ≤ 1 + (d + e) / 4 :=
    by linarith [hd.1, he.1]
  have hupp {d e : ℝ} (hd : d ∈ U) (he : e ∈ U) : 1 + (d + e) / 4 ≤ 2 :=
    by linarith [hd.2, he.2]
  have hAnti : AntilipschitzWith 2 (fun d : U => quadraticModel d) := by
    apply AntilipschitzWith.of_le_mul_dist
    intro d e
    rw [Subtype.dist_eq, Real.dist_eq, Real.dist_eq, quadraticModel_sub, abs_mul,
      abs_of_nonneg ((by norm_num : (0 : ℝ) ≤ 1 / 2).trans (hlow d.property e.property))]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left (hlow d.property e.property) (abs_nonneg ((d : ℝ) - e))]
  refine ⟨U, V, isOpen_Ioo, isOpen_Ioo, hU, hV, ⟨?_, ?_, ?_⟩, ⟨2, ?_⟩, hAnti⟩
  · intro d hd
    refine ⟨?_, ?_⟩
    · have h := quadraticModel_sub d (-1)
      have hpos : 0 < (d - -1) * (1 + (d + -1) / 4) :=
        mul_pos (sub_pos.mpr hd.1) (by linarith [hd.1])
      rw [show quadraticModel (-1) = -3 / 4 by norm_num [quadraticModel]] at h
      change (-3 / 4 : ℝ) < quadraticModel d
      linarith
    · have h := quadraticModel_sub 1 d
      have hpos : 0 < (1 - d) * (1 + (1 + d) / 4) :=
        mul_pos (sub_pos.mpr hd.2) (by linarith [hd.1])
      rw [show quadraticModel 1 = 5 / 4 by norm_num [quadraticModel]] at h
      change quadraticModel d < (5 / 4 : ℝ)
      linarith
  · intro d hd e he h
    exact congrArg Subtype.val (hAnti.injective (a₁ := ⟨d, hd⟩) (a₂ := ⟨e, he⟩) h)
  · intro q hq
    let s := Real.sqrt (1 + q)
    have hs0 : 0 ≤ s := Real.sqrt_nonneg _
    have hs : s ^ 2 = 1 + q := Real.sq_sqrt (by linarith [hq.1])
    have hsl : 1 / 2 < s := by
      by_contra! h
      nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 1 / 2 + s by positivity), hq.1]
    have hsu : s < 3 / 2 := by
      by_contra! h
      nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ s + 3 / 2 by positivity), hq.2]
    exact ⟨2 * s - 2, ⟨by linarith, by linarith⟩, by unfold quadraticModel; nlinarith⟩
  · apply LipschitzOnWith.of_dist_le_mul
    intro d hd e he
    rw [Real.dist_eq, Real.dist_eq, quadraticModel_sub, abs_mul,
      abs_of_nonneg ((by norm_num : (0 : ℝ) ≤ 1 / 2).trans (hlow hd he)), mul_comm]
    exact mul_le_mul_of_nonneg_right (by simpa using hupp hd he) (abs_nonneg _)

private theorem quadraticModel_no_lipschitz_lift :
    ¬ ∃ p : ℝ → ℝ, (∃ L : NNReal, LipschitzOnWith L p (Ico 0 1)) ∧
      ∀ t ∈ Ico 0 1, 1 + quadraticModel (p t - 1) = 1 - t := by
  rintro ⟨p, ⟨L, hL⟩, hp⟩
  let ε := (4 * ((L : ℝ) + 1))⁻¹
  have hε : 0 < ε := by dsimp only [ε]; positivity
  have hL1 : (1 : ℝ) ≤ L + 1 := by linarith [L.coe_nonneg]
  have he' : 4 * ε * ((L : ℝ) + 1) = 1 := by
    dsimp only [ε]
    field_simp
  have hε₁ : ε ≤ 1 / 4 := by nlinarith [mul_nonneg hε.le (sub_nonneg.mpr hL1)]
  let t := 1 - 4 * ε ^ 2
  let s := 1 - ε ^ 2
  have ht : t ∈ Ico (0 : ℝ) 1 := by
    refine ⟨?_, ?_⟩ <;> dsimp [t]
    · nlinarith [mul_nonneg hε.le (sub_nonneg.mpr hε₁)]
    · nlinarith [sq_pos_of_pos hε]
  have hs : s ∈ Ico (0 : ℝ) 1 := by
    refine ⟨?_, ?_⟩ <;> dsimp [s]
    · nlinarith [mul_nonneg hε.le (sub_nonneg.mpr hε₁)]
    · nlinarith [sq_pos_of_pos hε]
  have htEq := hp t ht
  have hsEq := hp s hs
  simp only [quadraticModel, t, s] at htEq hsEq
  have htAbs : |p t + 1| = 4 * ε := by
    have hsq : |p t + 1| ^ 2 = (4 * ε) ^ 2 := by rw [sq_abs]; nlinarith
    nlinarith [abs_nonneg (p t + 1)]
  have hsAbs : |p s + 1| = 2 * ε := by
    have hsq : |p s + 1| ^ 2 = (2 * ε) ^ 2 := by rw [sq_abs]; nlinarith
    nlinarith [abs_nonneg (p s + 1)]
  have hDist := hL.dist_le_mul t ht s hs
  rw [Real.dist_eq, Real.dist_eq,
    show t - s = -(3 * ε ^ 2) by dsimp [t, s]; ring,
    abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 3 * ε ^ 2)] at hDist
  have hLower : 2 * ε ≤ |p t - p s| := by
    have h := abs_abs_sub_abs_le_abs_sub (p t + 1) (p s + 1)
    rw [htAbs, hsAbs, show 4 * ε - 2 * ε = 2 * ε by ring,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * ε), add_sub_add_right_eq_sub] at h
    exact h
  have h := (le_div_iff₀ hε).mpr (hLower.trans hDist)
  have hcancel : (L : ℝ) * (3 * ε ^ 2) / ε = 3 * ((L : ℝ) * ε) := by
    field_simp
  rw [hcancel] at h
  nlinarith

private theorem quadraticModel_lift_on_short_interval {b : ℝ} (hb : b < 1) :
    ∃ p : ℝ → ℝ, p 0 = 1 ∧ (∃ L : NNReal, LipschitzOnWith L p (Icc 0 b)) ∧
      ∀ t ∈ Icc 0 b, 1 + quadraticModel (p t - 1) = 1 - t ∧
        IsLocalHomeomorphAtOn univ (fun y => 1 + quadraticModel (y - 1)) (p t) := by
  let p (t : ℝ) := 2 * Real.sqrt (1 - t) - 1
  let c := Real.sqrt (1 - b)
  have hc : 0 < c := Real.sqrt_pos.2 (sub_pos.mpr hb)
  let L : NNReal := ⟨2 / c, by positivity⟩
  have hmono (t : ℝ) (ht : t ≤ b) : c ≤ Real.sqrt (1 - t) :=
    Real.sqrt_le_sqrt (sub_le_sub_left ht _)
  refine ⟨p, by norm_num [p], ⟨L, ?_⟩, ?_⟩
  · apply LipschitzOnWith.of_dist_le_mul
    intro t ht s hs
    let u := Real.sqrt (1 - t)
    let v := Real.sqrt (1 - s)
    have hu := hmono t ht.2
    have hv := hmono s hs.2
    have hsqU : u ^ 2 = 1 - t := Real.sq_sqrt (by linarith [ht.2])
    have hsqV : v ^ 2 = 1 - s := Real.sq_sqrt (by linarith [hs.2])
    have hEq : (u - v) * (u + v) = s - t := by nlinarith
    have hdiv : |u - v| ≤ |t - s| / c := by
      apply (le_div_iff₀ hc).mpr
      have hmul := mul_le_mul_of_nonneg_left
        (show c ≤ u + v by linarith) (abs_nonneg (u - v))
      rw [← abs_of_nonneg (by linarith : 0 ≤ u + v), ← abs_mul, hEq, abs_sub_comm s t] at hmul
      exact hmul
    rw [Real.dist_eq, Real.dist_eq]
    change |2 * u - 1 - (2 * v - 1)| ≤ (2 / c) * |t - s|
    rw [show 2 * u - 1 - (2 * v - 1) = 2 * (u - v) by ring, abs_mul, abs_of_pos (by norm_num)]
    exact (mul_le_mul_of_nonneg_left hdiv (by norm_num)).trans_eq (by ring)
  · intro t ht
    have hs : Real.sqrt (1 - t) ^ 2 = 1 - t := Real.sq_sqrt (by linarith [ht.2])
    refine ⟨by dsimp [p, quadraticModel]; nlinarith, ?_⟩
    have hcont : ContinuousOn (fun y : ℝ => 1 + quadraticModel (y - 1)) (Ioi (-1)) := by
      unfold quadraticModel
      fun_prop
    have hinj : InjOn (fun y : ℝ => 1 + quadraticModel (y - 1)) (Ioi (-1)) := by
      intro y hy z hz h
      have he : (y - z) * (y + z + 2) = 0 := by unfold quadraticModel at h; nlinarith
      change -1 < y at hy
      change -1 < z at hz
      exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right (ne_of_gt (by linarith)))
    have ht₀ : p t ∈ Ioi (-1 : ℝ) := by
      change -1 < 2 * Real.sqrt (1 - t) - 1
      linarith [hmono t ht.2]
    obtain ⟨U, hU, ho, hmem, hEmb⟩ :=
      isLocalHomeomorphAtOn_of_continuousOn_injOn isOpen_Ioi hcont hinj ht₀
    exact ⟨U, hU.trans (subset_univ _), ho, hmem, hEmb⟩

/-- Even for a uniform strong Newton scheme and the identity residual,
the Lipschitz lifts from Lemma 8.1.7 can have no largest domain.
Here every closed segment strictly before unit time admits a lift
through locally invertible points, while the lift cannot be Lipschitz
on the half-open unit interval. -/
theorem counterexample_8_1_7_maximal_path :
    ∃ M : ℝ → ℝ,
      UniformNonsingularStrongApproximationOn (id : ℝ → ℝ) (fun _ => {M}) univ ∧
      (∀ b ∈ Ioo 0 1, ∃ p : ℝ → ℝ, p 0 = 1 ∧
        (∃ L : NNReal, LipschitzOnWith L p (Icc 0 b)) ∧
        ∀ t ∈ Icc 0 b, 1 + M (p t - 1) = 1 - t ∧
          IsLocalHomeomorphAtOn univ (fun y => 1 + M (y - 1)) (p t)) ∧
      ¬ ∃ p : ℝ → ℝ, (∃ L : NNReal, LipschitzOnWith L p (Ico 0 1)) ∧
        ∀ t ∈ Ico 0 1, 1 + M (p t - 1) = 1 - t := by
  refine ⟨quadraticModel, ?_, fun _ hb => quadraticModel_lift_on_short_interval hb.2,
    quadraticModel_no_lipschitz_lift⟩
  refine ⟨1 / 2, by norm_num, 2, by norm_num, 1 / 4, by norm_num, fun x _ =>
    ⟨singleton_nonempty _, ?_⟩⟩
  intro M hM
  obtain rfl : M = quadraticModel := hM
  refine ⟨by norm_num [quadraticModel], quadraticModel_chart, fun y _ => ?_⟩
  simp only [id_eq, Real.norm_eq_abs, sq_abs]
  rw [show x + quadraticModel (y - x) - y = (y - x) ^ 2 / 4 by unfold quadraticModel; ring,
    abs_of_nonneg (by positivity)]
  apply le_of_eq
  ring

end FacchineiPang.Chapter08
