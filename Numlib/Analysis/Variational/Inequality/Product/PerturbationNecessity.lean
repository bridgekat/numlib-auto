/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Topology.MetricSpace.Sequences
import Numlib.Analysis.Variational.Inequality.Product.LocalShiftExistence
import Numlib.Analysis.Variational.Inequality.Sensitivity.ExistenceStability

/-!
# Bounded solutions of perturbation-solvable P₀ variational inequalities
-/

open Bornology Filter Metric Set Topology

namespace ProductVI

private noncomputable def radialShrink {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (x : H) : H :=
  (1 + ‖x‖)⁻¹ • x

private theorem continuous_radialShrink {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] :
    Continuous (radialShrink : H → H) := by
  have hp (x : H) : 0 < 1 + ‖x‖ := by positivity
  have h : Continuous (fun x : H => 1 + ‖x‖) := continuous_const.add continuous_norm
  exact (h.inv₀ fun x => (hp x).ne').smul continuous_id

private theorem norm_radialShrink_le_one {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (x : H) : ‖radialShrink x‖ ≤ 1 := by
  have hp : 0 < 1 + ‖x‖ := by positivity
  rw [radialShrink, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp), ← div_eq_inv_mul]
  exact (div_le_one hp).mpr (by linarith)

private theorem inner_radialShrink_sub_pos {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {x y : H} (hxy : x ≠ y) :
    0 < inner ℝ (radialShrink x - radialShrink y) (x - y) := by
  have hx : 0 < 1 + ‖x‖ := by positivity
  have hy : 0 < 1 + ‖y‖ := by positivity
  have he : inner ℝ (radialShrink x - radialShrink y) (x - y) =
      (inner ℝ (x - y) (x - y) + (‖x‖ + ‖y‖) * (‖x‖ * ‖y‖ - inner ℝ x y)) /
        ((1 + ‖x‖) * (1 + ‖y‖)) := by
    simp only [radialShrink, inner_sub_left, inner_sub_right, real_inner_smul_left,
      real_inner_self_eq_norm_sq, real_inner_comm x y]
    field_simp [hx.ne', hy.ne']
    ring
  rw [he]
  exact div_pos
    (add_pos_of_pos_of_nonneg (real_inner_self_pos.mpr (sub_ne_zero.mpr hxy))
      (mul_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))
        (sub_nonneg.mpr (real_inner_le_norm x y))))
    (mul_pos hx hy)

variable {ι : Type*} [Fintype ι] {E : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
  [∀ i, FiniteDimensional ℝ (E i)]

local notation "V" => PiLp 2 E

/-- A continuous P₀ field on a finite closed convex product has bounded
solutions if it remains solvable under all sufficiently small uniform
continuous perturbations. -/
theorem IsPZeroOn.isBounded_solutions_of_perturbationExistence
    {K : ∀ i, Set (E i)} {F : V → V}
    (hP : IsPZeroOn F (feasible K)) (hF : Continuous F)
    (hcl : ∀ i, IsClosed (K i)) (hc : ∀ i, Convex ℝ (K i))
    (hex : HasVariationalInequalityPerturbationExistence (feasible K) F 1) :
    IsBounded {x | IsVariationalInequalitySolution F 0 0 (feasible K) x} := by
  classical
  by_contra hb
  have hescape (n : ℕ) : ∃ x, IsVariationalInequalitySolution F 0 0 (feasible K) x ∧
      (n : ℝ) < ‖x‖ := by
    by_contra! hn
    exact hb (isBounded_iff_forall_norm_le.mpr ⟨n, hn⟩)
  choose x hx hxn using hescape
  have hxlim : Tendsto (fun n => ‖x n‖) atTop atTop :=
    tendsto_atTop_mono (fun n => (hxn n).le) tendsto_natCast_atTop_atTop
  let S (y : V) : V := WithLp.toLp 2 fun i => radialShrink (y i)
  have hS : Continuous S := (PiLp.continuous_toLp 2 E).comp
    (continuous_pi fun i => continuous_radialShrink.comp (PiLp.continuous_apply 2 E i))
  let B : Set V := (PiLp.homeomorph 2 E) ⁻¹' {v | ∀ i, v i ∈ closedBall (0 : E i) 1}
  have hB : IsCompact B := (PiLp.homeomorph 2 E).isCompact_preimage.mpr
    (isCompact_pi_infinite fun i => isCompact_closedBall (0 : E i) 1)
  have hSB (y : V) : S y ∈ B := by
    intro i
    change radialShrink (y i) ∈ closedBall 0 1
    simpa only [mem_closedBall, dist_zero_right] using norm_radialShrink_le_one (y i)
  obtain ⟨v, hv, φ, hφ, hlim⟩ := hB.tendsto_subseq (fun n => hSB (x n))
  obtain ⟨R, hR, hnorm⟩ := hB.isBounded.exists_pos_norm_le
  obtain ⟨δ, hδ, hsol⟩ := hex univ isOpen_univ (subset_univ _)
  let ε := δ / (2 * R + 1)
  have hden : 0 < 2 * R + 1 := by positivity
  have hε : 0 < ε := div_pos hδ hden
  let G (y : V) : V := F y + ε • (S y - v)
  have hpert : Continuous (fun y => ε • (S y - v)) :=
    (hS.sub continuous_const).const_smul ε
  have hG : Continuous G := hF.add hpert
  have hGp : IsPOn G (feasible K) := by
    intro y hy z hz hyz
    obtain ⟨i, hi, hp⟩ := hP hy hz hyz
    have he : G y - G z = (F y - F z) + ε • (S y - S z) := by
      dsimp only [G]
      module
    refine ⟨i, ?_⟩
    change 0 < inner ℝ ((G y - G z) i) (y i - z i)
    simp only [he, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, inner_add_left,
      real_inner_smul_left]
    exact add_pos_of_nonneg_of_pos hp (mul_pos hε (inner_radialShrink_sub_pos hi))
  obtain ⟨a, _, ha⟩ := hsol G hG (fun y _ => by
    change ‖F y + ε • (S y - v) - F y‖ < δ * 1
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hε, mul_one]
    calc
      ε * ‖S y - v‖ ≤ ε * (R + R) :=
        mul_le_mul_of_nonneg_left
          ((norm_sub_le _ _).trans (add_le_add (hnorm _ (hSB y)) (hnorm _ hv))) hε.le
      _ < ε * (2 * R + 1) := mul_lt_mul_of_pos_left (by linarith) hε
      _ = δ := div_mul_cancel₀ _ hden.ne')
  have hball : {y | IsVariationalInequalitySolution G 0 0 (feasible K) y} ⊆ ball a 1 := by
    intro y hy
    rw [hGp.subsingleton_solutions hy ha]
    exact mem_ball_self zero_lt_one
  obtain ⟨η, hη, hloc⟩ := hGp.isPZeroOn.exists_solution_add_const_in_closure
    hG.continuousOn hcl hc ha isOpen_ball isBounded_ball hball
  let q (n : ℕ) : V := -(ε • (S (x (φ n)) - v))
  have hq : Tendsto q atTop (𝓝 0) := by
    have hdiff : Tendsto (fun n => S (x (φ n)) - v) atTop (𝓝 (0 : V)) := by
      simpa only [Function.comp_apply, sub_self] using hlim.sub (tendsto_const_nhds (x := v))
    have hconst : Tendsto (fun _ : ℕ => ε) atTop (𝓝 ε) := tendsto_const_nhds
    simpa only [q, smul_zero, neg_zero] using (hconst.smul hdiff).neg
  have hsmall : ∀ᶠ n in atTop, ‖q n‖ < η := by
    have hqNorm : Tendsto (fun n => ‖q n‖) atTop (𝓝 (0 : ℝ)) := by
      simpa only [norm_zero] using hq.norm
    exact hqNorm.eventually (gt_mem_nhds hη)
  have hnear : ∀ᶠ n in atTop, x (φ n) ∈ closure (ball a 1) := by
    filter_upwards [hsmall] with n hn
    obtain ⟨b, hb', hbsol⟩ := hloc (q n) hn
    have hshift : IsPOn (fun y => G y + q n) (feasible K) := by
      intro y hy z hz hyz
      obtain ⟨i, hi⟩ := hGp hy hz hyz
      exact ⟨i, by simpa only [blockPairing, PiLp.add_apply, add_sub_add_right_eq_sub] using hi⟩
    have hxshift : IsVariationalInequalitySolution (fun y => G y + q n) 0 0
        (feasible K) (x (φ n)) := by
      have he : G (x (φ n)) + q n = F (x (φ n)) := add_neg_cancel_right _ _
      simpa only [isVariationalInequalitySolution_zero_zero_iff, he] using hx (φ n)
    simpa only [hshift.subsingleton_solutions hxshift hbsol] using hb'
  have hbound : IsBounded (closure (ball a 1)) := isBounded_ball.closure
  obtain ⟨M, hM⟩ := hbound.exists_norm_le
  have hfar : ∀ᶠ n in atTop, M + 1 ≤ ‖x (φ n)‖ :=
    (hxlim.comp hφ.tendsto_atTop).eventually_ge_atTop _
  obtain ⟨n, hn, hn'⟩ := (hnear.and hfar).exists
  exact (not_lt_of_ge (hM _ hn)) ((lt_add_one M).trans_le hn')

end ProductVI
