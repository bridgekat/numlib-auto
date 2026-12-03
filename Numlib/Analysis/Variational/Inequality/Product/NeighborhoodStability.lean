/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Product.LocalShiftExistence
import Numlib.Analysis.Variational.Inequality.Sensitivity.RadialPerturbation

/-!
# Stability in neighborhoods of a bounded product VI solution set
-/

open Bornology Metric Set

namespace ProductVI

variable {ι : Type*} [Fintype ι] {E : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
  [∀ i, FiniteDimensional ℝ (E i)]

local notation "V" => PiLp 2 E

variable {K : ∀ i, Set (E i)} {F : PiLp 2 E → PiLp 2 E}

private abbrev solutions (K : ∀ i, Set (E i)) (F : V → V) : Set V :=
  {x | IsVariationalInequalitySolution F 0 0 (feasible K) x}

/-- Continuous P₀ product VIs persist under uniform perturbations on a
bounded open neighborhood of their entire nonempty solution set. -/
theorem IsPZeroOn.exists_uniform_perturbation_in_bounded_open
    (hP : IsPZeroOn F (feasible K)) (hF : ContinuousOn F (feasible K))
    (hcl : ∀ i, IsClosed (K i)) (hc : ∀ i, Convex ℝ (K i))
    (hne : (solutions K F).Nonempty) {U : Set V} (hU : IsOpen U) (hUb : IsBounded U)
    (hSU : solutions K F ⊆ U) :
    ∃ ε > (0 : ℝ), ∀ G : V → V, ContinuousOn G (feasible K) →
      (∀ x ∈ feasible K ∩ closure U, ‖G x - F x‖ < ε) →
      ∃ x ∈ U, IsVariationalInequalitySolution G 0 0 (feasible K) x := by
  obtain ⟨a, ha⟩ := hne
  have haK := (isVariationalInequalitySolution_zero_zero_iff.mp ha).1
  refine exists_pos_forall_exists_variationalInequalitySolution_of_radialHomotopy_frontier
    (isClosed_feasible hcl) (convex_feasible hc) hF hU hUb haK (hSU ha) ?_
  intro x hx t ht hxt
  apply hx.2
  rw [hU.interior_eq]
  by_cases ht₁ : t = 1
  · apply hSU
    change IsVariationalInequalitySolution F 0 0 (feasible K) x
    simpa only [ht₁, one_smul, sub_self, zero_smul, add_zero] using hxt
  · have ht' : t ∈ Ico (0 : ℝ) 1 := ⟨ht.1, lt_of_le_of_ne ht.2 ht₁⟩
    have hanchor : IsVariationalInequalitySolution
        (fun y ↦ t • F y + (1 - t) • (y - a)) 0 0 (feasible K) a := by
      refine isVariationalInequalitySolution_zero_zero_iff.mpr ⟨haK, fun y hy ↦ ?_⟩
      simpa only [sub_self, smul_zero, add_zero, real_inner_smul_left] using
        mul_nonneg ht.1 ((isVariationalInequalitySolution_zero_zero_iff.mp ha).2 y hy)
    rw [(hP.isPOn_radialHomotopy t ht' a).subsingleton_solutions hxt hanchor]
    exact hSU ha

/-- A bounded nonempty P₀ solution set guarantees a localized solution for
sufficiently small continuous field perturbations in any open neighborhood. -/
theorem IsPZeroOn.exists_uniform_perturbation_of_isBounded_solutions
    (hP : IsPZeroOn F (feasible K)) (hF : ContinuousOn F (feasible K))
    (hcl : ∀ i, IsClosed (K i)) (hc : ∀ i, Convex ℝ (K i))
    (hne : (solutions K F).Nonempty) (hb : IsBounded (solutions K F))
    {U : Set V} (hU : IsOpen U) (hSU : solutions K F ⊆ U) :
    ∃ ε > (0 : ℝ), ∀ G : V → V, ContinuousOn G (feasible K) →
      (∀ x ∈ feasible K ∩ closure U, ‖G x - F x‖ < ε) →
      ∃ x ∈ U, IsVariationalInequalitySolution G 0 0 (feasible K) x := by
  obtain ⟨R, hR⟩ := (isBounded_iff_subset_ball (0 : V)).mp hb
  let W := U ∩ ball 0 R
  have ho : IsOpen W := hU.inter isOpen_ball
  have hWb : IsBounded W := isBounded_ball.subset inter_subset_right
  obtain ⟨ε, hε, hloc⟩ :=
    hP.exists_uniform_perturbation_in_bounded_open hF hcl hc hne ho hWb (subset_inter hSU hR)
  refine ⟨ε, hε, fun G hG hclose ↦ ?_⟩
  obtain ⟨x, hx, hsol⟩ := hloc G hG
    (fun x hx ↦ hclose x ⟨hx.1, closure_mono inter_subset_left hx.2⟩)
  exact ⟨x, hx.1, hsol⟩

/-- Every solution under a sufficiently small constant shift lies in any
prescribed open neighborhood of a bounded nonempty P₀ solution set. -/
theorem IsPZeroOn.exists_small_shift_solutions_subset
    (hP : IsPZeroOn F (feasible K)) (hF : ContinuousOn F (feasible K))
    (hcl : ∀ i, IsClosed (K i)) (hc : ∀ i, Convex ℝ (K i))
    (hne : (solutions K F).Nonempty) (hb : IsBounded (solutions K F))
    {U : Set V} (hU : IsOpen U) (hSU : solutions K F ⊆ U) :
    ∃ δ > (0 : ℝ), ∀ q : V, ‖q‖ < δ → solutions K (fun y ↦ F y + q) ⊆ U := by
  obtain ⟨R, hR⟩ := (isBounded_iff_subset_ball (0 : V)).mp hb
  let W := U ∩ ball 0 R
  have hWb : IsBounded W := isBounded_ball.subset inter_subset_right
  obtain ⟨ε, hε, hloc⟩ := hP.exists_uniform_perturbation_in_bounded_open
    hF hcl hc hne (hU.inter isOpen_ball) hWb (subset_inter hSU hR)
  refine ⟨ε / 2, half_pos hε, fun q hq x hx ↦ ?_⟩
  obtain ⟨s, hs, hball⟩ := hWb.closure.subset_ball_lt 0 x
  let t := ε / (2 * s)
  have ht : 0 < t := div_pos hε (by positivity)
  let G (y : V) := F y + q + t • (y - x)
  have hreg : Continuous (fun y : V ↦ t • (y - x)) := by fun_prop
  have hG : ContinuousOn G (feasible K) :=
    (hF.add continuousOn_const).add hreg.continuousOn
  have hclose (y : V) (hy : y ∈ feasible K ∩ closure W) : ‖G y - F y‖ < ε := by
    have hy' : ‖y - x‖ < s := by simpa only [mem_ball, dist_eq_norm] using hball hy.2
    have he : G y - F y = q + t • (y - x) := by dsimp [G]; abel
    rw [he]
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht]
    have ht' : t * s = ε / 2 := by
      dsimp [t]
      field_simp
    have hprod := mul_lt_mul_of_pos_left hy' ht
    linarith only [hq, ht', hprod]
  obtain ⟨y, hy, hys⟩ := hloc G hG hclose
  have hxG : IsVariationalInequalitySolution G 0 0 (feasible K) x := by
    change IsVariationalInequalitySolution (fun y ↦ F y + q) 0 0 (feasible K) x at hx
    have h := isVariationalInequalitySolution_zero_zero_iff.mp hx
    refine isVariationalInequalitySolution_zero_zero_iff.mpr ⟨h.1, fun z hz ↦ ?_⟩
    simpa only [G, sub_self, smul_zero, add_zero] using h.2 z hz
  have hGp : IsPOn G (feasible K) := by
    intro y hy z hz hyz
    obtain ⟨i, hi⟩ := (hP.isPOn_regularization ht) hy hz hyz
    have hEq : G y - G z = (F y + t • y) - (F z + t • z) := by dsimp [G]; module
    refine ⟨i, ?_⟩
    unfold blockPairing at hi ⊢
    have hrow := congrArg (fun v : V ↦ v i) hEq
    simp only [PiLp.sub_apply] at hrow
    rw [hrow]
    exact hi
  rw [hGp.subsingleton_solutions hxG hys]
  exact hy.1

end ProductVI
