/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Complementarity.PZeroMatrix
import NumlibSurface.Texts.FacchineiPang.Chapter01.Section01

/-!
# A divergent Tikhonov trajectory with nonempty solutions
-/

open Complementarity Filter Matrix Metric Set Topology
open FacchineiPang.Chapter01

namespace FacchineiPang.Chapter12

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- The matrix in **Example 12.2.2** of [facchinei2003finite]. -/
def example_12_2_2_matrix : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]

/-- The affine shift in **Example 12.2.2** of [facchinei2003finite]. -/
def example_12_2_2_shift : Plane := WithLp.toLp 2 ![-1, 0]

/-- The regularized point in **Example 12.2.2** of [facchinei2003finite]. -/
noncomputable def example_12_2_2_trajectory (t : ℝ) : Plane := WithLp.toLp 2 ![t⁻¹, 0]

local notation "M" => example_12_2_2_matrix
local notation "q" => example_12_2_2_shift
local notation "traj" => example_12_2_2_trajectory

private theorem lcpMatrix_apply (x : Plane) :
    (M).toEuclideanLin x 0 = x 1 ∧ (M).toEuclideanLin x 1 = 0 := by
  change ((M *ᵥ x.ofLp) 0 = x 1) ∧ ((M *ᵥ x.ofLp) 1 = 0)
  norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two, example_12_2_2_matrix]

private theorem lcpMatrix_pzero : (M).HasNonnegPrincipalMinors := by
  apply (Matrix.hasNonnegPrincipalMinors_iff_isPZeroOn M).mpr
  intro x _ y _ hxy
  obtain ⟨hx0, hx1⟩ := lcpMatrix_apply x
  obtain ⟨hy0, hy1⟩ := lcpMatrix_apply y
  by_cases he : x 1 = y 1
  · refine ⟨0, fun h0 => hxy (PiLp.ext fun i => by fin_cases i <;> assumption), ?_⟩
    simp [ProductVI.blockPairing, hx0, hy0, he]
  · exact ⟨1, he, by simp [ProductVI.blockPairing, hx1, hy1]⟩

private theorem field_apply (t : ℝ) (x : Plane) :
    equation_1_1_6 q (M + t • 1) x 0 = x 1 - 1 + t * x 0 ∧
      equation_1_1_6 q (M + t • 1) x 1 = t * x 1 := by
  obtain ⟨hx0, hx1⟩ := lcpMatrix_apply x
  simp only [equation_1_1_6, map_add, map_smul, Matrix.toEuclideanLin_one,
    LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul, hx0, hx1]
  simp [example_12_2_2_shift]
  ring

private theorem original_lcp_iff (x : Plane) :
    linearComplementarity q M x ↔
      (0 ≤ x 0 ∧ x 1 = 1) ∨ (x 0 = 0 ∧ 1 ≤ x 1) := by
  have h := field_apply 0 x
  simp only [zero_smul, add_zero, zero_mul] at h
  obtain ⟨hf0, hf1⟩ := h
  rw [linearComplementarity, equation_1_1_5]
  constructor
  · intro hs
    obtain ⟨hx0, hp0, hz0⟩ := hs 0
    rw [hf0] at hp0 hz0
    rcases mul_eq_zero.mp hz0 with hz | hz
    · exact Or.inr ⟨hz, sub_nonneg.mp hp0⟩
    · exact Or.inl ⟨hx0, sub_eq_zero.mp hz⟩
  · rintro (⟨h0, h1⟩ | ⟨h0, h1⟩) i
    · fin_cases i
      · change 0 ≤ x 0 ∧ 0 ≤ equation_1_1_6 q M x 0 ∧
          x 0 * equation_1_1_6 q M x 0 = 0
        simpa only [hf0, h1, sub_self, mul_zero, le_refl, and_true] using h0
      · simp [hf1, h1]
    · fin_cases i
      · change 0 ≤ x 0 ∧ 0 ≤ equation_1_1_6 q M x 0 ∧
          x 0 * equation_1_1_6 q M x 0 = 0
        simpa only [h0, hf0, zero_mul, le_refl, and_true, true_and] using sub_nonneg.mpr h1
      · simp [hf1, zero_le_one.trans h1]

private theorem regularized_lcp_iff {t : ℝ} (ht : 0 < t) (x : Plane) :
    linearComplementarity q (M + t • 1) x ↔ x = traj t := by
  obtain ⟨hf0, hf1⟩ := field_apply t x
  rw [linearComplementarity, equation_1_1_5]
  constructor
  · intro hs
    obtain ⟨hx0, hp0, hz0⟩ := hs 0
    obtain ⟨_, _, hz1⟩ := hs 1
    rw [hf1] at hz1
    have h1 : x 1 = 0 := by
      rcases mul_eq_zero.mp hz1 with h | h
      · exact h
      · exact (mul_eq_zero.mp h).resolve_left ht.ne'
    rw [hf0, h1] at hp0 hz0
    have h0pos : 0 < x 0 := by
      by_contra! hn
      have h0z := le_antisymm hn hx0
      rw [h0z, mul_zero] at hp0
      linarith
    have he := (mul_eq_zero.mp hz0).resolve_left h0pos.ne'
    have h0 : x 0 = t⁻¹ := by
      rw [← one_div, eq_div_iff ht.ne']
      linarith only [he]
    exact PiLp.ext fun i => by fin_cases i <;> assumption
  · rintro rfl i
    obtain ⟨h0, h1⟩ := field_apply t (traj t)
    have hta : traj t 0 = t⁻¹ := rfl
    have htb : traj t 1 = 0 := rfl
    rw [hta, htb, mul_inv_cancel₀ ht.ne'] at h0
    fin_cases i
    · simp [h0, hta, inv_nonneg.mpr ht.le]
    · simp [h1, htb]

/-- **Example 12.2.2** of [facchinei2003finite]. The P₀ LCP has the two
printed solution rays. The positively regularized LCP has unique solution
$(1/t,0)$, which escapes as $t$ decreases to zero and has distance one
from the unregularized solution set. -/
theorem example_12_2_2 :
    let S : Set Plane := {x | linearComplementarity q M x}
    (M).HasNonnegPrincipalMinors ∧
      S = {x | (0 ≤ x 0 ∧ x 1 = 1) ∨ (x 0 = 0 ∧ 1 ≤ x 1)} ∧
      ¬ Convex ℝ S ∧
      (∀ t > 0, ∀ x, linearComplementarity q (M + t • 1) x ↔
        x = traj t) ∧
      Tendsto (fun t => ‖traj t‖) (𝓝[>] (0 : ℝ)) atTop ∧
      ∀ t > 0, infDist (traj t) S = 1 := by
  dsimp only
  refine ⟨lcpMatrix_pzero, Set.ext original_lcp_iff, ?_, fun _ ht => regularized_lcp_iff ht,
    ?_, ?_⟩
  · intro hc
    let a : Plane := WithLp.toLp 2 ![1, 1]
    let b : Plane := WithLp.toLp 2 ![0, 2]
    have ha := (original_lcp_iff a).mpr (Or.inl ⟨by norm_num [a], rfl⟩)
    have hb := (original_lcp_iff b).mpr (Or.inr ⟨rfl, by norm_num [b]⟩)
    have hmid := hc (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ)) ha hb
      (by norm_num) (by norm_num) (by norm_num)
    rcases (original_lcp_iff _).mp hmid with ⟨_, hbad⟩ | ⟨hbad, _⟩ <;>
      norm_num [a, b, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hbad
  · refine tendsto_atTop_mono' _ ?_ tendsto_inv_nhdsGT_zero
    filter_upwards [eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with t ht
    have hb := PiLp.norm_apply_le (traj t) 0
    change ‖t⁻¹‖ ≤ ‖traj t‖ at hb
    rwa [Real.norm_of_nonneg (inv_nonneg.mpr ht.le)] at hb
  · intro t ht
    let S : Set Plane := {x | linearComplementarity q M x}
    let y : Plane := WithLp.toLp 2 ![t⁻¹, 1]
    have hy : y ∈ S := (original_lcp_iff y).mpr (Or.inl ⟨inv_nonneg.mpr ht.le, rfl⟩)
    apply le_antisymm
    · have hd := infDist_le_dist_of_mem (x := traj t) hy
      rw [dist_eq_norm, PiLp.norm_eq_of_L2, Fin.sum_univ_two] at hd
      simpa [example_12_2_2_trajectory, y, PiLp.sub_apply] using hd
    · apply (le_infDist ⟨y, hy⟩).mpr
      intro z hz
      have hz1 : 1 ≤ z 1 := by
        rcases (original_lcp_iff z).mp hz with ⟨_, h⟩ | ⟨_, h⟩
        · rw [h]
        · exact h
      rw [dist_eq_norm']
      have hnorm := PiLp.norm_apply_le (z - traj t) 1
      change ‖z 1 - 0‖ ≤ ‖z - traj t‖ at hnorm
      rw [sub_zero, Real.norm_of_nonneg (zero_le_one.trans hz1)] at hnorm
      exact hz1.trans hnorm

end FacchineiPang.Chapter12
