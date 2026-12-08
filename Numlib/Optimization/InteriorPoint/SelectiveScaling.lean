/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Selective scaling for interior-point methods

A positive diagonal scaling can reuse entries between iterations. Entries are reset when the
coordinate-to-scale ratio leaves the reciprocal tolerance interval. The sum of the relative
displacements bounds the number of resets.
-/

namespace InteriorPoint

variable {ι : Type*}

/-- Retain the old positive scale $d$ for the new positive coordinate $x$ if their ratio
lies within $[(1+\delta)^{-1},1+\delta]$. -/
def retainScale (δ x d : ℝ) : Prop :=
  x / d ∈ Set.Icc (1 + δ)⁻¹ (1 + δ)

/-- The recurrence starts with the initial vector as its scale and resets exactly the
coordinates outside the relative tolerance interval. -/
noncomputable def selectiveScale (δ : ℝ) (x : ℕ → ι → ℝ) : ℕ → ι → ℝ
  | 0 => x 0
  | k + 1 => fun i => by
      classical
      exact if retainScale δ (x (k + 1) i) (selectiveScale δ x k i) then
        selectiveScale δ x k i else x (k + 1) i

/-- The reset indices for the step from iteration $k$ to iteration $k+1$. -/
noncomputable def scalingUpdateIndices [Fintype ι] (δ : ℝ) (x : ℕ → ι → ℝ) (k : ℕ) :
    Finset ι := by
  classical
  exact Finset.univ.filter fun i => ¬retainScale δ (x (k + 1) i) (selectiveScale δ x k i)

/-- The scale remains positive for a strictly positive input sequence. -/
theorem selectiveScale_pos {δ : ℝ} {x : ℕ → ι → ℝ} (hx : ∀ k i, 0 < x k i) (k : ℕ) (i : ι) :
    0 < selectiveScale δ x k i := by
  classical
  induction k with
  | zero => exact hx 0 i
  | succ k ih =>
      simp only [selectiveScale]
      split
      · exact ih
      · exact hx _ i

private theorem retainScale_self {δ x : ℝ} (hδ : 0 < δ) (hx : 0 < x) :
    retainScale δ x x := by
  rw [retainScale, div_self hx.ne', Set.mem_Icc, inv_eq_one_div]
  exact ⟨(div_le_iff₀ (by positivity)).2 (by linarith), by linarith⟩

private theorem relative_error_of_retainScale {δ x d : ℝ} (hδ : 0 < δ)
    (hd : 0 < d) (h : retainScale δ x d) : |(x - d) / d| ≤ δ := by
  obtain ⟨hl, hu⟩ := h
  rw [sub_div, div_self hd.ne', abs_le]
  refine ⟨?_, by linarith⟩
  have hδ' : 0 < 1 + δ := by linarith
  have hl' : 1 - δ ≤ (1 + δ)⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ hδ']
    nlinarith [sq_nonneg δ]
  linarith [hl'.trans hl]

private theorem relative_error_of_not_retainScale {δ x d : ℝ} (hδ : 0 < δ)
    (hd : 0 < d) (h : ¬ retainScale δ x d) : δ / (1 + δ) ≤ |(x - d) / d| := by
  simp only [retainScale, Set.mem_Icc, not_and_or, not_le] at h
  rw [sub_div, div_self hd.ne']
  have hδ' : 0 < 1 + δ := by linarith
  have hs : δ / (1 + δ) = 1 - (1 + δ)⁻¹ := by
    field_simp [hδ'.ne']
    ring
  rcases h with hl | hu
  · rw [hs, abs_of_nonpos]
    · linarith
    · have hi : (1 + δ)⁻¹ ≤ 1 := by
        rw [inv_eq_one_div, div_le_iff₀ hδ']
        linarith
      linarith [hl.le.trans hi]
  · rw [abs_of_nonneg (by linarith)]
    have haux : δ / (1 + δ) ≤ δ := (div_le_iff₀ hδ').mpr (by nlinarith [sq_nonneg δ])
    linarith

/-- The relative error of a selective diagonal scale is at most $\delta$. Its total
number of resets, multiplied by $\delta/(1+\delta)$, is bounded by the sum of the
relative $\ell^1$ displacements over the steps. -/
theorem selectiveScale_bounds [Fintype ι] {δ : ℝ} (hδ : 0 < δ) (x : ℕ → ι → ℝ)
    (hx : ∀ k i, 0 < x k i) :
    (∀ k i, |(x k i - selectiveScale δ x k i) / selectiveScale δ x k i| ≤ δ) ∧
    ∀ K, (∑ k ∈ Finset.range K, ((scalingUpdateIndices δ x k).card : ℝ)) * (δ / (1 + δ)) ≤
      ∑ k ∈ Finset.range K, ∑ i, |(x (k + 1) i - x k i) / selectiveScale δ x k i| := by
  classical
  let d := selectiveScale δ x
  let err := fun k i => |(x k i - d k i) / d k i|
  let motion := fun k i => |(x (k + 1) i - x k i) / d k i|
  let charge := δ / (1 + δ)
  let I := scalingUpdateIndices δ x
  have hd k i : 0 < d k i := selectiveScale_pos hx k i
  have hreset (k : ℕ) (i : ι) : i ∈ I k ↔ ¬ retainScale δ (x (k + 1) i) (d k i) := by
    simp [I, scalingUpdateIndices, d]
  have hkeep (k : ℕ) (i : ι) (h : retainScale δ (x (k + 1) i) (d k i)) :
      d (k + 1) i = d k i := by
    change selectiveScale δ x (k + 1) i = _
    simp only [selectiveScale]
    exact ite_eq_left h
  have hnew (k : ℕ) (i : ι) (h : ¬ retainScale δ (x (k + 1) i) (d k i)) :
      d (k + 1) i = x (k + 1) i := by
    change selectiveScale δ x (k + 1) i = _
    simp only [selectiveScale]
    exact ite_eq_right h
  constructor
  · have hret : ∀ k i, retainScale δ (x k i) (d k i) := by
      intro k i
      cases k with
      | zero => exact retainScale_self hδ (hx 0 i)
      | succ k =>
        by_cases h : retainScale δ (x (k + 1) i) (d k i)
        · rwa [hkeep k i h]
        · rw [hnew k i h]
          exact retainScale_self hδ (hx _ _)
    exact fun k i => relative_error_of_retainScale hδ (hd k i) (hret k i)
  · have hstep (k : ℕ) (i : ι) :
        err (k + 1) i + (if i ∈ I k then charge else 0) ≤ motion k i + err k i := by
      have htri : |(x (k + 1) i - d k i) / d k i| ≤ motion k i + err k i := by
        dsimp [motion, err]
        convert abs_add_le ((x (k + 1) i - x k i) / d k i) ((x k i - d k i) / d k i) using 2
        rw [← add_div]
        ring
      by_cases hi : i ∈ I k
      · have hr := (hreset k i).1 hi
        simp only [ite_eq_left hi, err, hnew k i hr, sub_self, zero_div, abs_zero, zero_add]
        exact (relative_error_of_not_retainScale hδ (hd k i) hr).trans htri
      · have hr : retainScale δ (x (k + 1) i) (d k i) := by
          simpa only [hreset, not_not] using hi
        simp only [ite_eq_right hi, add_zero, err, hkeep k i hr]
        exact htri
    have hcost (k : ℕ) :
        (∑ i, err (k + 1) i) + ((I k).card : ℝ) * charge ≤ (∑ i, motion k i) + ∑ i, err k i := by
      have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hstep k i)
      simpa only [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
        nsmul_eq_mul] using
        hsum
    have htotal (K : ℕ) :
        (∑ k ∈ Finset.range K, ((I k).card : ℝ)) * charge + (∑ i, err K i) ≤
          ∑ k ∈ Finset.range K, ∑ i, motion k i := by
      induction K with
      | zero => simp [err, d, selectiveScale]
      | succ k ih =>
        simp only [Finset.sum_range_succ, add_mul]
        linarith [hcost k]
    intro K
    exact le_trans (le_add_of_nonneg_right (Finset.sum_nonneg (fun _ _ => abs_nonneg _))) (htotal K)

end InteriorPoint
