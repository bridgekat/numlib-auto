/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Complementarity.PZeroMatrix
import Numlib.Analysis.Variational.Inequality.Complementarity.InteriorPoint.Bounds

/-!
# Distinct one-sided and two-sided affine complementarity levels
-/

open Set Bornology Complementarity Complementarity.InteriorPoint
open scoped Matrix RealInnerProductSpace

namespace FacchineiPang.Chapter11

local notation "V" => EuclideanSpace ℝ (Fin 3)

/-- The matrix in Example 11.5.4 of [facchinei2003finite]. -/
def example_11_5_4_matrix : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 0, 0; 0, 1, 1; 1, -1, 0]

private noncomputable abbrev M := example_11_5_4_matrix.toEuclideanLin

private theorem M_apply (x : V) : M x 0 = x 0 ∧ M x 1 = x 1 + x 2 ∧ M x 2 = x 0 - x 1 := by
  change ((example_11_5_4_matrix *ᵥ x.ofLp) 0 = x 0) ∧
    ((example_11_5_4_matrix *ᵥ x.ofLp) 1 = x 1 + x 2) ∧
    ((example_11_5_4_matrix *ᵥ x.ofLp) 2 = x 0 - x 1)
  norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_three, example_11_5_4_matrix, sub_eq_add_neg]

private theorem example_11_5_4_nonnegPrincipalMinors :
    example_11_5_4_matrix.HasNonnegPrincipalMinors := by
  rw [Matrix.hasNonnegPrincipalMinors_iff_isPZeroOn]
  intro x _ y _ hxy
  have hδ : x - y ≠ 0 := sub_ne_zero.mpr hxy
  let z := x - y
  have hp : ∃ i, z i ≠ 0 ∧ 0 ≤ M z i * z i := by
    obtain ⟨h0, h1, h2⟩ := M_apply z
    by_cases hz0 : z 0 = 0
    · by_cases hz1 : z 1 = 0
      · have hz2 : z 2 ≠ 0 := by
          intro hh
          apply hδ
          exact PiLp.ext fun i => by fin_cases i <;> assumption
        exact ⟨2, hz2, by rw [h2, hz0, hz1, sub_self, zero_mul]⟩
      · by_cases hz2 : z 2 = 0
        · exact ⟨1, hz1, by rw [h1, hz2, add_zero]; exact mul_self_nonneg _⟩
        · by_cases h : 0 ≤ M z 2 * z 2
          · exact ⟨2, hz2, h⟩
          · refine ⟨1, hz1, ?_⟩
            have hn := lt_of_not_ge h
            rw [h2, hz0, zero_sub] at hn
            rw [h1]
            nlinarith only [hn, sq_nonneg (z 1)]
    · exact ⟨0, hz0, h0 ▸ mul_self_nonneg _⟩
  obtain ⟨i, hi, hs⟩ := hp
  refine ⟨i, sub_ne_zero.mp hi, ?_⟩
  simpa only [ProductVI.blockPairing, z, map_sub, PiLp.sub_apply, Real.inner_apply, mul_comm]
    using hs

private theorem example_11_5_4_twoSided (δ η : ℝ) (hδ : 0 < δ) (_hη : 0 < η) :
    IsBounded {p ∈ positivePairs (Fin 3) | p.2 = M p.1 ∧
      ∀ i, δ ≤ p.1 i * p.2 i ∧ p.1 i * p.2 i ≤ η} := by
  let R := max (Real.sqrt η) (2 * η / Real.sqrt δ)
  let B := ‖(WithLp.toLp 2 (fun _ : Fin 3 => R) : V)‖
  refine isBounded_iff_forall_norm_le.mpr ⟨max B (‖M.toContinuousLinearMap‖ * B), fun p hp => ?_⟩
  obtain ⟨ha, hb, hc⟩ := M_apply p.1
  have hx₀ (i : Fin 3) : 0 < p.1 i := mem_interior_nonnegOrthant_iff.mp hp.1.1 i
  have hy₀ (i : Fin 3) : 0 < p.2 i := mem_interior_nonnegOrthant_iff.mp hp.1.2 i
  have h0 := hp.2.2 0
  have hy0 : p.2 0 = p.1 0 := (congrArg (fun v : V => v 0) hp.2.1).trans ha
  have hy1 : p.2 1 = p.1 1 + p.1 2 := (congrArg (fun v : V => v 1) hp.2.1).trans hb
  have hy2 : p.2 2 = p.1 0 - p.1 1 := (congrArg (fun v : V => v 2) hp.2.1).trans hc
  rw [hy0, ← pow_two] at h0
  have hlow : Real.sqrt δ ≤ p.1 0 := (Real.sqrt_le_iff).mpr ⟨(hx₀ 0).le, h0.1⟩
  have hmax : p.1 0 ≤ Real.sqrt η := Real.le_sqrt_of_sq_le h0.2
  have h1 := (hp.2.2 1).2
  have h2 := (hp.2.2 2).2
  rw [hy1] at h1
  rw [hy2] at h2
  have h21 := hy₀ 2
  rw [hy2] at h21
  have h3 : p.1 2 * p.1 0 ≤ 2 * η := by
    nlinarith only [h1, h2, sq_nonneg (p.1 1)]
  have h3' : p.1 2 ≤ 2 * η / Real.sqrt δ := (le_div_iff₀ (Real.sqrt_pos.2 hδ)).mpr
    ((mul_le_mul_of_nonneg_left hlow (hx₀ 2).le).trans h3)
  have hcoords (i : Fin 3) : p.1 i ≤ R := by
    fin_cases i
    · exact hmax.trans (le_max_left _ _)
    · exact ((sub_pos.mp h21).le.trans hmax).trans (le_max_left _ _)
    · exact h3'.trans (le_max_right _ _)
  have hb : ‖p.1‖ ≤ B := by
    apply norm_le_of_coord_abs_le
    intro i
    change |p.1 i| ≤ |R|
    rw [abs_of_pos (hx₀ i)]
    exact (hcoords i).trans (le_abs_self _)
  have hM : ‖p.2‖ ≤ ‖M.toContinuousLinearMap‖ * B := by
    rw [hp.2.1]
    exact (M.toContinuousLinearMap.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left hb (norm_nonneg _))
  exact max_le (hb.trans (le_max_left _ _)) (hM.trans (le_max_right _ _))

set_option maxHeartbeats 500000 in
-- The entries of the witness vector are evaluated inside Euclidean coordinates.
private theorem example_11_5_4_oneSided (η : ℝ) (hη : 0 < η) :
    ¬ IsBounded {p ∈ positivePairs (Fin 3) | p.2 = M p.1 ∧
      ∀ i, p.1 i * p.2 i ≤ η} := by
  intro h
  obtain ⟨B, hB⟩ := h.exists_norm_le
  let s := min (η / 4) (1 / (|B| + 1))
  have hs : 0 < s := lt_min (by positivity) (by positivity)
  have hsη : s ≤ η / 4 := min_le_left _ _
  have hsp : s ≤ 1 / (|B| + 1) := min_le_right _ _
  have hB₁ : 0 < |B| + 1 := by positivity
  have hs₁ : s ≤ 1 := hsp.trans ((div_le_one hB₁).mpr (le_add_of_nonneg_left (abs_nonneg B)))
  have hss : s ^ 2 ≤ s := by nlinarith only [mul_nonneg hs.le (sub_nonneg.mpr hs₁)]
  have hs4 : s ^ 4 ≤ s := by
    have ht := mul_le_mul hss hss (sq_nonneg s) hs.le
    nlinarith only [ht, hss]
  let x : V := WithLp.toLp 2 ![2 * s ^ 2, s ^ 2, s⁻¹]
  have hx0 : x 0 = 2 * s ^ 2 := rfl
  have hx1 : x 1 = s ^ 2 := rfl
  have hx2 : x 2 = s⁻¹ := rfl
  have hx : x ∈ interior (nonnegOrthant (Fin 3)) := by
    apply mem_interior_nonnegOrthant_iff.mpr
    intro i
    fin_cases i
    · change 0 < x 0
      rw [hx0]
      positivity
    · change 0 < x 1
      rw [hx1]
      positivity
    · change 0 < x 2
      rw [hx2]
      positivity
  obtain ⟨h0, h1, h2⟩ := M_apply x
  rw [hx0] at h0
  rw [hx1, hx2] at h1
  rw [hx0, hx1] at h2
  have hy : M x ∈ interior (nonnegOrthant (Fin 3)) := by
    apply mem_interior_nonnegOrthant_iff.mpr
    intro i
    fin_cases i
    · change 0 < M x 0
      rw [h0]
      positivity
    · change 0 < M x 1
      rw [h1]
      positivity
    · change 0 < M x 2
      rw [h2]
      nlinarith only [sq_pos_of_pos hs]
  have hsi : s ^ 2 * s⁻¹ = s := by field_simp [hs.ne']
  have hl (i : Fin 3) : x i * M x i ≤ η := by
    fin_cases i
    · change x 0 * M x 0 ≤ η
      rw [hx0, h0]
      nlinarith only [hsη, hs4]
    · change x 1 * M x 1 ≤ η
      rw [hx1, h1, mul_add, hsi]
      nlinarith only [hsη, hs4]
    · change x 2 * M x 2 ≤ η
      rw [hx2, h2, show 2 * s ^ 2 - s ^ 2 = s ^ 2 by ring, mul_comm, hsi]
      linarith only [hsη, hs]
  have hn := hB (x, M x) ⟨⟨hx, hy⟩, rfl, hl⟩
  have hsB : s⁻¹ ≤ B := by
    have hh := (PiLp.norm_apply_le x 2).trans ((le_max_left _ _).trans hn)
    rw [hx2, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs)] at hh
    exact hh
  have hBl : |B| + 1 ≤ s⁻¹ := (le_inv_comm₀ hB₁ hs).mpr (by simpa only [one_div] using hsp)
  linarith only [hsB, hBl, le_abs_self B]

/-- Example 11.5.4 of [facchinei2003finite]. The matrix is P₀ with
a negative quadratic pairing. Its positive two-sided graph levels are
bounded, while its one-sided levels are unbounded even on positive pairs. -/
theorem example_11_5_4 :
    example_11_5_4_matrix.HasNonnegPrincipalMinors ∧
    (∃ x : V, ⟪x, M x⟫ < 0) ∧
    (∀ δ η : ℝ, 0 < δ → 0 < η → IsBounded {p ∈ positivePairs (Fin 3) | p.2 = M p.1 ∧
      ∀ i, δ ≤ p.1 i * p.2 i ∧ p.1 i * p.2 i ≤ η}) ∧
    (∀ η > (0 : ℝ), ¬ IsBounded {p ∈ positivePairs (Fin 3) | p.2 = M p.1 ∧
      ∀ i, p.1 i * p.2 i ≤ η}) := by
  refine ⟨example_11_5_4_nonnegPrincipalMinors, ?_, example_11_5_4_twoSided,
    example_11_5_4_oneSided⟩
  let x : V := WithLp.toLp 2 ![1, 0, -2]
  have h0 : x 0 = 1 := rfl
  have h1 : x 1 = 0 := rfl
  have h2 : x 2 = -2 := rfl
  obtain ⟨ha, hb, hc⟩ := M_apply x
  refine ⟨x, ?_⟩
  rw [inner_eq_sum_coordProduct, Fin.sum_univ_three, ha, hb, hc, h0, h1, h2]
  norm_num

end FacchineiPang.Chapter11
