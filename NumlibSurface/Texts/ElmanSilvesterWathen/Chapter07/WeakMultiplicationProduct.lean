/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter07.Section02

/-!
# Elman, Silvester and Wathen, Chapter 7: A product bound for the weak multiplication defect

This module accompanies Chapter 7 of [elman2014finite]. The consistency defect in the corrected Eq.
(7.34) is bounded in the product of the physical Sobolev norms, including for reconstructions with a
kernel. The new bound still tends to zero along the mesh family.
-/

open Filter Matrix MeasureTheory Set TopologicalSpace
open scoped Matrix Topology

namespace ElmanSilvesterWathen.Chapter07

noncomputable section

local notation "X[" n "]" => EuclideanSpace ℝ (Fin n)
local notation "H[" n "," Ω "]" => SobolevEuclidean n 1 2 Ω

private theorem weakMultiplicationPairing_smul_smul {n : ℕ} (Ω : Opens X[n])
    (r : X[n] → ℝ) (c d : ℝ) (u v : H[n,Ω]) :
    weakMultiplicationPairing Ω r (c • u) (d • v) =
      c * d * weakMultiplicationPairing Ω r u v := by
  rw [weakMultiplicationPairing, weakMultiplicationPairing, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [SobolevMultiIndex.fn_smul c u, SobolevMultiIndex.fn_smul d v] with x hx hy
  rw [hx, hy]
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

set_option maxHeartbeats 1000000 in
-- Normalize both arguments using positive denominators, then take their limit.
/-- The consistency defect in the corrected Eq. (7.34) is bounded in the
product of the physical Sobolev norms, including for reconstructions with a
kernel. The new bound still tends to zero along the mesh family. -/
theorem IsWeakMultiplication.exists_product_bound {n : ℕ} {ind : ℕ → Type*}
    [∀ j, Fintype (ind j)] {Ω : Opens X[n]} {h : ℕ → ℝ}
    {R : ∀ j, Matrix (ind j) (ind j) ℝ} {U : ∀ j, (ind j → ℝ) →ₗ[ℝ] H[n,Ω]}
    {r : X[n] → ℝ} (hw : IsWeakMultiplication Ω h R U r) :
    ∃ ζ : ℕ → ℝ, (∀ j, 0 ≤ ζ j) ∧ Tendsto ζ atTop (𝓝 0) ∧
      ∀ j (x y : ind j → ℝ),
        |h j ^ 2 * ((R j *ᵥ x) ⬝ᵥ y) - weakMultiplicationPairing Ω r (U j x) (U j y)| ≤
          ζ j * ‖U j x‖ * ‖U j y‖ := by
  obtain ⟨η, hη, ht, hb⟩ := hw.2
  refine ⟨fun j => 4 * η j, fun j => mul_nonneg (by norm_num) (hη j), ?_, ?_⟩
  · simpa only [mul_zero] using ht.const_mul 4
  intro j x y
  let a := ‖U j x‖
  let b := ‖U j y‖
  let E := h j ^ 2 * ((R j *ᵥ x) ⬝ᵥ y) - weakMultiplicationPairing Ω r (U j x) (U j y)
  change |E| ≤ 4 * η j * a * b
  have hbound (δ : ℝ) (hδ : 0 < δ) :
      |E| ≤ 4 * η j * (a + δ) * (b + δ) := by
    have ha : 0 ≤ a := norm_nonneg _
    have hb' : 0 ≤ b := norm_nonneg _
    let c := (a + δ)⁻¹
    let d := (b + δ)⁻¹
    have hc : 0 < c := inv_pos.mpr (add_pos_of_nonneg_of_pos ha hδ)
    have hd : 0 < d := inv_pos.mpr (add_pos_of_nonneg_of_pos hb' hδ)
    have hcx : ‖U j (c • x)‖ ≤ 1 := by
      rw [map_smul, norm_smul, Real.norm_of_nonneg hc.le]
      change (a + δ)⁻¹ * a ≤ 1
      rw [← div_eq_inv_mul, div_le_iff₀ (add_pos_of_nonneg_of_pos ha hδ), one_mul]
      exact le_add_of_nonneg_right hδ.le
    have hdy : ‖U j (d • y)‖ ≤ 1 := by
      rw [map_smul, norm_smul, Real.norm_of_nonneg hd.le]
      change (b + δ)⁻¹ * b ≤ 1
      rw [← div_eq_inv_mul, div_le_iff₀ (add_pos_of_nonneg_of_pos hb' hδ), one_mul]
      exact le_add_of_nonneg_right hδ.le
    have hsum : ‖U j (c • x)‖ ^ 2 + ‖U j (d • y)‖ ^ 2 +
        ‖U j (c • x)‖ + ‖U j (d • y)‖ ≤ 4 := by
      have ha₂ := pow_le_pow_left₀ (norm_nonneg _) hcx 2
      have hb₂ := pow_le_pow_left₀ (norm_nonneg _) hdy 2
      linarith
    have hs := (hb j (c • x) (d • y)).trans (mul_le_mul_of_nonneg_left hsum (hη j))
    rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      map_smul, map_smul, weakMultiplicationPairing_smul_smul] at hs
    have hfactor : h j ^ 2 * (c * (d * ((R j *ᵥ x) ⬝ᵥ y))) -
        c * d * weakMultiplicationPairing Ω r (U j x) (U j y) = (c * d) * E := by
      dsimp only [E]
      ring
    rw [hfactor, abs_mul, abs_of_pos (mul_pos hc hd), mul_comm (η j) 4] at hs
    have hcd : 0 < (a + δ) * (b + δ) :=
      mul_pos (add_pos_of_nonneg_of_pos ha hδ) (add_pos_of_nonneg_of_pos hb' hδ)
    change ((a + δ)⁻¹ * (b + δ)⁻¹) * |E| ≤ 4 * η j at hs
    rw [mul_comm (a + δ)⁻¹ (b + δ)⁻¹, ← _root_.mul_inv_rev,
      ← div_eq_inv_mul, div_le_iff₀ hcd] at hs
    simpa only [mul_assoc] using hs
  have hlim : Tendsto (fun δ : ℝ => 4 * η j * (a + δ) * (b + δ))
      (𝓝[>] (0 : ℝ)) (𝓝 (4 * η j * a * b)) := by
    have hid : Tendsto (fun δ : ℝ => δ) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [add_zero] using
      ((tendsto_const_nhds (x := 4 * η j)).mul (hid.const_add a)).mul (hid.const_add b)
  have hpos : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ), 0 < δ := self_mem_nhdsWithin
  exact le_of_tendsto_of_tendsto tendsto_const_nhds hlim (hpos.mono hbound)

end
end ElmanSilvesterWathen.Chapter07
