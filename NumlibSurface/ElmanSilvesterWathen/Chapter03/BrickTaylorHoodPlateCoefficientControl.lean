/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Normed.Module.FiniteDimension
import NumlibSurface.ElmanSilvesterWathen.Chapter03.BrickTaylorHoodScaledPlate

/-! # Quantitative control by the finite canonical plate rows -/

namespace ElmanSilvesterWathen.Chapter03

open scoped Matrix

noncomputable section

local notation "Q" => (Fin 2 → Fin 3 → Fin 3 → ℝ)
local notation "R" => (Fin 3 × Fin 3 × Fin 3 → ℝ)

/-- The eighteen pressure values shifted by the value at the first vertex. -/
def stokesBrickPlateCoefficientFluctuation (p : Q) : Q :=
  fun b i j => p b i j - p 0 0 0

private def canonicalRows : Q →ₗ[ℝ] R where
  toFun p r := stokesBrickTaylorHoodPlateAssembledRow p r.1 r.2.1 r.2.2
  map_add' x y := by
    funext r
    simp only [stokesBrickTaylorHoodPlateAssembledRow, Pi.add_apply, mul_add,
      Finset.sum_add_distrib]
  map_smul' t x := by
    funext r
    change stokesBrickTaylorHoodPlateAssembledRow (t • x) r.1 r.2.1 r.2.2 =
      t * stokesBrickTaylorHoodPlateAssembledRow x r.1 r.2.1 r.2.2
    unfold stokesBrickTaylorHoodPlateAssembledRow
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, mul_left_comm]

private def anchor : Q →ₗ[ℝ] ℝ :=
  (LinearMap.proj 0 : (Fin 3 → ℝ) →ₗ[ℝ] ℝ).comp
    ((LinearMap.proj 0 : (Fin 3 → Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)).comp (LinearMap.proj 0))

/-- One of the actual canonical plate rows controls the coefficient
fluctuation. The constant is positive and depends only on the fixed unit plate. -/
theorem exists_stokesBrickTaylorHoodPlateRow_control :
    ∃ δ > 0, ∀ p : Q, ∃ a i j : Fin 3,
      δ * ‖stokesBrickPlateCoefficientFluctuation p‖ ≤
        |stokesBrickTaylorHoodPlateAssembledRow p a i j| := by
  let X := anchor.ker
  let F := canonicalRows.comp X.subtype
  have hk : F.ker = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro x hx
    have hrow (a i j : Fin 3) : stokesBrickTaylorHoodPlateAssembledRow x.val a i j = 0 :=
      congrFun hx (a, i, j)
    obtain ⟨t, ht⟩ := (stokesBrickTaylorHoodPlateAssembled_kernel x.val).1 hrow
    have hz : x.val 0 0 0 = 0 := x.property
    have ht0 : t = 0 := (ht 0 0 0).symm.trans hz
    apply Subtype.ext
    funext a i j
    exact (ht a i j).trans ht0
  obtain ⟨C, hC, hant⟩ := LinearMap.exists_antilipschitzWith F hk
  have hpos : 0 < (C : ℝ) := hC
  refine ⟨(C : ℝ)⁻¹, inv_pos.2 hpos, fun p => ?_⟩
  let x : X := ⟨stokesBrickPlateCoefficientFluctuation p, sub_self _⟩
  have hF : F x = canonicalRows p := by
    have hx : x.val = p - (fun _ _ _ => p 0 0 0) := rfl
    have hz : canonicalRows (fun _ _ _ => p 0 0 0) = 0 := by
      have h := (stokesBrickTaylorHoodPlateAssembled_kernel (fun _ _ _ => p 0 0 0)).2
        ⟨_, fun _ _ _ => rfl⟩
      funext r
      exact h r.1 r.2.1 r.2.2
    change canonicalRows x.val = _
    rw [hx, map_sub, hz, sub_zero]
  have hn := ZeroHomClass.bound_of_antilipschitz F hant x
  rw [hF] at hn
  obtain ⟨r, _, hr⟩ := Finset.exists_max_image Finset.univ
    (fun r : Fin 3 × Fin 3 × Fin 3 => ‖canonicalRows p r‖) Finset.univ_nonempty
  have hm : ‖canonicalRows p‖ ≤ ‖canonicalRows p r‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 (fun k => hr k (Finset.mem_univ k))
  refine ⟨r.1, r.2.1, r.2.2, ?_⟩
  change (C : ℝ)⁻¹ * ‖x‖ ≤ |canonicalRows p r|
  rw [← Real.norm_eq_abs, ← div_eq_inv_mul, div_le_iff₀ hpos, mul_comm]
  exact hn.trans (mul_le_mul_of_nonneg_left hm hpos.le)

end
end ElmanSilvesterWathen.Chapter03
