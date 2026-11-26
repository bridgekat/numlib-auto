/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.Section05

/-! # A Schur lower bound from an upper velocity coefficient bound -/

namespace ElmanSilvesterWathen.Chapter03

open Matrix

/-- The Schur quadratic dominates the unweighted transpose divergence
quadratic divided by any positive coefficient upper bound for the velocity
stiffness. The proof uses the transpose divergence itself as a test vector. -/
theorem stokesPressureSchur_ge_transpose_of_velocityUpper
    {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]
    {A : Matrix J J ℝ} (hA : A.PosDef) (B : Matrix I J ℝ) {C : ℝ} (hC : 0 < C)
    (hbound : ∀ v : J → ℝ, v ⬝ᵥ (A *ᵥ v) ≤ C * (v ⬝ᵥ v))
    (p : I → ℝ) :
    let g := Bᵀ *ᵥ p
    (g ⬝ᵥ g) / C ≤ p ⬝ᵥ (stokesPressureSchur A B *ᵥ p) := by
  classical
  intro g
  let S := stokesPressureSchur A B
  have hS : 0 ≤ p ⬝ᵥ (S *ᵥ p) := by
    simpa only [star_trivial] using (stokesPressureSchur_posSemidef hA B).dotProduct_mulVec_nonneg p
  by_cases hg : g = 0
  · simpa [hg] using hS
  have hgp : 0 < g ⬝ᵥ g := by
    simpa only [star_trivial] using dotProduct_self_star_pos_iff.mpr hg
  have hgA : 0 < g ⬝ᵥ (A *ᵥ g) := by
    simpa only [star_trivial] using hA.dotProduct_mulVec_pos hg
  have hpB : p ⬝ᵥ (B *ᵥ g) = g ⬝ᵥ g := by
    rw [← transpose_transpose B, dotProduct_transpose_mulVec]
  have hv := (stokesPressureSchur_isGreatest hA B p).2 (Set.mem_range_self g)
  change |p ⬝ᵥ (B *ᵥ g)| / Real.sqrt (g ⬝ᵥ (A *ᵥ g)) ≤ Real.sqrt (p ⬝ᵥ (S *ᵥ p)) at hv
  rw [hpB, abs_of_pos hgp] at hv
  have h := pow_le_pow_left₀ hgp.le ((div_le_iff₀ (Real.sqrt_pos.mpr hgA)).mp hv) 2
  rw [mul_pow, Real.sq_sqrt hS, Real.sq_sqrt hgA.le, pow_two] at h
  have hc := h.trans (mul_le_mul_of_nonneg_left (hbound g) hS)
  rw [← mul_assoc] at hc
  exact (div_le_iff₀ hC).mpr ((mul_le_mul_iff_left₀ hgp).mp hc)

end ElmanSilvesterWathen.Chapter03
