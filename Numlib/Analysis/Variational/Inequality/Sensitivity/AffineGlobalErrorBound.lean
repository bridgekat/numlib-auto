/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Convex.Polyhedral.FiberGrowth
import Numlib.Analysis.Variational.Inequality.AffinePolyhedral
import Numlib.Analysis.Variational.Inequality.AffineRecession
import Numlib.Analysis.Variational.Inequality.Sensitivity.Polyhedral
import Numlib.Analysis.Variational.Inequality.Sensitivity.UniformErrorBound

/-!
# Global natural error bounds for polyhedral affine VIs

The trivial kernel of an $R_0$ pair gives bounded solution fibers.
The polyhedral graph then gives a linear norm growth estimate, extending
the local residual bound to all test points. Conversely, a global error
bound to a bounded solution set rules out unbounded solution rays at
any shift, and every kernel direction occurs in a solution ray.
-/

open Bornology ConvexAnalysis Metric Set
open scoped Pointwise

namespace AffineVI

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {K : Set E} {A : E →ₗ[ℝ] E} {q : E}

local notation "Sol(" q ")" => Set.ofPred (fun x => IsVariationalInequalitySolution
  (fun y => q + A y) 0 0 K x)
local notation "Res(" q "," x ")" => variationalInequalityNaturalMap K (fun y => q + A y) x

/-- An $R_0$ pair on a polyhedron has a global natural residual bound at
every solvable shift. -/
theorem hasGlobalNaturalErrorBound_of_isRZero
    (hK : Polyhedral K) (hR : IsRZero K A) (hq : q ∈ range K A) :
    HasGlobalNaturalErrorBound K A q := by
  obtain ⟨z, hz⟩ := hq
  have hne : K.Nonempty := ⟨z, (isVariationalInequalitySolution_zero_zero_iff.mp hz).1⟩
  obtain ⟨C, hC, hgrowth⟩ := (piecewisePolyhedral_graph hK A).exists_pos_norm_snd_le_mul_add
    (fun p => isBounded_solutions_of_isRZero (q := p) hK.convex hK.isClosed hR)
  obtain ⟨c, hc, ε, hε, hlocal⟩ := hK.hasLocalNaturalErrorBound_affine A q hne
  let L := A.toContinuousLinearMap
  let D := C * (1 + ‖q‖) + ‖z‖
  let M := C * (1 + ‖L‖) + 1
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hM : 0 ≤ M := by dsimp [M]; positivity
  refine ⟨max c (M + D / ε), hc.trans_le (le_max_left _ _), fun x => ?_⟩
  by_cases hx : ‖Res(q, x)‖ ≤ ε
  · exact (hlocal x hx).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  let r := Res(q, x)
  let y := x - r
  let p := q + A r - r
  have hy : y ∈ Sol(p) := isSolution_sub_naturalResidual hne hK.isClosed hK.convex q x
  have hyp := hgrowth (p, y) hy
  have hshift : ‖p‖ ≤ ‖q‖ + (1 + ‖L‖) * ‖r‖ := by
    have he : p = q + (L r - r) := by dsimp only [p]; change q + L r - r = _; abel
    rw [he]
    have hbL := L.le_opNorm r
    linarith only [norm_add_le q (L r - r), norm_sub_le (L r) r, hbL]
  have hxy : ‖x‖ ≤ ‖y‖ + ‖r‖ := by
    have he : y + r = x := sub_add_cancel _ _
    simpa only [he] using norm_add_le y r
  have hlarge : ‖r‖ + ‖y‖ + ‖z‖ ≤ D + M * ‖r‖ := by
    change ‖y‖ ≤ C * (1 + ‖p‖) at hyp
    dsimp only [D, M]
    nlinarith only [hyp, mul_le_mul_of_nonneg_left hshift hC.le]
  have hεr : D ≤ (D / ε) * ‖r‖ := by
    have hle : ε ≤ ‖r‖ := (lt_of_not_ge hx).le
    calc
      D = (D / ε) * ε := (div_mul_cancel₀ _ hε.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hle (div_nonneg hD hε.le)
  calc
    infDist x (Sol(q)) ≤ dist x z := infDist_le_dist_of_mem hz
    _ ≤ ‖x‖ + ‖z‖ := by rw [dist_eq_norm]; exact norm_sub_le _ _
    _ ≤ D + M * ‖r‖ := by linarith only [hxy, hlarge]
    _ ≤ (M + D / ε) * ‖r‖ := by linarith only [hεr]
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)

/-- Each kernel direction occurs in an affine VI solution ray at some shift. -/
theorem exists_shift_ray_of_mem_kernel (hK : Polyhedral K) (hne : K.Nonempty)
    {d : E} (hd : d ∈ kernel K A) :
    ∃ p : E, d ∈ rayDirections (Sol(p)) := by
  have hd' : IsVariationalInequalitySolution A 0 0 (recessionCone K) d := by
    simpa only [kernel, mem_ofPred_eq, rayDirections_eq_recessionCone hK.convex hK.isClosed hne]
      using hd
  obtain ⟨hdK, hv⟩ := isVariationalInequalitySolution_zero_zero_iff.mp hd'
  have hh₀ := hv 0 (zero_mem_recessionCone K)
  rw [zero_sub, inner_neg_right, neg_nonneg] at hh₀
  have hh₁ := hv (d + d) ((recessionPointedCone K).add_mem hdK hdK)
  rw [add_sub_cancel_right] at hh₁
  have hdz := le_antisymm hh₀ hh₁
  have hpos (v : E) (hv' : v ∈ recessionCone K) : 0 ≤ inner ℝ (A d) v := by
    have hy := hv v hv'
    rwa [inner_sub_right, hdz, sub_zero] at hy
  obtain ⟨B, hB, hBn, hBe⟩ := hK.exists_isCompact_add_recessionCone hne
  have hcont : Continuous (fun y => inner ℝ (A d) y) :=
    continuous_const.inner continuous_id
  obtain ⟨u, hu, hmin⟩ := hB.exists_isMinOn hBn hcont.continuousOn
  have huK : u ∈ K := hBe.symm ▸ Set.mem_add.mpr
    ⟨u, hu, 0, zero_mem_recessionCone K, add_zero _⟩
  refine ⟨-A u, (mem_rayDirections_solutions_iff hK.convex hK.isClosed).mpr
    ⟨u, isVariationalInequalitySolution_zero_zero_iff.mpr ⟨huK, fun _ _ => by simp⟩,
      hd, by simp, fun y hy => ?_⟩⟩
  obtain ⟨b, hb, v, hv', rfl⟩ := Set.mem_add.mp (hBe ▸ hy)
  rw [inner_add_right]
  exact ((isMinOn_iff.mp hmin) b hb).trans (le_add_of_nonneg_right (hpos v hv'))

/-- If one solvable shift has both a bounded solution set and a global natural
residual bound, the polyhedral affine pair is $R_0$. -/
theorem isRZero_of_hasGlobalNaturalErrorBound_of_isBounded (hK : Polyhedral K)
    (hq : q ∈ range K A) (hbd : IsBounded (Sol(q))) (hbound : HasGlobalNaturalErrorBound K A q) :
    IsRZero K A := by
  let _ := FiniteDimensional.completeSpace ℝ E
  obtain ⟨z, hz⟩ := hq
  have hne : K.Nonempty := ⟨z, (isVariationalInequalitySolution_zero_zero_iff.mp hz).1⟩
  obtain ⟨c, hc, hbc⟩ := hbound
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hbd
  have hcl : IsClosed (Sol(q)) :=
    isClosed_setOf_isVariationalInequalitySolution_zero_zero hK.isClosed
      (continuous_const.add A.continuous_of_finiteDimensional).continuousOn
  apply subset_antisymm
  · intro d hd
    obtain ⟨p, hp⟩ := exists_shift_ray_of_mem_kernel hK hne hd
    have hBp : IsBounded (Sol(p)) := by
      refine isBounded_iff_forall_norm_le.mpr ⟨R + c * ‖q - p‖, fun x hx => ?_⟩
      have hzero : Res(p, x) = 0 :=
        (isVariationalInequalitySolution_iff_naturalMap_eq_zero hne hK.isClosed hK.convex).mp hx
      have hshift := norm_naturalMap_add_const_sub_le (q := q - p) (x := x)
        (F := fun y => p + A y) hK.convex hK.isClosed hne
      have he : (fun y => q - p + (p + A y)) = fun y => q + A y := by
        funext y
        abel
      have hr : ‖Res(q, x)‖ ≤ ‖q - p‖ := by simpa only [he, hzero, sub_zero] using hshift
      obtain ⟨y, hy, hdist⟩ := hcl.exists_infDist_eq_dist ⟨z, hz⟩ x
      have hxy := (hbc x).trans (mul_le_mul_of_nonneg_left hr hc.le)
      rw [hdist, dist_eq_norm] at hxy
      have hg := norm_add_le (x - y) y
      rw [sub_add_cancel] at hg
      linarith only [hg, hxy, hR y hy]
    exact mem_singleton_iff.mpr ((isBounded_solutions_iff_no_nonzero_ray hK p A).mp hBp d hp)
  · rw [singleton_subset_iff]
    rw [kernel, mem_ofPred_eq, rayDirections_eq_recessionCone hK.convex hK.isClosed hne]
    exact isVariationalInequalitySolution_zero_zero_iff.mpr
      ⟨zero_mem_recessionCone K, fun _ _ => by simp⟩

end AffineVI
