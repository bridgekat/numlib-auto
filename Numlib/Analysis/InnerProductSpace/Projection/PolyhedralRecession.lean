/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Calculus.PiecewiseAffine.Polyhedral
import Numlib.Analysis.Convex.Polyhedral.Excess
import Numlib.Analysis.InnerProductSpace.Projection.Polyhedral
import Numlib.Analysis.InnerProductSpace.Projection.Recession

/-!
# Uniform comparison of polyhedral recession projections

On a polyhedral cell, the linear part of the affine projection agrees with the
recession projection on recession directions of that cell. Only a bounded
base of each cell contributes to the difference of the two projections.
-/

open Bornology Filter Set
open scoped Pointwise Topology

namespace ConvexAnalysis.Polyhedral

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The projection onto a nonempty polyhedron differs from the projection onto
its recession cone by a uniformly bounded vector. -/
theorem exists_bound_norm_bestApprox_sub_recession {K : Set E} (hK : Polyhedral K)
    (hne : K.Nonempty) :
    ∃ D ≥ (0 : ℝ), ∀ x, ‖bestApprox K x - bestApprox (recessionCone K) x‖ ≤ D := by
  classical
  let _ := FiniteDimensional.completeSpace ℝ E
  let f := bestApprox K
  let F := bestApprox (recessionCone K)
  have hf := hK.isPiecewiseAffine_bestApprox hne
  obtain ⟨P, _, hP, hpiece⟩ := (isPiecewiseAffine_iff_exists_polyhedralSubdivision hf.1).mp hf
  have hcell (C : P) : ∃ R ≥ (0 : ℝ), ∀ x ∈ C.1, ‖f x - F x‖ ≤ R := by
    obtain ⟨g, _, hg⟩ := hpiece C.1 C.2
    obtain ⟨hC, hCi⟩ := hP.2.1 C.1 C.2
    obtain ⟨B, hB, hBne, heq⟩ :=
      hC.exists_isCompact_add_recessionCone (hCi.mono interior_subset)
    obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hB.isBounded
    obtain ⟨b₀, hb₀⟩ := hBne
    have hR₀ := (norm_nonneg b₀).trans (hR b₀ hb₀)
    refine ⟨2 * R + ‖f 0‖, by positivity, fun x hx ↦ ?_⟩
    obtain ⟨b, hb, d, hd, rfl⟩ := Set.mem_add.mp (heq ▸ hx)
    have hbC : b ∈ C.1 := heq.symm ▸ Set.mem_add.mpr
      ⟨b, hb, 0, zero_mem_recessionCone _, add_zero _⟩
    have hRay (t : ℝ) (ht : 0 ≤ t) : f (b + t • d) = f b + t • g.contLinear d := by
      have htC := add_smul_mem_of_mem_recessionCone hd hbC ht
      change bestApprox K (b + t • d) = bestApprox K b + t • g.contLinear d
      rw [hg hbC, hg htC]
      simp only [congrFun g.decomp (b + t • d), congrFun g.decomp b, Pi.add_apply,
        Function.const_apply, map_add, map_smul]
      abel
    have hdF : g.contLinear d = F d := by
      have ht := tendsto_inv_smul_bestApprox_ray hne hK.isClosed hK.convex b d
      have hlim := ((tendsto_inv_atTop_zero (𝕜 := ℝ)).smul_const (f b)).add
        (tendsto_const_nhds (x := g.contLinear d))
      rw [zero_smul, zero_add] at hlim
      refine tendsto_nhds_unique hlim (ht.congr' ?_)
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht₀
      change t⁻¹ • f (b + t • d) = t⁻¹ • f b + g.contLinear d
      rw [hRay t ht₀.le, smul_add, smul_smul, inv_mul_cancel₀ ht₀.ne', one_smul]
    have hFb : ‖F d - F (b + d)‖ ≤ ‖b‖ := by
      have h := norm_bestApprox_sub_bestApprox_le ⟨0, zero_mem_recessionCone K⟩
        (isClosed_recessionCone hK.isClosed) (convex_recessionCone K) d (b + d)
      change ‖F d - F (b + d)‖ ≤ ‖d - (b + d)‖ at h
      simpa only [show d - (b + d) = -b by abel, norm_neg] using h
    have hb₁ : ‖f b‖ ≤ ‖b‖ + ‖f 0‖ := by
      have h := norm_bestApprox_sub_bestApprox_le hne hK.isClosed hK.convex b 0
      change ‖f b - f 0‖ ≤ ‖b - 0‖ at h
      rw [sub_zero] at h
      have htri := norm_add_le (f b - f 0) (f 0)
      rw [sub_add_cancel] at htri
      linarith only [h, htri]
    rw [show f (b + d) = f b + F d by simpa only [one_smul, hdF] using hRay 1 zero_le_one]
    rw [add_sub_assoc]
    exact (norm_add_le _ _).trans (by linarith only [hFb, hb₁, hR b hb])
  choose R hR hbound using hcell
  refine ⟨∑ C : P, R C, Finset.sum_nonneg fun i _ ↦ hR i, fun x ↦ ?_⟩
  obtain ⟨C, hC, hx⟩ := hP.1 x
  let i : P := ⟨C, hC⟩
  exact (hbound i x hx).trans (Finset.single_le_sum (fun j _ ↦ hR j) (Finset.mem_univ i))

end ConvexAnalysis.Polyhedral
