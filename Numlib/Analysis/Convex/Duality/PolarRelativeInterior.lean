/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Convex.Duality.Polar
import Numlib.Analysis.Convex.Set.RelativeInterior

/-!
# The relative interior of the polar of a closed convex cone

A polar vector belongs to the relative interior exactly when its zero face in the
original cone is a subspace.
-/

open Set

namespace ConvexAnalysis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- For a closed convex cone $C$ and a vector $v$ in its polar cone, $v$ is in the relative
interior of the polar cone if and only if $C\cap v^\perp$ is a subspace. In this case the subspace
is the lineality space of $C$. -/
theorem mem_intrinsicInterior_polarCone_iff_exists_submodule [FiniteDimensional ℝ E]
    (C : PointedCone ℝ E) (hc : IsClosed (C : Set E)) {v : E}
    (hv : v ∈ polarCone (innerₗ E) (C : Set E)) :
    v ∈ intrinsicInterior ℝ (polarCone (innerₗ E) (C : Set E)) ↔
      ∃ S : Submodule ℝ E, ((C : Set E) ∩ {d | inner ℝ d v = 0}) = (S : Set E) := by
  let := FiniteDimensional.completeSpace ℝ E
  let N := polarCone (innerₗ E) (C : Set E)
  have hpol (d : E) : d ∈ C ↔ ∀ w ∈ N, inner ℝ d w ≤ 0 := by
    have he := polarCone_polarCone_pointedCone (B := innerₗ E) C hc
    change d ∈ (C : Set E) ↔ _
    rw [← he]
    simp only [N, mem_polarCone, LinearMap.flip_apply, innerₗ_apply_apply]
  constructor
  · intro hri
    refine ⟨C.lineal, ?_⟩
    ext d
    change d ∈ C ∧ inner ℝ d v = 0 ↔ d ∈ C ∧ -d ∈ C
    refine and_congr_right fun hd ↦ ?_
    constructor
    · intro hdv
      refine (hpol (-d)).2 fun w hw ↦ ?_
      have he := eq_zero_of_nonpos_of_mem_relint (φ := (innerₗ E) d) hri
        (fun z hz ↦ (hpol d).1 hd z hz) hdv w hw
      rw [inner_neg_left, innerₗ_apply_apply] at *
      linarith
    · intro hneg
      have h₁ := (hpol d).1 hd v hv
      have h₂ := (hpol (-d)).1 hneg v hv
      rw [inner_neg_left] at h₂
      linarith
  · rintro ⟨S, hS⟩
    by_contra hnot
    have hNC : Convex ℝ N := convex_polarCone _ _
    obtain ⟨g, hmax, w, hw, hne⟩ := (notMem_relint_iff_exists_isMaxOn hNC hv).1 hnot
    have hv₂ : (2 : ℝ) • v ∈ N := by
      intro d hd
      rw [innerₗ_apply_apply, real_inner_smul_right]
      exact mul_nonpos_of_nonneg_of_nonpos (by norm_num) ((hpol d).1 hd v hv)
    have h₀ := hmax 0 (zero_mem_polarCone _ _)
    have h₂ := hmax _ hv₂
    rw [map_zero] at h₀
    rw [map_smul, smul_eq_mul] at h₂
    have hgv : g v = 0 := by linarith
    let d := (InnerProductSpace.toDual ℝ E).symm g
    have hg (u : E) : inner ℝ d u = g u := InnerProductSpace.toDual_symm_apply
    have hd : d ∈ C := by
      refine (hpol d).2 fun u hu ↦ ?_
      rw [hg]
      exact (hmax u hu).trans hgv.le
    have hdS : d ∈ (S : Set E) := by
      rw [← hS]
      exact ⟨hd, (hg v).trans hgv⟩
    have hnegS : -d ∈ (S : Set E) := S.neg_mem hdS
    rw [← hS] at hnegS
    have hcontra := (hpol (-d)).1 hnegS.1 w hw
    rw [inner_neg_left, hg, neg_nonpos] at hcontra
    exact hne (le_antisymm ((hmax w hw).trans hgv.le) hcontra |>.trans hgv.symm)

end ConvexAnalysis
