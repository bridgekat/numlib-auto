/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Convex.Extreme
import Numlib.Analysis.Convex.Cone.InnerDual
import Numlib.Analysis.Variational.Inequality.AffineKernel

/-!
# Interior of the affine VI kernel dual

For a closed convex feasible set, an extreme point forces absence of lines.
Absence of lines is equivalent to salience of the ray directions and implies
nonempty interior of the duals of the ray directions and of the kernel.
-/

open ConvexAnalysis Set

namespace AffineVI

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- For a closed convex feasible set, an extreme point excludes lines. Absence of
lines is equivalent to absence of opposite nonzero ray directions, and guarantees
nonempty interiors for both the dual of the ray directions and the kernel dual. -/
theorem kernelDual_interior_nonempty_conditions {K : Set V} (hK : Convex ℝ K) (hcl : IsClosed K)
    (A : V →ₗ[ℝ] V) :
    let e := (K.extremePoints ℝ).Nonempty
    let l := ¬ ∃ x d : V, d ≠ 0 ∧ ∀ t : ℝ, x + t • d ∈ K
    let p := ∀ d ∈ rayDirections K, -d ∈ rayDirections K → d = 0
    let w := (interior (PointedCone.dual (innerₗ V) (rayDirections K) : Set V)).Nonempty
    let u := (interior (PointedCone.dual (innerₗ V) (kernel K A) : Set V)).Nonempty
    (e → l) ∧ (l ↔ p) ∧ (p → w) ∧ (w → u) := by
  dsimp only
  have hlast :
      (interior (PointedCone.dual (innerₗ V) (rayDirections K) : Set V)).Nonempty →
        (interior (PointedCone.dual (innerₗ V) (kernel K A) : Set V)).Nonempty :=
    fun h => h.mono (interior_mono (PointedCone.dual_anti fun d hd =>
      (isVariationalInequalitySolution_zero_zero_iff.mp hd).1))
  by_cases hne : K.Nonempty
  · rw [rayDirections_eq_recessionCone hK hcl hne]
    refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_⟩
    · rintro ⟨x, hx⟩ ⟨y, d, hdn, hy⟩
      obtain ⟨hxK, hxext⟩ := mem_extremePoints_iff_forall_segment.mp hx
      have hr : d ∈ recessionCone K := mem_recessionCone_of_exists_ray hK hcl ⟨y, fun t _ => hy t⟩
      have hn : -d ∈ recessionCone K := mem_recessionCone_of_exists_ray hK hcl
        ⟨y, fun t _ => by simpa only [smul_neg, neg_smul] using hy (-t)⟩
      have hseg : x ∈ segment ℝ (x + d) (x + -d) := by
        refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
        rw [smul_add, smul_add, smul_neg]
        have hmid : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • x = x := by
          rw [← add_smul, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, one_smul]
        exact (show (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • d +
            ((1 / 2 : ℝ) • x + -((1 / 2 : ℝ) • d)) =
            (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • x by abel).trans hmid
      rcases hxext _ (add_mem_of_mem_recessionCone hr hxK)
          _ (add_mem_of_mem_recessionCone hn hxK) hseg with he | he
      · exact hdn (add_left_cancel (he.trans (add_zero x).symm))
      · exact hdn (neg_eq_zero.mp (add_left_cancel (he.trans (add_zero x).symm)))
    · intro hl d hd hn
      by_contra hdn
      obtain ⟨x, hx⟩ := hne
      refine hl ⟨x, d, hdn, fun t => ?_⟩
      rcases le_total 0 t with ht | ht
      · exact add_smul_mem_of_mem_recessionCone hd hx ht
      · simpa only [neg_smul, smul_neg, neg_neg] using
          add_smul_mem_of_mem_recessionCone hn hx (neg_nonneg.mpr ht)
    · rintro hp ⟨x, d, hdn, hx⟩
      exact hdn (hp d (mem_recessionCone_of_exists_ray hK hcl ⟨x, fun t _ => hx t⟩)
        (mem_recessionCone_of_exists_ray hK hcl
          ⟨x, fun t _ => by simpa only [smul_neg, neg_smul] using hx (-t)⟩))
    · intro hp
      apply (recessionPointedCone K).salient_iff_interior_nonempty_innerDual
        (isClosed_recessionCone hcl) |>.mp
      exact fun d hd hdn hn => hdn (hp d hd hn)
    · rw [← rayDirections_eq_recessionCone hK hcl hne]
      exact hlast
  · have hr : rayDirections K = ∅ := by
      ext d
      refine ⟨?_, False.elim⟩
      rintro ⟨x, hx⟩
      exact hne ⟨x + (0 : ℝ) • d, hx 0 le_rfl⟩
    have hl : ¬ ∃ x d : V, d ≠ 0 ∧ ∀ t : ℝ, x + t • d ∈ K := by
      rintro ⟨x, d, _, hx⟩
      exact hne ⟨x + (0 : ℝ) • d, hx 0⟩
    refine ⟨fun _ => hl, ⟨fun _ => ?_, fun _ => hl⟩, fun _ => ?_, hlast⟩
    · simp [hr]
    · simp [hr]

end AffineVI
