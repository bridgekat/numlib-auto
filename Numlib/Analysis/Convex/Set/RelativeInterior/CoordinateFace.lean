/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Convex.Set.RelativeInterior

/-!
# Coordinate faces of nonnegative affine sections

The positive support of a nonnegative point determines a face of its nonnegative affine section.
A neighborhood of that point in the face's affine hull stays positive on the support.
-/

open Set Filter Topology

namespace AffineSubspace

/-- A nonnegative point of an affine subspace belongs to the relative interior of the
part of its nonnegative section supported on the positive coordinates of that point. -/
theorem mem_intrinsicInterior_nonnegative_support {ι : Type*} [Finite ι]
    (M : AffineSubspace ℝ (ι → ℝ)) {x : ι → ℝ} (hx : x ∈ M) (hx₀ : 0 ≤ x) :
    x ∈ intrinsicInterior ℝ {y ∈ (M : Set (ι → ℝ)) | 0 ≤ y ∧ ∀ i, x i = 0 → y i = 0} := by
  classical
  let := Fintype.ofFinite ι
  let J : AffineSubspace ℝ (ι → ℝ) :=
    { carrier := {y ∈ (M : Set (ι → ℝ)) | ∀ i, x i = 0 → y i = 0}
      smul_vsub_vadd_mem' := by
        intro a p q r hp hq hr
        refine ⟨M.smul_vsub_vadd_mem a hp.1 hq.1 hr.1, fun i hi => ?_⟩
        simp [vsub_eq_sub, vadd_eq_add, hp.2 i hi, hq.2 i hi, hr.2 i hi] }
  let F : Set (ι → ℝ) := {y ∈ (M : Set (ι → ℝ)) | 0 ≤ y ∧ ∀ i, x i = 0 → y i = 0}
  have hxF : x ∈ F := ⟨hx, hx₀, fun _ => id⟩
  have hspan : affineSpan ℝ F ≤ J := affineSpan_le.2 (fun _ hy => ⟨hy.1, hy.2.2⟩)
  let I := {i : ι // 0 < x i}
  let O : Set (ι → ℝ) := ⋂ i : I, {y | 0 < y i}
  have hO : IsOpen O := isOpen_iInter_of_finite fun i =>
    isOpen_lt continuous_const (continuous_apply i.1)
  have hxO : x ∈ O := mem_iInter.mpr fun i => i.2
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hO.mem_nhds hxO)
  refine ConvexAnalysis.mem_intrinsicInterior_iff.mpr
    ⟨subset_affineSpan ℝ F hxF, ε, hε, fun y hySpan hyd => ?_⟩
  have hyJ : y ∈ J := hspan hySpan
  have hyO : y ∈ O := hball hyd
  refine ⟨hyJ.1, fun i => ?_, hyJ.2⟩
  rcases lt_or_eq_of_le (hx₀ i) with hi | hi
  · exact le_of_lt (mem_iInter.mp hyO ⟨i, hi⟩ : 0 < y i)
  · simpa only [hyJ.2 i hi.symm, Pi.zero_apply] using (le_refl (0 : ℝ))

end AffineSubspace
