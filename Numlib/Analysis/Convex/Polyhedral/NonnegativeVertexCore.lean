import Numlib.Analysis.Convex.Function.Representation
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Extreme points of a nonnegative convex set

The Minkowski–Klee representation gives a point in the convex hull
of the extreme points below each feasible point.
-/

namespace ConvexAnalysis

open Set
open scoped Pointwise

/-- In a closed nonnegative convex set, every point dominates a point
in the convex hull of the extreme points. -/
theorem exists_convexHull_extremePoints_le_of_subset_nonnegative {ι : Type*} [Finite ι]
    {C : Set (ι → ℝ)} (hC : Convex ℝ C) (hcl : IsClosed C) (hpos : C ⊆ Ici 0)
    {x : ι → ℝ} (hx : x ∈ C) :
    ∃ u ∈ convexHull ℝ (C.extremePoints ℝ), u ≤ x := by
  classical
  let _ := Fintype.ofFinite ι
  have hline : ContainsNoLine C := by
    intro a v hv
    obtain ⟨i, hvi⟩ : ∃ i, v i ≠ 0 := by
      by_contra! hi
      exact hv (funext hi)
    let t := (-a i - 1) / v i
    refine ⟨t, fun hm ↦ ?_⟩
    have h := hpos hm i
    change 0 ≤ a i + t * v i at h
    rw [show t * v i = -a i - 1 from div_mul_cancel₀ _ hvi] at h
    linarith only [h]
  let H := convexHull ℝ (C.extremePoints ℝ)
  let K := PointedCone.hull ℝ (extremeDirections C)
  have hdecomp : C = H + (K : Set (ι → ℝ)) :=
    (convexHullPD_extremePoints_extremeDirections hC hcl hline).symm
  rw [hdecomp] at hx
  obtain ⟨u, hu, d, hd, rfl⟩ := hx
  have hd₀ : 0 ≤ d := by
    intro i
    by_contra! hi
    have huC : u ∈ C := by
      rw [hdecomp]
      simpa using Set.add_mem_add hu K.zero_mem
    let t := (u i + 1) / (-d i)
    have hu₀ : 0 ≤ u i := hpos huC i
    have htu : 0 ≤ t := div_nonneg (by linarith only [hu₀]) (neg_nonneg.mpr hi.le)
    have hmem : u + t • d ∈ C := hdecomp.symm ▸ Set.add_mem_add hu (K.smul_mem htu hd)
    have h := hpos hmem i
    change 0 ≤ u i + t * d i at h
    have he : t * d i = -(u i + 1) := by
      dsimp only [t]
      rw [div_mul_eq_mul_div, div_eq_iff (neg_ne_zero.mpr hi.ne)]
      ring
    linarith only [h, he]
  exact ⟨u, hu, le_add_of_nonneg_right hd₀⟩

end ConvexAnalysis
