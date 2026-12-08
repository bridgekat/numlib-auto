import Numlib.Analysis.Convex.Polyhedral.Defs
import Mathlib.Analysis.Convex.Topology

/-!
# Minimization on nonnegative polyhedra

A continuous coordinatewise nondecreasing function on a nonempty nonnegative
polyhedron attains its minimum on the convex hull of its finite point generators.
-/

namespace ConvexAnalysis

open Set
open scoped Pointwise

/-- A continuous coordinatewise nondecreasing objective on a nonempty nonnegative polyhedron
attains its minimum. Every point of the polyhedron dominates a point in the compact hull of its
Minkowski–Weyl point generators. -/
theorem Polyhedral.exists_isMinOn_of_subset_nonnegative {ι : Type*} [Finite ι]
    {C : Set (ι → ℝ)} (hC : Polyhedral C) (hne : C.Nonempty) (hCpos : C ⊆ Ici 0)
    {f : (ι → ℝ) → ℝ} (hf : ContinuousOn f C) (hmono : MonotoneOn f (Ici 0)) :
    ∃ x ∈ C, IsMinOn f C x := by
  classical
  let _ := Fintype.ofFinite ι
  obtain ⟨P, D, hPD⟩ := hC.finitelyGenerated
  let H := convexHull ℝ (P : Set (ι → ℝ))
  let K := PointedCone.hull ℝ (D : Set (ι → ℝ))
  have hdecomp : C = H + (K : Set (ι → ℝ)) := hPD
  have hadd {u d : ι → ℝ} (hu : u ∈ H) (hd : d ∈ K) : u + d ∈ C := by
    rw [hdecomp]
    exact Set.add_mem_add hu hd
  have hH : H ⊆ C := fun x hx ↦ by simpa using hadd hx K.zero_mem
  obtain ⟨x₀, hx₀⟩ := hne
  have hHne : H.Nonempty := by
    rw [hdecomp] at hx₀
    obtain ⟨u, hu, _, _, _⟩ := hx₀
    exact ⟨u, hu⟩
  have hKpos {d : ι → ℝ} (hd : d ∈ K) : 0 ≤ d := by
    intro i
    by_contra! hi
    obtain ⟨u, hu⟩ := hHne
    have hu₀ : 0 ≤ u i := hCpos (hH hu) i
    let t := (u i + 1) / (-d i)
    have ht : 0 ≤ t := div_nonneg (by linarith only [hu₀]) (neg_nonneg.mpr hi.le)
    have htd : t • d ∈ K := K.smul_mem ht hd
    have h := hCpos (hadd hu htd) i
    change 0 ≤ u i + t * d i at h
    have he : t * d i = -(u i + 1) := by
      have hi' : d i < 0 := hi
      dsimp only [t]
      rw [div_mul_eq_mul_div, div_eq_iff (neg_ne_zero.mpr hi'.ne)]
      ring
    linarith only [h, he]
  have hHc : IsCompact H := P.finite_toSet.isCompact_convexHull ℝ
  obtain ⟨x, hx, hmin⟩ := hHc.exists_isMinOn hHne (hf.mono hH)
  refine ⟨x, hH hx, isMinOn_iff.mpr fun y hy ↦ ?_⟩
  rw [hdecomp] at hy
  obtain ⟨u, hu, d, hd, rfl⟩ := hy
  have hud : u ≤ u + d := le_add_of_nonneg_right (hKpos hd)
  exact (isMinOn_iff.mp hmin u hu).trans (hmono (hCpos (hH hu)) (hCpos (hadd hu hd)) hud)

end ConvexAnalysis
