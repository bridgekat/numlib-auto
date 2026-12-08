import Numlib.Analysis.Convex.Polyhedral.NonnegativeMinimum

/-!
# A compact subset of a nonnegative polyhedron

The point generators form a compact convex hull. The recession directions
are nonnegative, so each feasible point dominates a point of this hull.
-/

namespace ConvexAnalysis

open Set
open scoped Pointwise

/-- Every point of a nonempty nonnegative polyhedron dominates a point
in a common compact subset. -/
theorem Polyhedral.exists_compact_dominating_subset_nonnegative {ι : Type*} [Finite ι]
    {C : Set (ι → ℝ)} (hC : Polyhedral C) (hne : C.Nonempty) (hCpos : C ⊆ Ici 0) :
    ∃ H ⊆ C, IsCompact H ∧ ∀ x ∈ C, ∃ u ∈ H, u ≤ x := by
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
  obtain ⟨u₀, hu₀⟩ : H.Nonempty := by
    obtain ⟨x, hx⟩ := hne
    rw [hdecomp] at hx
    obtain ⟨u, hu, _, _, _⟩ := hx
    exact ⟨u, hu⟩
  have hKpos {d : ι → ℝ} (hd : d ∈ K) : 0 ≤ d := by
    intro i
    by_contra! hi
    have hu : 0 ≤ u₀ i := hCpos (hH hu₀) i
    let t := (u₀ i + 1) / (-d i)
    have ht : 0 ≤ t := div_nonneg (by linarith only [hu]) (neg_nonneg.mpr hi.le)
    have h := hCpos (hadd hu₀ (K.smul_mem ht hd)) i
    change 0 ≤ u₀ i + t * d i at h
    have he : t * d i = -(u₀ i + 1) := by
      dsimp only [t]
      rw [div_mul_eq_mul_div, div_eq_iff (neg_ne_zero.mpr hi.ne)]
      ring
    linarith only [h, he]
  refine ⟨H, hH, P.finite_toSet.isCompact_convexHull ℝ, fun x hx ↦ ?_⟩
  rw [hdecomp] at hx
  obtain ⟨u, hu, d, hd, rfl⟩ := hx
  exact ⟨u, hu, le_add_of_nonneg_right (hKpos hd)⟩

end ConvexAnalysis
