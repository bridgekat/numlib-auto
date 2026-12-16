/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Calculus.PiecewiseAffine.Inverse
import Numlib.Analysis.InnerProductSpace.Projection.Polyhedral
import Numlib.Analysis.Variational.Inequality.Projection

/-!
# Global uniqueness of affine VI solutions

Normal-map fibers encode shifts directly. Natural-map fibers encode shifts
through the linear map $A-I$. On a polyhedron the inverse of a bijective
normal map, composed with the metric projector, is piecewise affine.
-/

open Set ConvexAnalysis

namespace AffineVI

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {K : Set V} (A : V →ₗ[ℝ] V)

/-- The normal map of a linear field on a nonempty polyhedron is piecewise affine. -/
theorem isPiecewiseAffine_normalMap (hK : Polyhedral K) (hne : K.Nonempty) :
    IsPiecewiseAffine (variationalInequalityNormalMap K A) := by
  let L := A.toContinuousLinearMap.toContinuousAffineMap
  let I := (ContinuousLinearMap.id ℝ V).toContinuousAffineMap
  let P := bestApprox K
  have hP : IsPiecewiseAffine P := hK.isPiecewiseAffine_bestApprox hne
  exact ((L.isPiecewiseAffine.comp hP).add I.isPiecewiseAffine).sub hP

/-- The natural map of a linear field on a nonempty polyhedron is piecewise affine. -/
theorem isPiecewiseAffine_naturalMap (hK : Polyhedral K) (hne : K.Nonempty) :
    IsPiecewiseAffine (variationalInequalityNaturalMap K A) := by
  let T := (ContinuousLinearMap.id ℝ V - A.toContinuousLinearMap).toContinuousAffineMap
  let I := (ContinuousLinearMap.id ℝ V).toContinuousAffineMap
  exact I.isPiecewiseAffine.sub ((hK.isPiecewiseAffine_bestApprox hne).comp T.isPiecewiseAffine)

variable (hne : K.Nonempty) (hcl : IsClosed K) (hcv : Convex ℝ K)
include hne hcl hcv

/-- Translating a natural-map fiber by its target identifies it with the affine
VI solution set for the shift $Ar-r$. -/
theorem naturalMap_eq_iff_isSolution (x r : V) :
    variationalInequalityNaturalMap K A (x + r) = r ↔
      IsVariationalInequalitySolution (fun y => (A r - r) + A y) 0 0 K x := by
  let _ := FiniteDimensional.completeSpace ℝ V
  rw [isVariationalInequalitySolution_iff_naturalMap_eq_zero hne hcl hcv]
  simp only [variationalInequalityNaturalMap, map_add]
  have he : x + r - (A x + A r) = x - (A r - r + A x) := by abel
  rw [he, sub_eq_iff_eq_add]
  constructor
  · intro h
    exact sub_eq_zero.mpr (add_right_cancel (h.trans (add_comm _ _)))
  · intro h
    exact (congrArg (fun t : V => t + r) (sub_eq_zero.mp h)).trans (add_comm _ _)

/-- The natural map is bijective if the affine VI is uniquely solvable for shifts in
the range of $A-I$. -/
theorem naturalMap_bijective_of_range_unique
    (hU : ∀ r : V, ∃! x, IsVariationalInequalitySolution
      (fun y => (A r - r) + A y) 0 0 K x) :
    Function.Bijective (variationalInequalityNaturalMap K A) := by
  constructor
  · intro z w he
    let r := variationalInequalityNaturalMap K A z
    have hz : variationalInequalityNaturalMap K A z = r := rfl
    have hw : variationalInequalityNaturalMap K A w = r := he.symm
    have htz := (naturalMap_eq_iff_isSolution A hne hcl hcv (z - r) r).mp
      (by simpa only [sub_add_cancel] using hz)
    have htw := (naturalMap_eq_iff_isSolution A hne hcl hcv (w - r) r).mp
      (by simpa only [sub_add_cancel] using hw)
    have h := congrArg (fun v : V => v + r) ((hU r).unique htz htw)
    simpa only [sub_add_cancel] using h
  · intro r
    obtain ⟨x, hx, -⟩ := hU r
    exact ⟨x + r, (naturalMap_eq_iff_isSolution A hne hcl hcv x r).mpr hx⟩

/-- Global unique solvability implies natural-map bijectivity for every linear map. -/
theorem naturalMap_bijective_of_globally_unique
    (hU : ∀ q : V, ∃! x, IsVariationalInequalitySolution (fun y => q + A y) 0 0 K x) :
    Function.Bijective (variationalInequalityNaturalMap K A) :=
  naturalMap_bijective_of_range_unique A hne hcl hcv fun r => hU (A r - r)

/-- Surjectivity of $I-A$ gives the converse natural-map criterion for global unique solvability. -/
theorem naturalMap_bijective_iff_globally_unique_of_one_sub_surjective
    (hT : Function.Surjective (1 - A : V →ₗ[ℝ] V)) :
    Function.Bijective (variationalInequalityNaturalMap K A) ↔
      ∀ q : V, ∃! x, IsVariationalInequalitySolution (fun y => q + A y) 0 0 K x := by
  refine ⟨?_, naturalMap_bijective_of_globally_unique A hne hcl hcv⟩
  intro hb q
  obtain ⟨r, hr⟩ := hT (-q)
  have he : A r - r = q := by
    change r - A r = -q at hr
    rw [← neg_sub, hr, neg_neg]
  obtain ⟨z, hz⟩ := hb.surjective r
  let x := z - r
  have hxr : x + r = z := sub_add_cancel _ _
  have hs := naturalMap_eq_iff_isSolution A hne hcl hcv
  refine ⟨x, ?_, fun y hy => ?_⟩
  · rw [← he]
    exact (hs x r).mp (hxr ▸ hz)
  · have hy' : IsVariationalInequalitySolution (fun u => (A r - r) + A u) 0 0 K y := by
      rwa [he]
    have hh : y + r = z := hb.injective (((hs y r).mpr hy').trans hz.symm)
    exact add_right_cancel (hh.trans hxr.symm)

omit hcl hcv in
/-- The unique solution of a globally uniquely solvable polyhedral affine VI
is piecewise affine in the shift. -/
theorem exists_isPiecewiseAffine_solutionMap (hK : Polyhedral K)
    (hU : ∀ q : V, ∃! x, IsVariationalInequalitySolution (fun y => q + A y) 0 0 K x) :
    ∃ x : V → V, IsPiecewiseAffine x ∧
      ∀ q, IsVariationalInequalitySolution (fun y => q + A y) 0 0 K (x q) := by
  let _ := FiniteDimensional.completeSpace ℝ V
  let N := variationalInequalityNormalMap K A
  have hNB : Function.Bijective N :=
    (variationalInequalityNormalMap_bijective_iff hne hK.isClosed hK.convex).mpr hU
  obtain ⟨g, hg, -, hgR⟩ := (isPiecewiseAffine_normalMap A hK hne).exists_inverse_of_bijective hNB
  let B := (-ContinuousLinearMap.id ℝ V).toContinuousAffineMap
  let x : V → V := fun q => bestApprox K (g (-q))
  refine ⟨x, (hK.isPiecewiseAffine_bestApprox hne).comp (hg.comp B.isPiecewiseAffine), ?_⟩
  intro q
  have he : variationalInequalityNormalMap K (fun y => q + A y) (g (-q)) = 0 := by
    rw [variationalInequalityNormalMap_add_const]
    change q + N (g (-q)) = 0
    have hh : N (g (-q)) = -q := hgR (-q)
    rw [hh, add_neg_cancel]
  exact ((variationalInequalityNormalMap_eq_zero_iff hne hK.isClosed hK.convex).mp he).1

end AffineVI
