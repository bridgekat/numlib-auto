/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Compactness.SigmaCompact
import Numlib.Analysis.Analytic.Subanalytic

/-!
# Sigma compactness of semianalytic and subanalytic sets
-/

open Set Topology

namespace RealAnalyticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem isSigmaCompact_of_nhds_inter {X : Type*} [TopologicalSpace X]
    [SigmaCompactSpace X] {S : Set X} (h : ∀ x : X, ∃ U ∈ 𝓝 x, IsSigmaCompact (S ∩ U)) :
    IsSigmaCompact S := by
  choose U hU hSU using h
  obtain ⟨I, hI, hcover⟩ := countable_cover_nhds_of_sigmaCompact hU
  have hEq : S = ⋃ x ∈ I, S ∩ U x := by rw [← inter_iUnion₂, hcover, inter_univ]
  rw [hEq]
  exact isSigmaCompact_biUnion hI fun x _ => hSU x

/-- A basic semianalytic piece over an open set is sigma compact. -/
theorem IsBasicSemianalyticOn.isSigmaCompact [LocallyCompactSpace E] [SecondCountableTopology E]
    {U A : Set E} (hA : IsBasicSemianalyticOn U A) (hU : IsOpen U) : IsSigmaCompact A := by
  obtain ⟨eqs, ineqs, heqs, hine, hEq⟩ := hA
  let Z : Set U := ⋂ f ∈ eqs, {x : U | f x = 0}
  let O : Set U := ⋂ f ∈ ineqs, {x : U | 0 < f x}
  have hZ : IsClosed Z := isClosed_biInter fun f hf =>
    isClosed_eq (heqs f hf).continuousOn.domRestrict continuous_const
  have hO : IsOpen O := isOpen_biInter_finset fun f hf =>
    isOpen_lt continuous_const (hine f hf).continuousOn.domRestrict
  let : LocallyCompactSpace U := hU.locallyCompactSpace
  let : LocallyCompactSpace (O ∩ Z : Set U) :=
    IsLocallyClosed.locallyCompactSpace ⟨O, Z, hO, hZ, rfl⟩
  have hsig : IsSigmaCompact (O ∩ Z : Set U) :=
    isSigmaCompact_iff_sigmaCompactSpace.mpr inferInstance
  have hImage : (Subtype.val : U → E) '' (O ∩ Z) = A := by
    ext x
    rw [hEq]
    constructor
    · rintro ⟨⟨y, hy⟩, ⟨hO', hZ'⟩, rfl⟩
      exact ⟨hy, mem_iInter₂.mp hZ', mem_iInter₂.mp hO'⟩
    · rintro ⟨hx, hZ', hO'⟩
      exact ⟨⟨x, hx⟩, ⟨mem_iInter₂.mpr hO', mem_iInter₂.mpr hZ'⟩, rfl⟩
  rw [← hImage]
  exact hsig.image continuous_subtype_val

/-- Semianalytic subsets of finite-dimensional real normed spaces are sigma compact. -/
theorem IsSemianalytic.isSigmaCompact [FiniteDimensional ℝ E] {S : Set E}
    (hS : IsSemianalytic S) : IsSigmaCompact S := by
  apply isSigmaCompact_of_nhds_inter
  intro x
  obtain ⟨U, hU, hxU, C, hC, hEq⟩ := hS x
  refine ⟨U, hU.mem_nhds hxU, ?_⟩
  rw [hEq]
  exact isSigmaCompact_biUnion C.countable_toSet fun A hA => (hC A hA).isSigmaCompact hU

/-- Subanalytic subsets of finite-dimensional real normed spaces are sigma compact. -/
theorem IsSubanalytic.isSigmaCompact [FiniteDimensional ℝ E] {S : Set E}
    (hS : IsSubanalytic S) : IsSigmaCompact S := by
  apply isSigmaCompact_of_nhds_inter
  intro x
  obtain ⟨U, hU, hxU, m, _, A, _, hA, hEq⟩ := hS x
  refine ⟨U, hU.mem_nhds hxU, ?_⟩
  rw [hEq]
  exact hA.isSigmaCompact.image continuous_fst

end RealAnalyticGeometry
