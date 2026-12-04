/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Analytic.EmbeddedAnalyticCharts
import Numlib.Analysis.Analytic.SemianalyticClosure
import Numlib.Topology.Connected.FiniteCover

/-!
# Finite covers by semianalytic embedded analytic pieces
-/

open RealAnalyticGeometry Set

namespace Set

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A set admits a finite cover by preconnected semianalytic sets with
embedded analytic charts. -/
def HasFiniteEmbeddedAnalyticCover (S : Set E) : Prop :=
  ∃ D : Finset (Set E), (∀ U ∈ D, IsSemianalytic U ∧ IsPreconnected U ∧ IsEmbeddedAnalytic U) ∧
    S = ⋃ U ∈ D, U

/-- A single preconnected semianalytic embedded analytic piece is a finite cover. -/
theorem HasFiniteEmbeddedAnalyticCover.of_piece {S : Set E} (hs : IsSemianalytic S)
    (hp : IsPreconnected S) (ha : IsEmbeddedAnalytic S) : S.HasFiniteEmbeddedAnalyticCover := by
  classical
  refine ⟨{S}, ?_, by simp⟩
  intro U hU
  rw [Finset.mem_singleton.mp hU]
  exact ⟨hs, hp, ha⟩

/-- Every finite embedded analytic cover is a finite preconnected cover. -/
theorem HasFiniteEmbeddedAnalyticCover.hasFinitePreconnectedCover {S : Set E}
    (hS : S.HasFiniteEmbeddedAnalyticCover) : S.HasFinitePreconnectedCover := by
  obtain ⟨D, hD, h⟩ := hS
  exact ⟨D, fun U hU => (hD U hU).2.1, h⟩

/-- Combine finite covers of finitely many sets. -/
theorem HasFiniteEmbeddedAnalyticCover.biUnion_finset {ι : Type*} {I : Finset ι} {S : ι → Set E}
    (h : ∀ i ∈ I, (S i).HasFiniteEmbeddedAnalyticCover) :
    (⋃ i ∈ I, S i).HasFiniteEmbeddedAnalyticCover := by
  classical
  have h' (i : I) := h i.val i.property
  choose D hD he using h'
  refine ⟨I.attach.biUnion D, ?_, ?_⟩
  · intro C hC
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hC
    exact hD i C hi
  · ext x
    simp only [mem_iUnion₂, Finset.mem_biUnion]
    constructor
    · rintro ⟨i, hi, hx⟩
      obtain ⟨C, hC, hxC⟩ := mem_iUnion₂.mp (he ⟨i, hi⟩ ▸ hx)
      exact ⟨C, ⟨⟨i, hi⟩, Finset.mem_attach _ _, hC⟩, hxC⟩
    · rintro ⟨C, ⟨i, _, hi⟩, hxC⟩
      exact ⟨i.val, i.property, (he i).symm ▸ mem_iUnion₂.mpr ⟨C, hi, hxC⟩⟩

/-- An invertible affine chart transports a finite embedded analytic cover. -/
theorem HasFiniteEmbeddedAnalyticCover.image_affine {S : Set E}
    (hS : S.HasFiniteEmbeddedAnalyticCover) (e : E ≃L[ℝ] F) (c : F) :
    ((fun z => e z + c) '' S).HasFiniteEmbeddedAnalyticCover := by
  classical
  obtain ⟨D, hD, hEq⟩ := hS
  let f (z : E) := e z + c
  let g (y : F) := e.symm y + -e.symm c
  have hfg (y : F) : f (g y) = y := by simp [f, g, map_add]
  have hgf (z : E) : g (f z) = z := by simp [f, g, map_add]
  have he (U : Set E) : f '' U = g ⁻¹' U := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      simpa only [mem_preimage, hgf] using hz
    · intro hy
      exact ⟨g y, hy, hfg y⟩
  have hg : AnalyticOnNhd ℝ g univ := (e.symm.toContinuousLinearMap.analyticOnNhd univ).add
    analyticOnNhd_const
  have hf : Continuous f := e.continuous.add continuous_const
  refine ⟨D.image (fun U => f '' U), ?_, ?_⟩
  · intro U hU
    obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hU
    obtain ⟨hs, hp, ha⟩ := hD C hC
    refine ⟨?_, hp.image f hf.continuousOn, ?_⟩
    · rw [he]
      exact hs.preimage hg
    · rw [he]
      exact ha.preimage_affine e.symm (-e.symm c)
  · rw [Finset.set_biUnion_finset_image, hEq, image_iUnion₂]

/-- A compact closure reduces a local finite embedded analytic cover to a
finite cover of the entire set. -/
theorem HasFiniteEmbeddedAnalyticCover.of_isCompact_closure {S : Set E}
    (hS : IsCompact (closure S))
    (h : ∀ x ∈ closure S, ∃ U ∈ nhds x, (S ∩ U).HasFiniteEmbeddedAnalyticCover) :
    S.HasFiniteEmbeddedAnalyticCover := by
  classical
  have h' (x : closure S) := h x.val x.property
  choose U hU hC using h'
  obtain ⟨I, hI⟩ := hS.elim_nhds_subcover'
    (fun x hx => U ⟨x, hx⟩) (fun x hx => hU ⟨x, hx⟩)
  have he : S = ⋃ x ∈ I, S ∩ U x := by
    ext x
    constructor
    · intro hx
      obtain ⟨z, hz, hzx⟩ := mem_iUnion₂.mp (hI (subset_closure hx))
      exact mem_iUnion₂.mpr ⟨z, hz, hx, hzx⟩
    · intro hx
      obtain ⟨z, hz, hxS, hxz⟩ := mem_iUnion₂.mp hx
      exact hxS
  exact he.symm ▸ HasFiniteEmbeddedAnalyticCover.biUnion_finset (fun x _ => hC x)

end Set
