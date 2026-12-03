/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Analytic.SemianalyticArcs
import Numlib.Analysis.Analytic.SubanalyticResidualBound

/-!
# Curve selection from bounded semianalytic witnesses
-/

open Bornology Filter Set Topology

namespace RealAnalyticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Analytic arcs in bounded semianalytic projection witnesses yield analytic
arcs in the projected subanalytic set. Compactness lifts the given closure
point to a point of the witness closure. -/
theorem IsSubanalyticAt.hasAnalyticArcWithinAt_of_semianalytic {S : Set E} {x : E}
    (hS : IsSubanalyticAt S x) (hx : x ∈ closure S) (hxS : x ∉ S)
    (hselect : ∀ (m : ℕ) (A : Set (E × EuclideanSpace ℝ (Fin m))),
      0 < m → IsBounded A → IsSemianalytic A → ∀ a ∈ closure A, a ∉ A →
        HasAnalyticArcWithinAt A a) : HasAnalyticArcWithinAt S x := by
  obtain ⟨U, hU, hxU, m, hm, A, hAb, hAs, hproj⟩ := hS
  have hxloc : x ∈ closure (S ∩ U) := by
    have hUn : U ∈ 𝓝[S] x := mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hxU)
    rw [mem_closure_iff_nhdsWithin_neBot, nhdsWithin_inter_of_mem' hUn]
    exact mem_closure_iff_nhdsWithin_neBot.mp hx
  have hclosure : closure (S ∩ U) ⊆ Prod.fst '' closure A :=
    closure_minimal (hproj ▸ image_mono subset_closure)
      (hAb.isCompact_closure.image continuous_fst).isClosed
  obtain ⟨a, ha, hax⟩ := hclosure hxloc
  have haA : a ∉ A := fun haA ↦ hxS (show x ∈ S ∩ U from hproj.symm ▸ ⟨a, haA, hax⟩).1
  obtain ⟨ε, hε, γ, hγ, hγa, hmem⟩ := hselect m A hm hAb hAs a ha haA
  refine ⟨ε, hε, fun t ↦ (γ t).1, analyticOnNhd_fst.comp hγ (mapsTo_univ _ _), ?_, ?_⟩
  · exact (congrArg Prod.fst hγa).trans hax
  · intro t ht
    exact (show (γ t).1 ∈ S ∩ U from hproj.symm ▸ ⟨γ t, hmem ht, rfl⟩).1

/-- Planar subanalytic curve selection follows from analytic curve selection
for bounded semianalytic witnesses over the plane. -/
theorem hasPlanarSubanalyticCurveSelection_of_semianalytic
    (hselect : ∀ (m : ℕ) (A : Set ((ℝ × ℝ) × EuclideanSpace ℝ (Fin m))),
      0 < m → IsBounded A → IsSemianalytic A → ∀ a ∈ closure A, a ∉ A →
        HasAnalyticArcWithinAt A a) : HasPlanarSubanalyticCurveSelection := by
  intro S hS hx hxS
  obtain ⟨ε, hε, γ, hγ, hγ0, hmem⟩ :=
    (hS (0, 0)).hasAnalyticArcWithinAt_of_semianalytic hx hxS hselect
  exact ⟨ε, hε, fun t ↦ (γ t).1, fun t ↦ (γ t).2,
    analyticOnNhd_fst.comp hγ (mapsTo_univ _ _), analyticOnNhd_snd.comp hγ (mapsTo_univ _ _),
    congrArg Prod.fst hγ0, congrArg Prod.snd hγ0, fun _ ht ↦ hmem ht⟩

end RealAnalyticGeometry
