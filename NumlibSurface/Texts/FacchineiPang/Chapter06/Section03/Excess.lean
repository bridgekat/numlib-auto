/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Numlib.Analysis.Convex.Polyhedral.Excess
import Numlib.Analysis.Variational.Inequality.AffineKernel

/-!
# Excess and Hausdorff distance between finite polyhedral unions

Lemma 6.3.15 of [facchinei2003finite] uses recession directions that have a
feasible ray at some base point. For a finite union of polyhedra these
directions equal the asymptotic cone.
-/

open AffineSpace ConvexAnalysis Filter Metric Set
open scoped Topology

namespace FacchineiPang.Chapter06

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

private theorem rayDirections_eq_asymptoticCone {X : Set E} (hX : PiecewisePolyhedral X) :
    AffineVI.rayDirections X = asymptoticCone ℝ X := by
  refine subset_antisymm ?_ ?_
  · rintro d ⟨x, hx⟩
    have h : Tendsto (fun t : ℝ => t • d + x) atTop (asymptoticNhds ℝ E d) := by
      simpa only [vadd_eq_add, id] using
        (tendsto_id.atTop_smul_const_tendsto_asymptoticNhds d).asymptoticNhds_vadd_const x
    apply h.frequently
    apply Eventually.frequently
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    simpa only [add_comm] using hx t ht
  · intro d hd
    obtain ⟨_, _, _, hray⟩ := hX.exists_bounded_base_asymptoticCone
    obtain ⟨b, _, hb⟩ := hray d hd
    exact ⟨b, hb⟩

/-- Lemma 6.3.15 of [facchinei2003finite]. The directed excess is finite exactly
under recession direction inclusion, and the Hausdorff distance is finite
exactly under equality of the recession direction sets. -/
theorem lemma_6_3_15 {X Y : Set E} (hX : PiecewisePolyhedral X) (hY : PiecewisePolyhedral Y)
    (hneX : X.Nonempty) (hneY : Y.Nonempty) :
    ((⨆ x ∈ X, infEDist x Y) ≠ ⊤ ↔ AffineVI.rayDirections X ⊆ AffineVI.rayDirections Y) ∧
    (hausdorffEDist X Y ≠ ⊤ ↔ AffineVI.rayDirections X = AffineVI.rayDirections Y) := by
  rw [rayDirections_eq_asymptoticCone hX, rayDirections_eq_asymptoticCone hY]
  refine ⟨?_, hX.hausdorffEDist_ne_top_iff_asymptoticCone_eq hY hneX hneY⟩
  rw [← hX.bounded_infDist_iff_asymptoticCone_subset hY hneY]
  constructor
  · intro h
    refine ⟨(⨆ x ∈ X, infEDist x Y).toReal, fun x hx => ?_⟩
    exact ENNReal.toReal_mono h (le_iSup₂ (f := fun y _ => infEDist y Y) x hx)
  · rintro ⟨R, hR⟩
    have hR₀ : 0 ≤ R := by
      obtain ⟨x, hx⟩ := hneX
      exact infDist_nonneg.trans (hR x hx)
    refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := R)) (iSup₂_le fun x hx => ?_)
    exact (ENNReal.le_ofReal_iff_toReal_le (infEDist_ne_top hneY) hR₀).mpr (hR x hx)

end FacchineiPang.Chapter06
