/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Convex.Polyhedral.Piecewise
import Numlib.Analysis.Convex.Polyhedral.Recession
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Finite excess between piecewise polyhedral sets

Each nonempty polyhedral piece decomposes into a compact base and a
recession cone. For a finite union these cones describe the asymptotic
directions. Directed excess is finite exactly when the directions of the
first set are among those of the second set.
-/

open AffineSpace Bornology Filter Metric Set
open scoped Pointwise Topology

namespace ConvexAnalysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X Y : Set E}

/-- Every nonempty polyhedron is the sum of a compact set and its recession cone. -/
theorem Polyhedral.exists_isCompact_add_recessionCone (hX : Polyhedral X) (hne : X.Nonempty) :
    ∃ B : Set E, IsCompact B ∧ B.Nonempty ∧ X = B + recessionCone X := by
  obtain ⟨P, D, hPD⟩ := hX.finitelyGenerated
  let B := convexHull ℝ (P : Set E)
  have he := recessionCone_of_finitelyGenerated hPD hne
  have hX' : X = B + recessionCone X := by rwa [he]
  obtain ⟨x, hx⟩ := hne
  rw [hX'] at hx
  obtain ⟨b, hb, -, -, -⟩ := Set.mem_add.mp hx
  exact ⟨B, P.finite_toSet.isCompact_convexHull (𝕜 := ℝ), ⟨b, hb⟩, hX'⟩

/-- One norm bound suffices for base points of all pieces in a finite union.
Every point splits as such a base point plus an asymptotic direction. Each
asymptotic direction has an entire ray starting at such a base point. -/
theorem PiecewisePolyhedral.exists_bounded_base_asymptoticCone (hX : PiecewisePolyhedral X) :
    ∃ R ≥ (0 : ℝ),
      (∀ x ∈ X, ∃ b d, ‖b‖ ≤ R ∧ d ∈ asymptoticCone ℝ X ∧ x = b + d) ∧
      (∀ d ∈ asymptoticCone ℝ X, ∃ b, ‖b‖ ≤ R ∧ ∀ t : ℝ, 0 ≤ t → b + t • d ∈ X) := by
  obtain ⟨n, C, hC, rfl⟩ := hX
  let I := {i : Fin n // (C i).Nonempty}
  have hB (i : I) : ∃ B : Set E, IsCompact B ∧ B.Nonempty ∧
      C i.1 = B + recessionCone (C i.1) :=
    (hC i.1).exists_isCompact_add_recessionCone i.2
  choose B hcompact hne heq using hB
  have hH : IsCompact (⋃ i : I, B i) := isCompact_iUnion fun i => hcompact i
  obtain ⟨R₀, hR₀⟩ := isBounded_iff_forall_norm_le.mp hH.isBounded
  let R := max 0 R₀
  have hR (i : I) (b : E) (hb : b ∈ B i) : ‖b‖ ≤ R :=
    (hR₀ b (mem_iUnion.mpr ⟨i, hb⟩)).trans (le_max_right _ _)
  refine ⟨R, le_max_left _ _, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, hxi⟩ := mem_iUnion.mp hx
    let j : I := ⟨i, ⟨x, hxi⟩⟩
    have hm : x ∈ B j + recessionCone (C i) := heq j ▸ hxi
    obtain ⟨b, hb, d, hd, rfl⟩ := Set.mem_add.mp hm
    exact ⟨b, d, hR j b hb,
      asymptoticCone_mono (subset_iUnion C i) (recessionCone_subset_asymptoticCone j.2 hd), rfl⟩
  · intro d hd
    rw [asymptoticCone_iUnion_of_finite] at hd
    obtain ⟨i, hdi⟩ := mem_iUnion.mp hd
    let j : I := ⟨i, (mem_asymptoticCone_iff.mp hdi).exists⟩
    obtain ⟨b, hb⟩ := hne j
    have hbC : b ∈ C i := (heq j).symm ▸ Set.mem_add.mpr
      ⟨b, hb, 0, zero_mem_recessionCone _, add_zero _⟩
    have hdC : d ∈ recessionCone (C i) :=
      asymptoticCone_subset_recessionCone (hC i).convex (hC i).isClosed hdi
    exact ⟨b, hR j b hb, fun t ht => mem_iUnion.mpr ⟨i, hdC b hbC t ht⟩⟩

omit [FiniteDimensional ℝ E] in
private theorem mem_asymptoticCone_of_ray_bounded_dist {d b : E} {R : ℝ}
    (h : ∀ t : ℝ, 0 ≤ t → ∃ y ∈ Y, ‖y - (b + t • d)‖ ≤ R) :
    d ∈ asymptoticCone ℝ Y := by
  have h' (t : ℝ) : ∃ y ∈ Y, ‖y - (b + (max t 0) • d)‖ ≤ R := h _ (le_max_right _ _)
  choose y hy hdist using h'
  let e (t : ℝ) := y t - (b + (max t 0) • d)
  have ht : Tendsto (fun t : ℝ => t⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hsmall : Tendsto (fun t : ℝ => t⁻¹ • e t) atTop (𝓝 (0 : E)) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (g := fun t : ℝ => t⁻¹ * R)
      (Eventually.of_forall fun _ => norm_nonneg _) ?_ ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t htn
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr htn)]
      exact mul_le_mul_of_nonneg_left (hdist t) (inv_nonneg.mpr htn)
    · simpa only [zero_mul] using ht.mul_const R
  have hlim : Tendsto (fun t : ℝ => t⁻¹ • y t) atTop (𝓝 d) := by
    have hbase : Tendsto (fun t : ℝ => t⁻¹ • b + d) atTop (𝓝 d) := by
      simpa only [zero_smul, zero_add] using (ht.smul_const b).add tendsto_const_nhds
    have hsum : Tendsto (fun t : ℝ => t⁻¹ • e t + (t⁻¹ • b + d)) atTop (𝓝 d) := by
      simpa only [zero_add] using hsmall.add hbase
    refine hsum.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht₀
    change t⁻¹ • (y t - (b + max t 0 • d)) + (t⁻¹ • b + d) = t⁻¹ • y t
    rw [max_eq_left ht₀.le, smul_sub, smul_add, inv_smul_smul₀ ht₀.ne', sub_add_cancel]
  have hY : Tendsto y atTop (asymptoticNhds ℝ E d) := by
    refine (tendsto_id.atTop_smul_nhds_tendsto_asymptoticNhds hlim).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht₀
    exact smul_inv_smul₀ ht₀.ne' _
  exact (mem_asymptoticCone_iff.mpr (hY.frequently (Eventually.of_forall hy).frequently))

/-- For finite unions of polyhedra, bounded directed excess is equivalent to
inclusion of asymptotic directions. -/
theorem PiecewisePolyhedral.bounded_infDist_iff_asymptoticCone_subset
    (hX : PiecewisePolyhedral X) (hY : PiecewisePolyhedral Y) (hneY : Y.Nonempty) :
    (∃ R : ℝ, ∀ x ∈ X, infDist x Y ≤ R) ↔ asymptoticCone ℝ X ⊆ asymptoticCone ℝ Y := by
  obtain ⟨RX, _, hsplit, hrayX⟩ := hX.exists_bounded_base_asymptoticCone
  obtain ⟨RY, _, _, hrayY⟩ := hY.exists_bounded_base_asymptoticCone
  constructor
  · rintro ⟨R, hR⟩ d hd
    obtain ⟨b, -, hb⟩ := hrayX d hd
    refine mem_asymptoticCone_of_ray_bounded_dist (R := R + 1) (b := b) fun t ht => ?_
    obtain ⟨y, hy, hdist⟩ := (infDist_lt_iff hneY).mp
      ((hR _ (hb t ht)).trans_lt (lt_add_one _))
    exact ⟨y, hy, by simpa only [dist_comm (b + t • d) y, dist_eq_norm] using hdist.le⟩
  · intro h
    refine ⟨RX + RY, fun x hx => ?_⟩
    obtain ⟨u, d, hu, hd, rfl⟩ := hsplit x hx
    obtain ⟨v, hv, hvd⟩ := hrayY d (h hd)
    have hy : v + d ∈ Y := by simpa only [one_smul] using hvd 1 zero_le_one
    calc
      infDist (u + d) Y ≤ dist (u + d) (v + d) := infDist_le_dist_of_mem hy
      _ = ‖u - v‖ := by rw [dist_eq_norm, add_sub_add_right_eq_sub]
      _ ≤ RX + RY := (norm_sub_le _ _).trans (add_le_add hu hv)

/-- On nonempty finite unions of polyhedra, finite Hausdorff distance is
equivalent to equality of the asymptotic direction sets. -/
theorem PiecewisePolyhedral.hausdorffEDist_ne_top_iff_asymptoticCone_eq
    (hX : PiecewisePolyhedral X) (hY : PiecewisePolyhedral Y)
    (hneX : X.Nonempty) (hneY : Y.Nonempty) :
    hausdorffEDist X Y ≠ ⊤ ↔ asymptoticCone ℝ X = asymptoticCone ℝ Y := by
  constructor
  · intro h
    refine subset_antisymm ?_ ?_
    · refine (hX.bounded_infDist_iff_asymptoticCone_subset hY hneY).mp
        ⟨(hausdorffEDist X Y).toReal, fun x hx => ?_⟩
      exact ENNReal.toReal_mono h (infEDist_le_hausdorffEDist_of_mem hx)
    · have h' : hausdorffEDist Y X ≠ ⊤ := by rwa [hausdorffEDist_comm]
      refine (hY.bounded_infDist_iff_asymptoticCone_subset hX hneX).mp
        ⟨(hausdorffEDist Y X).toReal, fun y hy => ?_⟩
      exact ENNReal.toReal_mono h' (infEDist_le_hausdorffEDist_of_mem hy)
  · intro h
    obtain ⟨R, hR⟩ := (hX.bounded_infDist_iff_asymptoticCone_subset hY hneY).mpr h.le
    obtain ⟨S, hS⟩ := (hY.bounded_infDist_iff_asymptoticCone_subset hX hneX).mpr h.ge
    apply ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := max R S))
    have hpos : 0 ≤ max R S := by
      obtain ⟨x, hx⟩ := hneX
      exact infDist_nonneg.trans ((hR x hx).trans (le_max_left _ _))
    apply hausdorffEDist_le_of_infEDist
    · intro x hx
      exact (ENNReal.le_ofReal_iff_toReal_le (infEDist_ne_top hneY) hpos).mpr
        ((hR x hx).trans (le_max_left _ _))
    · intro y hy
      exact (ENNReal.le_ofReal_iff_toReal_le (infEDist_ne_top hneX) hpos).mpr
        ((hS y hy).trans (le_max_right _ _))

end ConvexAnalysis
