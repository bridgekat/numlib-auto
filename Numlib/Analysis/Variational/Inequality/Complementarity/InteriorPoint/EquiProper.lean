/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Complementarity.InteriorPoint.Bounds
import Mathlib.Analysis.Convex.Topology

/-!
# Properness for equi-monotone implicit complementarity fields

An open interior field gives nearby positive comparison points in the
same fibers. Equi-monotonicity then bounds both complementary variables
on compact output sets.
-/

open Set Filter Metric Bornology Topology
open scoped Topology RealInnerProductSpace

namespace Complementarity.InteriorPoint

variable {ι Z W : Type*} [Fintype ι]
local notation "V" => EuclideanSpace ℝ ι
local notation "E" => V × V × Z
local notation "D" => domain ι Z

/-- The field values attained by strictly positive complementary pairs. -/
def positiveFieldRange [TopologicalSpace Z] (H : E → W) : Set W :=
  H '' interior D

/-- The nonnegative product target whose field component is attained
by a strictly positive pair. -/
def relativeTarget [TopologicalSpace Z] (H : E → W) : Set (V × W) :=
  nonnegOrthant ι ×ˢ positiveFieldRange H

/-- The positive product part of the relative target. -/
def positiveTarget [TopologicalSpace Z] (H : E → W) : Set (V × W) :=
  interior (nonnegOrthant ι) ×ˢ positiveFieldRange H

section Properness

variable [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [NormedAddCommGroup W]

omit [NormedSpace ℝ Z] [FiniteDimensional ℝ Z] in
/-- Free-block boundedness over compact subsets of the specified field target. -/
def IsFreeBlockCoerciveOver (H : E → W) (S : Set W) : Prop :=
  ∀ (K : Set W), IsCompact K → K ⊆ S → ∀ R : ℝ,
    IsBounded {p ∈ pairDomain (nonnegPairs ι) | ‖(p.1, p.2.1)‖ ≤ R ∧ H p ∈ K}

omit [NormedSpace ℝ Z] [FiniteDimensional ℝ Z] in
/-- Free-block coercivity supplies the local bounds over every field target. -/
theorem IsFreeBlockCoerciveOn.isFreeBlockCoerciveOver {H : E → W} {S : Set W}
    (h : IsFreeBlockCoerciveOn H (nonnegPairs ι)) : IsFreeBlockCoerciveOver H S := by
  intro K hK _ R
  obtain ⟨M, hM⟩ := hK.isBounded.exists_norm_le
  exact (h (max R M)).subset fun p hp =>
    ⟨hp.1, hp.2.1.trans (le_max_left _ _), (hM _ hp.2.2).trans (le_max_right _ _)⟩

omit [NormedSpace ℝ Z] [FiniteDimensional ℝ Z] in
private theorem norm_pair_le_of_comparison {H : E → W} {p a : E} {δ M L : ℝ}
    (hm : IsEquiMonotoneOn H (nonnegPairs ι))
    (hp : p ∈ D) (ha : a ∈ D) (he : H p = H a)
    (hδ : 0 < δ) (hx : ∀ i, δ ≤ a.1 i) (hy : ∀ i, δ ≤ a.2.1 i)
    (hL : ‖a‖ ≤ L) (hM : ‖interiorMap H p‖ ≤ M) :
    ‖(p.1, p.2.1)‖ ≤ ‖(WithLp.toLp 2 (fun _ : ι => (L ^ 2 + Fintype.card ι * M) / δ) : V)‖ := by
  have hmono := hm (p := p) (q := a) ⟨hp.1, hp.2.1⟩ ⟨ha.1, ha.2.1⟩ he
  have hpp : ⟪p.1, p.2.1⟫ ≤ Fintype.card ι * M := inner_le_card_mul_of_coordProduct_le fun i =>
    (le_abs_self _).trans ((PiLp.norm_apply_le (interiorMap H p).1 i).trans
      ((le_max_left _ _).trans hM))
  have hax : ‖a.1‖ ≤ L := (le_max_left _ _).trans hL
  have hay : ‖a.2.1‖ ≤ L := (le_max_left _ _).trans ((le_max_right _ _).trans hL)
  have haa : ⟪a.1, a.2.1⟫ ≤ L ^ 2 := (real_inner_le_norm _ _).trans
    (by simpa only [pow_two] using
      mul_le_mul hax hay (norm_nonneg _) ((norm_nonneg a.1).trans hax))
  apply norm_pair_le_of_nonneg_cross_bound hp.1 hp.2.1 hδ hy hx
  simp only [inner_sub_left, inner_sub_right] at hmono
  rw [real_inner_comm a.1 p.2.1]
  linarith only [hmono, hpp, haa]

omit [NormedSpace ℝ Z] [FiniteDimensional ℝ Z] in
private theorem exists_positive_comparisons {H : E → W}
    (ho : IsOpenMap ((interior D).domRestrict H)) {a : E} (ha : a ∈ interior D) :
    ∃ δ > (0 : ℝ), ∃ L : ℝ, ∃ N ∈ 𝓝 (H a), ∀ b ∈ N,
      ∃ r ∈ D, H r = b ∧ ‖r‖ ≤ L ∧ (∀ i, δ ≤ r.1 i) ∧ (∀ i, δ ≤ r.2.1 i) := by
  have ha' := mem_interior_domain_iff.mp ha
  obtain ⟨ε, hε, hlow⟩ := exists_pos_le_coordinates ha'.1 ha'.2
  let δ := ε / 2
  have hδ : 0 < δ := half_pos hε
  let P : Set ↥(interior D) := Subtype.val ⁻¹' ball a δ
  have hP : IsOpen P := isOpen_ball.preimage continuous_subtype_val
  have haP : (⟨a, ha⟩ : ↥(interior D)) ∈ P := by
    change dist a a < δ
    rwa [dist_self]
  let N := (interior D).domRestrict H '' P
  have hN : N ∈ 𝓝 (H a) := (ho P hP).mem_nhds ⟨⟨a, ha⟩, haP, rfl⟩
  refine ⟨δ, hδ, ‖a‖ + δ, N, hN, ?_⟩
  rintro b ⟨r, hr, hrH⟩
  have hrd : ‖r.1 - a‖ < δ := by
    simpa only [P, mem_preimage, mem_ball, dist_eq_norm] using hr
  refine ⟨r.1, interior_subset r.2, hrH, ?_, ?_, ?_⟩
  · have htri := norm_add_le (r.1 - a) a
    rw [sub_add_cancel] at htri
    linarith only [htri, hrd]
  · intro i
    have hi : |r.1.1 i - a.1 i| ≤ ‖r.1 - a‖ :=
      (PiLp.norm_apply_le (r.1 - a).1 i).trans (le_max_left ‖(r.1 - a).1‖ ‖(r.1 - a).2‖)
    have hxi := (abs_le.mp (hi.trans hrd.le)).1
    dsimp [δ] at hxi ⊢
    linarith only [hxi, (hlow i).1]
  · intro i
    have hi : |r.1.2.1 i - a.2.1 i| ≤ ‖r.1 - a‖ :=
      (PiLp.norm_apply_le (r.1 - a).2.1 i).trans
        ((le_max_left ‖(r.1 - a).2.1‖ ‖(r.1 - a).2.2‖).trans
          (le_max_right ‖(r.1 - a).1‖ ‖(r.1 - a).2‖))
    have hyi := (abs_le.mp (hi.trans hrd.le)).1
    dsimp [δ] at hyi ⊢
    linarith only [hyi, (hlow i).2]

/-- Compact free-block bounds over the positive field range suffice for
relative properness of an equi-monotone field with an open positive restriction. -/
theorem IsEquiMonotoneOn.isProperOver_of_isFreeBlockCoerciveOver {H : E → W}
    (hm : IsEquiMonotoneOn H (nonnegPairs ι))
    (hz : IsFreeBlockCoerciveOver H (positiveFieldRange H)) (hH : ContinuousOn H D)
    (ho : IsOpenMap ((interior D).domRestrict H)) :
    IsProperOver ((domain ι Z).domRestrict (interiorMap H)) (relativeTarget H) := by
  intro K hKsub hK
  rw [IsEmbedding.subtypeVal.isCompact_iff]
  let A := Subtype.val '' (((domain ι Z).domRestrict (interiorMap H)) ⁻¹' K)
  have hclosed : IsClosed A :=
    isClosed_domain.isClosedMap_subtype_val _
      (hK.isClosed.preimage (continuousOn_interiorMap hH).domRestrict)
  refine Metric.isCompact_iff_isClosed_bounded.mpr ⟨hclosed, ?_⟩
  rw [isBounded_iff_forall_norm_le]
  by_contra! hn
  choose p hp hpn using fun k : ℕ => hn (k : ℝ)
  have hpD (k : ℕ) : p k ∈ D := by
    rcases hp k with ⟨u, _, hEq⟩
    exact hEq ▸ u.2
  have hpK (k : ℕ) : interiorMap H (p k) ∈ K := by
    rcases hp k with ⟨u, hu, hEq⟩
    change interiorMap H u.1 ∈ K at hu
    exact hEq ▸ hu
  obtain ⟨b, hb, φ, hφ, hφt⟩ := hK.tendsto_subseq hpK
  obtain ⟨a, ha, hea⟩ := (hKsub hb).2
  obtain ⟨δ, hδ, L, N, hN, hcompare⟩ := exists_positive_comparisons ho ha
  have hcts : Continuous (Prod.snd : V × W → W) := continuous_snd
  have htarg : Tendsto (fun k => H (p (φ k))) atTop (𝓝 b.2) :=
    (hcts.tendsto b).comp hφt
  obtain ⟨M, hM⟩ := hK.isBounded.exists_norm_le
  let B : ℝ := ‖(WithLp.toLp 2 (fun _ : ι => (L ^ 2 + Fintype.card ι * M) / δ) : V)‖
  have hxy : ∀ᶠ k in atTop, ‖((p (φ k)).1, (p (φ k)).2.1)‖ ≤ B := by
    filter_upwards [htarg.eventually (hea ▸ hN)] with k hk
    obtain ⟨r, hr, hrH, hrL, hx, hy⟩ := hcompare _ hk
    exact norm_pair_le_of_comparison hm (hpD _) hr hrH.symm hδ hx hy hrL
      (hM _ (hpK _))
  have hKS : Set.image Prod.snd K ⊆ positiveFieldRange H := by
    rintro _ ⟨q, hq, rfl⟩
    exact (hKsub hq).2
  obtain ⟨C, hC⟩ := (hz _ (hK.image continuous_snd) hKS B).exists_norm_le
  have hevent : ∀ᶠ k in atTop, ‖p (φ k)‖ ≤ C := hxy.mono fun k hk =>
    hC _ ⟨⟨(hpD _).1, (hpD _).2.1⟩, hk, ⟨_, hpK _, rfl⟩⟩
  have hnorm : Tendsto (fun k => ‖p k‖) atTop atTop :=
    tendsto_atTop_mono (fun k => (hpn k).le) tendsto_natCast_atTop_atTop
  have hlarge := (hnorm.comp hφ.tendsto_atTop).eventually_ge_atTop (C + 1)
  obtain ⟨k, hkc, hkl⟩ := (hevent.and hlarge).exists
  change C + 1 ≤ ‖p (φ k)‖ at hkl
  linarith only [hkc, hkl]

/-- An equi-monotone field with free-block coercivity and an open
positive restriction makes the interior-point map proper over the
relative target. -/
theorem IsEquiMonotoneOn.isProperOver_of_isOpenMap {H : E → W}
    (hm : IsEquiMonotoneOn H (nonnegPairs ι))
    (hz : IsFreeBlockCoerciveOn H (nonnegPairs ι)) (hH : ContinuousOn H D)
    (ho : IsOpenMap ((interior D).domRestrict H)) :
    IsProperOver ((domain ι Z).domRestrict (interiorMap H)) (relativeTarget H) :=
  hm.isProperOver_of_isFreeBlockCoerciveOver hz.isFreeBlockCoerciveOver hH ho

end Properness

end Complementarity.InteriorPoint
