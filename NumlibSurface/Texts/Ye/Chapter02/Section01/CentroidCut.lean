/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
/-
The geometric CDF argument is adapted from the Grünbaum development in
alphaXiv/feige-231f2e0b, commit 50b0b2de0940b7f8ebc8c7c9fd628803f4283ba4.
The Lean statements and bridge use Ye's convex bodies and centers of gravity
on Euclidean spaces with arbitrary finite coordinate types.
-/
import Numlib.MeasureTheory.Measure.BrunnMinkowski
import Numlib.ThirdParty.Grunbaum.ConcavePower
import NumlibSurface.Texts.Ye.Chapter02.Section01

/-!
# Ye, Section 2.1: Cuts through the center of gravity

The Brunn–Minkowski inequality makes the dimension-root of the projected volume
CDF concave on its support. Jensen's inequality bounds it at the centroid,
and the cutting hyperplane has zero volume.
This is §2.1 of [ye1997interior].

The exact coefficient follows
[Grünbaum's centroid halfspace theorem](https://doi.org/10.2140/pjm.1960.10.1257).
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Pointwise

namespace Ye

variable {m : Type*} [Fintype m]

local notation "V" => EuclideanSpace ℝ m
local notation "D" => Fintype.card m

private noncomputable def centroidCutFraction (m : Type*) [Fintype m] : ℝ :=
  ((Fintype.card m : ℝ) / (Fintype.card m + 1)) ^ Fintype.card m

private theorem centroidCutFraction_nonneg (m : Type*) [Fintype m] :
    0 ≤ centroidCutFraction m := by unfold centroidCutFraction; positivity

private theorem volume_levelSet_eq_zero (ℓ : V →L[ℝ] ℝ) (hℓ : ℓ ≠ 0) (t : ℝ) :
    volume (ℓ ⁻¹' ({t} : Set ℝ)) = 0 := by
  let H : AffineSubspace ℝ V :=
    (affineSpan ℝ ({t} : Set ℝ)).comap ℓ.toLinearMap.toAffineMap
  have hH : (H : Set V) = ℓ ⁻¹' ({t} : Set ℝ) := by
    ext x
    simp [H]
  have hHtop : H ≠ ⊤ := by
    intro ht
    have h (x : V) : ℓ x = t := by
      have hx : x ∈ H := by rw [ht]; simp
      change x ∈ (H : Set V) at hx
      rw [hH] at hx
      exact mem_singleton_iff.mp hx
    have h₀ : t = 0 := by simpa using (h 0).symm
    exact hℓ (by ext x; simpa only [zero_apply, ← h₀] using h x)
  rw [← hH]
  exact Measure.addHaar_affineSubspace volume H hHtop

private def centroidTruncation (S : Set V) (ℓ : V →L[ℝ] ℝ) (t : ℝ) : Set V :=
  S ∩ {x | ℓ x ≤ t}

omit [Fintype m] in
private theorem isCompact_centroidTruncation {S : Set V} (hS : IsCompact S)
    (ℓ : V →L[ℝ] ℝ) (t : ℝ) : IsCompact (centroidTruncation S ℓ t) :=
  hS.inter_right (isClosed_le ℓ.continuous continuous_const)

omit [Fintype m] in
private theorem weighted_centroidTruncation_subset {S : Set V} (hS : Convex ℝ S)
    (ℓ : V →L[ℝ] ℝ) {s t a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a • centroidTruncation S ℓ s + b • centroidTruncation S ℓ t ⊆
      centroidTruncation S ℓ (a * s + b * t) := by
  rintro _ ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
  change x ∈ S ∧ ℓ x ≤ s at hx
  change y ∈ S ∧ ℓ y ≤ t at hy
  refine ⟨hS hx.1 hy.1 ha hb hab, ?_⟩
  change ℓ (a • x + b • y) ≤ _
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left hx.2 ha) (mul_le_mul_of_nonneg_left hy.2 hb)

private theorem volume_smul_rpow_card [Nonempty m] (S : Set V)
    (a : ℝ) (ha : 0 ≤ a) :
    volume (a • S) ^ (D : ℝ)⁻¹ = ENNReal.ofReal a * volume S ^ (D : ℝ)⁻¹ := by
  rw [Measure.addHaar_smul_of_nonneg (μ := volume) ha, finrank_euclideanSpace,
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ENNReal.ofReal_pow ha,
    ENNReal.pow_rpow_inv_natCast Fintype.card_ne_zero]

private theorem concaveOn_volume_centroidTruncation_rpow [Nonempty m]
    {S : Set V} (hS : convexBody S) (ℓ : V →L[ℝ] ℝ) {x₀ : V} (hx₀ : x₀ ∈ S) :
    ConcaveOn ℝ (Ici (ℓ x₀))
      (fun t ↦ (volume (centroidTruncation S ℓ t) ^ (D : ℝ)⁻¹).toReal) := by
  refine ⟨convex_Ici _, ?_⟩
  intro s hs t ht a b ha hb hab
  let A := a • centroidTruncation S ℓ s
  let B := b • centroidTruncation S ℓ t
  have hA : IsCompact A := (isCompact_centroidTruncation hS.1 ℓ s).smul a
  have hB : IsCompact B := (isCompact_centroidTruncation hS.1 ℓ t).smul b
  have hAn : A.Nonempty := (show (centroidTruncation S ℓ s).Nonempty from
    ⟨x₀, hx₀, hs⟩).smul_set
  have hBn : B.Nonempty := (show (centroidTruncation S ℓ t).Nonempty from
    ⟨x₀, hx₀, ht⟩).smul_set
  have hAB : A + B ⊆ centroidTruncation S ℓ (a * s + b * t) :=
    weighted_centroidTruncation_subset hS.2.1 ℓ ha hb hab
  have hp : 0 ≤ (D : ℝ)⁻¹ := by positivity
  have h := (brunn_minkowski_euclideanSpace hAn hA.measurableSet
    hBn hB.measurableSet (hA.add hB).measurableSet).trans
      (ENNReal.monotone_rpow_of_nonneg hp (measure_mono hAB))
  have hh := ENNReal.toReal_mono
    (ENNReal.rpow_ne_top_of_nonneg hp (isCompact_centroidTruncation hS.1 ℓ _).measure_lt_top.ne) h
  rw [ENNReal.toReal_add
    (ENNReal.rpow_ne_top_of_nonneg hp hA.measure_lt_top.ne)
    (ENNReal.rpow_ne_top_of_nonneg hp hB.measure_lt_top.ne)] at hh
  dsimp only [A, B] at hh
  rw [volume_smul_rpow_card _ a ha, volume_smul_rpow_card _ b hb,
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal ha,
    ENNReal.toReal_ofReal hb] at hh
  simpa only [smul_eq_mul] using hh

private theorem centroidCut_halfspace_lower [Nonempty m] {S : Set V} (hS : convexBody S)
    (ℓ : V →L[ℝ] ℝ) (hℓ : ℓ ≠ 0) :
    ENNReal.ofReal (centroidCutFraction m) * volume S ≤
      volume (S ∩ {x | ℓ x ≤ ℓ (centerOfGravity S)}) := by
  have hSvol := convexBody_volume_pos_lt_top hS
  let μ : Measure V := (volume S)⁻¹ • volume.restrict S
  let ν : Measure ℝ := μ.map ℓ
  have : IsProbabilityMeasure μ := ⟨by
    simp only [μ, Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
    exact ENNReal.inv_mul_cancel hSvol.1.ne' hSvol.2.ne⟩
  have : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff ℓ.measurable.aemeasurable).mpr inferInstance
  have : NullSingletonClass ν := ⟨fun t ↦ by
    have hmeas : MeasurableSet (ℓ ⁻¹' ({t} : Set ℝ)) :=
      (measurableSet_singleton t).preimage ℓ.measurable
    have hz := measure_mono_null (s := (ℓ ⁻¹' ({t} : Set ℝ)) ∩ S) inter_subset_left
      (volume_levelSet_eq_zero ℓ hℓ t)
    change (μ.map ℓ) {t} = 0
    rw [Measure.map_apply ℓ.measurable (measurableSet_singleton t)]
    change ((volume S)⁻¹ • volume.restrict S) (ℓ ⁻¹' {t}) = 0
    rw [Measure.smul_apply, Measure.restrict_apply hmeas, hz, smul_zero]⟩
  have hCDF (t : ℝ) :
      cdf ν t = (volume (centroidTruncation S ℓ t) / volume S).toReal := by
    rw [cdf_eq_real, measureReal_def]
    change ((μ.map ℓ) (Iic t)).toReal = _
    rw [Measure.map_apply ℓ.measurable measurableSet_Iic]
    have hm : MeasurableSet (ℓ ⁻¹' Iic t) := measurableSet_Iic.preimage ℓ.measurable
    simp only [μ, Measure.smul_apply, Measure.restrict_apply hm, smul_eq_mul,
      centroidTruncation, div_eq_mul_inv]
    rw [inter_comm, mul_comm]
    rfl
  obtain ⟨x₀, hx₀, hmin⟩ :=
    hS.1.exists_isMinOn (hS.2.2.mono interior_subset) ℓ.continuous.continuousOn
  have hroot (t : ℝ) : cdf ν t ^ (D : ℝ)⁻¹ =
      (volume S ^ (D : ℝ)⁻¹).toReal⁻¹ *
        (volume (centroidTruncation S ℓ t) ^ (D : ℝ)⁻¹).toReal := by
    rw [hCDF, ENNReal.toReal_rpow, ENNReal.div_rpow_of_nonneg _ _ (by positivity),
      ENNReal.toReal_div, div_eq_inv_mul]
  have hconc : ConcaveOn ℝ (Ici (ℓ x₀)) (fun t ↦ cdf ν t ^ (D : ℝ)⁻¹) := by
    convert (concaveOn_volume_centroidTruncation_rpow hS ℓ hx₀).smul
      (c := (volume S ^ (D : ℝ)⁻¹).toReal⁻¹) (inv_nonneg.mpr ENNReal.toReal_nonneg) using 1
    funext t
    exact hroot t
  have hsupport : ∀ᵐ t ∂ν, t ∈ Ici (ℓ x₀) := by
    apply (ae_map_iff (μ := μ) (p := fun t ↦ t ∈ Ici (ℓ x₀))
      ℓ.measurable.aemeasurable measurableSet_Ici).mpr
    apply Measure.ae_smul_measure
    filter_upwards [ae_restrict_mem hS.1.measurableSet] with x hx
    exact hmin hx
  have hintS : IntegrableOn (fun x : V ↦ x) S volume :=
    continuous_id.continuousOn.integrableOn_compact hS.1
  have hintμ : Integrable (fun x : V ↦ x) μ := by
    simpa only [μ, Measure.restrict_apply_univ] using hintS.to_average
  have hintν : Integrable (fun t : ℝ ↦ t) ν :=
    (integrable_map_measure continuous_id.aestronglyMeasurable ℓ.measurable.aemeasurable).mpr
      (ℓ.integrable_comp hintμ)
  have hmean : (∫ t : ℝ, t ∂ν) = ℓ (centerOfGravity S) := by
    calc
      _ = ∫ x : V, ℓ x ∂μ :=
        integral_map (f := fun t : ℝ ↦ t) ℓ.measurable.aemeasurable
          continuous_id.aestronglyMeasurable
      _ = ℓ (∫ x : V, x ∂μ) := ℓ.integral_comp_comm hintμ
      _ = _ := by rw [centerOfGravity, setAverage_eq']
  have hj := cdf_rpow_inv_natCast_le_at_mean ν Fintype.card_ne_zero (ℓ x₀) hconc hsupport hintν
  rw [hmean, hCDF] at hj
  have hbound := pow_le_pow_left₀ (by positivity) hj D
  rw [ENNReal.toReal_rpow, ← ENNReal.toReal_pow, ENNReal.rpow_inv_natCast_pow Fintype.card_ne_zero]
    at hbound
  have h := ENNReal.ofReal_le_ofReal hbound
  have ht : volume (centroidTruncation S ℓ (ℓ (centerOfGravity S))) ≠ ∞ :=
    (isCompact_centroidTruncation hS.1 ℓ _).measure_lt_top.ne
  rw [ENNReal.ofReal_toReal (ENNReal.div_ne_top ht hSvol.1.ne')] at h
  exact (ENNReal.le_div_iff_mul_le (.inl hSvol.1.ne') (.inl hSvol.2.ne)).mp h

private theorem centroidCut_halfspace_upper {S : Set (EuclideanSpace ℝ m)} (hS : convexBody S)
    [Nonempty m] (ℓ : EuclideanSpace ℝ m →L[ℝ] ℝ) (hℓ : ℓ ≠ 0) :
    volume (S ∩ {x | ℓ x ≤ ℓ (centerOfGravity S)}) ≤
      ENNReal.ofReal (1 - centroidCutFraction m) * volume S := by
  let c := centerOfGravity S
  let L := S ∩ {x | ℓ x ≤ ℓ c}
  let R := S ∩ {x | ℓ c ≤ ℓ x}
  have hR : MeasurableSet R := hS.1.measurableSet.inter
    (isClosed_le continuous_const ℓ.continuous).measurableSet
  have hunion : L ∪ R = S := by
    ext x
    change (x ∈ S ∧ ℓ x ≤ ℓ c) ∨ (x ∈ S ∧ ℓ c ≤ ℓ x) ↔ x ∈ S
    exact ⟨fun h ↦ h.elim And.left And.left,
      fun hx ↦ (le_total (ℓ x) (ℓ c)).imp (And.intro hx) (And.intro hx)⟩
  have hzero : volume (L ∩ R) = 0 := by
    apply measure_mono_null _ (volume_levelSet_eq_zero ℓ hℓ (ℓ c))
    intro x hx
    exact mem_singleton_iff.mpr (le_antisymm hx.1.2 hx.2.2)
  have hsum := measure_union_add_inter (μ := volume) L hR
  rw [hunion, hzero, add_zero] at hsum
  have hRfin := (measure_mono (show R ⊆ S from inter_subset_left)).trans_lt
    (convexBody_volume_pos_lt_top hS).2
  have hbound : ENNReal.ofReal (centroidCutFraction m) * volume S ≤ volume R := by
    simpa only [neg_apply, neg_le_neg_iff] using
      centroidCut_halfspace_lower hS (-ℓ) (neg_ne_zero.mpr hℓ)
  change volume L ≤ _
  calc
    _ ≤ volume S - volume R := ENNReal.le_sub_of_add_le_right hRfin.ne hsum.ge
    _ ≤ volume S - ENNReal.ofReal (centroidCutFraction m) * volume S :=
      tsub_le_tsub_left hbound _
    _ = (1 - ENNReal.ofReal (centroidCutFraction m)) * volume S := by
      rw [ENNReal.sub_mul (fun _ _ ↦ (convexBody_volume_pos_lt_top hS).2.ne), one_mul]
    _ = _ := by rw [ENNReal.ofReal_sub _ (centroidCutFraction_nonneg m), ENNReal.ofReal_one]

/-- **Theorem 2.1** of [ye1997interior]. Each closed half-space through the
center of gravity cuts off at most $1-(m/(m+1))^m$ of the body's volume. -/
theorem theorem_2_1 [Nonempty m] {S : Set (EuclideanSpace ℝ m)} (hS : convexBody S)
    {a : EuclideanSpace ℝ m} (ha : a ≠ 0) :
    let c := centerOfGravity S
    let k := 1 - ((Fintype.card m : ℝ) / (Fintype.card m + 1)) ^ Fintype.card m
    volume (S ∩ {x | inner ℝ a (x - c) ≤ 0}) ≤ ENNReal.ofReal k * volume S ∧
      volume (S ∩ {x | 0 ≤ inner ℝ a (x - c)}) ≤ ENNReal.ofReal k * volume S := by
  let ℓ := innerSL ℝ a
  have hℓ : ℓ ≠ 0 := by
    intro h
    have heq : inner ℝ a a = 0 := by
      change ℓ a = 0
      rw [h, zero_apply]
    exact ha (inner_self_eq_zero.mp heq)
  refine ⟨?_, ?_⟩
  · simpa only [ℓ, inner_sub_right, sub_nonpos, innerSL_apply_apply, centroidCutFraction] using
      centroidCut_halfspace_upper hS ℓ hℓ
  · simpa only [ℓ, inner_sub_right, sub_nonneg, innerSL_apply_apply,
      neg_apply, neg_le_neg_iff, centroidCutFraction] using
      centroidCut_halfspace_upper hS (-ℓ) (neg_ne_zero.mpr hℓ)

end Ye
