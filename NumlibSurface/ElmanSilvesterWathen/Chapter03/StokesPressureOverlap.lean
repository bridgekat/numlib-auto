/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.Section02
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Elman, Silvester and Wathen, Chapter 3: Decomposition of mean-zero pressure across an interior overlap

This module accompanies Chapter 3 of [elman2014finite]. A bounded linear decomposition of mean-zero
pressure between two overlapping open sets. One normalized overlap indicator transfers the integral
of the first piece to the second. The extended pieces sum to the original pressure.
-/

open MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace

noncomputable section

namespace ElmanSilvesterWathen.Chapter03

variable {d : ℕ} {U W Ω : Opens (FlowSpace (d + 2))}

local notation "V" => FlowSpace (d + 2)
private abbrev domMeasure (D : Opens V) : Measure V := volume.restrict (D : Set V)

private theorem restrictedPressure_zeroExtend_of_zero_off (hU : U ≤ Ω) (p : (StokesPressure Ω))
    (hp : ∀ᵐ x ∂(domMeasure Ω), x ∉ (U : Set V) → p x = 0) :
    (U : Set V).indicator (⇑(Lp.monoMeasureL
      (Measure.restrict_mono hU le_rfl) p : (StokesPressure U)) : V → ℝ) =ᵐ[(domMeasure Ω)] p := by
  have heq := Lp.coeFn_monoMeasureL (Measure.restrict_mono hU le_rfl) p
  let q : StokesPressure U := Lp.monoMeasureL (Measure.restrict_mono hU le_rfl) p
  have hMeasure : (domMeasure Ω).restrict (U : Set V) = domMeasure U :=
    Measure.restrict_restrict_of_subset hU
  have heq' : (⇑q : V → ℝ) =ᵐ[(domMeasure Ω).restrict (U : Set V)] p :=
    Eq.mp (congrArg (fun m : Measure V ↦ (⇑q : V → ℝ) =ᵐ[m] p) hMeasure.symm) heq
  have h := (ae_eq_restrict_iff_indicator_ae_eq U.isOpen.measurableSet).1 heq'
  refine h.trans (hp.mono fun x hx ↦ ?_)
  by_cases hmem : x ∈ (U : Set V)
  · exact indicator_of_mem hmem _
  · rw [indicator_of_notMem hmem, hx hmem]

private theorem restrictedPressure_meanZero_of_zero_off
    [IsFiniteMeasure (domMeasure Ω)] [IsFiniteMeasure (domMeasure U)]
    (hU : U ≤ Ω) (p : StokesPressure Ω)
    (hp₀ : p ∈ stokesMeanZeroPressure Ω)
    (hp : ∀ᵐ x ∂(domMeasure Ω), x ∉ (U : Set V) → p x = 0) :
    Lp.monoMeasureL (Measure.restrict_mono hU le_rfl) p ∈ stokesMeanZeroPressure U := by
  let q : (StokesPressure U) := Lp.monoMeasureL (Measure.restrict_mono hU le_rfl) p
  have he := restrictedPressure_zeroExtend_of_zero_off hU p hp
  apply (mem_stokesMeanZeroPressure U q).2
  change (∫ x, q x ∂(domMeasure U)) = 0
  have hMeasure : (domMeasure Ω).restrict (U : Set V) = domMeasure U :=
    Measure.restrict_restrict_of_subset hU
  calc
    _ = ∫ x in (U : Set V), q x ∂domMeasure Ω :=
      congrArg (fun m : Measure V ↦ ∫ x, q x ∂m) hMeasure.symm
    _ = ∫ x, (U : Set V).indicator (⇑q : V → ℝ) x ∂domMeasure Ω :=
      (integral_indicator U.isOpen.measurableSet).symm
    _ = ∫ x, p x ∂domMeasure Ω := integral_congr_ae he
    _ = 0 := (mem_stokesMeanZeroPressure Ω p).mp hp₀

private theorem exists_overlapPressure [IsFiniteMeasure (domMeasure Ω)]
    (hU : U ≤ Ω) {W : Opens V} (hne : Set.Nonempty ((U : Set V) ∩ (W : Set V))) :
    ∃ a : (StokesPressure Ω), (∫ x, a x ∂(domMeasure Ω)) = 1 ∧
      ∀ᵐ x ∂(domMeasure Ω), x ∉ ((U : Set V) ∩ (W : Set V)) → a x = 0 := by
  let S := (U : Set V) ∩ (W : Set V)
  have hS : IsOpen S := U.isOpen.inter W.isOpen
  have hsub : S ⊆ (Ω : Set V) := inter_subset_left.trans hU
  have hpos : 0 < (domMeasure Ω) S := by
    rw [Measure.restrict_apply hS.measurableSet, inter_eq_left.mpr hsub]
    exact hS.measure_pos volume hne
  have hfin : (domMeasure Ω) S ≠ ⊤ := (measure_lt_top _ _).ne
  let c := (((domMeasure Ω) S).toReal)⁻¹
  let a : (StokesPressure Ω) := indicatorConstLp 2 hS.measurableSet hfin c
  have ha : (⇑a : V → ℝ) =ᵐ[(domMeasure Ω)] S.indicator (fun _ ↦ c) := indicatorConstLp_coeFn
  refine ⟨a, ?_, ha.mono fun x hx hn ↦ hx.trans (indicator_of_notMem hn _)⟩
  rw [integral_congr_ae ha, integral_indicator hS.measurableSet, setIntegral_const]
  exact mul_inv_cancel₀ (ENNReal.toReal_pos hpos.ne' hfin).ne'

private def pressureIndicatorLinear (Ω : Opens V) {s : Set V} (hs : MeasurableSet s) :
    StokesPressure Ω →ₗ[ℝ] StokesPressure Ω where
  toFun p := ((Lp.memLp p).indicator hs.nullMeasurableSet).toLp (s.indicator (⇑p))
  map_add' p q := by
    apply Lp.ext
    refine (((Lp.memLp (p + q)).indicator hs.nullMeasurableSet).coeFn_toLp.trans ?_)
    refine Filter.EventuallyEq.trans ?_ (Lp.coeFn_add _ _).symm
    filter_upwards [Lp.coeFn_add p q, ((Lp.memLp p).indicator hs.nullMeasurableSet).coeFn_toLp,
      ((Lp.memLp q).indicator hs.nullMeasurableSet).coeFn_toLp] with x hpq hp hq
    change s.indicator (⇑(p + q)) x = _
    by_cases hx : x ∈ s
    · rw [indicator_of_mem hx, Pi.add_apply, hp, hq, indicator_of_mem hx, indicator_of_mem hx]
      exact hpq
    · rw [indicator_of_notMem hx, Pi.add_apply, hp, hq, indicator_of_notMem hx,
        indicator_of_notMem hx, add_zero]
  map_smul' c p := by
    apply Lp.ext
    refine (((Lp.memLp (c • p)).indicator hs.nullMeasurableSet).coeFn_toLp.trans ?_)
    refine Filter.EventuallyEq.trans ?_ (Lp.coeFn_smul c _).symm
    filter_upwards [Lp.coeFn_smul c p, ((Lp.memLp p).indicator hs.nullMeasurableSet).coeFn_toLp]
      with x hp h
    change s.indicator (⇑(c • p)) x = _
    by_cases hx : x ∈ s
    · rw [indicator_of_mem hx, Pi.smul_apply, h, indicator_of_mem hx]
      exact hp
    · rw [indicator_of_notMem hx, Pi.smul_apply, h, indicator_of_notMem hx, smul_zero]

private def pressureIndicator (Ω : Opens V) {s : Set V} (hs : MeasurableSet s) :
    StokesPressure Ω →L[ℝ] StokesPressure Ω :=
  (pressureIndicatorLinear Ω hs).mkContinuous 1 fun p ↦ by
    change ‖((Lp.memLp p).indicator hs.nullMeasurableSet).toLp (s.indicator (⇑p))‖ ≤ 1 * ‖p‖
    rw [one_mul, Lp.norm_toLp, Lp.norm_def p]
    exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top p)
      (eLpNorm_indicator_le _ hs.nullMeasurableSet)

private theorem coeFn_pressureIndicator (Ω : Opens V) {s : Set V} (hs : MeasurableSet s)
    (p : StokesPressure Ω) :
    (⇑(pressureIndicator Ω hs p) : V → ℝ) =ᵐ[domMeasure Ω] s.indicator (⇑p) :=
  ((Lp.memLp p).indicator hs.nullMeasurableSet).coeFn_toLp

set_option maxHeartbeats 1600000 in
-- Keep the ambient pressure and the two restricted L² subtypes explicit.
/-- A bounded linear decomposition of mean-zero pressure between two
overlapping open sets. One normalized overlap indicator transfers the
integral of the first piece to the second. The extended pieces sum to the
original pressure. -/
theorem exists_stokesPressureOverlap_decomposition
    [IsFiniteMeasure (domMeasure Ω)] [IsFiniteMeasure (domMeasure U)]
    [IsFiniteMeasure (domMeasure W)]
    (hU : U ≤ Ω) (hW : W ≤ Ω) (hcover : Ω ≤ U ⊔ W)
    (hne : Set.Nonempty ((U : Set V) ∩ (W : Set V))) :
    ∃ S : stokesMeanZeroPressure Ω →L[ℝ] stokesMeanZeroPressure U,
      ∃ T : stokesMeanZeroPressure Ω →L[ℝ] stokesMeanZeroPressure W,
        ∀ q : stokesMeanZeroPressure Ω,
          (fun x : V ↦ (U : Set V).indicator (fun y : V ↦ (S q : StokesPressure U) y) x +
            (W : Set V).indicator (fun y : V ↦ (T q : StokesPressure W) y) x) =ᵐ[domMeasure Ω]
            (⇑(q : StokesPressure Ω)) := by
  obtain ⟨a, haint, haoff⟩ := exists_overlapPressure (U := U) (W := W) hU hne
  let m : StokesPressure Ω →L[ℝ] ℝ := innerSL ℝ (stokesConstantPressure Ω)
  have hma : m a = 1 := (stokesConstantPressure_inner Ω a).trans haint
  let E := pressureIndicator Ω U.isOpen.measurableSet
  let A : StokesPressure Ω →L[ℝ] StokesPressure Ω := E - (m.comp E).smulRight a
  let B : StokesPressure Ω →L[ℝ] StokesPressure Ω := ContinuousLinearMap.id ℝ _ - A
  have hU₀ (p : StokesPressure Ω) : A p ∈ stokesMeanZeroPressure Ω := by
    change m (E p - m (E p) • a) = 0
    rw [map_sub, map_smul, hma, smul_eq_mul, mul_one, sub_self]
  have hW₀ (q : stokesMeanZeroPressure Ω) : B q ∈ stokesMeanZeroPressure Ω :=
    Submodule.sub_mem _ q.property (hU₀ q)
  have hA (p : StokesPressure Ω) : (⇑(A p) : V → ℝ) =ᵐ[domMeasure Ω]
      fun x ↦ (U : Set V).indicator (⇑p) x - m (E p) • a x :=
    (Lp.coeFn_sub (E p) (m (E p) • a)).trans
      ((coeFn_pressureIndicator Ω U.isOpen.measurableSet p).sub (Lp.coeFn_smul (m (E p)) a))
  have hUoff (p : StokesPressure Ω) : ∀ᵐ x ∂domMeasure Ω, x ∉ (U : Set V) → A p x = 0 := by
    filter_upwards [hA p, haoff] with x hx hax hnot
    rw [hx, indicator_of_notMem hnot, hax (fun h ↦ hnot h.1), smul_zero, sub_zero]
  have hWoff (p : StokesPressure Ω) : ∀ᵐ x ∂domMeasure Ω, x ∉ (W : Set V) → B p x = 0 := by
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet, Lp.coeFn_sub p (A p), hA p, haoff]
      with x hx hxp hxu hax hnot
    have hor : x ∈ (U : Set V) ∨ x ∈ (W : Set V) := hcover hx
    have hin := hor.resolve_right hnot
    change (p - A p) x = 0
    rw [hxp, Pi.sub_apply, hxu, indicator_of_mem hin, hax (fun h ↦ hnot h.2),
      smul_zero, sub_zero, sub_self]
  let Q := stokesMeanZeroPressure Ω
  let S := ((Lp.monoMeasureL (Measure.restrict_mono hU le_rfl)).comp
    (A.comp Q.subtypeL)).codRestrict (stokesMeanZeroPressure U) fun q ↦
      restrictedPressure_meanZero_of_zero_off hU (A q) (hU₀ q) (hUoff q)
  let T := ((Lp.monoMeasureL (Measure.restrict_mono hW le_rfl)).comp
    (B.comp Q.subtypeL)).codRestrict (stokesMeanZeroPressure W) fun q ↦
      restrictedPressure_meanZero_of_zero_off hW (B q) (hW₀ q) (hWoff q)
  refine ⟨S, T, fun q ↦ ?_⟩
  have heU := restrictedPressure_zeroExtend_of_zero_off hU (A q) (hUoff q)
  have heW := restrictedPressure_zeroExtend_of_zero_off hW (B q) (hWoff q)
  refine (heU.add heW).trans ((Lp.coeFn_add (A q) (B q)).symm.trans ?_)
  rw [show A q + B q = (q : StokesPressure Ω) from by
    change A q + ((q : StokesPressure Ω) - A q) = q
    abel]

end ElmanSilvesterWathen.Chapter03
