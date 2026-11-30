/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Sobolev.Boundary.Trace.Density
import Numlib.Analysis.Sobolev.Compactness.CoverCompactness

/-!
# Regularity and compactness on domains with the segment property
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology

/-- An open set with the segment property is the interior of its closure. -/
theorem HasSegmentProperty.interior_closure_eq {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E}
    (hseg : HasSegmentProperty s) (ho : IsOpen s) : interior (closure s) = s := by
  refine Subset.antisymm ?_ (ho.subset_interior_iff.mpr subset_closure)
  intro x hx
  by_contra hn
  have hf : x ∈ frontier s := by rw [ho.frontier_eq]; exact ⟨interior_subset hx, hn⟩
  obtain ⟨U, hU, v, hv⟩ := hseg x hf
  let F (t : ℝ) := x - t • v
  have hF : ContinuousAt F (0 : ℝ) :=
    (continuous_const.sub (continuous_id.smul continuous_const)).continuousAt
  have hnear : ∀ᶠ t in 𝓝 (0 : ℝ), F t ∈ interior (closure s) ∩ U := by
    have hi := inter_mem (isOpen_interior.mem_nhds hx) hU
    apply hF
    simpa only [F, zero_smul, sub_zero] using hi
  obtain ⟨t, ht, hti⟩ :=
    ((hnear.filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsGT zero_lt_one)).exists
  have hyes := hv (F t) ⟨interior_subset ht.1, ht.2⟩ t hti
  exact hn (by simpa only [F, sub_add_cancel] using hyes)

noncomputable section

open SobolevMultiIndex

namespace SobolevEuclidean

variable {d : ℕ}

local notation "V" => EuclideanSpace ℝ (Fin (d + 1))
local notation "B" => OrthonormalBasis.toBasis (EuclideanSpace.basisFun (Fin (d + 1)) ℝ)
local notation "H[" D "]" => SobolevEuclidean (d + 1) 1 2 D
local notation "μ[" D "]" => Measure.restrict (volume : Measure V) ((D : Opens V) : Set V)
local notation "L[" D "]" => Lp ℝ 2 μ[D]
local notation "J[" D "]" => fnL ℝ B 1 2 D volume

private def restrictFunctionL {D Ω : Opens V} (h : D ≤ Ω) : H[Ω] →L[ℝ] L[D] :=
  (J[D]).comp (restrictL ℝ B 1 2 volume h)

private theorem ae_restrictFunctionL {D Ω : Opens V} (h : D ≤ Ω) (u : H[Ω]) :
    ⇑(restrictFunctionL h u) =ᵐ[μ[D]] fn u :=
  fn_restrictL h u

private theorem isCompactOperator_restrictFunctionL {D Ω : Opens V}
    (hK : IsCompact (closure (D : Set V))) (hs : closure (D : Set V) ⊆ Ω) :
    IsCompactOperator (restrictFunctionL (show D ≤ Ω from subset_closure.trans hs)) := by
  obtain ⟨χ, hχ, hχ₁, hχc, hχs⟩ :=
    hK.exists_contDiff_eqOn_one_hasCompactSupport Ω.isOpen hs
  let hc : IsSobolevCutoff Ω χ :=
    IsSobolevCutoff.of_hasCompactSupport (hχ.of_le (by simp)) hχc hχs
  let P : H[Ω] →L[ℝ] H[⊤] := extendZeroMulL ℝ B 2 volume hc
  obtain ⟨R₀, hR₀⟩ := hK.isBounded.subset_ball (0 : V)
  let R := max R₀ 1
  have hR : 0 < R := zero_lt_one.trans_le (le_max_right _ _)
  let O : Opens V := ⟨Metric.ball 0 R, Metric.isOpen_ball⟩
  have hDO : D ≤ O := subset_closure.trans
    (hR₀.trans (Metric.ball_subset_ball (le_max_left _ _)))
  let S : L[O] →L[ℝ] L[D] :=
    Lp.monoMeasureL (Measure.restrict_mono hDO le_rfl)
  let Q : H[⊤] →L[ℝ] H[O] := restrictL ℝ B 1 2 volume le_top
  have hchart : IsContDiffChartDomain 1 (O : Set V) :=
    (isContDiffDomain_ball (0 : V) hR).isContDiffChartDomain.of_le (by simp)
  have hO : IsCompactOperator (J[O]) :=
    (SobolevEuclidean.isCompactEmbedding_fnL_of_ne_one (p := 2) hchart
      Metric.isBounded_ball (Or.inl (by norm_num))).isCompactOperator
  have hcomp : IsCompactOperator (S.comp ((J[O]).comp (Q.comp P))) :=
    ((hO.comp_clm (Q.comp P)).clm_comp S)
  have heq : S.comp ((J[O]).comp (Q.comp P)) =
      restrictFunctionL (show D ≤ Ω from subset_closure.trans hs) := by
    ext u : 1
    have hpiece := fn_extendZeroMulL_restrict hc u
    apply Lp.ext
    refine (Lp.coeFn_monoMeasureL (Measure.restrict_mono hDO le_rfl) (J[O] (Q (P u)))).trans ?_
    have hre : fn (Q (P u)) =ᵐ[μ[D]] fn (P u) :=
      ae_restrict_of_ae_restrict_of_subset hDO (fn_restrictL le_top (P u))
    refine hre.trans (EventuallyEq.trans ?_ (ae_restrictFunctionL _ u).symm)
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (subset_closure.trans hs) hpiece,
      ae_restrict_mem D.isOpen.measurableSet] with x hx hxd
    exact hx.trans (by rw [hχ₁ (subset_closure hxd), Pi.one_apply, one_smul])
  exact heq ▸ hcomp

private def translatedOpen (D : Opens V) (a : V) : Opens V :=
  ⟨(fun x : V ↦ x - a) ⁻¹' (D : Set V), D.isOpen.preimage (continuous_id.sub continuous_const)⟩

private theorem translatedOpen_sub {D : Opens V} (a : V) (x : V) :
    x + a ∈ translatedOpen D a ↔ x ∈ D := by
  change x + a - a ∈ D ↔ x ∈ D
  rw [add_sub_cancel_right]

private theorem measurePreserving_translatedOpen (D : Opens V) (a : V) :
    MeasurePreserving (fun x : V ↦ x + a) μ[D] μ[translatedOpen D a] :=
  measurePreserving_add_right_restrict_of_preimage (h := a) (by
    ext x
    exact (translatedOpen_sub a x).symm)

private def translatedFunctionL {D Ω : Opens V} (a : V) (h : translatedOpen D a ≤ Ω) :
    H[Ω] →L[ℝ] L[D] :=
  ((Lp.compMeasurePreservingₗᵢ ℝ (fun x : V ↦ x + a)
    (measurePreserving_translatedOpen D a)).toContinuousLinearMap).comp (restrictFunctionL h)

private theorem ae_translatedFunctionL {D Ω : Opens V} (a : V) (h : translatedOpen D a ≤ Ω)
    (u : H[Ω]) : ⇑(translatedFunctionL a h u) =ᵐ[μ[D]] fun x ↦ fn u (x + a) := by
  let F := measurePreserving_translatedOpen D a
  exact (Lp.coeFn_compMeasurePreserving (restrictFunctionL h u) F).trans
    (F.quasiMeasurePreserving.ae_eq_comp (ae_restrictFunctionL h u))

private theorem exists_eLpNorm_weakFDeriv_bound (Ω : Opens V) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : H[Ω],
      ∃ w : V → V →L[ℝ] ℝ, HasWeakFDerivOn (fn u) w Ω volume ∧ MemLp w 2 μ[Ω] ∧
        eLpNorm w 2 μ[Ω] ≤ ENNReal.ofReal (C * ‖u‖) := by
  let C := (Fintype.card (Fin (d + 1))) • ‖(B).equivFunL.toContinuousLinearMap‖
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C * (Fintype.card (Fin (d + 1)) : ℝ), by positivity, fun u ↦ ?_⟩
  obtain ⟨w, hw, hlp, -, hbound⟩ := exists_hasWeakFDerivOn_fn u
  refine ⟨w, hw, hlp, hbound.trans ?_⟩
  have hsum : (∑ i : Fin (d + 1), eLpNorm (weakDeriv u (MultiIndexLE.single i)) 2 μ[Ω])
      ≤ (Fintype.card (Fin (d + 1))) * ENNReal.ofReal ‖u‖ := by
    calc
      _ ≤ ∑ _ : Fin (d + 1), ENNReal.ofReal ‖u‖ := by
        apply Finset.sum_le_sum
        intro i _
        rw [← Lp.enorm_def, ← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (norm_weakDeriv_le _ _)
      _ = _ := by simp [nsmul_eq_mul]
  rw [ENNReal.ofReal_mul (mul_nonneg hC (Nat.cast_nonneg _)), ENNReal.ofReal_mul hC,
    ENNReal.ofReal_natCast, mul_assoc]
  gcongr

private theorem norm_translatedFunctionL_sub_le {D Ω : Opens V} (hD : D ≤ Ω) (a : V)
    (hshift : translatedOpen D a ≤ Ω)
    (hseg : ∀ x ∈ (D : Set V), ∀ s ∈ Icc (0 : ℝ) 1, x + s • a ∈ Ω)
    {C : ℝ} (hC : 0 ≤ C)
    (hw : ∀ u : H[Ω], ∃ w : V → V →L[ℝ] ℝ,
      HasWeakFDerivOn (fn u) w Ω volume ∧ MemLp w 2 μ[Ω] ∧
        eLpNorm w 2 μ[Ω] ≤ ENNReal.ofReal (C * ‖u‖)) :
    ‖translatedFunctionL a hshift - restrictFunctionL hD‖ ≤ ‖a‖ * C := by
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg _) hC) fun u ↦ ?_
  obtain ⟨w, hweak, hwp, hnw⟩ := hw u
  have ht := hweak.eLpNorm_sub_translate_le (memLp u) hwp (by norm_num) ENNReal.ofNat_ne_top
    D.isOpen a hseg
  have heq : ⇑((translatedFunctionL a hshift - restrictFunctionL hD) u) =ᵐ[μ[D]]
      fun x ↦ fn u (x + a) - fn u x := by
    change ⇑(translatedFunctionL a hshift u - restrictFunctionL hD u) =ᵐ[μ[D]] _
    exact (Lp.coeFn_sub _ _).trans
      ((ae_translatedFunctionL a hshift u).sub (ae_restrictFunctionL hD u))
  rw [Lp.norm_def, eLpNorm_congr_ae heq]
  have h : eLpNorm (fun x ↦ fn u (x + a) - fn u x) 2 μ[D] ≤
      ‖a‖ₑ * ENNReal.ofReal (C * ‖u‖) := ht.trans (by gcongr)
  refine (ENNReal.toReal_mono (ENNReal.mul_ne_top enorm_ne_top ENNReal.ofReal_ne_top) h).trans_eq ?_
  rw [ENNReal.toReal_mul, toReal_enorm, ENNReal.toReal_ofReal (mul_nonneg hC (norm_nonneg _))]
  ring

private theorem compact_restrictFunctionL_of_inward_segments {D Ω : Opens V} (hD : D ≤ Ω)
    (hb : Bornology.IsBounded (D : Set V)) (v : V)
    (hseg : ∀ x ∈ closure (D : Set V), ∀ t ∈ Ioo (0 : ℝ) 1, x + t • v ∈ Ω) :
    IsCompactOperator (restrictFunctionL hD) := by
  obtain ⟨C, hC, hw⟩ := exists_eLpNorm_weakFDeriv_bound Ω
  have hclosed : IsClosed {F : H[Ω] →L[ℝ] L[D] | IsCompactOperator F} :=
    isClosed_setOfPred_isCompactOperator
  apply hclosed.closure_eq ▸ Metric.mem_closure_iff.mpr ?_
  intro ε hε
  let t := min (1 / 2 : ℝ) (ε / (2 * (‖v‖ * C + 1)))
  have hn : 0 ≤ ‖v‖ * C := mul_nonneg (norm_nonneg _) hC
  have ht₀ : 0 < t := lt_min (by norm_num) (div_pos hε (by positivity))
  have ht₁ : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
  let a := t • v
  have hclosure : closure (translatedOpen D a : Set V) ⊆ Ω := by
    intro x hx
    change x ∈ Ω
    have hc : x - a ∈ closure (D : Set V) := by
      have heq : closure (translatedOpen D a : Set V) =
          (fun y : V ↦ y - a) ⁻¹' closure (D : Set V) :=
        ((Homeomorph.subRight a).preimage_closure (D : Set V)).symm
      rwa [heq] at hx
    have hs := hseg (x - a) hc t ⟨ht₀, ht₁⟩
    simpa only [a, sub_add_cancel] using hs
  have htD : translatedOpen D a ≤ Ω := subset_closure.trans hclosure
  have hK : IsCompact (closure (translatedOpen D a : Set V)) := by
    have heq : closure (translatedOpen D a : Set V) =
        (fun y : V ↦ y - a) ⁻¹' closure (D : Set V) :=
      ((Homeomorph.subRight a).preimage_closure (D : Set V)).symm
    rw [heq]
    exact (Homeomorph.subRight a).isCompact_preimage.2 hb.isCompact_closure
  have hlocal : ∀ x ∈ (D : Set V), ∀ s ∈ Icc (0 : ℝ) 1, x + s • a ∈ Ω := by
    intro x hx s hs
    by_cases hzero : s = 0
    · simpa only [hzero, zero_smul, add_zero] using hD hx
    · rw [show s • a = (s * t) • v from smul_smul s t v]
      have hs₀ : 0 < s := lt_of_le_of_ne hs.1 (fun he ↦ hzero he.symm)
      exact hseg x (subset_closure hx) (s * t)
        ⟨mul_pos hs₀ ht₀, (mul_le_of_le_one_left ht₀.le hs.2).trans_lt ht₁⟩
  let F := translatedFunctionL a htD
  refine ⟨F, ?_, ?_⟩
  · change IsCompactOperator F
    let T : L[translatedOpen D a] →L[ℝ] L[D] :=
      (Lp.compMeasurePreservingₗᵢ ℝ _ (measurePreserving_translatedOpen D a)).toContinuousLinearMap
    change IsCompactOperator (T.comp (restrictFunctionL htD))
    exact (isCompactOperator_restrictFunctionL (D := translatedOpen D a) (Ω := Ω)
      hK hclosure).clm_comp T
  rw [dist_eq_norm, norm_sub_rev]
  refine (norm_translatedFunctionL_sub_le hD a htD hlocal hC hw).trans_lt ?_
  rw [show ‖a‖ = t * ‖v‖ by simp [a, norm_smul, Real.norm_of_nonneg ht₀.le]]
  have hsmall : t * (2 * (‖v‖ * C + 1)) ≤ ε :=
    (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  nlinarith only [hsmall, ht₀, hε, mul_nonneg ht₀.le hn]

private theorem exists_inward_neighborhood {Ω : Opens V} (hseg : HasSegmentProperty (Ω : Set V))
    {z : V} (hz : z ∈ closure (Ω : Set V)) :
    ∃ U : Opens V, z ∈ U ∧ ∃ v : V, ∀ x ∈ closure ((Ω ⊓ U : Opens V) : Set V),
      ∀ t ∈ Ioo (0 : ℝ) 1, x + t • v ∈ Ω := by
  by_cases hzΩ : z ∈ Ω
  · obtain ⟨r, hr, hB⟩ := Metric.mem_nhds_iff.1 (Ω.isOpen.mem_nhds hzΩ)
    let U : Opens V := ⟨Metric.ball z (r / 2), Metric.isOpen_ball⟩
    refine ⟨U, Metric.mem_ball_self (half_pos hr), 0, fun x hx t _ ↦ ?_⟩
    have hsub : ((Ω ⊓ U : Opens V) : Set V) ⊆ U := inter_subset_right
    have hxU : x ∈ closure (U : Set V) := closure_mono hsub hx
    have hc : closure (U : Set V) ⊆ Metric.ball z r :=
      closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall |>.trans
        (Metric.closedBall_subset_ball (half_lt_self hr))
    change x + t • (0 : V) ∈ (Ω : Set V)
    simpa only [smul_zero, add_zero] using hB (hc hxU)
  · have hzF : z ∈ frontier (Ω : Set V) := by rw [Ω.isOpen.frontier_eq]; exact ⟨hz, hzΩ⟩
    obtain ⟨W, hW, v, hv⟩ := hseg z hzF
    obtain ⟨r, hr, hB⟩ := Metric.mem_nhds_iff.1 hW
    let U : Opens V := ⟨Metric.ball z (r / 2), Metric.isOpen_ball⟩
    refine ⟨U, Metric.mem_ball_self (half_pos hr), v, fun x hx t ht ↦ ?_⟩
    have hsub : ((Ω ⊓ U : Opens V) : Set V) ⊆ U := inter_subset_right
    have hxU : x ∈ closure (U : Set V) := closure_mono hsub hx
    have hc : closure (U : Set V) ⊆ Metric.ball z r :=
      closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall |>.trans
        (Metric.closedBall_subset_ball (half_lt_self hr))
    have hxΩ := closure_mono
      (show ((Ω ⊓ U : Opens V) : Set V) ⊆ Ω from inter_subset_left) hx
    exact hv x ⟨hxΩ, hB (hc hxU)⟩ t ht

/-- Rellich compactness at order one on a bounded open set with the segment property.
On each neighborhood, translate inward along the segment direction. The resulting operators
factor through compact interior restrictions and converge in operator norm to the patch
restriction. A finite cover of the closure then gives compactness on the entire set. -/
theorem isCompactEmbedding_fnL_of_hasSegmentProperty {Ω : Opens V}
    (hb : Bornology.IsBounded (Ω : Set V)) (hseg : HasSegmentProperty (Ω : Set V)) :
    IsCompactEmbedding (J[Ω]).toLinearMap := by
  classical
  choose U hU v hv using
    fun z : ↥(closure (Ω : Set V)) ↦ exists_inward_neighborhood hseg z.property
  have hcover : closure (Ω : Set V) ⊆ ⋃ z, (U z : Set V) :=
    fun x hx ↦ mem_iUnion.2 ⟨⟨x, hx⟩, hU ⟨x, hx⟩⟩
  obtain ⟨F, hF⟩ := hb.isCompact_closure.elim_finite_subcover _ (fun z ↦ (U z).isOpen) hcover
  let O (z : ↥F) := Ω ⊓ U z.val
  have hO (z : ↥F) : O z ≤ Ω := inf_le_left
  have hcover' : (Ω : Set V) = ⋃ z : ↥F, (O z : Set V) := by
    ext x
    constructor
    · intro hx
      obtain ⟨z, hz, hxU⟩ := mem_iUnion₂.1 (hF (subset_closure hx))
      exact mem_iUnion.2 ⟨⟨z, hz⟩, ⟨hx, hxU⟩⟩
    · intro hx
      obtain ⟨z, hz⟩ := mem_iUnion.1 hx
      exact hO z hz
  have hcomp (z : ↥F) : IsCompactOperator (restrictFunctionL (hO z)) :=
    compact_restrictFunctionL_of_inward_segments (hO z) (hb.subset (hO z)) (v z.val) (hv z.val)
  exact isCompactEmbedding_iff_isCompactOperator.2
    ⟨fnL_injective, isCompactOperator_fnL_of_finiteCover_restrict O hO hcover' hcomp⟩

end SobolevEuclidean
