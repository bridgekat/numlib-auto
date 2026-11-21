/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Sobolev.EmbeddingDomain
import NumlibSurface.ElmanSilvesterWathen.Chapter02.Section05

/-! # Continuous zero-boundary representatives in three dimensions -/

namespace ElmanSilvesterWathen.Chapter02

open Chapter01 EuclideanSpace MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped ENNReal NNReal

noncomputable section

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "B" => (OrthonormalBasis.toBasis (EuclideanSpace.basisFun (Fin 3) ℝ))
local notation "P" => ((4 : ℝ≥0) : ℝ≥0∞)

local instance : Fact (1 ≤ P) := ⟨by norm_num⟩

private theorem continuous_zeroBoundary_of_firstOrderLift {D : Opens V}
    (hD : interior (closure (D : Set V)) = D)
    (u : SobolevEuclideanZero 3 1 2 D) (w : SobolevEuclidean 3 1 P D)
    (hw : fn w =ᵐ[volume.restrict (D : Set V)] fn u.val) :
    ∃ v : V → ℝ, Continuous v ∧ fn u.val =ᵐ[volume.restrict (D : Set V)] v ∧
      EqOn v 0 (frontier (D : Set V)) := by
  let μ := volume.restrict (D : Set V)
  let g := (D : Set V).indicator (fn u.val)
  have hmem : MemLp g P (volume : Measure V) :=
    (memLp_indicator_iff_restrict D.isOpen.measurableSet.nullMeasurableSet).2
      ((SobolevMultiIndex.memLp w).ae_eq hw)
  have hd (i : Fin 3) :
      (weakDeriv u.val (MultiIndexLE.single i) : V → ℝ) =ᵐ[μ]
        weakDeriv w (MultiIndexLE.single i) := by
    have hu := hasWeakIteratedLineDerivOn u.val (MultiIndexLE.single i)
    have hw' := (hasWeakIteratedLineDerivOn w (MultiIndexLE.single i)).congr_ae hw
      (Filter.EventuallyEq.refl _ _)
    exact (ae_restrict_iff' D.isOpen.measurableSet).2 (hu.ae_eq hw')
  have hS : MemSobolevMultiIndex B g 1 P ⊤ volume := by
    refine ⟨by simpa only [Measure.restrict_coe_top] using hmem, fun β hβ => ?_⟩
    rcases MultiIndexLE.eq_zero_or_exists_eq_single ⟨β, hβ⟩ with h0 | ⟨i, hi⟩
    · obtain rfl : β = 0 := congrArg Subtype.val h0
      exact ⟨_, HasWeakIteratedLineDerivOn.of_length_eq_zero (by simp) _
        ((hmem.locallyIntegrable (by norm_num)).locallyIntegrableOn _),
        by simpa only [Measure.restrict_coe_top] using hmem⟩
    · obtain rfl : β = Pi.single i 1 := congrArg Subtype.val hi
      refine ⟨_, (SobolevMultiIndexZero.hasWeakIteratedLineDerivOn_indicator u.property i).of_perm
        (multiIndexTuple_single_perm (B : Fin 3 → V) i).symm, ?_⟩
      rw [Measure.restrict_coe_top]
      exact (memLp_indicator_iff_restrict D.isOpen.measurableSet.nullMeasurableSet).2
        ((Lp.memLp (weakDeriv w (MultiIndexLE.single i))).ae_eq (hd i).symm)
  obtain ⟨U, hU⟩ := hS.exists_sobolevMultiIndex
  rw [Measure.restrict_coe_top] at hU
  have hp : (3 : ℝ≥0) < 4 := by norm_num
  let v := SobolevEuclidean.contRep hp U
  have he : g =ᵐ[volume] v := hU.symm.trans (SobolevEuclidean.fn_ae_eq_contRep hp U)
  have hv : Continuous v := v.continuous
  refine ⟨v, hv, ?_, ?_⟩
  · exact (indicator_ae_eq_restrict D.isOpen.measurableSet.nullMeasurableSet).symm.trans
      (ae_restrict_of_ae he)
  · let E := (closure (D : Set V))ᶜ
    have hE : IsOpen E := isClosed_closure.isOpen_compl
    have hE0 : v =ᵐ[volume.restrict E] (0 : V → ℝ) := by
      have hg : (v : V → ℝ) =ᵐ[volume.restrict E] g := ae_restrict_of_ae he.symm
      refine hg.trans ?_
      refine (ae_restrict_iff' hE.measurableSet).2 (Filter.Eventually.of_forall fun x hx => ?_)
      exact indicator_of_notMem (fun hd => hx (subset_closure hd)) _
    have hv0 := hv.continuousOn.eqOn_closure_of_ae_eq hE continuousOn_const hE0
    apply hv0.mono
    rw [show E = (closure (D : Set V))ᶜ from rfl, closure_compl, hD]
    exact fun x hx hxD => hx.2 (D.isOpen.interior_eq.symm ▸ hxD)

/-- A homogeneous $H^2$ function on a regular open three-dimensional Sobolev
extension domain has a continuous representative vanishing on its boundary. -/
theorem poissonH2_continuous_zeroBoundary {D : Opens V}
    (hD : interior (closure (D : Set V)) = D) (hext : IsSobolevExtensionDomainAll 3 D)
    (u : SobolevEuclidean 3 2 2 D)
    (hu : poissonH2InEnergy u ∈ SobolevEuclideanZero 3 1 2 D) :
    ∃ v : V → ℝ, Continuous v ∧ fn u =ᵐ[volume.restrict (D : Set V)] v ∧
      EqOn v 0 (frontier (D : Set V)) := by
  let u₀ : SobolevEuclideanZero 3 1 2 D := ⟨poissonH2InEnergy u, hu⟩
  obtain ⟨K, hK, hB⟩ :=
    SobolevEuclidean.exists_forall_eLpNorm_fn_le_of_order_of_hasSobolevExtension 1
      (p := 2) (q := 4) hext (Or.inl (by decide : 2 ≤ 3)) (by norm_num) (by norm_num)
  obtain ⟨w, hw, _⟩ :=
    SobolevEuclidean.exists_sobolevEuclidean_one_of_forall_eLpNorm_fn_restrict_le hK hB u
  exact continuous_zeroBoundary_of_firstOrderLift hD u₀ w hw

end
end ElmanSilvesterWathen.Chapter02
