/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Sobolev.Boundary.Trace.Density
import Numlib.Analysis.Sobolev.Zero

/-!
# Zero extension and the homogeneous Sobolev space on segment domains
-/

open Filter MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped ContDiff ENNReal Topology

noncomputable section

namespace SobolevEuclidean

variable {N : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

local notation "V" => EuclideanSpace ℝ (Fin N)
local notation "b" => OrthonormalBasis.toBasis (EuclideanSpace.basisFun (Fin N) ℝ)
local notation "H[" D "]" => SobolevEuclidean N 1 p D

/-- If the positive translates of a compact support lie in the domain, the
restriction of the corresponding whole-space Sobolev function lies in
the homogeneous space. -/
private theorem restrictL_mem_zero_of_translate_support {Ω : Opens V}
    (hp : p ≠ ⊤) (w : H[⊤]) {K : Set V} (hK : IsCompact K)
    (hw : ∀ᵐ x ∂volume, x ∉ K → fn w x = 0) (y : V)
    (hy : ∀ t ∈ Ioo (0 : ℝ) 1, (fun z ↦ z + t • y) '' K ⊆ Ω) :
    restrictL ℝ b 1 p volume (le_top : Ω ≤ ⊤) w ∈ SobolevEuclideanZero N 1 p Ω := by
  let R := restrictL ℝ b 1 p volume (le_top : Ω ≤ ⊤)
  let S (t : ℝ) := translateL ℝ b 1 p volume (IsTranslationInvariant.top (t • (-y))) w
  have hS : Continuous S := continuous_translateL_smul hp (-y) w
  have hS₀ : S 0 = w := by
    apply ext_of_fn_ae_eq
    simpa only [S, zero_smul, add_zero] using fn_translateL (IsTranslationInvariant.top (0 : V)) w
  have ht : Tendsto (fun t ↦ R (S t)) (𝓝[>] (0 : ℝ)) (𝓝 (R w)) := by
    have h₀ : Tendsto (fun t ↦ R (S t)) (𝓝 (0 : ℝ)) (𝓝 (R (S 0))) :=
      (R.continuous.comp hS).continuousAt
    rw [hS₀] at h₀
    exact h₀.mono_left nhdsWithin_le_nhds
  refine SobolevMultiIndexZero.isClosed.mem_of_tendsto ht ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 from zero_lt_one)] with t ht
  let f (z : V) := z + t • y
  have hshift : QuasiMeasurePreserving (fun x : V ↦ x + t • (-y)) volume volume := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using
      ((IsTranslationInvariant.top (t • (-y))).measurePreserving
        (μ := (volume : Measure V))).quasiMeasurePreserving
  have hw' : ∀ᵐ x ∂volume.restrict (Ω : Set V), x + t • (-y) ∉ K →
      fn w (x + t • (-y)) = 0 :=
    ae_mono Measure.restrict_le_self (hshift.ae hw)
  refine mem_zero_of_ae_eq_zero_compl_isCompact hp (R (S t))
    (hK.image (continuous_id.add continuous_const : Continuous f)) (hy t ht) ?_
  have hf : fn (S t) =ᵐ[volume.restrict (Ω : Set V)] fun x ↦ fn w (x + t • (-y)) :=
    ae_mono (Measure.restrict_mono (subset_univ _) le_rfl)
      (fn_translateL (IsTranslationInvariant.top (t • (-y))) w)
  filter_upwards [fn_restrictL (le_top : Ω ≤ ⊤) (S t), hf, hw'] with x hx hx' hzero hnot
  rw [hx, hx']
  apply hzero
  intro hxK
  apply hnot
  refine ⟨x + t • (-y), hxK, ?_⟩
  simp

end SobolevEuclidean

namespace HasSegmentProperty

variable {N : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {Ω : Opens (EuclideanSpace ℝ (Fin N))}

local notation "V" => EuclideanSpace ℝ (Fin N)
local notation "b" => OrthonormalBasis.toBasis (EuclideanSpace.basisFun (Fin N) ℝ)
local notation "H[" D "]" => SobolevEuclidean N 1 p D

set_option maxHeartbeats 1600000 in
-- Elaborate two Sobolev spaces and the measure transports for a finite partition.
/-- On a bounded open set with the segment property, a Sobolev function
whose zero extension belongs to the whole-space Sobolev space lies in
the closure of the compactly supported smooth functions. -/
theorem mem_zero_of_indicator_memSobolev (hΩ : HasSegmentProperty (Ω : Set V))
    (hb : Bornology.IsBounded (Ω : Set V)) (hp : p ≠ ⊤) {u : H[Ω]}
    (hu : MemSobolevMultiIndex b ((Ω : Set V).indicator (fn u)) 1 p ⊤ volume) :
    u ∈ SobolevEuclideanZero N 1 p Ω := by
  classical
  have hfront : IsCompact (frontier (Ω : Set V)) :=
    hb.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  choose! U hU y hy using hΩ
  obtain ⟨s, hs, hcov⟩ := hfront.elim_nhds_subcover (fun x ↦ interior (U x))
    fun x hx ↦ interior_mem_nhds.2 (hU x hx)
  obtain ⟨θ₀, θ, _, hθ, _, _, hsum, hθc, hθU, hθ₀f⟩ :=
    hfront.exists_contDiff_partitionOfUnity (ι := s) (U := fun i ↦ interior (U i))
      (fun _ ↦ isOpen_interior) (fun z hz ↦ by
        obtain ⟨x, hxs, hx⟩ := mem_iUnion₂.1 (hcov hz)
        exact mem_iUnion.2 ⟨⟨x, hxs⟩, hx⟩)
  have hpieces (i : s) : MemSobolevMultiIndex b
      (fun x ↦ θ i x * (Ω : Set V).indicator (fn u) x) 1 p ⊤ volume := by
    obtain ⟨M, hM⟩ := (IsSobolevCutoff.of_hasCompactSupport (Ω := ⊤) (hθ i) (hθc i)
      (subset_univ _)).exists_bound
    exact hu.contDiff_mul Fact.out (hθ i) hM
  choose w hw using fun i ↦ (hpieces i).exists_sobolevMultiIndex
  let v (i : s) := restrictL ℝ b 1 p volume (le_top : Ω ≤ ⊤) (w i)
  have hv (i : s) : fn (v i) =ᵐ[volume.restrict (Ω : Set V)] fun x ↦ θ i x * fn u x := by
    have hwi := ae_mono (Measure.restrict_mono (subset_univ (Ω : Set V)) le_rfl) (hw i)
    filter_upwards [fn_restrictL (le_top : Ω ≤ ⊤) (w i), hwi,
      ae_restrict_mem Ω.isOpen.measurableSet] with x hx hx' hxΩ
    rw [hx, hx', indicator_of_mem hxΩ]
  have hvmem (i : s) : v i ∈ SobolevEuclideanZero N 1 p Ω := by
    let K := tsupport (θ i) ∩ closure (Ω : Set V)
    have hK : IsCompact K := (hθc i).inter_right isClosed_closure
    have hzero : ∀ᵐ x ∂volume, x ∉ K → fn (w i) x = 0 := by
      have hwi : fn (w i) =ᵐ[volume] fun x ↦ θ i x * (Ω : Set V).indicator (fn u) x := by
        simpa only [Opens.coe_top, Measure.restrict_univ] using hw i
      filter_upwards [hwi] with x hx hnot
      rw [hx]
      by_cases hxΩ : x ∈ (Ω : Set V)
      · have hxθ : x ∉ tsupport (θ i) := fun h ↦ hnot ⟨h, subset_closure hxΩ⟩
        rw [image_eq_zero_of_notMem_tsupport hxθ, zero_mul]
      · rw [indicator_of_notMem hxΩ, mul_zero]
    apply SobolevEuclidean.restrictL_mem_zero_of_translate_support hp (w i) hK hzero (y i)
    rintro t ht _ ⟨z, hz, rfl⟩
    exact hy i (hs i i.property) z ⟨hz.2, interior_subset (hθU i hz.1)⟩ t ht
  have hv₀ : fn (u - ∑ i, v i) =ᵐ[volume.restrict (Ω : Set V)] fun x ↦ θ₀ x * fn u x := by
    filter_upwards [fn_sub u (∑ i, v i), fn_finset_sum Finset.univ v, ae_all_iff.2 hv]
      with x hsub hsum' hx
    rw [hsub, Pi.sub_apply, hsum', Finset.sum_apply]
    simp only [hx]
    rw [← Finset.sum_mul]
    have hpartition : ∑ i, θ i x = 1 - θ₀ x := by linarith only [hsum x]
    rw [hpartition]
    ring
  let K₀ := tsupport θ₀ ∩ closure (Ω : Set V)
  have hK₀ : IsCompact K₀ := hb.isCompact_closure.inter_left (isClosed_tsupport θ₀)
  have hK₀Ω : K₀ ⊆ Ω := by
    rintro x ⟨hxθ, hxcl⟩
    by_contra hx
    have hxf : x ∈ frontier (Ω : Set V) := by
      rw [Ω.isOpen.frontier_eq]
      exact ⟨hxcl, hx⟩
    exact disjoint_left.1 hθ₀f hxθ hxf
  have hv₀mem : u - ∑ i, v i ∈ SobolevEuclideanZero N 1 p Ω := by
    refine mem_zero_of_ae_eq_zero_compl_isCompact hp _ hK₀ hK₀Ω ?_
    filter_upwards [hv₀, ae_restrict_mem Ω.isOpen.measurableSet] with x hx hxΩ hnot
    rw [hx, image_eq_zero_of_notMem_tsupport (fun h ↦ hnot ⟨h, subset_closure hxΩ⟩), zero_mul]
  rw [show u = (u - ∑ i, v i) + ∑ i, v i by abel]
  exact add_mem hv₀mem (Submodule.sum_mem _ fun i _ ↦ hvmem i)

end HasSegmentProperty
