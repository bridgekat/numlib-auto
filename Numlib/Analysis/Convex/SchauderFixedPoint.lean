/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.ThirdParty.FixedPoint.Brouwer
import Numlib.Analysis.Normed.Operator.CompactMap
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.Sequences
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Schauder's fixed-point theorem

A continuous self-map of a nonempty closed convex subset of a real normed space has a fixed
point if its image has compact closure. Approximate fixed points come from finite convex hulls,
and relative compactness gives a convergent subsequence of their images.

## Main results

* `exists_fixedPoint_of_isCompact_closure_image` gives a fixed point from relative compactness
  of the image.
-/

open Filter Function Metric Set
open scoped Topology

section Schauder

private theorem approximate_fixed_point_of_brouwer
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {K : Set V} (hK : Convex ℝ K) (hne : K.Nonempty) {T : V → V}
    (hT : ContinuousOn T K) (hTK : MapsTo T K K)
    (hc : TotallyBounded (T '' K)) {ε : ℝ} (hε : 0 < ε) :
    ∃ x ∈ K, ‖x - T x‖ < ε := by
  let F (x : K) := T x
  have hF : Continuous F := continuousOn_iff_continuous_domRestrict.mp hT
  have hFrange : range F = T '' K := by
    ext x
    constructor
    · rintro ⟨⟨y, hy⟩, rfl⟩
      exact ⟨y, hy, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨⟨y, hy⟩, rfl⟩
  obtain ⟨t, ht, U, hU, hUmem, hErr⟩ :=
    hF.exists_finset_mem_convexHull_norm_sub_lt (hFrange.symm ▸ hc) hε
  let W := Submodule.span ℝ (t : Set V)
  let D := W.subtype ⁻¹' convexHull ℝ (t : Set V)
  let _ : FiniteDimensional ℝ W := FiniteDimensional.span_of_finite ℝ t.finite_toSet
  have hW : convexHull ℝ (t : Set V) ⊆ W :=
    convexHull_min Submodule.subset_span W.convex
  have hD : Convex ℝ D := (convex_convexHull ℝ _).linear_preimage W.subtype
  have hDcompact : IsCompact D :=
    W.closed_of_finiteDimensional.isClosedEmbedding_subtypeVal.isCompact_preimage
      (t.finite_toSet.isCompact_convexHull ℝ)
  have hFK : range F ⊆ K := hFrange.symm ▸ hTK.image_subset
  have hKsub : convexHull ℝ (t : Set V) ⊆ K :=
    convexHull_min (ht.trans hFK) hK
  let I (x : D) : K := ⟨(x : W), hKsub x.property⟩
  have hI : Continuous I :=
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  let G : C(D, D) :=
    ⟨fun x => ⟨⟨U (I x), hW (hUmem (I x))⟩, hUmem (I x)⟩,
      ((hU.comp hI).subtype_mk _).subtype_mk _⟩
  obtain ⟨x₀, hx₀⟩ := hne
  have hDne : D.Nonempty := ⟨⟨U ⟨x₀, hx₀⟩, hW (hUmem ⟨x₀, hx₀⟩)⟩, hUmem ⟨x₀, hx₀⟩⟩
  obtain ⟨x, hx⟩ := Numlib.FixedPoint.brouwer_fixed_point D hD hDcompact hDne G
  have hval : U (I x) = (I x : V) :=
    congrArg (fun d : D => ((d : W) : V)) hx
  refine ⟨(I x : V), (I x).property, ?_⟩
  simpa only [hval] using hErr (I x)

/-- Schauder's fixed-point argument from the finite-dimensional theorem.
A continuous self-map of a closed convex set with relatively compact
image has a fixed point. -/
theorem exists_fixedPoint_of_isCompact_closure_image
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {K : Set V} (hK : Convex ℝ K) (hclosed : IsClosed K) (hne : K.Nonempty)
    {T : V → V} (hT : ContinuousOn T K) (hTK : MapsTo T K K)
    (hc : IsCompact (closure (T '' K))) :
    ∃ x ∈ K, T x = x := by
  have htb : TotallyBounded (T '' K) := hc.totallyBounded.subset subset_closure
  let e (n : ℕ) := 1 / ((n : ℝ) + 1)
  have he (n : ℕ) : 0 < e n := by
    dsimp [e]
    positivity
  choose x hx hErr using fun n => approximate_fixed_point_of_brouwer
    hK hne hT hTK htb (he n)
  obtain ⟨y, hy, φ, hφ, hlim⟩ :=
    hc.tendsto_subseq (fun n => subset_closure (mem_image_of_mem T (hx n)))
  have hyK : y ∈ K := closure_minimal hTK.image_subset hclosed hy
  have helim : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hdist : Tendsto (fun n => ‖x (φ n) - T (x (φ n))‖) atTop (𝓝 0) :=
    squeeze_zero (fun _ => norm_nonneg _) (fun n => (hErr (φ n)).le)
      (helim.comp hφ.tendsto_atTop)
  have hsmall : Tendsto (fun n => x (φ n) - T (x (φ n))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact hdist
  have hxlim : Tendsto (fun n => x (φ n)) atTop (𝓝 y) := by
    simpa only [Function.comp_apply, sub_add_cancel, zero_add] using hsmall.add hlim
  have hTin : Tendsto (fun n => x (φ n)) atTop (𝓝[K] y) :=
    tendsto_nhdsWithin_iff.mpr ⟨hxlim, .of_forall fun n => hx (φ n)⟩
  exact ⟨y, hyK, tendsto_nhds_unique ((hT y hyK).tendsto.comp hTin) hlim⟩


end Schauder
