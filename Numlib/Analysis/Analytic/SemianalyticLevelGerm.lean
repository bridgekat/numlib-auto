/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Analytic.SubanalyticGraphOperations

/-!
# Nonzero analytic equations carrying semianalytic germs of empty interior
-/

open Filter Metric Set Topology

namespace RealAnalyticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem semianalytic_biInter_finset {ι : Type*} {I : Finset ι}
    {S : ι → Set E} (hS : ∀ i ∈ I, IsSemianalytic (S i)) :
    IsSemianalytic (⋂ i ∈ I, S i) := by
  have he : (⋂ i ∈ I, S i) = (⋃ i ∈ I, (S i)ᶜ)ᶜ := by
    ext x
    simp
  rw [he]
  exact (IsSemianalytic.biUnion_finset (fun i hi => (hS i hi).compl)).compl

/-- A basic local semianalytic presentation becomes an ambient semianalytic set
after restriction to a closed semianalytic subset of its domain. -/
theorem IsBasicSemianalyticOn.inter_closed_patch {B U T : Set E}
    (hB : IsBasicSemianalyticOn U B) (hTU : T ⊆ U) (hT : IsSemianalytic T)
    (hcl : IsClosed T) : IsSemianalytic (B ∩ T) := by
  obtain ⟨p, q, hp, hq, rfl⟩ := hB
  have hzero : IsSemianalytic ({0} : Set ℝ) := by
    simpa using isSemianalytic_setOf_eq (analyticOnNhd_id (s := (univ : Set ℝ)))
      (analyticOnNhd_const (v := (0 : ℝ)))
  have hpos : IsSemianalytic (Ioi (0 : ℝ)) := by
    change IsSemianalytic {x : ℝ | 0 < x}
    exact isSemianalytic_setOf_lt (analyticOnNhd_const (v := (0 : ℝ)))
      (analyticOnNhd_id (s := (univ : Set ℝ)))
  have hA := semianalytic_biInter_finset (I := p) (S := fun f => T ∩ f ⁻¹' {0})
    (fun f hf => hzero.inter_preimage_of_isClosed hT hcl ((hp f hf).mono hTU))
  have hB := semianalytic_biInter_finset (I := q) (S := fun f => T ∩ f ⁻¹' Ioi 0)
    (fun f hf => hpos.inter_preimage_of_isClosed hT hcl ((hq f hf).mono hTU))
  convert hT.inter (hA.inter hB) using 1
  ext x
  simp only [mem_inter_iff, mem_iInter, mem_preimage, mem_singleton_iff, mem_Ioi, mem_ofPred_eq]
  constructor
  · rintro ⟨⟨hx, he, hi⟩, hT⟩
    exact ⟨hT, (fun f hf => ⟨hT, he f hf⟩), fun f hf => ⟨hT, hi f hf⟩⟩
  · rintro ⟨hx, he, hi⟩
    exact ⟨⟨hTU hx, (fun f hf => (he f hf).2), fun f hf => (hi f hf).2⟩, hx⟩

private theorem exists_patch_in_nonzero_level_germ_of_closed_nhds
    {S : Set E} {x : E} (hS : IsSemianalytic S) (hInt : interior S = ∅)
    (hx : x ∈ closure S)
    (hpatch : ∀ U ∈ 𝓝 x, ∃ T ∈ 𝓝 x, T ⊆ U ∧ IsClosed T ∧ IsSemianalytic T) :
    ∃ (A : Set E) (f : E → ℝ),
      A ⊆ S ∧ IsSemianalytic A ∧ x ∈ closure A ∧ AnalyticAt ℝ f x ∧
      f x = 0 ∧ ¬ (f =ᶠ[𝓝 x] 0) ∧ ∀ y ∈ A, f y = 0 := by
  classical
  obtain ⟨U, hU, hxU, p, hp, he⟩ := hS x
  have hxSU : x ∈ closure (S ∩ U) := by
    rw [mem_closure_iff_nhdsWithin_neBot,
      nhdsWithin_inter_of_mem' (nhdsWithin_le_nhds (hU.mem_nhds hxU))]
    exact mem_closure_iff_nhdsWithin_neBot.mp hx
  rw [he, Finset.closure_biUnion] at hxSU
  obtain ⟨B, hBp, hxB⟩ := mem_iUnion₂.mp hxSU
  have hBS : B ⊆ S := by
    intro y hy
    have hy' : y ∈ S ∩ U := he ▸ mem_iUnion₂.mpr ⟨B, hBp, hy⟩
    exact hy'.1
  obtain ⟨eqs, ineqs, heqs, hine, hB⟩ := hp B hBp
  have hn : ∃ f ∈ eqs, ¬ (f =ᶠ[𝓝 x] 0) := by
    by_contra! hn
    have hzero : ∀ᶠ y in 𝓝 x, ∀ f ∈ eqs, f y = 0 := by
      have h := eventually_all.mpr (fun f : eqs => hn f f.2)
      exact h.mono fun y hy f hf => hy ⟨f, hf⟩
    obtain ⟨W, hW, hWo, hxW⟩ := _root_.mem_nhds_iff.mp (hzero.and (hU.mem_nhds hxU))
    obtain ⟨y, hyW, hy⟩ := (_root_.mem_closure_iff.mp hxB) W hWo hxW
    have hyU : y ∈ U := (hW hyW).2
    have hyI : ∀ f ∈ ineqs, 0 < f y := (hB ▸ hy).2.2
    have hI : ∀ᶠ z in 𝓝 y, ∀ f ∈ ineqs, 0 < f z := by
      have h : ∀ f : ineqs, ∀ᶠ z in 𝓝 y, 0 < (f : E → ℝ) z := fun f =>
        ((hine f f.2 y hyU).continuousAt).eventually_mem (Ioi_mem_nhds (hyI f f.2))
      exact (eventually_all.mpr h).mono fun z hz f hf => hz ⟨f, hf⟩
    have hS' : S ∈ 𝓝 y := by
      filter_upwards [hI, hWo.mem_nhds hyW] with z hz hzW
      exact hBS (hB.symm ▸ ⟨(hW hzW).2, (hW hzW).1, hz⟩)
    have hInt' := mem_interior_iff_mem_nhds.mpr hS'
    simp only [hInt, mem_empty_iff_false] at hInt'
  obtain ⟨f, hf, hfn⟩ := hn
  have hfA : AnalyticAt ℝ f x := heqs f hf x hxU
  have hzeroB : ∀ y ∈ B, f y = 0 := fun y hy => (hB ▸ hy).2.1 f hf
  have hfx : f x = 0 := by
    have : (𝓝[B] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hxB
    have hlim : Tendsto f (𝓝[B] x) (𝓝 (f x)) := hfA.continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
    have he : f =ᶠ[𝓝[B] x] fun _ => 0 :=
      Filter.Eventually.mono self_mem_nhdsWithin fun y hy => hzeroB y hy
    exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' he.symm)
  obtain ⟨T, hTx, hTU, hTc, hTs⟩ := hpatch U (hU.mem_nhds hxU)
  have hxT : x ∈ closure (B ∩ T) := by
    rw [mem_closure_iff_nhdsWithin_neBot,
      nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds hTx)]
    exact mem_closure_iff_nhdsWithin_neBot.mp hxB
  exact ⟨B ∩ T, f, inter_subset_left.trans hBS,
    IsBasicSemianalyticOn.inter_closed_patch ⟨eqs, ineqs, heqs, hine, hB⟩ hTU hTs hTc,
    hxT, hfA, hfx, hfn, fun y hy => hzeroB y hy.1⟩


/-- At a closure point of a semianalytic set of empty interior in a real inner
product space, some accumulating semianalytic patch lies in the zero set of
a nonzero analytic germ. -/
theorem IsSemianalytic.exists_closed_patch_in_nonzero_level_germ
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {S : Set H} {x : H} (hS : IsSemianalytic S) (hInt : interior S = ∅)
    (hx : x ∈ closure S) :
    ∃ (A : Set H) (f : H → ℝ),
      A ⊆ S ∧ IsSemianalytic A ∧ x ∈ closure A ∧ AnalyticAt ℝ f x ∧
      f x = 0 ∧ ¬ (f =ᶠ[𝓝 x] 0) ∧ ∀ y ∈ A, f y = 0 := by
  apply exists_patch_in_nonzero_level_germ_of_closed_nhds hS hInt hx
  intro U hU
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hU
  exact ⟨closedBall x (r / 2), closedBall_mem_nhds _ (half_pos hr),
    (closedBall_subset_ball (half_lt_self hr)).trans hball, isClosed_closedBall,
    isSemianalytic_closedBall _ _⟩

/-- Every neighborhood in a finite-dimensional real normed space contains
a closed semianalytic neighborhood of its center. -/
theorem exists_closed_semianalytic_nhds_subset [FiniteDimensional ℝ E]
    {x : E} {U : Set E} (hU : U ∈ 𝓝 x) :
    ∃ T ∈ 𝓝 x, T ⊆ U ∧ IsClosed T ∧ IsSemianalytic T := by
  let H := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  let e : E ≃L[ℝ] H :=
    (LinearEquiv.ofFinrankEq E H (by simp [H])).toContinuousLinearEquiv
  have hU' : e.symm ⁻¹' U ∈ 𝓝 (e x) := by
    exact e.symm.continuous.continuousAt.preimage_mem_nhds (by simpa using hU)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hU'
  let T := e ⁻¹' closedBall (e x) (r / 2)
  refine ⟨T, e.continuous.continuousAt.preimage_mem_nhds (closedBall_mem_nhds _ (half_pos hr)),
    ?_, isClosed_closedBall.preimage e.continuous,
    (isSemianalytic_closedBall _ _).preimage (e.toContinuousLinearMap.analyticOnNhd univ)⟩
  intro y hy
  have hy' := hball (closedBall_subset_ball (half_lt_self hr) hy)
  simpa only [mem_preimage, e.symm_apply_apply] using hy'

/-- The nonzero level-germ criterion uses the given norm topology in any
finite-dimensional real normed space. -/
theorem IsSemianalytic.exists_closed_patch_in_nonzero_level_germ_finiteDimensional
    [FiniteDimensional ℝ E] {S : Set E} {x : E}
    (hS : IsSemianalytic S) (hInt : interior S = ∅) (hx : x ∈ closure S) :
    ∃ (A : Set E) (f : E → ℝ),
      A ⊆ S ∧ IsSemianalytic A ∧ x ∈ closure A ∧ AnalyticAt ℝ f x ∧
      f x = 0 ∧ ¬ (f =ᶠ[𝓝 x] 0) ∧ ∀ y ∈ A, f y = 0 := by
  apply exists_patch_in_nonzero_level_germ_of_closed_nhds hS hInt hx
  exact fun _ hU => exists_closed_semianalytic_nhds_subset hU

end RealAnalyticGeometry
