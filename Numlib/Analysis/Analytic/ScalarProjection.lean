/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Analytic.ThinRealImage
import Numlib.Analysis.InnerProductSpace.Projection.Convex

/-!
# Semianalytic graphs of one-dimensional metric projectors
-/

open Set

namespace RealAnalyticGeometry

private theorem mem_range_graph_iff {A B : Type*} (f : A → B) (x : A) (y : B) :
    (x, y) ∈ range (fun z ↦ (z, f z)) ↔ f x = y := by
  simp

private theorem isSemianalytic_setOf_isLeast (K : Set ℝ) :
    IsSemianalytic {x | IsLeast K x} := by
  by_cases h : ∃ x, IsLeast K x
  · obtain ⟨a, ha⟩ := h
    have he : {x | IsLeast K x} = {x | x = a} := by
      ext x
      exact ⟨fun hx ↦ hx.unique ha, fun hx ↦ hx.symm ▸ ha⟩
    rw [he]
    exact isSemianalytic_setOf_eq analyticOnNhd_id analyticOnNhd_const
  · have he : {x | IsLeast K x} = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun x hx ↦ h ⟨x, hx⟩
    exact he ▸ isSemianalytic_empty

private theorem isSemianalytic_setOf_isGreatest (K : Set ℝ) :
    IsSemianalytic {x | IsGreatest K x} := by
  by_cases h : ∃ x, IsGreatest K x
  · obtain ⟨a, ha⟩ := h
    have he : {x | IsGreatest K x} = {x | x = a} := by
      ext x
      exact ⟨fun hx ↦ hx.unique ha, fun hx ↦ hx.symm ▸ ha⟩
    rw [he]
    exact isSemianalytic_setOf_eq analyticOnNhd_id analyticOnNhd_const
  · have he : {x | IsGreatest K x} = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun x hx ↦ h ⟨x, hx⟩
    exact he ▸ isSemianalytic_empty

private theorem bestApprox_real_eq_iff {K : Set ℝ} (hne : K.Nonempty) (hcl : IsClosed K)
    (hc : Convex ℝ K) {x y : ℝ} :
    bestApprox K x = y ↔
      (x = y ∧ y ∈ K) ∨ (x ≤ y ∧ IsLeast K y) ∨ (y ≤ x ∧ IsGreatest K y) := by
  rw [bestApprox_eq_iff hne hcl hc]
  simp only [Real.inner_apply]
  constructor
  · rintro ⟨hy, hinner⟩
    rcases lt_trichotomy x y with hxy | he | hyx
    · refine Or.inr (Or.inl ⟨hxy.le, hy, ?_⟩)
      intro z hz
      by_contra! hn
      have hp := mul_pos_of_neg_of_neg (sub_neg.mpr hxy) (sub_neg.mpr hn)
      exact (hinner z hz).not_gt hp
    · exact Or.inl ⟨he, hy⟩
    · refine Or.inr (Or.inr ⟨hyx.le, hy, ?_⟩)
      intro z hz
      by_contra! hn
      have hp := mul_pos (sub_pos.mpr hyx) (sub_pos.mpr hn)
      exact (hinner z hz).not_gt hp
  · rintro (⟨rfl, hy⟩ | ⟨hxy, hleast⟩ | ⟨hyx, hgreat⟩)
    · exact ⟨hy, fun z hz ↦ by simp⟩
    · exact ⟨hleast.1, fun z hz ↦ mul_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr hxy) (sub_nonneg.mpr (hleast.2 hz))⟩
    · exact ⟨hgreat.1, fun z hz ↦ mul_nonpos_of_nonneg_of_nonpos
        (sub_nonneg.mpr hyx) (sub_nonpos.mpr (hgreat.2 hz))⟩

/-- A nonempty closed convex subanalytic subset of the real line has a
semianalytic metric projector graph. -/
theorem isSemianalytic_graph_bestApprox_real {K : Set ℝ} (hne : K.Nonempty)
    (hcl : IsClosed K) (hc : Convex ℝ K) (hK : IsSubanalytic K) :
    IsSemianalytic (range (fun x ↦ (x, bestApprox K x))) := by
  let D : Set (ℝ × ℝ) := {p | p.1 = p.2} ∩ Prod.snd ⁻¹' K
  let L : Set (ℝ × ℝ) := {p | p.1 ≤ p.2} ∩ Prod.snd ⁻¹' {x | IsLeast K x}
  let U : Set (ℝ × ℝ) := {p | p.2 ≤ p.1} ∩ Prod.snd ⁻¹' {x | IsGreatest K x}
  have hD : IsSemianalytic D := (isSemianalytic_setOf_eq analyticOnNhd_fst analyticOnNhd_snd).inter
    (hK.isSemianalytic_real.preimage analyticOnNhd_snd)
  have hL : IsSemianalytic L := (isSemianalytic_setOf_le analyticOnNhd_fst analyticOnNhd_snd).inter
    ((isSemianalytic_setOf_isLeast K).preimage analyticOnNhd_snd)
  have hU : IsSemianalytic U := (isSemianalytic_setOf_le analyticOnNhd_snd analyticOnNhd_fst).inter
    ((isSemianalytic_setOf_isGreatest K).preimage analyticOnNhd_snd)
  have hgraph : range (fun x ↦ (x, bestApprox K x)) = D ∪ (L ∪ U) := by
    ext ⟨x, y⟩
    rw [mem_range_graph_iff, bestApprox_real_eq_iff hne hcl hc]
    rfl
  rw [hgraph]
  exact hD.union (hL.union hU)

/-- The metric projector onto a nonempty closed convex subanalytic subset of a
one-dimensional real inner product space has a semianalytic graph. -/
theorem isSemianalytic_graph_bestApprox_of_finrank_eq_one {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (hdim : Module.finrank ℝ E = 1) {K : Set E} (hne : K.Nonempty)
    (hcl : IsClosed K) (hc : Convex ℝ K) (hK : IsSubanalytic K) :
    IsSemianalytic (range (fun x ↦ (x, bestApprox K x))) := by
  let b : OrthonormalBasis (Fin 1) ℝ E :=
    (stdOrthonormalBasis ℝ E).reindex (finCongr hdim)
  let e : E ≃ₗᵢ[ℝ] ℝ := b.repr.trans (OrthonormalBasis.singleton (Fin 1) ℝ).repr.symm
  let L : Set ℝ := e.symm ⁻¹' K
  have hmem (v : E) : e v ∈ L ↔ v ∈ K := by
    change e.symm (e v) ∈ K ↔ v ∈ K
    rw [e.symm_apply_apply]
  have hLne : L.Nonempty := by
    obtain ⟨v, hv⟩ := hne
    exact ⟨e v, (hmem v).mpr hv⟩
  have hLcl : IsClosed L := hcl.preimage e.symm.continuous
  have hLcv : Convex ℝ L := hc.linear_preimage e.symm.toLinearEquiv.toLinearMap
  have hLs : IsSubanalytic L := hK.preimage (e.symm.toContinuousLinearEquiv.analyticOnNhd univ)
  have hProj (x y : E) : bestApprox K x = y ↔ bestApprox L (e x) = e y := by
    rw [bestApprox_eq_iff hne hcl hc, bestApprox_eq_iff hLne hLcl hLcv, hmem]
    apply and_congr_right
    intro _
    constructor
    · intro h z hz
      have hle := h (e.symm z) hz
      rw [← e.inner_map_map, map_sub, map_sub, e.apply_symm_apply] at hle
      exact hle
    · intro h z hz
      have hle := h (e z) ((hmem z).mpr hz)
      simpa only [← map_sub, e.inner_map_map] using hle
  let ψ (p : E × E) := (e p.1, e p.2)
  have hψ : AnalyticOnNhd ℝ ψ univ := by
    have ha := e.toContinuousLinearEquiv.analyticOnNhd univ
    exact (ha.comp analyticOnNhd_fst (mapsTo_univ _ _)).prod
      (ha.comp analyticOnNhd_snd (mapsTo_univ _ _))
  have hgraph : range (fun x ↦ (x, bestApprox K x)) =
      ψ ⁻¹' range (fun t ↦ (t, bestApprox L t)) := by
    ext ⟨x, y⟩
    change (x, y) ∈ range (fun w ↦ (w, bestApprox K w)) ↔
      (e x, e y) ∈ range (fun t ↦ (t, bestApprox L t))
    simpa only [mem_range_graph_iff] using hProj x y
  rw [hgraph]
  exact (isSemianalytic_graph_bestApprox_real hLne hLcl hLcv hLs).preimage hψ

end RealAnalyticGeometry
