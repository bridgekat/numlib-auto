/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.TriangularCellFlux
import NumlibSurface.ElmanSilvesterWathen.Chapter03.TriangularTaylorHoodCoarseTransfer

/-! # A fitted triangular Fortin correction preserving cell divergence means -/

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 MeasureTheory Set TopologicalSpace

noncomputable section

local notation "V" => FlowSpace 2
local notation "p₂" => ENNReal.ofNat_ne_top (n := 2)

variable {D : Opens V} (M : Triangulation D)
variable [IsFiniteMeasure (volume.restrict (D : Set V))]

local notation "I" => StokesTriangleInteriorIncidence M
local notation "U" => StokesVelocity D

local instance : Fintype I := Fintype.ofFinite I

private def triangleCellDivergenceL (K : M.elems) : U →L[ℝ] ℝ :=
  stokesPressureForm D (stokesTriangleMacroExpansion M id (fun i => if i = K then 1 else 0))

omit [IsFiniteMeasure (volume.restrict (D : Set V))] in
private theorem triangleCellDivergenceL_apply (K : M.elems) (v : U) :
    triangleCellDivergenceL M K v = ∫ x in M.K K, stokesDivergence D v x := by
  rw [triangleCellDivergenceL, stokesPressureForm_triangleMacroExpansion]
  simp

/-- Sum the physical midpoint tests. Each orientation supplies half the
required flux correction. -/
def stokesTriangleFluxCorrection (hI : M.InteriorEdgesSubset) (hfront : M.FrontierSubsetEdges)
    (u : U) : stokesTriangleP2Velocity M hfront :=
  ∑ s : I, (stokesTriangleIncidenceFlux M s.val.1 s.val.2 u /
    (2 * (s.toMidpointEdge hI).transverseFlux)) • (s.toMidpointEdge hI).transverseTest hfront

omit [IsFiniteMeasure (volume.restrict (D : Set V))] in
open scoped Classical in
private theorem sum_incidence_left (K : M.elems) (F : M.elems → Fin 3 → ℝ) :
    (∑ s : I, if s.val.1 = K then F s.val.1 s.val.2 else 0) =
      ∑ a : Fin 3, if M.IsBoundaryEdge K a then 0 else F K a := by
  classical
  let A := Finset.univ.filter (fun s : I => s.val.1 = K)
  let B := Finset.univ.filter (fun a : Fin 3 => ¬ M.IsBoundaryEdge K a)
  have hA : (∑ s : I, if s.val.1 = K then F s.val.1 s.val.2 else 0) =
      ∑ s ∈ A, F s.val.1 s.val.2 := (Finset.sum_filter _ _).symm
  have hB : (∑ a ∈ B, F K a) =
      ∑ a : Fin 3, if M.IsBoundaryEdge K a then 0 else F K a := by
    unfold B
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases ha : M.IsBoundaryEdge K a <;> simp [ha]
  rw [hA, ← hB]
  refine Finset.sum_bij (fun s _ => s.val.2) ?_ ?_ ?_ ?_
  · intro s hs
    have hK := (Finset.mem_filter.mp hs).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hK ▸ s.property⟩
  · intro s hs t ht e
    exact Subtype.ext (Prod.ext
      ((Finset.mem_filter.mp hs).2.trans (Finset.mem_filter.mp ht).2.symm) e)
  · intro a ha
    exact ⟨⟨(K, a), (Finset.mem_filter.mp ha).2⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
  · intro s hs
    rw [(Finset.mem_filter.mp hs).2]

set_option maxHeartbeats 5000000 in
-- Cell moments are linear and reversing an interior incidence reverses the flux.
/-- The correction realizes the cell divergence integrals of the continuous
field whenever its exterior component traces vanish. -/
theorem stokesTriangleFluxCorrection_integrated (hI : M.InteriorEdgesSubset)
    (hfront : M.FrontierSubsetEdges) (u : U) (hu : ∀ i, M.traceL 2 p₂ (u i) = 0)
    (K : M.elems) :
    (∫ x in M.K K, stokesDivergence D (stokesTriangleFluxCorrection M hI hfront u).val x) =
      ∫ x in M.K K, stokesDivergence D u x := by
  classical
  let F (s : I) := stokesTriangleIncidenceFlux M s.val.1 s.val.2 u
  let c (s : I) := F s / (2 * (s.toMidpointEdge hI).transverseFlux)
  have hrow (s : I) :
      c s * (∫ x in M.K K, stokesDivergence D ((s.toMidpointEdge hI).transverseTest hfront).val x) =
        (if s.val.1 = K then F s / 2 else 0) + (if s.partner.val.1 = K then -(F s / 2) else 0) := by
    let e := s.toMidpointEdge hI
    have he : e.left = s.val.1 := rfl
    have he' : e.right = s.partner.val.1 := rfl
    have hf := e.transverseFlux_pos
    have hc : c s * e.transverseFlux = F s / 2 := by
      change (F s / (2 * e.transverseFlux)) * e.transverseFlux = F s / 2
      field_simp [hf.ne']
    by_cases h : s.val.1 = K
    · have hn : s.partner.val.1 ≠ K := h ▸ s.isPartner.1
      simp only [h, hn, ite_true, ite_false, add_zero]
      rw [← h, ← he, e.transverseTest_integral_left hfront]
      exact hc
    · by_cases h' : s.partner.val.1 = K
      · simp only [h, h', ite_false, ite_true, zero_add]
        rw [← h', ← he', e.transverseTest_integral_right hfront, mul_neg, hc]
      · simp only [h, h', ite_false, add_zero]
        have hleft : K ≠ e.left := fun hh => h (he ▸ hh.symm)
        have hright : K ≠ e.right := fun hh => h' (he' ▸ hh.symm)
        rw [e.transverseTest_integral_zero hfront K hleft hright, mul_zero]
  have hswap : (∑ s : I, if s.partner.val.1 = K then -(F s / 2) else 0) =
      ∑ s : I, if s.val.1 = K then F s / 2 else 0 := by
    let p : I ≃ I :=
      ⟨StokesTriangleInteriorIncidence.partner, StokesTriangleInteriorIncidence.partner,
        StokesTriangleInteriorIncidence.partner_involutive,
        StokesTriangleInteriorIncidence.partner_involutive⟩
    refine Fintype.sum_equiv p _ _ fun s => ?_
    have hf : F s.partner = -F s := stokesTriangleIncidenceFlux_partner M hI s.isPartner u
    change (if s.partner.val.1 = K then -(F s / 2) else 0) =
      (if s.partner.val.1 = K then F s.partner / 2 else 0)
    rw [hf, neg_div]
  rw [← triangleCellDivergenceL_apply M K]
  change triangleCellDivergenceL M K ((∑ s : I,
    c s • (s.toMidpointEdge hI).transverseTest hfront : stokesTriangleP2Velocity M hfront).val) = _
  rw [← Submodule.subtype_apply]
  simp only [map_sum, map_smul, smul_eq_mul, Submodule.subtype_apply,
    triangleCellDivergenceL_apply, hrow]
  rw [Finset.sum_add_distrib, hswap, ← Finset.sum_add_distrib]
  calc
    _ = ∑ s : I, if s.val.1 = K then F s else 0 := by
      refine Finset.sum_congr rfl fun s _ => ?_
      split_ifs <;> ring
    _ = ∑ a : Fin 3, stokesTriangleIncidenceFlux M K a u := by
      rw [sum_incidence_left M K (fun J a => stokesTriangleIncidenceFlux M J a u)]
      refine Finset.sum_congr rfl fun a _ => ?_
      split
      · exact (stokesTriangleIncidenceFlux_eq_zero_of_boundary M ‹_› u hu).symm
      · rfl
    _ = _ := (stokesTriangle_integral_divergence_eq_incidenceFlux M K u).symm

omit [IsFiniteMeasure (volume.restrict (D : Set V))] in
open scoped Classical in
private theorem incidence_card_bound (K : M.elems) :
    (Finset.univ.filter (fun s : I => s.val.1 = K ∨ s.partner.val.1 = K)).card ≤ 6 := by
  classical
  let A := Finset.univ.filter (fun s : I => s.val.1 = K ∨ s.partner.val.1 = K)
  let f (s : A) : Fin 3 ⊕ Fin 3 :=
    if s.val.val.1 = K then Sum.inl s.val.val.2 else Sum.inr s.val.partner.val.2
  have hinj : Function.Injective f := by
    intro s t h
    have hs := (Finset.mem_filter.mp s.property).2
    have ht := (Finset.mem_filter.mp t.property).2
    by_cases hs₁ : s.val.val.1 = K <;> by_cases ht₁ : t.val.val.1 = K
    · have h₂ : s.val.val.2 = t.val.val.2 := by
        simpa only [f, hs₁, ht₁, ite_true, Sum.inl.injEq] using h
      exact Subtype.ext (Subtype.ext (Prod.ext (hs₁.trans ht₁.symm) h₂))
    · simp [f, hs₁, ht₁] at h
    · simp [f, hs₁, ht₁] at h
    · have hs₂ := hs.resolve_left hs₁
      have ht₂ := ht.resolve_left ht₁
      have h₂ : s.val.partner.val.2 = t.val.partner.val.2 := by
        simpa only [f, hs₁, ht₁, ite_false, Sum.inr.injEq] using h
      apply Subtype.ext
      exact StokesTriangleInteriorIncidence.partner_involutive.injective
        (Subtype.ext (Prod.ext (hs₂.trans ht₂.symm) h₂))
  have h := Fintype.card_le_of_injective f hinj
  simpa only [Fintype.card_coe, Fintype.card_sum, Fintype.card_fin, Nat.reduceAdd] using h

set_option maxHeartbeats 3200000 in
-- At most three outgoing and three incoming incidences meet any fixed cell.
omit [IsFiniteMeasure (volume.restrict (D : Set V))] in
/-- The correction's viscous energy is controlled by the weighted sum of its
squared flux coefficients and a common bound on the individual midpoint energies. -/
theorem stokesTriangleFluxCorrection_energy_le (hI : M.InteriorEdgesSubset)
    (hfront : M.FrontierSubsetEdges) (u : U) {B : ℝ}
    (hB : ∀ s : I,
      let w := ((s.toMidpointEdge hI).transverseTest hfront).val
      stokesVelocityForm D w w ≤ B) :
    let w := (stokesTriangleFluxCorrection M hI hfront u).val
    stokesVelocityForm D w w ≤ (6 * B) *
      ∑ s : I, (stokesTriangleIncidenceFlux M s.val.1 s.val.2 u /
        (2 * (s.toMidpointEdge hI).transverseFlux)) ^ 2 := by
  classical
  intro w
  let A (K : M.elems) := Finset.univ.filter (fun s : I => s.val.1 = K ∨ s.partner.val.1 = K)
  let c (s : I) := stokesTriangleIncidenceFlux M s.val.1 s.val.2 u /
    (2 * (s.toMidpointEdge hI).transverseFlux)
  let v (s : I) := ((s.toMidpointEdge hI).transverseTest hfront).val
  have hlocal (K : M.elems) (s : I) (h : s ∉ A K) (i : Fin 2) :
      SobolevMultiIndex.fn (v s i) =ᵐ[volume.restrict (M.K K)] 0 := by
    have h₀ : ¬ (s.val.1 = K ∨ s.partner.val.1 = K) :=
      fun he => h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩)
    have h₁ : K ≠ (s.toMidpointEdge hI).left := fun he => h₀ (Or.inl he.symm)
    have h₂ : K ≠ (s.toMidpointEdge hI).right := fun he => h₀ (Or.inr he.symm)
    exact (s.toMidpointEdge hI).normalizedMidpointVelocity_ae_zero hfront
      (s.toMidpointEdge hI).transverseDirection K h₁ h₂ i
  have hw : w = ∑ s : I, c s • v s := by
    unfold w stokesTriangleFluxCorrection
    rw [← Submodule.subtype_apply, map_sum]
    simp only [map_smul, Submodule.subtype_apply]
    rfl
  rw [hw]
  exact stokesTriangle_patchEnergy_sum_le M A 6 (incidence_card_bound M) v hlocal B hB c

/-- The conforming velocity transfer adds a physical edge correction to
the homogeneous affine averaging interpolant. -/
def stokesTriangleFortinTransfer (hI : M.InteriorEdgesSubset)
    (hfront : M.FrontierSubsetEdges) (u : U) : stokesTriangleP2Velocity M hfront :=
  let w := stokesTriangleP1AveragingVelocity M hfront u
  w + stokesTriangleFluxCorrection M hI hfront (u - w.val)

/-- The transferred test agrees with the homogeneous input on the weak
divergence integral in every physical triangle. -/
theorem stokesTriangleFortinTransfer_integrated
    (hI : M.InteriorEdgesSubset) (hfront : M.FrontierSubsetEdges)
    (u : U) (hu : ∀ i, M.traceL 2 p₂ (u i) = 0) (K : M.elems) :
    (∫ x in M.K K, stokesDivergence D (stokesTriangleFortinTransfer M hI hfront u).val x) =
      ∫ x in M.K K, stokesDivergence D u x := by
  let w := stokesTriangleP1AveragingVelocity M hfront u
  have hv (i : Fin 2) : M.traceL 2 p₂ ((u - w.val) i) = 0 := by
    change M.traceL 2 p₂ (u i - w.val i) = 0
    have hw := (M.traceFamily hI).traceL_eq_zero_of_mem_zero p₂
      (stokesTriangleP2Velocity_le_zeroBoundary M hfront w.property i)
    rw [M.traceFamily_traceL hI] at hw
    have hw' : M.traceL 2 p₂ (w.val i) = 0 := hw
    rw [map_sub, hu i, hw', sub_zero]
  have h := stokesTriangleFluxCorrection_integrated M hI hfront (u - w.val) hv K
  simp only [← triangleCellDivergenceL_apply] at h ⊢
  change triangleCellDivergenceL M K
    (w.val + (stokesTriangleFluxCorrection M hI hfront (u - w.val)).val) = _
  rw [map_add, h, map_sub, add_sub_cancel]

/-- The same transferred test preserves the divergence pairing for every
piecewise constant macroelement pressure on the mesh. -/
theorem stokesTriangleFortinTransfer_macroPressure
    (hI : M.InteriorEdgesSubset) (hfront : M.FrontierSubsetEdges)
    (u : U) (hu : ∀ i, M.traceL 2 p₂ (u i) = 0)
    {A : Type*} (owner : M.elems → A) (p : stokesTriangleMacroPressure M owner) :
    stokesPressureForm D p.val (stokesTriangleFortinTransfer M hI hfront u).val =
      stokesPressureForm D p.val u := by
  obtain ⟨c, hc⟩ := p.property
  rw [← hc, stokesPressureForm_triangleMacroExpansion, stokesPressureForm_triangleMacroExpansion]
  exact Finset.sum_congr rfl fun K _ => congrArg (c (owner K) * ·)
    (stokesTriangleFortinTransfer_integrated M hI hfront u hu K)

end
end ElmanSilvesterWathen.Chapter03
