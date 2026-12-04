/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Analytic.FiniteFiberComplement
import Numlib.Analysis.Analytic.SubanalyticResidualBound

/-!
# Transport of bounded subanalytic complementation
-/

open Bornology Set
open scoped ENat

namespace RealAnalyticGeometry

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- Complementation of bounded subanalytic sets implies unrestricted local complementation. -/
theorem IsSubanalytic.compl_of_hasBoundedSubanalyticComplement
    {S : Set E} (hS : IsSubanalytic S) (hE : HasBoundedSubanalyticComplement E) :
    IsSubanalytic Sᶜ := by
  intro p
  obtain ⟨U, hU, hpU, -, hbU, hsU⟩ :=
    exists_bounded_semianalytic_nhds_subset isOpen_univ (mem_univ p)
  have h := hE (S ∩ U) (hbU.subset inter_subset_right) (hS.inter hsU.isSubanalytic)
  refine (h p).congr_on_open hU hpU ?_
  ext x
  simp only [mem_inter_iff, mem_compl_iff]
  tauto

/-- Bounded subanalytic complementation holds in dimension zero. -/
theorem hasBoundedSubanalyticComplement_of_finrank_zero (h : Module.finrank ℝ E = 0) :
    HasBoundedSubanalyticComplement E := by
  intro S _ _
  have hz := finrank_zero_iff_forall_zero.mp h
  by_cases h0 : (0 : E) ∈ S
  · have he : Sᶜ = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx => hx (hz x ▸ h0)
    rw [he]
    exact isSemianalytic_empty.isSubanalytic
  · have he : S = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx => h0 (hz x ▸ hx)
    rw [he, compl_empty]
    have hU : IsSemianalytic (univ : Set E) := by
      simpa using isSemianalytic_setOf_eq
        (analyticOnNhd_const (v := (0 : ℝ)) (s := univ))
        (analyticOnNhd_const (v := (0 : ℝ)))
    exact hU.isSubanalytic

/-- Bounded subanalytic complementation is preserved by continuous linear equivalences. -/
theorem HasBoundedSubanalyticComplement.of_continuousLinearEquiv
    (hE : HasBoundedSubanalyticComplement E) (e : E ≃L[ℝ] F) :
    HasBoundedSubanalyticComplement F := by
  intro S hb hS
  have hV : IsSubanalytic (e ⁻¹' S) := hS.preimage (e.toContinuousLinearMap.analyticOnNhd univ)
  have hbV : IsBounded (e ⁻¹' S) := by
    rw [← e.image_symm_eq_preimage]
    exact e.symm.toContinuousLinearMap.lipschitzWith.isBounded_image hb
  have h := (hE _ hbV hV).preimage (e.symm.toContinuousLinearMap.analyticOnNhd univ)
  change IsSubanalytic (e.symm ⁻¹' (e ⁻¹' S)ᶜ) at h
  simpa only [← preimage_compl, e.symm_preimage_preimage] using h

/-- Bounded subanalytic complementation transfers between spaces of equal finite dimension. -/
theorem HasBoundedSubanalyticComplement.of_finrank_eq
    (hE : HasBoundedSubanalyticComplement E) (h : Module.finrank ℝ E = Module.finrank ℝ F) :
    HasBoundedSubanalyticComplement F :=
  hE.of_continuousLinearEquiv (LinearEquiv.ofFinrankEq E F h).toContinuousLinearEquiv

/-- Bounded subanalytic complementation in a product implies it in the first factor. -/
theorem HasBoundedSubanalyticComplement.of_prod_left
    (h : HasBoundedSubanalyticComplement (E × F)) :
    HasBoundedSubanalyticComplement E := by
  intro S hb hS
  have hZ : IsSemianalytic ({0} : Set F) := by
    simpa using isSemianalytic_setOf_eq_finiteDimensional
      (analyticOnNhd_id (s := (univ : Set F))) (analyticOnNhd_const (v := (0 : F)))
  let j := ContinuousLinearMap.inl ℝ E F
  have he : j ⁻¹' (S ×ˢ ({0} : Set F))ᶜ = Sᶜ := by
    ext x
    simp [j]
  exact he ▸ (h _ (hb.prod isBounded_singleton) (hS.prod hZ.isSubanalytic)).preimage
    (j.analyticOnNhd univ)

/-- Bounded subanalytic complementation in a product implies it in the second factor. -/
theorem HasBoundedSubanalyticComplement.of_prod_right
    (h : HasBoundedSubanalyticComplement (E × F)) : HasBoundedSubanalyticComplement F :=
  (h.of_continuousLinearEquiv (ContinuousLinearEquiv.prodComm ℝ E F)).of_prod_left

/-- The finite-fiber complementation step applies in coordinates given by a
continuous linear equivalence with a product. -/
theorem IsSubanalytic.compl_of_bounded_finite_fibers_under_equiv
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {S : Set W} (hS : IsSubanalytic S) (hb : IsBounded S) (e : W ≃L[ℝ] E × F) (N : ℕ)
    (hN : ∀ x : E, ({y : F | (x, y) ∈ e '' S} : Set F).encard ≤ (N : ℕ∞))
    (hE : HasBoundedSubanalyticComplement E) : IsSubanalytic Sᶜ := by
  have hImage : IsSubanalytic (e '' S) := by
    rw [e.image_eq_preimage_symm]
    exact hS.preimage (e.symm.toContinuousLinearMap.analyticOnNhd univ)
  have hbImage : IsBounded (e '' S) := e.toContinuousLinearMap.lipschitzWith.isBounded_image hb
  have h := (hImage.compl_of_bounded_finite_fibers hbImage N hN hE).preimage
    (e.toContinuousLinearMap.analyticOnNhd univ)
  change IsSubanalytic (e ⁻¹' (e '' S)ᶜ) at h
  simpa only [preimage_compl, e.image_eq_preimage_symm, e.preimage_symm_preimage] using h

end RealAnalyticGeometry
