/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Tactic.Module
import Numlib.Analysis.Calculus.PiecewiseAffine.Facet
import Numlib.Analysis.Convex.Polyhedral.Subdivision

/-!
# Facet adjacency in a polyhedral subdivision

A generic segment avoids all pair intersections of codimension at
least two. Applying connectedness of this segment to two closed
unions of cells gives a pair sharing a facet across any split.
-/

open Set

namespace ConvexAnalysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private theorem exists_mem_open_avoiding_affineSubspaces {I : Type*} [Finite I]
    (A : I → AffineSubspace ℝ E) (hA : ∀ i, A i ≠ ⊤) {U : Set E}
    (ho : IsOpen U) (hne : U.Nonempty) :
    ∃ x ∈ U, ∀ i, x ∉ A i := by
  let _ := FiniteDimensional.completeSpace ℝ E
  have hd : Dense (⋂ i, (A i : Set E)ᶜ) := by
    apply dense_iInter_of_isOpen
    · exact fun i => (A i).isClosed_of_finiteDimensional.isOpen_compl
    · intro i
      apply interior_eq_empty_iff_dense_compl.mp
      by_contra! hi
      have he := isOpen_interior.affineSpan_eq_top hi
      have hh : affineSpan ℝ (interior (A i : Set E)) ≤ A i :=
        affineSpan_le.mpr interior_subset
      rw [he] at hh
      exact hA i (top_le_iff.mp hh)
  obtain ⟨x, hx, hx'⟩ := hd.inter_open_nonempty U ho hne
  exact ⟨x, hx, fun i => mem_iInter.mp hx' i⟩

private theorem affineSpan_insert_ne_top_of_codim {C : Set E}
    (hne : C.Nonempty) (hC : Module.finrank ℝ (vectorSpan ℝ C) + 1 < Module.finrank ℝ E) (x : E) :
    affineSpan ℝ (insert x (affineSpan ℝ C : Set E)) ≠ ⊤ := by
  obtain ⟨p, hp⟩ := hne
  intro he
  have hd := AffineSubspace.direction_affineSpan_insert
    (p₂ := x) (subset_affineSpan ℝ C hp)
  rw [he, AffineSubspace.direction_top, direction_affineSpan] at hd
  have hdim := (Submodule.span ℝ {x -ᵥ p}).finrank_sup_add_finrank_inf_eq (vectorSpan ℝ C)
  rw [← hd, finrank_top] at hdim
  have hone : Module.finrank ℝ (Submodule.span ℝ {x -ᵥ p}) ≤ 1 := by
    by_cases h : x -ᵥ p = 0
    · rw [Submodule.span_singleton_eq_bot.mpr h, finrank_bot]
      exact Nat.zero_le _
    · rw [finrank_span_singleton h]
  omega

omit [FiniteDimensional ℝ E] in
private theorem segment_avoids_affineSubspace {C : AffineSubspace ℝ E} {x y : E}
    (hx : x ∉ C) (hy : y ∉ affineSpan ℝ (insert x (C : Set E))) {z : E}
    (hz : z ∈ segment ℝ x y) : z ∉ C := by
  rintro hzC
  obtain ⟨a, b, ha, hb, hab, h⟩ := hz
  by_cases hb₀ : b = 0
  · subst b
    simp only [add_zero] at hab
    subst a
    simp only [one_smul, zero_smul, add_zero] at h
    exact hx (h ▸ hzC)
  let T := affineSpan ℝ (insert x (C : Set E))
  have hxT : x ∈ T := subset_affineSpan ℝ _ (mem_insert x _)
  have hzT : z ∈ T := subset_affineSpan ℝ _ (mem_insert_of_mem _ hzC)
  have hh := AffineMap.lineMap_mem b⁻¹ hxT hzT
  have he : AffineMap.lineMap x z b⁻¹ = y := by
    rw [AffineMap.lineMap_apply_module, ← h, smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hb₀,
      one_smul, ← add_assoc, ← add_smul,
      show (1 - b⁻¹) + b⁻¹ * a = 0 by field_simp; linarith only [hab],
      zero_smul, zero_add]
  exact hy (he ▸ hh)

/-- A labeling of cells of a polyhedral subdivision that agrees across
every common facet must be constant. -/
theorem IsPolyhedralSubdivision.eq_const_of_commonFacet {P : Finset (Set E)}
    (hP : IsPolyhedralSubdivision P) {L : Type*} (f : P → L)
    (hf : ∀ C D : P, IsCommonFacet C.1 D.1 → f C = f D) :
    ∀ C D : P, f C = f D := by
  classical
  intro C D
  by_contra hfCD
  let I := {i : P × P // (i.1.1 ∩ i.2.1).Nonempty ∧
      Module.finrank ℝ (vectorSpan ℝ (i.1.1 ∩ i.2.1)) + 1 < Module.finrank ℝ E}
  let A (i : I) := affineSpan ℝ (i.1.1.1 ∩ i.1.2.1)
  have hA (i : I) : A i ≠ ⊤ := by
    intro he
    have hd := i.2.2
    rw [← direction_affineSpan] at hd
    change Module.finrank ℝ (A i).direction + 1 < Module.finrank ℝ E at hd
    rw [he, AffineSubspace.direction_top, finrank_top] at hd
    omega
  obtain ⟨x, hx, hxA⟩ := exists_mem_open_avoiding_affineSubspaces A hA isOpen_interior
    (hP.2.1 C.1 C.2).2
  let B (i : I) := affineSpan ℝ (insert x (A i : Set E))
  have hB (i : I) : B i ≠ ⊤ := affineSpan_insert_ne_top_of_codim i.2.1 i.2.2 x
  obtain ⟨y, hy, hyB⟩ := exists_mem_open_avoiding_affineSubspaces B hB isOpen_interior
    (hP.2.1 D.1 D.2).2
  let U := ⋃ i : {i : P // f i = f C}, (i.1.1 : Set E)
  let V := ⋃ i : {i : P // f i ≠ f C}, (i.1.1 : Set E)
  have hU : IsClosed U := isClosed_iUnion_of_finite fun p => (hP.2.1 p.1.1 p.1.2).1.isClosed
  have hV : IsClosed V := isClosed_iUnion_of_finite fun p => (hP.2.1 p.1.1 p.1.2).1.isClosed
  have hcover : segment ℝ x y ⊆ U ∪ V := by
    intro z _
    obtain ⟨T, hT, hz⟩ := hP.1 z
    by_cases h : f ⟨T, hT⟩ = f C
    · exact Or.inl (mem_iUnion.mpr ⟨⟨⟨T, hT⟩, h⟩, hz⟩)
    · exact Or.inr (mem_iUnion.mpr ⟨⟨⟨T, hT⟩, h⟩, hz⟩)
  have hxU : x ∈ U := mem_iUnion.mpr ⟨⟨C, rfl⟩, interior_subset hx⟩
  have hyV : y ∈ V := mem_iUnion.mpr ⟨⟨D, Ne.symm hfCD⟩, interior_subset hy⟩
  have hseg := (convex_segment (𝕜 := ℝ) x y).isPreconnected
  obtain ⟨z, hz, hzU, hzV⟩ := isPreconnected_closed_iff.mp hseg
    U V hU hV hcover ⟨x, left_mem_segment ℝ x y, hxU⟩ ⟨y, right_mem_segment ℝ x y, hyV⟩
  obtain ⟨i, hzi⟩ := mem_iUnion.mp hzU
  obtain ⟨j, hzj⟩ := mem_iUnion.mp hzV
  have hne : i.1.1 ≠ j.1.1 := fun he => j.2 ((Subtype.ext he).symm ▸ i.2)
  have hne' : (i.1.1 ∩ j.1.1).Nonempty := ⟨z, hzi, hzj⟩
  obtain h | ⟨hi, hj, hproper, _⟩ := hP.2.2 i.1.1 i.1.2 j.1.1 j.1.2 hne
  · exact hne'.ne_empty h
  have hlt := hi.finrank_vectorSpan_lt hne' hproper
  have hci := (hP.2.1 i.1.1 i.1.2).1.convex.interior_nonempty_iff_affineSpan_eq_top.mp
    (hP.2.1 i.1.1 i.1.2).2
  rw [← direction_affineSpan ℝ i.1.1, hci, AffineSubspace.direction_top, finrank_top] at hlt
  have hdim : Module.finrank ℝ (vectorSpan ℝ (i.1.1 ∩ j.1.1)) + 1 = Module.finrank ℝ E := by
    by_contra hdim
    have hbad : Module.finrank ℝ (vectorSpan ℝ (i.1.1 ∩ j.1.1)) + 1 < Module.finrank ℝ E := by
      omega
    let t : I := ⟨(i.1, j.1), hne', hbad⟩
    exact segment_avoids_affineSubspace (hxA t) (hyB t) hz
      (subset_affineSpan ℝ _ (show z ∈ i.1.1 ∩ j.1.1 from ⟨hzi, hzj⟩))
  exact j.2 ((hf i.1 j.1 ⟨hne', hi, hj, hdim⟩).symm.trans i.2)

end ConvexAnalysis
