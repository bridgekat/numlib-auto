/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.FittedQ1RectangularOutletTrace

/-!
# Elman, Silvester and Wathen, Chapter 3: Continuous representatives of fitted essential arclength data

This module accompanies Chapter 3 of [elman2014finite]. The physical essential arclength class
determines every continuous representative on the fitted essential frontier, including side
endpoints.
-/

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 EuclideanSpace MeasureTheory Set TopologicalSpace

noncomputable section

local notation "V" => FlowSpace 2
local notation "B[" R "]" => stokesRectangleEnclosureBoundaryData R
local notation "T[" R "]" => stokesRectangleEnclosureTraceFamily R

set_option maxHeartbeats 3000000 in
-- The isometric length parameter identifies the side measure with restricted volume.
private theorem eqOn_segment_of_hausdorffRestrict_ae_eq
    {P Q : V} (hPQ : P ≠ Q) {f g : V → ℝ}
    (hf : ContinuousOn f (segment ℝ P Q)) (hg : ContinuousOn g (segment ℝ P Q))
    (hfg : f =ᵐ[(μHE[1] : Measure V).restrict (segment ℝ P Q)] g) :
    EqOn f g (segment ℝ P Q) := by
  let L := ‖Q - P‖
  have hL : 0 < L := norm_pos_iff.mpr (sub_ne_zero.mpr hPQ.symm)
  let w := L⁻¹ • (Q - P)
  have hw : ‖w‖ = 1 := by
    change ‖L⁻¹ • (Q - P)‖ = 1
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hL.le)]
    exact inv_mul_cancel₀ hL.ne'
  let e (t : ℝ) := t • w + P
  have he : Isometry e := Isometry.of_dist_eq fun s t => by
    change dist (s • w + P) (t • w + P) = dist s t
    rw [dist_eq_norm, dist_eq_norm, add_sub_add_right_eq_sub, ← sub_smul, norm_smul, hw, mul_one]
  let J := Icc (0 : ℝ) L
  have hline (t : ℝ) : e (L * t) = AffineMap.lineMap P Q t := by
    change (L * t) • (L⁻¹ • (Q - P)) + P = _
    rw [AffineMap.lineMap_apply_module', smul_smul, mul_right_comm,
      mul_inv_cancel₀ hL.ne', one_mul]
  have himage : e '' J = segment ℝ P Q := by
    rw [segment_eq_image_lineMap]
    ext x
    constructor
    · rintro ⟨s, hs, rfl⟩
      refine ⟨s / L, ⟨div_nonneg hs.1 hL.le, (div_le_one hL).mpr hs.2⟩, ?_⟩
      rw [← hline, show L * (s / L) = s by field_simp]
    · rintro ⟨t, ht, rfl⟩
      refine ⟨L * t, ⟨mul_nonneg hL.le ht.1, ?_⟩, hline t⟩
      simpa only [mul_one] using mul_le_mul_of_nonneg_left ht.2 hL.le
  have hreal : (μHE[1] : Measure ℝ) = volume := by
    rw [← Module.finrank_self ℝ]
    exact InnerProductSpace.euclideanHausdorffMeasure_eq_volume
  have hmeasure : (volume.restrict J).map e = (μHE[1] : Measure V).restrict (segment ℝ P Q) := by
    apply Measure.ext
    intro A hA
    rw [Measure.map_apply he.continuous.measurable hA, Measure.restrict_apply' measurableSet_Icc,
      Measure.restrict_apply hA, ← himage, ← image_preimage_inter,
      he.euclideanHausdorffMeasure_image, hreal]
  have hfg' : f ∘ e =ᵐ[volume.restrict J] g ∘ e := by
    have h : f =ᵐ[(volume.restrict J).map e] g := by rw [hmeasure]; exact hfg
    exact ae_of_ae_map (p := fun x => f x = g x) he.continuous.measurable.aemeasurable h
  have hmaps : MapsTo e J (segment ℝ P Q) := himage ▸ mapsTo_image e J
  have hf' := hf.comp he.continuous.continuousOn hmaps
  have hg' := hg.comp he.continuous.continuousOn hmaps
  have hopen : EqOn (f ∘ e) (g ∘ e) (Ioo 0 L) :=
    Measure.eqOn_open_of_ae_eq (ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self hfg')
      isOpen_Ioo (hf'.mono Ioo_subset_Icc_self) (hg'.mono Ioo_subset_Icc_self)
  have heq := hopen.of_subset_closure hf' hg' Ioo_subset_Icc_self
    (by rw [closure_Ioo hL.ne])
  intro x hx
  rw [← himage] at hx
  obtain ⟨t, ht, rfl⟩ := hx
  exact heq ht

/-- The physical essential arclength class determines every continuous
representative on the fitted essential frontier, including side endpoints. -/
theorem stokesRectangle_eqOn_fittedEssential_of_ae_eq
    (R : PoissonRectangle) {I : Type*} (M : PoissonRectangleQ1Mesh R.cell I)
    {Γ : Set V} (hΓ : MeasurableSet Γ) (hfit : stokesRectangleEssentialBoundaryFitted M Γ)
    {f g : V → ℝ} (hf : ContinuousOn f (closure (R.cell : Set V)))
    (hg : ContinuousOn g (closure (R.cell : Set V)))
    (hfg : f =ᵐ[(B[R]).σ.restrict Γ] g) :
    EqOn f g (frontier (R.cell : Set V) ∩ Γ) := by
  obtain ⟨sides, hsides⟩ := hfit
  intro x hx
  obtain ⟨e, he, hxe⟩ := mem_iUnion₂.mp (hsides.symm ▸ hx : x ∈ M.essentialSides sides)
  let C := M.cells e.1
  let P := C.vertex (PoissonRectangle.edgeStart e.2)
  let Q := C.vertex (PoissonRectangle.edgeEnd e.2)
  have hsub : segment ℝ P Q ⊆ frontier (R.cell : Set V) ∩ Γ := by
    intro y hy
    rw [← hsides]
    exact mem_iUnion₂.mpr ⟨e, he, hy⟩
  have hPQ : P ≠ Q := fun h =>
    (show ∀ e : Fin 4, PoissonRectangle.edgeStart e ≠ PoissonRectangle.edgeEnd e by decide)
      e.2 (poissonRectangle_corner_injective C h)
  have hcl : segment ℝ P Q ⊆ closure (R.cell : Set V) :=
    hsub.trans (inter_subset_left.trans frontier_subset_closure)
  have hσ : (B[R]).σ = (μHE[1] : Measure V).restrict (frontier (R.cell : Set V)) :=
    R.isLipschitzDomain_cell.boundaryData_σ_eq_restrict_euclideanHausdorffMeasure (B[R]).isBounded
  have hμ : (μHE[1] : Measure V).restrict (segment ℝ P Q) ≤ (B[R]).σ.restrict Γ := by
    rw [hσ, Measure.restrict_restrict hΓ, inter_comm]
    exact Measure.restrict_mono hsub le_rfl
  exact eqOn_segment_of_hausdorffRestrict_ae_eq hPQ (hf.mono hcl) (hg.mono hcl)
    (ae_mono hμ hfg) hxe

/-- Continuous representatives of the same physical essential data give
the same fitted Q₁ nodal trace. -/
theorem stokesRectangleQ1_nodalTrace_congr_of_ae_eq_of_fitted
    (R : PoissonRectangle) {I : Type*} (M : PoissonRectangleQ1Mesh R.cell I)
    {Γ : Set V} (hΓ : MeasurableSet Γ) (hfit : stokesRectangleEssentialBoundaryFitted M Γ)
    {f g : Fin 2 → V → ℝ} (hf : ∀ i, ContinuousOn (f i) (closure (R.cell : Set V)))
    (hg : ∀ i, ContinuousOn (g i) (closure (R.cell : Set V)))
    (hfg : ∀ i, f i =ᵐ[(B[R]).σ.restrict Γ] g i) :
    stokesBoundaryTrace R.cell T[R] Γ (stokesRectangleQ1VelocityInterpolant M f) =
      stokesBoundaryTrace R.cell T[R] Γ (stokesRectangleQ1VelocityInterpolant M g) :=
  stokesRectangleQ1_nodalTrace_congr_of_fitted M T[R] hΓ hfit fun i =>
    stokesRectangle_eqOn_fittedEssential_of_ae_eq R M hΓ hfit (hf i) (hg i) (hfg i)

end
end ElmanSilvesterWathen.Chapter03
