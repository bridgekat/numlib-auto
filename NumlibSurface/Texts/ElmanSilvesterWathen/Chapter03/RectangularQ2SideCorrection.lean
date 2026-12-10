/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.RectangularQ2PatchEnergy
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.RectangularDiscontinuousSideRows

/-!
# Elman, Silvester and Wathen, Chapter 3: Normal midpoint corrections on a fitted rectangular grid

This module accompanies Chapter 3 of [elman2014finite]. The interior incidences of the fitted whole
sides, with both orientations.
-/

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 EuclideanSpace MeasureTheory Set SobolevMultiIndex TopologicalSpace

noncomputable section

local notation "V" => FlowSpace 2
local notation "H[" D "]" => SobolevEuclidean 2 1 2 D
local notation "G₂" => PoissonRectangleNodalGrid.evenlySpaced (k := 2) (by decide)

variable {Ω : Opens V} {I : Type*} {M : PoissonRectangleQ1Mesh Ω I}
  {R : PoissonRectangleSideRefinement M}

/-- The interior incidences of the fitted whole sides, with both orientations. -/
abbrev StokesRectangleInteriorSide (M : PoissonRectangleQ1Mesh Ω I)
    (R : PoissonRectangleSideRefinement M) :=
  {e : I × Fin 4 // ¬ poissonRectangleIsBoundarySide M R e}

/-- Reversing an interior incidence exchanges the adjacent rectangles. -/
def stokesRectangleInteriorSidePartner :
    StokesRectangleInteriorSide M R ≃ StokesRectangleInteriorSide M R where
  toFun e := ⟨poissonRectanglePartner M R e.val e.property,
    poissonRectanglePartner_not_boundary M R e.val e.property⟩
  invFun e := ⟨poissonRectanglePartner M R e.val e.property,
    poissonRectanglePartner_not_boundary M R e.val e.property⟩
  left_inv e := Subtype.ext (poissonRectanglePartner_partner M R e.val e.property)
  right_inv e := Subtype.ext (poissonRectanglePartner_partner M R e.val e.property)

local notation "E" => StokesRectangleInteriorSide M R
local notation "opp" => stokesRectangleInteriorSidePartner (M := M) (R := R)
local notation "X" => stokesRectangleQ2VelocitySpace M

private def edgeLength (e : E) := poissonRectangleSideLength (M.cells e.val.1) e.val.2

private def edgeMoment (e : E) :=
  (2 / 3 : ℝ) * poissonRectangleSideNormalSign e.val.2 * edgeLength e

private theorem edgeSignNorm (a : Fin 4) : ‖poissonRectangleSideNormalSign a‖ = 1 := by
  fin_cases a <;> norm_num [poissonRectangleSideNormalSign]

private theorem edgeMoment_norm (e : E) : ‖edgeMoment e‖ = (2 / 3 : ℝ) * edgeLength e := by
  rw [edgeMoment, norm_mul, norm_mul, edgeSignNorm, mul_one]
  have h : 0 ≤ edgeLength e := (poissonRectangleSideLength_pos _ _).le
  rw [Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2 / 3), Real.norm_of_nonneg h]

open Classical in
/-- At most eight oriented interior incidences involve any rectangle. -/
theorem stokesRectangleInteriorSide_incident_card_le [Fintype I] (i : I) :
    ((Finset.univ : Finset E).filter
      (fun e => e.val.1 = i ∨ (opp e).val.1 = i)).card ≤ 8 := by
  let L : Finset (I × Fin 4) := Finset.univ.image (Prod.mk i)
  let q (a : Fin 4) : I × Fin 4 :=
    if h : ¬ poissonRectangleIsBoundarySide M R (i, a) then
      poissonRectanglePartner M R (i, a) h else (i, a)
  let S : Finset (I × Fin 4) := Finset.univ.image q
  have h : ((Finset.univ : Finset E).filter
      (fun e => e.val.1 = i ∨ (opp e).val.1 = i)).card ≤ (L ∪ S).card := by
    refine Finset.card_le_card_of_injOn Subtype.val ?_ Subtype.val_injective.injOn
    intro e he
    rcases (Finset.mem_filter.mp he).2 with hl | hr
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr
        ⟨e.val.2, Finset.mem_univ _, Prod.ext hl.symm rfl⟩)
    · have hq : (i, (opp e).val.2) = (opp e).val := Prod.ext hr.symm rfl
      have hp : q (opp e).val.2 = e.val := by
        unfold q
        rw [hq, dite_eq_left (opp e).property]
        exact poissonRectanglePartner_partner M R e.val e.property
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, hp⟩)
  have hL : L.card ≤ 4 := Finset.card_image_le.trans_eq (by simp)
  have hS : S.card ≤ 4 := Finset.card_image_le.trans_eq (by simp)
  exact h.trans ((Finset.card_union_le _ _).trans (Nat.add_le_add hL hS))

/-- A homogeneous scalar tensor shape gives a homogeneous one-component velocity. -/
theorem stokesRectangleQ2_single_mem (n : Fin 2) (w : H[Ω]) (hw : w ∈ M.tensorSpace G₂)
    (hz : w ∈ SobolevEuclideanZero 2 1 2 Ω) :
    (PiLp.single 2 n w : StokesVelocity Ω) ∈ X := by
  intro a
  change (PiLp.single 2 n w : StokesVelocity Ω) a ∈ M.tensorSpace G₂ ∧
    (PiLp.single 2 n w : StokesVelocity Ω) a ∈ SobolevEuclideanZero 2 1 2 Ω
  by_cases h : a = n
  · subst a
    rw [PiLp.single_eq_same]
    exact ⟨hw, hz⟩
  · rw [PiLp.single_eq_of_ne 2 h]
    exact ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩

private theorem side_test_restriction_zero
    (hreg : interior (closure (Ω : Set V)) = (Ω : Set V))
    (e : E) (i : I) (hl : i ≠ e.val.1) (hr : i ≠ (opp e).val.1) :
    poissonRectangleRestrictH1 M i
      (M.tensorInterp G₂ (stokesRectSideMidpointNodalData M e.val)) = 0 := by
  obtain ⟨F, _, _, hrep, _, _, hz⟩ :=
    stokesRectSharedSideMidpoint M R hreg e.val e.property
  apply ext_of_fn_ae_eq
  have hw' : fn (M.tensorInterp G₂ (stokesRectSideMidpointNodalData M e.val)) =ᵐ[
      volume.restrict ((M.cells i).cell : Set V)] F :=
    ae_restrict_of_ae_restrict_of_subset (M.cell_le i) hrep
  have hzero : F =ᵐ[volume.restrict ((M.cells i).cell : Set V)] (0 : V → ℝ) :=
    (ae_restrict_mem (M.cells i).cell.isOpen.measurableSet).mono fun _ hx =>
      hz i hl hr (subset_closure hx)
  exact (fn_restrictL (M.cell_le i) _).trans (hw'.trans (hzero.trans fn_zero.symm))

open Classical in
private theorem constant_row [Fintype I]
    (e : E) (u : StokesVelocity Ω)
    (h : ∀ i b, stokesPressureForm Ω (stokesRectPhysicalPressureBasis M i b) u =
      if i = e.val.1 then stokesRectSideMidpointRow (M.cells e.val.1) e.val.2 b
      else if i = (opp e).val.1 then
        stokesRectSideMidpointRow (M.cells (opp e).val.1) (opp e).val.2 b else 0)
    (c : I → ℝ) :
    stokesPressureForm Ω (stokesRectanglePZeroExpansion M c) u =
      edgeMoment e * (c e.val.1 - c (opp e).val.1) := by
  let l := e.val
  let r := (opp e).val
  let sₗ := stokesRectSideMidpointRow (M.cells l.1) l.2 0
  let sᵣ := stokesRectSideMidpointRow (M.cells r.1) r.2 0
  have hn : r.1 ≠ l.1 := (poissonRectanglePartner_endpoints M R e.val e.property).2
  have hc (i : I) : stokesPressureForm Ω (stokesRectanglePressureBasis M i) u =
      (if i = l.1 then sₗ else 0) + (if i = r.1 then sᵣ else 0) := by
    rw [← stokesRectPhysicalPressureBasis_zero, h]
    change (if i = l.1 then sₗ else if i = r.1 then sᵣ else 0) = _
    by_cases hi : i = l.1
    · subst i
      simp only [ite_true, ite_eq_right hn.symm, add_zero]
    · simp only [ite_eq_right hi, zero_add]
  have hlen : poissonRectangleSideLength (M.cells r.1) r.2 =
      poissonRectangleSideLength (M.cells l.1) l.2 :=
    stokesRectSideLength_partner M R e.val e.property
  have hside : r.2 = l.2 + 2 := poissonRectangle_partner_side_eq_opposite M R e.val e.property
  have hs (a : Fin 4) : poissonRectangleSideNormalSign (a + 2) =
      -poissonRectangleSideNormalSign a := by
    fin_cases a <;> norm_num [poissonRectangleSideNormalSign]
  have hnorm : poissonRectangleSideNormalSign r.2 = -poissonRectangleSideNormalSign l.2 :=
    hside ▸ hs l.2
  change _ = ((2 / 3) * poissonRectangleSideNormalSign l.2 *
    poissonRectangleSideLength (M.cells l.1) l.2) * (c l.1 - c r.1)
  rw [stokesRectanglePZeroExpansion_apply]
  simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, hc, mul_add,
    Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp only [sₗ, sᵣ, stokesRectSideMidpointRow, ite_true, hlen, hnorm]
  ring

set_option maxHeartbeats 4500000 in
-- The two orientations carry identical midpoint support and antisymmetric fluxes.
open Classical in
/-- Antisymmetric prescribed side flux defects are realized in the homogeneous
assembled Q₂ space. The correction has bounded energy by two-cell support
and depends on the defects divided by the corresponding physical lengths. -/
theorem stokesRectangleQ2_sideCorrection [Fintype I]
    (hreg : interior (closure (Ω : Set V)) = (Ω : Set V))
    {ρ α : ℝ} (hα : 0 < α) (ha : ∀ i, (M.cells i).aspect ≤ ρ)
    (hcoer : ∀ v ∈ stokesZeroBoundaryVelocity Ω, α * ‖v‖ ^ 2 ≤ stokesVelocityForm Ω v v)
    (δ : E → ℝ) (hδ : ∀ e, δ (opp e) = -δ e) :
    ∃ w : X,
      ‖w‖ ^ 2 ≤ ((36 * ρ) / α) *
        ∑ e : E, (δ e / poissonRectangleSideLength (M.cells e.val.1) e.val.2) ^ 2 ∧
      ∀ c : I → ℝ, stokesPressureForm Ω (stokesRectanglePZeroExpansion M c) w =
        ∑ e : E, c e.val.1 * δ e := by
  let v (e : E) := (stokesRectDiscontinuousAssembledSideRows M R hreg e.val e.property).choose
  let w (e : E) := M.tensorInterp G₂ (stokesRectSideMidpointNodalData M e.val)
  let n (e : E) := stokesRectSideNormalCoord e.val.2
  have hv (e : E) : (v e : StokesVelocity Ω) = PiLp.single 2 (n e) (w e) :=
    (stokesRectDiscontinuousAssembledSideRows M R hreg e.val e.property).choose_spec.1
  have hw0 (e : E) : w e ∈ SobolevEuclideanZero 2 1 2 Ω := by
    obtain ⟨F, h, _, _, _, _, _⟩ := stokesRectSharedSideMidpoint M R hreg e.val e.property
    exact h
  let u (e : E) : X := ⟨v e, (hv e).symm ▸ stokesRectangleQ2_single_mem (n e) (w e)
    (M.tensorInterp_mem G₂ _) (hw0 e)⟩
  let s (i : I) : Finset E := Finset.univ.filter (fun e => e.val.1 = i ∨ (opp e).val.1 = i)
  have hloc (i : I) (e : E) (he : e ∉ s i) (a : Fin 2) :
      poissonRectangleRestrictH1 M i ((u e : StokesVelocity Ω) a) = 0 := by
    change poissonRectangleRestrictH1 M i ((v e : StokesVelocity Ω) a) = 0
    rw [hv]
    by_cases h : a = n e
    · subst a
      rw [PiLp.single_eq_same]
      exact side_test_restriction_zero hreg e i
        (fun hi => he (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hi.symm⟩))
        (fun hi => he (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr hi.symm⟩))
    · rw [PiLp.single_eq_of_ne 2 h]
      exact (restrictL ℝ (basisFun (Fin 2) ℝ).toBasis 1 2 volume (M.cell_le i)).map_zero
  have hB (e : E) : stokesVelocityForm Ω (u e) (u e) ≤ 8 * ρ := by
    change stokesVelocityForm Ω (v e) (v e) ≤ _
    rw [hv, stokesVelocityForm_single, ite_eq_left rfl, Elliptic.dirichletForm_self_eq_gradNorm_sq]
    exact (stokesRectSharedSideMidpoint_gradNorm_sq_le M R hreg e.val e.property).trans
      (by
        change 4 * ((M.cells e.val.1).aspect + (M.cells (opp e).val.1).aspect) ≤ _
        linarith only [ha e.val.1, ha (opp e).val.1])
  have hpos (e : E) : 0 < edgeLength e := poissonRectangleSideLength_pos _ _
  have hne (e : E) : edgeMoment e ≠ 0 := by
    apply norm_pos_iff.mp
    rw [edgeMoment_norm]
    exact mul_pos (by norm_num) (hpos e)
  let coeff (e : E) := δ e / (2 * edgeMoment e)
  let z : X := ∑ e, coeff e • u e
  refine ⟨z, ?_, ?_⟩
  · have hz : (z : StokesVelocity Ω) = ∑ e, coeff e • (u e : StokesVelocity Ω) := by
      exact map_sum (stokesRectangleQ2VelocitySpace M).subtype (fun e => coeff e • u e) Finset.univ
    have h := stokesRectangle_patchEnergy_sum_le M s 8
      (stokesRectangleInteriorSide_incident_card_le (M := M) (R := R))
      (fun e => (u e : StokesVelocity Ω)) hloc (8 * ρ) hB coeff
    have hc (e : E) : coeff e ^ 2 = (9 / 16 : ℝ) * (δ e / edgeLength e) ^ 2 := by
      have hn : ‖coeff e‖ = (3 / 4 : ℝ) * ‖δ e / edgeLength e‖ := by
        dsimp only [coeff]
        rw [norm_div, norm_mul, edgeMoment_norm, norm_div,
          Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
          Real.norm_of_nonneg (hpos e).le]
        field_simp
        ring
      have hn' := congrArg (fun r : ℝ => r ^ 2) hn
      change ‖coeff e‖ ^ 2 = ((3 / 4 : ℝ) * ‖δ e / edgeLength e‖) ^ 2 at hn'
      rw [mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs] at hn'
      exact hn'.trans (by norm_num)
    rw [← hz, show (8 : ℕ) = 8 from rfl, Nat.cast_ofNat, show (8 : ℝ) * (8 * ρ) = 64 * ρ by ring,
      Finset.sum_congr rfl (fun e (_ : e ∈ Finset.univ) => hc e), ← Finset.mul_sum] at h
    rw [div_mul_eq_mul_div, le_div_iff₀ hα, mul_comm _ α]
    change _ ≤ 36 * ρ * ∑ e : E, (δ e / edgeLength e) ^ 2
    exact (hcoer z (fun a => (z.property a).2)).trans (h.trans_eq (by ring))
  · intro c
    let b := (stokesPressureForm Ω (stokesRectanglePZeroExpansion M c)).comp
      (stokesRectangleQ2VelocitySpace M).subtypeL
    have hrow (e : E) : b (u e) = edgeMoment e * (c e.val.1 - c (opp e).val.1) :=
      constant_row e (v e)
        (stokesRectDiscontinuousAssembledSideRows M R hreg e.val e.property).choose_spec.2.2 c
    have hswap : (∑ e : E, c (opp e).val.1 * δ e) = -(∑ e : E, c e.val.1 * δ e) := by
      rw [Fintype.sum_equiv opp (fun e => c (opp e).val.1 * δ e)
        (fun e => c e.val.1 * δ (opp e)) (fun e => by
          rw [show opp (opp e) = e from
            (stokesRectangleInteriorSidePartner (M := M) (R := R)).left_inv e])]
      simp only [hδ, mul_neg, Finset.sum_neg_distrib]
    change b z = _
    rw [show z = ∑ e, coeff e • u e from rfl, map_sum]
    simp only [map_smul, smul_eq_mul, hrow]
    calc
      _ = ∑ e : E, (1 / 2 : ℝ) * (c e.val.1 * δ e - c (opp e).val.1 * δ e) := by
        refine Finset.sum_congr rfl fun e _ => ?_
        dsimp only [coeff]
        field_simp [hne e]
      _ = _ := by rw [← Finset.mul_sum, Finset.sum_sub_distrib, hswap]; ring

end
end ElmanSilvesterWathen.Chapter03
