/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.RectangularQ2PatchEnergy
import NumlibSurface.ElmanSilvesterWathen.Chapter03.RectangularDiscontinuousSideRows
import NumlibSurface.ElmanSilvesterWathen.Chapter03.MacroelementSideComparison

/-!
# Elman, Silvester and Wathen, Chapter 3: Quantitative midpoint tests for internal macroelement pressure jumps

This module accompanies Chapter 3 of [elman2014finite]. Internal midpoint moments control the
area-weighted macroelement jump of a cell-constant pressure by its actual homogeneous Q₂ divergence
dual norm. The constant is independent of the number and sizes of cells.
-/

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 EuclideanSpace MeasureTheory Set SobolevMultiIndex TopologicalSpace

noncomputable section

local notation "V" => FlowSpace 2
local notation "H[" D "]" => SobolevEuclidean 2 1 2 D
local notation "μ[" T "]" => volume.restrict (T : Set V)
local notation "G₂" => PoissonRectangleNodalGrid.evenlySpaced (k := 2) (by decide)

variable {Ω : Opens V} {I J : Type*} [Fintype I] [Fintype J]
  {M : PoissonRectangleQ1Mesh Ω I} {R : PoissonRectangleSideRefinement M}
  (A : StokesRectangleMacroelementPartition (J := J) M R)

local notation "Xh" => stokesRectangleQ2VelocitySpace M
private abbrev PatchEdge := Σ j : J, ↥(A.internal j)

private def incidence (e : PatchEdge A) : I × Fin 4 := e.2.val

omit [Fintype I] [Fintype J] in
private theorem interior_incidence (e : PatchEdge A) :
    ¬ poissonRectangleIsBoundarySide M R (incidence A e) :=
  A.isInterior e.1 e.2.val e.2.property

private def opposite (e : PatchEdge A) : I × Fin 4 :=
  poissonRectanglePartner M R (incidence A e) (interior_incidence A e)

omit [Fintype I] [Fintype J] in
private theorem incidence_injective : Function.Injective (incidence A) := by
  intro e f h
  have hh := (A.owner_left e.1 e.2.val e.2.property).symm.trans
    ((congrArg (fun t : I × Fin 4 => A.owner t.1) h).trans
      (A.owner_left f.1 f.2.val f.2.property))
  rcases e with ⟨j, e⟩
  rcases f with ⟨k, f⟩
  change j = k at hh
  subst k
  exact congrArg (Sigma.mk j) (Subtype.ext h)

omit [Fintype I] in
open Classical in
private theorem overlap_card_le (i : I) :
    ((Finset.univ : Finset (PatchEdge A)).filter
      (fun e => (incidence A e).1 = i ∨ (opposite A e).1 = i)).card ≤ 8 := by
  classical
  let L : Finset (I × Fin 4) := Finset.univ.image (Prod.mk i)
  let q (a : Fin 4) : I × Fin 4 :=
    if h : ¬ poissonRectangleIsBoundarySide M R (i, a) then
      poissonRectanglePartner M R (i, a) h else (i, a)
  let S : Finset (I × Fin 4) := Finset.univ.image q
  have h : ((Finset.univ : Finset (PatchEdge A)).filter
      (fun e => (incidence A e).1 = i ∨ (opposite A e).1 = i)).card ≤ (L ∪ S).card := by
    refine Finset.card_le_card_of_injOn (incidence A) ?_ (incidence_injective A).injOn
    intro e he
    rcases (Finset.mem_filter.mp he).2 with hl | hr
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(incidence A e).2, Finset.mem_univ _,
        Prod.ext hl.symm rfl⟩)
    · have hq : (i, (opposite A e).2) = opposite A e := Prod.ext hr.symm rfl
      have hi := interior_incidence A e
      have hno : ¬ poissonRectangleIsBoundarySide M R (opposite A e) :=
        poissonRectanglePartner_not_boundary M R (incidence A e) hi
      have hpartner : q (opposite A e).2 = incidence A e := by
        unfold q
        rw [hq, dite_eq_left hno]
        exact poissonRectanglePartner_partner M R (incidence A e) hi
      exact Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨(opposite A e).2, Finset.mem_univ _, hpartner⟩)
  have hL : L.card ≤ 4 := Finset.card_image_le.trans_eq (by simp)
  have hS : S.card ≤ 4 := Finset.card_image_le.trans_eq (by simp)
  exact h.trans ((Finset.card_union_le _ _).trans (Nat.add_le_add hL hS))

omit [Fintype J] in
private theorem meanArea_le_sideLength_sq [Finite J] {j : J}
    (ref : StokesRectangleMacroelementReference (id : Fin 4 → Fin 4) (fun a => a + 1) A j)
    {ρ : ℝ} (hρ : 1 ≤ ρ) (hshape : ∀ i, (M.cells i).aspect ≤ ρ)
    (e : ↥(A.internal j)) :
    stokesRectangleMacroelementMeanArea A j ≤
      ρ ^ 8 * poissonRectangleSideLength (M.cells e.val.1) e.val.2 ^ 2 := by
  classical
  let _ := Fintype.ofFinite J
  let S := stokesRectangleMacroelementCells A j
  let L := poissonRectangleSideLength (M.cells e.val.1) e.val.2
  have hL : 0 < L := poissonRectangleSideLength_pos _ _
  have hn : 0 ≤ ρ := zero_le_one.trans hρ
  have hf (i : I) (hi : i ∈ S) : A.owner i = j := (Finset.mem_filter.mp hi).2
  have hf' : A.owner e.val.1 = j := A.owner_left j _ e.property
  have hcard : 0 < (S.card : ℝ) := by
    apply Nat.cast_pos.mpr
    exact Finset.card_pos.mpr ⟨e.val.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf'⟩⟩
  have harea (i : I) (hi : i ∈ S) :
      (M.cells i).width * (M.cells i).height ≤ ρ ^ 8 * L ^ 2 := by
    have hw : (M.cells i).width ≤ ρ ^ 4 * L :=
      stokesRectangleMacroelement_sideLength_le ref hρ hshape (i, 0) e.val (hf _ hi) hf'
    have hh : (M.cells i).height ≤ ρ ^ 4 * L :=
      stokesRectangleMacroelement_sideLength_le ref hρ hshape (i, 1) e.val (hf _ hi) hf'
    calc
      _ ≤ (ρ ^ 4 * L) * (ρ ^ 4 * L) :=
        mul_le_mul hw hh (M.cells i).height_pos.le (by positivity)
      _ = _ := by ring
  change (∑ i ∈ S, (M.cells i).width * (M.cells i).height) / (S.card : ℝ) ≤ ρ ^ 8 * L ^ 2
  apply (div_le_iff₀ hcard).mpr
  calc
    _ ≤ ∑ _i ∈ S, ρ ^ 8 * L ^ 2 := Finset.sum_le_sum harea
    _ = _ := by simp [nsmul_eq_mul, mul_comm]

omit [Fintype I] in
private theorem zero_restriction_of_rep (i : I) (w : H[Ω]) {F : V → ℝ}
    (hw : fn w =ᵐ[μ[Ω]] F) (hF : EqOn F 0 (closure ((M.cells i).cell : Set V))) :
    poissonRectangleRestrictH1 M i w = 0 := by
  apply ext_of_fn_ae_eq
  have hw' : fn w =ᵐ[μ[(M.cells i).cell]] F :=
    ae_restrict_of_ae_restrict_of_subset (M.cell_le i) hw
  have hz : F =ᵐ[μ[(M.cells i).cell]] (0 : V → ℝ) :=
    (ae_restrict_mem (M.cells i).cell.isOpen.measurableSet).mono fun _ hx =>
      hF (subset_closure hx)
  exact (fn_restrictL (M.cell_le i) w).trans (hw'.trans (hz.trans fn_zero.symm))

omit [Fintype I] in
private theorem single_mem_q2 (a : Fin 2) (w : H[Ω]) (hw : w ∈ M.tensorSpace G₂)
    (hzero : w ∈ SobolevEuclideanZero 2 1 2 Ω) :
    (PiLp.single 2 a w : StokesVelocity Ω) ∈ Xh := by
  intro b
  by_cases h : b = a
  · subst b
    change (PiLp.single 2 a w : StokesVelocity Ω) a ∈ M.tensorSpace G₂ ∧
      (PiLp.single 2 a w : StokesVelocity Ω) a ∈ SobolevEuclideanZero 2 1 2 Ω
    rw [PiLp.single_eq_same]
    exact ⟨hw, hzero⟩
  · change (PiLp.single 2 a w : StokesVelocity Ω) b ∈ M.tensorSpace G₂ ∧
      (PiLp.single 2 a w : StokesVelocity Ω) b ∈ SobolevEuclideanZero 2 1 2 Ω
    rw [PiLp.single_eq_of_ne 2 h]
    exact ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩

omit [Fintype J] in
open Classical in
private theorem row_expansion_pzero (c : I → ℝ) (e : PatchEdge A) (u : StokesVelocity Ω)
    (h : ∀ i b, stokesPressureForm Ω (stokesRectPhysicalPressureBasis M i b) u =
      if i = (incidence A e).1 then
        stokesRectSideMidpointRow (M.cells (incidence A e).1) (incidence A e).2 b
      else if i = (opposite A e).1 then
        stokesRectSideMidpointRow (M.cells (opposite A e).1) (opposite A e).2 b else 0) :
    stokesPressureForm Ω (stokesRectanglePZeroExpansion M c) u =
      ((2 / 3) * poissonRectangleSideNormalSign (incidence A e).2 *
        poissonRectangleSideLength (M.cells (incidence A e).1) (incidence A e).2) *
      stokesRectanglePZeroJump A c e.1 e.2 := by
  classical
  let l := incidence A e
  let r := opposite A e
  let sₗ := stokesRectSideMidpointRow (M.cells l.1) l.2 0
  let sᵣ := stokesRectSideMidpointRow (M.cells r.1) r.2 0
  have hn : r.1 ≠ l.1 :=
    (poissonRectanglePartner_endpoints M R l (interior_incidence A e)).2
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
    stokesRectSideLength_partner M R l (interior_incidence A e)
  have hside : r.2 = l.2 + 2 :=
    poissonRectangle_partner_side_eq_opposite M R l (interior_incidence A e)
  have hs (a : Fin 4) : poissonRectangleSideNormalSign (a + 2) =
      -poissonRectangleSideNormalSign a := by
    fin_cases a <;> norm_num [poissonRectangleSideNormalSign]
  have hn' : poissonRectangleSideNormalSign r.2 = -poissonRectangleSideNormalSign l.2 := by
    rw [hside, hs]
  change stokesPressureForm Ω (stokesRectanglePZeroExpansion M c) u =
    ((2 / 3) * poissonRectangleSideNormalSign l.2 * poissonRectangleSideLength (M.cells l.1) l.2) *
      (c l.1 - c r.1)
  rw [stokesRectanglePZeroExpansion_apply]
  simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, hc, mul_add,
    Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp only [sₗ, sᵣ, stokesRectSideMidpointRow, ite_true, hlen, hn']
  ring

set_option maxHeartbeats 6500000 in
-- The edge index is a dependent finite sum of the physically oriented internal incidences.
/-- Internal midpoint moments control the area-weighted macroelement jump
of a cell-constant pressure by its actual homogeneous Q₂ divergence dual
norm. The constant is independent of the number and sizes of cells. -/
theorem stokesRectDiscontinuous_edgeMoment_bound
    (refs : ∀ j, StokesRectangleMacroelementReference (id : Fin 4 → Fin 4) (fun a => a + 1) A j)
    (hreg : interior (closure (Ω : Set V)) = (Ω : Set V))
    {ρ α : ℝ} (hρ : 1 ≤ ρ) (hα : 0 < α) (ha : ∀ i, (M.cells i).aspect ≤ ρ)
    (hcoer : ∀ v ∈ stokesZeroBoundaryVelocity Ω, α * ‖v‖ ^ 2 ≤ stokesVelocityForm Ω v v)
    (c : I → ℝ) :
    stokesRectangleMacroelementJump A 1 c c ≤
        ((144 * ρ ^ 9) / α) *
        ‖(stokesPressureForm Ω (stokesRectanglePZeroExpansion M c)).comp
          (stokesRectangleQ2VelocitySpace M).subtypeL‖ ^ 2 := by
  classical
  have hρ₀ : 0 ≤ ρ := zero_le_one.trans hρ
  let v (e : PatchEdge A) := (stokesRectDiscontinuousAssembledSideRows M R hreg _
    (interior_incidence A e)).choose
  let w (e : PatchEdge A) := M.tensorInterp G₂ (stokesRectSideMidpointNodalData M (incidence A e))
  let n (e : PatchEdge A) := stokesRectSideNormalCoord (incidence A e).2
  have hv (e : PatchEdge A) : (v e : StokesVelocity Ω) = PiLp.single 2 (n e) (w e) :=
    (stokesRectDiscontinuousAssembledSideRows M R hreg _ (interior_incidence A e)).choose_spec.1
  have hw0 (e : PatchEdge A) : w e ∈ SobolevEuclideanZero 2 1 2 Ω := by
    obtain ⟨F, h, _, _, _, _, _⟩ := stokesRectSharedSideMidpoint M R hreg _ (interior_incidence A e)
    exact h
  let u (e : PatchEdge A) : Xh := ⟨v e, (hv e).symm ▸
    single_mem_q2 (n e) (w e) (M.tensorInterp_mem G₂ _) (hw0 e)⟩
  let p := stokesRectanglePZeroExpansion M c
  let b (e : PatchEdge A) := stokesPressureForm Ω p (u e)
  let s (i : I) : Finset (PatchEdge A) := Finset.univ.filter
    (fun e => (incidence A e).1 = i ∨ (opposite A e).1 = i)
  have hloc (i : I) (e : PatchEdge A) (he : e ∉ s i) (a : Fin 2) :
      poissonRectangleRestrictH1 M i ((u e : StokesVelocity Ω) a) = 0 := by
    change poissonRectangleRestrictH1 M i ((v e : StokesVelocity Ω) a) = 0
    rw [hv]
    by_cases h : a = n e
    · subst a
      rw [PiLp.single_eq_same]
      have hne : i ≠ (incidence A e).1 ∧ i ≠ (opposite A e).1 := by
        constructor
        · exact fun h => he (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl h.symm⟩)
        · exact fun h => he (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr h.symm⟩)
      obtain ⟨F, _, _, hrep, _, _, hz⟩ :=
        stokesRectSharedSideMidpoint M R hreg _ (interior_incidence A e)
      exact zero_restriction_of_rep i (w e) hrep (hz i hne.1 hne.2)
    · rw [PiLp.single_eq_of_ne 2 h]
      exact (restrictL ℝ (basisFun (Fin 2) ℝ).toBasis 1 2 volume (M.cell_le i)).map_zero
  have hB (e : PatchEdge A) : stokesVelocityForm Ω (u e) (u e) ≤ 8 * ρ := by
    change stokesVelocityForm Ω (v e) (v e) ≤ _
    rw [hv, stokesVelocityForm_single, ite_eq_left rfl, Elliptic.dirichletForm_self_eq_gradNorm_sq]
    exact (stokesRectSharedSideMidpoint_gradNorm_sq_le M R hreg _ (interior_incidence A e)).trans
      (by
        change 4 * ((M.cells (incidence A e).1).aspect + (M.cells (opposite A e).1).aspect) ≤ _
        linarith only [ha (incidence A e).1, ha (opposite A e).1])
  have hmoment :=
    stokesRectangle_pressureMoments_sq_le Xh u hα (by positivity : 0 ≤ 64 * ρ)
      (fun v => hcoer v (fun a => (v.property a).2))
      (fun d => (stokesRectangle_patchEnergy_sum_le M s 8 (overlap_card_le A)
        (fun e => (u e : StokesVelocity Ω)) hloc (8 * ρ) hB d).trans_eq (by ring)) p
  have hsq (e : PatchEdge A) :
      stokesRectangleMacroelementMeanArea A e.1 * stokesRectanglePZeroJump A c e.1 e.2 ^ 2 ≤
        ((9 / 4 : ℝ) * ρ ^ 8) * b e ^ 2 := by
    have hr := row_expansion_pzero A c e (v e)
      (stokesRectDiscontinuousAssembledSideRows M R hreg _ (interior_incidence A e)).choose_spec.2.2
    change b e = _ at hr
    rw [hr]
    have hs (a : Fin 4) : poissonRectangleSideNormalSign a ^ 2 = 1 := by
      fin_cases a <;> norm_num [poissonRectangleSideNormalSign]
    calc
      _ ≤ (ρ ^ 8 * poissonRectangleSideLength (M.cells (incidence A e).1)
          (incidence A e).2 ^ 2) * stokesRectanglePZeroJump A c e.1 e.2 ^ 2 :=
        mul_le_mul_of_nonneg_right (meanArea_le_sideLength_sq A (refs e.1) hρ ha e.2) (sq_nonneg _)
      _ = _ := by rw [mul_pow, mul_pow, mul_pow, hs]; ring
  have hj : stokesRectangleMacroelementJump A 1 c c =
      ∑ e : PatchEdge A, stokesRectangleMacroelementMeanArea A e.1 *
        stokesRectanglePZeroJump A c e.1 e.2 ^ 2 := by
    rw [Fintype.sum_sigma]
    simp only [stokesRectangleMacroelementJump, one_mul, pow_two, Finset.mul_sum]
  rw [hj]
  calc
    _ ≤ ∑ e, ((9 / 4 : ℝ) * ρ ^ 8) * b e ^ 2 := Finset.sum_le_sum fun e _ => hsq e
    _ = ((9 / 4 : ℝ) * ρ ^ 8) * ∑ e, b e ^ 2 := by rw [Finset.mul_sum]
    _ ≤ _ := (mul_le_mul_of_nonneg_left hmoment (by positivity)).trans_eq (by ring)

end

end ElmanSilvesterWathen.Chapter03
