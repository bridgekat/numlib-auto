/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.BrickTaylorHoodTileAssembly
import NumlibSurface.ElmanSilvesterWathen.Chapter03.BrickTaylorHoodPlateIncidence
import NumlibSurface.ElmanSilvesterWathen.Chapter03.BrickTaylorHoodFaceMoments

/-! # Physical face-center velocity tests between brick Taylor–Hood tiles -/

namespace ElmanSilvesterWathen.Chapter03

open Approximation Chapter01 EuclideanSpace Filter MeasureTheory Set SobolevMultiIndex
  TopologicalSpace
open scoped ContDiff

noncomputable section

local notation "V" => FlowSpace 3
variable {Ω : Opens V} {I A : Type*} {M : PoissonBrickMesh Ω I}
local notation "K" e => (M.partition.cell e : Set V)
local notation "E₂" => M.nodalAssembly poissonQ2BrickFamily

/-- A positive axis-aligned Cartesian chart for one actual fine brick. -/
structure StokesBrickCartesianCell (M : PoissonBrickMesh Ω I) (e : I) where
  lower : Fin 3 → ℝ
  width : Fin 3 → ℝ
  width_pos : ∀ k, 0 < width k
  cell_eq : M.partition.cell e = axisBox lower (lower + width)
  coords_eq : ∀ x ∈ (M.partition.cell e : Set V), ∀ k,
    poissonBrickCoords (M.linear e) (M.origin e) x k =
      2 * stokesBrickUnitCoordinates lower width x k - 1

namespace StokesBrickCartesianCell

variable {e : I} (C : StokesBrickCartesianCell M e)

/-- Normalized physical coordinates lie in the unit interval on the cell. -/
theorem unitCoord_mem {x : V} (hx : x ∈ (M.partition.cell e : Set V)) (k : Fin 3) :
    stokesBrickUnitCoordinates C.lower C.width x k ∈ Icc (0 : ℝ) 1 := by
  rw [C.cell_eq] at hx
  have hk := (mem_axisBox.1 hx) k
  change C.lower k < x k ∧ x k < C.lower k + C.width k at hk
  change 0 ≤ (x k - C.lower k) / C.width k ∧ (x k - C.lower k) / C.width k ≤ 1
  exact ⟨div_nonneg (sub_nonneg.2 hk.1.le) (C.width_pos k).le,
    (div_le_iff₀ (C.width_pos k)).2 (by linarith only [hk.2])⟩

/-- The physical Cartesian cell's volume is its product of widths. -/
theorem volumeReal_eq : volume.real (K e) = ∏ k, C.width k := by
  rw [C.cell_eq]
  exact stokesBrickAxisBox_volumeReal C.lower C.width C.width_pos

private theorem hat_eqOn_of_node (z : (E₂).freeNodes) (b : Fin 3 → Fin 3)
    (hz : (E₂).node e b = (z : V)) :
    EqOn ((E₂).nodalHat z)
      (stokesUnitBrickQ2Shape b ∘ stokesBrickUnitCoordinates C.lower C.width) (K e) := by
  refine (stokesBrickTaylorHoodNodalHat_eqOn_of_incidence M z e (some b) ?_).trans ?_
  · intro j
    rw [Option.some.injEq]
    constructor
    · intro h
      exact ((E₂).node_injective e (hz.trans h.symm))
    · rintro rfl
      exact hz
  · intro x hx
    exact stokesBrickQ2Shape_eq_normalized_of_coords M e b _ _ x (C.coords_eq x hx)

variable [Finite I]

/-- On the closure of an incident brick the assembled free Q₂ hat has
the corresponding scaled tensor polynomial as its continuous representative. -/
theorem hat_eqOn_closure_of_node (z : (E₂).freeNodes) (b : Fin 3 → Fin 3)
    (hz : (E₂).node e b = (z : V)) :
    EqOn ((E₂).nodalHat z)
      (stokesUnitBrickQ2Shape b ∘ stokesBrickUnitCoordinates C.lower C.width) (closure (K e)) := by
  have h := C.hat_eqOn_of_node z b hz
  apply h.of_subset_closure ?_ (stokesBrickScaledQ2Shape_contDiff _ _ b).continuous.continuousOn
    subset_closure Subset.rfl
  classical
  exact ((E₂).interpolate_continuousOn ((E₂).freeData (Pi.single z 1))).mono
    (closure_mono (M.partition.cell_le e))

end StokesBrickCartesianCell

variable (T : StokesBrickTaylorHoodTilePartition (A := A) M)

/-- A whole fine face between two neighboring tiles, with the actual free
face-center node. Only the two stated fine bricks carry that node. -/
structure StokesBrickTaylorHoodTileInterface where
  low : A
  high : A
  low_ne_high : low ≠ high
  lowSlot : Fin 2 × Fin 2
  highSlot : Fin 2 × Fin 2
  axis : Fin 3
  lowerCell : StokesBrickCartesianCell M ((T.plate low).cell lowSlot)
  upperCell : StokesBrickCartesianCell M ((T.plate high).cell highSlot)
  normal_eq : lowerCell.lower axis + lowerCell.width axis = upperCell.lower axis
  tangent_lower_eq : ∀ k ≠ axis, lowerCell.lower k = upperCell.lower k
  tangent_width_eq : ∀ k ≠ axis, lowerCell.width k = upperCell.width k
  node : (E₂).freeNodes
  low_node : (E₂).node ((T.plate low).cell lowSlot) (stokesBrickFaceQ2Slot axis true) = (node : V)
  high_node : (E₂).node ((T.plate high).cell highSlot)
    (stokesBrickFaceQ2Slot axis false) = (node : V)
  node_off : ∀ e : I, e ≠ (T.plate low).cell lowSlot → e ≠ (T.plate high).cell highSlot →
    ∀ b, (E₂).node e b ≠ (node : V)

namespace StokesBrickTaylorHoodTileInterface

variable {T} (F : StokesBrickTaylorHoodTileInterface T)

/-- The fine brick on the lower side of the oriented interface. -/
abbrev lowCell : I := (T.plate F.low).cell F.lowSlot

/-- The fine brick on the upper side of the oriented interface. -/
abbrev highCell : I := (T.plate F.high).cell F.highSlot

/-- The two fine bricks of the interface are distinct. -/
theorem lowCell_ne_highCell : F.lowCell ≠ F.highCell :=
  fun h => T.cell_notMem_range_of_ne F.low_ne_high F.lowSlot ⟨F.highSlot, h.symm⟩

/-- The actual shared closed face in the physical coordinates. -/
def sharedFace : Set V :=
  {x | x F.axis = F.upperCell.lower F.axis ∧
    ∀ k ≠ F.axis, x k ∈ Icc (F.lowerCell.lower k) (F.lowerCell.lower k + F.lowerCell.width k)}

/-- The two closed bricks intersect in exactly the whole shared face. -/
theorem sharedFace_eq_inter :
    F.sharedFace = closure (K F.lowCell) ∩ closure (K F.highCell) := by
  ext x
  rw [Set.mem_inter_iff, F.lowerCell.cell_eq, F.upperCell.cell_eq,
    mem_closure_axisBox_iff _ _ (fun k => by
      change F.lowerCell.lower k < F.lowerCell.lower k + F.lowerCell.width k
      linarith only [F.lowerCell.width_pos k]),
    mem_closure_axisBox_iff _ _ (fun k => by
      change F.upperCell.lower k < F.upperCell.lower k + F.upperCell.width k
      linarith only [F.upperCell.width_pos k])]
  change (_ ∧ (∀ k ≠ F.axis, _)) ↔
    (∀ k, x k ∈ Icc (F.lowerCell.lower k) (F.lowerCell.lower k + F.lowerCell.width k)) ∧
      ∀ k, x k ∈ Icc (F.upperCell.lower k) (F.upperCell.lower k + F.upperCell.width k)
  constructor
  · rintro ⟨hn, ht⟩
    constructor
    · intro k
      by_cases hk : k = F.axis
      · subst k
        rw [hn, ← F.normal_eq]
        exact ⟨by linarith only [(F.lowerCell.width_pos F.axis).le], le_rfl⟩
      · exact ht k hk
    · intro k
      by_cases hk : k = F.axis
      · subst k
        rw [hn]
        exact ⟨le_rfl, by linarith only [(F.upperCell.width_pos F.axis).le]⟩
      · rw [← F.tangent_lower_eq k hk, ← F.tangent_width_eq k hk]
        exact ht k hk
  · rintro ⟨hlo, hhi⟩
    refine ⟨?_, fun k _ => hlo k⟩
    exact le_antisymm ((hlo F.axis).2.trans_eq F.normal_eq) (hhi F.axis).1

/-- The physical area of the interface in its tangential coordinates. -/
def area : ℝ := ∏ k ∈ Finset.univ.erase F.axis, F.lowerCell.width k

/-- The interface has strictly positive area. -/
theorem area_pos : 0 < F.area := Finset.prod_pos fun k _ => F.lowerCell.width_pos k

/-- The upper and lower brick charts give the same physical face area. -/
theorem area_eq_upper :
    F.area = ∏ k ∈ Finset.univ.erase F.axis, F.upperCell.width k := by
  exact Finset.prod_congr rfl fun k hk => F.tangent_width_eq k (Finset.mem_erase.mp hk).1

/-- The signed two-tile incidence of the normal pointing from low to high. -/
def incidence (a : A) : ℝ := by
  classical
  exact (if a = F.low then 1 else 0) - if a = F.high then 1 else 0

variable [Finite I]

/-- The two normalized Q₂ shapes agree on the common physical trace
because both are the restriction of the same actual nodal hat. -/
theorem sharedFace_trace :
    EqOn
      (stokesUnitBrickQ2Shape (stokesBrickFaceQ2Slot F.axis true) ∘
        stokesBrickUnitCoordinates F.lowerCell.lower F.lowerCell.width)
      (stokesUnitBrickQ2Shape (stokesBrickFaceQ2Slot F.axis false) ∘
        stokesBrickUnitCoordinates F.upperCell.lower F.upperCell.width) F.sharedFace := by
  intro x hx
  rw [F.sharedFace_eq_inter] at hx
  exact (F.lowerCell.hat_eqOn_closure_of_node F.node _ F.low_node hx.1).symm.trans
    (F.upperCell.hat_eqOn_closure_of_node F.node _ F.high_node hx.2)

private def finePartition : StokesElementPartition Ω I where
  cell := M.partition.cell
  cell_le := M.partition.cell_le
  cover := M.partition.iUnion_cell_ae_eq
  disjoint := fun _ _ h => (M.partition.cell_disjoint h).aedisjoint

local notation "w" => (Subtype.val (stokesBrickTaylorHoodScalarHat M F.node))

private theorem partial_on {e : I} (C : StokesBrickCartesianCell M e) (b : Fin 3 → Fin 3)
    (hn : (E₂).node e b = (F.node : V)) (k : Fin 3) :
    (weakDeriv w (MultiIndexLE.single k) : V → ℝ) =ᵐ[volume.restrict (K e)]
      fun x => fderiv ℝ (stokesUnitBrickQ2Shape b ∘
        stokesBrickUnitCoordinates C.lower C.width) x (single k 1) := by
  apply (finePartition (M := M)).weakDeriv_eq_fderiv e w
    (stokesBrickScaledQ2Shape_contDiff _ _ b).contDiffOn _ k
  refine (stokesBrickTaylorHoodScalarHat_ae_cell M F.node e).trans ?_
  filter_upwards [ae_restrict_mem (M.partition.cell e).isOpen.measurableSet] with x hx
  exact C.hat_eqOn_of_node F.node b hn hx

/-- The face hat's physical weak partial on the lower incident cell. -/
theorem partial_low (k : Fin 3) :
    (weakDeriv w (MultiIndexLE.single k) : V → ℝ) =ᵐ[volume.restrict (K F.lowCell)]
      fun x => fderiv ℝ (stokesUnitBrickQ2Shape (stokesBrickFaceQ2Slot F.axis true) ∘
        stokesBrickUnitCoordinates F.lowerCell.lower F.lowerCell.width) x (single k 1) :=
  F.partial_on F.lowerCell _ F.low_node k

/-- The face hat's physical weak partial on the upper incident cell. -/
theorem partial_high (k : Fin 3) :
    (weakDeriv w (MultiIndexLE.single k) : V → ℝ) =ᵐ[volume.restrict (K F.highCell)]
      fun x => fderiv ℝ (stokesUnitBrickQ2Shape (stokesBrickFaceQ2Slot F.axis false) ∘
        stokesBrickUnitCoordinates F.upperCell.lower F.upperCell.width) x (single k 1) :=
  F.partial_on F.upperCell _ F.high_node k

/-- All other fine cells have zero weak derivatives of the actual face hat. -/
theorem partial_off (e : I) (hl : e ≠ F.lowCell) (hr : e ≠ F.highCell) (k : Fin 3) :
    (weakDeriv w (MultiIndexLE.single k) : V → ℝ) =ᵐ[volume.restrict (K e)] 0 := by
  apply (finePartition (M := M)).weakDeriv_eq_zero e w _ k
  refine (stokesBrickTaylorHoodScalarHat_ae_cell M F.node e).trans ?_
  filter_upwards [ae_restrict_mem (M.partition.cell e).isOpen.measurableSet] with x hx
  exact stokesBrickTaylorHoodNodalHat_eqOn_of_incidence M F.node e none
    (fun b => iff_of_false (F.node_off e hl hr b) (fun h => by cases h)) hx

/-- The physical Q₂ face-center hat directed along the oriented normal. -/
def velocity : stokesBrickTaylorHoodVelocity M :=
  ⟨PiLp.single 2 F.axis w, stokesBrickTaylorHoodScalarHat_single_mem M F.node F.axis⟩

/-- The flux of the unnormalized normal face-center hat. -/
def fluxMass : ℝ := (4 / 9) * F.area

omit [Finite I] in
/-- The physical hat flux is strictly positive in its given orientation. -/
theorem fluxMass_pos : 0 < F.fluxMass := mul_pos (by norm_num) F.area_pos

private theorem velocity_divergence :
    stokesDivergence Ω F.velocity.val = weakDeriv w (MultiIndexLE.single F.axis) :=
  stokesDivergence_single Ω _ _

open Classical in
/-- The physical weak divergence of the face test has equal and opposite
integrals on the two fine bricks, and vanishes on all other fine bricks. -/
theorem fineCell_flux (e : I) :
    (∫ x in K e, stokesDivergence Ω F.velocity.val x) =
      (if e = F.lowCell then F.fluxMass else 0) - if e = F.highCell then F.fluxMass else 0 := by
  rw [F.velocity_divergence]
  by_cases hl : e = F.lowCell
  · subst e
    rw [ite_eq_left rfl, ite_eq_right F.lowCell_ne_highCell, sub_zero,
      integral_congr_ae (F.partial_low F.axis), F.lowerCell.cell_eq,
      stokesBrickFaceQ2_integral_partial _ _ F.lowerCell.width_pos]
    rfl
  · rw [ite_eq_right hl, zero_sub]
    by_cases hr : e = F.highCell
    · subst e
      rw [ite_eq_left rfl, integral_congr_ae (F.partial_high F.axis), F.upperCell.cell_eq,
        stokesBrickFaceQ2_integral_partial _ _ F.upperCell.width_pos, fluxMass, F.area_eq_upper]
      simp only [Bool.false_eq_true, ite_false, neg_mul]
    · rw [ite_eq_right hr, neg_zero]
      exact integral_eq_zero_of_ae (F.partial_off e hl hr F.axis)

omit [Finite I] in
open Classical in
private theorem tile_slot_sum (a b : A) (s : Fin 2 × Fin 2) (z : ℝ) :
    (∑ c : Fin 2 × Fin 2, if (T.plate a).cell c = (T.plate b).cell s then z else 0) =
      if a = b then z else 0 := by
  classical
  by_cases h : a = b
  · subst b
    rw [ite_eq_left rfl, Finset.sum_eq_single s]
    · simp
    · intro d _ hd
      exact ite_eq_right (fun he => hd ((T.plate a).cell.injective he))
    · simp
  · rw [ite_eq_right h]
    exact Finset.sum_eq_zero fun c _ =>
      ite_eq_right (fun he => T.cell_notMem_range_of_ne h c ⟨s, he.symm⟩)

set_option maxHeartbeats 1800000 in
-- Partition the physical tile into its actual four fine bricks and sum the exact rows.
/-- Only the two incident tile divergence moments change under the face test. -/
theorem tile_flux (a : A) :
    (∫ x in (T.tile a : Set V), stokesDivergence Ω F.velocity.val x) =
      F.fluxMass * F.incidence a := by
  classical
  let _ : IsFiniteMeasure (volume.restrict (Ω : Set V)) :=
    isFiniteMeasure_restrict.2 M.bounded.measure_lt_top.ne
  let g := stokesDivergence Ω F.velocity.val
  let f : V → ℝ := g
  change (∫ x, f x ∂volume.restrict ((T.plate a).domain : Set V)) = _
  rw [(T.plate a).volume_restrict_eq_sum]
  rw [integral_finsetSum_measure (fun c _ =>
    ((Lp.memLp g).integrable (by norm_num)).mono_measure
      (Measure.restrict_mono (M.partition.cell_le ((T.plate a).cell c)) le_rfl))]
  change (∑ c, ∫ x in K ((T.plate a).cell c), stokesDivergence Ω F.velocity.val x) = _
  simp_rw [F.fineCell_flux]
  rw [Finset.sum_sub_distrib, tile_slot_sum, tile_slot_sum]
  unfold incidence
  rw [mul_sub]
  congr 1 <;> split <;> simp

/-- The physical face correction with prescribed oriented flux amplitude. -/
def fluxCorrection (t : ℝ) : stokesBrickTaylorHoodVelocity M :=
  (t / F.fluxMass) • F.velocity

/-- The normalized correction supplies the prescribed tile flux with
opposite sign on the other incident tile and zero change elsewhere. -/
theorem fluxCorrection_tile_flux (t : ℝ) (a : A) :
    (∫ x in (T.tile a : Set V), stokesDivergence Ω (F.fluxCorrection t).val x) =
      t * F.incidence a := by
  let d := stokesDivergence Ω F.velocity.val
  let s := t / F.fluxMass
  have hscale : stokesDivergence Ω (F.fluxCorrection t).val = s • d :=
    (stokesDivergence Ω).map_smul s F.velocity.val
  rw [hscale]
  calc
    _ = ∫ x in (T.tile a : Set V), s * d x := by
      apply integral_congr_ae
      have hm : volume.restrict (T.tile a : Set V) ≤ volume.restrict (Ω : Set V) :=
        Measure.restrict_mono (T.plate a).domain_le le_rfl
      filter_upwards [(Lp.coeFn_smul s d).filter_mono (ae_mono hm)] with x hx
      rw [hx, Pi.smul_apply, smul_eq_mul]
    _ = _ := by
      rw [integral_const_mul]
      change s * (∫ x in (T.tile a : Set V), stokesDivergence Ω F.velocity.val x) = _
      rw [F.tile_flux, ← mul_assoc]
      exact congrArg (fun y : ℝ => y * F.incidence a) (div_mul_cancel₀ _ F.fluxMass_pos.ne')


/-- The normalized velocity has zero weak partials off its two incident bricks. -/
theorem fluxCorrection_partial_off (t : ℝ) (e : I) (hl : e ≠ F.lowCell)
    (hr : e ≠ F.highCell) (k l : Fin 3) :
    (weakDeriv ((F.fluxCorrection t).val k) (MultiIndexLE.single l) : V → ℝ) =ᵐ[
      volume.restrict (K e)] 0 := by
  let D : SobolevEuclidean 3 1 2 Ω →L[ℝ] StokesPressure Ω :=
    weakDerivL ℝ (basisFun (Fin 3) ℝ).toBasis 1 2 Ω volume (MultiIndexLE.single l)
  let s := t / F.fluxMass
  change (D (s • (PiLp.single 2 F.axis w : StokesVelocity Ω) k) : V → ℝ) =ᵐ[_] 0
  rw [map_smul]
  have hm := Measure.restrict_mono (M.partition.cell_le e) (μ := (volume : Measure V)) le_rfl
  by_cases h : k = F.axis
  · subst k
    rw [PiLp.single_eq_same]
    filter_upwards [ae_mono hm (Lp.coeFn_smul s (D w)), F.partial_off e hl hr l] with x hx hz
    change D w x = _ at hz
    rw [hx, Pi.smul_apply, hz, Pi.zero_apply, smul_zero]
  · rw [PiLp.single_eq_of_ne 2 h, map_zero, smul_zero]
    exact ae_mono hm (Lp.coeFn_zero _ _ _)

end StokesBrickTaylorHoodTileInterface
end
end ElmanSilvesterWathen.Chapter03
