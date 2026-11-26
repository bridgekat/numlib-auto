/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.BrickTaylorHoodTensorFineFaces
import NumlibSurface.ElmanSilvesterWathen.Chapter03.BrickTaylorHoodAveragingStability

/-! # Signed integrated face residuals on physical paired brick tiles -/

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 EuclideanSpace MeasureTheory Set TopologicalSpace
open StokesBrickTaylorHoodTileFaceFamily

noncomputable section

local notation "V" => FlowSpace 3

variable {Ω : Opens V} {I : Type*} {M : PoissonBrickMesh Ω I} {nx ny nz : ℕ}
  {G : StokesBrickTaylorHoodPairedTensorGrid M nx ny nz}

local notation "J" => StokesBrickFineTensorIndex nx (2 * ny) (2 * nz)
local notation "Tiles" => StokesBrickTensorTileIndex nx ny nz
local notation "E" => StokesBrickTensorTileFaceIndex nx ny nz
local notation "F" => StokesBrickInteriorFineFace nx (2 * ny) (2 * nz)
local notation "Slot" => Fin 2 × Fin 2
local notation "U₀" => stokesZeroBoundaryVelocity Ω
local notation "K[" i "]" => (M.partition.cell (G.cells i) : Set V)

/-- A selected interface between two distinct tiles is an actual interior fine face. -/
def StokesBrickTensorTileFaceIndex.interiorFineFace (e : E) : F :=
  ⟨(e.lowFine, e.highFine, e.axis), e.highFine_coord⟩

namespace StokesBrickTaylorHoodTensorTiling

variable (S : StokesBrickTaylorHoodTensorTiling G)

private def cellIndex : Tiles × Slot ≃ J :=
  (Equiv.ofBijective (fun p => (S.plate p.1).cell p.2)
    S.partition.cell_bijective).trans G.cells.symm

private theorem cellIndex_apply (a : Tiles) (s : Slot) :
    S.cellIndex (a, s) = stokesBrickTensorTileCell a s := by
  change G.cells.symm ((S.plate a).cell s) = _
  rw [S.cell_eq, Equiv.symm_apply_apply]

private def owner (i : J) : Tiles := (S.cellIndex.symm i).1

private theorem owner_cellIndex (a : Tiles) (s : Slot) : S.owner (S.cellIndex (a, s)) = a := by
  simp [owner]

private theorem owner_fineCell (a : Tiles) (s : Slot) :
    S.owner (stokesBrickTensorTileCell a s) = a := by
  rw [← S.cellIndex_apply, S.owner_cellIndex]

private def tileMask (a : Tiles) (i : J) : ℝ := if a = S.owner i then 1 else 0

private theorem sum_tileMask (a : Tiles) (f : J → ℝ) :
    (∑ i : J, S.tileMask a i * f i) = ∑ s : Slot, f (stokesBrickTensorTileCell a s) := by
  calc
    _ = ∑ p : Tiles × Slot, S.tileMask a (S.cellIndex p) * f (S.cellIndex p) :=
      (Equiv.sum_comp S.cellIndex _).symm
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [tileMask, S.cellIndex_apply, S.owner_fineCell]
      rw [Finset.sum_eq_single a]
      · simp
      · intro b _ hb
        simp [Ne.symm hb]
      · simp

set_option maxHeartbeats 1700000 in
-- Use the physical measure identity for the four bricks of this exact tile.
private theorem tileMoments_eq_weighted_cellDivergence [Finite I]
    (v : StokesVelocity Ω) (a : Tiles) :
    tileMoments S.partition v a =
      ∑ i : J, S.tileMask a i * ∫ x in K[i], stokesDivergence Ω v x := by
  let _ : IsFiniteMeasure (volume.restrict (Ω : Set V)) :=
    isFiniteMeasure_restrict.2 M.bounded.measure_lt_top.ne
  let q := stokesDivergence Ω v
  rw [tileMoments_apply, S.sum_tileMask]
  change (∫ x, (q : V → ℝ) x ∂volume.restrict ((S.plate a).domain : Set V)) = _
  rw [(S.plate a).volume_restrict_eq_sum]
  rw [integral_finsetSum_measure (fun s _ =>
    ((Lp.memLp q).integrable (by norm_num)).mono_measure
      (Measure.restrict_mono (M.partition.cell_le ((S.plate a).cell s)) le_rfl))]
  exact Finset.sum_congr rfl fun s _ => by rw [S.cell_eq]

private def selectedEmbedding : E ↪ F where
  toFun := StokesBrickTensorTileFaceIndex.interiorFineFace
  inj' := by
    intro e f heq
    have haxis : e.axis = f.axis :=
      congrArg StokesBrickInteriorFineFace.axis heq
    have hl : e.lowFine = f.lowFine :=
      congrArg StokesBrickInteriorFineFace.low heq
    have hp : (e.low, e.lowSlot) = (f.low, f.lowSlot) := by
      apply S.cellIndex.injective
      rw [S.cellIndex_apply, S.cellIndex_apply]
      exact hl
    exact Subtype.ext (Prod.ext haxis hp)

set_option maxHeartbeats 1800000 in
-- The cross-tile enumeration covers every positive normal cross-tile fine face.
private theorem owner_eq_of_not_selected (e : F) (he : e ∉ range S.selectedEmbedding) :
    S.owner e.low = S.owner e.high := by
  let p := S.cellIndex.symm e.low
  let q := S.cellIndex.symm e.high
  have hp : stokesBrickTensorTileCell p.1 p.2 = e.low :=
    (S.cellIndex_apply p.1 p.2).symm.trans (S.cellIndex.apply_symm_apply e.low)
  have hq : stokesBrickTensorTileCell q.1 q.2 = e.high :=
    (S.cellIndex_apply q.1 q.2).symm.trans (S.cellIndex.apply_symm_apply e.high)
  by_contra hn
  change p.1 ≠ q.1 at hn
  have hstep (a : Fin 3) : stokesBrickFineTensorCoord (stokesBrickTensorTileCell q.1 q.2) a =
      stokesBrickFineTensorCoord (stokesBrickTensorTileCell p.1 p.2) a +
        if a = e.axis then 1 else 0 := by
    rw [hp, hq, e.coord_eq]
  obtain ⟨f, ha, hf, hs, _, _⟩ :=
    StokesBrickTensorTileFaceIndex.exists_of_crossTile p.2 q.2 e.axis hn hstep
  apply he
  refine ⟨f, StokesBrickInteriorFineFace.eq_of_low_axis ?_ ha⟩
  change stokesBrickTensorTileCell f.low f.lowSlot = e.low
  rw [hf, hs, hp]

private theorem tileMask_jump_selected (a : Tiles) (e : E) :
    S.tileMask a (S.selectedEmbedding e).low - S.tileMask a (S.selectedEmbedding e).high =
      (S.faceFamily.face e).incidence a := by
  have hl : S.owner (S.selectedEmbedding e).low = e.low := by
    change S.owner (stokesBrickTensorTileCell e.low e.lowSlot) = _
    rw [← S.cellIndex_apply, S.owner_cellIndex]
  have hh : S.owner (S.selectedEmbedding e).high = e.high := by
    change S.owner (stokesBrickTensorTileCell e.high e.highSlot) = _
    rw [← S.cellIndex_apply, S.owner_cellIndex]
  rw [tileMask, tileMask, hl, hh]
  unfold StokesBrickTaylorHoodTileInterface.incidence
  have hlo : (S.faceFamily.face e).low = e.low := rfl
  have hhi : (S.faceFamily.face e).high = e.high := rfl
  rw [hlo, hhi]
  by_cases hla : a = e.low <;> by_cases hha : a = e.high <;> simp [hla, hha]

variable [Finite I]

/-- Exact physical tile Gauss–Green for a homogeneous Sobolev velocity.
Equal tile owners cancel interior fine faces. Exterior sides vanish.
Only the signed traces on the selected cross-tile faces remain. -/
theorem tileMoments_eq_fineFaceFlux_sum (u : U₀) (a : Tiles) :
    tileMoments S.partition u.val a =
      ∑ e : E, G.fineFaceFlux e.interiorFineFace u * (S.faceFamily.face e).incidence a := by
  rw [S.tileMoments_eq_weighted_cellDivergence, G.weighted_cellDivergence_eq_fineFaceFlux]
  let g (e : F) := G.fineFaceFlux e u * (S.tileMask a e.low - S.tileMask a e.high)
  have hg : (∑ e : F, g e) = ∑ e : E, g (S.selectedEmbedding e) := by
    apply stokesBrick_sum_of_zero_off_embedding S.selectedEmbedding
    intro e he
    have ho := S.owner_eq_of_not_selected e he
    simp only [g, tileMask, ho, sub_self, mul_zero]
  change (∑ e : F, g e) = _
  rw [hg]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [g, S.tileMask_jump_selected]
  rfl

local notation "Q[" u "]" => stokesBrickQ2VelocityAveragingL M u

/-- The actual fine-face normal residuals of the incident-mean interpolant
give exactly the discrepancy of the weak divergence moments on each tile. -/
theorem averagingNormalResidual_tileBalance (u : U₀) (a : Tiles) :
    tileMoments S.partition u.val a - tileMoments S.partition Q[u].val a =
      ∑ e : E, averagingNormalResidualL (G := G) u e * (S.faceFamily.face e).incidence a := by
  let v : U₀ := ⟨u.val - Q[u].val, (stokesZeroBoundaryVelocity Ω).sub_mem u.property
    (stokesBrickTaylorHoodVelocity_le_zeroBoundary M Q[u].property)⟩
  have hl : tileMoments S.partition u.val a - tileMoments S.partition Q[u].val a =
      tileMoments S.partition v.val a := by
    change _ = tileMoments S.partition (u.val - Q[u].val) a
    rw [map_sub, Pi.sub_apply]
  rw [hl, S.tileMoments_eq_fineFaceFlux_sum]
  rfl

/-- The concrete homogeneous transfer data on the tensor tiling, including
the exact signed tile balance. -/
def averagingNodalTransfer {h ρ : ℝ} (hh : 0 < h) (hρ : 0 < ρ)
    (hs : ∀ (i : J) a, h ≤ G.width i a ∧ G.width i a ≤ ρ * h) :
    S.faceFamily.NodalTransfer (fun _ => h)
      (Real.sqrt (34012224 * ρ ^ 4)) (Real.sqrt (162 * (2 * ρ ^ 3 + 52488 * ρ ^ 5))) :=
  S.averagingNodalTransfer_of_balance hh hρ hs S.averagingNormalResidual_tileBalance

end StokesBrickTaylorHoodTensorTiling
end
end ElmanSilvesterWathen.Chapter03
