/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.BrickTaylorHoodTensorTileBalance

/-! # Physical coarse lift and uniform brick Taylor–Hood inf–sup on a tensor box -/

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 Chapter08 EuclideanSpace MeasureTheory Set TopologicalSpace
open StokesBrickTaylorHoodTileFaceFamily

noncomputable section

local notation "V" => FlowSpace 3

/-- The gradient bound of the corrected incident-mean transfer for a
common fine-width ratio. -/
def stokesBrickTensorCoarseTransferFactor (ρ : ℝ) : ℝ :=
  Real.sqrt (34012224 * ρ ^ 4) +
    Real.sqrt (2916 * ρ ^ 3) * Real.sqrt (162 * (2 * ρ ^ 3 + 52488 * ρ ^ 5))

namespace StokesBrickTaylorHoodTensorTiling

variable {Ω : Opens V} {I : Type*} [Finite I] {M : PoissonBrickMesh Ω I} {nx ny nz : ℕ}
  {G : StokesBrickTaylorHoodPairedTensorGrid M nx ny nz} (S : StokesBrickTaylorHoodTensorTiling G)

local notation "mΩ" => volume.restrict (Ω : Set V)
local notation "J" => StokesBrickFineTensorIndex nx (2 * ny) (2 * nz)
local notation "Tiles" => StokesBrickTensorTileIndex nx ny nz
local notation "U₀" => stokesZeroBoundaryVelocity Ω
local notation "X" => stokesBrickTaylorHoodVelocity M

/-- The corrected incident-mean velocity preserves the physical weak tile moments. -/
theorem correctedAveraging_tileMoments {h ρ : ℝ} (hh : 0 < h) (hρ : 0 < ρ)
    (hs : ∀ (i : J) a, h ≤ G.width i a ∧ G.width i a ≤ ρ * h) (u : U₀) (a : Tiles) :
    tileMoments S.partition
        (S.faceFamily.correctedVelocity (S.averagingNodalTransfer hh hρ hs) u).val a =
      tileMoments S.partition u.val a :=
  S.faceFamily.correctedVelocity_tileMoments (S.averagingNodalTransfer hh hρ hs) u a

set_option maxHeartbeats 2000000 in
-- Use the actual cell charts of the selected face family for the bubble bound.
/-- Given the continuous divergence inverse on the domain, the verified
physical incident-mean transfer produces the prescribed mean-zero tile
moments and the gradient bound under the common fine-width condition. -/
theorem exists_coarseLift_of_commonWidths [IsFiniteMeasure mΩ]
    {h ρ L : ℝ} (hh : 0 < h) (hρ : 0 < ρ)
    (hs : ∀ (i : J) a, h ≤ G.width i a ∧ G.width i a ≤ ρ * h)
    (R : stokesMeanZeroPressure Ω →L[ℝ] U₀) (hR : ‖R‖ ≤ L)
    (hright : Function.RightInverse R (stokesZeroBoundaryDivergence Ω))
    (c : Tiles → ℝ) (hc : (∑ a, (S.plate a).volumeReal * c a) = 0) :
    ∃ w : X, stokesVelocityGradientNorm w.val ≤
      (stokesBrickTensorCoarseTransferFactor ρ * L) * ‖S.partition.coarseExpansion c‖ ∧
      ∀ a, (∫ x in (S.partition.tile a : Set V), stokesDivergence Ω w.val x) =
        (S.plate a).volumeReal * c a := by
  let D := S.averagingNodalTransfer hh hρ hs
  exact S.faceFamily.exists_coarseLift_of_nodalTransfer D hρ
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) R hR hright (fun _ => hh)
    (fun e k => hs e.lowFine k) (fun e k => hs e.highFine k) c hc

end StokesBrickTaylorHoodTensorTiling

section FixedBox

variable (lo hi : Fin 3 → ℝ)

local notation "D" => axisBox lo hi
local notation "mD" => volume.restrict (D : Set V)

private theorem tensorBox_nonempty (hbox : ∀ k, lo k < hi k) : (D : Set V).Nonempty := by
  refine ⟨WithLp.toLp 2 (fun k => (lo k + hi k) / 2), mem_axisBox.2 fun k => ?_⟩
  change lo k < (lo k + hi k) / 2 ∧ (lo k + hi k) / 2 < hi k
  constructor <;> linarith only [hbox k]

private theorem tensorBox_finiteMeasure : IsFiniteMeasure mD :=
  isFiniteMeasure_restrict.2 (axisBox_isBounded lo hi).measure_lt_top.ne

set_option maxHeartbeats 1200000 in
-- Apply the physical continuous inverse theorem in dimension three.
private theorem tensorBox_hasDivergenceInverse [IsFiniteMeasure mD] (hbox : ∀ k, lo k < hi k) :
    ∃ L > 0, ∃ R : stokesMeanZeroPressure D →L[ℝ] stokesZeroBoundaryVelocity D,
      ‖R‖ ≤ L ∧ Function.RightInverse R (stokesZeroBoundaryDivergence D) := by
  obtain ⟨x, hx⟩ := tensorBox_nonempty lo hi hbox
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (axisBox lo hi).isOpen x hx
  exact exists_stokesDivergenceRightInverse_starShapedBall (d := 1)
    (axisBox_isBounded lo hi) hr hball fun y hy => (convex_axisBox lo hi).starConvex (hball hy)

private theorem fineIndex_nonempty {I : Type*} {nx ny nz : ℕ} {M : PoissonBrickMesh D I}
    (G : StokesBrickTaylorHoodPairedTensorGrid M nx ny nz) (hbox : ∀ k, lo k < hi k) :
    Nonempty (StokesBrickFineTensorIndex nx (2 * ny) (2 * nz)) := by
  obtain ⟨x, hx⟩ := tensorBox_nonempty lo hi hbox
  have h : x ∈ closure (D : Set V) := subset_closure hx
  rw [M.partition.closure_eq] at h
  obtain ⟨i, _⟩ := Set.mem_iUnion.1 h
  exact ⟨G.cells.symm i⟩

set_option maxHeartbeats 2600000 in
-- The continuous divergence inverse and Poincaré constant are fixed on the box.
/-- **Lemma 3.8** of [elman2014finite], in tile-moment form. On a fixed
positive-width Cartesian box, arbitrary volume-weighted mean-zero tile
coefficients have an actual homogeneous Q₂ lift bounded in the full H¹
norm, uniformly over the fitted tensor grids and shape-comparable
physical plate certificates. -/
theorem stokesBrickTaylorHood_uniformCoarseLift_tensorBox (hbox : ∀ k, lo k < hi k)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ L > 0, ∀ {I : Type*} [Finite I] {M : PoissonBrickMesh D I} {nx ny nz : ℕ}
      {G : StokesBrickTaylorHoodPairedTensorGrid M nx ny nz}
      (S : StokesBrickTaylorHoodTensorTiling G)
      (h : StokesBrickTensorTileIndex nx ny nz → ℝ),
      (∀ a s k, h a ≤ (S.plate a).cellWidths s k ∧ (S.plate a).cellWidths s k ≤ ρ * h a) →
      ∀ c : StokesBrickTensorTileIndex nx ny nz → ℝ,
        (∑ a, (S.plate a).volumeReal * c a) = 0 →
        ∃ w : stokesBrickTaylorHoodVelocity M, ‖w‖ ≤ L * ‖S.partition.coarseExpansion c‖ ∧
          ∀ a, (∫ x in (S.partition.tile a : Set V), stokesDivergence D w.val x) =
            (S.plate a).volumeReal * c a := by
  let _ := tensorBox_finiteMeasure lo hi
  obtain ⟨L, hL, R, hR, hright⟩ := tensorBox_hasDivergenceInverse lo hi hbox
  obtain ⟨r, hr, hball⟩ := (axisBox_isBounded lo hi).subset_ball_lt 0 (0 : V)
  obtain ⟨α, hα, hcoer⟩ := exists_stokesZeroBoundaryVelocity_coercivity hr.le hball
  let C := (Real.sqrt α)⁻¹
  let B := stokesBrickTensorCoarseTransferFactor (ρ ^ 2)
  have hC : 0 < C := by dsimp only [C]; positivity
  have hB : 0 < B := by dsimp only [B, stokesBrickTensorCoarseTransferFactor]; positivity
  refine ⟨C * (B * L), by positivity, ?_⟩
  intro I _ M nx ny nz G S h hs c hc
  let _ := fineIndex_nonempty lo hi G hbox
  obtain ⟨s, hspos, hwidth⟩ :=
    G.exists_comparable_widths_of_aspect hρ (S.aspect_of_plateShape hρ.le h hs)
  obtain ⟨w, hw, hflux⟩ :=
    S.exists_coarseLift_of_commonWidths hspos (sq_pos_of_pos hρ) hwidth R hR hright c hc
  have hnorm := stokesBrickTaylorHood_norm_le_gradient_of_coercivity hα w.val
    (hcoer w.val (stokesBrickTaylorHoodVelocity_le_zeroBoundary M w.property))
  exact ⟨w, hnorm.trans ((mul_le_mul_of_nonneg_left hw hC.le).trans_eq (by ring)), hflux⟩

set_option maxHeartbeats 1900000 in
-- Apply the tile lift to the orthogonal physical projection of the pressure.
/-- **Equation (3.126)** of [elman2014finite]. The coarse projected pressure
has a physical homogeneous Q₂ test attaining its squared norm in the
divergence pairing, with a uniform full H¹ bound. -/
theorem stokesBrickTaylorHood_uniformCoarsePressureTest_tensorBox (hbox : ∀ k, lo k < hi k)
    {ρ : ℝ} (hρ : 0 < ρ) :
    let _ : IsFiniteMeasure mD := tensorBox_finiteMeasure lo hi
    ∃ L > 0, ∀ {I : Type*} [Finite I] {M : PoissonBrickMesh D I} {nx ny nz : ℕ}
      {G : StokesBrickTaylorHoodPairedTensorGrid M nx ny nz}
      (S : StokesBrickTaylorHoodTensorTiling G)
      (h : StokesBrickTensorTileIndex nx ny nz → ℝ),
      (∀ a s k, h a ≤ (S.plate a).cellWidths s k ∧ (S.plate a).cellWidths s k ≤ ρ * h a) →
      ∀ p : stokesBrickTaylorHoodMeanZero M,
        let q := S.partition.coarseSpace.starProjection p.val
        ∃ w : stokesBrickTaylorHoodVelocity M,
          ‖w‖ ≤ L * ‖q‖ ∧ stokesPressureForm D q w.val = ‖q‖ ^ 2 := by
  let _ := tensorBox_finiteMeasure lo hi
  obtain ⟨L, hL, hlift⟩ := stokesBrickTaylorHood_uniformCoarseLift_tensorBox lo hi hbox hρ
  refine ⟨L, hL, ?_⟩
  intro I _ M nx ny nz G S h hs p
  let c := S.partition.pressureMean p.val
  have hc : (∑ a, (S.plate a).volumeReal * c a) = 0 :=
    S.partition.pressureMean_sum_volume_eq_zero p.val p.property.2
  obtain ⟨w, hw, hflux⟩ := hlift S h hs c hc
  dsimp only
  rw [S.partition.starProjection_eq_coarseExpansion]
  refine ⟨w, hw, ?_⟩
  change stokesPressureForm D (S.partition.coarseExpansion c) w.val =
    ‖S.partition.coarseExpansion c‖ ^ 2
  rw [S.partition.pressureForm_coarseExpansion, S.partition.coarseExpansion_norm_sq]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hflux]
  change _ = (S.plate a).volumeReal * c a ^ 2
  ring

set_option maxHeartbeats 2300000 in
-- Use the physical coarse lift with the existing orthogonal pressure split.
/-- **Equations (3.126)–(3.129)** of [elman2014finite]. The enclosed
physical Q₂–Q₁ pair on a fixed positive-width Cartesian box is uniformly
inf–sup stable over fitted tensor grids with the shape-comparable
paired physical plates. The velocity dual norm is induced by H¹. -/
theorem stokesBrickTaylorHood_uniformInfSup_tensorBox (hbox : ∀ k, lo k < hi k)
    {ρ : ℝ} (hρ : 0 < ρ) :
    let _ : IsFiniteMeasure mD := tensorBox_finiteMeasure lo hi
    ∃ β > 0, ∀ {I : Type*} [Finite I] {M : PoissonBrickMesh D I} {nx ny nz : ℕ}
      {G : StokesBrickTaylorHoodPairedTensorGrid M nx ny nz}
      (S : StokesBrickTaylorHoodTensorTiling G)
      (h : StokesBrickTensorTileIndex nx ny nz → ℝ),
      (∀ a s k, h a ≤ (S.plate a).cellWidths s k ∧ (S.plate a).cellWidths s k ≤ ρ * h a) →
      ∀ p : stokesBrickTaylorHoodMeanZero M,
        β * ‖p‖ ≤
          ‖(stokesPressureForm D p.val).comp (stokesBrickTaylorHoodVelocity M).subtypeL‖ := by
  let _ := tensorBox_finiteMeasure lo hi
  obtain ⟨L, hL, hlift⟩ := stokesBrickTaylorHood_uniformCoarseLift_tensorBox lo hi hbox hρ
  obtain ⟨β, hβ, hstable⟩ := stokesBrickTaylorHood_uniformInfSup_of_tileFluxLift
    D (axisBox_isBounded lo hi) hρ hL.le
  refine ⟨β, hβ, ?_⟩
  intro I _ M nx ny nz G S h hs p
  have hh (a : StokesBrickTensorTileIndex nx ny nz) : 0 < h a := by
    by_contra hno
    have hmul := mul_nonpos_of_nonneg_of_nonpos hρ.le (le_of_not_gt hno)
    exact (not_le_of_gt ((S.plate a).cellWidths_pos (0, 0) 0)) ((hs a (0, 0) 0).2.trans hmul)
  refine hstable S.partition h hh hs ?_ p
  intro c hc
  obtain ⟨w, hw, hflux⟩ := hlift S h hs c hc
  exact ⟨w, (stokesVelocityGradientNorm_le w.val).trans hw, hflux⟩

end FixedBox
end
end ElmanSilvesterWathen.Chapter03
