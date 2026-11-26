/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.BrickTaylorHoodTensorInfSup
import NumlibSurface.ElmanSilvesterWathen.Chapter03.BrickTaylorHoodTensorKnotPlates

/-! # Brick Taylor–Hood stability with the paired plates constructed from knots -/

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 Chapter08 EuclideanSpace MeasureTheory Set TopologicalSpace

noncomputable section

variable (lo hi : Fin 3 → ℝ)

local notation "D" => axisBox lo hi
local notation "mD" => volume.restrict (D : Set (FlowSpace 3))

set_option maxHeartbeats 1000000 in
-- Instantiate the existing uniform estimate with the physical plates from the knots.
/-- On a fixed positive-width Cartesian box, fitted tensor grids with paired
second and third directions satisfy a uniform physical Q₂–Q₁ inf–sup bound
under a per-brick aspect bound. The thin width is shared by all four cells
of each plate and gives a plate width ratio bounded by the square of the
brick aspect bound. -/
theorem stokesBrickTaylorHood_uniformInfSup_tensorKnots (hbox : ∀ k, lo k < hi k)
    {ρ : ℝ} (hρ : 0 < ρ) :
    let _ : IsFiniteMeasure mD :=
      isFiniteMeasure_restrict.2 (axisBox_isBounded lo hi).measure_lt_top.ne
    ∃ β > 0, ∀ {I : Type*} [Finite I] {M : PoissonBrickMesh D I} {nx ny nz : ℕ}
      (G : StokesBrickTaylorHoodPairedTensorGrid M nx ny nz),
      (∀ i k l, G.width i k ≤ ρ * G.width i l) →
      ∀ p : stokesBrickTaylorHoodMeanZero M,
        β * ‖p‖ ≤
          ‖(stokesPressureForm D p.val).comp (stokesBrickTaylorHoodVelocity M).subtypeL‖ := by
  let _ : IsFiniteMeasure mD :=
    isFiniteMeasure_restrict.2 (axisBox_isBounded lo hi).measure_lt_top.ne
  obtain ⟨β, hβ, hinfsup⟩ :=
    stokesBrickTaylorHood_uniformInfSup_tensorBox lo hi hbox (sq_pos_of_pos hρ)
  refine ⟨β, hβ, ?_⟩
  intro I _ M nx ny nz G hshape p
  let h (a : StokesBrickTensorTileIndex nx ny nz) := (G.pairedPlate a).cellWidths (0, 0) 0 / ρ
  refine hinfsup G.pairedTiling h ?_ p
  intro a s k
  change h a ≤ (G.pairedPlate a).cellWidths s k ∧
    (G.pairedPlate a).cellWidths s k ≤ ρ ^ 2 * h a
  have hthin : (G.pairedPlate a).cellWidths (0, 0) 0 =
      G.width (stokesBrickTensorTileCell a s) 0 := by
    rw [G.pairedPlate_width]
    rfl
  rw [G.pairedPlate_width]
  dsimp only [h]
  rw [hthin]
  refine ⟨(div_le_iff₀ hρ).2 (by simpa only [mul_comm] using hshape _ 0 k), ?_⟩
  calc
    _ ≤ ρ * G.width (stokesBrickTensorTileCell a s) 0 := hshape _ k 0
    _ = ρ ^ 2 * (G.width (stokesBrickTensorTileCell a s) 0 / ρ) := by
      field_simp

end
end ElmanSilvesterWathen.Chapter03
