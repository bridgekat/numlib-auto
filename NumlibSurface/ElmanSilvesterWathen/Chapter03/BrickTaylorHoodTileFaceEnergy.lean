/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.BrickTaylorHoodTileFace
import NumlibSurface.ElmanSilvesterWathen.Chapter03.BrickTaylorHoodPlateEnergy

/-! # Shape-local energy of normalized brick tile face corrections -/

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 Chapter08 EuclideanSpace Filter MeasureTheory Set SobolevMultiIndex
  TopologicalSpace

noncomputable section

local notation "V" => FlowSpace 3

namespace StokesBrickTaylorHoodTileInterface

variable {Ω : Opens V} {I A : Type*} [Finite I] {M : PoissonBrickMesh Ω I}
  {T : StokesBrickTaylorHoodTilePartition (A := A) M}
  (F : StokesBrickTaylorHoodTileInterface T)

local notation "K" e => (M.partition.cell e : Set V)
local notation "mΩ" => volume.restrict (Ω : Set V)
local notation "w" => (Subtype.val (stokesBrickTaylorHoodScalarHat M F.node))
local notation "D" k => (weakDeriv w (MultiIndexLE.single k))

private theorem partial_cell_sq_le {h : ℝ} (hh : 0 < h)
    {e : I} (C : StokesBrickCartesianCell M e) (hw : ∀ k, h ≤ C.width k)
    (k : Fin 3) (b : Fin 3 → Fin 3)
    (hf : (D k : V → ℝ) =ᵐ[volume.restrict (K e)]
      fun x => fderiv ℝ (stokesUnitBrickQ2Shape b ∘
        stokesBrickUnitCoordinates C.lower C.width) x (single k 1)) :
    (∫ x in K e, (D k) x ^ 2) ≤ volume.real (K e) * (4 / h) ^ 2 := by
  let _ : IsFiniteMeasure (volume.restrict (K e)) :=
    isFiniteMeasure_restrict.2 ((M.bounded.subset (M.partition.cell_le e)).measure_lt_top.ne)
  have hg : Integrable (fun x => (D k) x ^ 2) (volume.restrict (K e)) :=
    (Lp.memLp (D k)).integrable_sq.mono_measure
      (Measure.restrict_mono (M.partition.cell_le e) le_rfl)
  have hbound : ∀ᵐ x ∂volume.restrict (K e), (D k) x ^ 2 ≤ (4 / h) ^ 2 := by
    filter_upwards [hf, ae_restrict_mem (M.partition.cell e).isOpen.measurableSet] with x hx he
    rw [hx, ← sq_abs]
    exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).2
      (stokesBrickScaledQ2Shape_partial_abs_le _ _ hh hw b x (C.unitCoord_mem he) k)
  calc
    _ ≤ ∫ _ : V in K e, (4 / h) ^ 2 := integral_mono_ae hg (integrable_const _) hbound
    _ = _ := by rw [setIntegral_const, smul_eq_mul]

set_option maxHeartbeats 1900000 in
-- The scalar weak derivative is supported on the two open fine bricks.
private theorem partial_sq_le {h : ℝ} (hh : 0 < h)
    (hl : ∀ k, h ≤ F.lowerCell.width k) (hr : ∀ k, h ≤ F.upperCell.width k) (k : Fin 3) :
    ‖D k‖ ^ 2 ≤ (volume.real (K F.lowCell) + volume.real (K F.highCell)) * (4 / h) ^ 2 := by
  classical
  let _ := Fintype.ofFinite I
  let f : V → ℝ := fun x => (D k) x ^ 2
  let S : Finset I := {F.lowCell, F.highCell}
  have hf : Integrable f mΩ := (Lp.memLp (D k)).integrable_sq
  have hsum : (∫ x, f x ∂mΩ) = ∑ e : I, ∫ x in K e, f x := by
    rw [M.partition.volume_restrict_eq_sum]
    exact integral_finsetSum_measure fun e _ =>
      hf.mono_measure (Measure.restrict_mono (M.partition.cell_le e) le_rfl)
  rw [L2.norm_sq_eq_integral_sq]
  change (∫ x, f x ∂mΩ) ≤ _
  rw [hsum, ← Finset.sum_subset (Finset.subset_univ S)]
  · have hlow := F.partial_cell_sq_le hh F.lowerCell hl k _ (F.partial_low k)
    have hhigh := F.partial_cell_sq_le hh F.upperCell hr k _ (F.partial_high k)
    have hn : F.lowCell ∉ ({F.highCell} : Finset I) := by
      simpa only [Finset.mem_singleton] using F.lowCell_ne_highCell
    rw [show S = insert F.lowCell {F.highCell} from rfl, Finset.sum_insert hn,
      Finset.sum_singleton, add_mul]
    exact add_le_add hlow hhigh
  · intro e _ he
    have hl' : e ≠ F.lowCell := fun h => he (by simp [S, h])
    have hr' : e ≠ F.highCell := fun h => he (by simp [S, h])
    apply integral_eq_zero_of_ae
    filter_upwards [F.partial_off e hl' hr' k] with x hx
    change (D k) x ^ 2 = 0
    rw [hx, Pi.zero_apply, zero_pow (by decide : (2 : ℕ) ≠ 0)]

/-- The unnormalized face-center velocity has a shape-local squared
gradient bound from the two actual fine-cell volumes. -/
theorem velocity_grad_sq_le {h : ℝ} (hh : 0 < h)
    (hl : ∀ k, h ≤ F.lowerCell.width k) (hr : ∀ k, h ≤ F.upperCell.width k) :
    stokesVelocityGradientNorm F.velocity.val ^ 2 ≤
      48 * (volume.real (K F.lowCell) + volume.real (K F.highCell)) / h ^ 2 := by
  rw [← stokesVelocityForm_self_eq_gradientNorm_sq]
  change stokesVelocityForm Ω (PiLp.single 2 F.axis w) (PiLp.single 2 F.axis w) ≤ _
  rw [stokesVelocityForm_single, ite_eq_left rfl, Elliptic.dirichletForm_self_eq_gradNorm_sq,
    gradNorm, PiLp.norm_sq_eq_of_L2]
  simp only [grad_apply]
  have hs := Finset.sum_le_sum fun k (_ : k ∈ (Finset.univ : Finset (Fin 3))) =>
    F.partial_sq_le hh hl hr k
  norm_num [Finset.sum_const] at hs
  refine hs.trans_eq ?_
  ring

private theorem gradient_sq_smul (s : ℝ) (v : StokesVelocity Ω) :
    stokesVelocityGradientNorm (s • v) ^ 2 = s ^ 2 * stokesVelocityGradientNorm v ^ 2 := by
  rw [← stokesVelocityForm_self_eq_gradientNorm_sq, ← stokesVelocityForm_self_eq_gradientNorm_sq,
    map_smul]
  change s * stokesVelocityForm Ω (s • v) v = _
  rw [map_smul]
  change s * (s * stokesVelocityForm Ω v v) = _
  ring

set_option maxHeartbeats 1900000 in
-- Scale the physical support energy by the reciprocal of the actual face flux.
/-- If both incident cells have widths between $h$ and $ρh$, a prescribed
oriented tile flux has squared gradient cost at most $486ρ^3t^2/h^3$. -/
theorem fluxCorrection_grad_sq_le {h ρ : ℝ} (hh : 0 < h) (hρ : 0 < ρ)
    (hl : ∀ k, h ≤ F.lowerCell.width k ∧ F.lowerCell.width k ≤ ρ * h)
    (hr : ∀ k, h ≤ F.upperCell.width k ∧ F.upperCell.width k ≤ ρ * h) (t : ℝ) :
    stokesVelocityGradientNorm (F.fluxCorrection t).val ^ 2 ≤ 486 * ρ ^ 3 * t ^ 2 / h ^ 3 := by
  have hcell {e : I} (C : StokesBrickCartesianCell M e) (hC : ∀ k, C.width k ≤ ρ * h) :
      volume.real (K e) ≤ (ρ * h) ^ 3 := by
    rw [C.volumeReal_eq]
    calc
      _ ≤ ∏ _ : Fin 3, ρ * h :=
        Finset.prod_le_prod₀ (fun k _ => (C.width_pos k).le) (fun k _ => hC k)
      _ = _ := by simp
  have hv := add_le_add (hcell F.lowerCell (fun k => (hl k).2))
    (hcell F.upperCell (fun k => (hr k).2))
  have he : stokesVelocityGradientNorm F.velocity.val ^ 2 ≤ 96 * ρ ^ 3 * h := by
    refine (F.velocity_grad_sq_le hh (fun k => (hl k).1) (fun k => (hr k).1)).trans ?_
    apply (div_le_iff₀ (sq_pos_of_pos hh)).2
    nlinarith only [mul_le_mul_of_nonneg_left hv (by norm_num : (0 : ℝ) ≤ 48)]
  have harea : h ^ 2 ≤ F.area := by
    have hcard : (Finset.univ.erase F.axis).card = 2 := by
      simp [Finset.card_erase_of_mem (Finset.mem_univ F.axis)]
    calc
      _ = ∏ _k ∈ Finset.univ.erase F.axis, h := by rw [Finset.prod_const, hcard]
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => hh.le) (fun k _ => (hl k).1)
  have hflux : (4 / 9 : ℝ) * h ^ 2 ≤ F.fluxMass :=
    mul_le_mul_of_nonneg_left harea (by norm_num)
  have ht : (t / F.fluxMass) ^ 2 ≤ t ^ 2 / ((4 / 9 : ℝ) * h ^ 2) ^ 2 := by
    rw [div_pow]
    exact div_le_div₀ (sq_nonneg t) le_rfl (by positivity)
      ((sq_le_sq₀ (by positivity) F.fluxMass_pos.le).2 hflux)
  change stokesVelocityGradientNorm ((t / F.fluxMass) • F.velocity.val) ^ 2 ≤ _
  rw [gradient_sq_smul]
  refine (mul_le_mul ht he (sq_nonneg _) (by positivity)).trans_eq ?_
  field_simp [hh.ne']
  ring

end StokesBrickTaylorHoodTileInterface
end
end ElmanSilvesterWathen.Chapter03
