/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.BrickDiscontinuousAffineCenter
import NumlibSurface.ElmanSilvesterWathen.Chapter03.BrickQ2LocalizedEnergy

/-! # A physical Q₂ center test controlling the discontinuous affine slopes -/

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 Chapter08 EuclideanSpace MeasureTheory Set SobolevMultiIndex TopologicalSpace

noncomputable section

local notation "V" => FlowSpace 3
variable {Ω : Opens V} {I : Type*} [Finite I] (M : PoissonBrickMesh Ω I)
local notation "K[" i "]" => (M.partition.cell i : Set V)
local notation "X" => stokesBrickTaylorHoodVelocity M
local notation "w[" i "]" => (Subtype.val
  (stokesBrickTaylorHoodScalarHat M (stokesBrickQ2CenterNode M i)))

private theorem center_partial_off {i j : I} (h : j ≠ i) (l : Fin 3) :
    (weakDeriv w[i] (MultiIndexLE.single l) : V → ℝ) =ᵐ[volume.restrict K[j]] 0 := by
  have hz := stokesBrickQ2CenterVelocity_divergence_off M h l
  change (stokesDivergence Ω (PiLp.single 2 l w[i]) : V → ℝ) =ᵐ[volume.restrict K[j]] 0 at hz
  rwa [stokesDivergence_single] at hz

private theorem center_energy_le (C : ∀ i, StokesBrickCartesianCell M i) (i : I)
    {h : ℝ} (hh : 0 < h) (hw : ∀ k, h ≤ (C i).width k) :
    gradNorm w[i] ^ 2 ≤ 48 * volume.real K[i] / h ^ 2 := by
  classical
  have he := stokesBrickScalarHat_grad_sq_le M (stokesBrickQ2CenterNode M i) {i} C hh
    (fun j hj => (Finset.mem_singleton.mp hj).symm ▸ hw)
    (fun j hj => by
      obtain rfl := Finset.mem_singleton.mp hj
      exact ⟨fun _ => 1, rfl⟩)
    (fun j hj l => center_partial_off M (fun hji => hj (Finset.mem_singleton.mpr hji)) l)
  simpa only [Finset.sum_singleton] using he

variable [Fintype I]

/-- Physical volume times the squared centered affine slope coefficients. -/
def stokesBrickAffineSlopeEnergy (c : I → Option (Fin 3) → ℝ) : ℝ :=
  ∑ i : I, volume.real K[i] * ∑ a : Fin 3, c i (some a) ^ 2

set_option maxHeartbeats 2300000 in
-- Width times slope gives the physical test amplitude and cancels the normal face area.
/-- The actual assembled center tests attain the volume-weighted slope energy
with a squared gradient cost bounded uniformly under common width bounds. -/
theorem stokesBrickAffineSlope_test (C : ∀ i, StokesBrickCartesianCell M i)
    {h ρ : ℝ} (hh : 0 < h) (hρ : 0 < ρ)
    (hs : ∀ i k, h ≤ (C i).width k ∧ (C i).width k ≤ ρ * h)
    (p : StokesPressure Ω) (c : I → Option (Fin 3) → ℝ)
    (hp : ∀ i, (p : V → ℝ) =ᵐ[volume.restrict K[i]] stokesBrickAffinePressure M i (c i)) :
    ∃ v : X, stokesPressureForm Ω p v.val = stokesBrickAffineSlopeEnergy M c ∧
      stokesVelocityGradientNorm v.val ^ 2 ≤
        (144 * (27 / 16 : ℝ) ^ 2 * ρ ^ 2) * stokesBrickAffineSlopeEnergy M c := by
  classical
  let b (e : I × Fin 3) := -(27 / 16 : ℝ) * (C e.1).width e.2 * c e.1 (some e.2)
  let v (e : I × Fin 3) : X := b e • stokesBrickQ2CenterVelocity M e.1 e.2
  let S (i : I) := (Finset.univ : Finset (Fin 3)).image (Prod.mk i)
  refine ⟨∑ e, v e, ?_, ?_⟩
  · simp only [Submodule.coe_sum, map_sum]
    have hr (i : I) (a : Fin 3) : stokesPressureForm Ω p (v (i, a)).val =
        volume.real K[i] * c i (some a) ^ 2 := by
      change stokesPressureForm Ω p (b (i, a) • (stokesBrickQ2CenterVelocity M i a).val) = _
      have hmul := (stokesPressureForm Ω p).map_smul (b (i, a))
        (stokesBrickQ2CenterVelocity M i a).val
      rw [hmul, smul_eq_mul, stokesBrickQ2CenterVelocity_pressureRow M (C i) a p (c i) (hp i),
        (C i).volumeReal_eq, ← Finset.mul_prod_erase Finset.univ (C i).width (Finset.mem_univ a)]
      unfold b
      ring
    rw [Fintype.sum_prod_type]
    simp only [hr, stokesBrickAffineSlopeEnergy, Finset.mul_sum]
  · have hoff (i : I) (e : I × Fin 3) (he : e ∉ S i) (k l : Fin 3) :
        (stokesBrickVelocityPartial k l (v e).val : V → ℝ) =ᵐ[volume.restrict K[i]] 0 := by
      have hi : i ≠ e.1 := fun hi => he (Finset.mem_image.mpr
        ⟨e.2, Finset.mem_univ _, Prod.ext hi rfl⟩)
      exact stokesBrickScalarComponent_partial_off M w[e.1] (b e) e.2 i l
        (center_partial_off M hi l) k
    have hS (i : I) : (S i).card ≤ 3 := by
      exact Finset.card_image_le.trans_eq (by simp)
    have he (e : I × Fin 3) : stokesVelocityGradientNorm (v e).val ^ 2 ≤
        (48 * (27 / 16 : ℝ) ^ 2 * ρ ^ 2) * (volume.real K[e.1] * c e.1 (some e.2) ^ 2) := by
      have hscale : stokesVelocityGradientNorm (v e).val ^ 2 = b e ^ 2 * gradNorm w[e.1] ^ 2 :=
        stokesBrickScalarComponent_gradient_sq w[e.1] (b e) e.2
      rw [hscale]
      have hv : 0 ≤ volume.real K[e.1] := ENNReal.toReal_nonneg
      have hw := center_energy_le M C e.1 hh (fun k => (hs e.1 k).1)
      have hwidth : ((C e.1).width e.2) ^ 2 ≤ (ρ * h) ^ 2 :=
        (sq_le_sq₀ ((C e.1).width_pos e.2).le (mul_nonneg hρ.le hh.le)).2 (hs e.1 e.2).2
      have hb : b e ^ 2 ≤ (27 / 16 : ℝ) ^ 2 * (ρ * h) ^ 2 * c e.1 (some e.2) ^ 2 := by
        calc
          _ = (27 / 16 : ℝ) ^ 2 * ((C e.1).width e.2) ^ 2 * c e.1 (some e.2) ^ 2 := by
            dsimp [b]
            ring
          _ ≤ _ := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hwidth (by positivity)) (sq_nonneg _)
      refine (mul_le_mul hb hw (sq_nonneg _) (by positivity)).trans_eq ?_
      field_simp [hh.ne']
    simp only [Submodule.coe_sum]
    calc
      _ ≤ 3 * ∑ e, stokesVelocityGradientNorm (v e).val ^ 2 :=
        stokesBrickVelocityFamily_gradient_sq_le M (fun e => (v e).val) S 3 hS hoff
      _ ≤ 3 * ∑ e : I × Fin 3, (48 * (27 / 16 : ℝ) ^ 2 * ρ ^ 2) *
          (volume.real K[e.1] * c e.1 (some e.2) ^ 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e _ => he e) (by norm_num)
      _ = _ := by
        rw [← Finset.mul_sum, Fintype.sum_prod_type]
        simp only [← Finset.mul_sum, stokesBrickAffineSlopeEnergy]
        ring

end
end ElmanSilvesterWathen.Chapter03
