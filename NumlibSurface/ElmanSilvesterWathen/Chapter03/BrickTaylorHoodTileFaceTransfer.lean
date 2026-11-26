/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.BrickTaylorHoodTileFaceAssembly
import NumlibSurface.ElmanSilvesterWathen.Chapter03.BrickTaylorHoodTileInfSup
import NumlibSurface.ElmanSilvesterWathen.Chapter03.StokesLipschitzDivergence

/-!
# Coarse divergence lift from physical brick-face residual data

The analytic inputs are a homogeneous interpolant and an oriented residual
assignment with signed moment balance and a weighted bound. A trace-based
construction would assign the integrated normal trace of the interpolation
error on each face. The correction uses actual Q₂ face hats. The continuous
divergence inverse turns the corrected transfer into an enclosed coarse lift.
-/

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 Chapter08 MeasureTheory Set SobolevMultiIndex TopologicalSpace

noncomputable section

local notation "V" => FlowSpace 3

variable {Ω : Opens V} {I A E : Type*} [Finite I] [Fintype A] [Fintype E]
  {M : PoissonBrickMesh Ω I} {T : StokesBrickTaylorHoodTilePartition (A := A) M}

local notation "mΩ" => volume.restrict (Ω : Set V)
local notation "X" => stokesBrickTaylorHoodVelocity M
local notation "U" => stokesZeroBoundaryVelocity Ω

namespace StokesBrickTaylorHoodTileFaceFamily

variable (G : StokesBrickTaylorHoodTileFaceFamily T E)

/-- Data for a continuous-to-nodal transfer. Residual amplitudes are oriented
from the lower tile to the upper tile and scaled as integrated normal fluxes.
The balance uses actual weak tile divergence moments and the bound uses
the three-dimensional physical scale of each selected face. -/
structure NodalTransfer (h : E → ℝ) (C₀ C₁ : ℝ) where
  interpolate : U →ₗ[ℝ] X
  residual : U →ₗ[ℝ] (E → ℝ)
  interpolate_grad_le : ∀ u,
    stokesVelocityGradientNorm (interpolate u).val ≤ C₀ * ‖u‖
  residual_sq_le : ∀ u, (∑ e : E, (residual u e) ^ 2 / (h e) ^ 3) ≤ C₁ ^ 2 * ‖u‖ ^ 2
  balance : ∀ u a, tileMoments T u.val a - tileMoments T (interpolate u).val a =
    ∑ e : E, residual u e * (G.face e).incidence a

/-- The baseline conforming interpolant plus its assembled Q₂ flux correction. -/
def correctedVelocity {h : E → ℝ} {C₀ C₁ : ℝ} (D : G.NodalTransfer h C₀ C₁) (u : U) : X :=
  D.interpolate u + G.correction (D.residual u)

/-- The corrected velocity preserves every actual integrated tile divergence. -/
theorem correctedVelocity_tileMoments {h : E → ℝ} {C₀ C₁ : ℝ}
    (D : G.NodalTransfer h C₀ C₁) (u : U) (a : A) :
    tileMoments T (G.correctedVelocity D u).val a = tileMoments T u.val a := by
  rw [correctedVelocity, Submodule.coe_add, map_add, Pi.add_apply,
    G.correction_tileMoments, ← D.balance]
  ring

private theorem gradient_add_le (u v : StokesVelocity Ω) :
    stokesVelocityGradientNorm (u + v) ≤
      stokesVelocityGradientNorm u + stokesVelocityGradientNorm v := by
  let g (w : StokesVelocity Ω) : PiLp 2 (fun _ : Fin 3 =>
      PiLp 2 (fun _ : Fin 3 => StokesPressure Ω)) := WithLp.toLp 2 fun k => grad (w k)
  have hg (w : StokesVelocity Ω) : ‖g w‖ = stokesVelocityGradientNorm w := by
    rw [PiLp.norm_eq_of_L2]
    rfl
  have hadd : g (u + v) = g u + g v := by
    apply PiLp.ext
    intro k
    exact grad_add (u k) (v k)
  rw [← hg, hadd, ← hg, ← hg]
  exact norm_add_le _ _

/-- The corrected velocity is gradient-bounded by the interpolation bound
and the weighted face residual bound, with no mesh cardinality factor. -/
theorem correctedVelocity_grad_le {h : E → ℝ} {C₀ C₁ ρ : ℝ}
    (D : G.NodalTransfer h C₀ C₁) (hρ : 0 < ρ) (hC₁ : 0 ≤ C₁)
    (hh : ∀ e, 0 < h e)
    (hl : ∀ e k, h e ≤ (G.face e).lowerCell.width k ∧ (G.face e).lowerCell.width k ≤ ρ * h e)
    (hr : ∀ e k, h e ≤ (G.face e).upperCell.width k ∧ (G.face e).upperCell.width k ≤ ρ * h e)
    (u : U) :
    stokesVelocityGradientNorm (G.correctedVelocity D u).val ≤
      (C₀ + Real.sqrt (2916 * ρ ^ 3) * C₁) * ‖u‖ := by
  let C := Real.sqrt (2916 * ρ ^ 3)
  have hc : stokesVelocityGradientNorm (G.correction (D.residual u)).val ≤ C * C₁ * ‖u‖ := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).1
    calc
      _ ≤ 2916 * ρ ^ 3 * ∑ e : E, (D.residual u e) ^ 2 / (h e) ^ 3 :=
        G.correction_grad_sq_le_of_shape hρ h hh hl hr _
      _ ≤ 2916 * ρ ^ 3 * (C₁ ^ 2 * ‖u‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (D.residual_sq_le u) (by positivity)
      _ = (C * C₁ * ‖u‖) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 2916 * ρ ^ 3)]
        ring
  change stokesVelocityGradientNorm ((D.interpolate u).val + (G.correction (D.residual u)).val) ≤ _
  exact (gradient_add_le _ _).trans
    ((add_le_add (D.interpolate_grad_le u) hc).trans_eq (by rw [add_mul]))

private theorem tile_integral_coarseExpansion (c : A → ℝ) (a : A) :
    (∫ x in (T.tile a : Set V), T.coarseExpansion c x) = (T.plate a).volumeReal * c a := by
  rw [integral_congr_ae (T.coarseExpansion_ae c a), setIntegral_const, smul_eq_mul]
  simp [StokesBrickTaylorHoodTilePartition.tile, StokesBrickTaylorHoodPlatePatch.volumeReal,
    Measure.real]

set_option maxHeartbeats 1600000 in
-- The continuous inverse is applied to the actual piecewise constant pressure.
/-- Apply the corrected transfer to the continuous divergence inverse. The
result supplies the coarse lift required by the brick tile inf–sup theorem. -/
theorem exists_coarseLift_of_nodalTransfer [IsFiniteMeasure mΩ]
    {h : E → ℝ} {C₀ C₁ ρ L : ℝ}
    (D : G.NodalTransfer h C₀ C₁) (hρ : 0 < ρ) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (R : stokesMeanZeroPressure Ω →L[ℝ] U) (hR : ‖R‖ ≤ L)
    (hright : Function.RightInverse R (stokesZeroBoundaryDivergence Ω))
    (hh : ∀ e, 0 < h e)
    (hl : ∀ e k, h e ≤ (G.face e).lowerCell.width k ∧ (G.face e).lowerCell.width k ≤ ρ * h e)
    (hr : ∀ e k, h e ≤ (G.face e).upperCell.width k ∧ (G.face e).upperCell.width k ≤ ρ * h e)
    (c : A → ℝ) (hc : (∑ a, (T.plate a).volumeReal * c a) = 0) :
    ∃ w : X, stokesVelocityGradientNorm w.val ≤
      ((C₀ + Real.sqrt (2916 * ρ ^ 3) * C₁) * L) * ‖T.coarseExpansion c‖ ∧
      ∀ a, (∫ x in (T.tile a : Set V), stokesDivergence Ω w.val x) =
        (T.plate a).volumeReal * c a := by
  let q := T.coarseExpansion c
  have hmean : q ∈ stokesMeanZeroPressure Ω := by
    rw [mem_stokesMeanZeroPressure]
    change (∫ x, q x ∂mΩ) = 0
    rw [T.integral_eq_sum ((Lp.memLp q).integrable (by norm_num))]
    exact (Finset.sum_congr rfl fun a _ => tile_integral_coarseExpansion (T := T) c a).trans hc
  let q₀ : stokesMeanZeroPressure Ω := ⟨q, hmean⟩
  let u := R q₀
  have hdiv : stokesDivergence Ω u.val = q := congrArg Subtype.val (hright q₀)
  have hu : ‖u‖ ≤ L * ‖q‖ :=
    (R.le_opNorm q₀).trans (mul_le_mul_of_nonneg_right hR (norm_nonneg q₀))
  refine ⟨G.correctedVelocity D u, ?_, fun a => ?_⟩
  · refine (G.correctedVelocity_grad_le D hρ hC₁ hh hl hr u).trans ?_
    exact (mul_le_mul_of_nonneg_left hu (by positivity)).trans_eq (by rw [mul_assoc])
  · rw [← tileMoments_apply T, G.correctedVelocity_tileMoments D u, tileMoments_apply, hdiv]
    exact tile_integral_coarseExpansion c a

end StokesBrickTaylorHoodTileFaceFamily

set_option maxHeartbeats 1800000 in
-- Apply one continuous right inverse on the fixed domain to every mesh.
/-- On a bounded connected Lipschitz domain, mesh-uniform nodal transfer data
and shape-comparable incident bricks imply a uniform enclosed Q₂–Q₁ inf–sup
bound. The two input bounds concern the actual homogeneous interpolant and
its physical face residuals. -/
theorem stokesBrickTaylorHood_uniformInfSup_of_tileNodalTransfer
    (Ω : Opens V) [IsFiniteMeasure (volume.restrict (Ω : Set V))]
    (hΩ : IsLipschitzDomain (Ω : Set V)) (hb : Bornology.IsBounded (Ω : Set V))
    (hc : IsConnected (Ω : Set V)) {ρ C₀ C₁ : ℝ}
    (hρ : 0 < ρ) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) :
    ∃ β > 0, ∀ {J B F : Type*} [Finite J] [Fintype B] [Fintype F]
      {N : PoissonBrickMesh Ω J} (S : StokesBrickTaylorHoodTilePartition (A := B) N)
      (h : B → ℝ), (∀ a, 0 < h a) →
      (∀ a c k, h a ≤ (S.plate a).cellWidths c k ∧ (S.plate a).cellWidths c k ≤ ρ * h a) →
      ∀ (G : StokesBrickTaylorHoodTileFaceFamily S F) (s : F → ℝ),
        (∀ e, 0 < s e) →
        (∀ e k, s e ≤ (G.face e).lowerCell.width k ∧ (G.face e).lowerCell.width k ≤ ρ * s e) →
        (∀ e k, s e ≤ (G.face e).upperCell.width k ∧ (G.face e).upperCell.width k ≤ ρ * s e) →
        G.NodalTransfer s C₀ C₁ →
        ∀ p : stokesBrickTaylorHoodMeanZero N,
          β * ‖p‖ ≤
            ‖(stokesPressureForm Ω p.val).comp (stokesBrickTaylorHoodVelocity N).subtypeL‖ := by
  obtain ⟨L, hL, R, hR, hright⟩ :=
    exists_stokesDivergenceRightInverse_lipschitzDomain (d := 1) hΩ hb hc
  let D := (C₀ + Real.sqrt (2916 * ρ ^ 3) * C₁) * L
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  obtain ⟨β, hβ, hstable⟩ := stokesBrickTaylorHood_uniformInfSup_of_tileFluxLift Ω hb hρ hD
  refine ⟨β, hβ, ?_⟩
  intro J B F _ _ _ N S h hh hshape G s hs hl hr transfer
  exact hstable S h hh hshape
    (G.exists_coarseLift_of_nodalTransfer transfer hρ hC₀ hC₁ R hR hright hs hl hr)

end
end ElmanSilvesterWathen.Chapter03
