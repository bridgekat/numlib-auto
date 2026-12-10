/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.MacroelementStability
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.Section05

/-!
# Elman, Silvester and Wathen, Chapter 3: Gradient error comparison with a discrete Stokes lift

This module accompanies Chapter 3 of [elman2014finite]. The Stokes Galerkin error is bounded in the
velocity gradient and pressure norms by the error of its discrete lift and any discrete pressure
approximant. The exact boundary trace can differ from its nodal interpolant.
-/

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 Chapter08 EuclideanSpace SobolevMultiIndex TopologicalSpace
open scoped InnerProductSpace RealInnerProductSpace

noncomputable section

local notation "V" => FlowSpace 2
local notation "G" => stokesVelocityGradientNorm

private theorem velocityGrad_sub_le {Ω : Opens V} (u v : StokesVelocity Ω) :
    G (u - v) ≤ G u + G v := by
  let g (w : StokesVelocity Ω) :=
    WithLp.toLp 2 (fun i : Fin 2 => grad (w i))
  have hg (w : StokesVelocity Ω) : ‖g w‖ = G w := PiLp.norm_eq_of_L2 (g w)
  rw [← hg, ← hg, ← hg]
  have hs : g (u - v) = g u - g v := by
    apply PiLp.ext
    intro i
    change grad (u i - v i) = grad (u i) - grad (v i)
    apply eq_sub_of_add_eq
    rw [← grad_add, sub_add_cancel]
  rw [hs]
  exact norm_sub_le _ _

private theorem viscosity_grad_bound (Ω : Opens V) (u v : StokesVelocity Ω) :
    |stokesVelocityForm Ω u v| ≤ G u * G v := by
  rw [stokesVelocityForm_apply]
  unfold stokesVelocityGradientNorm
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  exact (Finset.sum_le_sum fun i _ => Elliptic.abs_dirichletForm_le Ω (u i) (v i)).trans
    (Real.sum_mul_le_sqrt_mul_sqrt _ _ _)

private theorem pressure_grad_bound (Ω : Opens V) (p : StokesPressure Ω) (u : StokesVelocity Ω) :
    |stokesPressureForm Ω p u| ≤ 2 * ‖p‖ * G u := by
  have hg : 0 ≤ G u := Real.sqrt_nonneg _
  have hd : ‖stokesDivergence Ω u‖ ≤ 2 * G u := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) hg)).mp
    rw [mul_pow]
    have h := stokesDivergenceEnergyBounds Ω u
    rw [stokesVelocityForm_self_eq_gradientNorm_sq] at h
    nlinarith only [h, sq_nonneg (G u)]
  change |⟪p, stokesDivergence Ω u⟫_ℝ| ≤ _
  refine (abs_real_inner_le_norm _ _).trans ?_
  calc
    _ ≤ ‖p‖ * (2 * G u) := mul_le_mul_of_nonneg_left hd (norm_nonneg _)
    _ = _ := by ring

set_option maxHeartbeats 3500000 in
-- The two divergence pairings carry different test components.
private theorem mixed_gradient_bound (Ω : Opens V) (u : StokesVelocity Ω) (p : StokesPressure Ω)
    {X : Submodule ℝ (StokesVelocity Ω)} {Q : Submodule ℝ (StokesPressure Ω)}
    (z : StokesDiscretePair Ω X Q) :
    ‖stokesMixedForms Ω (u, p) (z.fst, z.snd)‖ ≤ 2 * (G u + ‖p‖) * ‖z‖ := by
  rw [stokesMixedForms_apply, Real.norm_eq_abs, WithLp.prod_norm_eq_of_L1]
  let v : StokesVelocity Ω := z.fst
  let q : StokesPressure Ω := z.snd
  change |stokesVelocityForm Ω u v - stokesPressureForm Ω q u - stokesPressureForm Ω p v| ≤ _
  have hu : 0 ≤ G u := Real.sqrt_nonneg _
  have hv : G v ≤ ‖z.fst‖ := stokesVelocityGradientNorm_le v
  have h1 := (viscosity_grad_bound Ω u v).trans (mul_le_mul_of_nonneg_left hv hu)
  have h2 := pressure_grad_bound Ω q u
  have h3 := (pressure_grad_bound Ω p v).trans (mul_le_mul_of_nonneg_left hv (by positivity))
  refine ((abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)).trans ?_
  refine (add_le_add (add_le_add h1 h2) h3).trans ?_
  change G u * ‖z.fst‖ + 2 * ‖z.snd‖ * G u + 2 * ‖p‖ * ‖z.fst‖ ≤ _
  nlinarith only [mul_nonneg hu (norm_nonneg z.fst),
    mul_nonneg (norm_nonneg p) (norm_nonneg z.snd)]

set_option maxHeartbeats 6000000 in
-- Galerkin orthogonality compares pressure corrections and an affine velocity lift.
/-- The Stokes Galerkin error is bounded in the velocity gradient and
pressure norms by the error of its discrete lift and any discrete pressure
approximant. The exact boundary trace can differ from its nodal interpolant. -/
theorem stokesMixed_liftApproximation_gradNorm (Ω : Opens V)
    {X : Submodule ℝ (StokesVelocity Ω)} {Q : Submodule ℝ (StokesPressure Ω)}
    {γ : ℝ} (hγ : 0 < γ) (hB : stokesBStability Ω X Q γ)
    (ℓ : StokesVelocity Ω →L[ℝ] ℝ) (u lift : StokesVelocity Ω) (p : StokesPressure Ω)
    (hweak : ∀ (v : X) (r : Q), stokesMixedForms Ω (u, p) (v, r) = ℓ v)
    (y : StokesDiscretePair Ω X Q) (hy : mixedStokesGalerkin Ω ℓ lift y.fst y.snd) (q : Q) :
    G (u - (lift + (y.fst : StokesVelocity Ω))) + ‖p - (y.snd : StokesPressure Ω)‖ ≤
      (1 + 2 / γ) * (G (u - lift) + ‖p - (q : StokesPressure Ω)‖) := by
  let A := stokesDiscreteMixedForm Ω X Q
  let d : StokesDiscretePair Ω X Q := WithLp.toLp 1 (y.fst, y.snd - q)
  let e := u - lift
  let r := p - (q : StokesPressure Ω)
  have hrow (z : StokesDiscretePair Ω X Q) :
      A d z = stokesMixedForms Ω (e, r) (z.fst, z.snd) := by
    have hd : ((d.fst : StokesVelocity Ω), (d.snd : StokesPressure Ω)) =
        (lift + (y.fst : StokesVelocity Ω), (y.snd : StokesPressure Ω)) -
          (lift, (q : StokesPressure Ω)) := by
      apply Prod.ext
      · change (y.fst : StokesVelocity Ω) = lift + (y.fst : StokesVelocity Ω) - lift
        abel
      · rfl
    have he : (e, r) = (u, p) - (lift, (q : StokesPressure Ω)) := rfl
    rw [stokesDiscreteMixedForm_apply, hd, he, map_sub, map_sub, sub_apply, sub_apply,
      (mixedStokesGalerkin_iff_mixed Ω ℓ lift y.fst y.snd).mp hy z.fst z.snd,
      hweak z.fst z.snd]
    rfl
  have hdual : ‖A d‖ ≤ 2 * (G e + ‖r‖) :=
    ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg (by norm_num) (add_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))) fun z => by
      rw [hrow z]
      exact mixed_gradient_bound Ω e r z
  have hcorr : ‖d‖ ≤ (2 / γ) * (G e + ‖r‖) := by
    have h := (hB d).trans hdual
    rw [div_mul_eq_mul_div, le_div_iff₀' hγ]
    exact h
  have hv : G (u - (lift + (y.fst : StokesVelocity Ω))) ≤ G e + ‖y.fst‖ := by
    rw [show u - (lift + (y.fst : StokesVelocity Ω)) = e - (y.fst : StokesVelocity Ω) by
      dsimp [e]; abel]
    exact (velocityGrad_sub_le e (y.fst : StokesVelocity Ω)).trans
      (add_le_add le_rfl (stokesVelocityGradientNorm_le _))
  have hp : ‖p - (y.snd : StokesPressure Ω)‖ ≤ ‖r‖ + ‖y.snd - q‖ := by
    rw [show p - (y.snd : StokesPressure Ω) = r - (y.snd - q : Q) by
      change p - (y.snd : StokesPressure Ω) =
        (p - (q : StokesPressure Ω)) - ((y.snd : StokesPressure Ω) - (q : StokesPressure Ω))
      abel]
    exact norm_sub_le _ _
  rw [WithLp.prod_norm_eq_of_L1] at hcorr
  change ‖y.fst‖ + ‖y.snd - q‖ ≤ _ at hcorr
  change _ ≤ (1 + 2 / γ) * (G e + ‖r‖)
  linarith only [hv, hp, hcorr]

end
end ElmanSilvesterWathen.Chapter03
