/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Variational.QuadraticFold
import NumlibSurface.ElmanSilvesterWathen.Chapter08.GalerkinForms
import NumlibSurface.ElmanSilvesterWathen.Chapter08.Section04

/-! # The physical mixed quadratic equation in viscosity -/

open TopologicalSpace
open scoped ENNReal

noncomputable section

namespace ElmanSilvesterWathen.Chapter08

open Chapter03 NonlinearGalerkin ContinuousLinearMap
open scoped Chapter08

set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

local instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩

variable {d : ℕ} (Ω : Opens (FlowSpace d)) (E : NavierStokesL4Embedding Ω)

variable (X : Submodule ℝ (StokesVelocity Ω)) (Q : Submodule ℝ (StokesPressure Ω))

set_option synthInstance.maxHeartbeats 200000 in
-- Synthesize instances for the mixed Sobolev pair and its dual.
set_option maxHeartbeats 3000000 in
-- Elaborate the nested mixed Sobolev operators.
/-- The viscosity coefficient in the physical mixed equation. -/
def navierStokesPhysicalViscosityForm :
    StokesDiscretePair Ω X Q →L[ℝ] (StokesDiscretePair Ω X Q →L[ℝ] ℝ) :=
  (stokesVelocityForm Ω).bilinearComp
    (stokesMixedPairVelocity Ω X Q) (stokesMixedPairVelocity Ω X Q)

set_option synthInstance.maxHeartbeats 200000 in
-- Synthesize instances for the mixed Sobolev pair and its dual.
set_option maxHeartbeats 3000000 in
-- Elaborate the nested mixed Sobolev operators.
/-- The viscosity-independent pressure and divergence terms. -/
def navierStokesPhysicalCoupling :
    StokesDiscretePair Ω X Q →L[ℝ] (StokesDiscretePair Ω X Q →L[ℝ] ℝ) :=
  stokesDiscreteMixedForm Ω X Q - navierStokesPhysicalViscosityForm Ω X Q

set_option synthInstance.maxHeartbeats 200000 in
-- Synthesize instances for the mixed Sobolev pair and its dual.
set_option maxHeartbeats 3000000 in
-- Elaborate the nested mixed Sobolev operators.
/-- The physical state derivative at viscosity ν and mixed state x. -/
def navierStokesPhysicalStateJacobian (ν : ℝ) (x : StokesDiscretePair Ω X Q) :
    StokesDiscretePair Ω X Q →L[ℝ] (StokesDiscretePair Ω X Q →L[ℝ] ℝ) :=
  foldStateJacobian (navierStokesPhysicalCoupling Ω X Q)
    (navierStokesPhysicalViscosityForm Ω X Q) (scaledMixedConvection Ω E X Q 1) ν x

set_option synthInstance.maxHeartbeats 170000 in
-- Evaluate the nested physical mixed Sobolev duals.
set_option maxHeartbeats 5500000 in
-- The scalar equations use the two ambient Sobolev projections.
/-- Testing the physical mixed quadratic equation gives the enclosed
momentum and continuity equations with the same pressure. -/
theorem navierStokesPhysicalQuadratic_eq_iff (ℓ : StokesVelocity Ω →L[ℝ] ℝ) (ν : ℝ)
    (x : StokesDiscretePair Ω X Q) :
    navierStokesPhysicalCoupling Ω X Q x + ν • navierStokesPhysicalViscosityForm Ω X Q x +
        scaledMixedConvection Ω E X Q 1 x x = ℓ.comp (stokesMixedPairVelocity Ω X Q) ↔
      IsEnclosedNavierStokesSolution Ω E ν ℓ x.fst x.snd := by
  have hrow (w : StokesDiscretePair Ω X Q) :
      (navierStokesPhysicalCoupling Ω X Q x + ν • navierStokesPhysicalViscosityForm Ω X Q x +
        scaledMixedConvection Ω E X Q 1 x x) w =
        ν * stokesVelocityForm Ω x.fst w.fst + navierStokesConvection Ω E x.fst x.fst w.fst -
          stokesPressureForm Ω x.snd w.fst - stokesPressureForm Ω w.snd x.fst := by
    have hb : scaledMixedConvection Ω E X Q 1 x x w =
        navierStokesConvection Ω E x.fst x.fst w.fst := by
      change (1 : ℝ)⁻¹ * navierStokesConvection Ω E x.fst x.fst w.fst = _
      rw [inv_one, one_mul]
    have hd : navierStokesPhysicalViscosityForm Ω X Q x w = stokesVelocityForm Ω x.fst w.fst := rfl
    simp only [navierStokesPhysicalCoupling, add_apply, sub_apply, smul_apply, smul_eq_mul, hb, hd,
      stokesDiscreteMixedForm_apply, stokesMixedForms_apply]
    ring
  constructor
  · intro h
    refine ⟨fun v => ?_, fun q => ?_⟩
    · have ht := DFunLike.congr_fun h (WithLp.toLp 1 (v, (0 : Q)))
      rw [hrow] at ht
      change ν * stokesVelocityForm Ω x.fst v + navierStokesConvection Ω E x.fst x.fst v -
        stokesPressureForm Ω x.snd v - stokesPressureForm Ω 0 x.fst = ℓ v at ht
      simpa only [map_zero, zero_apply, sub_zero] using ht
    · have ht := DFunLike.congr_fun h (WithLp.toLp 1 ((0 : X), q))
      rw [hrow] at ht
      change ν * stokesVelocityForm Ω x.fst 0 + navierStokesConvection Ω E x.fst x.fst 0 -
        stokesPressureForm Ω x.snd 0 - stokesPressureForm Ω q x.fst = ℓ 0 at ht
      simp only [map_zero, mul_zero, add_zero, sub_zero, zero_sub, neg_eq_zero] at ht
      exact ht
  · intro h
    apply ContinuousLinearMap.ext
    intro w
    rw [hrow, h.1 w.fst, h.2 w.snd, sub_zero]
    rfl

end ElmanSilvesterWathen.Chapter08
