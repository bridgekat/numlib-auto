/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter08.GalerkinForms
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter08.IdealPressureJump

/-!
# Elman, Silvester and Wathen, Chapter 8: Stabilized Navier–Stokes equations in normalized variables

Dividing the momentum equation by viscosity and scaling the pressure identifies the stabilized mixed
residual with the physical weak rows. This material accompanies Chapter 8 of [elman2014finite].
-/

open TopologicalSpace MeasureTheory

noncomputable section

namespace ElmanSilvesterWathen.Chapter08

open Chapter01 Chapter03

local notation "V" => FlowSpace 2
variable (Ω : Opens V)
local notation "U" => StokesVelocity Ω
local notation "P" => StokesPressure Ω
local notation "Pair" => StokesDiscretePair Ω
local notation "Dual[" T "]" => T →L[ℝ] ℝ

variable (E : NavierStokesL4Embedding Ω)
variable (X : Submodule ℝ (StokesVelocity Ω)) (Q : Submodule ℝ (StokesPressure Ω))

section StabilizedRows

variable {I J : Type*} [Fintype I] [Fintype J]
  {M : PoissonRectangleQ1Mesh Ω I} {R : PoissonRectangleSideRefinement M}
  (A : StokesRectangleMacroelementPartition (J := J) M R)

/-- Multiplying the pressure by viscosity cancels the viscosity factor
in the ideal continuity penalty. -/
theorem idealNavierStokesPressurePenalty_smul_viscosity {ν : ℝ} (hν : ν ≠ 0) (p q : P) :
    idealNavierStokesPressurePenalty A ν (ν • p) q =
      stokesRectangleMacroelementPressureForm A (1 / 4) p q := by
  simp only [idealNavierStokesPressurePenalty, stokesRectangleMacroelementPressureForm,
    map_smul, smul_apply, smul_eq_mul]
  field_simp [hν]

/-- The pressure penalty lifted to the viscosity-normalized mixed variables. -/
def scaledIdealNavierStokesPressurePenalty : Pair X Q →L[ℝ] Dual[Pair X Q] :=
  let p := (ContinuousLinearMap.snd ℝ U P).comp (stokesMixedPairInclusion Ω X Q)
  (stokesRectangleMacroelementPressureForm A (1 / 4)).bilinearComp p p

/-- The momentum row is the usual discrete Navier–Stokes row. The
continuity row includes the physical ideal jump of Equation (8.57). -/
def IsIdeallyStabilizedNavierStokes
    (ν : ℝ) (lift : U) (ℓ : U →L[ℝ] ℝ) (u : X) (p : Q) : Prop :=
  (∀ v : X, ν * stokesVelocityForm Ω (lift + u) v +
    navierStokesConvection Ω E (lift + u) (lift + u) v - stokesPressureForm Ω p v = ℓ v) ∧
  ∀ q : Q, stokesPressureForm Ω q (lift + u) + idealNavierStokesPressurePenalty A ν p q = 0

set_option maxHeartbeats 8000000 in
-- The stabilized formulation expands continuous mixed forms on different Sobolev subspaces.
/-- The normalized stabilized mixed form is equivalent to the physical
momentum and pressure-jump rows. -/
theorem scaledIdeallyStabilizedNavierStokes_iff (ν : ℝ) (hν : ν ≠ 0)
    (lift : U) (ℓ : U →L[ℝ] ℝ) (z : Pair X Q) :
    (∀ w : Pair X Q, stokesDiscreteMixedForm Ω X Q z w -
      scaledIdealNavierStokesPressurePenalty Ω X Q A z w +
      (scaledMixedLiftForm Ω E X Q ν lift z w + scaledMixedConvection Ω E X Q ν z z w) =
        scaledMixedLoad Ω E X Q ν lift ℓ w) ↔
    IsIdeallyStabilizedNavierStokes Ω E X Q A ν lift ℓ z.fst (ν • z.snd) := by
  let u := lift + (z.fst : U)
  let b := stokesPressureForm Ω
  let a := stokesVelocityForm Ω
  let c := navierStokesConvection Ω E u u
  let J := stokesRectangleMacroelementPressureForm A (1 / 4)
  have hrow (w : Pair X Q) :
      stokesDiscreteMixedForm Ω X Q z w - scaledIdealNavierStokesPressurePenalty Ω X Q A z w +
        (scaledMixedLiftForm Ω E X Q ν lift z w + scaledMixedConvection Ω E X Q ν z z w) =
        scaledMixedLoad Ω E X Q ν lift ℓ w ↔
      a u w.fst - b (w.snd : P) u - b (z.snd : P) w.fst +
        ν⁻¹ * (c w.fst - ℓ w.fst) - J z.snd w.snd = 0 := by
    rw [← sub_eq_zero]
    have hJ : scaledIdealNavierStokesPressurePenalty Ω X Q A z w = J z.snd w.snd := rfl
    rw [hJ]
    rw [show stokesDiscreteMixedForm Ω X Q z w - J z.snd w.snd +
        (scaledMixedLiftForm Ω E X Q ν lift z w + scaledMixedConvection Ω E X Q ν z z w) -
          scaledMixedLoad Ω E X Q ν lift ℓ w =
      (stokesDiscreteMixedForm Ω X Q z w +
        (scaledMixedLiftForm Ω E X Q ν lift z w + scaledMixedConvection Ω E X Q ν z z w) -
          scaledMixedLoad Ω E X Q ν lift ℓ w) - J z.snd w.snd by ring,
      scaledNavierStokesMixed_apply]
  have hmul (v : X) :
      ν * (a u (v : U) - b (z.snd : P) v + ν⁻¹ * (c v - ℓ v)) =
      ν * a u (v : U) + c v - b ((ν • z.snd : Q) : P) v - ℓ v := by
    simp only [Submodule.coe_smul, map_smul, smul_apply, smul_eq_mul,
      mul_add, mul_sub, ← mul_assoc, mul_inv_cancel₀ hν, one_mul]
    ring
  constructor
  · intro h
    constructor
    · intro v
      have hv := (hrow (WithLp.toLp 1 (v, 0))).mp (h _)
      change a u (v : U) - b 0 u - b (z.snd : P) v + ν⁻¹ * (c v - ℓ v) - J z.snd 0 = 0 at hv
      rw [map_zero, zero_apply, sub_zero, map_zero, sub_zero] at hv
      apply sub_eq_zero.mp
      change ν * a u (v : U) + c v - b ((ν • z.snd : Q) : P) v - ℓ v = 0
      rw [← hmul v, hv, mul_zero]
    · intro q
      have hq := (hrow (WithLp.toLp 1 (0, q))).mp (h _)
      change a u 0 - b (q : P) u - b (z.snd : P) 0 + ν⁻¹ * (c 0 - ℓ 0) - J z.snd q = 0 at hq
      simp only [map_zero, sub_zero, mul_zero, add_zero, zero_sub] at hq
      change b (q : P) u + idealNavierStokesPressurePenalty A ν (ν • (z.snd : P)) q = 0
      rw [idealNavierStokesPressurePenalty_smul_viscosity Ω A hν]
      linarith only [hq]
  · rintro ⟨hm, hd⟩ w
    apply (hrow w).mpr
    have hq : b (w.snd : P) u + J z.snd w.snd = 0 := by
      have h := hd w.snd
      change b (w.snd : P) u + idealNavierStokesPressurePenalty A ν
        (ν • (z.snd : P)) w.snd = 0 at h
      rwa [idealNavierStokesPressurePenalty_smul_viscosity Ω A hν] at h
    have hv : a u (w.fst : U) - b (z.snd : P) w.fst + ν⁻¹ * (c w.fst - ℓ w.fst) = 0 :=
      (mul_eq_zero.mp ((hmul w.fst).trans (sub_eq_zero.mpr (hm w.fst)))).resolve_left hν
    linarith only [hq, hv]


end StabilizedRows

end ElmanSilvesterWathen.Chapter08
