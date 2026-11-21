/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter09.Section03

/-! # Essential velocity lifts in the stabilized nonlinear residual -/

open Matrix Module TopologicalSpace
open scoped Matrix

namespace ElmanSilvesterWathen.Chapter09

open Chapter03 Chapter08

noncomputable section

variable {d : ℕ} (Ω : Opens (FlowSpace d)) (E : NavierStokesL4Embedding Ω)
variable {X : Submodule ℝ (StokesVelocity Ω)} {Q : Submodule ℝ (StokesPressure Ω)}
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- The coefficient load with the fixed essential velocity lift moved to
the right-hand side of the frozen convection-diffusion and divergence rows. -/
def navierStokesLiftedPicardLoad (φ : Basis ι ℝ X) (ψ : Basis κ ℝ Q)
    (ℓ : StokesVelocity Ω →L[ℝ] ℝ) (ν : ℝ) (lift wind : StokesVelocity Ω) :
    EuclideanSpace ℝ (ι ⊕ κ) :=
  WithLp.toLp 2 (Sum.elim
    (fun i => ℓ (φ i) - ν * stokesVelocityForm Ω lift (φ i) -
      navierStokesConvection Ω E wind lift (φ i))
    (fun j => stokesPressureForm Ω (ψ j) lift))

set_option maxHeartbeats 800000 in
-- Elaborate the compositions of the velocity forms with the Sobolev trial basis.
/-- The residual of (9.61), including the essential lift, is the assembled
residual of (8.44)–(8.45) plus the old pressure contribution from (8.50).
Use the pressure matrix already scaled by the inverse viscosity when
the stabilization is given in the convention of (8.50). -/
theorem discreteNavierStokesNonlinearMap_eq_assembled_residual (φ : Basis ι ℝ X)
    (ψ : Basis κ ℝ Q) (ℓ : StokesVelocity Ω →L[ℝ] ℝ) (ν : ℝ)
    (lift : StokesVelocity Ω) (C : Matrix κ κ ℝ) (a : ι → ℝ) (p : κ → ℝ) :
    let x := WithLp.toLp 2 (Sum.elim a p)
    let U (b : ι → ℝ) := lift + (φ.equivFun.symm b : StokesVelocity Ω)
    let F b := ν • mixedStokesStiffness Ω φ + vectorConvectionMatrix Ω E φ (U b)
    navierStokesLiftedPicardLoad Ω E φ ψ ℓ ν lift (U a) -
      discreteNavierStokesNonlinearMap F (mixedStokesDivergence Ω φ ψ) C x =
      WithLp.toLp 2 (discreteNavierStokesResidual Ω E φ ψ ℓ ν (U a) (ψ.equivFun.symm p) +
        Sum.elim (0 : ι → ℝ) (C *ᵥ p)) := by
  intro x U F
  let v := (φ.equivFun.symm a : StokesVelocity Ω)
  let q := (ψ.equivFun.symm p : StokesPressure Ω)
  let D := ν • stokesVelocityForm Ω + navierStokesConvection Ω E (U a)
  let B := mixedStokesDivergence Ω φ ψ
  have hfree : discreteNavierStokesNonlinearMap F B C x =
      WithLp.toLp 2 (navierStokesSystemMatrix (F a) B C *ᵥ Sum.elim a p) := by
    unfold discreteNavierStokesNonlinearMap
    simp only [x, Matrix.toEuclideanLin_toLp, Sum.elim_inl]
  rw [hfree]
  have hsplit : navierStokesSystemMatrix (F a) B C =
      fromBlocks (Matrix.of fun i j => D (φ j) (φ i)) Bᵀ B 0 +
        fromBlocks 0 0 0 (-C) := by
    rw [fromBlocks_add]
    simp only [navierStokesSystemMatrix, add_zero, zero_add]
    rfl
  rw [hsplit, add_mulVec]
  have hlin : fromBlocks (Matrix.of fun i j => D (φ j) (φ i)) Bᵀ B 0 *ᵥ Sum.elim a p =
      Sum.elim (fun i => D v (φ i) - stokesPressureForm Ω q (φ i))
        (fun j => -stokesPressureForm Ω (ψ j) v) :=
    navierStokesLinearization_mulVec Ω φ ψ D a p
  rw [hlin]
  simp only [navierStokesLiftedPicardLoad, ← WithLp.toLp_sub, (WithLp.toLp_injective 2).eq_iff,
    fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, zero_mulVec, zero_add, add_zero,
    neg_mulVec]
  funext j
  cases j with
  | inl i =>
    change ℓ (φ i) - ν * stokesVelocityForm Ω lift (φ i) -
        navierStokesConvection Ω E (U a) lift (φ i) -
        (D v (φ i) - stokesPressureForm Ω q (φ i) + 0) =
      discreteNavierStokesMomentumResidual Ω E ℓ ν (U a) q (φ i) + 0
    have hA : stokesVelocityForm Ω (U a) (φ i) =
        stokesVelocityForm Ω lift (φ i) + stokesVelocityForm Ω v (φ i) := by
      change stokesVelocityForm Ω (lift + v) (φ i) = _
      rw [map_add, add_apply]
    have hC : navierStokesConvection Ω E (U a) (U a) (φ i) =
        navierStokesConvection Ω E (U a) lift (φ i) +
          navierStokesConvection Ω E (U a) v (φ i) := by
      change navierStokesConvection Ω E (U a) (lift + v) (φ i) = _
      rw [map_add, add_apply]
    simp only [D, discreteNavierStokesMomentumResidual, add_apply, sub_apply, smul_apply,
      smul_eq_mul, add_zero, hA, hC]
    ring
  | inr i =>
    change stokesPressureForm Ω (ψ i) lift -
        (-stokesPressureForm Ω (ψ i) v + -(C *ᵥ p) i) =
      stokesPressureForm Ω (ψ i) (lift + v) + (C *ᵥ p) i
    rw [map_add]
    ring

end
end ElmanSilvesterWathen.Chapter09
