/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter08.Section03
import NumlibSurface.ElmanSilvesterWathen.Chapter08.IdealPressureJump

/-!
# Elman, Silvester and Wathen, Chapter 8: Additive Picard corrections with the physical macroelement pressure jump

This module accompanies Chapter 8 of [elman2014finite]. The unscaled coefficient matrix for the
ideal macroelement jump.
-/

open TopologicalSpace Matrix Module
open scoped Matrix

namespace ElmanSilvesterWathen.Chapter08

open Chapter01 Chapter03

noncomputable section

local notation "V" => FlowSpace 2

variable {Ω : Opens V} {I J : Type*} [Fintype I] [Fintype J]
  {Mesh : PoissonRectangleQ1Mesh Ω I} {R : PoissonRectangleSideRefinement Mesh}
variable (A : StokesRectangleMacroelementPartition (J := J) Mesh R)
variable (E : NavierStokesL4Embedding Ω)
variable {X : Submodule ℝ (StokesVelocity Ω)} {Q : Submodule ℝ (StokesPressure Ω)}
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The unscaled coefficient matrix for the ideal macroelement jump. -/
def idealNavierStokesPressureMatrix (ψ : Basis κ ℝ Q) : Matrix κ κ ℝ :=
  Matrix.of (fun i j => stokesRectangleMacroelementPressureForm A (1 / 4) (ψ j) (ψ i))

omit [Fintype κ] in
private theorem idealNavierStokesPressureMatrix_scaled (ψ : Basis κ ℝ Q) (ν : ℝ) :
    ν⁻¹ • idealNavierStokesPressureMatrix A ψ =
      Matrix.of (fun i j => idealNavierStokesPressurePenalty A ν (ψ j) (ψ i)) := by
  ext i j
  have he : 1 / (4 * ν) = ν⁻¹ * (1 / 4) := by
    rw [div_mul_eq_div_div, div_eq_mul_inv]
    ring
  simp only [idealNavierStokesPressureMatrix, idealNavierStokesPressurePenalty,
    stokesRectangleMacroelementPressureForm, he, Matrix.smul_apply, Matrix.of_apply,
    smul_apply, smul_eq_mul]
  ring

private theorem idealPressureMatrix_action (ψ : Basis κ ℝ Q) (ν : ℝ) (p : κ → ℝ) :
    (ν⁻¹ • idealNavierStokesPressureMatrix A ψ) *ᵥ p =
      fun j => idealNavierStokesPressurePenalty A ν (ψ.equivFun.symm p) (ψ j) := by
  rw [idealNavierStokesPressureMatrix_scaled A ψ ν]
  funext j
  change ∑ k, idealNavierStokesPressurePenalty A ν (ψ k) (ψ j) * p k =
    idealNavierStokesPressurePenalty A ν ((ψ.equivFun.symm p).val) (ψ j)
  rw [ψ.equivFun_symm_apply, Submodule.coe_sum]
  simp only [Submodule.coe_smul, map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- The additive Picard correction from the lifted velocity and old
pressure, with the same ideal pressure jump applied to the pressure increment. -/
def IsIdealStabilizedPicardCorrection (ℓ : StokesVelocity Ω →L[ℝ] ℝ) (ν : ℝ)
    (u : StokesVelocity Ω) (p : Q) (δ : X) (ε : Q) : Prop :=
  (∀ v : X, navierStokesLinearizedVelocityForm Ω E ν u 0 δ v - stokesPressureForm Ω ε v =
    discreteNavierStokesMomentumResidual Ω E ℓ ν u p v) ∧
  ∀ q : Q, stokesPressureForm Ω q δ + idealNavierStokesPressurePenalty A ν ε q =
    -(stokesPressureForm Ω q u + idealNavierStokesPressurePenalty A ν p q)

set_option maxHeartbeats 4200000 in
-- The block and weak equations elaborate the same mixed Sobolev terms at several types.
/-- The physical jump-stabilized additive Picard correction is the block
system (8.50), with the full lifted wind and the old pressure penalty in
the right-hand-side residual. -/
theorem stabilizedOseenResidual_equivalence (φ : Basis ι ℝ X) (ψ : Basis κ ℝ Q)
    (ℓ : StokesVelocity Ω →L[ℝ] ℝ) (ν : ℝ)
    (lift : StokesVelocity Ω) (u δ : ι → ℝ) (p ε : κ → ℝ) :
    let U := lift + (φ.equivFun.symm u : StokesVelocity Ω)
    let B := mixedStokesDivergence Ω φ ψ
    let C := idealNavierStokesPressureMatrix A ψ
    IsIdealStabilizedPicardCorrection A E ℓ ν U (ψ.equivFun.symm p)
      (φ.equivFun.symm δ) (ψ.equivFun.symm ε) ↔
    stabilizedOseenMatrix ν (mixedStokesStiffness Ω φ) (vectorConvectionMatrix Ω E φ U) B C
        *ᵥ Sum.elim δ ε =
      discreteNavierStokesResidual Ω E φ ψ ℓ ν U (ψ.equivFun.symm p) +
        Sum.elim (0 : ι → ℝ) (ν⁻¹ • (C *ᵥ p)) := by
  intro U B C
  let F := navierStokesLinearizedVelocityForm Ω E ν U 0
  let P := idealNavierStokesPressurePenalty A ν
  let d := (φ.equivFun.symm δ : StokesVelocity Ω)
  let e := (ψ.equivFun.symm ε : StokesPressure Ω)
  let q := (ψ.equivFun.symm p : StokesPressure Ω)
  let r := discreteNavierStokesMomentumResidual Ω E ℓ ν U q
  have hF : ν • mixedStokesStiffness Ω φ + vectorConvectionMatrix Ω E φ U =
      Matrix.of fun i j => F (φ j) (φ i) := by
    ext i j
    simp [F, navierStokesLinearizedVelocityForm_apply, mixedStokesStiffness,
      vectorConvectionMatrix]
  have hm : stabilizedOseenMatrix ν (mixedStokesStiffness Ω φ)
      (vectorConvectionMatrix Ω E φ U) B C =
      fromBlocks (Matrix.of fun i j => F (φ j) (φ i)) Bᵀ B 0 +
        fromBlocks 0 0 0 (-(ν⁻¹ • C)) := by
    rw [stabilizedOseenMatrix, hF, fromBlocks_add]
    simp only [add_zero, zero_add]
  rw [hm, add_mulVec, navierStokesLinearization_mulVec Ω φ ψ F δ ε]
  have hε : (ν⁻¹ • C) *ᵥ ε = fun j => P e (ψ j) := idealPressureMatrix_action A ψ ν ε
  have hp : ν⁻¹ • (C *ᵥ p) = fun j => P q (ψ j) := by
    rw [← smul_mulVec]
    exact idealPressureMatrix_action A ψ ν p
  rw [hp]
  simp only [fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, zero_mulVec,
    zero_add, add_zero, neg_mulVec, hε]
  let g := -((stokesPressureForm Ω).flip d) - P e
  let s := (stokesPressureForm Ω).flip U + P q
  let m := F d - stokesPressureForm Ω e
  have hmom (v : X) : m v = r v ↔
      F d v - stokesPressureForm Ω e v = r v := Iff.rfl
  have hpress (v : Q) : g v = s v ↔
      stokesPressureForm Ω v d + P e v = -(stokesPressureForm Ω v U + P q v) := by
    change -stokesPressureForm Ω v d - P e v =
      stokesPressureForm Ω v U + P q v ↔ _
    constructor <;> intro h <;> linarith
  have heq : Sum.elim (fun i => F d (φ i) - stokesPressureForm Ω e (φ i))
      (fun j => -stokesPressureForm Ω (ψ j) d) +
      Sum.elim (0 : ι → ℝ) (-(fun j => P e (ψ j))) =
      Sum.elim (fun i => m (φ i)) (fun j => g (ψ j)) := by
    funext a
    cases a <;> simp [m, g, sub_eq_add_neg]
  have hres : discreteNavierStokesResidual Ω E φ ψ ℓ ν U q +
      Sum.elim (0 : ι → ℝ) (fun j => P q (ψ j)) =
      Sum.elim (fun i => r (φ i)) (fun j => s (ψ j)) := by
    funext a
    cases a <;> simp [discreteNavierStokesResidual, r, s]
  rw [heq, hres, Sum.elim_eq_iff, funext_iff, funext_iff]
  change ((∀ v : X, F d v - stokesPressureForm Ω e v = r v) ∧
    (∀ v : Q, stokesPressureForm Ω v d + P e v = -(stokesPressureForm Ω v U + P q v))) ↔ _
  simp_rw [← hmom, ← hpress]
  constructor
  · exact fun ⟨hv, hq⟩ => ⟨fun i => hv (φ i), fun j => hq (ψ j)⟩
  · rintro ⟨hv, hq⟩
    have hv' : (m.comp X.subtypeL).toLinearMap = (r.comp X.subtypeL).toLinearMap := φ.ext hv
    have hq' : (g.comp Q.subtypeL).toLinearMap = (s.comp Q.subtypeL).toLinearMap := ψ.ext hq
    exact ⟨fun v => DFunLike.congr_fun hv' v, fun q => DFunLike.congr_fun hq' q⟩

end
end ElmanSilvesterWathen.Chapter08
