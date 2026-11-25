/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.PoiseuilleOutletStability
import NumlibSurface.ElmanSilvesterWathen.Chapter04.Section02

/-! # The physical full-pressure Schur bound at the Poiseuille outlet -/

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 EuclideanSpace Matrix MeasureTheory Module Set SobolevMultiIndex TopologicalSpace
open scoped Matrix

noncomputable section

local notation "V" => FlowSpace 2

private theorem velocity_energy_le_norm_sq {Ω : Opens V} (u : StokesVelocity Ω) :
    stokesVelocityForm Ω u u ≤ ‖u‖ ^ 2 := by
  rw [stokesVelocityForm_apply, PiLp.norm_sq_eq_of_L2]
  simp only [Elliptic.dirichletForm_self_eq_gradNorm_sq]
  exact Finset.sum_le_sum fun i _ =>
    pow_le_pow_left₀ (gradNorm_nonneg _) (gradNorm_le_norm _) 2

set_option maxHeartbeats 5500000 in
-- The coefficient Gram identities identify the stiffness and pressure norms.
/-- On an assembled planar Stokes pair, coercivity makes the velocity
matrix positive definite. A full-pressure lower bound in the Sobolev
dual norm gives the mass-weighted Schur lower bound with constant squared,
with the planar divergence estimate giving the upper bound of two. -/
theorem stokesMatrixForms_schur_bounds_of_dual_infSup (Ω : Opens V)
    {X : Submodule ℝ (StokesVelocity Ω)} {Q : Submodule ℝ (StokesPressure Ω)}
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    (φ : Basis m ℝ X) (ψ : Basis n ℝ Q) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hcoer : ∀ u : X, α * ‖u‖ ^ 2 ≤ stokesVelocityForm Ω u u)
    (hInf : ∀ p : Q, β * ‖p‖ ≤ ‖(stokesPressureForm Ω (p : StokesPressure Ω)).comp X.subtypeL‖) :
    let M := stokesMatrixForms Ω φ ψ 0
    let S := Chapter04.stokesPressureSchur M.velocity M.divergence 0
    M.velocity.PosDef ∧ M.pressureMass.PosDef ∧ S.PosDef ∧
      ∀ q : n → ℝ, β ^ 2 * (q ⬝ᵥ (M.pressureMass *ᵥ q)) ≤ q ⬝ᵥ (S *ᵥ q) ∧
        q ⬝ᵥ (S *ᵥ q) ≤ 2 * (q ⬝ᵥ (M.pressureMass *ᵥ q)) := by
  let M := stokesMatrixForms Ω φ ψ 0
  let S := stokesPressureSchur M.velocity M.divergence
  have hA : M.velocity.PosDef := by
    refine PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr ?_) ?_
    · ext i j
      exact stokesVelocityForm_symmetric Ω (φ i) (φ j)
    · intro x hx
      change 0 < x ⬝ᵥ (M.velocity *ᵥ x)
      rw [show x ⬝ᵥ (M.velocity *ᵥ x) =
        stokesVelocityForm Ω (φ.equivFun.symm x) (φ.equivFun.symm x) from
        (stokesMatrixForms_quadratic Ω φ ψ 0 x 0).1]
      have h := norm_pos_iff.mpr (show φ.equivFun.symm x ≠ 0 from fun he =>
        hx (φ.equivFun.symm.injective (by simpa using he)))
      exact (mul_pos hα (sq_pos_of_pos h)).trans_le (hcoer _)
  have hQ : M.pressureMass.PosDef := stokesMatrixForms_pressureMass_posDef Ω φ ψ 0
  have hS : S.PosSemidef := stokesPressureSchur_posSemidef hA M.divergence
  have hLower (q : n → ℝ) : β ^ 2 * (q ⬝ᵥ (M.pressureMass *ᵥ q)) ≤ q ⬝ᵥ (S *ᵥ q) := by
    let p := ψ.equivFun.symm q
    let D := (stokesPressureForm Ω (p : StokesPressure Ω)).comp X.subtypeL
    let H := Real.sqrt (q ⬝ᵥ (S *ᵥ q))
    have hD : ‖D‖ ≤ H := by
      apply D.opNorm_le_bound (Real.sqrt_nonneg _)
      intro u
      let x := φ.equivFun u
      have hx : φ.equivFun.symm x = u := φ.equivFun.symm_apply_apply u
      by_cases hu : u = 0
      · simp [hu]
      have hx₀ : x ≠ 0 := fun h => hu (by rw [← hx, h]; simp)
      have hE₀ : 0 < x ⬝ᵥ (M.velocity *ᵥ x) := by simpa using hA.dotProduct_mulVec_pos hx₀
      have hb := (stokesPressureSchur_isGreatest hA M.divergence q).2
        (Set.mem_range_self (f := fun x : m → ℝ =>
          |q ⬝ᵥ (M.divergence *ᵥ x)| / Real.sqrt (x ⬝ᵥ (M.velocity *ᵥ x))) x)
      change |q ⬝ᵥ (M.divergence *ᵥ x)| / Real.sqrt (x ⬝ᵥ (M.velocity *ᵥ x)) ≤ H at hb
      have hb' := (div_le_iff₀ (Real.sqrt_pos.mpr hE₀)).mp hb
      rw [show q ⬝ᵥ (M.divergence *ᵥ x) =
        -stokesPressureForm Ω p (φ.equivFun.symm x) from
        stokesMatrixForms_divergence_pairing Ω φ ψ 0 x q, hx, abs_neg] at hb'
      have huD : ‖D u‖ ≤ H * Real.sqrt (x ⬝ᵥ (M.velocity *ᵥ x)) := by
        simpa only [D, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
          Real.norm_eq_abs] using hb'
      exact huD.trans (mul_le_mul_of_nonneg_left (by
        rw [show x ⬝ᵥ (M.velocity *ᵥ x) =
          stokesVelocityForm Ω (φ.equivFun.symm x) (φ.equivFun.symm x) from
          (stokesMatrixForms_quadratic Ω φ ψ 0 x q).1, hx]
        exact (Real.sqrt_le_sqrt (velocity_energy_le_norm_sq (u : StokesVelocity Ω))).trans_eq
          (Real.sqrt_sq (norm_nonneg (u : StokesVelocity Ω)))) (Real.sqrt_nonneg _))
    have hl : β * ‖p‖ ≤ H := (hInf p).trans hD
    have he : 0 ≤ q ⬝ᵥ (S *ᵥ q) := by simpa using hS.dotProduct_mulVec_nonneg q
    have hh := pow_le_pow_left₀ (mul_nonneg hβ.le (norm_nonneg p)) hl 2
    rw [mul_pow, show H ^ 2 = q ⬝ᵥ (S *ᵥ q) from Real.sq_sqrt he] at hh
    rw [(stokesMatrixForms_quadratic Ω φ ψ 0 0 q).2]
    exact hh
  have hSp : S.PosDef := by
    refine PosDef.of_dotProduct_mulVec_pos hS.1 fun q hq => ?_
    have hp : 0 < q ⬝ᵥ (M.pressureMass *ᵥ q) := by simpa using hQ.dotProduct_mulVec_pos hq
    exact (mul_pos (sq_pos_of_pos hβ) hp).trans_le (hLower q)
  have hS4 : Chapter04.stokesPressureSchur M.velocity M.divergence 0 = S := by
    simp [Chapter04.stokesPressureSchur, S, stokesPressureSchur]
  change M.velocity.PosDef ∧ M.pressureMass.PosDef ∧
    (Chapter04.stokesPressureSchur M.velocity M.divergence 0).PosDef ∧ _
  rw [hS4]
  exact ⟨hA, hQ, hSp, fun q =>
    ⟨hLower q, stokesMatrixForms_schur_upper_planar Ω φ ψ 0 hA q⟩⟩

local notation "D" => squareStokesDomain
local notation "T" => squareStokesTraceFamily
local notation "Γ" => poiseuilleOutletᶜ

set_option maxHeartbeats 4500000 in
-- The matrix bases use the actual fitted mixed velocity space and its pressure carrier.
/-- **Chapter 4** of [elman2014finite]. The Poiseuille mixed Taylor–Hood
matrices have a positive definite pressure Schur block and a
mesh-uniform mass-weighted Rayleigh interval on all pressure coefficients. -/
theorem poiseuilleOutletQ2Q1_uniform_schur {ρ : ℝ} (hρ : 1 ≤ ρ) :
    ∃ β > 0, ∀ {I : Type*} [Fintype I] [Nontrivial I]
      (M : PoissonRectangleQ1Mesh D I) (_R : PoissonRectangleSideRefinement M)
      (_ha : ∀ i, (M.cells i).aspect ≤ ρ)
      {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
      (φ : Basis m ℝ (stokesRectangleQ2MixedTestSpace M T Γ))
      (ψ : Basis n ℝ (stokesRectangleQ1PressureSpace M)),
      let A := stokesMatrixForms D φ ψ 0
      let S := Chapter04.stokesPressureSchur A.velocity A.divergence 0
      A.velocity.PosDef ∧ A.pressureMass.PosDef ∧ S.PosDef ∧
        (∀ q : n → ℝ, β ^ 2 * (q ⬝ᵥ (A.pressureMass *ᵥ q)) ≤ q ⬝ᵥ (S *ᵥ q) ∧
          q ⬝ᵥ (S *ᵥ q) ≤ 2 * (q ⬝ᵥ (A.pressureMass *ᵥ q))) ∧
        ∀ μ ∈ pencilSpectrum S A.pressureMass, μ ∈ Icc (β ^ 2) 2 := by
  obtain ⟨β, hβ, hInf⟩ := poiseuilleOutletQ2Q1_uniform_infSup hρ
  obtain ⟨α, hα, hcoer⟩ := poiseuilleOutlet_velocity_coercive
  refine ⟨β, hβ, ?_⟩
  intro I _ _ M R ha m n _ _ _ _ φ ψ
  obtain ⟨hA, hQ, hS, hb⟩ := stokesMatrixForms_schur_bounds_of_dual_infSup D φ ψ hα hβ
    (fun u => hcoer ⟨u, u.property.2⟩) (hInf M R ha)
  refine ⟨hA, hQ, hS, hb, ?_⟩
  intro μ hμ
  obtain ⟨q, hq, he⟩ := (mem_pencilSpectrum_iff_exists _ _ μ).mp hμ
  have hm := hQ.dotProduct_mulVec_pos hq
  rw [star_trivial] at hm
  have hrow := congrArg (q ⬝ᵥ ·) he
  rw [dotProduct_smul, smul_eq_mul] at hrow
  obtain ⟨hl, hu⟩ := hb q
  rw [hrow] at hl hu
  exact ⟨le_of_mul_le_mul_right hl hm, le_of_mul_le_mul_right hu hm⟩

end
end ElmanSilvesterWathen.Chapter03
