/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter08.SobolevConvectionGreen
import NumlibSurface.ElmanSilvesterWathen.Chapter09.AugmentedVelocityRobustGMRES

/-! # Physical full-Dirichlet augmented velocity solves -/

namespace ElmanSilvesterWathen.Chapter09

open Chapter03 Chapter08 Matrix Module SobolevMultiIndex TopologicalSpace
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator InnerProductSpace

noncomputable section

variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
variable {Ω : Opens (FlowSpace 2)}
variable {U : Submodule ℝ (StokesVelocity Ω)} {Q : Submodule ℝ (StokesPressure Ω)}

/-- The physical augmented Oseen velocity matrix in the supplied
homogeneous velocity basis, with exact gauged pressure mass. -/
def augmentedOseenVelocityMatrix (E : NavierStokesL4Embedding Ω)
    (φ : Basis n ℝ U) (ψ : Basis m ℝ Q) (z : StokesVelocity Ω) (ν γ : ℝ) : Matrix n n ℝ :=
  let F := stokesMatrixForms Ω φ ψ 0
  let N : Matrix n n ℝ := fun i j => navierStokesSkewConvection Ω E z (φ j) (φ i)
  ν • F.velocity + N + γ • (F.divergenceᵀ * F.pressureMass⁻¹ * F.divergence)

set_option maxSynthPendingDepth 7 in
set_option maxHeartbeats 5600000 in
-- Keep the same Sobolev reconstruction in the convection and stiffness forms.
omit [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m] in
/-- A domain constant in the wind continuity estimate works for all conforming
homogeneous planar Galerkin spaces. Any SPD velocity preconditioner with
the stated stiffness equivalence gives a weighted residual contraction for the
physical augmented Oseen solve. Uniform equivalence constants give one rate
for the whole mesh family at fixed viscosity and wind bound. Including the
grad–div term in the preconditioner makes the rate independent of augmentation. -/
theorem physicalAugmentedOseenVelocity_gmres
    (E : NavierStokesL4Embedding Ω) (hΩ : Bornology.IsBounded (Ω : Set (FlowSpace 2))) :
    ∃ α > 0, ∀ {v p : Type*} [Fintype v] [Fintype p] [DecidableEq v] [DecidableEq p]
      {U : Submodule ℝ (StokesVelocity Ω)} {Q : Submodule ℝ (StokesPressure Ω)}
      (φ : Basis v ℝ U) (ψ : Basis p ℝ Q)
      (_hU : ∀ u : U, ∀ i, (u : StokesVelocity Ω) i ∈ SobolevEuclideanZero 2 1 2 Ω)
      (z : StokesVelocity Ω) (_hz : stokesDivergence Ω z = 0)
      {Z : ℝ} (_hZ : 0 ≤ Z) (_hzZ : ‖z‖ ≤ Z)
      {ν γ : ℝ} (_hν : 0 < ν) (_hγ : 0 ≤ γ)
      {P : Matrix v v ℝ} (_hP : P.PosDef) {a b : ℝ} (_ha : 0 < a) (_hab : a ≤ b)
      (_hAP : ∀ x : v → ℝ,
        let A := (stokesMatrixForms Ω φ ψ 0).velocity
        a * (x ⬝ᵥ (P *ᵥ x)) ≤ x ⬝ᵥ (A *ᵥ x) ∧
          x ⬝ᵥ (A *ᵥ x) ≤ b * (x ⬝ᵥ (P *ᵥ x))),
      let k := ‖navierStokesConvection Ω E‖ * Z / α
      let F := stokesMatrixForms Ω φ ψ 0
      let Pγ := ν • P + γ • (F.divergenceᵀ * F.pressureMass⁻¹ * F.divergence)
      let K := augmentedOseenVelocityMatrix E φ ψ z ν γ
      PCDInexactOuterGMRESBound K (CFC.sqrt P)⁻¹ P⁻¹
        (√(1 - ((ν * a) / ((ν + γ + k) * b)) ^ 2)) ∧
      PCDInexactOuterGMRESBound K (CFC.sqrt Pγ)⁻¹ Pγ⁻¹
        (√(1 - (min a 1 / ((1 + k / ν) * max b 1)) ^ 2)) := by
  obtain ⟨α, hα, hcoer⟩ := stokesVelocityForm_coercive_of_zeroTraceComponents hΩ
    (stokesZeroBoundaryVelocity Ω) (fun u => u.property)
  refine ⟨α, hα, ?_⟩
  intro v p _ _ _ _ U Q φ ψ hU z hz Z hZ hzZ ν γ hν hγ P hP a b ha hab hAP k
  let F := stokesMatrixForms Ω φ ψ 0
  let A := F.velocity
  let Qm := F.pressureMass
  let B := F.divergence
  let N : Matrix v v ℝ := fun i j => navierStokesSkewConvection Ω E z (φ j) (φ i)
  have hA : A.PosDef := stokesMatrixForms_velocity_posDef_of_zeroTrace Ω hΩ φ ψ 0 hU
  have hQ : Qm.PosDef := stokesMatrixForms_pressureMass_posDef Ω φ ψ 0
  have hSchur (q : p → ℝ) :
      q ⬝ᵥ ((B * A⁻¹ * Bᵀ) *ᵥ q) ≤ 1 * (q ⬝ᵥ (Qm *ᵥ q)) := by
    rw [one_mul]
    exact stokesMatrixForms_schur_upper_dirichlet Ω φ ψ 0 hU hA q
  obtain ⟨hG, hGA⟩ := augmentedVelocity_gradDiv_bound hA hQ B zero_lt_one hSchur
  have hN : Nᵀ = -N :=
    navierStokesSkewConvection_matrix_transpose Ω E z (fun i => (φ i : StokesVelocity Ω))
  let u (x : v → ℝ) : StokesVelocity Ω := φ.equivFun.symm x
  have hu (x : v → ℝ) : u x = ∑ i, x i • (φ i : StokesVelocity Ω) := by
    change U.subtype (φ.equivFun.symm x) = _
    rw [Basis.equivFun_symm_apply, map_sum]
    simp only [map_smul, Submodule.subtype_apply]
  have hpair (x y : v → ℝ) :
      y ⬝ᵥ (N *ᵥ x) = navierStokesConvection Ω E z (u x) (u y) := by
    let c : SesqForm ℝ (StokesVelocity Ω) := navierStokesSkewConvection Ω E z
    have hx : y ⬝ᵥ (N *ᵥ x) = c (u x) (u y) := by
      rw [hu x, hu y]
      exact c.dotProduct_gramMatrix_mulVec_real (fun i => (φ i : StokesVelocity Ω)) x y
    let u₀ : stokesZeroBoundaryVelocity Ω := ⟨u y, hU (φ.equivFun.symm y)⟩
    exact hx.trans (navierStokesSkewConvection_eq_convection Ω E z (u x) (u y)
      (navierStokesConvection_skew_of_zeroTraceTest E z (u x) u₀ hz))
  have hα' : 0 < √α := Real.sqrt_pos.mpr hα
  have hUenergy (x : v → ℝ) :
      ‖u x‖ ≤ (√α)⁻¹ * √(x ⬝ᵥ (A *ᵥ x)) := by
    have hx := hcoer ⟨u x, hU (φ.equivFun.symm x)⟩
    change α * ‖u x‖ ^ 2 ≤ stokesVelocityForm Ω (u x) (u x) at hx
    rw [← (stokesMatrixForms_quadratic Ω φ ψ 0 x 0).1] at hx
    rw [inv_mul_eq_div, le_div_iff₀ hα']
    apply (Real.le_sqrt (mul_nonneg (norm_nonneg _) hα'.le)
      ((mul_nonneg hα.le (sq_nonneg _)).trans hx)).2
    rw [mul_pow, Real.sq_sqrt hα.le, mul_comm]
    exact hx
  have hk : 0 ≤ k := div_nonneg (mul_nonneg (norm_nonneg _) hZ) hα.le
  have hinv : (√α)⁻¹ * (√α)⁻¹ = α⁻¹ := by
    rw [← mul_inv, ← pow_two, Real.sq_sqrt hα.le]
  have hnorm := (ContinuousLinearMap.le_opNorm (navierStokesConvection Ω E) z).trans
    (mul_le_mul_of_nonneg_left hzZ (norm_nonneg _))
  have hNA (x y : v → ℝ) : |y ⬝ᵥ (N *ᵥ x)| ≤
      k * √(x ⬝ᵥ (A *ᵥ x)) * √(y ⬝ᵥ (A *ᵥ y)) := by
    rw [hpair]
    change ‖navierStokesConvection Ω E z (u x) (u y)‖ ≤ _
    calc
      _ ≤ ‖navierStokesConvection Ω E z‖ * ‖u x‖ * ‖u y‖ :=
        (navierStokesConvection Ω E z).le_opNorm₂ _ _
      _ ≤ (‖navierStokesConvection Ω E‖ * Z) *
          ((√α)⁻¹ * √(x ⬝ᵥ (A *ᵥ x))) * ((√α)⁻¹ * √(y ⬝ᵥ (A *ᵥ y))) := by
        gcongr
        · exact hUenergy x
        · exact hUenergy y
      _ = _ := by
        rw [show ‖navierStokesConvection Ω E‖ * Z *
            ((√α)⁻¹ * √(x ⬝ᵥ (A *ᵥ x))) * ((√α)⁻¹ * √(y ⬝ᵥ (A *ᵥ y))) =
            ‖navierStokesConvection Ω E‖ * Z * ((√α)⁻¹ * (√α)⁻¹) *
              √(x ⬝ᵥ (A *ᵥ x)) * √(y ⬝ᵥ (A *ᵥ y)) by ring, hinv]
        rfl
  constructor
  · simpa only [augmentedOseenVelocityMatrix, F, A, Qm, B, N, mul_one] using
      augmentedVelocity_gmres_of_spectralEquivalence hA hP hG hN ha hab zero_le_one hk hν hγ
        hAP hGA hNA
  · exact augmentedVelocity_gmres_augmentedMetric hA hP hG hN ha hab hk hν hγ hAP hNA

end

end ElmanSilvesterWathen.Chapter09
