/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Matrix.SpectralNorm
import NumlibSurface.ElmanSilvesterWathen.Chapter09.FittedMixedPCDOseenInexact

/-! # A fixed damped Jacobi application for the full mixed pressure mass -/

namespace ElmanSilvesterWathen.Chapter09

open Chapter01 Chapter03 Chapter04 Matrix MeasureTheory Set
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator InnerProductSpace

noncomputable section

variable {j : Type*} [Fintype j] [DecidableEq j]

local macro "energy" ppSpace A:term:max ppSpace x:term:max : term =>
  `($x ⬝ᵥ ($A *ᵥ $x))

/-- A fixed number of damped Jacobi steps from zero, with the full
consistent mass diagonal and damping $4/5$. -/
def pcdMassJacobiInverse (Q : Matrix j j ℝ) : ℕ → Matrix j j ℝ
  | 0 => 0
  | k + 1 =>
    let X := pcdMassJacobiInverse Q k
    X + ((4 / 5 : ℝ) • (Matrix.diagonal Q.diag)⁻¹) * (1 - Q * X)

private theorem massJacobi_residual_pow (Q : Matrix j j ℝ) (k : ℕ) :
    1 - Q * pcdMassJacobiInverse Q k =
      (1 - Q * ((4 / 5 : ℝ) • (Matrix.diagonal Q.diag)⁻¹)) ^ k := by
  induction k with
  | zero => simp [pcdMassJacobiInverse]
  | succ k ih =>
    rw [pcdMassJacobiInverse, pow_succ', ← ih]
    simp only [Matrix.mul_add, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, sub_sub]

private theorem inverseQuadratic_antitone {A B : Matrix j j ℝ} (hA : A.PosDef) (hB : B.PosDef)
    (hAB : ∀ x : j → ℝ, energy A x ≤ energy B x) (x : j → ℝ) :
    energy B⁻¹ x ≤ energy A⁻¹ x := by
  let u := A⁻¹ *ᵥ x
  let y := B⁻¹ *ᵥ x
  have hu : A *ᵥ u = x := mulVec_nonsing_inv_mulVec hA.isUnit _
  have hy : B *ᵥ y = x := mulVec_nonsing_inv_mulVec hB.isUnit _
  have hcross : u ⬝ᵥ (A *ᵥ y) = x ⬝ᵥ y := by
    rw [← dotProduct_transpose_mulVec A y u, hA.isSymm.eq, hu, dotProduct_comm]
  have h0 := hA.posSemidef.dotProduct_mulVec_nonneg (u - y)
  simp only [star_trivial, mulVec_sub, sub_dotProduct, dotProduct_sub] at h0
  rw [hu, hcross, dotProduct_comm u x, dotProduct_comm y x] at h0
  have h1 := hAB y
  rw [hy, dotProduct_comm y x] at h1
  change x ⬝ᵥ y ≤ x ⬝ᵥ u
  linarith only [h0, h1]

private theorem massDiagonal_inv_comparison {Q : Matrix j j ℝ} (hQ : Q.PosDef)
    (hq : MassDiagonalBounds (1 / 4) (9 / 4) Q) :
    let D := Matrix.diagonal Q.diag
    ∀ x : j → ℝ, (1 / 4 : ℝ) * energy (Q⁻¹) x ≤ energy (D⁻¹) x ∧
      energy (D⁻¹) x ≤ (9 / 4 : ℝ) * energy (Q⁻¹) x := by
  intro D x
  have hD : D.PosDef := Matrix.posDef_diagonal_iff.mpr fun i => hQ.diag_pos
  have hlo (z : j → ℝ) : energy ((1 / 4 : ℝ) • D) z ≤ energy Q z := by
    simpa only [smul_mulVec, dotProduct_smul, smul_eq_mul] using (hq z).1
  have hhi (z : j → ℝ) : energy Q z ≤ energy ((9 / 4 : ℝ) • D) z := by
    simpa only [smul_mulVec, dotProduct_smul, smul_eq_mul] using (hq z).2
  have h1 := inverseQuadratic_antitone (hD.smul (by norm_num)) hQ hlo x
  have h2 := inverseQuadratic_antitone hQ (hD.smul (by norm_num)) hhi x
  have hDi := (isUnit_iff_isUnit_det _).mp hD.isUnit
  have hloi : ((1 / 4 : ℝ) • D)⁻¹ = (4 : ℝ) • D⁻¹ := by
    have h : ((1 / 4 : ℝ) • D)⁻¹ = (1 / 4 : ℝ)⁻¹ • D⁻¹ :=
      Matrix.inv_smul' D (Units.mk0 (1 / 4 : ℝ) (by norm_num)) hDi
    simpa using h
  have hhii : ((9 / 4 : ℝ) • D)⁻¹ = (4 / 9 : ℝ) • D⁻¹ := by
    have h : ((9 / 4 : ℝ) • D)⁻¹ = (9 / 4 : ℝ)⁻¹ • D⁻¹ :=
      Matrix.inv_smul' D (Units.mk0 (9 / 4 : ℝ) (by norm_num)) hDi
    simpa using h
  rw [hloi] at h1
  rw [hhii] at h2
  simp only [smul_mulVec, dotProduct_smul, smul_eq_mul] at h1 h2
  exact ⟨by linarith only [h1], by linarith only [h2]⟩

set_option maxHeartbeats 4000000 in
-- Use the actual pressure residual weights rather than a diagonal pressure norm.
/-- A full mass matrix uniformly comparable to its nodal diagonal has a
fixed Jacobi inverse application with geometric defect in the same
viscous pressure coordinates used by outer PCD. -/
theorem pcdMassJacobiInverse_normalized_residual_le {Q : Matrix j j ℝ}
    (hQ : Q.PosDef) (hq : MassDiagonalBounds (1 / 4) (9 / 4) Q)
    {ν : ℝ} (hν : 0 < ν) (k : ℕ) :
    let S := CFC.sqrt (ν⁻¹ • Q)
    ‖S⁻¹ * Q * pcdMassJacobiInverse Q k * S - 1‖ ≤ (4 / 5 : ℝ) ^ k := by
  intro S
  let D := Matrix.diagonal Q.diag
  let P₀ := ν⁻¹ • Q
  let J := (4 / 5 : ℝ) • D⁻¹
  let E := 1 - ((4 / 5 : ℝ) * ν) • (S * D⁻¹ * S)
  let H := 1 - Q * J
  have hP₀ : P₀.PosDef := hQ.smul (inv_pos.mpr hν)
  obtain ⟨hS, hSt, hS₂⟩ := pcdOuterSqrt_spec hP₀
  have hSd := (isUnit_iff_isUnit_det _).mp hS
  have hSi : S⁻¹ * S⁻¹ = P₀⁻¹ := (pcdOuterInverseSqrt_spec hP₀).2.2.2
  have hQeq : Q = ν • P₀ := by
    change Q = ν • (ν⁻¹ • Q)
    rw [smul_smul, mul_inv_cancel₀ hν.ne', one_smul]
  have hQinv : Q⁻¹ = ν⁻¹ • P₀⁻¹ := by
    rw [hQeq]
    exact Matrix.inv_smul' P₀ (Units.mk0 ν hν.ne') ((isUnit_iff_isUnit_det _).mp hP₀.isUnit)
  have hOne : S * Q⁻¹ * S = ν⁻¹ • (1 : Matrix j j ℝ) := by
    rw [hQinv, ← hSi, Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc S S⁻¹ S⁻¹,
      mul_nonsing_inv S hSd, Matrix.one_mul, nonsing_inv_mul S hSd]
  have hR (L : Matrix j j ℝ) (x : j → ℝ) :
      energy (S * L * S) x = energy L (S *ᵥ x) := by
    rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec]
    have hr := (dotProduct_transpose_mulVec S x (L *ᵥ (S *ᵥ x))).trans (dotProduct_comm _ _)
    rwa [hSt] at hr
  have hre (x : j → ℝ) : energy Q⁻¹ (S *ᵥ x) = ν⁻¹ * (x ⬝ᵥ x) := by
    rw [← hR Q⁻¹, hOne, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]
  have hquad (x : j → ℝ) :
      (-(4 / 5) : ℝ) * (x ⬝ᵥ x) ≤ energy E x ∧
      energy E x ≤ (4 / 5 : ℝ) * (x ⬝ᵥ x) := by
    have hp := massDiagonal_inv_comparison hQ hq (S *ᵥ x)
    rw [hre] at hp
    have hlo := mul_le_mul_of_nonneg_left hp.1 hν.le
    have hhi := mul_le_mul_of_nonneg_left hp.2 hν.le
    have hνi := mul_inv_cancel₀ hν.ne'
    dsimp only [E]
    rw [sub_mulVec, dotProduct_sub, one_mulVec, smul_mulVec, dotProduct_smul, smul_eq_mul, hR]
    constructor <;> nlinarith only [hlo, hhi, congrArg (· * (x ⬝ᵥ x)) hνi]
  have hEp : E.IsHermitian := by
    have hDi : (D⁻¹).IsSymm := (isSymm_diagonal Q.diag).inv
    have hsym : (S * D⁻¹ * S).IsSymm := by
      change (S * D⁻¹ * S)ᵀ = _
      rw [transpose_mul, transpose_mul, hSt, hDi.eq, Matrix.mul_assoc]
    exact isHermitian_one.sub ((isHermitian_iff_isSymm.mpr hsym).smul
      (show IsSelfAdjoint ((4 / 5 : ℝ) * ν) from star_trivial _))
  have hE : ‖E‖ ≤ 4 / 5 := by
    have hb : (toEuclideanLin E).IsSymmetricBoundedBy (-(4 / 5)) (4 / 5) := by
      have ht (z : EuclideanSpace ℝ j) :
          (-(4 / 5) : ℝ) * ‖z‖ ^ 2 ≤ inner ℝ (E.toEuclideanLin z) z ∧
          inner ℝ (E.toEuclideanLin z) z ≤ (4 / 5 : ℝ) * ‖z‖ ^ 2 := by
        obtain ⟨y, rfl⟩ := (WithLp.linearEquiv 2 ℝ (j → ℝ)).symm.surjective z
        let z : EuclideanSpace ℝ j := WithLp.toLp 2 y
        have hn : ‖z‖ ^ 2 = y ⬝ᵥ y := by
          rw [← real_inner_self_eq_norm_sq]
          exact EuclideanSpace.inner_toLp_toLp_real y y
        have hin : inner ℝ (E.toEuclideanLin z) z = y ⬝ᵥ (E *ᵥ y) := by
          dsimp only [z]
          rw [toEuclideanLin_toLp, EuclideanSpace.inner_toLp_toLp_real, dotProduct_comm]
        change -(4 / 5 : ℝ) * ‖z‖ ^ 2 ≤ inner ℝ (E.toEuclideanLin z) z ∧
          inner ℝ (E.toEuclideanLin z) z ≤ (4 / 5 : ℝ) * ‖z‖ ^ 2
        rw [hn, hin]
        exact hquad y
      exact ⟨isSymmetric_toEuclideanLin_iff.mpr hEp, fun z => (ht z).1, fun z => (ht z).2⟩
    rw [← l2_opNorm_toEuclideanCLM]
    exact norm_toEuclideanCLM_le_of_isSymmetricBoundedBy (by norm_num) hb
  have heq : S⁻¹ * H * S = E := by
    have hQS : S⁻¹ * Q = ν • S := by
      rw [hQeq, Matrix.mul_smul, ← hS₂, ← Matrix.mul_assoc, nonsing_inv_mul S hSd, Matrix.one_mul]
    dsimp only [H, E, J]
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, nonsing_inv_mul S hSd,
      ← Matrix.mul_assoc S⁻¹ Q, hQS]
    simp [smul_smul]
  have hp (l : ℕ) : S⁻¹ * H ^ l * S = E ^ l := by
    induction l with
    | zero => rw [pow_zero, pow_zero, Matrix.mul_one, nonsing_inv_mul S hSd]
    | succ l ih =>
      rw [pow_succ', pow_succ', ← ih, ← heq]
      simp only [Matrix.mul_assoc, mul_nonsing_inv_cancel_left S _ hSd]
  have hr : S⁻¹ * (1 - Q * pcdMassJacobiInverse Q k) * S = E ^ k :=
    (congrArg (fun A : Matrix j j ℝ => S⁻¹ * A * S)
      (massJacobi_residual_pow Q k)).trans (hp k)
  have hneg : S⁻¹ * Q * pcdMassJacobiInverse Q k * S - 1 = -(E ^ k) := by
    rw [← hr, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, nonsing_inv_mul S hSd,
      neg_sub, Matrix.mul_assoc S⁻¹ Q]
  rw [hneg, norm_neg]
  clear hr hneg
  induction k with
  | zero =>
    rw [pow_zero, pow_zero]
    exact l2_opNorm_le_one_of_conjTranspose_mul_self_eq_one (by simp)
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (l2_opNorm_mul _ _).trans (mul_le_mul ih hE (norm_nonneg _) (by positivity))

/-- Positive room in the velocity and diffusion budget permits a
mesh-independent fixed number of damped Jacobi mass steps. -/
theorem fittedMixedPCD_massJacobi_steps_admissible {a ev ed : ℝ} (hd : 0 ≤ ed)
    (hroom : (16 + 192 / a) * (2 * ev) + 48 * ed < a / 8) :
    ∃ k : ℕ, let em := (4 / 5 : ℝ) ^ k
      (16 + 192 / a) * (2 * ev) + 16 * (3 * ed + em + (3 * ed) * em) ≤ a / 8 := by
  let L := (16 + 192 / a) * (2 * ev) + 48 * ed
  let C := 16 * (1 + 3 * ed)
  have hC : 0 < C := by dsimp only [C]; positivity
  have hδ : 0 < (a / 8 - L) / C := div_pos (sub_pos.mpr hroom) hC
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (4 / 5 : ℝ) < 1)
  have hh := (lt_div_iff₀ hC).mp hk
  dsimp only [L, C] at hh
  refine ⟨k, ?_⟩
  dsimp only
  nlinarith only [hh]

section Fitted

local notation "V" => FlowSpace 2
local notation "T[" R "]" => stokesRectangleEnclosureTraceFamily R
local notation "μ[" R "]" => volume.restrict (PoissonRectangle.cell R : Set V)

attribute [local instance] PoissonRectangleQ1Mesh.vertexFintype

local instance fittedMassJacobiVertexDecEq {R : PoissonRectangle} {I : Type*}
    (M : PoissonRectangleQ1Mesh R.cell I) : DecidableEq M.Vertex := Classical.decEq _

local instance fittedMassJacobiFreeDecidable {R : PoissonRectangle} {I : Type*}
    (M : PoissonRectangleQ1Mesh R.cell I) (Γ : Set V) :
    DecidablePred (fun i : M.Vertex => i.val ∉ closure Γ) := Classical.decPred _

local instance fittedMassJacobiFiniteMeasure (R : PoissonRectangle) : IsFiniteMeasure μ[R] :=
  (stokesRectangleEnclosureBoundaryData R).isFiniteMeasure_volume_restrict

variable {R : PoissonRectangle} {I : Type*} [Fintype I]
  (M : PoissonRectangleQ1Mesh R.cell I) (Γ : Set V)

local notation "K" => fittedOutletTaylorHoodMatrices M Γᶜ
local notation "Q" => StokesMatrixForms.pressureMass K
local notation "n" => Fin (Module.finrank ℝ (stokesRectangleQ2MixedTestSpace M T[R] Γᶜ))
local notation "J" => fittedMixedPCDFreeVertex M Γ

/-- Each damped Jacobi step on the actual full fitted Taylor–Hood mass
reduces the normalized solve defect by the uniform factor $4/5$. -/
theorem fittedMixedPCD_massJacobi_residual_le {ν : ℝ} (hν : 0 < ν) (k : ℕ) :
    let S := CFC.sqrt (ν⁻¹ • Q)
    ‖S⁻¹ * Q * pcdMassJacobiInverse Q k * S - 1‖ ≤ (4 / 5 : ℝ) ^ k := by
  have hmass : Q = poissonMassMatrix (poissonQ1MassBasis M) :=
    (fittedOutletTaylorHood_pressureMass M Γᶜ).trans
      ((fittedPCD_pressure_mass_eq_stokes M).symm.trans
        (pcdPressureMass_eq_poissonMassMatrix R.cell (poissonQ1MassBasis M)))
  rw [hmass]
  have hdiag : MassDiagonalBounds (1 / 4) (9 / 4) (poissonMassMatrix (poissonQ1MassBasis M)) := by
    have heq : fittedMassJacobiVertexDecEq M =
        (fun a b : M.Vertex => Subtype.instDecidableEq a b) := Subsingleton.elim _ _
    exact heq.symm ▸ fittedFullNodalMass_diagonalBounds M
  exact pcdMassJacobiInverse_normalized_residual_le
    (poissonMassMatrix_posDef (poissonQ1MassBasis M)) hdiag hν k

set_option maxHeartbeats 3800000 in
-- Use the full physical mass in both the fixed Jacobi application and the residual scaling.
/-- The fitted mixed saddle GMRES bound with an explicit fixed number of
damped Jacobi mass steps. Only the momentum and free diffusion defects
still need separate bounds. -/
theorem fittedMixedPCD_inexact_outerGMRES_massJacobi_of_inputs
    (hfit : FittedPCDOutlet M Γ) {ν a δ : ℝ} (hν : 0 < ν) (w : Lp V ⊤ μ[R])
    (X : Matrix n n ℝ) (Xf : Matrix J J ℝ) (k : ℕ) {ev ed : ℝ} :
    let F₀ := ν • (K).velocity
    let F := F₀ + fittedMixedPCDVelocityConvection M Γᶜ w
    let P₀ := ν⁻¹ • Q
    let P := fittedMixedPCDFullPreconditioner hfit ν w
    let U := CFC.sqrt F₀
    let S := CFC.sqrt (fittedMixedPCDMass hfit)
    let em := (4 / 5 : ℝ) ^ k
    PCDOseenOuterInputs F₀ F (K).divergence P₀ P a δ →
    ‖U⁻¹ * (F * X - 1) * U‖ ≤ ev →
    ‖S * (Xf * fittedMixedPCDLaplacian hfit - 1) * S⁻¹‖ ≤ ed →
    (16 + 192 / a) * (2 * ev) + 16 * (3 * ed + em + (3 * ed) * em) ≤ a / 8 →
    PCDInexactOuterGMRESBound (navierStokesSystemMatrix F (K).divergence 0)
      (pcdOuterNumericalRangeScaling F₀ P₀ a)
      (pcdInexactTriangularApply (K).divergence X
        (fittedMixedPCDInexactPressureApply hfit ν w Xf (pcdMassJacobiInverse Q k)))
      (√(1 - a ^ 2 / 4096)) := by
  intro F₀ F P₀ P U S em h hv hd htol
  exact fittedMixedPCD_inexact_outerGMRES_of_inputs hfit hν w X Xf _
    h hv hd (fittedMixedPCD_massJacobi_residual_le M Γ hν k) htol

end Fitted

end
end ElmanSilvesterWathen.Chapter09
