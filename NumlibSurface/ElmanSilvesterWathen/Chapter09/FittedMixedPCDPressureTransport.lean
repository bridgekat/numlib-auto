/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter09.FittedAugmentedStokesJacobi
import NumlibSurface.ElmanSilvesterWathen.Chapter09.FittedMixedPCDCompletion
import NumlibSurface.ElmanSilvesterWathen.Chapter09.PCDOuterEnergyNorms

/-!
# Mass bounds for the completed conservative pressure transport
-/

namespace ElmanSilvesterWathen.Chapter09

open Chapter01 Chapter03 Chapter04 EuclideanSpace Matrix MeasureTheory Module Set
  SobolevMultiIndex TopologicalSpace
open scoped ENNReal InnerProductSpace Matrix MatrixOrder Matrix.Norms.L2Operator

noncomputable section

local notation "V" => FlowSpace 2
local notation "H[" R "]" => SobolevEuclidean 2 1 2 (PoissonRectangle.cell R)
local notation "B[" R "]" => stokesRectangleEnclosureBoundaryData R
local notation "T[" R "]" => stokesRectangleEnclosureTraceFamily R
local notation "μ[" R "]" => volume.restrict (PoissonRectangle.cell R : Set V)

local instance fittedPCDTransportMeasureFinite (R : PoissonRectangle) : IsFiniteMeasure μ[R] :=
  (B[R]).isFiniteMeasure_volume_restrict

variable {R : PoissonRectangle} {I : Type*} [Fintype I]
  {M : PoissonRectangleQ1Mesh R.cell I} {Γ : Set V} (hfit : FittedPCDOutlet M Γ)

attribute [local instance] PoissonRectangleQ1Mesh.vertexFintype

local instance fittedPCDTransportFreeDecidable :
    DecidablePred (fun i : M.Vertex => i.val ∉ closure Γ) := Classical.decPred _

local instance fittedPCDTransportVertexDecEq : DecidableEq M.Vertex := Classical.decEq _

local notation "J" => fittedMixedPCDFreeVertex M Γ
local notation "W" => Lp V ⊤ μ[R]
local notation "φ" => (fittedMixedPCDPressureBasis M Γ hfit)

local macro "enorm" ppSpace A:term:max ppSpace x:term:max : term =>
  `(Real.sqrt ($x ⬝ᵥ ($A *ᵥ $x)))

private theorem auxBasisSum (p : J → ℝ) :
    (∑ i, p i • ((φ) i : H[R])) = ((φ).equivFun.symm p : H[R]) := by
  have h := congrArg Subtype.val ((φ).sum_equivFun ((φ).equivFun.symm p))
  simpa only [Submodule.coe_sum, Submodule.coe_smul, LinearEquiv.apply_symm_apply] using h

private theorem auxMassNorm (p : J → ℝ) :
    enorm (fittedMixedPCDMass hfit) p =
      ‖poissonVolumeValue ((φ).equivFun.symm p : H[R])‖ := by
  change enorm (poissonMassMatrix φ) p = _
  rw [poissonMassMatrix_quadratic, auxBasisSum hfit, Real.sqrt_sq (norm_nonneg _)]

private theorem auxDiffusionEnergy (p : J → ℝ) :
    p ⬝ᵥ (fittedMixedPCDLaplacian hfit *ᵥ p) =
      gradNorm ((φ).equivFun.symm p : H[R]) ^ 2 := by
  change p ⬝ᵥ (poissonStiffness φ *ᵥ p) = _
  rw [poissonStiffness_quadratic, auxBasisSum hfit]

set_option maxHeartbeats 1600000 in
-- Expand the fitted basis pairing into the scalar conservative form.
private theorem conservativeTransport_pairing (ν : ℝ) (w : W) (x y : J → ℝ) :
    y ⬝ᵥ ((fittedMixedPCDOseen hfit ν w - ν • fittedMixedPCDLaplacian hfit) *ᵥ x) =
      -Chapter06.convectionForm R.cell w ((φ).equivFun.symm y : H[R])
        ((φ).equivFun.symm x : H[R]) := by
  rw [sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul,
    fittedMixedPCDOseen_bilinear, pcdPressureConservativeForm_apply]
  have h : y ⬝ᵥ (fittedMixedPCDLaplacian hfit *ᵥ x) =
      Elliptic.dirichletForm R.cell ((φ).equivFun.symm x : H[R])
        ((φ).equivFun.symm y : H[R]) := by
    change y ⬝ᵥ (poissonStiffness φ *ᵥ x) = _
    rw [poissonStiffness_bilinear, auxBasisSum hfit, auxBasisSum hfit]
  rw [h, smul_eq_mul]
  exact sub_sub_cancel_left _ _

set_option maxHeartbeats 3300000 in
-- Use the physical auxiliary pressure as the test in its diffusion solve.
/-- Testing the conservative transport solve with its result controls its
physical mass norm by the outlet Poincaré constant and the wind norm. -/
theorem fittedMixedPCDPressureTransport_freeMassBound {C : ℝ} (hC₀ : 0 ≤ C)
    (hC : ∀ u ∈ pcdPressureTestSpace T[R] Γ, ‖u‖ ≤ C * gradNorm u)
    (ν : ℝ) (w : W) (x : J → ℝ) :
    let A := fittedMixedPCDLaplacian hfit
    let F := fittedMixedPCDOseen hfit ν w
    let Q := fittedMixedPCDMass hfit
    enorm Q (A⁻¹ *ᵥ ((F - ν • A) *ᵥ x)) ≤ C * ‖w‖ * enorm Q x := by
  intro A F Q
  let y := A⁻¹ *ᵥ ((F - ν • A) *ᵥ x)
  let u : H[R] := (φ).equivFun.symm y
  let v : H[R] := (φ).equivFun.symm x
  have hy : A *ᵥ y = (F - ν • A) *ᵥ x :=
    mulVec_nonsing_inv_mulVec (fittedMixedPCDLaplacian_posDef hfit).isUnit _
  have he : gradNorm u ^ 2 = -Chapter06.convectionForm R.cell w u v := by
    rw [← auxDiffusionEnergy hfit y, hy]
    exact conservativeTransport_pairing hfit ν w x y
  have hn : gradNorm u ^ 2 ≤ ‖w‖ * gradNorm u * ‖poissonVolumeValue v‖ := by
    rw [he]
    exact (le_abs_self _).trans (by
      rw [abs_neg]
      exact Chapter06.abs_convectionForm_le R.cell w u v)
  have hgrad : gradNorm u ≤ ‖w‖ * ‖poissonVolumeValue v‖ := by
    rcases (gradNorm_nonneg u).eq_or_lt with hz | hp
    · rw [← hz]
      positivity
    apply le_of_mul_le_mul_right _ hp
    rw [← pow_two]
    exact hn.trans_eq (by ring)
  rw [auxMassNorm hfit, auxMassNorm hfit]
  have hu : u ∈ pcdPressureTestSpace T[R] Γ := ((φ).equivFun.symm y).property.2
  exact ((norm_fnL_apply_le u).trans (hC u hu)).trans
    ((mul_le_mul_of_nonneg_left hgrad hC₀).trans_eq (mul_assoc _ _ _).symm)

private theorem fullMass_eq_taylorHood :
    pcdPressureMass R.cell (poissonQ1MassBasis M) =
      (stokesFittedTaylorHoodFullMatrices M).pressureMass :=
  fittedPCD_pressure_mass_eq_stokes M

private theorem zeroExtend_mass (x : J → ℝ) :
    enorm (pcdPressureMass R.cell (poissonQ1MassBasis M))
      (fittedMixedPCDZeroExtend M Γ x) = enorm (fittedMixedPCDMass hfit) x := by
  let z := fittedMixedPCDZeroExtend M Γ x
  let ψ := stokesFittedTaylorHoodFullPressureBasis M
  let v := stokesFittedTaylorHoodVelocityBasis M
  have h := (stokesMatrixForms_quadratic R.cell v ψ 0 0 z).2
  change z ⬝ᵥ ((stokesFittedTaylorHoodFullMatrices M).pressureMass *ᵥ z) =
    ‖(ψ.equivFun.symm z : StokesPressure R.cell)‖ ^ 2 at h
  rw [fullMass_eq_taylorHood (M := M), h, fittedMixedPCDZeroExtend_volume hfit x,
    Real.sqrt_sq (norm_nonneg _), auxMassNorm hfit]

private theorem restricted_mass (x : M.Vertex → ℝ) :
    enorm (fittedMixedPCDMass hfit) (fun i : J => x i.val) ≤
      3 * enorm (pcdPressureMass R.cell (poissonQ1MassBasis M)) x := by
  let Q := pcdPressureMass R.cell (poissonQ1MassBasis M)
  let z := fittedMixedPCDZeroExtend M Γ (fun i : J => x i.val)
  rw [← zeroExtend_mass hfit]
  have hmass : MassDiagonalBounds (1 / 4) (9 / 4) Q := by
    dsimp only [Q]
    rw [pcdPressureMass_eq_poissonMassMatrix]
    have heq : fittedPCDTransportVertexDecEq (M := M) =
        (fun a b : M.Vertex => Subtype.instDecidableEq a b) := Subsingleton.elim _ _
    exact heq.symm ▸ fittedFullNodalMass_diagonalBounds M
  have hdiag (i : M.Vertex) : 0 ≤ Q i i :=
    (pcdPressureMass_posDef (poissonQ1MassBasis M)).posSemidef.diag_nonneg
  let D := diagonal Q.diag
  have hz : z ⬝ᵥ (D *ᵥ z) ≤ x ⬝ᵥ (D *ᵥ x) := by
    dsimp only [D]
    simp only [dotProduct, mulVec_diagonal]
    apply Finset.sum_le_sum
    intro i _
    by_cases hi : i.val ∉ closure Γ
    · simp only [z, fittedMixedPCDZeroExtend, dite_eq_left hi]
      exact le_rfl
    · simp only [z, fittedMixedPCDZeroExtend, dite_eq_right hi, mul_zero]
      exact (mul_nonneg (hdiag i) (mul_self_nonneg (x i))).trans_eq (by rw [diag_apply]; ring)
  have hq : 0 ≤ x ⬝ᵥ (Q *ᵥ x) := by
    simpa only [star_trivial] using
      (pcdPressureMass_posDef (poissonQ1MassBasis M)).posSemidef.dotProduct_mulVec_nonneg x
  have hqz : 0 ≤ z ⬝ᵥ (Q *ᵥ z) := by
    simpa only [star_trivial] using
      (pcdPressureMass_posDef (poissonQ1MassBasis M)).posSemidef.dotProduct_mulVec_nonneg z
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
  rw [mul_pow, Real.sq_sqrt hq, Real.sq_sqrt hqz]
  calc
    _ ≤ (9 / 4) * (z ⬝ᵥ (D *ᵥ z)) := (hmass z).2
    _ ≤ (9 / 4) * (x ⬝ᵥ (D *ᵥ x)) := mul_le_mul_of_nonneg_left hz (by norm_num)
    _ ≤ _ := by linarith only [(hmass x).1]

/-- The full inverse pressure transport correction is bounded in the
original volume mass norm. The factor three is the stability constant
of clipping the pressure array to its free nodal coordinates. -/
theorem fittedMixedPCDPressureTransport_fullMassBound {C : ℝ} (hC₀ : 0 ≤ C)
    (hC : ∀ u ∈ pcdPressureTestSpace T[R] Γ, ‖u‖ ≤ C * gradNorm u)
    (ν : ℝ) (w : W) (x : M.Vertex → ℝ) :
    let L := fittedMixedPCDComplete M Γ (fittedMixedPCDLaplacian hfit) 1
    let G := fittedMixedPCDComplete M Γ (fittedMixedPCDOseen hfit ν w) ν
    let Q := pcdPressureMass R.cell (poissonQ1MassBasis M)
    enorm Q ((L⁻¹ * (G - ν • L)) *ᵥ x) ≤ (3 * C * ‖w‖) * enorm Q x := by
  intro L G Q
  dsimp only [L, G]
  rw [fittedMixedPCDComplete_transport_mulVec M Γ _ _
    (fittedMixedPCDLaplacian_posDef hfit).isUnit, zeroExtend_mass hfit]
  calc
    _ ≤ C * ‖w‖ * enorm (fittedMixedPCDMass hfit) (fun i : J => x i.val) :=
      fittedMixedPCDPressureTransport_freeMassBound hfit hC₀ hC ν w _
    _ ≤ C * ‖w‖ * (3 * enorm Q x) :=
      mul_le_mul_of_nonneg_left (restricted_mass hfit x) (mul_nonneg hC₀ (norm_nonneg _))
    _ = _ := by ring

/-- The actual full pressure factor applies the inverse factors in the
reversed order required by the completed pressure Oseen assembly. -/
theorem fittedMixedPCDFullPreconditioner_inv_eq {C ν : ℝ} (hν : 0 < ν)
    (hC : ∀ u ∈ pcdPressureTestSpace T[R] Γ, ‖u‖ ≤ C * gradNorm u)
    (w : W) (hw : C * ‖w‖ < ν) :
    let L := fittedMixedPCDComplete M Γ (fittedMixedPCDLaplacian hfit) 1
    let G := fittedMixedPCDComplete M Γ (fittedMixedPCDOseen hfit ν w) ν
    let Q := pcdPressureMass R.cell (poissonQ1MassBasis M)
    (fittedMixedPCDFullPreconditioner hfit ν w)⁻¹ = L⁻¹ * G * Q⁻¹ := by
  intro L G Q
  have hL : IsUnit L := fittedMixedPCDComplete_isUnit M Γ (fittedMixedPCDLaplacian hfit)
    (fittedMixedPCDLaplacian_posDef hfit).isUnit zero_lt_one
  have hG : IsUnit G := fittedMixedPCDComplete_isUnit M Γ (fittedMixedPCDOseen hfit ν w)
    (fittedMixedPCDOseen_isUnit hfit hC w hw) hν
  exact pressureConvectionDiffusionPreconditioner_inv Q G L
    (pcdPressureMass_posDef (poissonQ1MassBasis M)).isUnit hG hL

set_option maxHeartbeats 3600000 in
-- Pull the full inverse factor correction across the two fixed mass square roots.
/-- The actual inverse PCD factor differs from the zero-wind inverse by
at most three pressure Poincaré numbers times wind over viscosity in
the fixed viscous pressure mass coordinates. -/
theorem fittedMixedPCDFullPreconditioner_normalized_inv_sub_one_norm_le {C ν : ℝ}
    (hC₀ : 0 ≤ C) (hν : 0 < ν) (hC : ∀ u ∈ pcdPressureTestSpace T[R] Γ, ‖u‖ ≤ C * gradNorm u)
    (w : W) (hw : C * ‖w‖ < ν) :
    let Q := pcdPressureMass R.cell (poissonQ1MassBasis M)
    let P₀ := ν⁻¹ • Q
    let P := fittedMixedPCDFullPreconditioner hfit ν w
    ‖CFC.sqrt P₀ * P⁻¹ * CFC.sqrt P₀ - 1‖ ≤ (3 * C * ‖w‖) / ν := by
  intro Q P₀ P
  let A := fittedMixedPCDComplete M Γ (fittedMixedPCDLaplacian hfit) 1
  let F := fittedMixedPCDComplete M Γ (fittedMixedPCDOseen hfit ν w) ν
  let S := A⁻¹ * (F - ν • A)
  let R₀ := CFC.sqrt P₀
  have hA : IsUnit A := fittedMixedPCDComplete_isUnit M Γ (fittedMixedPCDLaplacian hfit)
    (fittedMixedPCDLaplacian_posDef hfit).isUnit zero_lt_one
  have hP₀ : P₀.PosDef := (pcdPressureMass_posDef (poissonQ1MassBasis M)).smul (inv_pos.mpr hν)
  have hR : IsUnit R₀ := (pcdOuterSqrt_spec hP₀).1
  have hRd := (isUnit_iff_isUnit_det _).mp hR
  have hscalar : Q = ν • P₀ := by
    change Q = ν • (ν⁻¹ • Q)
    rw [smul_smul, mul_inv_cancel₀ hν.ne', one_smul]
  have hi : (ν • P₀)⁻¹ = ν⁻¹ • P₀⁻¹ :=
    Matrix.inv_smul' P₀ (Units.mk0 ν hν.ne') ((isUnit_iff_isUnit_det _).mp hP₀.isUnit)
  have hR₂ : R₀⁻¹ * R₀⁻¹ = P₀⁻¹ := (pcdOuterInverseSqrt_spec hP₀).2.2.2
  have hQ : Q⁻¹ * R₀ = ν⁻¹ • R₀⁻¹ := by
    rw [hscalar, hi, Matrix.smul_mul, ← hR₂, Matrix.mul_assoc,
      nonsing_inv_mul R₀ hRd, Matrix.mul_one]
  have hp : P⁻¹ = A⁻¹ * F * Q⁻¹ :=
    fittedMixedPCDFullPreconditioner_inv_eq hfit hν hC w hw
  have hsplit : A⁻¹ * F = ν • 1 + S := by
    change A⁻¹ * F = ν • 1 + A⁻¹ * (F - ν • A)
    rw [Matrix.mul_sub, Matrix.mul_smul,
      nonsing_inv_mul A ((isUnit_iff_isUnit_det _).mp hA), add_sub_cancel]
  have ht : R₀ * ((A⁻¹ * F) * R₀⁻¹) = ν • 1 + R₀ * S * R₀⁻¹ := by
    rw [← Matrix.mul_assoc, hsplit, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, mul_nonsing_inv R₀ hRd]
  have hcor : R₀ * P⁻¹ * R₀ - 1 = ν⁻¹ • (R₀ * S * R₀⁻¹) := by
    rw [hp, Matrix.mul_assoc, Matrix.mul_assoc (A⁻¹ * F), hQ, Matrix.mul_smul,
      Matrix.mul_smul, ht, smul_add, smul_smul,
      inv_mul_cancel₀ hν.ne', one_smul, add_sub_cancel_left]
  have hs : ‖R₀ * S * R₀⁻¹‖ ≤ 3 * C * ‖w‖ := by
    apply pcdOuterNormalizedTransport_norm_le hP₀ S (by positivity)
    intro x
    dsimp only [P₀]
    rw [pcdOuterEnergyNorm_smul Q _ (inv_nonneg.mpr hν.le),
      pcdOuterEnergyNorm_smul Q x (inv_nonneg.mpr hν.le)]
    rw [mul_left_comm (3 * C * ‖w‖)]
    exact mul_le_mul_of_nonneg_left
      (fittedMixedPCDPressureTransport_fullMassBound hfit hC₀ hC ν w x) (Real.sqrt_nonneg _)
  change ‖R₀ * P⁻¹ * R₀ - 1‖ ≤ _
  rw [hcor, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hν.le), div_eq_mul_inv, mul_comm _ ν⁻¹]
  exact mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr hν.le)

end
end ElmanSilvesterWathen.Chapter09
