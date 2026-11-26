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

set_option maxHeartbeats 3000000 in
-- Compare the same completed rows before and after the approximate free solve.
/-- The completed diffusion solve defect is the zero extension of the
free solve defect. The outlet diagonal is applied exactly. -/
theorem fittedMixedPCDComplete_diffusionDefect_mulVec (X : Matrix J J ℝ) (x : M.Vertex → ℝ) :
    let A := fittedMixedPCDLaplacian hfit
    let L := fittedMixedPCDComplete M Γ A 1
    let Xc := fittedMixedPCDComplete M Γ X 1
    (Xc * L - 1) *ᵥ x =
      fittedMixedPCDZeroExtend M Γ ((X * A - 1) *ᵥ fun i : J => x i.val) := by
  intro A L Xc
  let r : J → ℝ := fun i => x i.val
  have ha := fittedMixedPCDComplete_mulVec M Γ A 1 x
  have hx := fittedMixedPCDComplete_mulVec M Γ X 1 (L *ᵥ x)
  have hfree : (fun i : J => (L *ᵥ x) i.val) = A *ᵥ r := funext ha.1
  funext i
  change ((Xc * L - 1) *ᵥ x) i =
    fittedMixedPCDZeroExtend M Γ ((X * A - 1) *ᵥ r) i
  rw [sub_mulVec, ← mulVec_mulVec, one_mulVec, Pi.sub_apply]
  by_cases hi : i.val ∉ closure Γ
  · let j : J := ⟨i, hi⟩
    change (Xc *ᵥ (L *ᵥ x)) j.val - x j.val =
      fittedMixedPCDZeroExtend M Γ ((X * A - 1) *ᵥ r) j.val
    rw [hx.1 j, hfree, fittedMixedPCDZeroExtend, dite_eq_left hi, sub_mulVec,
      ← mulVec_mulVec, one_mulVec]
    rfl
  · let j : fittedMixedPCDOutletVertex M Γ := ⟨i, hi⟩
    change (Xc *ᵥ (L *ᵥ x)) j.val - x j.val =
      fittedMixedPCDZeroExtend M Γ ((X * A - 1) *ᵥ r) j.val
    rw [hx.2 j, ha.2 j, one_mul, one_mul, sub_self]
    change 0 = fittedMixedPCDZeroExtend M Γ ((X * A - 1) *ᵥ r) i
    rw [fittedMixedPCDZeroExtend, dite_eq_right hi]

private theorem freeMassNorm_bound_of_normalized {E : Matrix J J ℝ} {e : ℝ}
    (he : ‖CFC.sqrt (fittedMixedPCDMass hfit) * E * (CFC.sqrt (fittedMixedPCDMass hfit))⁻¹‖ ≤ e)
    (p : J → ℝ) :
    enorm (fittedMixedPCDMass hfit) (E *ᵥ p) ≤ e * enorm (fittedMixedPCDMass hfit) p := by
  let Q := fittedMixedPCDMass hfit
  let S := CFC.sqrt Q
  have hQ : Q.PosDef := poissonMassMatrix_posDef φ
  have hS : IsUnit S := (pcdOuterSqrt_spec hQ).1
  let x : EuclideanSpace ℝ J := WithLp.toLp 2 (S *ᵥ p)
  have h := (norm_toEuclideanLin_apply_le (S * E * S⁻¹) x).trans
    (mul_le_mul_of_nonneg_right he (norm_nonneg x))
  dsimp only [x] at h
  rw [toEuclideanLin_toLp, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec,
    nonsing_inv_mulVec_mulVec hS, pcdOuterSqrt_norm_mulVec hQ, pcdOuterSqrt_norm_mulVec hQ] at h
  exact h

set_option maxHeartbeats 3000000 in
-- Transfer the free solve error through the original consistent mass coordinates.
/-- The completed diffusion inverse approximation has weighted full
pressure defect at most three times the free mass-norm defect. -/
theorem fittedMixedPCDComplete_diffusionDefect_norm_le
    (X : Matrix J J ℝ) {ν e : ℝ} (hν : 0 < ν)
    (he : let A := fittedMixedPCDLaplacian hfit
      let U := CFC.sqrt (fittedMixedPCDMass hfit)
      ‖U * (X * A - 1) * U⁻¹‖ ≤ e) :
    let A := fittedMixedPCDComplete M Γ (fittedMixedPCDLaplacian hfit) 1
    let Xc := fittedMixedPCDComplete M Γ X 1
    let Q := pcdPressureMass R.cell (poissonQ1MassBasis M)
    let R₀ := CFC.sqrt (ν⁻¹ • Q)
    ‖R₀ * Xc * A * R₀⁻¹ - 1‖ ≤ 3 * e := by
  intro A Xc Q R₀
  let P₀ := ν⁻¹ • Q
  let E := Xc * A - 1
  let Efree := X * fittedMixedPCDLaplacian hfit - 1
  have he₀ : 0 ≤ e := (norm_nonneg _).trans he
  have hP₀ : P₀.PosDef := (pcdPressureMass_posDef (poissonQ1MassBasis M)).smul (inv_pos.mpr hν)
  have hV : IsUnit R₀ := (pcdOuterSqrt_spec hP₀).1
  have hVd := (isUnit_iff_isUnit_det _).mp hV
  have hbound : ‖R₀ * E * R₀⁻¹‖ ≤ 3 * e := by
    apply pcdOuterNormalizedTransport_norm_le hP₀ E (by positivity)
    intro x
    have h0 : enorm Q (E *ᵥ x) ≤ 3 * e * enorm Q x := by
      change enorm Q ((Xc * A - 1) *ᵥ x) ≤ _
      rw [fittedMixedPCDComplete_diffusionDefect_mulVec hfit X x, zeroExtend_mass hfit]
      calc
        _ ≤ e * enorm (fittedMixedPCDMass hfit) (fun i : J => x i.val) :=
          freeMassNorm_bound_of_normalized hfit (E := Efree) he _
        _ ≤ e * (3 * enorm Q x) :=
          mul_le_mul_of_nonneg_left (restricted_mass hfit x) he₀
        _ = _ := by ring
    rw [pcdOuterEnergyNorm_smul Q _ (inv_nonneg.mpr hν.le),
      pcdOuterEnergyNorm_smul Q x (inv_nonneg.mpr hν.le), mul_left_comm (3 * e)]
    exact mul_le_mul_of_nonneg_left h0 (Real.sqrt_nonneg _)
  change ‖R₀ * (Xc * A - 1) * R₀⁻¹‖ ≤ _ at hbound
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, mul_nonsing_inv R₀ hVd,
    ← Matrix.mul_assoc R₀ Xc A] at hbound
  exact hbound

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

private theorem massNorm_add {i : Type*} [Fintype i]
    {Q : Matrix i i ℝ} (hQ : Q.PosDef) (x y : i → ℝ) :
    enorm Q (x + y) ≤ enorm Q x + enorm Q y := by
  classical
  rw [← pcdOuterSqrt_norm_mulVec hQ (x + y), ← pcdOuterSqrt_norm_mulVec hQ x,
    ← pcdOuterSqrt_norm_mulVec hQ y, mulVec_add, WithLp.toLp_add]
  exact norm_add_le _ _

private theorem massNorm_sub {i : Type*} [Fintype i]
    {Q : Matrix i i ℝ} (hQ : Q.PosDef) (x y : i → ℝ) :
    enorm Q (x - y) ≤ enorm Q x + enorm Q y := by
  classical
  rw [← pcdOuterSqrt_norm_mulVec hQ (x - y), ← pcdOuterSqrt_norm_mulVec hQ x,
    ← pcdOuterSqrt_norm_mulVec hQ y, mulVec_sub, WithLp.toLp_sub]
  exact norm_sub_le _ _

private theorem massNorm_smul {i : Type*} [Fintype i] {Q : Matrix i i ℝ}
    {a : ℝ} (ha : 0 ≤ a) (x : i → ℝ) :
    enorm Q (a • x) = a * enorm Q x := by
  rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    ← mul_assoc, ← pow_two, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha]

set_option maxHeartbeats 2200000 in
-- The diagonal conservative energy uses the advective form with its test argument first.
/-- A nonpositive advective self-pairing on the outlet-zero pressure space
makes the auxiliary Oseen matrix accretive with the full viscous stiffness. -/
theorem fittedMixedPCDOseen_accretive_of_convection_nonpos (ν : ℝ) (w : W)
    (hw : ∀ u ∈ pcdPressureTestSpace T[R] Γ, Chapter06.convectionForm R.cell w u u ≤ 0)
    (p : J → ℝ) :
    ν * (p ⬝ᵥ (fittedMixedPCDLaplacian hfit *ᵥ p)) ≤
      p ⬝ᵥ (fittedMixedPCDOseen hfit ν w *ᵥ p) := by
  let u := (φ).equivFun.symm p
  rw [auxDiffusionEnergy hfit, fittedMixedPCDOseen_bilinear, pcdPressureConservativeForm_apply,
    Elliptic.dirichletForm_self_eq_gradNorm_sq]
  have hn := hw u u.property.2
  linarith only [hn]

set_option maxHeartbeats 2800000 in
-- Use the coercive Oseen equation for the correction, with its conservative test derivative.
/-- The inverse correction from a conservative transport right hand side is
controlled in the physical free pressure mass by viscosity and the outlet
Poincaré constant. -/
private theorem freeCorrection_massBound {C ν : ℝ} (hC₀ : 0 ≤ C) (hν : 0 < ν)
    (hC : ∀ u ∈ pcdPressureTestSpace T[R] Γ, ‖u‖ ≤ C * gradNorm u)
    (w : W)
    (hF : ∀ p : J → ℝ, ν * (p ⬝ᵥ (fittedMixedPCDLaplacian hfit *ᵥ p)) ≤
      p ⬝ᵥ (fittedMixedPCDOseen hfit ν w *ᵥ p)) (y z : J → ℝ)
    (hz : fittedMixedPCDOseen hfit ν w *ᵥ z =
      (fittedMixedPCDOseen hfit ν w - ν • fittedMixedPCDLaplacian hfit) *ᵥ y) :
    enorm (fittedMixedPCDMass hfit) z ≤
      (C * ‖w‖ / ν) * enorm (fittedMixedPCDMass hfit) y := by
  let u : H[R] := (φ).equivFun.symm z
  let v : H[R] := (φ).equivFun.symm y
  have hn : ν * gradNorm u ^ 2 ≤ ‖w‖ * gradNorm u * ‖poissonVolumeValue v‖ := by
    calc
      _ ≤ z ⬝ᵥ (fittedMixedPCDOseen hfit ν w *ᵥ z) := by
        rw [← auxDiffusionEnergy hfit z]
        exact hF z
      _ = -Chapter06.convectionForm R.cell w u v := by
        rw [hz]
        exact conservativeTransport_pairing hfit ν w y z
      _ ≤ _ := (le_abs_self _).trans (by
        rw [abs_neg]
        exact Chapter06.abs_convectionForm_le R.cell w u v)
  have hgrad : gradNorm u ≤ (‖w‖ * ‖poissonVolumeValue v‖) / ν := by
    rcases (gradNorm_nonneg u).eq_or_lt with hz | hp
    · rw [← hz]
      positivity
    apply (le_div_iff₀ hν).mpr
    apply le_of_mul_le_mul_right _ hp
    calc
      _ = ν * gradNorm u ^ 2 := by ring
      _ ≤ ‖w‖ * gradNorm u * ‖poissonVolumeValue v‖ := hn
      _ = _ := by ring
  rw [auxMassNorm hfit, auxMassNorm hfit]
  have hu : u ∈ pcdPressureTestSpace T[R] Γ := ((φ).equivFun.symm z).property.2
  exact ((norm_fnL_apply_le u).trans (hC u hu)).trans
    ((mul_le_mul_of_nonneg_left hgrad hC₀).trans_eq (by ring))

set_option maxHeartbeats 7200000 in
-- Compare both directions in the original pressure mass, including the outlet coordinates.
/-- The completed pressure transport has two-sided physical mass bounds at
any bounded wind satisfying the auxiliary convection energy sign. The
outlet correction vanishes and the full nodal restriction costs at most three. -/
theorem fittedMixedPCDPressureTransport_boundedWind_massBounds {C ν : ℝ}
    (hC₀ : 0 ≤ C) (hν : 0 < ν) (hC : ∀ u ∈ pcdPressureTestSpace T[R] Γ, ‖u‖ ≤ C * gradNorm u)
    (w : W)
    (hw : ∀ u ∈ pcdPressureTestSpace T[R] Γ, Chapter06.convectionForm R.cell w u u ≤ 0) :
    let L := fittedMixedPCDComplete M Γ (fittedMixedPCDLaplacian hfit) 1
    let G := fittedMixedPCDComplete M Γ (fittedMixedPCDOseen hfit ν w) ν
    let Q := pcdPressureMass R.cell (poissonQ1MassBasis M)
    IsUnit L ∧ IsUnit G ∧ ∀ x : M.Vertex → ℝ,
      (ν / (1 + 3 * C * ‖w‖ / ν)) * enorm Q x ≤ enorm Q ((L⁻¹ * G) *ᵥ x) ∧
      enorm Q ((L⁻¹ * G) *ᵥ x) ≤ (ν + 3 * C * ‖w‖) * enorm Q x := by
  intro L G Q
  let A := fittedMixedPCDLaplacian hfit
  let F := fittedMixedPCDOseen hfit ν w
  have hA : A.PosDef := fittedMixedPCDLaplacian_posDef hfit
  have hQ : Q.PosDef := pcdPressureMass_posDef (poissonQ1MassBasis M)
  have hcoer : ∀ p : J → ℝ, ν * (p ⬝ᵥ (A *ᵥ p)) ≤ p ⬝ᵥ (F *ᵥ p) :=
    fittedMixedPCDOseen_accretive_of_convection_nonpos hfit ν w hw
  have hF : IsUnit F := by
    apply isUnit_of_forall_dotProduct_mulVec_pos
    intro p hp
    have hpA : 0 < p ⬝ᵥ (A *ᵥ p) := by simpa only [star_trivial] using hA.dotProduct_mulVec_pos hp
    exact (mul_pos hν hpA).trans_le (hcoer p)
  have hL : IsUnit L := fittedMixedPCDComplete_isUnit M Γ A hA.isUnit zero_lt_one
  have hG : IsUnit G := fittedMixedPCDComplete_isUnit M Γ F hF hν
  refine ⟨hL, hG, fun x => ?_⟩
  let y := (L⁻¹ * G) *ᵥ x
  let z := y - ν • x
  let xf : J → ℝ := fun i => x i.val
  let yf : J → ℝ := fun i => y i.val
  let zf : J → ℝ := fun i => z i.val
  have hy : L *ᵥ y = G *ᵥ x := by
    dsimp only [y]
    rw [← mulVec_mulVec, mulVec_nonsing_inv_mulVec hL]
  have hrows₁ := fittedMixedPCDComplete_mulVec M Γ A 1 y
  have hrows₂ := fittedMixedPCDComplete_mulVec M Γ F ν x
  have hfree : A *ᵥ yf = F *ᵥ xf := by
    funext i
    exact (hrows₁.1 i).symm.trans ((congrFun hy i.val).trans (hrows₂.1 i))
  have hzero : z = fittedMixedPCDZeroExtend M Γ zf := by
    funext i
    by_cases hi : i.val ∉ closure Γ
    · simp only [fittedMixedPCDZeroExtend, dite_eq_left hi, zf]
    let j : fittedMixedPCDOutletVertex M Γ := ⟨i, hi⟩
    have hv : y i = ν * x i := by
      simpa only [one_mul] using
        (hrows₁.2 j).symm.trans ((congrFun hy i).trans (hrows₂.2 j))
    rw [show fittedMixedPCDZeroExtend M Γ zf i = 0 from dite_eq_right hi]
    exact sub_eq_zero.mpr hv
  have hz : F *ᵥ zf = (F - ν • A) *ᵥ yf := by
    change F *ᵥ (yf - ν • xf) = _
    rw [mulVec_sub, mulVec_smul, sub_mulVec, smul_mulVec, hfree]
  have hzlo : enorm Q z ≤ (3 * C * ‖w‖ / ν) * enorm Q y := by
    rw [hzero, zeroExtend_mass hfit]
    calc
      _ ≤ (C * ‖w‖ / ν) * enorm (fittedMixedPCDMass hfit) yf :=
        freeCorrection_massBound hfit hC₀ hν hC w hcoer yf zf hz
      _ ≤ (C * ‖w‖ / ν) * (3 * enorm Q y) :=
        mul_le_mul_of_nonneg_left (restricted_mass hfit y) (by positivity)
      _ = _ := by ring
  constructor
  · change _ ≤ enorm Q y
    have hx : ν • x = y - z := by dsimp only [z]; abel
    have hh : ν * enorm Q x ≤ (1 + 3 * C * ‖w‖ / ν) * enorm Q y := by
      calc
        _ = enorm Q (ν • x) := (massNorm_smul hν.le x).symm
        _ = enorm Q (y - z) := by rw [hx]
        _ ≤ enorm Q y + enorm Q z := massNorm_sub hQ y z
        _ ≤ enorm Q y + (3 * C * ‖w‖ / ν) * enorm Q y := add_le_add le_rfl hzlo
        _ = _ := by ring
    rw [div_mul_eq_mul_div]
    exact (div_le_iff₀ (by positivity)).mpr (hh.trans_eq (mul_comm _ _))
  · change enorm Q y ≤ _
    have hdiff : (L⁻¹ * (G - ν • L)) *ᵥ x = z := by
      rw [Matrix.mul_sub, Matrix.mul_smul,
        nonsing_inv_mul L ((isUnit_iff_isUnit_det _).mp hL), sub_mulVec, smul_mulVec, one_mulVec]
    have hzhi : enorm Q z ≤ (3 * C * ‖w‖) * enorm Q x := by
      rw [← hdiff]
      exact fittedMixedPCDPressureTransport_fullMassBound hfit hC₀ hC ν w x
    have hy' : y = ν • x + z := by dsimp only [z]; abel
    calc
      enorm Q y = enorm Q (ν • x + z) := congrArg (fun v => enorm Q v) hy'
      _ ≤ enorm Q (ν • x) + enorm Q z := massNorm_add hQ _ _
      _ ≤ ν * enorm Q x + (3 * C * ‖w‖) * enorm Q x := by
        rw [massNorm_smul hν.le]
        exact add_le_add le_rfl hzhi
      _ = _ := by ring

end
end ElmanSilvesterWathen.Chapter09
