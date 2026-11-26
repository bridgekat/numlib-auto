/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter09.FittedOutletTaylorHoodSchur
import NumlibSurface.ElmanSilvesterWathen.Chapter09.PCDOuterScaling
import NumlibSurface.ElmanSilvesterWathen.Chapter09.PCDOuterKrylov

/-!
# The outer completed mixed PCD convergence estimate at zero wind

The two physical trace fits are used on opposite parts of the
boundary. The exact Taylor–Hood mixed Stokes operator uses every
pressure vertex. The completed auxiliary pressure factor equals the
original pressure mass divided by viscosity at zero wind.

The full saddle estimate is for GMRES in the scaled residual
coordinates. The scaling is the inverse square root of the block
diagonal viscous stiffness and completed pressure factor. The
outer pressure-only bound is for the associated symmetric normalized
Schur block.
-/

namespace ElmanSilvesterWathen.Chapter09

open Chapter01 Chapter03 Chapter04 EuclideanSpace Krylov Matrix MeasureTheory Module Set
  TopologicalSpace
open scoped ENNReal Matrix

noncomputable section

local notation "V" => FlowSpace 2
local notation "T[" R "]" => stokesRectangleEnclosureTraceFamily R
local notation "μ[" R "]" => volume.restrict (PoissonRectangle.cell R : Set V)

attribute [local instance] PoissonRectangleQ1Mesh.vertexFintype

local instance outerStokesVertexDecidableEq {R : PoissonRectangle} {I : Type*}
    (M : PoissonRectangleQ1Mesh R.cell I) : DecidableEq M.Vertex := Classical.decEq _

section Coefficients

variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]

private theorem scaledRightResidual
    {l : Type*} [Fintype l] [DecidableEq l] {K M W : Matrix l l ℝ}
    (hM : IsUnit M) (hW : IsUnit W) (b x : EuclideanSpace ℝ l) :
    let L := (W * (K * M⁻¹) * W⁻¹).toEuclideanLin
    W.toEuclideanLin b - L ((W * M).toEuclideanLin x) =
      W.toEuclideanLin (b - K.toEuclideanLin x) := by
  intro L
  have hMd := (isUnit_iff_isUnit_det _).mp hM
  have hWd := (isUnit_iff_isUnit_det _).mp hW
  have he : W * (K * M⁻¹) * W⁻¹ * (W * M) = W * K := by
    simp only [Matrix.mul_assoc, nonsing_inv_mul_cancel_left W M hWd,
      nonsing_inv_mul M hMd, Matrix.mul_one]
  rw [map_sub]
  change W.toEuclideanLin b -
      (W * (K * M⁻¹) * W⁻¹).toEuclideanLin ((W * M).toEuclideanLin x) =
    W.toEuclideanLin b - W.toEuclideanLin (K.toEuclideanLin x)
  rw [← toEuclideanLin_mul_apply, he, toEuclideanLin_mul_apply]

/-- Mesh-relative outer convergence in the Schur and full saddle residual
norms associated with the viscous block and the completed pressure factor. -/
def PCDStokesOuterGMRESBound (F : Matrix n n ℝ) (B : Matrix m n ℝ) (P : Matrix m m ℝ)
    (a : ℝ) : Prop :=
  let K := navierStokesSystemMatrix F B 0
  let M := navierStokesBlockTriangular F B P
  let W := pcdOuterResidualScaling F P
  let D := Chapter03.stokesWhitenedDivergence F B P
  let L := (W * (K * M⁻¹) * W⁻¹).toEuclideanLin
  let θ := Real.sqrt (1 - a / 2)
  IsUnit K ∧ IsUnit M ∧ IsUnit W ∧ θ < 1 ∧
    (∀ b x₀ x j, IsMinResidualIterate (D * Dᵀ).toEuclideanLin b x₀ j x →
      ‖b - (D * Dᵀ).toEuclideanLin x‖ ≤ θ ^ j * ‖b - (D * Dᵀ).toEuclideanLin x₀‖) ∧
    ∀ b x₀ x j, IsMinResidualIterate L (W.toEuclideanLin b)
      ((W * M).toEuclideanLin x₀) (j + 1) ((W * M).toEuclideanLin x) →
      ‖W.toEuclideanLin (b - K.toEuclideanLin x)‖ ≤ (Real.sqrt 2 + 3) * θ ^ j *
        ‖W.toEuclideanLin (b - K.toEuclideanLin x₀)‖

set_option maxHeartbeats 4600000 in
-- Relate the exact right coordinates to the original velocity and pressure residual.
private theorem pcdStokesOuterGMRESBound_of_rayleigh {F : Matrix n n ℝ} {P : Matrix m m ℝ}
    (hF : F.PosDef) (hP : P.PosDef) (B : Matrix m n ℝ) {a : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1)
    (hB : ∀ p : m → ℝ,
      a * (p ⬝ᵥ (P *ᵥ p)) ≤ p ⬝ᵥ (Chapter03.stokesPressureSchur F B *ᵥ p) ∧
      p ⬝ᵥ (Chapter03.stokesPressureSchur F B *ᵥ p) ≤ 2 * (p ⬝ᵥ (P *ᵥ p))) :
    PCDStokesOuterGMRESBound F B P a := by
  unfold PCDStokesOuterGMRESBound
  let K := navierStokesSystemMatrix F B 0
  let M := navierStokesBlockTriangular F B P
  let W := pcdOuterResidualScaling F P
  let D := Chapter03.stokesWhitenedDivergence F B P
  let L := (W * (K * M⁻¹) * W⁻¹).toEuclideanLin
  let θ := Real.sqrt (1 - a / 2)
  change IsUnit K ∧ IsUnit M ∧ IsUnit W ∧ θ < 1 ∧ _ ∧ _
  have hS : (Chapter03.stokesPressureSchur F B).PosDef := by
    refine PosDef.of_dotProduct_mulVec_pos (Chapter03.stokesPressureSchur_posSemidef hF B).1 ?_
    intro p hp
    have hh : 0 < p ⬝ᵥ (P *ᵥ p) := by simpa only [star_trivial] using hP.dotProduct_mulVec_pos hp
    simpa only [star_trivial] using (mul_pos ha hh).trans_le (hB p).1
  have hK : IsUnit K :=
    (navierStokesSchurComplement_isUnit_iff (B := B) (C := 0) hF.isUnit).mp
      (by simpa only [navierStokesSchurComplement, add_zero, Chapter03.stokesPressureSchur]
        using hS.isUnit)
  have hM : IsUnit M := isUnit_fromBlocks_zero₂₁.mpr ⟨hF.isUnit, hP.isUnit.neg⟩
  have hW : IsUnit W := pcdOuterResidualScaling_isUnit hF hP
  have hθ : θ < 1 := by
    change Real.sqrt (1 - a / 2) < 1
    exact (Real.sqrt_lt' zero_lt_one).mpr (by nlinarith only [ha])
  have hGram := pcdOuter_normalizedSchurBounds hF hP B hB
  have hscale : L = (fromBlocks 1 0 D (D * Dᵀ)).toEuclideanLin :=
    congrArg toEuclideanLin (pcdOuter_rightTriangular_scaled hF hP B)
  refine ⟨hK, hM, hW, hθ, ?_, ?_⟩
  · intro b x₀ x j hx
    exact pcdOuter_scaledSchur_gmres D ha₁ hGram hx
  · intro b x₀ x j hx
    change IsMinResidualIterate L (W.toEuclideanLin b)
      ((W * M).toEuclideanLin x₀) (j + 1) ((W * M).toEuclideanLin x) at hx
    have hx' := hscale ▸ hx
    have hr := pcdOuter_scaledTriangular_gmres D ha.le ha₁ hGram hx'
    rw [← hscale, scaledRightResidual hM hW b x, scaledRightResidual hM hW b x₀] at hr
    exact hr

set_option maxHeartbeats 3100000 in
-- Scale the physical Schur and the pressure mass by the same viscosity factor.
/-- At zero wind, equal viscosity scaling of the pressure mass and Schur
block transports the physical Rayleigh bounds to the outer solver. -/
theorem pcdStokesOuterGMRESBound_of_mass_scaled (A : Matrix n n ℝ) (B : Matrix m n ℝ)
    (Q P : Matrix m m ℝ) (hA : A.PosDef) (hQ : Q.PosDef) {ν a : ℝ}
    (hν : 0 < ν) (hP : P = ν⁻¹ • Q) (ha : 0 < a) (ha₁ : a ≤ 1)
    (hB : ∀ p : m → ℝ,
      a * (p ⬝ᵥ (Q *ᵥ p)) ≤ p ⬝ᵥ (Chapter03.stokesPressureSchur A B *ᵥ p) ∧
      p ⬝ᵥ (Chapter03.stokesPressureSchur A B *ᵥ p) ≤ 2 * (p ⬝ᵥ (Q *ᵥ p))) :
    PCDStokesOuterGMRESBound (ν • A) B P a := by
  have hνi : 0 < ν⁻¹ := inv_pos.mpr hν
  apply pcdStokesOuterGMRESBound_of_rayleigh (hA.smul hν) (hP.symm ▸ hQ.smul hνi) B ha ha₁
  have hFinv : (ν • A)⁻¹ = ν⁻¹ • A⁻¹ :=
    Matrix.inv_smul' A (Units.mk0 ν hν.ne') ((isUnit_iff_isUnit_det _).mp hA.isUnit)
  have hS : Chapter03.stokesPressureSchur (ν • A) B = ν⁻¹ • Chapter03.stokesPressureSchur A B := by
    simp only [Chapter03.stokesPressureSchur, hFinv, Matrix.mul_smul, Matrix.smul_mul]
  intro p
  rw [hP, hS]
  simp only [smul_mulVec, dotProduct_smul, smul_eq_mul]
  obtain ⟨hlo, hhi⟩ := hB p
  constructor
  · rw [← mul_assoc, mul_comm a ν⁻¹, mul_assoc]
    exact mul_le_mul_of_nonneg_left hlo hνi.le
  · rw [← mul_assoc, mul_comm 2 ν⁻¹, mul_assoc]
    exact mul_le_mul_of_nonneg_left hhi hνi.le

end Coefficients

set_option maxHeartbeats 3600000 in
-- Identify the original full pressure mass with the completed PCD factor.
/-- Fixed rectangular fitted outlets give a mesh-uniform outer Schur
and exact right triangular saddle GMRES bound at zero wind, for every
positive viscosity and arbitrary initial residual. -/
theorem fittedMixedPCDStokesOuter_gmres
    (R : PoissonRectangle) (k : Fin 2) (upper : Bool) {a b ρ : ℝ}
    (ha : R.coordLower (k + 1) ≤ a) (hab : a < b) (hb : b ≤ R.coordUpper (k + 1))
    (hρ : 1 ≤ ρ) :
    let Γ := stokesRectangleOutletSubinterval R k upper a b
    ∃ ε > 0, ∃ β > 0, ∀ {I : Type*} [Fintype I] [Nontrivial I]
      (M : PoissonRectangleQ1Mesh R.cell I) (_S : PoissonRectangleSideRefinement M),
      (∀ i, (M.cells i).aspect ≤ ρ) → stokesRectangleEssentialBoundaryFitted M Γᶜ →
      M.meshSize ≤ ε → ∀ (hfit : FittedPCDOutlet M Γ) {ν : ℝ}, 0 < ν →
      let K := fittedOutletTaylorHoodMatrices M Γᶜ
      let P := fittedMixedPCDFullPreconditioner hfit ν (0 : Lp V ⊤ μ[R])
      PCDStokesOuterGMRESBound (ν • K.velocity) K.divergence P (min 1 (β ^ 2)) := by
  intro Γ
  obtain ⟨ε, hε, β, hβ, hmesh⟩ := fittedOutletTaylorHood_uniformSchur R k upper ha hab hb hρ
  refine ⟨ε, hε, β, hβ, ?_⟩
  intro I _ _ M S hshape hD hm hfit ν hν K P
  obtain ⟨hA, hQ, _, hbounds⟩ := hmesh M S hshape hD hm
  have hp : P = ν⁻¹ • K.pressureMass := by
    change fittedMixedPCDFullPreconditioner hfit ν (0 : Lp V ⊤ μ[R]) =
      ν⁻¹ • (fittedOutletTaylorHoodMatrices M Γᶜ).pressureMass
    rw [fittedMixedPCDFullPreconditioner_zeroWind hfit hν, fittedOutletTaylorHood_pressureMass]
  refine pcdStokesOuterGMRESBound_of_mass_scaled K.velocity K.divergence K.pressureMass P
    hA hQ hν hp (lt_min zero_lt_one (sq_pos_of_pos hβ)) (min_le_left _ _) (fun p => ?_)
  have hm₀ : 0 ≤ p ⬝ᵥ (K.pressureMass *ᵥ p) := by
    simpa only [star_trivial] using hQ.posSemidef.dotProduct_mulVec_nonneg p
  exact ⟨(mul_le_mul_of_nonneg_right (min_le_right _ _) hm₀).trans (hbounds p).1, (hbounds p).2⟩

end
end ElmanSilvesterWathen.Chapter09
