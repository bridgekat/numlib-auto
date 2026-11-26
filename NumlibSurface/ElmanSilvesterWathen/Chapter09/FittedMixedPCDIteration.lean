/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter09.FittedMixedPCD

/-!
# A physical diffusion-preconditioned iteration for the mixed pressure block
-/

namespace ElmanSilvesterWathen.Chapter09

open Chapter01 Chapter03 EuclideanSpace Matrix MeasureTheory Module Set SobolevMultiIndex
  TopologicalSpace
open scoped ENNReal

noncomputable section

local notation "V" => FlowSpace 2
local notation "H[" R "]" => SobolevEuclidean 2 1 2 (PoissonRectangle.cell R)
local notation "T[" R "]" => stokesRectangleEnclosureTraceFamily R
local notation "μ[" R "]" => volume.restrict (PoissonRectangle.cell R : Set V)

variable {R : PoissonRectangle} {I : Type*} [Fintype I]
  {M : PoissonRectangleQ1Mesh R.cell I} {Γ : Set V} (hfit : FittedPCDOutlet M Γ)

attribute [local instance] PoissonRectangleQ1Mesh.vertexFintype

local instance fittedMixedPCDIterationFreeDecidable :
    DecidablePred (fun i : M.Vertex => i.val ∉ closure Γ) :=
  Classical.decPred _

local instance fittedMixedPCDIterationVertexDecidableEq : DecidableEq M.Vertex :=
  Classical.decEq _

local notation "J" => fittedMixedPCDFreeVertex M Γ
local notation "φ" => (fittedMixedPCDPressureBasis M Γ hfit)
local notation "W" => Lp V ⊤ μ[R]

/-- The stiffness norm of the physical pressure represented by the
auxiliary coefficients. -/
def fittedMixedPCDPressureGradientNorm (p : J → ℝ) : ℝ :=
  gradNorm ((φ).equivFun.symm p : H[R])

/-- The defect of the auxiliary pressure iteration with the viscous
mixed Laplacian as its preconditioner. -/
def fittedMixedPCDRichardsonError (ν : ℝ) (w : W) (p : J → ℝ) : J → ℝ :=
  let A := fittedMixedPCDLaplacian hfit
  let F := fittedMixedPCDOseen hfit ν w
  ν⁻¹ • (A⁻¹ *ᵥ ((ν • A - F) *ᵥ p))

/-- The conservative defect is the error update of Richardson iteration
for the auxiliary matrix, preconditioned by viscous diffusion. -/
theorem fittedMixedPCDRichardsonError_eq {ν : ℝ} (hν : 0 < ν) (w : W) (p : J → ℝ) :
    fittedMixedPCDRichardsonError hfit ν w p =
      p - ν⁻¹ • ((fittedMixedPCDLaplacian hfit)⁻¹ *ᵥ (fittedMixedPCDOseen hfit ν w *ᵥ p)) := by
  simp only [fittedMixedPCDRichardsonError, sub_mulVec, smul_mulVec, mulVec_sub, mulVec_smul,
    nonsing_inv_mulVec_mulVec (fittedMixedPCDLaplacian_posDef hfit).isUnit, smul_sub, smul_smul,
    inv_mul_cancel₀ hν.ne', one_smul]

private theorem fittedMixedPCDLaplacian_bilinear (p q : J → ℝ) :
    q ⬝ᵥ (fittedMixedPCDLaplacian hfit *ᵥ p) =
      Elliptic.dirichletForm R.cell ((φ).equivFun.symm p : H[R]) ((φ).equivFun.symm q : H[R]) := by
  have hsum (x : J → ℝ) : (∑ i, x i • ((φ) i : H[R])) = ((φ).equivFun.symm x : H[R]) := by
    have h := congrArg Subtype.val ((φ).sum_equivFun ((φ).equivFun.symm x))
    simpa only [Submodule.coe_sum, Submodule.coe_smul, LinearEquiv.apply_symm_apply] using h
  change q ⬝ᵥ (poissonStiffness φ *ᵥ p) = _
  rw [poissonStiffness_bilinear, hsum p, hsum q]

set_option maxHeartbeats 4400000 in
-- The matrix defect expansion uses the physical Sobolev gradient in both slots.
private theorem fittedMixedPCDRichardsonError_le {ν C : ℝ} (hν : 0 < ν) (hC₀ : 0 ≤ C)
    (hC : ∀ u ∈ pcdPressureTestSpace T[R] Γ, ‖u‖ ≤ C * gradNorm u)
    (w : W) (p : J → ℝ) :
    fittedMixedPCDPressureGradientNorm hfit (fittedMixedPCDRichardsonError hfit ν w p) ≤
      (C * ‖w‖ / ν) * fittedMixedPCDPressureGradientNorm hfit p := by
  let A := fittedMixedPCDLaplacian hfit
  let F := fittedMixedPCDOseen hfit ν w
  let q := fittedMixedPCDRichardsonError hfit ν w p
  let U (x : J → ℝ) : H[R] := (φ).equivFun.symm x
  let G := fittedMixedPCDPressureGradientNorm hfit
  have hG (x : J → ℝ) : 0 ≤ G x := gradNorm_nonneg (U x)
  have hV : ‖poissonVolumeValue (U p)‖ ≤ C * G p :=
    (norm_fnL_apply_le (U p)).trans (hC _ ((φ).equivFun.symm p).property.2)
  have hq : A *ᵥ q = ν⁻¹ • ((ν • A - F) *ᵥ p) := by
    change A *ᵥ (ν⁻¹ • (A⁻¹ *ᵥ ((ν • A - F) *ᵥ p))) = _
    rw [mulVec_smul, mulVec_nonsing_inv_mulVec (fittedMixedPCDLaplacian_posDef hfit).isUnit]
  have hd : q ⬝ᵥ ((ν • A - F) *ᵥ p) = Chapter06.convectionForm R.cell w (U q) (U p) := by
    change q ⬝ᵥ ((ν • fittedMixedPCDLaplacian hfit - fittedMixedPCDOseen hfit ν w) *ᵥ p) = _
    rw [sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul,
      fittedMixedPCDLaplacian_bilinear hfit p q, fittedMixedPCDOseen_bilinear hfit ν w p q,
      pcdPressureConservativeForm_apply]
    change ν * Elliptic.dirichletForm R.cell (U p) (U q) -
      (ν * Elliptic.dirichletForm R.cell (U p) (U q) -
        Chapter06.convectionForm R.cell w (U q) (U p)) = _
    exact sub_sub_cancel _ _
  have hdiag : q ⬝ᵥ (A *ᵥ q) = G q ^ 2 := by
    change q ⬝ᵥ (fittedMixedPCDLaplacian hfit *ᵥ q) = _
    rw [fittedMixedPCDLaplacian_bilinear hfit q q, Elliptic.dirichletForm_self_eq_gradNorm_sq]
    rfl
  have hcontr : Chapter06.convectionForm R.cell w (U q) (U p) ≤
      ‖w‖ * G q * (C * G p) := calc
    _ ≤ |Chapter06.convectionForm R.cell w (U q) (U p)| := le_abs_self _
    _ ≤ ‖w‖ * G q * ‖poissonVolumeValue (U p)‖ := Chapter06.abs_convectionForm_le _ _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hV (mul_nonneg (norm_nonneg _) (hG q))
  change G q ≤ (C * ‖w‖ / ν) * G p
  have hδ : 0 ≤ C * ‖w‖ / ν := div_nonneg (mul_nonneg hC₀ (norm_nonneg _)) hν.le
  rcases (hG q).eq_or_lt with hzero | hpos
  · rw [← hzero]
    exact mul_nonneg hδ (hG p)
  apply le_of_mul_le_mul_right _ hpos
  calc
    G q * G q = q ⬝ᵥ (A *ᵥ q) := (pow_two _).symm.trans hdiag.symm
    _ = ν⁻¹ * Chapter06.convectionForm R.cell w (U q) (U p) := by
      rw [hq, dotProduct_smul, hd, smul_eq_mul]
    _ ≤ ν⁻¹ * (‖w‖ * G q * (C * G p)) :=
      mul_le_mul_of_nonneg_left hcontr (inv_nonneg.mpr hν.le)
    _ = ((C * ‖w‖ / ν) * G p) * G q := by ring

/-- The diffusion-preconditioned auxiliary pressure iteration contracts
geometrically in the physical stiffness norm. The factor is uniform
over the fitted meshes because the outlet Poincaré constant is fixed. -/
theorem fittedMixedPCDRichardsonError_iterate_le {ν C : ℝ} (hν : 0 < ν) (hC₀ : 0 ≤ C)
    (hC : ∀ u ∈ pcdPressureTestSpace T[R] Γ, ‖u‖ ≤ C * gradNorm u)
    (w : W) (hw : C * ‖w‖ < ν) (p : J → ℝ) (k : ℕ) :
    let δ := C * ‖w‖ / ν
    let E := fittedMixedPCDRichardsonError hfit ν w
    0 ≤ δ ∧ δ < 1 ∧ fittedMixedPCDPressureGradientNorm hfit (E^[k] p) ≤
      δ ^ k * fittedMixedPCDPressureGradientNorm hfit p := by
  intro δ E
  have hδ : 0 ≤ δ := div_nonneg (mul_nonneg hC₀ (norm_nonneg _)) hν.le
  refine ⟨hδ, (div_lt_one hν).mpr hw, ?_⟩
  induction k with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', pow_succ']
    exact (fittedMixedPCDRichardsonError_le hfit hν hC₀ hC w (E^[n] p)).trans
      (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left ih hδ)

end
end ElmanSilvesterWathen.Chapter09
