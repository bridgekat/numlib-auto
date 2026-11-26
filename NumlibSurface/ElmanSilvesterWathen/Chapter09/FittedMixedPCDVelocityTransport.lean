/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter09.FittedMixedPCD
import NumlibSurface.ElmanSilvesterWathen.Chapter09.FittedOutletTaylorHoodSchur
import NumlibSurface.ElmanSilvesterWathen.Chapter09.PCDOuterEnergyNorms

/-!
# Viscosity-relative transport in the fitted velocity basis
-/

namespace ElmanSilvesterWathen.Chapter09

open Chapter01 Chapter03 Chapter04 EuclideanSpace Matrix MeasureTheory Module Set
  SobolevMultiIndex
open scoped ENNReal Matrix MatrixOrder Matrix.Norms.L2Operator

noncomputable section

local notation "V" => FlowSpace 2
local notation "H[" R "]" => SobolevEuclidean 2 1 2 (PoissonRectangle.cell R)
local notation "B[" R "]" => stokesRectangleEnclosureBoundaryData R
local notation "T[" R "]" => stokesRectangleEnclosureTraceFamily R
local notation "μ[" R "]" => volume.restrict (PoissonRectangle.cell R : Set V)

local instance fittedVelocityMeasureFinite (R : PoissonRectangle) : IsFiniteMeasure μ[R] :=
  (B[R]).isFiniteMeasure_volume_restrict

attribute [local instance] PoissonRectangleQ1Mesh.vertexFintype

variable {R : PoissonRectangle}

local notation "W" => Lp V ⊤ μ[R]

private theorem convectionSum_bound {C : ℝ} (hC₀ : 0 ≤ C) (w : W) (u v : StokesVelocity R.cell)
    (hv : ∀ a : Fin 2, ‖poissonVolumeValue (v a)‖ ≤ C * gradNorm (v a)) :
    |∑ a, Chapter06.convectionForm R.cell w (u a) (v a)| ≤ C * ‖w‖ *
      √(∑ a, gradNorm (u a) ^ 2) * √(∑ a, gradNorm (v a) ^ 2) := by
  calc
    _ ≤ ∑ a, |Chapter06.convectionForm R.cell w (u a) (v a)| :=
      Finset.abs_sum_le_sum_abs ..
    _ ≤ ∑ a, (C * ‖w‖) * (gradNorm (u a) * gradNorm (v a)) := by
      apply Finset.sum_le_sum
      intro a _
      refine (Chapter06.abs_convectionForm_le R.cell w (u a) (v a)).trans ?_
      exact (mul_le_mul_of_nonneg_left (hv a)
        (mul_nonneg (norm_nonneg w) (gradNorm_nonneg (u a)))).trans_eq (by ring)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact (mul_le_mul_of_nonneg_left
        (Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun a => gradNorm (u a))
          (fun a => gradNorm (v a))) (mul_nonneg hC₀ (norm_nonneg w))).trans_eq
        (mul_assoc _ _ _).symm

private theorem convectionGram_pairing {ι : Type*} [Fintype ι] (w : W)
    (e : ι → StokesVelocity R.cell) (x y : ι → ℝ) :
    y ⬝ᵥ ((∑ a : Fin 2, (Chapter06.convectionForm R.cell w).gramMatrix
      (fun i => e i a)) *ᵥ x) =
        ∑ a : Fin 2, Chapter06.convectionForm R.cell w
          (∑ i, x i • e i a) (∑ i, y i • e i a) := by
  rw [Matrix.sum_mulVec, dotProduct_sum]
  exact Finset.sum_congr rfl
    (fun a _ => (Chapter06.convectionForm R.cell w).dotProduct_gramMatrix_mulVec_real
      (fun i => e i a) x y)

variable {I : Type*} [Finite I] (M : PoissonRectangleQ1Mesh R.cell I) (Γ : Set V)

local notation "X" => stokesRectangleQ2MixedTestSpace M T[R] Γ
local notation "n" => Fin (finrank ℝ X)
local notation "φ" => fittedOutletTaylorHoodVelocityBasis M Γ
local notation "U[" x "]" =>
  ((LinearEquiv.symm (Module.Basis.equivFun φ) x : X) : StokesVelocity R.cell)

local macro "enorm" ppSpace A:term:max ppSpace x:term:max : term =>
  `(Real.sqrt ($x ⬝ᵥ ($A *ᵥ $x)))

/-- The componentwise physical advective form in the actual fitted Q₂
velocity basis carrying homogeneous essential trace. -/
def fittedMixedPCDVelocityConvection (w : W) : Matrix n n ℝ :=
  ∑ a : Fin 2,
    (Chapter06.convectionForm R.cell w).gramMatrix (fun i => (φ i : StokesVelocity R.cell) a)

private theorem velocityBasisComponent_sum (x : n → ℝ) (a : Fin 2) :
    (∑ i, x i • ((φ i : StokesVelocity R.cell) a)) = U[x] a := by
  let L := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => H[R]) a
  have h := congrArg (fun u : X => L (u : StokesVelocity R.cell))
    ((φ).sum_equivFun ((φ).equivFun.symm x))
  simpa only [LinearEquiv.apply_symm_apply, Submodule.coe_sum, Submodule.coe_smul,
    map_sum, map_smul, L, PiLp.proj_apply] using h

set_option maxHeartbeats 1800000 in
-- Identify the two component Gram forms on the reconstructed velocity fields.
/-- The assembled momentum convection has the physical wind, trial gradient
and test value in the advective order. -/
theorem fittedMixedPCDVelocityConvection_bilinear (w : W) (x y : n → ℝ) :
    y ⬝ᵥ (fittedMixedPCDVelocityConvection M Γ w *ᵥ x) =
      ∑ a : Fin 2, Chapter06.convectionForm R.cell w (U[x] a) (U[y] a) := by
  calc
    _ = ∑ a : Fin 2, Chapter06.convectionForm R.cell w
          (∑ i, x i • ((φ i : StokesVelocity R.cell) a))
          (∑ i, y i • ((φ i : StokesVelocity R.cell) a)) :=
      convectionGram_pairing w (fun i => (φ i : StokesVelocity R.cell)) x y
    _ = _ := Finset.sum_congr rfl fun a _ =>
      congrArg₂ (fun u v : H[R] => Chapter06.convectionForm R.cell w u v)
        (velocityBasisComponent_sum M Γ x a) (velocityBasisComponent_sum M Γ y a)

omit [Finite I] in
private theorem velocityComponent_mem (v : X) (a : Fin 2) :
    (v : StokesVelocity R.cell) a ∈ pcdPressureTestSpace T[R] Γ := by
  have hv : stokesBoundaryTrace R.cell T[R] Γ (v : StokesVelocity R.cell) = 0 :=
    v.property.2
  have ht := congrArg (fun z : StokesBoundaryValues ((B[R]).σ.restrict Γ) => z a) hv
  rwa [stokesBoundaryTrace_apply, PiLp.zero_apply] at ht

variable [Fintype I]

private theorem velocityBasisEnergy (x : n → ℝ) :
    x ⬝ᵥ ((fittedOutletTaylorHoodMatrices M Γ).velocity *ᵥ x) =
      ∑ a : Fin 2, gradNorm (U[x] a) ^ 2 := by
  calc
    _ = stokesVelocityForm R.cell U[x] U[x] :=
      (stokesMatrixForms_quadratic R.cell φ (stokesFittedTaylorHoodFullPressureBasis M)
        0 x 0).1
    _ = _ := by
      simp only [stokesVelocityForm_apply, Elliptic.dirichletForm_self_eq_gradNorm_sq]

set_option maxHeartbeats 3300000 in
-- Use the trace Poincaré estimate on each component of the physical test.
/-- In the viscous energy coordinates the assembled momentum convection has
operator norm at most the physical Poincaré number times the wind over viscosity. -/
theorem fittedMixedPCDVelocityConvection_norm_le {C ν : ℝ} (hC₀ : 0 ≤ C)
    (hC : ∀ u ∈ pcdPressureTestSpace T[R] Γ, ‖u‖ ≤ C * gradNorm u)
    (hν : 0 < ν) (w : W) (hA : (fittedOutletTaylorHoodMatrices M Γ).velocity.PosDef) :
    let F₀ := ν • (fittedOutletTaylorHoodMatrices M Γ).velocity
    let E := (CFC.sqrt F₀)⁻¹ * fittedMixedPCDVelocityConvection M Γ w * (CFC.sqrt F₀)⁻¹
    ‖E‖ ≤ C * ‖w‖ / ν := by
  intro F₀ E
  let A := (fittedOutletTaylorHoodMatrices M Γ).velocity
  let c := C * ‖w‖
  apply pcdOuterNormalizedForm_norm_le (hA.smul hν) _ (by positivity : 0 ≤ c / ν)
  intro x y
  have hv (a : Fin 2) : ‖poissonVolumeValue (U[y] a)‖ ≤ C * gradNorm (U[y] a) :=
    (norm_fnL_apply_le _).trans (hC _ (velocityComponent_mem M Γ ((φ).equivFun.symm y) a))
  have hνc (s t : ℝ) : c / ν * (√ν * s) * (√ν * t) = c * s * t := by
    calc
      _ = (c / ν) * (√ν * √ν) * s * t := by ring
      _ = _ := by rw [Real.mul_self_sqrt hν.le, div_mul_cancel₀ _ hν.ne']
  calc
    _ = |∑ a, Chapter06.convectionForm R.cell w (U[x] a) (U[y] a)| :=
      congrArg (fun t : ℝ => |t|) (fittedMixedPCDVelocityConvection_bilinear M Γ w x y)
    _ ≤ c * √(∑ a, gradNorm (U[x] a) ^ 2) * √(∑ a, gradNorm (U[y] a) ^ 2) :=
      convectionSum_bound hC₀ w U[x] U[y] hv
    _ = c * enorm A x * enorm A y := by
      rw [← velocityBasisEnergy M Γ x, ← velocityBasisEnergy M Γ y]
    _ = c / ν * enorm (ν • A) x * enorm (ν • A) y := by
      rw [pcdOuterEnergyNorm_smul A x hν.le, pcdOuterEnergyNorm_smul A y hν.le]
      exact (hνc _ _).symm

end
end ElmanSilvesterWathen.Chapter09
