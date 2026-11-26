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

set_option maxHeartbeats 1900000 in
-- The scalar transport estimate is summed over the reconstructed components.
/-- The physical advective velocity form is bounded in the two viscous
stiffness energies by the trace Poincaré constant times the wind norm. -/
theorem fittedMixedPCDVelocityConvection_energy_bound {C : ℝ} (hC₀ : 0 ≤ C)
    (hC : ∀ u ∈ pcdPressureTestSpace T[R] Γ, ‖u‖ ≤ C * gradNorm u)
    (w : W) (x y : n → ℝ) :
    let A := (fittedOutletTaylorHoodMatrices M Γ).velocity
    |y ⬝ᵥ (fittedMixedPCDVelocityConvection M Γ w *ᵥ x)| ≤
      C * ‖w‖ * enorm A x * enorm A y := by
  intro A
  let c := C * ‖w‖
  have hv (a : Fin 2) : ‖poissonVolumeValue (U[y] a)‖ ≤ C * gradNorm (U[y] a) :=
    (norm_fnL_apply_le _).trans (hC _ (velocityComponent_mem M Γ ((φ).equivFun.symm y) a))
  calc
    _ = |∑ a, Chapter06.convectionForm R.cell w (U[x] a) (U[y] a)| :=
      congrArg (fun t : ℝ => |t|) (fittedMixedPCDVelocityConvection_bilinear M Γ w x y)
    _ ≤ c * √(∑ a, gradNorm (U[x] a) ^ 2) * √(∑ a, gradNorm (U[y] a) ^ 2) :=
      convectionSum_bound hC₀ w U[x] U[y] hv
    _ = c * enorm A x * enorm A y := by
      rw [← velocityBasisEnergy M Γ x, ← velocityBasisEnergy M Γ y]

omit [Fintype I] in
/-- A nonnegative scalar transport energy on the essential trace kernel
gives a nonnegative advective energy for the fitted velocity block. -/
theorem fittedMixedPCDVelocityConvection_nonneg (w : W)
    (hw : ∀ u ∈ pcdPressureTestSpace T[R] Γ, 0 ≤ Chapter06.convectionForm R.cell w u u)
    (x : n → ℝ) :
    0 ≤ x ⬝ᵥ (fittedMixedPCDVelocityConvection M Γ w *ᵥ x) := by
  rw [fittedMixedPCDVelocityConvection_bilinear M Γ]
  exact Finset.sum_nonneg fun a _ => hw (U[x] a) (velocityComponent_mem M Γ ((φ).equivFun.symm x) a)

private theorem stiffness_pairing_abs_le {j : Type*} [Fintype j] {A : Matrix j j ℝ}
    (hA : A.PosDef) (x y : j → ℝ) :
    |y ⬝ᵥ (A *ᵥ x)| ≤ enorm A x * enorm A y := by
  have hn (z : j → ℝ) : 0 ≤ z ⬝ᵥ (A *ᵥ z) := by
    simpa only [star_trivial] using hA.posSemidef.dotProduct_mulVec_nonneg z
  apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mp
  rw [sq_abs, mul_pow, Real.sq_sqrt (hn x), Real.sq_sqrt (hn y), pow_two]
  simpa only [star_trivial, mul_comm] using hA.star_dotProduct_mulVec_mul_le y x

set_option maxHeartbeats 2100000 in
-- Add the diffusion contribution and square the physical continuity estimate.
/-- The actual Oseen momentum block has a common velocity stiffness continuity
constant at any bounded physical wind. -/
theorem fittedMixedPCDVelocityOseen_continuity {C ν : ℝ} (hC₀ : 0 ≤ C)
    (hC : ∀ u ∈ pcdPressureTestSpace T[R] Γ, ‖u‖ ≤ C * gradNorm u)
    (hν : 0 ≤ ν) (w : W) (hA : (fittedOutletTaylorHoodMatrices M Γ).velocity.PosDef)
    (x y : n → ℝ) :
    let A := (fittedOutletTaylorHoodMatrices M Γ).velocity
    let F := ν • A + fittedMixedPCDVelocityConvection M Γ w
    (y ⬝ᵥ (F *ᵥ x)) ^ 2 ≤ (ν + C * ‖w‖) ^ 2 * (x ⬝ᵥ (A *ᵥ x)) * (y ⬝ᵥ (A *ᵥ y)) := by
  intro A F
  have hn (z : n → ℝ) : 0 ≤ z ⬝ᵥ (A *ᵥ z) := by
    simpa only [star_trivial] using hA.posSemidef.dotProduct_mulVec_nonneg z
  have hb : |y ⬝ᵥ (F *ᵥ x)| ≤ (ν + C * ‖w‖) * enorm A x * enorm A y := by
    dsimp only [F]
    rw [add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg hν]
    have h := add_le_add (mul_le_mul_of_nonneg_left (stiffness_pairing_abs_le hA x y) hν)
      (fittedMixedPCDVelocityConvection_energy_bound M Γ hC₀ hC w x y)
    exact h.trans_eq (by ring)
  have hs := (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr hb
  simpa only [sq_abs, mul_pow, Real.sq_sqrt (hn x), Real.sq_sqrt (hn y)] using hs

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
  have hνc (s t : ℝ) : c / ν * (√ν * s) * (√ν * t) = c * s * t := by
    calc
      _ = (c / ν) * (√ν * √ν) * s * t := by ring
      _ = _ := by rw [Real.mul_self_sqrt hν.le, div_mul_cancel₀ _ hν.ne']
  calc
    _ ≤ c * enorm A x * enorm A y :=
      fittedMixedPCDVelocityConvection_energy_bound M Γ hC₀ hC w x y
    _ = c / ν * enorm (ν • A) x * enorm (ν • A) y := by
      rw [pcdOuterEnergyNorm_smul A x hν.le, pcdOuterEnergyNorm_smul A y hν.le]
      exact (hνc _ _).symm

end
end ElmanSilvesterWathen.Chapter09
