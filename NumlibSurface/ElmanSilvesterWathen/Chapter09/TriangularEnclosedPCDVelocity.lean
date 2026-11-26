/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter04.TriangularTaylorHoodUngauged
import NumlibSurface.ElmanSilvesterWathen.Chapter09.Section02

/-!
# The physical momentum Oseen block for enclosed triangular PCD
-/

namespace ElmanSilvesterWathen.Chapter09

open Chapter01 Chapter03 Chapter04 EuclideanSpace Matrix MeasureTheory Module Set
  SobolevMultiIndex TopologicalSpace
open scoped ENNReal Matrix

noncomputable section

local notation "V" => FlowSpace 2
local notation "H[" D "]" => SobolevEuclidean 2 1 2 D
local notation "μ[" D "]" => volume.restrict (D : Set V)

variable {D : Opens V}

private theorem convectionGram_pairing {ι : Type*} [Fintype ι] (w : Lp V ⊤ μ[D])
    (e : ι → StokesVelocity D) (x y : ι → ℝ) :
    y ⬝ᵥ ((∑ a : Fin 2, (Chapter06.convectionForm D w).gramMatrix
      (fun i => e i a)) *ᵥ x) =
        ∑ a : Fin 2, Chapter06.convectionForm D w
          (∑ i, x i • e i a) (∑ i, y i • e i a) := by
  rw [Matrix.sum_mulVec, dotProduct_sum]
  exact Finset.sum_congr rfl
    (fun a _ => (Chapter06.convectionForm D w).dotProduct_gramMatrix_mulVec_real
      (fun i => e i a) x y)

variable (T : Triangulation D) (hfront : T.FrontierSubsetEdges)

local notation "X" => stokesTriangleP2Velocity T hfront
local notation "n" => Fin (finrank ℝ X)
local notation "φ" => stokesTriangleTaylorHoodFullVelocityBasis T hfront
local notation "U[" x "]" => ((LinearEquiv.symm (Module.Basis.equivFun φ) x : X) : StokesVelocity D)
local notation "A" => StokesMatrixForms.velocity (stokesTriangleTaylorHoodFullMatrices T hfront)

/-- Physical advective momentum paired in the full no-slip quadratic velocity basis. -/
def triangularPCDVelocityConvection (w : Lp V ⊤ μ[D]) : Matrix n n ℝ :=
  ∑ a : Fin 2, (Chapter06.convectionForm D w).gramMatrix (fun i => (φ i : StokesVelocity D) a)

/-- The full Galerkin momentum block for the same wind as the auxiliary pressure Oseen form. -/
def triangularPCDVelocityOseen {B : BoundaryData D} (ν : ℝ)
    (W : EnclosedPCDWind B) : Matrix n n ℝ :=
  ν • A + triangularPCDVelocityConvection T hfront W.toLp

private theorem velocityBasisComponent_sum (x : n → ℝ) (a : Fin 2) :
    (∑ i, x i • ((φ i : StokesVelocity D) a)) = U[x] a := by
  let L := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => H[D]) a
  have h := congrArg (fun u : X => L (u : StokesVelocity D))
    ((φ).sum_equivFun ((φ).equivFun.symm x))
  simpa only [LinearEquiv.apply_symm_apply, Submodule.coe_sum, Submodule.coe_smul,
    map_sum, map_smul, L, PiLp.proj_apply] using h

set_option maxHeartbeats 1900000 in
-- Assemble the two component Gram forms on the reconstructed velocities.
/-- The full velocity convection matrix pairs the trial derivative with the physical test value. -/
theorem triangularPCDVelocityConvection_pairing (w : Lp V ⊤ μ[D]) (x y : n → ℝ) :
    y ⬝ᵥ (triangularPCDVelocityConvection T hfront w *ᵥ x) =
      ∑ a : Fin 2, Chapter06.convectionForm D w (U[x] a) (U[y] a) := by
  calc
    _ = ∑ a : Fin 2, Chapter06.convectionForm D w
          (∑ i, x i • ((φ i : StokesVelocity D) a))
          (∑ i, y i • ((φ i : StokesVelocity D) a)) :=
      convectionGram_pairing w (fun i => (φ i : StokesVelocity D)) x y
    _ = _ := Finset.sum_congr rfl fun a _ =>
      congrArg₂ (fun u v : H[D] => Chapter06.convectionForm D w u v)
        (velocityBasisComponent_sum T hfront x a) (velocityBasisComponent_sum T hfront y a)

set_option maxHeartbeats 1900000 in
-- Identify the stiffness quadratic form of the full velocity basis.
private theorem velocityBasisEnergy (x : n → ℝ) :
    x ⬝ᵥ (A *ᵥ x) = ∑ a : Fin 2, gradNorm (U[x] a) ^ 2 := by
  calc
    _ = stokesVelocityForm D U[x] U[x] :=
      (stokesMatrixForms_quadratic D φ (stokesTriangleTaylorHoodFullPressureBasis T) 0 x 0).1
    _ = _ := by
      simp only [stokesVelocityForm_apply, Elliptic.dirichletForm_self_eq_gradNorm_sq]

set_option maxHeartbeats 1900000 in
-- Apply the skew identity componentwise.
/-- Under the conservative tangential wind hypothesis, the actual momentum
energy is exactly viscosity times the full quadratic stiffness energy. -/
theorem triangularPCDVelocityOseen_energy {B : BoundaryData D} (tr : B.TraceFamily)
    (hd : SobolevEuclidean.HasSmoothDensity 2 2 D) (ν : ℝ) (W : EnclosedPCDWind B) (x : n → ℝ) :
    x ⬝ᵥ (triangularPCDVelocityOseen T hfront ν W *ᵥ x) = ν * (x ⬝ᵥ (A *ᵥ x)) := by
  rw [triangularPCDVelocityOseen, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul,
    smul_eq_mul, triangularPCDVelocityConvection_pairing]
  have hz (a : Fin 2) : Chapter06.convectionForm D W.toLp (U[x] a) (U[x] a) = 0 := by
    have h := enclosedPCD_convection_skew tr hd W (U[x] a) (U[x] a)
    linarith
  simp only [hz, Finset.sum_const_zero, add_zero]

private theorem zeroBoundary_l2_le {r : ℝ} (hr : 0 ≤ r)
    (hball : (D : Set V) ⊆ Metric.ball 0 r) {v : H[D]}
    (hv : v ∈ SobolevEuclideanZero 2 1 2 D) :
    ‖poissonVolumeValue v‖ ≤ (2 * r) * gradNorm v := by
  let u : SobolevEuclideanZero 2 1 2 D := ⟨v, hv⟩
  have h := SobolevEuclideanZero.norm_fnL_le_of_subset_slab (p := 2) (d := 1)
    ENNReal.ofNat_ne_top (show -r ≤ r by linarith)
    (EuclideanSpace.subset_slab_of_subset_ball hball) u
  rw [show r - -r = 2 * r by ring] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (SobolevMultiIndex.norm_weakDeriv_single_le_gradNorm _ _) (by positivity))

set_option maxHeartbeats 2500000 in
-- Use the enclosure Poincaré estimate on the quadratic velocity components.
private theorem velocityConvection_bound {r : ℝ} (hr : 0 ≤ r)
    (hball : (D : Set V) ⊆ Metric.ball 0 r) (w : Lp V ⊤ μ[D]) (x y : n → ℝ) :
    |y ⬝ᵥ (triangularPCDVelocityConvection T hfront w *ᵥ x)| ≤
      (2 * r) * ‖w‖ * √(x ⬝ᵥ (A *ᵥ x)) * √(y ⬝ᵥ (A *ᵥ y)) := by
  have hv (a : Fin 2) : ‖poissonVolumeValue (U[y] a)‖ ≤ (2 * r) * gradNorm (U[y] a) :=
    zeroBoundary_l2_le hr hball
      (stokesTriangleP2Velocity_le_zeroBoundary T hfront ((φ).equivFun.symm y).property a)
  rw [triangularPCDVelocityConvection_pairing, velocityBasisEnergy T hfront x,
    velocityBasisEnergy T hfront y]
  calc
    _ ≤ ∑ a, |Chapter06.convectionForm D w (U[x] a) (U[y] a)| := Finset.abs_sum_le_sum_abs ..
    _ ≤ ∑ a, ((2 * r) * ‖w‖) * (gradNorm (U[x] a) * gradNorm (U[y] a)) := by
      apply Finset.sum_le_sum
      intro a _
      refine (Chapter06.abs_convectionForm_le D w (U[x] a) (U[y] a)).trans ?_
      exact (mul_le_mul_of_nonneg_left (hv a)
        (mul_nonneg (norm_nonneg _) (gradNorm_nonneg _))).trans_eq (by ring)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact (mul_le_mul_of_nonneg_left
        (Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun a => gradNorm (U[x] a))
          (fun a => gradNorm (U[y] a))) (by positivity)).trans_eq (mul_assoc _ _ _).symm

set_option maxHeartbeats 2500000 in
-- Add diffusion and convection in the original velocity stiffness metric.
/-- A ball of radius $r$ containing the enclosure supplies the common
stiffness continuity constant $ν + 2r|w|_infty$ for the actual momentum block. -/
theorem triangularPCDVelocityOseen_continuity {r : ℝ} (hr : 0 ≤ r)
    (hball : (D : Set V) ⊆ Metric.ball 0 r) (hA : (A).PosDef) {B : BoundaryData D}
    (W : EnclosedPCDWind B) {ν : ℝ} (hν : 0 ≤ ν) (x y : n → ℝ) :
    (y ⬝ᵥ (triangularPCDVelocityOseen T hfront ν W *ᵥ x)) ^ 2 ≤
      (ν + (2 * r) * ‖W.toLp‖) ^ 2 * (x ⬝ᵥ (A *ᵥ x)) * (y ⬝ᵥ (A *ᵥ y)) := by
  have hn (z : n → ℝ) : 0 ≤ z ⬝ᵥ (A *ᵥ z) := by
    simpa only [star_trivial] using hA.posSemidef.dotProduct_mulVec_nonneg z
  have ha : |y ⬝ᵥ (A *ᵥ x)| ≤ √(x ⬝ᵥ (A *ᵥ x)) * √(y ⬝ᵥ (A *ᵥ y)) := by
    apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
    rw [sq_abs, mul_pow, Real.sq_sqrt (hn x), Real.sq_sqrt (hn y), pow_two]
    simpa only [star_trivial, mul_comm] using hA.star_dotProduct_mulVec_mul_le y x
  have h : |y ⬝ᵥ (triangularPCDVelocityOseen T hfront ν W *ᵥ x)| ≤
      (ν + (2 * r) * ‖W.toLp‖) * √(x ⬝ᵥ (A *ᵥ x)) * √(y ⬝ᵥ (A *ᵥ y)) := by
    rw [triangularPCDVelocityOseen, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul,
      smul_eq_mul]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg hν]
    exact (add_le_add (mul_le_mul_of_nonneg_left ha hν)
      (velocityConvection_bound T hfront hr hball W.toLp x y)).trans_eq (by ring)
  have hs := (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr h
  simpa only [sq_abs, mul_pow, Real.sq_sqrt (hn x), Real.sq_sqrt (hn y)] using hs

end
end ElmanSilvesterWathen.Chapter09
