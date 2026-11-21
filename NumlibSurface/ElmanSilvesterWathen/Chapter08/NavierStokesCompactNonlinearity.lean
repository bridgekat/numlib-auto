/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter08.SobolevConvectionGreen
import Numlib.Nonlinear.CompletelyContinuous

/-! # Compactness of the solenoidal Navier–Stokes residual -/

open Bornology EuclideanSpace Filter MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal

namespace ElmanSilvesterWathen.Chapter08

open Chapter03

noncomputable section

local instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩

private instance : ENNReal.HolderTriple 4 4 2 := ⟨by
  have h := congrArg (fun x : ℝ≥0 => (x : ℝ≥0∞))
    (show (4 : ℝ≥0)⁻¹ + 4⁻¹ = 2⁻¹ by norm_num)
  simpa only [ENNReal.coe_add, ENNReal.coe_inv (by norm_num : (4 : ℝ≥0) ≠ 0),
    ENNReal.coe_inv (by norm_num : (2 : ℝ≥0) ≠ 0), ENNReal.coe_ofNat] using h⟩

variable {n : ℕ} {Ω : Opens (FlowSpace n)} {σ : Measure (FlowSpace n)}
variable (T : StokesVelocity Ω →L[ℝ] StokesBoundaryValues σ)

local notation "V" => solenoidalVelocitySpace Ω T
local notation "H" => SobolevEuclidean n 1 2 Ω
local notation "μ" => volume.restrict (Ω : Set (FlowSpace n))
local notation "Y" => Lp ℝ 4 μ
local notation "P" => StokesPressure Ω

/-- The quadratic convection residual on the homogeneous solenoidal space. -/
def navierStokesSolenoidalNonlinearity (E : NavierStokesL4Embedding Ω) (u : V) :
    V →L[ℝ] ℝ :=
  (navierStokesConvection Ω E u u).comp (V).subtypeL

private def solenoidalDerivative (i j : Fin n) : V →L[ℝ] P :=
  (weakDerivL ℝ (basisFun (Fin n) ℝ).toBasis 1 2 Ω volume (MultiIndexLE.single j)).comp
    ((PiLp.proj 2 (fun _ : Fin n => H) i).comp (V).subtypeL)

private def solenoidalTransportComponent (i j : Fin n) : P →L[ℝ] (V →L[ℝ] ℝ) :=
  (innerSL ℝ).bilinearComp (ContinuousLinearMap.id ℝ P) (solenoidalDerivative T i j)

private def solenoidalL4Component (E : NavierStokesL4Embedding Ω) (i : Fin n) : V →L[ℝ] Y :=
  E.toL4.comp ((PiLp.proj 2 (fun _ : Fin n => H) i).comp (V).subtypeL)

private def solenoidalTransportFromL4 (f : Fin n → Y) : V →L[ℝ] ℝ :=
  -(∑ i : Fin n, ∑ j : Fin n, solenoidalTransportComponent T i j
    ((ContinuousLinearMap.mul ℝ ℝ).holderL μ 4 4 2 (f j) (f i)))

private theorem continuous_solenoidalTransportFromL4 : Continuous (solenoidalTransportFromL4 T) := by
  unfold solenoidalTransportFromL4
  apply Continuous.neg
  refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
  exact (solenoidalTransportComponent T i j).continuous.comp
    ((((ContinuousLinearMap.mul ℝ ℝ).holderL μ 4 4 2).continuous.comp
      (continuous_apply j)).clm_apply (continuous_apply i))

set_option maxHeartbeats 2500000 in
-- Moving the weak derivative to the test exposes the compact L⁴ factors.
private theorem navierStokesSolenoidalNonlinearity_eq_transport (E : NavierStokesL4Embedding Ω)
    (hzero : T.ker ≤ stokesZeroBoundaryVelocity Ω) (u : V) :
    navierStokesSolenoidalNonlinearity T E u =
      solenoidalTransportFromL4 T (fun i => solenoidalL4Component T E i u) := by
  apply ContinuousLinearMap.ext
  intro v
  let v₀ : stokesZeroBoundaryVelocity Ω := ⟨v, hzero v.property.1⟩
  have hs := navierStokesConvection_skew_of_zeroTraceTest E (u : StokesVelocity Ω)
    (u : StokesVelocity Ω) v₀ u.property.2
  change navierStokesConvection Ω E u u v =
    solenoidalTransportFromL4 T (fun i => solenoidalL4Component T E i u) v
  rw [hs, navierStokesConvection_apply]
  simp only [solenoidalTransportFromL4, neg_apply, sum_apply, neg_inj]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  let d := weakDeriv ((v : StokesVelocity Ω) i) (MultiIndexLE.single j)
  let q := (ContinuousLinearMap.mul ℝ ℝ).holderL μ 4 4 2
    (E.toL4 ((u : StokesVelocity Ω) j)) (E.toL4 ((u : StokesVelocity Ω) i))
  change (∫ x, fn ((u : StokesVelocity Ω) j) x * d x * fn ((u : StokesVelocity Ω) i) x ∂μ) =
    ⟪q, d⟫_ℝ
  rw [L2.inner_eq_integral_mul]
  apply integral_congr_ae
  filter_upwards [(ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (r := 2)
    (E.toL4 ((u : StokesVelocity Ω) j)) (E.toL4 ((u : StokesVelocity Ω) i)),
    E.ae_eq ((u : StokesVelocity Ω) j), E.ae_eq ((u : StokesVelocity Ω) i)]
    with x hq hj hi
  change q x = E.toL4 ((u : StokesVelocity Ω) j) x * E.toL4 ((u : StokesVelocity Ω) i) x at hq
  rw [hq, hj, hi, mul_right_comm]

/-- The quadratic residual is continuous and compact on bounded sets if the
scalar Sobolev embedding into L⁴ is compact. Only homogeneous test traces
are needed to move the derivative to the test. -/
theorem navierStokesSolenoidalNonlinearity_continuous_compact (E : NavierStokesL4Embedding Ω)
    (hE : IsCompactOperator E.toL4) (hzero : T.ker ≤ stokesZeroBoundaryVelocity Ω) :
    Continuous (navierStokesSolenoidalNonlinearity T E) ∧
      IsCompactMap (navierStokesSolenoidalNonlinearity T E) univ := by
  let A (i : Fin n) := solenoidalL4Component T E i
  let G := solenoidalTransportFromL4 T
  have hG : Continuous G := continuous_solenoidalTransportFromL4 T
  have hN (u : V) : navierStokesSolenoidalNonlinearity T E u = G (fun i => A i u) :=
    navierStokesSolenoidalNonlinearity_eq_transport T E hzero u
  constructor
  · refine (hG.comp (continuous_pi fun i => (A i).continuous)).congr ?_
    exact fun u => (hN u).symm
  · intro D _ hD
    let K (i : Fin n) := closure (A i '' D)
    have hK (i : Fin n) : IsCompact (K i) := by
      have hi : IsCompactOperator (A i) :=
        hE.comp_clm ((PiLp.proj 2 (fun _ : Fin n => H) i).comp (V).subtypeL)
      exact hi.isCompact_closure_image_of_isVonNBounded
        ((NormedSpace.isVonNBounded_iff ℝ).2 hD)
    apply ((isCompact_univ_pi hK).image hG).closure_of_subset
    rintro _ ⟨u, hu, rfl⟩
    rw [hN]
    refine ⟨fun i => A i u, ?_, rfl⟩
    exact fun i _ => subset_closure (mem_image_of_mem (A i) hu)


end
end ElmanSilvesterWathen.Chapter08
