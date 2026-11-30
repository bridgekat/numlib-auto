/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Sobolev.Boundary.GaussGreen.WeakTraceGaussGreen
import NumlibSurface.ElmanSilvesterWathen.Chapter08.SobolevTripleProduct

/-!
# Elman, Silvester and Wathen, Chapter 8: Navier–Stokes convection with a general Sobolev boundary trace

This module accompanies Chapter 8 of [elman2014finite]. The physical boundary flux of the
transported velocity pairing. The normal component and dot product are expanded componentwise.
-/

open EuclideanSpace Filter MeasureTheory SobolevMultiIndex TopologicalSpace
open scoped ENNReal

namespace ElmanSilvesterWathen.Chapter08

open Chapter03

noncomputable section

variable {n : ℕ} {Ω : Opens (FlowSpace n)} {B : BoundaryData Ω}

local notation "V" => FlowSpace n
local notation "U" => StokesVelocity Ω
local notation "μ" => volume.restrict (Ω : Set V)

private theorem integrable_navierStokes_volume_product (E : NavierStokesL4Embedding Ω)
    (u v : SobolevEuclidean n 1 2 Ω) (z : StokesPressure Ω) :
    Integrable (fun x => fn u x * fn v x * z x) μ :=
  (memLp_one_iff_integrable.mp (Lp.memLp (navierStokesL1Product E u v z))).congr
    (navierStokesL1Product_ae_eq E u v z)

/-- The physical boundary flux of the transported velocity pairing.
The normal component and dot product are expanded componentwise. -/
def navierStokesConvectionBoundaryFlux (T : B.TraceFamily) (z u v : U) : ℝ :=
  let tr := T.traceL 2 ENNReal.ofNat_ne_top
  ∑ a : Fin n, ∑ j : Fin n,
    ∫ x, tr (z j) x * tr (u a) x * tr (v a) x * B.ν x j ∂B.σ

/-- Each normal component of the boundary transport product is integrable. -/
theorem integrable_navierStokesConvectionBoundaryFlux_component (T : B.TraceFamily)
    (E : NavierStokesL4Embedding Ω) (hd : SobolevEuclidean.HasSmoothDensity n 2 Ω)
    (z u v : U) (a j : Fin n) :
    let tr := T.traceL 2 ENNReal.ofNat_ne_top
    Integrable (fun x => tr (z j) x * tr (u a) x * tr (v a) x * B.ν x j) B.σ := by
  let w := navierStokesSobolevTripleProduct (B := B) E hd (z j) (u a) (v a)
  have hm : AEStronglyMeasurable (fun x => B.ν x j) B.σ :=
    (EuclideanSpace.proj j).continuous.comp_aestronglyMeasurable B.aestronglyMeasurable_ν
  have hn : MemLp (fun x => B.ν x j) ⊤ B.σ :=
    memLp_top_of_bound hm 1 (B.ae_norm_ν.mono fun x hx =>
      (PiLp.norm_apply_le (B.ν x) j).trans_eq hx)
  let q := T.traceL 1 ENNReal.one_ne_top w
  have h := hn.integrable_mul (Lp.memLp q)
  have hq := navierStokesSobolevTripleProduct_trace T E hd (z j) (u a) (v a)
  refine h.congr ?_
  filter_upwards [hq] with x hx
  change B.ν x j * q x = _
  change q x = _ at hx
  rw [hx, mul_comm]

set_option maxHeartbeats 7000000 in
-- The physical flux, convection, and divergence pairings involve different Sobolev exponents.
/-- The Sobolev form of (8.15) and Problem 8.2 of [elman2014finite],
with the full boundary flux retained for general traces. -/
theorem navierStokesConvection_green_sobolev (T : B.TraceFamily)
    (E : NavierStokesL4Embedding Ω) (hd : SobolevEuclidean.HasSmoothDensity n 2 Ω) (z u v : U) :
    navierStokesConvection Ω E z u v + navierStokesConvection Ω E z v u +
      navierStokesDivergencePairing E z u v = navierStokesConvectionBoundaryFlux T z u v := by
  have hdiv (a : Fin n) :
      (∫ x in (Ω : Set V), fn (u a) x * fn (v a) x * stokesDivergence Ω z x) =
        ∑ j : Fin n, ∫ x in (Ω : Set V), fn (u a) x * fn (v a) x *
          weakDeriv (z j) (MultiIndexLE.single j) x := by
    rw [← integral_finsetSum Finset.univ (fun j _ => integrable_navierStokes_volume_product E
      (u a) (v a) (weakDeriv (z j) (MultiIndexLE.single j)))]
    rw [stokesDivergence_apply]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun j : Fin n =>
      weakDeriv (z j) (MultiIndexLE.single j))] with x hx
    rw [hx, Finset.sum_apply, Finset.mul_sum]
  rw [navierStokesConvection_apply, navierStokesConvection_apply,
    navierStokesDivergencePairing_apply, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  unfold navierStokesConvectionBoundaryFlux
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hdiv a, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  let w := navierStokesSobolevTripleProduct (B := B) E hd (z j) (u a) (v a)
  let dz := weakDeriv (z j) (MultiIndexLE.single j)
  let du := weakDeriv (u a) (MultiIndexLE.single j)
  let dv := weakDeriv (v a) (MultiIndexLE.single j)
  let Z (x : V) := fn (u a) x * fn (v a) x * dz x
  let F (x : V) := fn (z j) x * du x * fn (v a) x
  let G (x : V) := fn (z j) x * dv x * fn (u a) x
  have hZ : Integrable Z μ := integrable_navierStokes_volume_product E (u a) (v a) dz
  have hF : Integrable F μ :=
    (integrable_navierStokes_volume_product E (z j) (v a) du).congr (.of_forall fun x => by
      simp only [F]; ring)
  have hG : Integrable G μ :=
    (integrable_navierStokes_volume_product E (z j) (u a) dv).congr (.of_forall fun x => by
      simp only [G]; ring)
  change (∫ x, F x ∂μ) + (∫ x, G x ∂μ) + (∫ x, Z x ∂μ) = _
  have hsum : (∫ x, F x ∂μ) + (∫ x, G x ∂μ) + (∫ x, Z x ∂μ) =
      ∫ x, weakDeriv w (MultiIndexLE.single j) x ∂μ := by
    calc
      _ = (∫ x, (F + G) x ∂μ) + (∫ x, Z x ∂μ) :=
        congrArg (· + (∫ x, Z x ∂μ)) (integral_add hF hG).symm
      _ = ∫ x, ((F + G) + Z) x ∂μ := (integral_add (hF.add hG) hZ).symm
      _ = _ := ?_
    apply integral_congr_ae
    filter_upwards [navierStokesSobolevTripleProduct_single_ae_eq (B := B) E hd (z j) (u a) (v a) j]
      with x hx
    change (weakDeriv w (MultiIndexLE.single j) : V → ℝ) x = _ at hx
    rw [hx]
    simp only [F, G, Z, dz, du, dv, Pi.add_apply]
    ring
  rw [hsum, T.integral_weakDeriv_eq_trace_normal ENNReal.one_ne_top]
  exact integral_congr_ae ((navierStokesSobolevTripleProduct_trace T E hd (z j) (u a) (v a)).mul
    Filter.EventuallyEq.rfl)

/-- The skew convection form includes one half of the divergence pairing
and subtracts one half of the full boundary flux. -/
theorem navierStokesSkewConvection_corrected_with_flux (T : B.TraceFamily)
    (E : NavierStokesL4Embedding Ω) (hd : SobolevEuclidean.HasSmoothDensity n 2 Ω)
    (z u v : U) :
    navierStokesSkewConvection Ω E z u v =
      navierStokesConvection Ω E z u v + navierStokesDivergencePairing E z u v / 2 -
        navierStokesConvectionBoundaryFlux T z u v / 2 := by
  rw [navierStokesSkewConvection_apply]
  linarith only [navierStokesConvection_green_sobolev T E hd z u v]

/-- For general Sobolev traces and zero net transport flux, the
antisymmetric form adds precisely the half-divergence correction. -/
theorem navierStokesSkewConvection_corrected_sobolev (T : B.TraceFamily)
    (E : NavierStokesL4Embedding Ω) (hd : SobolevEuclidean.HasSmoothDensity n 2 Ω)
    (z u v : U) (hflux : navierStokesConvectionBoundaryFlux T z u v = 0) :
    navierStokesSkewConvection Ω E z u v =
      navierStokesConvection Ω E z u v + navierStokesDivergencePairing E z u v / 2 := by
  calc
    _ = navierStokesConvection Ω E z u v + navierStokesDivergencePairing E z u v / 2 -
        navierStokesConvectionBoundaryFlux T z u v / 2 :=
      navierStokesSkewConvection_corrected_with_flux T E hd z u v
    _ = _ - 0 := congrArg (fun b : ℝ =>
      navierStokesConvection Ω E z u v + navierStokesDivergencePairing E z u v / 2 - b)
      ((congrArg (fun f : ℝ => f / 2) hflux).trans (zero_div _))
    _ = _ := sub_zero _


end
end ElmanSilvesterWathen.Chapter08
