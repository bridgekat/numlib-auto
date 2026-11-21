/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter08.SobolevConvectionFlux
import NumlibSurface.ElmanSilvesterWathen.Chapter10.UnsteadyEnergy

/-! # Kinetic-energy convection at a Sobolev open boundary -/

open MeasureTheory SobolevMultiIndex TopologicalSpace
open scoped ENNReal InnerProductSpace

namespace ElmanSilvesterWathen.Chapter10

open Chapter03 Chapter08

noncomputable section

variable {d : ℕ} {Ω : Opens (FlowSpace d)} {B : BoundaryData Ω}

private theorem diagonalBoundaryFlux_eq_integral (T : B.TraceFamily)
    (E : NavierStokesL4Embedding Ω) (hd : SobolevEuclidean.HasSmoothDensity d 2 Ω)
    (z v : StokesVelocity Ω) :
    let tr := T.traceL 2 ENNReal.ofNat_ne_top
    navierStokesConvectionBoundaryFlux T z v v =
      ∫ x, (∑ a : Fin d, (tr (v a) x) ^ 2) *
        (∑ j : Fin d, tr (z j) x * B.ν x j) ∂B.σ := by
  let tr := T.traceL 2 ENNReal.ofNat_ne_top
  let F (a j : Fin d) (x : FlowSpace d) := tr (z j) x * tr (v a) x * tr (v a) x * B.ν x j
  have hInt (a j : Fin d) : Integrable (F a j) B.σ :=
    integrable_navierStokesConvectionBoundaryFlux_component T E hd z v v a j
  change (∑ a, ∑ j, ∫ x, F a j x ∂B.σ) = _
  have hEq (a : Fin d) : (∑ j, ∫ x, F a j x ∂B.σ) = ∫ x, (∑ j, F a j x) ∂B.σ :=
    (integral_finsetSum Finset.univ fun j _ => hInt a j).symm
  simp only [hEq]
  rw [← integral_finsetSum Finset.univ
    (fun a _ => integrable_finsetSum Finset.univ (fun j _ => hInt a j))]
  apply integral_congr_ae
  filter_upwards [] with x
  change (∑ a, ∑ j, F a j x) =
    (∑ a : Fin d, (tr (v a) x) ^ 2) * (∑ j : Fin d, tr (z j) x * B.ν x j)
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by dsimp [F]; ring

set_option maxHeartbeats 1200000 in
-- The scalar identity passes through the nested weak divergence and flux forms.
/-- **Equations (10.11) and (10.29)** of [elman2014finite]. The diagonal
transport term for a weakly solenoidal $H^1$ wind is the outward kinetic
flux. The volume embedding into $L^4$ and the bounded $W^{1,1}$ and
$H^1$ traces suffice for the flux, including at an open boundary. -/
theorem unsteady_sobolev_kinetic_flux (T : B.TraceFamily)
    (E : NavierStokesL4Embedding Ω) (hd : SobolevEuclidean.HasSmoothDensity d 2 Ω)
    (z v : StokesVelocity Ω) (hz : stokesDivergence Ω z = 0) :
    let tr := T.traceL 2 ENNReal.ofNat_ne_top
    navierStokesConvection Ω E z v v =
      (∫ x, (∑ a : Fin d, (tr (v a) x) ^ 2) *
        (∑ j : Fin d, tr (z j) x * B.ν x j) ∂B.σ) / 2 := by
  have hz' : navierStokesDivergencePairing E z v v = 0 := by
    unfold navierStokesDivergencePairing
    simp only [hz, inner_zero_right, Finset.sum_const_zero]
  calc
    _ = navierStokesConvectionBoundaryFlux T z v v / 2 := by
      have h := navierStokesConvection_green_sobolev T E hd z v v
      rw [hz', add_zero] at h
      linarith only [h]
    _ = _ := congrArg (fun f : ℝ => f / 2) (diagonalBoundaryFlux_eq_integral T E hd z v)


end
end ElmanSilvesterWathen.Chapter10
