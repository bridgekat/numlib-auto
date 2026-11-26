/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter08.SobolevConvectionFlux

/-! # Nonnegative Sobolev convection at a natural outlet -/

namespace ElmanSilvesterWathen.Chapter08

open Chapter01 Chapter03 Filter MeasureTheory Set TopologicalSpace

noncomputable section

variable {n : ℕ} {Ω : Opens (FlowSpace n)} {B : BoundaryData Ω}

local notation "U" => StokesVelocity Ω

/-- The normal component of the physical Sobolev velocity trace. -/
def navierStokesNormalWindTrace (T : B.TraceFamily) (z : U) (x : FlowSpace n) : ℝ :=
  ∑ j : Fin n, T.traceL 2 ENNReal.ofNat_ne_top (z j) x * B.ν x j

set_option maxHeartbeats 1800000 in
-- The essential trace kills the flux on Γ; the normal wind controls its complement.
/-- The physical advective Oseen form is nonnegative on homogeneous
essential velocities when the Sobolev wind is weakly divergence-free
and has nonnegative normal trace on the natural boundary. -/
theorem navierStokesConvection_self_nonneg_of_outflow
    (T : B.TraceFamily) (E : NavierStokesL4Embedding Ω)
    (hd : SobolevEuclidean.HasSmoothDensity n 2 Ω)
    {Γ : Set (FlowSpace n)} (hΓ : MeasurableSet Γ) (z u : U)
    (hz : stokesDivergence Ω z = 0)
    (hu : stokesBoundaryTrace Ω T Γ u = 0)
    (hN : ∀ᵐ x ∂B.σ.restrict Γᶜ, 0 ≤ navierStokesNormalWindTrace T z x) :
    0 ≤ navierStokesConvection Ω E z u u := by
  let tr := T.traceL 2 ENNReal.ofNat_ne_top
  have hflux : 0 ≤ navierStokesConvectionBoundaryFlux T z u u := by
    unfold navierStokesConvectionBoundaryFlux
    refine Finset.sum_nonneg fun a _ => ?_
    rw [← integral_finsetSum Finset.univ (fun j _ =>
      integrable_navierStokesConvectionBoundaryFlux_component T E hd z u u a j)]
    apply integral_nonneg_of_ae
    have htrace : poissonBoundaryTrace T Γ (u a) = 0 := by
      have ht := congrArg (fun g : StokesBoundaryValues (B.σ.restrict Γ) => g a) hu
      rwa [stokesBoundaryTrace_apply, PiLp.zero_apply] at ht
    have hzero : ∀ᵐ x ∂B.σ.restrict Γ, tr (u a) x = 0 := by
      have he := poissonBoundaryTrace_ae_eq T Γ (u a)
      rw [htrace] at he
      exact he.symm.trans (Lp.coeFn_zero ..)
    filter_upwards [(ae_restrict_iff' hΓ).mp hzero,
      (ae_restrict_iff' hΓ.compl).mp hN] with x hx hnx
    have he : (∑ j : Fin n, tr (z j) x * tr (u a) x * tr (u a) x * B.ν x j) =
        (tr (u a) x) ^ 2 * navierStokesNormalWindTrace T z x := by
      simp only [navierStokesNormalWindTrace, Finset.mul_sum, tr]
      exact Finset.sum_congr rfl fun j _ => by ring
    change 0 ≤ ∑ j : Fin n, tr (z j) x * tr (u a) x * tr (u a) x * B.ν x j
    rw [he]
    by_cases hins : x ∈ Γ
    · rw [hx hins, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul]
    · exact mul_nonneg (sq_nonneg _) (hnx hins)
  have h := navierStokesConvection_green_sobolev T E hd z u u
  simp only [navierStokesDivergencePairing, hz, inner_zero_right, Finset.sum_const_zero,
    add_zero] at h
  linarith only [h, hflux]

end

end ElmanSilvesterWathen.Chapter08
