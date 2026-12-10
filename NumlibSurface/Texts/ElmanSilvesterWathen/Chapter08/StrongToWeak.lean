/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter10.Section01

/-!
# Elman, Silvester and Wathen, Chapter 8: Classical-to-weak steady Navier–Stokes

The viscosity-scaled traction and the weak divergence identity give (8.10)–(8.11) of
[elman2014finite] on the compatible spatial Sobolev representatives. The existing time-slice Green
identity applies with zero acceleration.
-/

open MeasureTheory TopologicalSpace SobolevMultiIndex

namespace ElmanSilvesterWathen.Chapter08

open Chapter03

variable {n : ℕ} (Ω : Opens (FlowSpace n))
local notation "μ" => volume.restrict (Ω : Set (FlowSpace n))

/-- A classical steady solution with compatible spatial Sobolev
representatives satisfies (8.10)–(8.11), with its Dirichlet trace and
homogeneous viscous traction on the natural boundary. -/
theorem isWeakNavierStokes_of_strong {B : BoundaryData Ω} (T : B.TraceFamily)
    (E : NavierStokesL4Embedding Ω)
    {ΓN : Set (FlowSpace n)} {ν : ℝ} {g u f : FlowSpace n → FlowSpace n}
    {p : FlowSpace n → ℝ}
    (h : IsSteadyNavierStokes (StokesSurface.ofBoundaryData B) ΓN ν g u p f)
    (U : Fin n → SobolevEuclidean n 2 2 Ω) (P : SobolevEuclidean n 1 2 Ω)
    (F : Fin n → StokesPressure Ω) (W : StokesBoundaryValues (B.σ.restrict ΓNᶜ))
    (hU : ∀ i, fn (U i) =ᵐ[μ] fun x => u x i) (hP : fn P =ᵐ[μ] p)
    (hF : ∀ i, (F i : FlowSpace n → ℝ) =ᵐ[μ] fun x => f x i)
    (hW : ∀ i, (W i : FlowSpace n → ℝ) =ᵐ[B.σ.restrict ΓNᶜ] fun x => g x i) :
    IsWeakNavierStokes Ω E (stokesBoundaryTrace Ω T ΓNᶜ) W ν F
      (stokesVelocityOfH2 Ω U) (weakDeriv P 0) := by
  let zeroAcceleration : FlowSpace n → FlowSpace n := 0
  have hsteady : IsSteadyNavierStokes (StokesSurface.ofBoundaryData B) ΓN ν g u p
      (fun x => f x - zeroAcceleration x) := by
    simpa only [zeroAcceleration, Pi.zero_apply, sub_zero] using h
  have hz (i : Fin n) :
      ((0 : Fin n → StokesPressure Ω) i : FlowSpace n → ℝ) =ᵐ[μ]
        fun x => zeroAcceleration x i := by
    filter_upwards [Lp.coeFn_zero ℝ 2 μ] with x hx
    exact hx
  simpa only [sub_zero] using
    Chapter10.classicalUnsteadySlice_implies_weak Ω T E hsteady U P 0 F W hU hP hz hF hW

end ElmanSilvesterWathen.Chapter08
