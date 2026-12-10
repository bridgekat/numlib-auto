/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.Section02
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.Section02

/-!
# Elman, Silvester and Wathen, Chapter 3: Stokes cell volume and traction residuals

This module accompanies Chapter 3 of [elman2014finite]. The volume residuals in (3.141)–(3.143) of
[elman2014finite]. The momentum residual is the weak cell Laplacian minus the pressure gradient and
the continuity residual is the weak cell divergence.
-/

open MeasureTheory SobolevMultiIndex TopologicalSpace
open scoped ENNReal InnerProductSpace RealInnerProductSpace

namespace ElmanSilvesterWathen.Chapter03

noncomputable section

variable {n : ℕ} {T : Opens (FlowSpace n)}
local notation "H₁" => SobolevEuclidean n 1 2 T
local notation "H₂" => SobolevEuclidean n 2 2 T
local notation "p₂" => ENNReal.ofNat_ne_top (n := 2)

/-- The volume residuals in (3.141)–(3.143) of [elman2014finite].
The momentum residual is the weak cell Laplacian minus the pressure
gradient and the continuity residual is the weak cell divergence. -/
def stokesAposterioriResiduals (u : Fin n → H₂) (p : H₁) :
    (Fin n → StokesPressure T) × StokesPressure T :=
  (fun i => sobolevLaplacianL T (u i) - weakDeriv p (MultiIndexLE.single i),
    stokesDivergence T (stokesVelocityOfH2 T u))

/-- The outward stress component is the viscous normal derivative
minus pressure times the corresponding component of the outward normal. -/
def stokesOutwardTraction {B : BoundaryData T} (tr : B.TraceFamily)
    (ν : ℝ) (u : Fin n → H₂) (p : H₁) (i : Fin n) : Lp ℝ 2 B.σ :=
  ν • (tr.memLp_normalTrace (u i)).toLp (tr.normalTrace (u i)) -
    B.mulNormalL 2 i (tr.traceL 2 p₂ p)

/-- The boundary function representing the outward traction. -/
theorem stokesOutwardTraction_ae_eq {B : BoundaryData T} (tr : B.TraceFamily)
    (ν : ℝ) (u : Fin n → H₂) (p : H₁) (i : Fin n) :
    (stokesOutwardTraction tr ν u p i : FlowSpace n → ℝ) =ᵐ[B.σ]
      fun x => ν * tr.normalTrace (u i) x - tr.traceL 2 p₂ p x * B.ν x i := by
  let q := (tr.memLp_normalTrace (u i)).toLp (tr.normalTrace (u i))
  let r := B.mulNormalL 2 i (tr.traceL 2 p₂ p)
  filter_upwards [Lp.coeFn_sub (ν • q) r, Lp.coeFn_smul ν q,
    (tr.memLp_normalTrace (u i)).coeFn_toLp, B.coeFn_mulNormalL 2 i (tr.traceL 2 p₂ p)]
    with x hsub hsmul hq hr
  change (ν • q - r) x = _
  rw [hsub, Pi.sub_apply, hsmul, Pi.smul_apply, smul_eq_mul, show q x = _ from hq,
    show r x = _ from hr, mul_comm (B.ν x i)]

set_option maxHeartbeats 800000 in
-- The two Green formulas identify the traces and weak derivatives of each component.
/-- Integration by parts for a cell's viscous and pressure terms,
with the outward traction paired against the actual Sobolev trace. -/
theorem stokesCell_viscous_pressure_green {B : BoundaryData T} (tr : B.TraceFamily)
    (ν : ℝ) (u : Fin n → H₂) (p v : H₁) (i : Fin n) :
    -ν * Elliptic.dirichletForm T (stokesVelocityOfH2 T u i) v +
        ⟪weakDeriv p 0, weakDeriv v (MultiIndexLE.single i)⟫_ℝ =
      Elliptic.load T (ν • sobolevLaplacianL T (u i) - weakDeriv p (MultiIndexLE.single i)) v -
        ⟪stokesOutwardTraction tr ν u p i, tr.traceL 2 p₂ v⟫_ℝ := by
  have hu := Chapter01.greenPoisson_h2 tr (u i) v
  simp only [Chapter01.poissonWeakLoad_apply, Elliptic.load_apply_inner, inner_neg_left] at hu
  change Elliptic.dirichletForm T (stokesVelocityOfH2 T u i) v = _ at hu
  have hp : Elliptic.load T (weakDeriv p (MultiIndexLE.single i)) v +
      ⟪weakDeriv p 0, weakDeriv v (MultiIndexLE.single i)⟫_ℝ =
      ⟪B.mulNormalL 2 i (tr.traceL 2 p₂ p), tr.traceL 2 p₂ v⟫_ℝ := by
    rw [Elliptic.load_apply, L2.inner_eq_integral_mul, L2.inner_eq_integral_mul]
    refine (tr.green 2 2 p₂ p₂ p v i).trans (integral_congr_ae ?_)
    filter_upwards [B.coeFn_mulNormalL 2 i (tr.traceL 2 p₂ p)] with x hx
    rw [hx]
    ring
  simp only [stokesOutwardTraction, Elliptic.load_apply_inner, inner_sub_left,
    real_inner_smul_left] at hp ⊢
  linear_combination -ν * hu + hp

/-- Equation (3.141) for a single Sobolev cell and velocity component. -/
theorem stokesCell_residual_green {B : BoundaryData T} (tr : B.TraceFamily)
    (u : Fin n → H₂) (p v : H₁) (i : Fin n) :
    -Elliptic.dirichletForm T (stokesVelocityOfH2 T u i) v +
        ⟪weakDeriv p 0, weakDeriv v (MultiIndexLE.single i)⟫_ℝ =
      Elliptic.load T ((stokesAposterioriResiduals u p).1 i) v -
        ⟪stokesOutwardTraction tr 1 u p i, tr.traceL 2 p₂ v⟫_ℝ := by
  simpa only [one_smul, neg_mul, one_mul, stokesAposterioriResiduals] using
    stokesCell_viscous_pressure_green tr 1 u p v i

/-- A shared face assigns half of the sum of the two outward stress
traces to each cell. Opposite normals turn the sum into the stress jump. -/
def stokesInteriorStressResidual {E : Type*} (tractionT tractionS : E → ℝ) : E → ℝ :=
  fun x => (tractionT x + tractionS x) / 2

/-- The exterior natural residual is the prescribed stress minus the
computed outward stress in (3.142). -/
def stokesNaturalStressResidual {E : Type*} (prescribed computed : E → ℝ) : E → ℝ :=
  prescribed - computed

/-- The two half-jump contributions recover the combined outward stresses. -/
theorem stokesInteriorStressResidual_add_flip {E : Type*} (t s : E → ℝ) (x : E) :
    stokesInteriorStressResidual t s x + stokesInteriorStressResidual s t x = t x + s x := by
  unfold stokesInteriorStressResidual
  ring

end
end ElmanSilvesterWathen.Chapter03
