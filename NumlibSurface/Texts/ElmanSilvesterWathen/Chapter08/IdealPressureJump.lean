/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.MacroelementPressure

/-!
# Elman, Silvester and Wathen, Chapter 8: Ideal Navier–Stokes pressure stabilization

The ideal macroelement pressure jump has the viscosity scaling in Equation (8.57). Its coefficient
and physical $L^2$ forms agree. This material accompanies Chapter 8 of [elman2014finite].
-/

open TopologicalSpace

namespace ElmanSilvesterWathen.Chapter08

noncomputable section

open Chapter01 Chapter03

local notation "V" => FlowSpace 2

variable {Ω : Opens V} {I J : Type*} [Fintype I] [Fintype J]
  {M : PoissonRectangleQ1Mesh Ω I} {R : PoissonRectangleSideRefinement M}

/-- **Equation (8.57)** of [elman2014finite]. The ideal Navier–Stokes
penalty is the Stokes macroelement jump form with viscosity factor
$1/\nu$ and ideal coefficient $1/4$. -/
def idealNavierStokesPressureJump (A : StokesRectangleMacroelementPartition (J := J) M R)
    (ν : ℝ) (p q : I → ℝ) : ℝ :=
  stokesRectangleMacroelementJump A (1 / (4 * ν)) p q

/-- The ideal Navier–Stokes pressure jump vanishes on macroelement constants. -/
theorem idealNavierStokesPressureJump_eq_zero_of_macroconstant
    (A : StokesRectangleMacroelementPartition (J := J) M R)
    (ν : ℝ) (c : J → ℝ) (q : I → ℝ) :
    idealNavierStokesPressureJump A ν (c ∘ A.owner) q = 0 :=
  stokesRectangleMacroelementJump_eq_zero_of_macroconstant A _ c q


/-- **Equation (8.57)** of [elman2014finite] as a continuous bilinear form
on the physical pressures. -/
def idealNavierStokesPressurePenalty
    (A : StokesRectangleMacroelementPartition (J := J) M R) (ν : ℝ) :
    StokesPressure Ω →L[ℝ] StokesPressure Ω →L[ℝ] ℝ :=
  stokesRectangleMacroelementPressureForm A (1 / (4 * ν))

/-- The physical pressure penalty evaluates to the coefficient jump form
on the assembled cellwise constant pressures. -/
theorem idealNavierStokesPressurePenalty_expansion
    (A : StokesRectangleMacroelementPartition (J := J) M R)
    (ν : ℝ) (p q : I → ℝ) :
    idealNavierStokesPressurePenalty A ν (stokesRectanglePZeroExpansion M p)
      (stokesRectanglePZeroExpansion M q) = idealNavierStokesPressureJump A ν p q :=
  stokesRectangleMacroelementPressureForm_expansion A _ p q


end
end ElmanSilvesterWathen.Chapter08
