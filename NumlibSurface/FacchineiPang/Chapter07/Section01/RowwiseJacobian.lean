/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Numlib.Analysis.Calculus.FDeriv.LimitingJacobian.LinearMap
import NumlibSurface.FacchineiPang.Chapter07.Section01.Clarke

/-!
# Section 7.1. Coordinate rows of a Clarke Jacobian
-/

open Set

namespace FacchineiPang.Chapter07

variable {n m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "F" => EuclideanSpace ℝ (Fin m)

/-- **Proposition 7.1.14** of [facchinei2003finite]. Each row of a
Clarke generalized Jacobian belongs to the scalar Clarke Jacobian of
the corresponding coordinate function. -/
theorem proposition_7_1_14 {U : Set E} {G : E → F} {a : E}
    {A : E →L[ℝ] F} (hA : A ∈ definition_7_1_1 U G a) (i : Fin m) :
    (PiLp.proj 2 (fun _ : Fin m => ℝ) i).comp A ∈
      clarkeJacobianWithin (fun x => G x i) U a :=
  (PiLp.proj 2 (fun _ : Fin m => ℝ) i).comp_mem_clarkeJacobianWithin hA

end FacchineiPang.Chapter07
