/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Numlib.Analysis.Calculus.FDeriv.LimitingJacobian.Scalar
import NumlibSurface.Texts.FacchineiPang.Chapter07.Section01.Clarke

/-!
# Section 7.1. Coordinate rows of a Clarke Jacobian
-/

open Optimization Set
open scoped NNReal RealInnerProductSpace Topology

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

/-- **Proposition 7.1.14** expressed in terms of the scalar Clarke gradients.
Each row is the Riesz representation of a corresponding scalar subgradient. -/
theorem proposition_7_1_14_clarkeSubgradient {U W : Set E} {G : E → F} {a : E} {K : NNReal}
    (hU : IsOpen U) (ha : a ∈ U) (hW : W ∈ 𝓝 a) (hG : LipschitzOnWith K G W)
    {A : E →L[ℝ] F} (hA : A ∈ definition_7_1_1 U G a) (i : Fin m) :
    ∃ ξ ∈ clarkeSubgradient (fun x => G x i) a, ∀ d, (A d) i = ⟪ξ, d⟫ := by
  let L : F →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin m => ℝ) i
  have h := proposition_7_1_14 hA i
  change L.comp A ∈ clarkeJacobianWithin (L ∘ G) U a at h
  rw [clarkeJacobianWithin_eq_toDual_image_clarkeSubgradient hU ha hW
    (L.lipschitzWith.comp_lipschitzOnWith hG)] at h
  obtain ⟨ξ, hξ, hrow⟩ := h
  exact ⟨ξ, hξ, fun d => (congrArg (fun B : E →L[ℝ] ℝ => B d) hrow).symm⟩

end FacchineiPang.Chapter07
