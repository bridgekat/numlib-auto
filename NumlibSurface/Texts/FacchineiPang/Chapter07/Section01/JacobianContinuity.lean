/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Calculus.FDeriv.LimitingJacobian.ClarkeChain
import Numlib.Analysis.Calculus.FDeriv.LimitingJacobian.Existence
import NumlibSurface.Texts.FacchineiPang.Chapter07.Section01.Clarke

/-!
# Section 7.1. Generalized Jacobian continuity and directional selection
-/

open Filter Metric Set Topology

namespace FacchineiPang.Chapter07

variable {n m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "F" => EuclideanSpace ℝ (Fin m)

/-- **Proposition 7.1.4** of [facchinei2003finite]. The Clarke Jacobian on an
open domain is nonempty, compact and convex and is upper hemicontinuous.
In particular, it contains limits of nearby convergent selections. -/
theorem proposition_7_1_4 {U : Set E} {G : E → F} {a : E}
    (hU : IsOpen U) (ha : a ∈ U) (hG : LocallyLipschitzOn U G) :
    (definition_7_1_1 U G a).Nonempty ∧ Convex ℝ (definition_7_1_1 U G a) ∧
    IsCompact (definition_7_1_1 U G a) ∧
    (∀ ε > 0, ∀ᶠ y in 𝓝 a, definition_7_1_1 U G y ⊆ thickening ε (definition_7_1_1 U G a)) ∧
    ∀ (x : ℕ → E) (A : ℕ → E →L[ℝ] F) (B : E →L[ℝ] F),
      Tendsto x atTop (𝓝 a) → Tendsto A atTop (𝓝 B) →
      (∀ k, A k ∈ definition_7_1_1 U G (x k)) → B ∈ definition_7_1_1 U G a := by
  obtain ⟨K, V, hV, hK⟩ := hG ha
  rw [hU.nhdsWithin_eq ha] at hV
  have hne := limitingJacobianWithin_nonempty_of_lipschitzOnWith hU ha hV hK
  have hc := isCompact_clarkeJacobianWithin_of_lipschitzOnWith (U := U) hV hK
  have he := upperHemicontinuousAt_clarkeJacobianWithin_of_lipschitzOnWith (U := U) hV hK
  refine ⟨hne.mono limitingJacobianWithin_subset_clarkeJacobianWithin, convex_clarkeJacobianWithin,
    hc, ?_, ?_⟩
  · intro ε hε
    have hthick := (upperHemicontinuousAt_iff.mp he) _
      (thickening_mem_nhdsSet (definition_7_1_1 U G a) hε)
    filter_upwards [hthick] with y hy
    exact subset_of_mem_nhdsSet hy
  · intro x A B hx hA hh
    exact he.mem_of_tendsto hc.isClosed hx (Eventually.of_forall hh).frequently hA

/-- **Proposition 7.1.17** of [facchinei2003finite]. Every directional
derivative of a Bouligand differentiable map is realized by an element of
its Clarke Jacobian. -/
theorem proposition_7_1_17 {U : Set E} {G : E → F} {a : E}
    (hU : IsOpen U) (ha : a ∈ U) (hG : BouligandDifferentiableAt G a) (d : E) :
    ∃ A ∈ definition_7_1_1 U G a, bouligandDerivative G a d = A d := by
  obtain ⟨A, hA, hEq⟩ := bouligandDerivative_mem_clarkeJacobian_apply hU ha hG d
  exact ⟨A, hA, hEq.symm⟩

end FacchineiPang.Chapter07
