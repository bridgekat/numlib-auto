/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Complementarity.Merit.MonotoneClarke
import Numlib.Analysis.Variational.Inequality.Complementarity.Connectedness
import Mathlib.Analysis.Convex.Topology

/-!
# Clarke stationarity of monotone complementarity on the orthant

Source: [facchinei2003finite], Volume II, Exercise 9.5.4, printed page 878.
-/

open Complementarity Set

namespace FacchineiPang.Chapter09

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

/-- Exercise 9.5.4. On the boundary, the merit's limiting derivatives
are taken from the interior of the orthant where monotonicity holds.
The locally Lipschitz ambient field represents the given field on the
orthant. -/
theorem exercise_9_5_4 {F : E → E} (hF : LocallyLipschitz F)
    (hM : IsMonotoneOperatorOn F (nonnegOrthant (Fin n))) {x : E}
    (hx : x ∈ nonnegOrthant (Fin n)) :
    0 ∈ clarkeJacobianWithin (fischerBurmeisterMerit F) (interior (nonnegOrthant (Fin n))) x ↔
      IsNonlinearSolution F x := by
  let K := nonnegOrthant (Fin n)
  have hc : Convex ℝ K := (nonnegOrthantCone (Fin n) : ConvexCone ℝ E).convex
  let U : Set E := ⋂ i : Fin n, {y : E | 0 < y i}
  have hU : IsOpen U :=
    isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const (PiLp.continuous_apply 2 _ i)
  have hUK : U ⊆ K := by
    intro y hy i
    exact (mem_iInter.mp hy i).le
  have hUn : U.Nonempty := ⟨WithLp.toLp 2 (fun _ : Fin n ↦ (1 : ℝ)),
    mem_iInter.mpr fun _ ↦ by
      change (0 : ℝ) < 1
      exact zero_lt_one⟩
  have hKi : (interior K).Nonempty := hUn.mono (interior_maximal hUK hU)
  have hxcl : x ∈ closure (interior K) := by
    rw [hc.closure_interior_eq_closure_of_nonempty_interior hKi]
    exact subset_closure hx
  have hMi : IsMonotoneOperatorOn F (interior K) :=
    isMonotoneOperatorOn_iff.mpr fun u hu v hv ↦
      (isMonotoneOperatorOn_iff.mp hM) (interior_subset hu) (interior_subset hv)
  exact zero_mem_clarkeJacobianWithin_fischerBurmeisterMerit_iff hF isOpen_interior hMi hxcl

end FacchineiPang.Chapter09
