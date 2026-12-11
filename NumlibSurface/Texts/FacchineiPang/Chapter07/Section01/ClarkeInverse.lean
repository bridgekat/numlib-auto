/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Calculus.FDeriv.LimitingJacobian.Inverse
import NumlibSurface.Texts.FacchineiPang.Chapter07.Section01.Clarke

/-!
# Section 7.1. The Clarke inverse function theorem
-/

open Metric Set Topology
open scoped NNReal

namespace FacchineiPang.Chapter07

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

/-- **Proposition 7.1.19** of [facchinei2003finite]. A locally Lipschitz map
with nonsingular Clarke Jacobians at the base point is a locally Lipschitz
homeomorphism there. -/
theorem proposition_7_1_19 {U W : Set E} {G : E → E} {a : E} {K : NNReal}
    (hU : IsOpen U) (ha : a ∈ U) (hW : W ∈ 𝓝 a) (hLip : LipschitzOnWith K G W)
    (hInv : ∀ A ∈ definition_7_1_1 U G a, Function.Injective A) :
    IsLocallyLipschitzHomeomorphAtOn U G a := by
  obtain ⟨r, hr, C, hC, hsub, hdist, _⟩ :=
    exists_lipschitz_inverse_ball_of_clarkeJacobianWithin hU ha hW hLip hInv
  refine ⟨ball a r, hsub.trans inter_subset_left, isOpen_ball, mem_ball_self hr,
    K, ⟨C, hC.le⟩, hLip.mono (hsub.trans inter_subset_right), ?_⟩
  exact AntilipschitzWith.of_le_mul_dist fun x y => hdist x x.property y y.property

end FacchineiPang.Chapter07
