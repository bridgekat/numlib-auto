/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.FacchineiPang.Chapter02.Section01.ConstructiveDegree
import NumlibSurface.Texts.FacchineiPang.Chapter02.Section01.InjectiveDegreeProduct

/-!
# Injective maps and invariance of domain from the concrete Brouwer degree
-/

open Filter Set Topology

namespace FacchineiPang.Chapter02

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

/-- Proposition 2.1.4 for the concrete Euclidean degree. -/
theorem proposition_2_1_4_concrete {f : E → E} {U : Set E} {p : E}
    (hU : IsOpen U) (hb : Bornology.IsBounded U) (hf : ContinuousOn f (closure U))
    (hi : InjOn f (closure U)) (hp : p ∈ f '' U) :
    (BrouwerDegree.euclidean (Fin n)).value f U p = 1 ∨
      (BrouwerDegree.euclidean (Fin n)).value f U p = -1 :=
  proposition_2_1_4 (BrouwerDegree.euclidean (Fin n))
    (BrouwerDegree.euclidean (Fin n ⊕ Fin n)) hU hb hf hi hp

/-- The everywhere local homeomorphism criterion of Theorem 2.1.10. -/
theorem theorem_2_1_10_concrete (f : E → E) (hf : Continuous f) :
    IsHomeomorph f ↔
      Tendsto (fun x ↦ ‖f x‖) (Bornology.cobounded E) atTop ∧
        ∀ x, IsLocalHomeomorphAtOn univ f x :=
  theorem_2_1_10 (BrouwerDegree.euclidean (Fin n))
    (BrouwerDegree.euclidean (Fin n ⊕ Fin n)) f hf

/-- Theorem 2.1.11, invariance of domain in Euclidean space. -/
theorem theorem_2_1_11_concrete {f : E → E} {U : Set E}
    (hU : IsOpen U) (hf : ContinuousOn f U) (hi : InjOn f U) : IsOpen (f '' U) :=
  theorem_2_1_11 (BrouwerDegree.euclidean (Fin n))
    (BrouwerDegree.euclidean (Fin n ⊕ Fin n)) hU hf hi

end FacchineiPang.Chapter02
