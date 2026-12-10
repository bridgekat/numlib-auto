/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Topology.Degree.RealInjective

/-!
# The degree of a continuous injection in one dimension
-/

open Bornology Set

namespace FacchineiPang.Chapter02

local notation "E" => EuclideanSpace ℝ (Fin 1)

/-- **Proposition 2.1.4** of [facchinei2003finite] in dimension one.
Injectivity on the closure separates the interior target from the
boundary image. -/
theorem proposition_2_1_4_euclidean_one (d : BrouwerDegree E) {f : E → E}
    {Ω : Set E} {p : E} (ho : IsOpen Ω) (hB : IsBounded Ω) (hcont : ContinuousOn f (closure Ω))
    (hinj : InjOn f (closure Ω)) (hp : p ∈ f '' Ω) :
    d.value f Ω p = 1 ∨ d.value f Ω p = -1 := by
  have hb : p ∉ f '' frontier Ω := by
    rintro ⟨y, hy, hyp⟩
    obtain ⟨x, hx, hxp⟩ := hp
    rw [ho.frontier_eq] at hy
    have he : y = x := hinj hy.1 (subset_closure hx) (hyp.trans hxp.symm)
    exact hy.2 (he.symm ▸ hx)
  exact d.hasUnitValueOnInjective_euclidean_one ⟨ho, hB, hcont, hb⟩ hinj hp

end FacchineiPang.Chapter02
