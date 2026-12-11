/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Topology.Degree.InvarianceOfDomain
import NumlibSurface.Texts.FacchineiPang.Chapter02.Section01.GlobalHomeomorphism

/-!
# Injective degree and the open mapping and global inversion theorems
-/

open Filter Set

namespace FacchineiPang.Chapter02

variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
local notation "W" => EuclideanSpace ℝ (ι ⊕ ι)

/-- Proposition 2.1.4. A continuous injection on a bounded open set's
closure has degree $1$ or $-1$ at every target in its interior image. -/
theorem proposition_2_1_4 (d : BrouwerDegree E) (dW : BrouwerDegree W)
    {f : E → E} {U : Set E} {p : E} (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (hf : ContinuousOn f (closure U)) (hi : InjOn f (closure U)) (hp : p ∈ f '' U) :
    d.value f U p = 1 ∨ d.value f U p = -1 := by
  refine d.hasUnitValueOnInjective_of_product_degree dW ⟨hU, hb, hf, ?_⟩ hi hp
  obtain ⟨a, ha, rfl⟩ := hp
  rintro ⟨x, hx, he⟩
  have hxa := hi hx.1 (subset_closure ha) he
  exact hx.2 (hU.interior_eq.symm ▸ hxa.symm ▸ ha)

/-- Theorem 2.1.11. A continuous injection defined on an open subset of
Euclidean space has open image. -/
theorem theorem_2_1_11 (d : BrouwerDegree E) (dW : BrouwerDegree W)
    {f : E → E} {U : Set E} (hU : IsOpen U) (hf : ContinuousOn f U) (hi : InjOn f U) :
    IsOpen (f '' U) := d.isOpen_image_of_injOn_of_product_degree dW hU hf hi

/-- Theorem 2.1.10. A continuous Euclidean self-map is a global
homeomorphism exactly when it is norm-coercive and locally a homeomorphism
onto its image. -/
theorem theorem_2_1_10 {n : ℕ}
    (d : BrouwerDegree (EuclideanSpace ℝ (Fin n)))
    (dW : BrouwerDegree (EuclideanSpace ℝ (Fin n ⊕ Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (hf : Continuous f) :
    IsHomeomorph f ↔
      Tendsto (fun x => ‖f x‖) (Bornology.cobounded (EuclideanSpace ℝ (Fin n))) atTop ∧
        ∀ x, IsLocalHomeomorphAtOn univ f x :=
  theorem_2_1_10_of_open_image f hf fun _ hU hi => theorem_2_1_11 d dW hU hf.continuousOn hi

end FacchineiPang.Chapter02
