/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Topology.Degree.InvarianceOfDomain
import Numlib.Topology.Degree.JacobianConservation
import NumlibSurface.Texts.FacchineiPang.Chapter01.Section05.NormalHomeomorphism

/-!
# Normal-map homeomorphisms in finite dimensions
-/

open Set

namespace FacchineiPang.Chapter01

variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
local notation "W" => EuclideanSpace ℝ (ι ⊕ ι)

/-- Proposition 1.5.11 with the continuity needed for the converse. A normal
map is a homeomorphism exactly when all constant translations of the field
give variational inequalities with unique solutions. -/
theorem proposition_1_5_11 (d : BrouwerDegree E) (dW : BrouwerDegree W)
    {K : Set E} {F : E → E} (hK : K.Nonempty) (hcl : IsClosed K) (hc : Convex ℝ K)
    (hf : ContinuousOn F K) :
    IsHomeomorph (variationalInequalityNormalMap K F) ↔
      ∀ q, ∃! x, IsVariationalInequalitySolution (fun y => q + F y) 0 0 K x := by
  refine proposition_1_5_11_of_open_image hK hcl hc hf fun hcon hinj U hU => ?_
  exact d.isOpen_image_of_injOn_of_product_degree dW hU hcon.continuousOn hinj.injOn

/-- Proposition 1.5.11 for operators continuous on the feasible set, using the
concrete Brouwer degree in finite dimensions. -/
theorem proposition_1_5_11_concrete
    {K : Set E} {F : E → E} (hK : K.Nonempty) (hcl : IsClosed K) (hc : Convex ℝ K)
    (hf : ContinuousOn F K) :
    IsHomeomorph (variationalInequalityNormalMap K F) ↔
      ∀ q, ∃! x, IsVariationalInequalitySolution (fun y => q + F y) 0 0 K x :=
  proposition_1_5_11 (BrouwerDegree.euclidean ι) (BrouwerDegree.euclidean (ι ⊕ ι)) hK hcl hc hf

end FacchineiPang.Chapter01
