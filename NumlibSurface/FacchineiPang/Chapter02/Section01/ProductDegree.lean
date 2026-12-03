/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Topology.Degree.Product

/-!
# The Cartesian product property of degree
-/

open Set

namespace FacchineiPang.Chapter02

/-- Proposition 2.1.3(h). The product degree is admissible and factors as the
product of the degrees in the two coordinate spaces. -/
theorem proposition_2_1_3_h {ι κ : Type*} [Fintype ι] [Fintype κ]
    (d₁ : BrouwerDegree (EuclideanSpace ℝ ι)) (d₂ : BrouwerDegree (EuclideanSpace ℝ κ))
    (d : BrouwerDegree (EuclideanSpace ℝ (ι ⊕ κ)))
    {f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {g : EuclideanSpace ℝ κ → EuclideanSpace ℝ κ}
    {U : Set (EuclideanSpace ℝ ι)} {V : Set (EuclideanSpace ℝ κ)}
    {p : EuclideanSpace ℝ ι} {q : EuclideanSpace ℝ κ}
    (hf : BrouwerDegree.Admissible f U p) (hg : BrouwerDegree.Admissible g V q) :
    let e := EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := ι) (κ := κ)
    let H := fun x => e.symm (Prod.map f g (e x))
    let D := e ⁻¹' (U ×ˢ V)
    let z := e.symm (p, q)
    BrouwerDegree.Admissible H D z ∧ d.value H D z = d₁.value f U p * d₂.value g V q :=
  ⟨hf.euclideanProdMap hg, BrouwerDegree.value_prodMap d₁ d₂ d hf hg⟩

end FacchineiPang.Chapter02
