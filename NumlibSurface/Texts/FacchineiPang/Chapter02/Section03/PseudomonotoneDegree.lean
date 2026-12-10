/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.PseudomonotoneDegree
import NumlibSurface.Texts.FacchineiPang.Chapter02.Section02

/-!
# The degree of a pseudomonotone variational inequality
-/

open Bornology Set FacchineiPang.Chapter01

namespace FacchineiPang.Chapter02

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

/-- **Proposition 2.3.17** of [facchinei2003finite]. If the solutions of a
pseudomonotone VI are nonempty and bounded, the natural map has degree one on
every enclosing bounded open set with closure in the field's domain. -/
theorem proposition_2_3_17 (d : BrouwerDegree E) {K D U : Set E} {F : E → E}
    (hcl : IsClosed K) (hK : Convex ℝ K) (_hD : IsOpen D) (hKD : K ⊆ D)
    (hF : ContinuousOn F (closure D)) (hP : IsPseudoMonotoneOn F K)
    (hne : (solutionSet K F).Nonempty)
    (ho : IsOpen U) (hb : IsBounded U) (hU : closure U ⊆ closure D)
    (hcover : solutionSet K F ⊆ U) :
    BrouwerDegree.Admissible (variationalInequalityNaturalMap K F) U 0 ∧
      d.value (variationalInequalityNaturalMap K F) U 0 = 1 := by
  have hDne : (closure D).Nonempty := by
    obtain ⟨x, hx⟩ := hne
    exact ⟨x, subset_closure (hKD (isVariationalInequalitySolution_zero_zero_iff.mp hx).1)⟩
  obtain ⟨G, hG⟩ := lemma_2_2_2 isClosed_closure hDne
    ⟨_, continuousOn_iff_continuous_domRestrict.mp hF⟩
  have hFG : EqOn (G : E → E) F (closure D) := fun x hx => hG ⟨x, hx⟩
  have hEq (x : E) (hx : x ∈ K) : G x = F x := hFG (subset_closure (hKD hx))
  have hPG : IsPseudoMonotoneOn G K := by
    intro x hx y hy htest
    simp only [hEq x hx, hEq y hy] at htest ⊢
    exact hP hx hy htest
  have hsol : solutionSet K G = solutionSet K F := by
    ext x
    change IsVariationalInequalitySolution G 0 0 K x ↔ IsVariationalInequalitySolution F 0 0 K x
    simp only [isVariationalInequalitySolution_zero_zero_iff]
    exact and_congr_right fun hx => by rw [hEq x hx]
  have hGne : (solutionSet K G).Nonempty := hsol.symm ▸ hne
  have hGcover : solutionSet K G ⊆ U := hsol.symm ▸ hcover
  obtain ⟨hadG, hdegG⟩ := admissible_and_naturalMap_value_eq_one_of_pseudomonotone
    d hcl hK G.continuous hPG hGne ho hb hGcover
  have hmaps : EqOn (variationalInequalityNaturalMap K G)
      (variationalInequalityNaturalMap K F) (closure U) := by
    intro x hx
    rw [variationalInequalityNaturalMap, variationalInequalityNaturalMap, hFG (hU hx)]
  have had : BrouwerDegree.Admissible (variationalInequalityNaturalMap K F) U 0 := by
    refine ⟨ho, hb, hadG.2.2.1.congr hmaps.symm, ?_⟩
    rintro ⟨x, hx, he⟩
    exact hadG.2.2.2 ⟨x, hx, (hmaps (frontier_subset_closure hx)).trans he⟩
  exact ⟨had, (d.congr hadG had hmaps).symm.trans hdegG⟩

end FacchineiPang.Chapter02
