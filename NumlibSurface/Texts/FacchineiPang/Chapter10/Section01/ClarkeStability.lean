/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Complementarity.KKT.ClarkeStability

/-!
# The Clarke nonsingularity characterization at KKT triples
-/

open Complementarity.KKT Numlib.Optimization Set

namespace FacchineiPang.Chapter10

variable {n e m : ℕ}
variable {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {h : Fin e → EuclideanSpace ℝ (Fin n) → ℝ} {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}

local notation "X" => EuclideanSpace ℝ ((Fin n ⊕ Fin e) ⊕ Fin m)

/-- **Theorem 10.1.5** of [facchinei2003finite]. At a KKT triple, extended
strong stability, nonsingularity of the full row model, and nonsingularity
of the actual Clarke Jacobian are equivalent. The endpoint argument
approaches the zero pairs through positive slack. -/
theorem theorem_10_1_5 (hF : ContDiff ℝ 1 F)
    (hh : ∀ j, ContDiff ℝ 2 (h j)) (hg : ∀ i, ContDiff ℝ 2 (g i)) (z : X)
    (hKKT : fischerBurmeisterResidual F h g z = 0) :
    let a := hasExtendedStrongStabilityAt (freeField F h g) (slackField g) z
    let b := ∀ A ∈ fischerBurmeisterModels (freeField F h g) (slackField g) z, IsUnit A
    let c := ∀ A ∈ clarkeJacobianWithin (fischerBurmeisterResidual F h g) univ z, IsUnit A
    (a ↔ b) ∧ (b ↔ c) := by
  have hG := contDiff_freeField hF hh hg
  have hH := contDiff_slackField (e := Fin e) (fun i => (hg i).of_le (by norm_num))
  have hAB : hasExtendedStrongStabilityAt (freeField F h g) (slackField g) z →
      ∀ A ∈ fischerBurmeisterModels (freeField F h g) (slackField g) z, IsUnit A :=
    fun ha _ hA => isUnit_model_of_extendedStrongStabilityAt ha hA
  have hBC : (∀ A ∈ fischerBurmeisterModels (freeField F h g) (slackField g) z, IsUnit A) →
      ∀ A ∈ clarkeJacobianWithin (fischerBurmeisterResidual F h g) univ z, IsUnit A :=
    fun hb A hA => hb A (clarkeJacobianWithin_subset_fischerBurmeisterModels hG hH (mem_univ z) hA)
  have hCA : (∀ A ∈ clarkeJacobianWithin (fischerBurmeisterResidual F h g) univ z, IsUnit A) →
      hasExtendedStrongStabilityAt (freeField F h g) (slackField g) z := by
    intro hc
    exact extendedStrongStabilityAt_of_all_clarke_isUnit hG hH (slackField_replaceMultipliers g)
      (fun i => congrArg (fun x : X => x (Sum.inr i)) hKKT) hc
  exact ⟨⟨hAB, hCA ∘ hBC⟩, ⟨hBC, hAB ∘ hCA⟩⟩

end FacchineiPang.Chapter10
