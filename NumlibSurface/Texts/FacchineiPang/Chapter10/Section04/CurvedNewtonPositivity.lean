/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Gap.StrictNewtonPositivity
import NumlibSurface.Texts.FacchineiPang.Chapter03.Section04

/-!
# A strongly nondegenerate solution has a positive definite D-gap model
-/

open Constrained Set

namespace FacchineiPang.Chapter10

variable {n m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

/-- **Proposition 10.4.6(c)** of [facchinei2003finite]. Strong nondegeneracy
and positive definiteness of the field Jacobian give a singleton family of
symmetric positive definite D-gap gradient models. At a curved constraint
the projector models use the scaled multipliers for their respective weights. -/
theorem proposition_10_4_6_c {g : Fin m → E → ℝ} {F : E → E}
    (hg : ∀ j, ContDiff ℝ 2 (g j)) (hcv : ∀ j, ConvexOn ℝ univ (g j))
    (_hF : ContDiff ℝ 1 F) {x : E} {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (_hCRCQ : IsInequalityCRCQPoint g x)
    (hSN : Chapter03.IsStronglyNondegenerate g F x)
    (hD : (fderiv ℝ F x : E →ₗ[ℝ] E).IsCoercive) :
    ∃ M : E →L[ℝ] E, DGap.gradientNewtonModels hg hcv F a b x = {M} ∧
      (M : E →ₗ[ℝ] E).IsSymmetricCoercive := by
  classical
  have hx₀ : Chapter01.definition_1_1_1 (Chapter03.equation_3_4_1 g) F x := hSN.1.1
  have hactive := ((Chapter03.proposition_3_4_4 hcv
    (fun j => (hg j).differentiable (by decide) x) hx₀).mp hSN).1
  have he : Chapter03.equation_3_4_1 g = inequalityFeasible g := by
    ext z
    simp [Chapter03.equation_3_4_1, Chapter01.equation_1_3_4, inequalityFeasible, mem_feasible]
  have hx : IsVariationalInequalitySolution F 0 0 (inequalityFeasible g) x := he ▸ hx₀
  obtain ⟨l, hl⟩ := hSN.2.1
  have hL (i : Fin m) (hi : i ∈ activeSet g x) : 0 < l i := by
    simpa only [mem_activeSet.mp hi, sub_zero] using hSN.2.2 l hl i
  let J := Finset.univ.filter fun j => j ∈ activeSet g x
  have hJ : (J : Set (Fin m)) = activeSet g x := by ext i; simp [J]
  have hI : LinearIndependent ℝ (fun j : J => gradient (g j) x) := by
    let e (j : J) : activeSet g x := ⟨j.1, (hJ ▸ j.2)⟩
    exact hactive.comp e (fun _ _ h =>
      Subtype.ext (congrArg (fun j : activeSet g x => (j : Fin m)) h))
  let lJ : EuclideanSpace ℝ J := WithLp.toLp 2 fun j => l j
  have hstat : supportedGradientMap g J x lJ = -F x := by
    have h := (isVIKKTPoint_iff.mp hl).2.1
    simp only [vectorLagrangian, Finset.univ_eq_empty, Finset.sum_empty, add_zero] at h
    rw [supportedGradientMap_apply]
    change (∑ j : J, l j • gradient (g j) x) = _
    refine (Finset.sum_coe_sort J (fun j => l j • gradient (g j) x)).trans ?_
    refine (Finset.sum_subset (Finset.subset_univ J) (fun i _ hi => ?_)).trans
      (eq_neg_of_add_eq_zero_right h)
    have hnot : i ∉ activeSet g x := by rwa [← hJ]
    rw [hl.eq_zero_of_notMem_activeSet hnot, zero_smul]
  exact DGap.gradientNewtonModels_eq_singleton_of_strictMultiplier hg hcv ha hab hx J hJ
    hI lJ (fun j => hL j (hJ ▸ j.2)) hstat hD

end FacchineiPang.Chapter10
