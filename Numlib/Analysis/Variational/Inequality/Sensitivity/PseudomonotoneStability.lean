/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Dual
import Numlib.Analysis.Variational.Inequality.Sensitivity.RadialPerturbation
import Numlib.Analysis.Variational.Inequality.Sensitivity.StrongStability

/-!
# Pointwise stability for pseudomonotone variational inequalities
-/

open Metric Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {K : Set E} {F : E → E} {a : E}

/-- An isolated semiregular solution of a continuous pseudomonotone VI
is the unique solution and is stable. The radial homotopy gives existence
after local perturbations. -/
theorem IsVISemiregularSolution.unique_and_isVIStableSolution_of_isPseudoMonotoneOn
    (h : IsVISemiregularSolution K F a) (hcl : IsClosed K) (hK : Convex ℝ K)
    (hF : Continuous F) (hP : IsPseudoMonotoneOn F K) :
    {x | IsVariationalInequalitySolution F 0 0 K x} = {a} ∧ IsVIStableSolution K F a := by
  let S := {x | IsVariationalInequalitySolution F 0 0 K x}
  have ha : a ∈ S := h.1
  have haK := (isVariationalInequalitySolution_zero_zero_iff.mp ha).1
  obtain ⟨R, hR, hiso⟩ := Metric.eventually_nhds_iff_ball.mp
    h.eventually_eq_of_isVariationalInequalitySolution
  have hSconv : Convex ℝ S :=
    convex_setOf_isVariationalInequalitySolution_of_pseudoMonotone hK hF.continuousOn hP
  have hS : S = {a} := by
    refine Subset.antisymm ?_ (singleton_subset_iff.mpr ha)
    intro x hx
    by_contra hxa
    have ho : IsOpen ({a} : Set E)ᶜ := isClosed_singleton.isOpen_compl
    have hcover : S ⊆ ball a R ∪ ({a} : Set E)ᶜ := by
      intro y _
      by_cases hya : y = a
      · exact Or.inl (hya.symm ▸ mem_ball_self hR)
      · exact Or.inr fun hy => hya (mem_singleton_iff.mp hy)
    obtain ⟨y, hy, hyU, hyV⟩ := hSconv.isPreconnected _ _ isOpen_ball ho hcover
      ⟨a, ha, mem_ball_self hR⟩ ⟨x, hx, hxa⟩
    exact hyV (mem_singleton_iff.mpr (hiso y hyU hy))
  refine ⟨hS, (isVISemistableSolution_iff_isVISemiregularSolution hF).mpr h, R, hR, ?_⟩
  have hfront (x : E) (hx : x ∈ frontier (ball a R)) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ¬IsVariationalInequalitySolution (fun y => t • F y + (1 - t) • (y - a)) 0 0 K x := by
    intro hxsol
    have ho : IsOpen (ball a R) := isOpen_ball
    have hxne : x ≠ a := fun he => hx.2 (ho.interior_eq.symm ▸ he.symm ▸ mem_ball_self hR)
    by_cases ht₁ : t = 1
    · have hxS : x ∈ S := by
        change IsVariationalInequalitySolution F 0 0 K x
        simpa only [ht₁, one_smul, sub_self, zero_smul, add_zero] using hxsol
      exact hxne (mem_singleton_iff.mp (hS ▸ hxS))
    · obtain ⟨hxK, htest⟩ := isVariationalInequalitySolution_zero_zero_iff.mp hxsol
      have hi := htest a haK
      have hr := hP hxK haK ((isVariationalInequalitySolution_zero_zero_iff.mp ha).2 x hxK)
      rw [show a - x = -(x - a) by abel, inner_neg_right, inner_add_left,
        real_inner_smul_left, real_inner_smul_left] at hi
      have hpos := mul_pos (sub_pos.mpr (lt_of_le_of_ne ht.2 ht₁))
        (real_inner_self_pos.mpr (sub_ne_zero.mpr hxne))
      linarith only [hi, hpos, mul_nonneg ht.1 hr]
  obtain ⟨ε, hε, hsol⟩ :=
    exists_pos_forall_exists_variationalInequalitySolution_of_radialHomotopy_frontier
      hcl hK hF.continuousOn isOpen_ball isBounded_ball haK (mem_ball_self hR) hfront
  exact ⟨ε, hε, fun G hG => hsol G hG.1.continuousOn fun x hx =>
    hG.2 x ⟨hx.1, closure_ball_subset_closedBall hx.2⟩⟩
