/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Numlib.Analysis.InnerProductSpace.Projection.FeasibleDerivative
import Numlib.Analysis.InnerProductSpace.Projection.RelaxedMultipliers

/-!
# Projection metrics at a feasible input
-/

open ConvexAnalysis InnerProductSpace Optimization Set

namespace Constrained

variable {E κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [Fintype κ] {g : κ → E → ℝ} {x : E}

/-- At a feasible input, every projection multiplier's Lagrangian metric acts
as the identity on the positive tangent cone. -/
theorem projectionNewtonMetric_apply_eq_self_of_mem_posTangentConeAt
    (hg : ∀ j, ContDiff ℝ 2 (g j)) (hcv : ∀ j, ConvexOn ℝ univ (g j))
    (hx : x ∈ inequalityFeasible g) {l : κ → ℝ} (hl : l ∈ projectionMultiplierSet g x)
    {v : E} (hv : v ∈ posTangentConeAt (inequalityFeasible g) x) :
    projectionNewtonMetric g Finset.univ x (WithLp.toLp 2 fun j ↦ l j) v = v := by
  classical
  let K := inequalityFeasible g
  have hK : K = ⋂ j, {q | g j q ≤ 0} := by ext q; simp [K, inequalityFeasible]
  have hKcv : Convex ℝ K := by
    rw [hK]
    exact convex_iInter fun j ↦ by simpa using (hcv j).convex_le 0
  obtain ⟨hlpos, hlzero, hlbal⟩ := hl
  rw [bestApprox_eq_self_of_mem hKcv hx] at hlzero hlbal
  rw [sub_self] at hlbal
  let f (q : E) := ∑ j, l j * g j q
  let A (q : E) : E →L[ℝ] ℝ := ∑ j, l j • fderiv ℝ (g j) q
  let G (q : E) := ∑ j, l j • gradient (g j) q
  let D : E →L[ℝ] E := ∑ j, l j • hessianOperator (g j) x
  have hf (q : E) : HasFDerivAt f (A q) q := by
    have h := HasFDerivAt.sum (u := Finset.univ) fun j _ ↦
      (((hg j).differentiable (by decide) q).hasFDerivAt).const_mul (l j)
    convert h using 1
    ext y
    simp only [f, Finset.sum_apply]
  have hG : HasFDerivAt G D x := by
    have h := HasFDerivAt.sum (u := Finset.univ) fun j _ ↦
      (hasFDerivAt_gradient_hessianOperator (x := x) (hg j).contDiffAt).const_smul (l j)
    convert h using 1
    ext y
    simp only [G, Finset.sum_apply, Pi.smul_apply]
  have hA (q w : E) : A q w = inner ℝ (G q) w := by
    simp only [A, G, sum_apply, smul_apply,
      sum_inner, real_inner_smul_left, inner_gradient_left, smul_eq_mul]
  have hfx : f x = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    by_cases hj : j ∈ activeSet g x
    · rw [mem_activeSet.mp hj, mul_zero]
    · rw [hlzero j hj, zero_mul]
  have hfg (q : E) : 0 ≤ f q := by
    have hpart (j : κ) : l j * (g j x + inner ℝ (gradient (g j) x) (q - x)) ≤
        l j * g j q := by
      rw [inner_gradient_left]
      exact mul_le_mul_of_nonneg_left (le_add_of_hasFDerivAt_of_convexOn isOpen_univ (hcv j)
        (mem_univ x) ((hg j).differentiable (by decide) x).hasFDerivAt (mem_univ q)) (hlpos j)
    have he := Finset.sum_le_sum fun j (_ : j ∈ (Finset.univ : Finset κ)) ↦ hpart j
    simp only [mul_add, Finset.sum_add_distrib, ← real_inner_smul_left, ← sum_inner] at he
    change f x + inner ℝ (G x) (q - x) ≤ f q at he
    rw [hfx, show G x = 0 from hlbal, inner_zero_left, add_zero] at he
    exact he
  have hzero : EqOn G (fun _ ↦ 0) K := by
    intro q hq
    have hqle : f q ≤ 0 :=
      Finset.sum_nonpos fun j _ ↦ mul_nonpos_of_nonneg_of_nonpos (hlpos j) (hq j)
    have hmin : IsMinOn f univ q := by
      intro u _
      exact hqle.trans (hfg u)
    have ha : A q = 0 :=
      (isLocalMinOn_univ_iff.mp hmin.isLocalMinOn).hasFDerivAt_eq_zero (hf q)
    change G q = 0
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    rw [← hA, ha, zero_apply]
  have hDv := hG.apply_eq_zero_of_eqOn_zero_of_mem_posTangentConeAt hKcv hx hzero hv
  have he : projectionNewtonMetric g Finset.univ x (WithLp.toLp 2 fun j ↦ l j) v =
      v + D v := by
    simp only [projectionNewtonMetric, LinearMap.add_apply, LinearMap.id_apply,
      LinearMap.sum_apply, LinearMap.smul_apply, ContinuousLinearMap.coe_coe, D,
      sum_apply, smul_apply]
    congr 1
    exact Finset.sum_coe_sort Finset.univ (fun j ↦ l j • hessianOperator (g j) x v)
  rw [he, hDv, add_zero]

/-- The weighted metric projection onto the positive tangent cone at a feasible
input is the ordinary metric projection. -/
theorem existsUnique_weightedProjection_eq_bestApprox_of_mem
    (hg : ∀ j, ContDiff ℝ 2 (g j)) (hcv : ∀ j, ConvexOn ℝ univ (g j))
    (hx : x ∈ inequalityFeasible g) {l : κ → ℝ} (hl : l ∈ projectionMultiplierSet g x)
    (d : E) :
    let C := posTangentConeAt (inequalityFeasible g) x
    let M := projectionNewtonMetric g Finset.univ x (WithLp.toLp 2 fun j ↦ l j)
    ∀ u, IsVariationalInequalitySolution (fun v ↦ M v - d) 0 0 C u ↔ u = bestApprox C d := by
  classical
  let K := inequalityFeasible g
  have hK : K = ⋂ j, {q | g j q ≤ 0} := by ext q; simp [K, inequalityFeasible]
  have hKcv : Convex ℝ K := by
    rw [hK]
    exact convex_iInter fun j ↦ by simpa using (hcv j).convex_le 0
  obtain ⟨C, hc, he⟩ := exists_isClosed_pointedCone_eq_posTangentConeAt hKcv hx
  have hne : (C : Set E).Nonempty := ⟨0, C.zero_mem⟩
  dsimp only
  intro u
  have he' : posTangentConeAt (inequalityFeasible g) x = (C : Set E) := he
  rw [isVariationalInequalitySolution_zero_zero_iff, eq_comm, he',
    bestApprox_eq_iff hne hc C.convex, ← he']
  apply and_congr_right
  intro hu
  rw [projectionNewtonMetric_apply_eq_self_of_mem_posTangentConeAt hg hcv hx hl hu]
  apply forall₂_congr
  intro v hv
  rw [← neg_sub d u, inner_neg_left, neg_nonneg]

end Constrained
