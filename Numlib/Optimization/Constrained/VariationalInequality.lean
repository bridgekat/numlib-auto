/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.Gradient.Basic
import Numlib.Analysis.Variational.Inequality.Tangent
import Numlib.Optimization.Constrained.Abadie

/-!
# Karush–Kuhn–Tucker conditions for variational inequalities

The vector Lagrangian of a variational inequality sums its defining map and the weighted
constraint gradients. The Karush–Kuhn–Tucker conditions are the scalar KKT conditions for
the linear objective whose coefficient is the value of the defining map at the candidate.
They are necessary under Abadie's constraint qualification and sufficient for affine
equalities and convex inequalities.
-/

open InnerProductSpace Set

namespace Constrained

variable {E ι κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fintype ι] [Fintype κ]

section CompleteSpace

variable [CompleteSpace E]

/-- The vector Lagrangian of the standard variational inequality adds to $F(x)$ the constraint
gradients with their corresponding equality and inequality multipliers. -/
noncomputable def vectorLagrangian (F : E → E) (h : ι → E → ℝ) (g : κ → E → ℝ)
    (x : E) (μ : ι → ℝ) (lam : κ → ℝ) : E :=
  F x + ∑ i, μ i • gradient (h i) x + ∑ j, lam j • gradient (g j) x

/-- The KKT conditions of the variational inequality are those of the linear cost with
coefficient $F(x)$ frozen at the candidate. -/
abbrev IsVIKKTPoint (F : E → E) (h : ι → E → ℝ) (g : κ → E → ℝ)
    (x : E) (μ : ι → ℝ) (lam : κ → ℝ) : Prop :=
  IsKKTPoint (fun y => toDual ℝ E (F y)) h (fun i => fderiv ℝ (h i))
    g (fun j => fderiv ℝ (g j)) x μ lam

/-- The vector KKT conditions consist of primal and dual feasibility, stationarity of the
vector Lagrangian, and complementary slackness. -/
theorem isVIKKTPoint_iff {F : E → E} {h : ι → E → ℝ} {g : κ → E → ℝ}
    {x : E} {μ : ι → ℝ} {lam : κ → ℝ} :
    IsVIKKTPoint F h g x μ lam ↔ x ∈ feasible h g ∧ vectorLagrangian F h g x μ lam = 0 ∧
      (∀ j, 0 ≤ lam j) ∧ ∀ j, lam j * g j x = 0 := by
  have hstationary :
      toDual ℝ E (vectorLagrangian F h g x μ lam) =
        toDual ℝ E (F x) + ∑ i, μ i • fderiv ℝ (h i) x + ∑ j, lam j • fderiv ℝ (g j) x := by
    simp only [vectorLagrangian, map_add, map_sum, map_smul, toDual_gradient]
  constructor
  · intro hp
    refine ⟨hp.mem_feasible, (toDual ℝ E).injective ?_, hp.nonneg, hp.complementary⟩
    rw [hstationary, map_zero]
    exact hp.stationary
  · rintro ⟨hx, hzero, hn, hc⟩
    refine ⟨(mem_feasible.mp hx).1, (mem_feasible.mp hx).2, ?_, hn, hc⟩
    rw [← hstationary, hzero, map_zero]

end CompleteSpace

section FiniteDimensional

variable [FiniteDimensional ℝ E]

/-- Abadie's constraint qualification gives equality and inequality multipliers at a solution
of the variational inequality. The feasible set can be nonconvex. -/
theorem exists_viKKTPoint_of_isAbadiePoint {F : E → E} {h : ι → E → ℝ} {g : κ → E → ℝ}
    {x : E}
    (hs : IsVariationalInequalitySolution F 0 0 (feasible h g) x)
    (hq : IsAbadiePoint h (fun i => fderiv ℝ (h i)) g (fun j => fderiv ℝ (g j)) x) :
    ∃ (μ : ι → ℝ) (lam : κ → ℝ), IsVIKKTPoint F h g x μ lam := by
  obtain ⟨hx, hvi⟩ := isVariationalInequalitySolution_zero_zero_iff.mp hs
  have ht := (isAbadiePoint_iff.mp hq).2
  refine exists_kkt_of_linearized_feasible_directions hx fun d hdeq hdineq => ?_
  have hd : d ∈ posTangentConeAt (feasible h g) x := by
    rw [ht, mem_linearizationCone_iff]
    exact ⟨hdeq, hdineq⟩
  exact inner_nonneg_on_posTangentConeAt hvi hd

/-- With affine equalities and convex differentiable inequalities, a KKT point solves the
variational inequality over the feasible set. -/
theorem IsVIKKTPoint.isVariationalInequalitySolution_of_affine
    {F : E → E} {h : ι → E →ᵃ[ℝ] ℝ} {g : κ → E → ℝ}
    {x : E} {μ : ι → ℝ} {lam : κ → ℝ} (hp : IsVIKKTPoint F (fun i => h i) g x μ lam)
    (hconv : ∀ j, ConvexOn ℝ univ (g j)) (hdiff : ∀ j, DifferentiableAt ℝ (g j) x) :
    IsVariationalInequalitySolution F 0 0 (feasible (fun i => h i) g) x := by
  rw [isVariationalInequalitySolution_zero_zero_iff]
  refine ⟨hp.mem_feasible, fun y hy => ?_⟩
  have heq (i : ι) : fderiv ℝ (fun z => h i z) x (y - x) = 0 := by
    rw [(h i).hasFDerivAt_of_finiteDimensional x |>.fderiv]
    change (h i).linear (y - x) = 0
    rw [← vsub_eq_sub, (h i).linear_apply_vsub, vsub_eq_sub, (mem_feasible.mp hy).1 i,
      hp.feasible_eq i, sub_zero]
  have hineq (j : κ) : lam j * fderiv ℝ (g j) x (y - x) ≤ 0 := by
    have hle := (hconv j).add_lineDeriv_le (mem_univ x) (mem_univ y)
      (fun d => (hdiff j).hasFDerivAt.hasLineDerivAt d)
    have hweighted := mul_le_mul_of_nonneg_left hle (hp.nonneg j)
    rw [mul_add, hp.complementary j, zero_add] at hweighted
    exact hweighted.trans (mul_nonpos_of_nonneg_of_nonpos (hp.nonneg j) ((mem_feasible.mp hy).2 j))
  have hsum : (∑ j, lam j * fderiv ℝ (g j) x (y - x)) ≤ 0 :=
    Finset.sum_nonpos fun j _ => hineq j
  have hstationary := congrArg (fun l : E →L[ℝ] ℝ => l (y - x)) hp.stationary
  simp only [add_apply, sum_apply,
    smul_apply, smul_eq_mul, heq, mul_zero, Finset.sum_const_zero,
    add_zero, toDual_apply_apply, zero_apply] at hstationary
  linarith

end FiniteDimensional
end Constrained
