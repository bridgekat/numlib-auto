/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.ProjectionIteration.Extragradient
import NumlibSurface.Texts.FacchineiPang.Chapter01.Section01

/-!
# Variable-step projection and extragradient methods
-/

open Filter FacchineiPang.Chapter01 Set
open scoped NNReal Topology

namespace FacchineiPang.Chapter12

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

/-- **Algorithm 12.1.4** of [facchinei2003finite]. A terminated trajectory
is continued by the constant solution. -/
abbrev algorithm_12_1_4 (K : Set E) (F : E → E) (τ : ℕ → ℝ) (x : ℕ → E) : Prop :=
  IsProjectionIteration K F τ x

/-- **Lemma 12.1.5** of [facchinei2003finite]. Iteration with uniformly
cocoercive correction fields converges to a common zero. The two infimum
hypotheses are given by their uniform positive lower bounds. -/
theorem lemma_12_1_5 {S : Set E} (hne : S.Nonempty) {G : ℕ → E → E}
    {c : ℕ → ℝ} {ρ : ℝ} (hρ : 1 / 2 < ρ) (hc : ∀ k, ρ ≤ c k)
    (hG : ∀ k, IsCocoerciveOnWith (G k) univ (c k))
    (hS : ∀ k a, G k a = 0 ↔ a ∈ S)
    (hgap : ∀ a ∉ S, ∃ b > (0 : ℝ), ∀ k, b ≤ ‖G k a‖)
    {x : ℕ → E} (hstep : ∀ k, x (k + 1) = x k - G k (x k)) :
    ∃ a ∈ S, Tendsto x atTop (𝓝 a) := by
  apply exists_tendsto_mem_of_cocoerciveIteration isClosed_univ (subset_univ S) hne hρ
    _ (fun k a ha => (hS k a).mpr ha) (fun a _ => hgap a) (fun k => mem_univ _) hstep
  intro k a ha b hb
  exact (mul_le_mul_of_nonneg_right (hc k) (sq_nonneg _)).trans (hG k ha hb)

/-- **Lemma 12.1.7** of [facchinei2003finite]. The natural map of a
scaled cocoercive VI has modulus $1-\tau/(4c)$. -/
theorem lemma_12_1_7 {K : Set E} {F : E → E} {c τ : ℝ}
    (hcl : IsClosed K) (hK : Convex ℝ K) (hne : K.Nonempty)
    (hc : 0 < c) (hτ : τ ∈ Ioo (0 : ℝ) (4 * c)) (hF : IsCocoerciveOnWith F K c) :
    IsCocoerciveOnWith (variationalInequalityNaturalMap K (fun y => τ • F y)) K (1 - τ / (4 * c)) :=
  hF.scaledNaturalMap hc hτ.1.le hne hcl hK

/-- **Theorem 12.1.8** of [facchinei2003finite]. The projected iterates
converge to a solution when the steps stay in a compact subinterval
of $(0,2c)$. -/
theorem theorem_12_1_8 {K : Set E} {F : E → E} {c : ℝ}
    (hcl : IsClosed K) (hK : Convex ℝ K) (hc : 0 < c) (hF : IsCocoerciveOnWith F K c)
    (hne : (solutionSet K F).Nonempty) {τ : ℕ → ℝ} {x : ℕ → E}
    (hx : algorithm_12_1_4 K F τ x)
    {τmin τmax : ℝ} (hmin : 0 < τmin) (hmax : τmax < 2 * c) (hτ : ∀ k, τ k ∈ Icc τmin τmax) :
    ∃ a ∈ solutionSet K F, Tendsto x atTop (𝓝 a) :=
  hx.exists_tendsto_solution_of_cocoercive hcl hK hc hF hne hmin hmax hτ

/-- **Algorithm 12.1.9** of [facchinei2003finite]. The sequence $y$
contains the predictors $x^{k+1/2}$. A terminated trajectory is continued
constantly. -/
abbrev algorithm_12_1_9 (K : Set E) (F : E → E) (τ : ℝ) (x y : ℕ → E) : Prop :=
  IsExtragradientIteration K F τ x y

/-- Pseudomonotonicity with respect to the solution set, defined in §12.1.2
of [facchinei2003finite]. -/
abbrev pseudoMonotoneOnSolutions (K : Set E) (F : E → E) : Prop :=
  IsPseudoMonotoneOnSolutions F K

/-- **Lemma 12.1.10** of [facchinei2003finite]. One extragradient step
satisfies the squared-distance estimate at each solution. -/
theorem lemma_12_1_10 {K : Set E} {F : E → E} {L : ℝ≥0} {τ : ℝ} {x y : ℕ → E}
    (hcl : IsClosed K) (hK : Convex ℝ K) (hF : pseudoMonotoneOnSolutions K F)
    (hL : LipschitzOnWith L F K) (hxy : algorithm_12_1_9 K F τ x y)
    {a : E} (ha : a ∈ solutionSet K F) (k : ℕ) :
    ‖x (k + 1) - a‖ ^ 2 ≤ ‖x k - a‖ ^ 2 - (1 - (τ * (L : ℝ)) ^ 2) * ‖y k - x k‖ ^ 2 := by
  have hne : K.Nonempty := ⟨x 0, hxy.1⟩
  have hx (j : ℕ) : x j ∈ K := by
    cases j with
    | zero => exact hxy.1
    | succ j =>
      rw [(hxy.2.2 j).2]
      exact bestApprox_mem hne hcl hK _
  rw [norm_sub_rev (y k), (hxy.2.2 k).2, (hxy.2.2 k).1]
  exact norm_sub_sq_extragradient_le hcl hK hF hL hxy.2.1.le ha (hx k)

/-- **Theorem 12.1.11** of [facchinei2003finite]. The extragradient
iterates converge to a solution when the positive step is below the
reciprocal Lipschitz constant. -/
theorem theorem_12_1_11 {K : Set E} {F : E → E} {L : ℝ≥0} {τ : ℝ} {x y : ℕ → E}
    (hcl : IsClosed K) (hK : Convex ℝ K) (hF : pseudoMonotoneOnSolutions K F)
    (hL₀ : 0 < L) (hL : LipschitzOnWith L F K) (hxy : algorithm_12_1_9 K F τ x y)
    (hτ : τ < 1 / (L : ℝ)) :
    ∃ a ∈ solutionSet K F, Tendsto x atTop (𝓝 a) :=
  hxy.exists_tendsto_solution hcl hK hF hL ((lt_div_iff₀ (show 0 < (L : ℝ) from hL₀)).mp hτ)

end FacchineiPang.Chapter12
