/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.ProjectionIteration.HyperplaneConvergence
import NumlibSurface.Texts.FacchineiPang.Chapter12.Section01.ProjectionIterations

/-!
# Hyperplane projection method
-/

open Bornology Filter Metric Set FacchineiPang.Chapter01
open scoped Topology

namespace FacchineiPang.Chapter12

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

/-- **Algorithm 12.1.12** of [facchinei2003finite]. A terminated trajectory
is continued by the constant solution. -/
abbrev algorithm_12_1_12 (K : Set E) (F : E → E) (τ σ : ℝ) (x : ℕ → E) (i : ℕ → ℕ) : Prop :=
  IsHyperplaneProjectionIteration K F τ σ x i

/-- **Lemma 12.1.13(a)** of [facchinei2003finite]. Firm nonexpansiveness
gives the squared difference estimate for the projector and displacement. -/
theorem lemma_12_1_13_a {K : Set E} (hne : K.Nonempty) (hcl : IsClosed K)
    (hK : Convex ℝ K) (x y : E) :
    ‖bestApprox K x - bestApprox K y‖ ^ 2 ≤
      ‖x - y‖ ^ 2 - ‖bestApprox K x - x + y - bestApprox K y‖ ^ 2 := by
  have he : bestApprox K x - x + y - bestApprox K y =
      -((x - bestApprox K x) - (y - bestApprox K y)) := by abel
  rw [he, norm_neg, le_sub_iff_add_le]
  exact norm_bestApprox_sub_sq_add_residual_sq_le hne hcl hK x y

/-- **Lemma 12.1.13(b)** of [facchinei2003finite]. A feasible point is
its own projection in the pairing inequality. -/
theorem lemma_12_1_13_b {K : Set E} (hcl : IsClosed K) (hK : Convex ℝ K)
    {x : E} (hx : x ∈ K) (y : E) :
    ‖x - bestApprox K y‖ ^ 2 ≤ inner ℝ (x - y) (x - bestApprox K y) := by
  rw [real_inner_comm (x - bestApprox K y) (x - y)]
  exact norm_sub_bestApprox_sq_le_inner_sub hcl hK hx y

/-- **Lemma 12.1.14** of [facchinei2003finite]. The dyadic line search
terminates and the first accepted trial gives strict separation. -/
theorem lemma_12_1_14 {K : Set E} {F : E → E} {x : E}
    (hcl : IsClosed K) (hK : Convex ℝ K) (hF : ContinuousOn F K)
    (hx : x ∈ K) (hno : x ∉ solutionSet K F) {τ σ : ℝ} (hτ : 0 < τ) (hσ : σ ∈ Ioo (0 : ℝ) 1) :
    let y := bestApprox K (x - τ • F x)
    ∃ i, HyperplaneProjectionAccepts F τ σ x y i ∧
      (∀ j < i, ¬HyperplaneProjectionAccepts F τ σ x y j) ∧
      0 < inner ℝ (F (hyperplaneTrial x y ((1 / 2 : ℝ) ^ i)))
        (x - hyperplaneTrial x y ((1 / 2 : ℝ) ^ i)) :=
  exists_min_hyperplaneProjectionAccepts_and_pos hcl hK hF hx hno hτ hσ

/-- **Proposition 12.1.15** of [facchinei2003finite]. The iterates have
nonincreasing distances to every solution, are bounded, and their
separation pairings vanish. A subsequential limit in the solution set
is the limit of the full sequence. -/
theorem proposition_12_1_15 {K : Set E} {F : E → E} {τ σ : ℝ} {x : ℕ → E} {i : ℕ → ℕ}
    (hcl : IsClosed K) (hK : Convex ℝ K) (hF : ContinuousOn F K)
    (hP : pseudoMonotoneOnSolutions K F) (h : algorithm_12_1_12 K F τ σ x i) :
    let y (k : ℕ) := bestApprox K (x k - τ • F (x k))
    let z (k : ℕ) := hyperplaneTrial (x k) (y k) ((1 / 2 : ℝ) ^ i k)
    (∀ a ∈ solutionSet K F, Antitone (fun k => dist (x k) a) ∧
      ∃ r : ℝ, Tendsto (fun k => dist (x k) a) atTop (𝓝 r)) ∧
      IsBounded (range x) ∧
      Tendsto (fun k => inner ℝ (F (z k)) (x k - z k)) atTop (𝓝 0) ∧
      ∀ a ∈ solutionSet K F, ∀ φ : ℕ → ℕ, StrictMono φ →
        Tendsto (x ∘ φ) atTop (𝓝 a) → Tendsto x atTop (𝓝 a) := by
  dsimp only
  obtain ⟨hfej, hb, hsep⟩ := h.fejer_and_tendsto_separation hcl hK hF hP
  refine ⟨fun a ha => ⟨hfej a ha, ⟨_, tendsto_atTop_ciInf (hfej a ha) ?_⟩⟩,
    hb, hsep, fun a ha φ hφ ht => tendsto_of_dist_antitone_of_subseq (hfej a ha) hφ ht⟩
  refine ⟨0, ?_⟩
  rintro _ ⟨k, rfl⟩
  exact dist_nonneg

/-- **Theorem 12.1.16** of [facchinei2003finite]. Every hyperplane
projection trajectory converges to a solution. -/
theorem theorem_12_1_16 {K : Set E} {F : E → E} {τ σ : ℝ} {x : ℕ → E} {i : ℕ → ℕ}
    (hcl : IsClosed K) (hK : Convex ℝ K) (hF : ContinuousOn F K)
    (hP : pseudoMonotoneOnSolutions K F) (h : algorithm_12_1_12 K F τ σ x i) :
    ∃ a ∈ solutionSet K F, Tendsto x atTop (𝓝 a) :=
  h.exists_tendsto_solution hcl hK hF hP

end FacchineiPang.Chapter12
