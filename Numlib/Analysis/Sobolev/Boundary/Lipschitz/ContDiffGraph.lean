/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Numlib.Analysis.Sobolev.Domain.Chart

/-!
# From differentiable boundary graphs to Lipschitz boundary graphs
-/

open EuclideanSpace Metric Set

/-- A $C^1$ graph domain is a Lipschitz graph domain. On the horizontal
projection ball the given graph is Lipschitz by compactness and convexity.
McShane extension supplies the globally Lipschitz graph in the domain
definition, with the same epigraph in the physical chart ball. -/
theorem IsContDiffDomain.isLipschitzDomain {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))} (hΩ : IsContDiffDomain 1 Ω) :
    IsLipschitzDomain Ω := by
  refine ⟨hΩ.isOpen, fun x hx => ?_⟩
  obtain ⟨r, hr, T, g, hg, hgraph⟩ := hΩ.isBoundaryOfClass x hx
  have hg' : ContDiff ℝ 1 g := hg
  let D := closedBall (init (T x)) r
  obtain ⟨K, hgK⟩ := (hg'.contDiffOn (s := D)).exists_lipschitzOnWith one_ne_zero
    (convex_closedBall _ _) (isCompact_closedBall _ _)
  obtain ⟨g₁, hg₁, heq⟩ := hgK.extend_real
  refine ⟨r, hr, T, g₁, ⟨K, hg₁⟩, hgraph.trans ?_⟩
  ext y
  by_cases hy : y ∈ ball x r
  · have hyD : init (T y) ∈ D := by
      apply mem_closedBall.mpr
      exact (dist_init_le (T y) (T x)).trans
        (by simpa only [T.dist_map] using (mem_ball.mp hy).le)
    simp only [mem_ofPred_eq, hy, true_and, heq hyD]
  · simp only [mem_ofPred_eq, hy, false_and]
