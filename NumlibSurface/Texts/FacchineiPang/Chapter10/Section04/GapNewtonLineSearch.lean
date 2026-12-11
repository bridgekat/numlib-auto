/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Gap.NewtonLineSearch

/-!
# D-gap line search and its global convergence properties
-/

open Constrained Filter Set Topology

namespace FacchineiPang.Chapter10

variable {n m : ℕ} {a b ρ p γ : ℝ} {i η : ℕ → ℕ}
  {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
  {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {x d : ℕ → EuclideanSpace ℝ (Fin n)} {y : EuclideanSpace ℝ (Fin n)}

local notation "E" => EuclideanSpace ℝ (Fin n)

/-- **Algorithm 10.4.8** of [facchinei2003finite]. An infinite D-gap line-search run
uses a safeguarded Newton direction or a negative-gradient direction, with the
first accepted dyadic Armijo step at each iterate. -/
abbrev algorithm_10_4_8 (hg : ∀ j, ContDiff ℝ 2 (g j))
    (hcv : ∀ j, ConvexOn ℝ univ (g j)) (F : E → E) (a b ρ p γ : ℝ)
    (x d : ℕ → E) (i : ℕ → ℕ) : Prop :=
  DGap.NewtonLineSearchRun hg hcv F a b ρ p γ x d i

/-- **Theorem 10.4.9(a)** of [facchinei2003finite]. Every accumulation point
of an infinite run of the D-gap line search is stationary. -/
theorem theorem_10_4_9_a (hg : ∀ j, ContDiff ℝ 2 (g j)) (hcv : ∀ j, ConvexOn ℝ univ (g j))
    (hne : (inequalityFeasible g).Nonempty) (hF : ContDiff ℝ 1 F)
    (ha : 0 < a) (hab : a < b) (hρ : 0 < ρ) (hp : 1 < p) (hγ : γ ∈ Ioo (0 : ℝ) 1)
    (hrun : algorithm_10_4_8 hg hcv F a b ρ p γ x d i)
    (hη : StrictMono η) (hy : Tendsto (x ∘ η) atTop (𝓝 y)) :
    gradient (DGap.value (inequalityFeasible g) LinearMap.id F a b) y = 0 :=
  DGap.gradient_eq_zero_of_NewtonLineSearch_subseq hg hcv hne hF ha hab hρ hp hγ hrun hη hy

/-- **Theorem 10.4.9(b)** of [facchinei2003finite]. An accumulation point
that satisfies condition (10.3.3) solves the original variational inequality. -/
theorem theorem_10_4_9_b (hg : ∀ j, ContDiff ℝ 2 (g j)) (hcv : ∀ j, ConvexOn ℝ univ (g j))
    (hne : (inequalityFeasible g).Nonempty) (hF : ContDiff ℝ 1 F)
    (ha : 0 < a) (hab : a < b) (hρ : 0 < ρ) (hp : 1 < p) (hγ : γ ∈ Ioo (0 : ℝ) 1)
    (hrun : algorithm_10_4_8 hg hcv F a b ρ p γ x d i)
    (hη : StrictMono η) (hy : Tendsto (x ∘ η) atTop (𝓝 y))
    (hreg : let K := inequalityFeasible g
      let T := RegularizedGap.pairCone K (F y) (bestApprox K (DGap.projectedInput F b y))
        (bestApprox K (DGap.projectedInput F a y))
      ∀ v ∈ T, -(fderiv ℝ F y).adjoint v ∈ PointedCone.dual (innerₗ E) T →
        inner ℝ (F y) v = 0) :
    IsVariationalInequalitySolution F 0 0 (inequalityFeasible g) y :=
  DGap.isSolution_of_NewtonLineSearch_subseq hg hcv hne hF ha hab hρ hp hγ hrun hη hy hreg

/-- **Theorem 10.4.9(c)** of [facchinei2003finite]. An isolated subsequential
limit is the limit of the whole D-gap line-search sequence. -/
theorem theorem_10_4_9_c (hg : ∀ j, ContDiff ℝ 2 (g j)) (hcv : ∀ j, ConvexOn ℝ univ (g j))
    (hne : (inequalityFeasible g).Nonempty) (hF : ContDiff ℝ 1 F)
    (ha : 0 < a) (hab : a < b) (hρ : 0 < ρ) (hp : 1 < p) (hγ : γ ∈ Ioo (0 : ℝ) 1)
    (hrun : algorithm_10_4_8 hg hcv F a b ρ p γ x d i)
    (hη : StrictMono η) (hy : Tendsto (x ∘ η) atTop (𝓝 y))
    (hIso : ∃ r > 0, ∀ z, dist z y < r →
      (∃ σ : ℕ → ℕ, StrictMono σ ∧ Tendsto (x ∘ σ) atTop (𝓝 z)) → z = y) :
    Tendsto x atTop (𝓝 y) :=
  DGap.tendsto_of_isolated_NewtonLineSearch_subseqLimit
    hg hcv hne hF ha hab hρ hp hγ hrun hη hy hIso

end FacchineiPang.Chapter10
