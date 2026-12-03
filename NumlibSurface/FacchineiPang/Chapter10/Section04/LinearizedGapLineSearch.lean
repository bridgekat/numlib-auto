/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Gap.LinearizedLineSearch

/-!
# D-gap line search with semilinearized variational inequalities
-/

open Filter Set Topology

namespace FacchineiPang.Chapter10

variable {n : ℕ} {a b ρ p γ : ℝ} {i η : ℕ → ℕ}
  {K : Set (EuclideanSpace ℝ (Fin n))}
  {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {x d : ℕ → EuclideanSpace ℝ (Fin n)} {y : EuclideanSpace ℝ (Fin n)}

local notation "E" => EuclideanSpace ℝ (Fin n)

/-- **Algorithm 10.4.14** of [facchinei2003finite].
The proposed Newton direction is the displacement to a solution of the semilinearized VI. -/
abbrev algorithm_10_4_14 (K : Set E) (F : E → E) (a b ρ p γ : ℝ)
    (x d : ℕ → E) (i : ℕ → ℕ) : Prop :=
  DGap.LinearizedLineSearchRun K F a b ρ p γ x d i

/-- **Theorem 10.4.15(a)** of [facchinei2003finite].
An accumulation point of Algorithm 10.4.14 is stationary. -/
theorem theorem_10_4_15_a (hne : K.Nonempty) (hcl : IsClosed K) (hconv : Convex ℝ K)
    (hF : ContDiff ℝ 1 F) (ha : 0 < a) (hab : a < b) (hρ : 0 < ρ) (hp : 1 < p)
    (hγ : γ ∈ Ioo (0 : ℝ) 1) (hrun : algorithm_10_4_14 K F a b ρ p γ x d i)
    (hη : StrictMono η) (hy : Tendsto (x ∘ η) atTop (𝓝 y)) :
    gradient (DGap.value K LinearMap.id F a b) y = 0 :=
  hrun.gradient_eq_zero_of_subseq hne hcl hconv hF ha hab hρ hp hγ hη hy

/-- **Theorem 10.4.15(b)** of [facchinei2003finite].
An accumulation point satisfying the pair-cone criterion solves the original VI. -/
theorem theorem_10_4_15_b (hne : K.Nonempty) (hcl : IsClosed K) (hconv : Convex ℝ K)
    (hF : ContDiff ℝ 1 F) (ha : 0 < a) (hab : a < b) (hρ : 0 < ρ) (hp : 1 < p)
    (hγ : γ ∈ Ioo (0 : ℝ) 1) (hrun : algorithm_10_4_14 K F a b ρ p γ x d i)
    (hη : StrictMono η) (hy : Tendsto (x ∘ η) atTop (𝓝 y))
    (hreg :
      let T := RegularizedGap.pairCone K (F y)
        (bestApprox K (DGap.projectedInput F b y)) (bestApprox K (DGap.projectedInput F a y))
      ∀ v ∈ T, -(fderiv ℝ F y).adjoint v ∈ PointedCone.dual (innerₗ E) T → inner ℝ (F y) v = 0) :
    IsVariationalInequalitySolution F 0 0 K y :=
  hrun.isSolution_of_subseq hne hcl hconv hF ha hab hρ hp hγ hη hy hreg

/-- **Theorem 10.4.15(c)** of [facchinei2003finite].
The whole sequence converges to an isolated accumulation point. -/
theorem theorem_10_4_15_c (hne : K.Nonempty) (hcl : IsClosed K) (hconv : Convex ℝ K)
    (hF : ContDiff ℝ 1 F) (ha : 0 < a) (hab : a < b) (hρ : 0 < ρ) (hp : 1 < p)
    (hγ : γ ∈ Ioo (0 : ℝ) 1) (hrun : algorithm_10_4_14 K F a b ρ p γ x d i)
    (hη : StrictMono η) (hy : Tendsto (x ∘ η) atTop (𝓝 y))
    (hIso : ∃ r > 0, ∀ z, dist z y < r →
      (∃ σ : ℕ → ℕ, StrictMono σ ∧ Tendsto (x ∘ σ) atTop (𝓝 z)) → z = y) :
    Tendsto x atTop (𝓝 y) :=
  hrun.tendsto_of_isolated_subseqLimit hne hcl hconv hF ha hab hρ hp hγ hη hy hIso

/-- **Theorem 10.4.15(d), whole-sequence convergence**, of [facchinei2003finite].
The full sequence converges to a stable VI solution that occurs as a subsequential limit. -/
theorem theorem_10_4_15_d_convergence (hcl : IsClosed K) (hconv : Convex ℝ K)
    (hF : ContDiff ℝ 1 F) (ha : 0 < a) (hab : a < b) (hρ : 0 < ρ) (hp : 1 < p)
    (hγ : γ ∈ Ioo (0 : ℝ) 1) (hrun : algorithm_10_4_14 K F a b ρ p γ x d i)
    (hη : StrictMono η) (hy : Tendsto (x ∘ η) atTop (𝓝 y))
    (hst : IsVIStableSolution K F y) : Tendsto x atTop (𝓝 y) :=
  hrun.tendsto_of_semistable_subseqLimit hcl hconv hF ha hab hρ hp hγ hη hy hst.1

end FacchineiPang.Chapter10
