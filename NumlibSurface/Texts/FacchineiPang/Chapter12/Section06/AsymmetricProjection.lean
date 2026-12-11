/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.FacchineiPang.Chapter12.Section05.AsymmetricProjection

/-!
# Section 12.6.2. Linear convergence of asymmetric projection
-/

open Filter Metric Set
open scoped Matrix Topology

namespace FacchineiPang.Chapter12

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {K : Set (EuclideanSpace ℝ ι)} {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
variable {D : Matrix ι ι ℝ} {u : ℕ → EuclideanSpace ℝ ι} {σ : ℝ}

/-- **Theorem 12.6.6(c)** of [facchinei2003finite]. An error bound for the
original VI gives an R-linear rate for the asymmetric projection algorithm.
The direct displacement estimate also applies without the norm restriction
on the transformed skew part. -/
theorem theorem_12_6_6_c (hcl : IsClosed K) (hK : Convex ℝ K)
    (hD : (Matrix.hermitianPart D).PosDef)
    (hH : let T := Matrix.asymmetricProjectionFactor D hD
      IsCocoerciveOnWith (fun z ↦ linearChangeVIField T F z -
        normalizedSkewPart T (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) D) z) (T '' K) σ)
    (hσ : 1 / 2 < σ)
    (_hC : ‖normalizedSkewPart (Matrix.asymmetricProjectionFactor D hD)
      (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) D)‖ < 1)
    (hne : {a | IsVariationalInequalitySolution F 0 0 K a}.Nonempty)
    (herror : HasFeasibleNaturalResidualErrorBound K F)
    (hiter : algorithm_12_5_1 K F D u) :
    ∃ a, IsVariationalInequalitySolution F 0 0 K a ∧ IsRLinearConvergence u a :=
  hiter.exists_rLinear_solution hcl hK (Matrix.asymmetricProjectionFactor D hD)
    (Matrix.asymmetricProjectionFactor_quadratic D hD) hH hσ hne herror

end FacchineiPang.Chapter12
