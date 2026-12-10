/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Gap.AdaptiveLineSearchConvergence
import NumlibSurface.Texts.FacchineiPang.Chapter10.Section04.AdaptiveGapLineSearch

/-!
# Global convergence of the adaptive D-gap line search under strong monotonicity
-/

open Constrained Filter Set Topology

namespace FacchineiPang.Chapter10

variable {n m : ℕ} {ε ρ p γ : ℝ} {a b c : ℕ → ℝ} {u : ℕ → Bool} {i : ℕ → ℕ}
  {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
  {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {x d : ℕ → EuclideanSpace ℝ (Fin n)}

/-- **Corollary 10.4.13, global conclusions**, of [facchinei2003finite].
For a strongly monotone field, there are only finitely many parameter updates,
and the full adaptive line-search run converges to the unique VI solution. -/
theorem corollary_10_4_13_global (hg : ∀ j, ContDiff ℝ 2 (g j))
    (hcv : ∀ j, ConvexOn ℝ univ (g j)) (hne : (inequalityFeasible g).Nonempty)
    (hF : ContDiff ℝ 1 F) (hmono : IsStronglyMonotoneOn F univ)
    (ha : 0 < a 0) (hab : a 0 < b 0) (hc : 0 < c 0)
    (hρ : 0 < ρ) (hp : 1 < p) (hγ : γ ∈ Ioo (0 : ℝ) 1)
    (hrun : algorithm_10_4_11 hg hcv F ε ρ p γ a b c x d i u) :
    (∀ᶠ k in atTop, u k = false) ∧
      ∃ y, Tendsto x atTop (𝓝 y) ∧
        ∀ z, IsVariationalInequalitySolution F 0 0 (inequalityFeasible g) z ↔ z = y := by
  have he : inequalityFeasible g = ⋂ j, {v | g j v ≤ 0} := by
    ext v
    simp [inequalityFeasible]
  have hcl : IsClosed (inequalityFeasible g) := by
    rw [he]
    exact isClosed_iInter fun j => isClosed_le (hg j).continuous continuous_const
  have hconv : Convex ℝ (inequalityFeasible g) := by
    rw [he]
    exact convex_iInter fun j => by simpa using (hcv j).convex_le 0
  exact hrun.tendsto_uniqueSolution_of_stronglyMonotone hne hcl hconv hF hmono ha hab hc hρ hγ hp

end FacchineiPang.Chapter10
