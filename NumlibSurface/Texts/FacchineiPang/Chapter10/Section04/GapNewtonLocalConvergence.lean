/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Gap.NewtonLineSearchLocal
import NumlibSurface.Texts.FacchineiPang.Chapter10.Section04.GapNewtonLineSearch

/-!
# Local convergence of the safeguarded D-gap Newton run
-/

open Constrained Filter Set Topology

namespace FacchineiPang.Chapter10

variable {n m : ℕ} {a b μ ρ p γ : ℝ} {i η : ℕ → ℕ}
  {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
  {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {x d : ℕ → EuclideanSpace ℝ (Fin n)} {y : EuclideanSpace ℝ (Fin n)}

local notation "E" => EuclideanSpace ℝ (Fin n)

private theorem feasible_closed_convex (hg : ∀ j, ContDiff ℝ 2 (g j))
    (hcv : ∀ j, ConvexOn ℝ univ (g j)) :
    IsClosed (inequalityFeasible g) ∧ Convex ℝ (inequalityFeasible g) := by
  have he : inequalityFeasible g = ⋂ j, {v | g j v ≤ 0} := by
    ext v
    simp [inequalityFeasible]
  rw [he]
  exact ⟨isClosed_iInter fun j => isClosed_le (hg j).continuous continuous_const,
    convex_iInter fun j => by simpa using (hcv j).convex_le 0⟩

/-- **Theorem 10.4.9(d), whole-sequence convergence**, of [facchinei2003finite].
If a subsequential limit is a VI solution that satisfies CRCQ and the Rayleigh
bound (10.4.10), the whole sequence converges to that solution. -/
theorem theorem_10_4_9_d_convergence (hg : ∀ j, ContDiff ℝ 2 (g j))
    (hcv : ∀ j, ConvexOn ℝ univ (g j)) (hF : ContDiff ℝ 1 F)
    (ha : 0 < a) (hab : a < b) (hρ : 0 < ρ) (hp : 1 < p) (hγ : γ ∈ Ioo (0 : ℝ) 1)
    (hrun : algorithm_10_4_8 hg hcv F a b ρ p γ x d i)
    (hη : StrictMono η) (hy : Tendsto (x ∘ η) atTop (𝓝 y))
    (hsol : IsVariationalInequalitySolution F 0 0 (inequalityFeasible g) y)
    (hCRCQ : IsInequalityCRCQPoint g y)
    (hμ : a + b⁻¹ * ‖fderiv ℝ F y‖ ^ 2 < μ)
    (hD : let D := fderiv ℝ F y; ((D + D.adjoint : E →L[ℝ] E) : E →ₗ[ℝ] E).IsCoerciveWith μ) :
    Tendsto x atTop (𝓝 y) := by
  obtain ⟨hcl, hconv⟩ := feasible_closed_convex hg hcv
  exact DGap.NewtonLineSearchRun.tendsto_of_spectral_bound hg hcv hF ha hab hrun hcl hconv
    hρ hp hγ hη hy hsol hCRCQ hμ hD

/-- **Theorem 10.4.9(d)(i)** of [facchinei2003finite].
The Newton direction passes the safeguard eventually. The full trials have a
vanishing relative error. -/
theorem theorem_10_4_9_d_i (hg : ∀ j, ContDiff ℝ 2 (g j))
    (hcv : ∀ j, ConvexOn ℝ univ (g j)) (hF : ContDiff ℝ 1 F)
    (ha : 0 < a) (hab : a < b) (hρ : 0 < ρ) (hp : 2 < p) (hγ : γ ∈ Ioo (0 : ℝ) 1)
    (hrun : algorithm_10_4_8 hg hcv F a b ρ p γ x d i)
    (hη : StrictMono η) (hy : Tendsto (x ∘ η) atTop (𝓝 y))
    (hsol : IsVariationalInequalitySolution F 0 0 (inequalityFeasible g) y)
    (hCRCQ : IsInequalityCRCQPoint g y)
    (hμ : a + b⁻¹ * ‖fderiv ℝ F y‖ ^ 2 < μ)
    (hD : let D := fderiv ℝ F y; ((D + D.adjoint : E →L[ℝ] E) : E →ₗ[ℝ] E).IsCoerciveWith μ) :
    ∀ δ > 0, ∀ᶠ k in atTop,
      (∃ H ∈ DGap.gradientNewtonModels hg hcv F a b (x k),
        gradient (DGap.value (inequalityFeasible g) LinearMap.id F a b) (x k) + H (d k) = 0) ∧
      ‖x k + d k - y‖ ≤ δ * ‖x k - y‖ := by
  obtain ⟨hcl, hconv⟩ := feasible_closed_convex hg hcv
  have hlim := theorem_10_4_9_d_convergence hg hcv hF ha hab hρ (one_lt_two.trans hp) hγ
    hrun hη hy hsol hCRCQ hμ hD
  exact fun _ hδ => DGap.NewtonLineSearchRun.eventually_eq_newton_and_trial_error_le
    hg hcv hF ha hab hrun hcl hconv hρ hp hlim hsol hCRCQ hμ hD hδ

end FacchineiPang.Chapter10
