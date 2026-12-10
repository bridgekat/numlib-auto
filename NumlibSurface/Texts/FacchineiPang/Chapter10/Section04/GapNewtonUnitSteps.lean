/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Numlib.Analysis.Variational.Inequality.Gap.NewtonUnitSteps
import Numlib.Nonlinear.Order
import NumlibSurface.Texts.FacchineiPang.Chapter10.Section04.GapNewtonLocalConvergence

/-!
# Unit steps and Q-superlinear D-gap Newton convergence
-/

open Constrained Filter LineSearch Set Topology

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

/-- **Theorem 10.4.9(d)(ii)** of [facchinei2003finite].
The Armijo test eventually accepts every full Newton step. -/
theorem theorem_10_4_9_d_ii (hg : ∀ j, ContDiff ℝ 2 (g j))
    (hcv : ∀ j, ConvexOn ℝ univ (g j)) (hF : ContDiff ℝ 1 F)
    (ha : 0 < a) (hab : a < b) (hρ : 0 < ρ) (hp : 2 < p)
    (hγ : γ ∈ Ioo (0 : ℝ) (1 / 2)) (hrun : algorithm_10_4_8 hg hcv F a b ρ p γ x d i)
    (hη : StrictMono η) (hy : Tendsto (x ∘ η) atTop (𝓝 y))
    (hsol : IsVariationalInequalitySolution F 0 0 (inequalityFeasible g) y)
    (hCRCQ : IsInequalityCRCQPoint g y)
    (hμ : a + b⁻¹ * ‖fderiv ℝ F y‖ ^ 2 < μ)
    (hD : let D := fderiv ℝ F y; ((D + D.adjoint : E →L[ℝ] E) : E →ₗ[ℝ] E).IsCoerciveWith μ) :
    ∀ᶠ k in atTop, i k = 0 ∧ x (k + 1) = x k + d k := by
  obtain ⟨hcl, hconv⟩ := feasible_closed_convex hg hcv
  have hγ' : γ ∈ Ioo (0 : ℝ) 1 := ⟨hγ.1, hγ.2.trans (by norm_num)⟩
  have hlim := theorem_10_4_9_d_convergence hg hcv hF ha hab hρ (one_lt_two.trans hp) hγ'
    hrun hη hy hsol hCRCQ hμ hD
  have hunit := DGap.NewtonLineSearchRun.eventually_unitStep hg hcv hF ha hab hrun hcl hconv hρ hp
    hγ.2 hlim hsol hCRCQ hμ hD
  filter_upwards [hunit] with k hk
  exact ⟨hk, by rw [hrun.next, hk]; simp [dyadicStep]⟩

/-- **Theorem 10.4.9(d)(iii), Q-superlinear conclusion**, of [facchinei2003finite].
The actual safeguarded Newton iterates converge Q-superlinearly. -/
theorem theorem_10_4_9_d_superlinear (hg : ∀ j, ContDiff ℝ 2 (g j))
    (hcv : ∀ j, ConvexOn ℝ univ (g j)) (hF : ContDiff ℝ 1 F)
    (ha : 0 < a) (hab : a < b) (hρ : 0 < ρ) (hp : 2 < p)
    (hγ : γ ∈ Ioo (0 : ℝ) (1 / 2)) (hrun : algorithm_10_4_8 hg hcv F a b ρ p γ x d i)
    (hη : StrictMono η) (hy : Tendsto (x ∘ η) atTop (𝓝 y))
    (hsol : IsVariationalInequalitySolution F 0 0 (inequalityFeasible g) y)
    (hCRCQ : IsInequalityCRCQPoint g y)
    (hμ : a + b⁻¹ * ‖fderiv ℝ F y‖ ^ 2 < μ)
    (hD : let D := fderiv ℝ F y; ((D + D.adjoint : E →L[ℝ] E) : E →ₗ[ℝ] E).IsCoerciveWith μ) :
    ConvergesSuperlinearly x y := by
  obtain ⟨hcl, hconv⟩ := feasible_closed_convex hg hcv
  have hγ' : γ ∈ Ioo (0 : ℝ) 1 := ⟨hγ.1, hγ.2.trans (by norm_num)⟩
  have hlim := theorem_10_4_9_d_convergence hg hcv hF ha hab hρ (one_lt_two.trans hp) hγ'
    hrun hη hy hsol hCRCQ hμ hD
  have hne : (inequalityFeasible g).Nonempty := ⟨y, hsol.1⟩
  let f := DGap.value (inequalityFeasible g) LinearMap.id F a b
  have hI : (LinearMap.id : E →ₗ[ℝ] E).IsSymmetricCoercive := DGap.isSymmetricCoercive_id
  have hzero := (DGap.value_eq_zero_iff hne hcl hconv hI.isCoercive
    hI.isSymmetric ha hab F y).mpr hsol
  have hmin : IsLocalMin f y := IsMinOn.isLocalMin (s := univ)
    (fun z _ => hzero.trans_le (DGap.value_nonneg hne hcl hconv hI.isCoercive
      hI.isSymmetric ha hab F z)) univ_mem
  have hgy : gradient f y = 0 := by rw [gradient, hmin.fderiv_eq_zero, map_zero]
  have hxne (k : ℕ) : x k ≠ y := fun h =>
    hrun.nonstationary k (by simpa only [h] using hgy)
  rw [convergesSuperlinearly_iff_tendsto_ratio hxne]
  refine Metric.tendsto_nhds.mpr fun δ hδ => ?_
  have he := DGap.NewtonLineSearchRun.eventually_superlinear hg hcv hF ha hab hrun
    hcl hconv hρ hp hγ.2 hlim hsol hCRCQ hμ hD (half_pos hδ)
  filter_upwards [he] with k hk
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (norm_nonneg _) (norm_nonneg _))]
  have hn := norm_pos_iff.mpr (sub_ne_zero.mpr (hxne k))
  exact ((div_le_iff₀ hn).mpr hk).trans_lt (half_lt_self hδ)

end FacchineiPang.Chapter10
