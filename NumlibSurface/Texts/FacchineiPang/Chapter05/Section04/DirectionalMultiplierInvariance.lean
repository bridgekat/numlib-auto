/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Optimization.Constrained.DirectionalMultiplierInvariance
import NumlibSurface.Texts.FacchineiPang.Chapter05.Section04.ImplicitDirectionalAVI

/-!
# The directional AVI with any optimal directional multiplier
-/

open Constrained Filter Set Topology
open scoped RealInnerProductSpace

namespace FacchineiPang.Chapter05

variable {n m : ℕ} {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "P" => EuclideanSpace ℝ (Fin m)
local notation "M" => EuclideanSpace ℝ ι

/-- The all-multiplier conclusion of **Theorem 5.4.10** of
[facchinei2003finite] for an existing solution branch. The persistent
spanning property of the gradient families on joint multiplier supports
is stated explicitly. -/
theorem theorem_5_4_10_of_persistent_gradient_bases
    {g : ι → E × P → ℝ} {F : E × P → E} {u : P → E} {v : E} {p₀ dp : P}
    (hsol : IsVariationalInequalitySolution (fun y => F (y, p₀)) 0 0
      {y | ∀ i, g i (y, p₀) ≤ 0} (u p₀))
    (hF : ContDiffAt ℝ 1 F (u p₀, p₀)) (hg : ∀ i, ContDiffAt ℝ 2 (g i) (u p₀, p₀))
    (ha : ∀ i, DifferentiableAt ℝ (partialGradient (g i)) (u p₀, p₀))
    (hd : ∃ d : E, ∀ i, g i (u p₀, p₀) = 0 → ⟪partialGradient (g i) (u p₀, p₀), d⟫ < 0)
    (hD : HasRightLineDerivAt u v p₀ dp)
    (hbranch : ∀ᶠ p in 𝓝 p₀, IsVariationalInequalitySolution (fun y => F (y, p)) 0 0
      {y | ∀ i, g i (y, p) ≤ 0} (u p))
    (hbasis : ∀ J ⊆ {i | g i (u p₀, p₀) = 0},
      persistentGradientBasis (fun i => partialGradient (g i)) (u p₀, p₀) J) :
    let I := {i | g i (u p₀, p₀) = 0}
    let a := fun i => partialGradient (g i) (u p₀, p₀)
    let b := fun i => fderiv ℝ (g i) (u p₀, p₀) (0, dp)
    ∀ μ ∈ directionalCriticalMultipliers I a b (F (u p₀, p₀)),
      IsVariationalInequalitySolution (fun z =>
        fderiv ℝ (fun q => F q + ∑ i, μ i • partialGradient (g i) q) (u p₀, p₀) (z, dp))
        0 0 (directionalCriticalPrimalSet I a b (F (u p₀, p₀))) v := by
  dsimp only
  intro μ hμ
  obtain ⟨ell, hell, hVI⟩ := theorem_5_4_10_exists_optimal_multiplier hsol hF hg hd hD hbranch
  have hJ : {i | 0 < ell i ∨ 0 < μ i} ⊆ {i | g i (u p₀, p₀) = 0} := by
    intro i hi
    by_contra hn
    obtain h | h := hi
    · exact h.ne' (hell.1.2.1 i hn)
    · exact h.ne' (hμ.1.2.1 i hn)
  exact (isDirectionalAVI_iff_of_persistentGradientBasis (hF.differentiableAt one_ne_zero) ha
    hell hμ (hbasis _ hJ)).mp hVI

end FacchineiPang.Chapter05
