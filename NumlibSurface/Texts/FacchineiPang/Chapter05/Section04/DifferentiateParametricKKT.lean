/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Optimization.Constrained.DifferentiateParametricKKT
import Numlib.Optimization.Constrained.ParametricMultiplierStability

/-!
# The directional KKT system for the implicit solution branch
-/

open Constrained Filter Set Topology

namespace FacchineiPang.Chapter05

variable {n m : ℕ} {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "P" => EuclideanSpace ℝ (Fin m)

/-- The equations satisfied by the primal and multiplier derivatives in
**Theorem 5.4.15(b)** of [facchinei2003finite]. This direction assumes an
existing primal-dual KKT branch, its right derivatives in the indicated
direction, and differentiability of the primal gradients. -/
theorem theorem_5_4_15_right_derivatives_solve_directional_kkt
    {g : ι → E × P → ℝ} {F : E × P → E} {u : P → E} {ell : ι → P → ℝ}
    {v : E} {μ : ι → ℝ} {p₀ dp : P}
    (hF : DifferentiableAt ℝ F (u p₀, p₀))
    (hg : ∀ i, DifferentiableAt ℝ (g i) (u p₀, p₀))
    (ha : ∀ i, DifferentiableAt ℝ (partialGradient (g i)) (u p₀, p₀))
    (hu : HasRightLineDerivAt u v p₀ dp) (hl : ∀ i, HasRightLineDerivAt (ell i) (μ i) p₀ dp)
    (hbase : (∀ i, 0 ≤ ell i p₀ ∧ g i (u p₀, p₀) ≤ 0 ∧ ell i p₀ * g i (u p₀, p₀) = 0) ∧
      F (u p₀, p₀) + ∑ i, ell i p₀ • partialGradient (g i) (u p₀, p₀) = 0)
    (hbranch : ∀ᶠ p in 𝓝 p₀,
      (∀ i, 0 ≤ ell i p ∧ g i (u p, p) ≤ 0 ∧ ell i p * g i (u p, p) = 0) ∧
      F (u p, p) + ∑ i, ell i p • partialGradient (g i) (u p, p) = 0) :
    let b := fun i => fderiv ℝ (g i) (u p₀, p₀) (v, dp)
    (fderiv ℝ (fun q => F q + ∑ i, ell i p₀ • partialGradient (g i) q) (u p₀, p₀) (v, dp) +
      ∑ i, μ i • partialGradient (g i) (u p₀, p₀) = 0) ∧
    (∀ i, 0 < ell i p₀ → b i = 0) ∧
    (∀ i, ell i p₀ = 0 → g i (u p₀, p₀) = 0 → 0 ≤ μ i ∧ b i ≤ 0 ∧ μ i * b i = 0) ∧
    (∀ i, g i (u p₀, p₀) < 0 → μ i = 0) := by
  let p (t : ℝ) := p₀ + t • dp
  have hp : HasDerivAt p dp 0 := by
    simpa [p] using ((hasDerivAt_id (0 : ℝ)).smul_const dp).const_add p₀
  have hq : HasDerivWithinAt (fun t => (u (p t), p t)) (v, dp) (Ici 0) 0 :=
    (show HasDerivWithinAt (fun t => u (p t)) v (Ici 0) 0 from hu).prodMk hp.hasDerivWithinAt
  have hp₀ : p 0 = p₀ := by simp [p]
  have hlim : Tendsto p (𝓝[>] (0 : ℝ)) (𝓝 p₀) := by
    rw [← hp₀]
    exact hp.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  simpa only [hp₀] using derivative_parametric_kkt_conditions
    (a := fun i => partialGradient (g i)) hq
    (show ∀ i, HasDerivWithinAt (fun t => ell i (p t)) (μ i) (Ici 0) 0 from hl)
    (by simpa only [hp₀] using hF) (by simpa only [hp₀] using ha)
    (by simpa only [hp₀] using hg) (by simpa only [hp₀] using hbase) (hlim.eventually hbranch)

end FacchineiPang.Chapter05
