/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Calculus.FDeriv.Bouligand
import Numlib.Optimization.Constrained.ParametricAVI

/-!
# The directional AVI of an existing implicit solution branch
-/

open Constrained Filter Set Topology
open scoped RealInnerProductSpace

namespace FacchineiPang.Chapter05

variable {ι : Type*} [Fintype ι] {n m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "P" => EuclideanSpace ℝ (Fin m)
local notation "M" => EuclideanSpace ℝ ι

/-- Under the solution-branch and directional derivative hypotheses used
in **Theorem 5.4.10** of [facchinei2003finite], there is an optimal
directional multiplier whose AVI is solved by the derivative. -/
theorem theorem_5_4_10_exists_optimal_multiplier
    {g : ι → E × P → ℝ} {F : E × P → E} {u : P → E} {v : E} {p₀ dp : P}
    (hsol : IsVariationalInequalitySolution (fun y => F (y, p₀)) 0 0
      {y | ∀ i, g i (y, p₀) ≤ 0} (u p₀))
    (hF : ContDiffAt ℝ 1 F (u p₀, p₀)) (hg : ∀ i, ContDiffAt ℝ 2 (g i) (u p₀, p₀))
    (hd : ∃ d : E, ∀ i, g i (u p₀, p₀) = 0 → ⟪partialGradient (g i) (u p₀, p₀), d⟫ < 0)
    (hD : HasRightLineDerivAt u v p₀ dp)
    (hbranch : ∀ᶠ p in 𝓝 p₀, IsVariationalInequalitySolution (fun y => F (y, p)) 0 0
      {y | ∀ i, g i (y, p) ≤ 0} (u p)) :
    let I := {i | g i (u p₀, p₀) = 0}
    let a := fun i => partialGradient (g i) (u p₀, p₀)
    let b := fun i => fderiv ℝ (g i) (u p₀, p₀) (0, dp)
    ∃ ell ∈ directionalCriticalMultipliers I a b (F (u p₀, p₀)),
      IsVariationalInequalitySolution (fun z =>
        fderiv ℝ (fun q => F q + ∑ i, ell i • partialGradient (g i) q) (u p₀, p₀) (z, dp))
        0 0 (directionalCriticalPrimalSet I a b (F (u p₀, p₀))) v := by
  let t (k : ℕ) : ℝ := (k + 1 : ℝ)⁻¹
  have htPos (k : ℕ) : 0 < t k := by dsimp [t]; positivity
  have ht : Tendsto t atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall htPos⟩
    have h := (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
    change Tendsto (fun n : ℕ => ((↑(n + 1) : ℝ))⁻¹) atTop (𝓝 0) at h
    change Tendsto (fun n : ℕ => (↑n + (1 : ℝ))⁻¹) atTop (𝓝 0)
    simpa only [Nat.cast_add, Nat.cast_one] using h
  have ht0 := ht.mono_right nhdsWithin_le_nhds
  let p (k : ℕ) := p₀ + t k • dp
  have hp : Tendsto p atTop (𝓝 p₀) := by
    simpa only [p, zero_smul, add_zero] using
      (tendsto_const_nhds (x := p₀)).add (ht0.smul (tendsto_const_nhds (x := dp)))
  have hv := (hasRightLineDerivAt_iff_tendsto.mp hD).comp ht
  have hv' : Tendsto (fun k => (t k)⁻¹ • (u (p k) - u p₀)) atTop (𝓝 v) := hv
  have hu : Tendsto (fun k => u (p k)) atTop (𝓝 (u p₀)) := by
    have hh := (ht0.smul hv').add (tendsto_const_nhds (x := u p₀))
    rw [zero_smul, zero_add] at hh
    refine hh.congr' (Eventually.of_forall fun n => ?_)
    rw [smul_smul, mul_inv_cancel₀ (htPos n).ne', one_smul, sub_add_cancel]
  let q (k : ℕ) : E × P := (u (p k), p k)
  have hq : Tendsto q atTop (𝓝 (u p₀, p₀)) := hu.prodMk_nhds hp
  have hscaled : Tendsto (fun n => (t n)⁻¹ • (q n - (u p₀, p₀))) atTop (𝓝 (v, dp)) := by
    refine (hv'.prodMk_nhds (tendsto_const_nhds (x := dp))).congr' ?_
    exact Eventually.of_forall fun n => by
      change ((t n)⁻¹ • (u (p n) - u p₀), dp) =
        ((t n)⁻¹ • (u (p n) - u p₀), (t n)⁻¹ • (p₀ + t n • dp - p₀))
      rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ (htPos n).ne', one_smul]
  exact exists_directional_avi_of_tendsto_parametric_solutions hq
    (Eventually.of_forall fun n => inv_nonneg.mpr (htPos n).le)
    hscaled hsol (hp.eventually hbranch) (hF.differentiableAt one_ne_zero) hg hd

/-- **Theorem 5.4.10** of [facchinei2003finite] for a singleton base multiplier
set and an existing differentiable-in-the-direction solution branch. -/
theorem theorem_5_4_10_of_unique_multiplier
    {g : ι → E × P → ℝ} {F : E × P → E} {u : P → E} {v : E} {p₀ dp : P}
    (hsol : IsVariationalInequalitySolution (fun y => F (y, p₀)) 0 0
      {y | ∀ i, g i (y, p₀) ≤ 0} (u p₀))
    (hF : ContDiffAt ℝ 1 F (u p₀, p₀)) (hg : ∀ i, ContDiffAt ℝ 2 (g i) (u p₀, p₀))
    (hd : ∃ d : E, ∀ i, g i (u p₀, p₀) = 0 → ⟪partialGradient (g i) (u p₀, p₀), d⟫ < 0)
    (hD : HasRightLineDerivAt u v p₀ dp)
    (hbranch : ∀ᶠ p in 𝓝 p₀, IsVariationalInequalitySolution (fun y => F (y, p)) 0 0
      {y | ∀ i, g i (y, p) ≤ 0} (u p))
    {ell : M} (hM : inequalityMultiplierSet {i | g i (u p₀, p₀) = 0}
      (fun i => partialGradient (g i) (u p₀, p₀)) (F (u p₀, p₀)) = {ell}) :
    let I := {i | g i (u p₀, p₀) = 0}
    let a := fun i => partialGradient (g i) (u p₀, p₀)
    let b := fun i => fderiv ℝ (g i) (u p₀, p₀) (0, dp)
    ∀ μ ∈ directionalCriticalMultipliers I a b (F (u p₀, p₀)),
      IsVariationalInequalitySolution (fun z =>
        fderiv ℝ (fun q => F q + ∑ i, μ i • partialGradient (g i) q) (u p₀, p₀) (z, dp))
        0 0 (directionalCriticalPrimalSet I a b (F (u p₀, p₀))) v := by
  dsimp only
  intro μ hμ
  obtain ⟨ν, hν, hVI⟩ := theorem_5_4_10_exists_optimal_multiplier hsol hF hg hd hD hbranch
  have he (z : M) (hz : z ∈ inequalityMultiplierSet {i | g i (u p₀, p₀) = 0}
      (fun i => partialGradient (g i) (u p₀, p₀)) (F (u p₀, p₀))) : z = ell := by
    rw [hM] at hz
    exact mem_singleton_iff.mp hz
  rwa [he ν hν.1, ← he μ hμ.1] at hVI

end FacchineiPang.Chapter05
