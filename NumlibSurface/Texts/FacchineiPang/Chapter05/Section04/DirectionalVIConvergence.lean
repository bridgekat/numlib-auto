/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Optimization.Constrained.DirectionalVIConvergence

/-!
# Uniform first-order remainder of the parameterized solution set
-/

open Constrained Filter Metric Set Topology
open scoped RealInnerProductSpace

namespace FacchineiPang.Chapter05

variable {ι : Type*} [Fintype ι] {n m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "P" => EuclideanSpace ℝ (Fin m)
local notation "M" => EuclideanSpace ℝ ι

private def feasibleSet (g : ι → E × P → ℝ) (p : P) : Set E :=
  {y | ∀ i, g i (y, p) ≤ 0}

private def localizedSolutions (g : ι → E × P → ℝ) (F : E × P → E)
    (N : Set E) (p : P) : Set E :=
  {y ∈ N | IsVariationalInequalitySolution (fun z => F (z, p)) 0 0 (feasibleSet g p) y}

/-- The first-order remainder limit of **Corollary 5.4.9(a)** of
[facchinei2003finite] under the common unique directional AVI condition. -/
theorem corollary_5_4_9_of_unique_directional_avi
    {g : ι → E × P → ℝ} {F : E × P → E} {x v : E} {p₀ dp : P} {N : Set E}
    {c : ℝ} (hc : 0 < c)
    (hsol : IsVariationalInequalitySolution (fun y => F (y, p₀)) 0 0 (feasibleSet g p₀) x)
    (hF : ContDiffAt ℝ 1 F (x, p₀)) (hg : ∀ i, ContDiffAt ℝ 2 (g i) (x, p₀))
    (hd : ∃ d : E, ∀ i, g i (x, p₀) = 0 → ⟪partialGradient (g i) (x, p₀), d⟫ < 0)
    (hex : ∀ᶠ t in 𝓝[>] (0 : ℝ), (localizedSolutions g F N (p₀ + t • dp)).Nonempty)
    (hbound : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ y ∈ localizedSolutions g F N (p₀ + t • dp), ‖y - x‖ ≤ c * t)
    (huniq :
      let I := {i | g i (x, p₀) = 0}
      let a := fun i => partialGradient (g i) (x, p₀)
      let b := fun i => fderiv ℝ (g i) (x, p₀) (0, dp)
      ∀ ell ∈ directionalCriticalMultipliers I a b (F (x, p₀)), ∀ w,
        IsVariationalInequalitySolution (fun z =>
          fderiv ℝ (fun q => F q + ∑ i, ell i • partialGradient (g i) q) (x, p₀) (z, dp))
          0 0 (directionalCriticalPrimalSet I a b (F (x, p₀))) w → w = v) :
    Tendsto (fun t => sSup ((fun y => ‖y - x - t • v‖ / t) ''
      localizedSolutions g F N (p₀ + t • dp))) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hb := hbound.mono fun _ h y hy hVi => h y ⟨hy, hVi⟩
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have he := eventually_norm_inv_smul_sub_lt_of_unique_directional_avi hsol
    (hF.differentiableAt one_ne_zero) hg hd hc hb huniq (half_pos hε)
  filter_upwards [he, hex, self_mem_nhdsWithin] with t hsmall hnon ht
  have htpos : 0 < t := ht
  let R := (fun y => ‖y - x - t • v‖ / t) '' localizedSolutions g F N (p₀ + t • dp)
  have hnonR : R.Nonempty := hnon.image _
  have hupper : ∀ r ∈ R, r ≤ ε / 2 := by
    rintro _ ⟨y, hy, rfl⟩
    have heq : ‖y - x - t • v‖ / t = ‖t⁻¹ • (y - x) - v‖ := by
      rw [div_eq_inv_mul, ← norm_smul_of_nonneg (inv_nonneg.mpr htpos.le), smul_sub, smul_smul,
        inv_mul_cancel₀ htpos.ne', one_smul]
    change ‖y - x - t • v‖ / t ≤ ε / 2
    rw [heq]
    exact (hsmall y hy.1 hy.2).le
  have hnonneg : 0 ≤ sSup R := by
    obtain ⟨y, hy⟩ := hnon
    exact (div_nonneg (norm_nonneg _) htpos.le).trans
      (le_csSup ⟨_, hupper⟩ (mem_image_of_mem _ hy))
  change dist (sSup R) 0 < ε
  rw [dist_zero_right, Real.norm_of_nonneg hnonneg]
  exact (csSup_le hnonR hupper).trans_lt (half_lt_self hε)

/-- The first-order remainder limit of **Corollary 5.4.9(b)** of
[facchinei2003finite] under the singleton multiplier condition. -/
theorem corollary_5_4_9_of_unique_multiplier
    {g : ι → E × P → ℝ} {F : E × P → E} {x v : E} {p₀ dp : P} {N : Set E}
    {c : ℝ} (hc : 0 < c)
    (hsol : IsVariationalInequalitySolution (fun y => F (y, p₀)) 0 0 (feasibleSet g p₀) x)
    (hF : ContDiffAt ℝ 1 F (x, p₀)) (hg : ∀ i, ContDiffAt ℝ 2 (g i) (x, p₀))
    (hd : ∃ d : E, ∀ i, g i (x, p₀) = 0 → ⟪partialGradient (g i) (x, p₀), d⟫ < 0)
    (hex : ∀ᶠ t in 𝓝[>] (0 : ℝ), (localizedSolutions g F N (p₀ + t • dp)).Nonempty)
    (hbound : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ y ∈ localizedSolutions g F N (p₀ + t • dp), ‖y - x‖ ≤ c * t)
    {ell : M} (hM : inequalityMultiplierSet {i | g i (x, p₀) = 0}
      (fun i => partialGradient (g i) (x, p₀)) (F (x, p₀)) = {ell})
    (huniq : ∀ w, IsVariationalInequalitySolution (fun z =>
      fderiv ℝ (fun q => F q + ∑ i, ell i • partialGradient (g i) q) (x, p₀) (z, dp))
      0 0 (directionalCriticalPrimalSet {i | g i (x, p₀) = 0}
        (fun i => partialGradient (g i) (x, p₀)) (fun i => fderiv ℝ (g i) (x, p₀) (0, dp))
        (F (x, p₀))) w → w = v) :
    Tendsto (fun t => sSup ((fun y => ‖y - x - t • v‖ / t) ''
      localizedSolutions g F N (p₀ + t • dp))) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  refine corollary_5_4_9_of_unique_directional_avi hc hsol hF hg hd hex hbound ?_
  dsimp only
  intro μ hμ
  have hm := hμ.1
  change μ ∈ inequalityMultiplierSet {i | g i (x, p₀) = 0}
    (fun i => partialGradient (g i) (x, p₀)) (F (x, p₀)) at hm
  rw [hM] at hm
  have heq := mem_singleton_iff.mp hm
  simpa only [heq] using huniq

end FacchineiPang.Chapter05
