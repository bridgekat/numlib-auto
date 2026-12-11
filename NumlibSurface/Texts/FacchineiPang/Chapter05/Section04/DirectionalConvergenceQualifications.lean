/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.InnerProductSpace.Projection.ParametricSupport
import NumlibSurface.Texts.FacchineiPang.Chapter05.Section04.FixedSetDirectionalConvergence

/-!
# Directional convergence under SMFCQ or a locally constant feasible set
-/

open Constrained ConvexAnalysis Filter InnerProductSpace Set Topology
open scoped RealInnerProductSpace

namespace FacchineiPang.Chapter05

variable {ι : Type*} [Fintype ι] {n m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "P" => EuclideanSpace ℝ (Fin m)
local notation "M" => EuclideanSpace ℝ ι
local notation "K" => parametricInequalityFeasible

private def S (g : ι → E × P → ℝ) (F : E × P → E) (N : Set E) (p : P) : Set E :=
  {y ∈ N | IsVariationalInequalitySolution (fun z => F (z, p)) 0 0 (K g p) y}

/-- **Corollary 5.4.9(c)** of [facchinei2003finite] for a locally constant
feasible set. The reference slice gives a fixed representation of that
set and the complementarity problem uses its constraint gradients. -/
theorem corollary_5_4_9_locally_constant_feasible_set
    {g : ι → E × P → ℝ} {F : E × P → E} {x v : E} {p₀ dp : P} {N : Set E}
    {c : ℝ} (hc : 0 < c)
    (hconst : ∀ᶠ p in 𝓝 p₀, K g p = K g p₀)
    (hsol : IsVariationalInequalitySolution (fun y => F (y, p₀)) 0 0 (K g p₀) x)
    (hF : ContDiffAt ℝ 1 F (x, p₀))
    (hg : ∀ i, ContDiffAt ℝ 2 (fun z : E => g i (z, p₀)) x)
    (hd : ∃ d : E, ∀ i, g i (x, p₀) = 0 → ⟪partialGradient (g i) (x, p₀), d⟫ < 0)
    (hex : ∀ᶠ t in 𝓝[>] (0 : ℝ), (S g F N (p₀ + t • dp)).Nonempty)
    (hbound : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ y ∈ S g F N (p₀ + t • dp), ‖y - x‖ ≤ c * t)
    (huniq : ∀ ell ∈ inequalityMultiplierSet {i | g i (x, p₀) = 0}
        (fun i => partialGradient (g i) (x, p₀)) (F (x, p₀)), ∀ w,
      Complementarity.IsSolution (criticalConeAt (K g p₀) x (-F (x, p₀)))
        (fun z => fderiv ℝ F (x, p₀) (0, dp) +
          fderiv ℝ (fun q => F (q, p₀) + ∑ i, ell i • partialGradient (g i) (q, p₀)) x z) w →
          w = v) :
    Tendsto (fun t => sSup ((fun y => ‖y - x - t • v‖ / t) '' S g F N (p₀ + t • dp)))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  let p (t : ℝ) := p₀ + t • dp
  let G (i : ι) (z : E × P) := g i (z.1, p₀)
  have hp₀ : p 0 = p₀ := by simp [p]
  have hp : Continuous p := continuous_const.add (continuous_id.smul continuous_const)
  have ht : Tendsto p (𝓝[>] 0) (𝓝 p₀) :=
    (hp₀ ▸ (hp.continuousAt (x := 0)).tendsto).mono_left nhdsWithin_le_nhds
  have hS : ∀ᶠ t in 𝓝[>] 0, S g F N (p t) = S G F N (p t) :=
    (ht.eventually hconst).mono fun t hs => by
      have hK : K G (p t) = K g p₀ := rfl
      simp only [S, hs, hK]
  have hex' : ∀ᶠ t in 𝓝[>] 0, (S G F N (p t)).Nonempty :=
    (hex.and hS).mono fun _ ⟨ht, he⟩ => he ▸ ht
  have hb : ∀ᶠ t in 𝓝[>] 0, ∀ y ∈ N,
      IsVariationalInequalitySolution (fun z => F (z, p t)) 0 0 (K g p₀) y →
        ‖y - x‖ ≤ c * t :=
    (hbound.and hS).mono fun t ⟨ht, he⟩ y hy hs => ht y (he.symm ▸ ⟨hy, hs⟩)
  have h := corollary_5_4_9_fixed_constraints (g := fun i z => g i (z, p₀))
    hc hsol hF hg hd hex' hb huniq
  exact h.congr' (hS.mono fun t he => by
    change sSup ((fun y => ‖y - x - t • v‖ / t) '' S G F N (p t)) =
      sSup ((fun y => ‖y - x - t • v‖ / t) '' S g F N (p t))
    rw [he])

private theorem inequalityMultiplierSet_eq_singleton_of_smfcq
    {g : ι → E → ℝ} {F : E → E} {x : E} {ell : M}
    (hell : ell ∈ inequalityMultiplierSet (activeSet g x) (fun i => gradient (g i) x) (F x))
    (hq : IsSMFCQPoint (fun (_ : Fin 0) (_ : E) => 0) g x (fun i => ell i)) :
    inequalityMultiplierSet (activeSet g x) (fun i => gradient (g i) x) (F x) = {ell} := by
  classical
  let h : Fin 0 → E → ℝ := fun _ _ => 0
  have hKKT (l : M) (hl : l ∈ inequalityMultiplierSet (activeSet g x)
      (fun i => gradient (g i) x) (F x)) :
      IsVIKKTPoint F h g x 0 (fun i => l i) := by
    refine isVIKKTPoint_iff.mpr ⟨hq.1, ?_, hl.1, fun j => ?_⟩
    · simpa only [vectorLagrangian, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
        using hl.2.2
    · by_cases hj : j ∈ activeSet g x
      · rw [mem_activeSet.mp hj, mul_zero]
      · rw [hl.2.1 j hj, zero_mul]
  have hs := (isSMFCQPoint_iff_kktMultiplierSet_eq_singleton (hKKT ell hell)).mp hq
  ext l
  refine ⟨fun hl => ?_, fun hl => (mem_singleton_iff.mp hl).symm ▸ hell⟩
  have hL : ((0 : Fin 0 → ℝ), fun j => l j) ∈
      {p : (Fin 0 → ℝ) × (ι → ℝ) | IsVIKKTPoint F h g x p.1 p.2} := hKKT l hl
  rw [hs, mem_singleton_iff] at hL
  exact mem_singleton_iff.mpr (WithLp.ofLp_injective 2 (congrArg Prod.snd hL))

/-- **Corollary 5.4.9(b)** of [facchinei2003finite] with the strict
Mangasarian–Fromovitz condition at the base multiplier. -/
theorem corollary_5_4_9_of_smfcq
    {g : ι → E × P → ℝ} {F : E × P → E} {x v : E} {p₀ dp : P} {N : Set E}
    {c : ℝ} (hc : 0 < c)
    (hsol : IsVariationalInequalitySolution (fun y => F (y, p₀)) 0 0 (K g p₀) x)
    (hF : ContDiffAt ℝ 1 F (x, p₀)) (hg : ∀ i, ContDiffAt ℝ 2 (g i) (x, p₀))
    (hex : ∀ᶠ t in 𝓝[>] (0 : ℝ), (S g F N (p₀ + t • dp)).Nonempty)
    (hbound : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ y ∈ S g F N (p₀ + t • dp), ‖y - x‖ ≤ c * t)
    {ell : M} (hEll : ell ∈ inequalityMultiplierSet {i | g i (x, p₀) = 0}
      (fun i => partialGradient (g i) (x, p₀)) (F (x, p₀)))
    (hSM : IsSMFCQPoint (fun (_ : Fin 0) (_ : E) => 0) (fun i y => g i (y, p₀)) x
      (fun i => ell i))
    (huniq : ∀ w, IsVariationalInequalitySolution (fun z =>
      fderiv ℝ (fun q => F q + ∑ i, ell i • partialGradient (g i) q) (x, p₀) (z, dp))
      0 0 (directionalCriticalPrimalSet {i | g i (x, p₀) = 0}
        (fun i => partialGradient (g i) (x, p₀)) (fun i => fderiv ℝ (g i) (x, p₀) (0, dp))
        (F (x, p₀))) w → w = v) :
    Tendsto (fun t => sSup ((fun y => ‖y - x - t • v‖ / t) '' S g F N (p₀ + t • dp)))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hM := inequalityMultiplierSet_eq_singleton_of_smfcq (F := fun y => F (y, p₀)) hEll hSM
  obtain ⟨_, _, d, _, hd⟩ := isMFCQPoint_iff_direction.mp hSM.isMFCQPoint
  have hdir : ∃ d : E, ∀ i, g i (x, p₀) = 0 → ⟪partialGradient (g i) (x, p₀), d⟫ < 0 :=
    ⟨d, fun i hi => by simpa only [partialGradient, inner_gradient_left] using hd i hi⟩
  exact corollary_5_4_9_of_unique_multiplier hc hsol hF hg hdir hex hbound hM huniq

end FacchineiPang.Chapter05
