/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.InnerProductSpace.Projection.RelaxedMultipliers
import Numlib.Optimization.Constrained.BoundedCRCQMultipliers
import NumlibSurface.Texts.FacchineiPang.Chapter04.Section04.DirectionalProjection

/-!
# Projection SBCQ from nearby multiplier attainment under CRCQ
-/

open Bornology Constrained Filter InnerProductSpace Set Topology

namespace FacchineiPang.Chapter04

variable {ι : Type*} [Fintype ι] {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "K" => inequalityFeasible

/-- Under feasible-relative CRCQ, existence of projection multipliers
throughout a neighborhood gives the sequential boundedness qualification
used in **Section 4.4** of [facchinei2003finite]. -/
theorem hasProjectionSBCQAt_of_crcq_of_eventually_exists_multiplier
    {g : ι → E → ℝ} {z : E} (hg : ∀ i, ContDiff ℝ 2 (g i))
    (hcl : IsClosed (K g)) (hcv : Convex ℝ (K g))
    (hC : IsInequalityCRCQPoint g (bestApprox (K g) z))
    (hm : ∀ᶠ q in 𝓝 z, (projectionMultiplierSet g q).Nonempty) :
    HasProjectionSBCQAt (fun i : Fin 0 => i.elim0 : Fin 0 → E →ᵃ[ℝ] ℝ) g z := by
  let h (i : Fin 0) : E →ᵃ[ℝ] ℝ := i.elim0
  have hK : feasible (fun i => (h i : E → ℝ)) g = K g := by
    ext y
    simp [mem_feasible, inequalityFeasible]
  let P := bestApprox (K g)
  have hne : (K g).Nonempty := ⟨P z, hC.1⟩
  have hp := (lipschitzWith_bestApprox hne hcl hcv).continuous
  intro q hq
  have hpq : Tendsto (P ∘ q) atTop (𝓝[K g] P z) :=
    tendsto_nhdsWithin_iff.mpr ⟨(hp.tendsto z).comp hq,
      Eventually.of_forall fun k => bestApprox_mem hne hcl hcv (q k)⟩
  let a (k : ℕ) := P (q k) - q k
  have halim : Tendsto a atTop (𝓝 (P z - z)) := ((hp.tendsto z).comp hq).sub hq
  have hload : ∃ B ≥ (0 : ℝ), ∀ᶠ k in atTop, ‖a k‖ ≤ B :=
    ⟨‖P z - z‖ + 1, by positivity, (halim.norm.eventually_lt_const (by linarith)).mono
      fun _ hk => hk.le⟩
  have hm' : ∀ᶠ k in atTop, (inequalityMultiplierSet (activeSet g (P (q k)))
      (fun i => gradient (g i) (P (q k))) (a k)).Nonempty := by
    filter_upwards [hq.eventually hm] with k ⟨l, hl⟩
    refine ⟨WithLp.toLp 2 l, hl.1, hl.2.1, ?_⟩
    change a k + ∑ j, l j • gradient (g j) (P (q k)) = 0
    rw [show ∑ j, l j • gradient (g j) (P (q k)) = q k - P (q k) from hl.2.2]
    change P (q k) - q k + (q k - P (q k)) = 0
    abel
  obtain ⟨l, hl, hstat⟩ :=
    exists_bounded_inequality_multipliers_of_tendsto_of_crcq hg hC hpq hload hm'
  let p (k : ℕ) : (Fin 0 → ℝ) × (ι → ℝ) := (0, l k)
  have hb : IsBounded (range p) := (isBounded_singleton.prod hl).subset (by
    rintro _ ⟨k, rfl⟩
    exact ⟨mem_singleton _, mem_range_self _⟩)
  refine ⟨p, hb, ?_⟩
  filter_upwards [hstat] with k hk
  change IsVIKKTPoint (fun y => y - q k) (fun i => (h i : E → ℝ)) g
    (bestApprox (feasible (fun i => (h i : E → ℝ)) g) (q k)) (p k).1 (p k).2
  rw [hK, isVIKKTPoint_iff]
  refine ⟨hK.symm ▸ bestApprox_mem hne hcl hcv (q k), ?_, hk.1, fun i => ?_⟩
  · simpa only [p, a, P, Function.comp_apply, vectorLagrangian, Finset.univ_eq_empty,
      Finset.sum_empty, add_zero]
      using hk.2.2
  · by_cases hi : g i (P (q k)) = 0
    · rw [show g i (bestApprox (K g) (q k)) = 0 from hi, mul_zero]
    · change l k i * _ = 0
      rw [show (l k) i = 0 from hk.2.1 i hi, zero_mul]

end FacchineiPang.Chapter04
