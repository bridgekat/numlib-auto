/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Optimization.Constrained.BoundedCRCQMultipliers
import Numlib.Optimization.Constrained.MultiplierLimits

/-!
# The bounded choice conclusion of CRCQ with multiplier attainment
-/

open Bornology Constrained Filter Set Topology

namespace FacchineiPang.Chapter03

variable {ι : Type*} [Fintype ι] {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "K" => inequalityFeasible

/-- **Lemma 3.2.8** of [facchinei2003finite] with feasible-relative CRCQ
and local existence of multipliers at solutions. The latter hypothesis
alone imposes no bound on any multiplier choice. -/
theorem lemma_3_2_8_crcq_of_eventually_exists_multiplier
    {g : ι → E → ℝ} {F : E → E} {x : E}
    (hg : ∀ i, ContDiff ℝ 2 (g i)) (hC : IsInequalityCRCQPoint g x)
    (hx : IsVariationalInequalitySolution F 0 0 (K g) x) (hF : ContinuousWithinAt F (K g) x)
    (hm : ∀ᶠ y in 𝓝 x, IsVariationalInequalitySolution F 0 0 (K g) y →
      (inequalityMultiplierSet (activeSet g y) (fun i => gradient (g i) y) (F y)).Nonempty) :
    HasFixedVISBCQAt F (fun (i : Fin 0) (_ : E) => i.elim0) g x := by
  let h (i : Fin 0) (_ : E) : ℝ := i.elim0
  have hK : feasible h g = K g := by ext y; simp [mem_feasible, inequalityFeasible]
  refine ⟨by rwa [hK], fun u hu hut => ?_⟩
  have hu' (k : ℕ) : IsVariationalInequalitySolution F 0 0 (K g) (u k) := hK ▸ hu k
  have huf : Tendsto u atTop (𝓝[K g] x) :=
    tendsto_nhdsWithin_iff.mpr ⟨hut, Eventually.of_forall fun k => (hu' k).1⟩
  have hload : ∃ B ≥ (0 : ℝ), ∀ᶠ k in atTop, ‖F (u k)‖ ≤ B :=
    ⟨‖F x‖ + 1, by positivity, ((hF.tendsto.comp huf).norm.eventually_lt_const
      (by linarith)).mono fun _ hk => hk.le⟩
  obtain ⟨l, hl, hstat⟩ := exists_bounded_inequality_multipliers_of_tendsto_of_crcq hg hC huf
    hload ((hut.eventually hm).mono fun k hk => hk (hu' k))
  let p (k : ℕ) : (Fin 0 → ℝ) × (ι → ℝ) := (0, l k)
  have hp : IsBounded (range p) := (isBounded_singleton.prod hl).subset (by
    rintro _ ⟨k, rfl⟩
    exact ⟨mem_singleton _, mem_range_self _⟩)
  refine ⟨p, hp, ?_⟩
  filter_upwards [hstat] with k hk
  rw [isVIKKTPoint_iff]
  refine ⟨hK.symm ▸ (hu' k).1, ?_, hk.1, fun i => ?_⟩
  · simpa only [p, vectorLagrangian, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
      using hk.2.2
  · by_cases hi : g i (u k) = 0
    · rw [hi, mul_zero]
    · change l k i * _ = 0
      rw [show (l k) i = 0 from hk.2.1 i hi, zero_mul]

end FacchineiPang.Chapter03
