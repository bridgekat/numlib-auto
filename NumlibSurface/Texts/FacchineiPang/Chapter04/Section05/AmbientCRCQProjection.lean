/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Optimization.Constrained.AmbientCRCQ
import Numlib.Optimization.Constrained.VariationalInequality
import NumlibSurface.Texts.FacchineiPang.Chapter04.Section05.DirectionalProjection
import NumlibSurface.Texts.FacchineiPang.Chapter04.Section05.ProjectionCharts
import NumlibSurface.Texts.FacchineiPang.Chapter04.Section05.RelaxedMultiplierContinuity

/-!
# Projection charts and directional formulas under ambient CRCQ
-/

open Constrained ConvexAnalysis Filter InnerProductSpace Metric Set Topology
open scoped RealInnerProductSpace

namespace FacchineiPang.Chapter04

variable {n m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "K" => inequalityFeasible
local notation "H" => (fun (i : Fin 0) (_ : E) => Fin.elim0 i)

private theorem feasible_empty_eq (g : Fin m → E → ℝ) : feasible H g = K g := by
  ext y
  simp [mem_feasible, inequalityFeasible]

private theorem inequality_crcq_of_ambient {g : Fin m → E → ℝ} {x : E}
    (hC : IsAmbientCRCQPoint H g x) : IsInequalityCRCQPoint g x := by
  refine ⟨feasible_empty_eq g ▸ hC.1, ?_⟩
  filter_upwards [hC.2.filter_mono (show 𝓝[K g] x ≤ 𝓝 x from nhdsWithin_le_nhds)]
    with y hr J hJ
  let emb : Fin m ↪ Fin 0 ⊕ Fin m := ⟨Sum.inr, Sum.inr_injective⟩
  have hspan (q : E) : (Set.range fun j : J.map emb => gradient (Sum.elim H g j) q) =
      (Set.range fun j : J => gradient (g j) q) := by
    ext v
    constructor
    · rintro ⟨⟨i, hi⟩, rfl⟩
      obtain ⟨j, hj, he⟩ := Finset.mem_map.mp hi
      subst i
      exact ⟨⟨j, hj⟩, rfl⟩
    · rintro ⟨⟨j, hj⟩, rfl⟩
      exact ⟨⟨emb j, Finset.mem_map.mpr ⟨j, hj, rfl⟩⟩, rfl⟩
  have hr' := hr (J.map emb) fun j hj k hk => by
    obtain ⟨i, hi, hei⟩ := Finset.mem_map.mp hj
    have he : i = k := Sum.inr.inj (hei.trans hk)
    exact he ▸ hJ hi
  change Module.finrank ℝ (Submodule.span ℝ
    (Set.range fun j : J.map emb => gradient (Sum.elim H g j) y)) =
    Module.finrank ℝ (Submodule.span ℝ
      (Set.range fun j : J.map emb => gradient (Sum.elim H g j) x)) at hr'
  rw [hspan, hspan] at hr'
  exact hr'

/-- Ambient CRCQ at a projected point supplies the nearby multiplier
existence needed by the chart and directional projector theorems. -/
theorem eventually_hasProjectionMultiplier_of_ambient_crcq
    {g : Fin m → E → ℝ} (hg : ∀ i, ContDiff ℝ 2 (g i))
    (hcv : ∀ i, ConvexOn ℝ univ (g i)) {z : E}
    (hC : IsAmbientCRCQPoint H g (bestApprox (K g) z)) :
    ∀ᶠ q in 𝓝 z, HasProjectionMultiplier g q := by
  let P := bestApprox (K g)
  have hK : K g = ⋂ j, {y | g j y ≤ 0} := by ext y; simp [inequalityFeasible]
  have hcl : IsClosed (K g) := hK ▸ isClosed_iInter fun j =>
    isClosed_le (hg j).continuous continuous_const
  have hc : Convex ℝ (K g) := hK ▸ convex_iInter fun j => by simpa using (hcv j).convex_le 0
  have hne : (K g).Nonempty := ⟨P z, feasible_empty_eq g ▸ hC.1⟩
  have hPc := (lipschitzWith_bestApprox hne hcl hc).continuous
  filter_upwards [(hPc.tendsto z).eventually
    (hC.eventually (fun i => (hg i).continuous.continuousAt))] with q hq
  have hp : P q ∈ K g := bestApprox_mem hne hcl hc q
  have hpf : P q ∈ feasible H g := (feasible_empty_eq g).symm ▸ hp
  have hvi : IsVariationalInequalitySolution (fun y => y - q) 0 0 (feasible H g) (P q) := by
    rw [feasible_empty_eq, isVariationalInequalitySolution_zero_zero_iff]
    refine ⟨hp, fun y hy => ?_⟩
    rw [← neg_sub, inner_neg_left, neg_nonneg]
    exact inner_sub_bestApprox_le_zero hne hcl hc q y hy
  obtain ⟨μ, l, hmult⟩ :=
    exists_viKKTPoint_of_isAbadiePoint hvi ((hq hpf).isAbadiePoint (fun i => Fin.elim0 i) hg)
  refine ⟨l, hmult.nonneg, fun i hi => hmult.eq_zero_of_notMem_activeSet hi, ?_⟩
  have hs := (isVIKKTPoint_iff.mp hmult).2.1
  simp only [vectorLagrangian, Finset.univ_eq_empty, Finset.sum_empty, add_zero] at hs
  simpa only [neg_sub] using eq_neg_of_add_eq_zero_right hs

/-- **Theorem 4.5.2** of [facchinei2003finite] under ambient CRCQ. -/
theorem theorem_4_5_2_of_ambient_crcq {g : Fin m → E → ℝ} (hg : ∀ j, ContDiff ℝ 2 (g j))
    (hcv : ∀ j, ConvexOn ℝ univ (g j)) (z : E)
    (hC : IsAmbientCRCQPoint H g (bestApprox (K g) z)) :
    definition_4_5_1 univ (bestApprox (K g)) z :=
  theorem_4_5_2_of_eventually_hasProjectionMultiplier hg hcv z
    (inequality_crcq_of_ambient hC) (eventually_hasProjectionMultiplier_of_ambient_crcq hg hcv hC)

/-- **Theorem 4.5.3** of [facchinei2003finite] under ambient CRCQ. -/
theorem theorem_4_5_3_of_ambient_crcq {g : Fin m → E → ℝ} (hg : ∀ j, ContDiff ℝ 2 (g j))
    (hcv : ∀ j, ConvexOn ℝ univ (g j)) (z : E)
    (hC : IsAmbientCRCQPoint H g (bestApprox (K g) z)) :
    let P := bestApprox (K g)
    let D := bouligandDerivative P z
    HasBouligandDerivativeAt P D z ∧
      ∀ l ∈ projectionMultiplierSet g z,
        let M := projectionNewtonMetric g Finset.univ (P z) (WithLp.toLp 2 fun j => l j)
        ∀ d u, IsVariationalInequalitySolution
          (fun v => M v - d) 0 0 (projectionCriticalCone (K g) z) u ↔ u = D d :=
  theorem_4_5_3_of_eventually_hasProjectionMultiplier hg hcv z
    (inequality_crcq_of_ambient hC) (eventually_hasProjectionMultiplier_of_ambient_crcq hg hcv hC)

/-- **Lemma 4.5.4** of [facchinei2003finite] under ambient CRCQ. -/
theorem lemma_4_5_4_of_ambient_crcq {g : Fin m → E → ℝ} (hg : ∀ j, ContDiff ℝ 2 (g j))
    (hcv : ∀ j, ConvexOn ℝ univ (g j)) (z : E)
    (hC : IsAmbientCRCQPoint H g (bestApprox (K g) z)) :
    (∀ᶠ y in 𝓝 z, (relaxedProjectionMultiplierSet g z y).Nonempty) ∧
      ∀ l ∈ projectionMultiplierSet g z,
        Tendsto (fun y => infDist l (relaxedProjectionMultiplierSet g z y)) (𝓝 z) (𝓝 0) :=
  lemma_4_5_4_of_eventually_hasProjectionMultiplier hg hcv z
    (inequality_crcq_of_ambient hC) (eventually_hasProjectionMultiplier_of_ambient_crcq hg hcv hC)


/-- **Corollary 4.5.5** of [facchinei2003finite] under ambient CRCQ. -/
theorem corollary_4_5_5_of_ambient_crcq {g : Fin m → E → ℝ}
    (hg : ∀ j, ContDiff ℝ 2 (g j)) (hcv : ∀ j, ConvexOn ℝ univ (g j)) (z : E)
    (hC : IsAmbientCRCQPoint H g (bestApprox (K g) z)) :
    let Diff := DifferentiableAt ℝ (bestApprox (K g)) z
    (Diff ↔ ∃ S : Submodule ℝ E, projectionCriticalCone (K g) z = (S : Set E)) ∧
      (Diff ↔ IsNondegenerateVISolution (K g) (fun y => y - z) (bestApprox (K g) z)) ∧
      (z ∈ K g →
        (Diff ↔ ∃ S : Submodule ℝ E, posTangentConeAt (K g) z = (S : Set E)) ∧
        (Diff ↔ (0 : E) ∈ intrinsicInterior ℝ (normalCone (innerₗ E) (K g) z))) :=
  corollary_4_5_5_of_eventually_hasProjectionMultiplier hg hcv z
    (inequality_crcq_of_ambient hC) (eventually_hasProjectionMultiplier_of_ambient_crcq hg hcv hC)

end FacchineiPang.Chapter04
