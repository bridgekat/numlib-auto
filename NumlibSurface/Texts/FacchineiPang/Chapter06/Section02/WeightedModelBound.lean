/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Calculus.FDeriv.Bouligand.RootBound
import Numlib.Analysis.Variational.Inequality.CoerciveProjection
import NumlibSurface.Texts.FacchineiPang.Chapter06.Section02.PointwiseStability

/-!
# Natural residual bounds from weighted directional models
-/

open Filter Set Metric FacchineiPang.Chapter01
open scoped Topology

namespace FacchineiPang.Chapter06

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

private theorem weighted_direction_iff {C : Set E} (A : E →L[ℝ] E) (G : E →ₗ[ℝ] E) (d : E) :
    IsVariationalInequalitySolution G 0 (d - A d) C d ↔
      IsVariationalInequalitySolution (fun v => G v + A v - v) 0 0 C d := by
  rw [isVariationalInequalitySolution_zero_zero_iff]
  simp only [IsVariationalInequalitySolution, Pi.zero_apply, add_zero, sub_zero]
  change (d ∈ C ∧ ∀ v ∈ C, inner ℝ (d - A d) (v - d) ≤ inner ℝ (G d) (v - d)) ↔ _
  refine and_congr_right fun _ => forall_congr' fun v => imp_congr_right fun _ => ?_
  rw [show G d + A d - d = G d - (d - A d) by abel]
  simp only [inner_sub_left, sub_nonneg]

/-- The implications of Theorem 6.2.5 of [facchinei2003finite] from
the weighted projection representation. The forward direction uses
one weight for each direction. The reverse direction uses the same
directional derivative for every weight. -/
theorem theorem_6_2_5_of_weighted_models {ι : Type*}
    {K C : Set E} {F : E → E} {a : E} (hcl : IsClosed K) (hK : Convex ℝ K)
    (ha : a ∈ solutionSet K F) (A : E →L[ℝ] E) (G : ι → E →ₗ[ℝ] E)
    (hG : ∀ i, (G i).IsCoercive) {D : E → E}
    (hD : HasBouligandDerivativeAt (variationalInequalityNaturalMap K F) D a)
    (hSel : ∀ d, ∃ i, IsVariationalInequalitySolution (G i) 0 (d - A d) C (d - D d)) :
    let hR := ∀ i d, IsVariationalInequalitySolution (fun v => G i v + A v - v) 0 0 C d → d = 0
    let hB := ∃ c > (0 : ℝ), ∀ᶠ x in 𝓝 a,
      infDist x (solutionSet K F) ≤ c * ‖variationalInequalityNaturalMap K F x‖
    (hR → hB) ∧
    ((∀ᶠ x in 𝓝 a, x ∈ solutionSet K F → x = a) →
      (∀ i d, IsVariationalInequalitySolution (G i) 0 (d - A d) C (d - D d)) → hB → hR) := by
  have haK := (isVariationalInequalitySolution_zero_zero_iff.mp ha).1
  have hzero := (isVariationalInequalitySolution_iff_naturalMap_eq_zero ⟨a, haK⟩ hcl hK).mp ha
  dsimp only
  constructor
  · intro hR
    have hker (d : E) (hd : D d = 0) : d = 0 := by
      obtain ⟨i, hi⟩ := hSel d
      rw [hd, sub_zero] at hi
      exact hR i d ((weighted_direction_iff A (G i) d).mp hi)
    obtain ⟨c, hc, hb⟩ := hD.eventually_norm_sub_le_mul_norm_sub_of_kernel hker
    refine ⟨c, hc, hb.mono fun x hx => ?_⟩
    have he := infDist_le_dist_of_mem (x := x) ha
    rw [dist_eq_norm] at he
    rw [hzero, sub_zero] at hx
    exact he.trans hx
  · intro hi hAll hB i d hd
    obtain ⟨c, hc, hb⟩ := hB
    have he := eventually_infDist_solutionSet_eq_dist_of_isolated_solution ha hi
    have hbound : ∀ᶠ x in 𝓝 a, ‖x - a‖ ≤
        c * ‖variationalInequalityNaturalMap K F x - variationalInequalityNaturalMap K F a‖ := by
      filter_upwards [hb, he] with x hx he
      change infDist x (solutionSet K F) = dist x a at he
      rw [he, dist_eq_norm] at hx
      simpa only [hzero, sub_zero] using hx
    obtain ⟨c', _, hdir⟩ := hD.eventually_norm_sub_le_mul_norm_sub_iff.mp ⟨c, hc, hbound⟩
    have h₁ := (weighted_direction_iff A (G i) d).mpr hd
    obtain ⟨m, hm, hco⟩ := hG i
    have hd' := IsVariationalInequalitySolution.unique hm hco.isStronglyMonotoneWith h₁ (hAll i d)
    have hz : D d = 0 := by
      have he := congrArg (fun v : E => v - d) hd'
      have hcancel : d - D d - d = -D d := by abel
      rw [sub_self, hcancel] at he
      exact neg_eq_zero.mp he.symm
    simpa only [hz, norm_zero, mul_zero, norm_le_zero_iff] using hdir d

end FacchineiPang.Chapter06
