/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Complementarity.Connectedness
import Numlib.Analysis.Variational.Inequality.Complementarity.MinSelection
import Numlib.Analysis.Variational.Inequality.Complementarity.Merit.Regularity
import Numlib.Analysis.Variational.Inequality.Product.Connectedness

/-!
# Small Fischer–Burmeister merit sublevels
-/

open Bornology Filter Numlib.Optimization Set Topology

namespace Complementarity

variable {ι : Type*} [Fintype ι]

local notation "E" => EuclideanSpace ℝ ι

private theorem naturalMap_orthant_eq_minResidual (F : E → E) (x : E) :
    variationalInequalityNaturalMap (nonnegOrthant ι) F x = minResidual id F x := by
  rw [variationalInequalityNaturalMap, bestApprox_nonnegOrthant]
  ext i
  simp only [PiLp.sub_apply, minResidual_apply, id_eq]
  rcases le_total (x i) (F x i) with h | h
  · rw [max_eq_left (sub_nonpos.mpr h), sub_zero, min_eq_left h]
  · rw [max_eq_right (sub_nonneg.mpr h), sub_sub_cancel, min_eq_right h]

/-- A continuous P₀ field with nonempty bounded solution set has a
bounded positive Fischer–Burmeister merit sublevel. -/
theorem exists_pos_isBounded_fischerBurmeisterMerit_sublevel {F : E → E}
    (hF : Continuous F) (hP : ProductVI.IsPZeroOn F univ)
    (hne : {x | IsNonlinearSolution F x}.Nonempty)
    (hB : IsBounded {x | IsNonlinearSolution F x}) :
    ∃ η > (0 : ℝ), IsBounded {x | fischerBurmeisterMerit F x ≤ η} := by
  let K (_ : ι) := Ici (0 : ℝ)
  have hK : ProductVI.feasible K = nonnegOrthant ι := by
    ext x
    simp [ProductVI.feasible, K]
  have hcl (i : ι) : IsClosed (K i) := isClosed_Ici
  have hc (i : ι) : Convex ℝ (K i) := convex_Ici _
  let S := {x | IsVariationalInequalitySolution F 0 0 (ProductVI.feasible K) x}
  have hS : S = {x | IsNonlinearSolution F x} := by
    simp only [S, hK, isVariationalInequalitySolution_iff_isNonlinearSolution]
  have hScl : IsClosed S :=
    isClosed_setOf_isVariationalInequalitySolution_zero_zero
      (ProductVI.isClosed_feasible hcl) hF.continuousOn
  have hcomp := Metric.isCompact_of_isClosed_isBounded hScl (hS.symm ▸ hB)
  have hSne : S.Nonempty := hS.symm ▸ hne
  obtain ⟨r, hr, hR⟩ := hP.exists_pos_isBounded_naturalMap_sublevel hF hcl hc hSne hcomp
  let c : ℝ := 2 / (2 + √(2 : ℝ))
  have hc₀ : 0 < c := by dsimp [c]; positivity
  refine ⟨(c * r) ^ 2 / 2, by positivity, hR.subset fun x hx ↦ ?_⟩
  change ‖variationalInequalityNaturalMap (ProductVI.feasible K) F x‖ ≤ r
  rw [hK, naturalMap_orthant_eq_minResidual]
  have hnorm : (c * ‖minResidual id F x‖) ^ 2 ≤ ‖fischerBurmeisterResidual F x‖ ^ 2 := by
    rw [mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have hh := pow_le_pow_left₀ (mul_nonneg hc₀.le (abs_nonneg _))
      (abs_fischerBurmeister_bounds_min (x i) (F x i)).1 2
    rw [mul_pow, sq_abs, sq_abs] at hh
    simpa only [minResidual_apply, id_eq, fischerBurmeisterResidual_apply] using hh
  have hFbound : ‖fischerBurmeisterResidual F x‖ ^ 2 ≤ (c * r) ^ 2 := by
    change ‖fischerBurmeisterResidual F x‖ ^ 2 / 2 ≤ (c * r) ^ 2 / 2 at hx
    linarith only [hx]
  exact le_of_mul_le_mul_left
    ((sq_le_sq₀ (mul_nonneg hc₀.le (norm_nonneg _)) (mul_nonneg hc₀.le hr.le)).mp
      (hnorm.trans hFbound)) hc₀

/-- Convergence of the Fischer–Burmeister merit to zero implies bounded
iterates if the merit has a bounded positive sublevel. -/
theorem isBounded_range_of_tendsto_fischerBurmeisterMerit_zero {F : E → E} {x : ℕ → E}
    {η : ℝ} (hη : 0 < η) (hB : IsBounded {y | fischerBurmeisterMerit F y ≤ η})
    (h : Tendsto (fun k ↦ fischerBurmeisterMerit F (x k)) atTop (𝓝 0)) :
    IsBounded (range x) := by
  have hev := h.eventually (gt_mem_nhds hη)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  have hpre : IsBounded (x '' Iio N) := (Set.finite_Iio N).image x |>.isBounded
  refine (hpre.union hB).subset ?_
  rintro _ ⟨k, rfl⟩
  rcases lt_or_ge k N with hk | hk
  · exact Or.inl (mem_image_of_mem x hk)
  · exact Or.inr (hN k hk).le

end Complementarity
