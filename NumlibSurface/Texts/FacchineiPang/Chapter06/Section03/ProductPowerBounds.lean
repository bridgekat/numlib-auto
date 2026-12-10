/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
import Numlib.Analysis.Variational.Inequality.Product.PowerMonotonicity

/-!
# Global Hölder error bounds on products
-/

open Bornology Metric ProductVI Set

namespace FacchineiPang.Chapter06

variable {ι : Type*} [Fintype ι] {E : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
  [∀ i, FiniteDimensional ℝ (E i)]

local notation "V" => PiLp 2 E

/-- **Remark 6.3.2** of [facchinei2003finite]. Under the displayed global
blockwise power condition, either increment hypothesis of Proposition 6.3.1
gives a global Hölder error bound. The product is assumed nonempty so that
the solution exists. -/
theorem remark_6_3_2
    {K : ∀ i, Set (E i)} {F : V → V} {ξ : ℝ}
    (hne : (feasible K).Nonempty) (hcl : ∀ i, IsClosed (K i))
    (hcv : ∀ i, Convex ℝ (K i)) (hF : Continuous F) (hξ : 1 < ξ)
    (hP : ∃ μ > (0 : ℝ), ∀ x y, ∃ i, μ * ‖x - y‖ ^ ξ ≤ blockPairing F x y i) :
    ∃ a, IsVariationalInequalitySolution F 0 0 (feasible K) a ∧
      (∀ b, IsVariationalInequalitySolution F 0 0 (feasible K) b → b = a) ∧
      (((∃ L > (0 : ℝ), ∀ x, ‖F x - F a‖ ≤ L * ‖x - a‖) ∨
        IsCompact (feasible K) ∧ LocallyLipschitzOn univ F) →
      ∃ c > (0 : ℝ), ∀ x, ‖x - a‖ ≤ c *
        max ‖variationalInequalityNaturalMap (feasible K) F x‖
          (‖variationalInequalityNaturalMap (feasible K) F x‖ ^ (1 / (ξ - 1)))) := by
  obtain ⟨μ, hμ, hP⟩ := hP
  obtain ⟨a, ha, huniq⟩ := existsUnique_solution_of_blockPower hne hcl hcv hF.continuousOn
    hξ hμ (fun x _ y _ => hP x y)
  refine ⟨a, ha, huniq, ?_⟩
  let C (L : ℝ) := ((1 + L) / μ) ^ (1 / (ξ - 1))
  have hc {L : ℝ} (hL : 0 ≤ L) : 0 < C L := Real.rpow_pos_of_pos (by positivity) _
  have hbound {x : V} {L : ℝ} (hL : 0 ≤ L) (hx : ‖F x - F a‖ ≤ L * ‖x - a‖) :
      ‖x - a‖ ≤ C L * ‖variationalInequalityNaturalMap (feasible K) F x‖ ^ (1 / (ξ - 1)) :=
    norm_sub_le_rpow_naturalMap_of_blockPower hcl hcv ha hξ hμ (hP x a) hL hx
  rintro (⟨L, hL, hLip⟩ | ⟨hK, hLoc⟩)
  · exact ⟨C L, hc hL.le, fun x => (hbound hL.le (hLip x)).trans
      (mul_le_mul_of_nonneg_left (le_max_right _ _) (hc hL.le).le)⟩
  obtain ⟨R, hR, hR'⟩ := hK.isBounded.exists_pos_norm_le
  have haK := (isVariationalInequalitySolution_zero_zero_iff.mp ha).1
  let B := closedBall (0 : V) (3 * R)
  have haB : a ∈ B := by
    change dist a (0 : V) ≤ 3 * R
    rw [dist_zero_right]
    linarith only [hR' a haK, hR]
  obtain ⟨L, hL⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_closedBall (0 : V) (3 * R)) (hLoc.mono (subset_univ _))
  let c : ℝ := max 2 (C L)
  have hc' : (0 : ℝ) < c := (by norm_num : (0 : ℝ) < 2).trans_le (le_max_left _ _)
  refine ⟨c, hc', fun x => ?_⟩
  let r := ‖variationalInequalityNaturalMap (feasible K) F x‖
  change ‖x - a‖ ≤ c * max r (r ^ (1 / (ξ - 1)))
  by_cases hx : x ∈ B
  · have hInc : ‖F x - F a‖ ≤ (L : ℝ) * ‖x - a‖ := by
      simpa only [dist_eq_norm] using hL.dist_le_mul x hx a haB
    exact (hbound (NNReal.coe_nonneg L) hInc).trans (mul_le_mul (le_max_right _ _)
      (le_max_right _ _) (Real.rpow_nonneg (norm_nonneg _) _) (hc'.le))
  · let p := bestApprox (feasible K) (x - F x)
    have hp : p ∈ feasible K :=
      bestApprox_mem hne (isClosed_feasible hcl) (convex_feasible hcv) _
    have hx' : 3 * R < ‖x‖ := by
      change ¬ dist x (0 : V) ≤ 3 * R at hx
      rwa [dist_zero_right, not_le] at hx
    have hxnorm := norm_add_le (x - p) p
    rw [sub_add_cancel] at hxnorm
    have hr : 2 * R ≤ r := by
      change ‖x‖ ≤ r + ‖p‖ at hxnorm
      linarith only [hxnorm, hx', hR' p hp]
    have hpa := norm_sub_le p a
    have hxpa := norm_add_le (x - p) (p - a)
    rw [sub_add_sub_cancel] at hxpa
    change ‖x - a‖ ≤ r + ‖p - a‖ at hxpa
    have hfar : ‖x - a‖ ≤ 2 * r := by linarith only [hxpa, hpa, hr, hR' p hp, hR' a haK]
    exact hfar.trans (mul_le_mul (le_max_left _ _) (le_max_left _ _) (norm_nonneg _) hc'.le)

end FacchineiPang.Chapter06
