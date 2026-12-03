/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Normed.Module.ErrorBound
import Numlib.Analysis.Convex.Recession.Cone
import Numlib.Analysis.Variational.Inequality.Product.NaturalMap
import Numlib.Analysis.Variational.Inequality.Complementarity.Connectedness
import Numlib.Analysis.Variational.Inequality.Complementarity.MinSelection

/-!
# Global bounds with the minimum complementarity residual

Local distance bounds and one bounded small sublevel give a weighted global
bound. Failure to remove the weight would yield a sequence escaping to
infinity whose residual and infeasibility both grow sublinearly.
-/

open Bornology ErrorBound Filter Metric Set
open scoped Topology

namespace Complementarity

variable {ι : Type*} [Fintype ι]

local notation "E" => EuclideanSpace ℝ ι

/-- The natural map on the nonnegative orthant is the coordinatewise minimum. -/
theorem naturalMap_orthant_eq_minResidual (F : E → E) (x : E) :
    variationalInequalityNaturalMap (nonnegOrthant ι) F x = minResidual id F x := by
  rw [variationalInequalityNaturalMap, bestApprox_nonnegOrthant]
  ext i
  simp only [PiLp.sub_apply, minResidual_apply, id_eq]
  rcases le_total (x i) (F x i) with h | h
  · rw [max_eq_left (sub_nonpos.mpr h), sub_zero, min_eq_left h]
  · rw [max_eq_right (sub_nonneg.mpr h), sub_sub_cancel, min_eq_right h]

/-- The componentwise negative part of a vector. -/
noncomputable def negativePart (x : E) : E :=
  WithLp.toLp 2 (fun i ↦ max 0 (-(x i)))

omit [Fintype ι] in
@[simp] theorem negativePart_apply (x : E) (i : ι) :
    negativePart x i = max 0 (-(x i)) := rfl

/-- The minimum residual norm controls the norms of both negative parts. -/
theorem norm_negativePart_le_norm_minResidual (F : E → E) (x : E) :
    ‖negativePart x‖ ≤ ‖minResidual id F x‖ ∧
      ‖negativePart (F x)‖ ≤ ‖minResidual id F x‖ := by
  have haux (u v : E) :
      ‖negativePart u‖ ≤ ‖minResidual id (fun _ : E ↦ v) u‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    apply Finset.sum_le_sum
    intro i _
    rw [minResidual_apply, id_eq, negativePart_apply]
    have hle : max 0 (-(u i)) ≤ |min (u i) (v i)| :=
      max_le (abs_nonneg _) ((neg_le_neg (min_le_left _ _)).trans (neg_le_abs _))
    simpa only [sq_abs] using pow_le_pow_left₀ (le_max_left _ _) hle 2
  refine ⟨haux x (F x), (haux (F x) x).trans_eq (congrArg norm ?_)⟩
  ext i
  simp [min_comm]

/-- A nonnegative auxiliary term gives a global linear distance bound if it
cannot have sublinear growth along escaping nonsolutions with sublinear
negative parts, provided the minimum residual bounds distance locally and
has a bounded positive sublevel. -/
theorem global_minResidual_bound_of_local_bounds {F : E → E} {r : E → ℝ}
    (hF : Continuous F) (hr : ∀ x, 0 ≤ r x)
    (hne : {x | IsNonlinearSolution F x}.Nonempty)
    (hnear : ∀ a, IsNonlinearSolution F a → ∃ c > (0 : ℝ),
      ∀ᶠ x in 𝓝 a, infDist x {y | IsNonlinearSolution F y} ≤ c * ‖minResidual id F x‖)
    (hb : ∃ ε > (0 : ℝ), IsBounded {x | ‖minResidual id F x‖ ≤ ε})
    (hgrowth : ∀ x : ℕ → E, (∀ k, minResidual id F (x k) ≠ 0) →
      Tendsto (fun k ↦ ‖x k‖) atTop atTop →
      Tendsto (fun k ↦ ‖negativePart (x k)‖ / ‖x k‖) atTop (𝓝 0) →
      Tendsto (fun k ↦ ‖negativePart (F (x k))‖ / ‖x k‖) atTop (𝓝 0) →
      ¬ Tendsto (fun k ↦ r (x k) / ‖x k‖) atTop (𝓝 0)) :
    ∃ C > (0 : ℝ), ∀ x,
      infDist x {y | IsNonlinearSolution F y} ≤ C * (‖minResidual id F x‖ + r x) := by
  let S := {x | IsNonlinearSolution F x}
  let m (x : E) := ‖minResidual id F x‖
  have hres : IsResidual m S :=
    ⟨fun _ ↦ norm_nonneg _, fun x ↦ norm_eq_zero.trans
      ((minResidual_eq_zero_iff (F := id) (G := F) (x := x)).trans
        (isNonlinearSolution_iff (F := F) (x := x)).symm)⟩
  have hmCont : Continuous m := by
    apply Continuous.norm
    rw [← funext (naturalMap_orthant_eq_minResidual F)]
    have hcl : IsClosed (nonnegOrthant ι) := by
      rw [show nonnegOrthant ι = ⋂ i, {x : E | 0 ≤ x i} by ext x; simp [nonnegOrthant]]
      exact isClosed_iInter fun i ↦ isClosed_le continuous_const (PiLp.continuous_apply 2 _ i)
    exact ProductVI.continuous_naturalMap ⟨0, fun _ ↦ le_rfl⟩ hcl
      (nonnegOrthantCone ι).convex hF
  obtain ⟨ε, hε, hεb⟩ := hb
  have hloc (a : E) (ha : a ∈ S) : ∃ c > (0 : ℝ), ∃ δ > (0 : ℝ),
      ∀ x ∈ ball a δ, infDist x S ≤ c * m x := by
    obtain ⟨c, hc, hc'⟩ := hnear a ha
    obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff_ball.mp hc'
    exact ⟨c, hc, δ, hδ, hδ'⟩
  obtain ⟨C, hC, hw⟩ := weighted_of_small_residual hne
    (small_residual_of_near_of_isBounded hres hmCont hε hεb hloc)
  by_contra! h
  have hchoice (k : ℕ) : ∃ x : E, ((k : ℝ) + 1) * (m x + r x) < infDist x S :=
    h ((k : ℝ) + 1) (by positivity)
  choose x hx using hchoice
  have hm₀ (k : ℕ) : minResidual id F (x k) ≠ 0 := by
    intro hz
    have hS : x k ∈ S := (hres.2 (x k)).mp (norm_eq_zero.mpr hz)
    have hdist : infDist (x k) S = 0 := infDist_zero_of_mem hS
    have hprod : 0 ≤ ((k : ℝ) + 1) * (m (x k) + r (x k)) :=
      mul_nonneg (by positivity) (add_nonneg (norm_nonneg _) (hr _))
    linarith only [hx k, hdist, hprod]
  have hdiverge : Tendsto (fun k ↦ ‖x k‖) atTop atTop := by
    apply Filter.tendsto_atTop.mpr
    intro R
    obtain ⟨K, hK⟩ := exists_nat_ge (C * (1 + R))
    filter_upwards [eventually_ge_atTop K] with k hk
    have hk₁ : C * (1 + R) ≤ (k : ℝ) := hK.trans (Nat.cast_le.mpr hk)
    have hnonneg : 0 ≤ (r (x k)) := hr _
    have hk₂ : ((k : ℝ) + 1) * m (x k) < C * (1 + ‖x k‖) * m (x k) :=
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hnonneg) (by positivity)).trans_lt
        ((hx k).trans_le (hw (x k)))
    have hlt := lt_of_mul_lt_mul_right hk₂ (norm_nonneg _)
    by_contra! hlt'
    have hc' := mul_le_mul_of_nonneg_left
      (add_le_add_left hlt'.le (1 : ℝ)) hC.le
    linarith only [hlt, hk₁, hc']
  obtain ⟨a, ha⟩ := hne
  have hBound : ∀ᶠ k in atTop,
      (m (x k) + r (x k)) / ‖x k‖ ≤ 2 * ((k : ℝ) + 1)⁻¹ := by
    filter_upwards [hdiverge.eventually_ge_atTop (max 1 ‖a‖)] with k hk
    have hk₀ : 0 < ‖x k‖ := zero_lt_one.trans_le ((le_max_left _ _).trans hk)
    have ha' : ‖a‖ ≤ ‖x k‖ := (le_max_right _ _).trans hk
    have hd : infDist (x k) S ≤ ‖x k‖ + ‖a‖ := by
      calc
        _ ≤ dist (x k) a := infDist_le_dist_of_mem ha
        _ ≤ _ := by rw [dist_eq_norm]; exact norm_sub_le _ _
    have hquot : m (x k) + r (x k) ≤ 2 * ‖x k‖ / ((k : ℝ) + 1) :=
      (le_div_iff₀ (by positivity)).mpr (by nlinarith only [hx k, hd, ha'])
    apply (div_le_iff₀ hk₀).mpr
    exact hquot.trans_eq (by rw [div_eq_mul_inv]; ring)
  have hT : Tendsto (fun k : ℕ ↦ 2 * ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      ConvexAnalysis.tendsto_inv_nat_add_one_atTop_nhds_zero.const_mul (2 : ℝ)
  have hsmall (f : ℕ → ℝ) (hf : ∀ k, 0 ≤ f k)
      (hf' : ∀ k, f k ≤ m (x k) + r (x k)) :
      Tendsto (fun k ↦ f k / ‖x k‖) atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun k ↦ div_nonneg (hf k) (norm_nonneg _))
      (hBound.mono fun k hk ↦ (div_le_div_of_nonneg_right (hf' k) (norm_nonneg _)).trans hk) hT
  have hxsmall := hsmall (fun k ↦ ‖negativePart (x k)‖) (fun _ ↦ norm_nonneg _)
    (fun k ↦ (norm_negativePart_le_norm_minResidual F (x k)).1.trans
      (le_add_of_nonneg_right (hr _)))
  have hFsmall := hsmall (fun k ↦ ‖negativePart (F (x k))‖) (fun _ ↦ norm_nonneg _)
    (fun k ↦ (norm_negativePart_le_norm_minResidual F (x k)).2.trans
      (le_add_of_nonneg_right (hr _)))
  exact hgrowth x hm₀ hdiverge hxsmall hFsmall
    (hsmall (r ∘ x) (fun k ↦ hr (x k)) (fun _ ↦ le_add_of_nonneg_left (norm_nonneg _)))

end Complementarity
