/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Calculus.FDeriv.Bouligand.StrictComparison
import Numlib.Optimization.LineSearch.Dini
import Numlib.Optimization.LineSearch.QuadraticDirections

/-!
# Armijo runs with quadratically regularized Bouligand directions
-/

open Filter Set Topology LineSearch
open scoped InnerProductSpace

namespace Optimization
namespace LineSearch

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {f : E → ℝ} {X : Set E} {x d : E} {H : E →L[ℝ] E} {γ : ℝ}

/-- For a Bouligand differentiable objective, Dini stationarity on a convex
set is equivalent to nonnegative derivatives along feasible displacements. -/
theorem isDiniStationary_iff_bouligand_nonneg {D : E → ℝ} (hX : Convex ℝ X)
    (hx : x ∈ X) (hD : HasBouligandDerivativeAt f D x) :
    IsDiniStationary f X x ↔ ∀ d ∈ feasibleSteps X x, 0 ≤ D d := by
  obtain ⟨K, U, hU, hL⟩ := hD.1
  simpa only [mem_feasibleSteps, upperDiniDerivative_eq_of_hasRightLineDerivAt (hD.2 _),
    EReal.coe_nonneg] using isDiniStationary_iff_nonneg_feasibleDisplacement hX hx hU hL

/-- A minimizing direction in the quadratic subproblem gives strictly
negative directional derivative at every nonstationary base point. -/
theorem DirectionalQuadraticMinimizer.bouligand_neg {D : E → ℝ}
    (hd : DirectionalQuadraticMinimizer D H X x d) (hX : Convex ℝ X) (hx : x ∈ X)
    (hD : HasBouligandDerivativeAt f D x) (hH : ∀ v, 0 ≤ ⟪H v, v⟫_ℝ)
    (hn : ¬ IsDiniStationary f X x) : D d < 0 := by
  obtain ⟨hm, hz⟩ := hd.value_nonpos_and_eq_zero_iff hX hx hD hH
  have hlt : directionalQuadratic D H d < 0 := lt_of_le_of_ne hm fun he ↦
    hn ((isDiniStationary_iff_bouligand_nonneg hX hx hD).mpr (hz.mp he))
  exact (le_add_of_nonneg_right (div_nonneg (hH d) zero_le_two)).trans_lt hlt

/-- A quadratically regularized Bouligand line search uses a minimizing
quadratic direction and the first acceptable dyadic Armijo step. -/
def BouligandQuadraticArmijoRun (f : E → ℝ) (X : Set E) (H : ℕ → E →L[ℝ] E)
    (γ : ℝ) (u v : ℕ → E) (i : ℕ → ℕ) : Prop :=
  DiniArmijoRun f X (feasibleSteps X) (fun x d ↦ -bouligandDerivative f x d) γ u v i ∧
    ∀ k, DirectionalQuadraticMinimizer (bouligandDerivative f (u k)) (H k) X (u k) (v k)

/-- At strictly differentiable limits of the base points, bounded
directions satisfy (LS) for negative Bouligand derivative forcing. -/
theorem strictDerivative_diniLineSearchCondition {L : E →L[ℝ] ℝ} {a : E}
    (hL : HasStrictFDerivAt f L a) {u v : ℕ → E} {κ : ℕ → ℕ}
    (hu : Tendsto (u ∘ κ) atTop (𝓝 a))
    (hDiff : ∀ k, BouligandDifferentiableAt f (u (κ k)))
    {B : ℝ} (hB : ∀ k, ‖v (κ k)‖ ≤ B) :
    DiniLineSearchCondition f (fun x d ↦ -bouligandDerivative f x d) u v κ := by
  intro t htpos ht
  have hs := hL.tendsto_rightLineSlope_sub_of_norm_bounded (d := v ∘ κ) hu htpos ht hB
  have hd := hL.tendsto_bouligand_sub_of_norm_bounded (d := v ∘ κ) hu
    (fun k ↦ (hDiff k).hasBouligandDerivativeAt) hB
  have hlim : Tendsto (fun k ↦ rightLineSlope f (u (κ k)) (t k) (v (κ k)) -
      bouligandDerivative f (u (κ k)) (v (κ k))) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, sub_sub_sub_cancel_right, sub_zero] using hs.sub hd
  have hq (k : ℕ) :
      (f (u (κ k) + t k • v (κ k)) - f (u (κ k)) +
        t k * -bouligandDerivative f (u (κ k)) (v (κ k))) / t k =
      rightLineSlope f (u (κ k)) (t k) (v (κ k)) -
        bouligandDerivative f (u (κ k)) (v (κ k)) := by
    rw [rightLineSlope, smul_eq_mul]
    field_simp [(htpos k).ne']
    ring
  conv_lhs => arg 1; ext k; rw [hq k]
  exact ((continuous_coe_real_ereal.continuousAt.tendsto.comp hlim).limsup_eq).le

/-- If the quadratic forms are uniformly positive and bounded on a
convergent subsequence, strict differentiability at the limit implies
Dini stationarity there. -/
theorem BouligandQuadraticArmijoRun.isDiniStationary_of_tendsto
    {u v : ℕ → E} {i κ : ℕ → ℕ} {Hseq : ℕ → E →L[ℝ] E} {a : E}
    {L : E →L[ℝ] ℝ} (h : BouligandQuadraticArmijoRun f X Hseq γ u v i)
    (hXcl : IsClosed X) (hX : Convex ℝ X) (hγ : γ ∈ Ioo (0 : ℝ) 1)
    (hDiff : ∀ x ∈ X, BouligandDifferentiableAt f x)
    (hH : ∀ k z, 0 ≤ ⟪Hseq k z, z⟫_ℝ)
    (hκ : StrictMono κ) (hu : Tendsto (u ∘ κ) atTop (𝓝 a))
    (hL : HasStrictFDerivAt f L a)
    {c C : ℝ} (hc : 0 < c)
    (hbound : ∀ k z, c * ‖z‖ ^ 2 ≤ ⟪Hseq (κ k) z, z⟫_ℝ ∧
      ⟪Hseq (κ k) z, z⟫_ℝ ≤ C * ‖z‖ ^ 2) : IsDiniStationary f X a := by
  have ha : a ∈ X := hXcl.mem_of_tendsto hu (Eventually.of_forall fun k ↦ h.1.feasible (κ k))
  have hD (k : ℕ) := (hDiff (u k) (h.1.feasible k)).hasBouligandDerivativeAt
  have hDa := (hDiff a ha).hasBouligandDerivativeAt
  obtain ⟨K, hK⟩ := exists_uniform_lipschitzWith_bouligand_of_tendsto hu hDa.1
    (fun k ↦ hD (κ k))
  have hvbound (k : ℕ) : ‖v (κ k)‖ ≤ 2 * (K : ℝ) / c :=
    (h.2 (κ k)).norm_le (h.1.feasible _) (hD _) (hK k) hc (fun z ↦ (hbound k z).1)
  have hσ (k : ℕ) : 0 < -bouligandDerivative f (u k) (v k) :=
    neg_pos.mpr ((h.2 k).bouligand_neg hX (h.1.feasible k) (hD k) (hH k) (h.1.nonstationary k))
  have hObj := hL.continuousAt.tendsto.comp hu
  obtain ⟨M, hM⟩ := (Metric.isBounded_range_of_tendsto _ hObj).exists_norm_le
  have hb : BddBelow (range (fun k ↦ f (u (κ k)))) := by
    refine ⟨-M, fun r hr ↦ ?_⟩
    have hn : |r| ≤ M := by simpa only [Real.norm_eq_abs] using hM r hr
    linarith only [hn, neg_le_abs r]
  have hforcing := h.1.tendsto_forcing_of_limsup hγ hσ hκ hb
    (strictDerivative_diniLineSearchCondition hL hu (fun k ↦ hDiff _ (h.1.feasible _)) hvbound)
  apply (isDiniStationary_iff_bouligand_nonneg hX ha hDa).mpr
  intro w hw
  let y := a + w
  let z (k : ℕ) := y - u (κ k)
  have hyv : y ∈ X := hw
  have hz : Tendsto z atTop (𝓝 w) := by
    have hh : Tendsto z atTop (𝓝 (y - a)) := tendsto_const_nhds.sub hu
    simpa only [y, add_sub_cancel_left] using hh
  obtain ⟨B, hB⟩ := (Metric.isBounded_range_of_tendsto _ hz).exists_norm_le
  have hzD := hL.tendsto_bouligand_sub_of_norm_bounded hu (fun k ↦ hD (κ k))
    (fun k ↦ hB _ (mem_range_self k))
  have hlimD : Tendsto (fun k ↦ bouligandDerivative f (u (κ k)) (z k)) atTop (𝓝 (L w)) := by
    simpa only [Function.comp_apply, sub_add_cancel, zero_add] using
      hzD.add (L.continuous.continuousAt.tendsto.comp hz)
  obtain ⟨La, U, hU, hLip⟩ := hDa.1
  have hDa' : bouligandDerivative f a = L :=
    (hL.hasFDerivAt.hasBouligandDerivativeAt_of_lipschitzOnWith hU hLip).bouligandDerivative_eq
  rw [hDa']
  have hsmall (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1) : 0 ≤ L w + t * C * ‖w‖ ^ 2 / 2 := by
    have hlim : Tendsto
        (fun k ↦ t * bouligandDerivative f (u (κ k)) (z k) + t ^ 2 * C * ‖z k‖ ^ 2 / 2)
        atTop (𝓝 (t * L w + t ^ 2 * C * ‖w‖ ^ 2 / 2)) :=
      (hlimD.const_mul t).add ((hz.norm.pow 2).const_mul (t ^ 2 * C) |>.div_const 2)
    have hh : Tendsto (fun k ↦ bouligandDerivative f (u (κ k)) (v (κ k))) atTop (𝓝 0) := by
      simpa only [neg_neg, neg_zero] using hforcing.neg
    have hval := le_of_tendsto_of_tendsto hh hlim (Eventually.of_forall fun k ↦ by
      have hzk : z k ∈ feasibleSteps X (u (κ k)) := by
        simpa only [mem_feasibleSteps, z, add_sub_cancel] using hyv
      have htz := smul_mem_feasibleSteps hX (h.1.feasible _) hzk ht.1.le ht.2
      have hm := isMinOn_iff.mp (h.2 (κ k)).2 (t • z k) htz
      have hqa : bouligandDerivative f (u (κ k)) (v (κ k)) ≤
          directionalQuadratic (bouligandDerivative f (u (κ k))) (Hseq (κ k)) (v (κ k)) :=
        le_add_of_nonneg_right (div_nonneg (hH _ _) zero_le_two)
      refine (hqa.trans hm).trans ?_
      rw [directionalQuadratic, (hD _).map_nonneg_smul ht.1.le, map_smul,
        real_inner_smul_left, real_inner_smul_right, smul_eq_mul]
      have haux := mul_le_mul_of_nonneg_left (hbound k (z k)).2 (sq_nonneg t)
      nlinarith only [haux])
    exact nonneg_of_mul_nonneg_right (by nlinarith only [hval]) ht.1
  have hc' : Continuous (fun t : ℝ ↦ L w + t * C * ‖w‖ ^ 2 / 2) := by fun_prop
  have hl : Tendsto (fun t : ℝ ↦ L w + t * C * ‖w‖ ^ 2 / 2) (𝓝[>] 0) (𝓝 (L w)) := by
    have hh := (hc'.continuousAt (x := (0 : ℝ))).continuousWithinAt (s := Ioi (0 : ℝ))
    simpa only [zero_mul, zero_div, add_zero] using hh.tendsto
  apply ge_of_tendsto hl
  filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
  exact hsmall t ht

end LineSearch
end Optimization
