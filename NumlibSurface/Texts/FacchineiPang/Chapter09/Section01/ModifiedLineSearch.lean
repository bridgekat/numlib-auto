/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Complementarity.Merit.LineSearch
import Numlib.Optimization.LineSearch.SmoothArmijo
import Numlib.Topology.MetricSpace.SequenceCluster
import NumlibSurface.Texts.FacchineiPang.Chapter09.Section01.Regularity

/-!
# Global convergence of the modified Fischer–Burmeister line search

Source: [facchinei2003finite], Volume II, §9.1.5–6, pp. 832–836.
-/

open Bornology Complementarity Filter InnerProductSpace Optimization LineSearch Set Topology

namespace FacchineiPang.Chapter09

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "θ" => fischerBurmeisterMerit
local notation "R" => fischerBurmeisterResidual

/-- Equations (9.1.40)–(9.1.42) for a trial direction and a selected FB model. -/
def IsModifiedFischerBurmeisterDirection (F : E → E) (lam c₁ c₂ : ℝ)
    (x : E) (H : E →L[ℝ] E) (m : ℕ) (d : E) : Prop :=
  let g := gradient (θ F) x
  let a := (m : ℝ) * lam
  a • g + R F x + (a • d + H d) = 0 ∧
    inner ℝ g d ≤ -c₁ * min (‖g‖ ^ 2) (‖g‖ ^ 3) ∧
    inner ℝ g d ≤ -c₂ * min (‖d‖ ^ 2) (‖d‖ ^ 3)

/-- An infinite modified FBLSA run uses the least successful shift and the least
accepted dyadic index. -/
structure ModifiedFischerBurmeisterRun (F : E → E) (T : E → Set (E →L[ℝ] E))
    (lam c₁ c₂ γ : ℝ) (x d : ℕ → E) (H : ℕ → E →L[ℝ] E) (m i : ℕ → ℕ) : Prop where
  nonstationary : ∀ k, gradient (θ F) (x k) ≠ 0
  model : ∀ k, H k ∈ T (x k)
  direction : ∀ k, IsModifiedFischerBurmeisterDirection F lam c₁ c₂ (x k) (H k) (m k) (d k)
  leastShift : ∀ k j v, IsModifiedFischerBurmeisterDirection F lam c₁ c₂ (x k) (H k) j v →
    m k ≤ j
  leastIndex : ∀ k, IsDiniArmijoIndex (θ F) γ (-fderiv ℝ (θ F) (x k) (d k))
    (x k) (d k) (i k)
  next : ∀ k, x (k + 1) = x k + dyadicStep (i k) • d k

private theorem tendsto_norm_zero_of_min_sq_cube_le {v : ℕ → E} {s : ℕ → ℝ} {c : ℝ}
    (hc : 0 < c) (hs : Tendsto s atTop (𝓝 0))
    (hle : ∀ k, c * min (‖v k‖ ^ 2) (‖v k‖ ^ 3) ≤ s k) :
    Tendsto (fun k ↦ ‖v k‖) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  have hmin : 0 < c * min (ε ^ 2) (ε ^ 3) := mul_pos hc (lt_min (by positivity) (by positivity))
  filter_upwards [hs.eventually (gt_mem_nhds hmin)] with k hk
  rw [Real.dist_0_eq_abs, abs_of_nonneg (norm_nonneg _)]
  by_contra! hge
  exact hk.not_ge ((mul_le_mul_of_nonneg_left
    (min_le_min (pow_le_pow_left₀ hε.le hge _) (pow_le_pow_left₀ hε.le hge _)) hc.le).trans (hle k))

/-- Theorem 9.1.33(a)–(c). Accumulation points of the modified FB line search
are stationary, FB-regular accumulation points solve the NCP, and convergence
to an isolated accumulation point holds for the full run. -/
theorem theorem_9_1_33_abc {F : E → E} {T : E → Set (E →L[ℝ] E)}
    {lam c₁ c₂ γ : ℝ} {x d : ℕ → E} {H : ℕ → E →L[ℝ] E} {m i : ℕ → ℕ}
    (hF : ContDiff ℝ 1 F) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hγ : γ ∈ Ioo 0 1)
    (h : ModifiedFischerBurmeisterRun F T lam c₁ c₂ γ x d H m i)
    {a : E} (ha : MapClusterPt a atTop x) :
    gradient (θ F) a = 0 ∧
      (definition_9_1_13 F a → Chapter01.definition_1_1_5 F a) ∧
      ((∃ r > 0, ∀ z, dist z a < r → MapClusterPt z atTop x → z = a) → Tendsto x atTop (𝓝 a)) := by
  let g := gradient (θ F)
  have hθ : ContDiff ℝ 1 (θ F) := contDiff_iff_contDiffAt.mpr fun _ ↦
    contDiffAt_fischerBurmeisterMerit hF.contDiffAt
  have hgc : Continuous g := (toDual ℝ E).symm.continuous.comp
    (hθ.continuous_fderiv one_ne_zero)
  have hinner (k : ℕ) :
      fderiv ℝ (θ F) (x k) (d k) = inner ℝ (g (x k)) (d k) :=
    inner_gradient_left.symm
  have hdesc (k : ℕ) : fderiv ℝ (θ F) (x k) (d k) < 0 := by
    rw [hinner]
    have hp := norm_pos_iff.mpr (h.nonstationary k)
    exact ((h.direction k).2.1).trans_lt (by
      have hpos : 0 < c₁ * min (‖g (x k)‖ ^ 2) (‖g (x k)‖ ^ 3) :=
        mul_pos hc₁ (lt_min (by positivity) (by positivity))
      linarith only [hpos])
  have hsub (κ : ℕ → ℕ) (hκ : StrictMono κ) (hxa : Tendsto (x ∘ κ) atTop (𝓝 a)) :
      gradient (θ F) a = 0 ∧
        Tendsto (fun k ↦ dist (x (κ k + 1)) (x (κ k))) atTop (𝓝 0) := by
    have hg := hgc.continuousAt.tendsto.comp hxa
    obtain ⟨B, _, hB⟩ := (Metric.isBounded_range_of_tendsto _ hg).exists_pos_norm_le
    have hb : IsBounded (range (d ∘ κ)) := by
      refine isBounded_iff_forall_norm_le.mpr ⟨max 1 (B / c₂), ?_⟩
      rintro _ ⟨k, rfl⟩
      let q := ‖d (κ k)‖
      by_cases hq : q ≤ 1
      · exact hq.trans (le_max_left _ _)
      · have hq' : 1 < q := lt_of_not_ge hq
        have hpow : q ^ 2 ≤ q ^ 3 := by nlinarith [mul_nonneg (sq_nonneg q) (sub_nonneg.mpr hq'.le)]
        have htest := (h.direction (κ k)).2.2
        change inner ℝ (g (x (κ k))) (d (κ k)) ≤ -c₂ * min (q ^ 2) (q ^ 3) at htest
        rw [min_eq_left hpow] at htest
        have hCS : -inner ℝ (g (x (κ k))) (d (κ k)) ≤ B * q := by
          refine (neg_le_abs _).trans ((norm_inner_le_norm (𝕜 := ℝ) _ _).trans ?_)
          exact mul_le_mul_of_nonneg_right (hB _ (mem_range_self k)) (norm_nonneg _)
        have hqB : q ≤ B / c₂ := by
          apply (le_div_iff₀ hc₂).mpr
          apply le_of_mul_le_mul_right _ (zero_lt_one.trans hq')
          nlinarith only [htest, hCS]
        exact hqB.trans (le_max_right _ _)
    let s k := -fderiv ℝ (θ F) (x (κ k)) (d (κ k))
    have hs : Tendsto s atTop (𝓝 0) :=
      tendsto_forcing_of_smoothArmijo (hθ.differentiable one_ne_zero) hγ hκ hdesc
        h.leastIndex h.next ⟨0, by
          rintro _ ⟨j, rfl⟩
          change 0 ≤ ‖R F (x (κ j))‖ ^ 2 / 2
          positivity⟩
        ((hθ.continuous_fderiv one_ne_zero).uniformlyContinuousNearSet_of_isBounded
          (Metric.isBounded_range_of_tendsto _ hxa)) hb
    have hgn := tendsto_norm_zero_of_min_sq_cube_le hc₁ hs (v := fun k ↦ g (x (κ k)))
      (fun k ↦ by dsimp [s]; rw [hinner]; linarith only [(h.direction (κ k)).2.1])
    have hdn := tendsto_norm_zero_of_min_sq_cube_le hc₂ hs (v := fun k ↦ d (κ k))
      (fun k ↦ by dsimp [s]; rw [hinner]; linarith only [(h.direction (κ k)).2.2])
    refine ⟨norm_eq_zero.mp (tendsto_nhds_unique hg.norm hgn), ?_⟩
    refine squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ ?_) hdn
    rw [h.next, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (dyadicStep_pos _).le]
    exact mul_le_of_le_one_left (norm_nonneg _) (dyadicStep_le_one _)
  obtain ⟨κ, hκ, hxa⟩ := ha.tendsto_subseq
  have hga := (hsub κ hκ hxa).1
  exact ⟨hga, (theorem_9_1_14 hF hga).mpr, fun hiso ↦
    tendsto_of_isolated_mapClusterPt_of_subseq_steps ha hiso
      (fun j hj hja ↦ (hsub j hj hja).2)⟩

/-- Remark 9.1.30. The initial FB merit sublevel contains the basic line-search run,
so boundedness of that sublevel guarantees an accumulation point. -/
theorem remarks_9_1_30_bounded {F : E → E} {T : E → Set (E →L[ℝ] E)} {ρ p γ : ℝ}
    {x d : ℕ → E} {H : ℕ → E →L[ℝ] E} {i : ℕ → ℕ}
    (hF : ContDiff ℝ 1 F) (hρ : 0 < ρ) (hγ : 0 ≤ γ)
    (h : FischerBurmeisterLineSearchRun F T ρ p γ x d H i)
    (hb : IsBounded {z | θ F z ≤ θ F (x 0)}) : ∃ a, MapClusterPt a atTop x := by
  have hr : IsBounded (range x) := hb.subset (by
    rintro _ ⟨k, rfl⟩
    exact h.antitone_merit hF hρ hγ (Nat.zero_le k))
  obtain ⟨a, _, κ, hκ, ha⟩ := hr.isCompact_closure.tendsto_subseq (x := x)
    (fun k ↦ subset_closure (mem_range_self k))
  exact ⟨a, MapClusterPt.of_comp hκ.tendsto_atTop ha.mapClusterPt⟩

end FacchineiPang.Chapter09
