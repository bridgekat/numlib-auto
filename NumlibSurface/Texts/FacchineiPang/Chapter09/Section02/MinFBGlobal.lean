/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Complementarity.Merit.ModelBound
import Numlib.Analysis.Variational.Inequality.Complementarity.MinSelection
import Numlib.Nonlinear.Newton.LinearApproximation
import Numlib.Optimization.LineSearch.SafeguardedArmijo
import NumlibSurface.Texts.FacchineiPang.Chapter09.Section01.Regularity
import NumlibSurface.Texts.FacchineiPang.Chapter09.Section02.PrintedMinFB

/-!
# Global convergence properties for the corrected min–FB line search
-/

open Complementarity Filter InnerProductSpace LineSearch Metric Newton Set Topology

namespace FacchineiPang.Chapter09

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "Rm" => minResidual id
local notation "Rf" => fischerBurmeisterResidual
local notation "θ" => fischerBurmeisterMerit

/-- Algorithm 9.2.3 with the Armijo sign corrected, so that a
negative directional derivative imposes a decrease. -/
abbrev algorithm_9_2_3_corrected (F : E → E) (T : E → Set (E →L[ℝ] E)) (ρ p γ : ℝ)
    (x d : ℕ → E) (H : ℕ → E →L[ℝ] E) (i : ℕ → ℕ) : Prop :=
  IsMinFBLineSearchRun (Rm F) (Rf F) (θ F) T ρ p γ (-1) x d H i

variable {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {T : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))}
  {ρ p γ : ℝ} {x d : ℕ → EuclideanSpace ℝ (Fin n)}
  {H : ℕ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)} {i : ℕ → ℕ}

private theorem minFB_fallback_direction {y v : E} {A : E →L[ℝ] E}
    (h : IsMinFBLineSearchTrial (Rm F) (Rf F) (θ F) ρ p γ y A v False) :
    v = -gradient (θ F) y ∨
      (Rm F y + A v = 0 ∧ fderiv ℝ (θ F) y v ≤ -ρ * ‖v‖ ^ p) := by
  unfold IsMinFBLineSearchTrial at h
  rcases h with ⟨hf, _⟩ | ⟨_, ⟨_, hg⟩ | ⟨u, he, _, hs | ⟨_, hg⟩⟩⟩
  · exact False.elim hf
  · exact Or.inl hg
  · exact Or.inr ⟨hs.2.symm ▸ he, hs.2.symm ▸ hs.1⟩
  · exact Or.inl hg

private theorem minFB_full_merit {k : ℕ} (h : algorithm_9_2_3_corrected F T ρ p γ x d H i)
    (hf : IsMinFBLineSearchTrial (Rm F) (Rf F) (θ F) ρ p γ (x k) (H k) (d k) True ∧ i k = 0) :
    θ F (x (k + 1)) ≤ γ ^ 2 * θ F (x k) := by
  have hPass : Rm F (x k) + H k (d k) = 0 ∧ ‖Rf F (x k + d k)‖ ≤ γ * ‖Rf F (x k)‖ := by
    simpa only [IsMinFBLineSearchTrial, true_and, not_true, false_and, or_false] using hf.1
  have he := pow_le_pow_left₀ (norm_nonneg _) hPass.2 2
  rw [h.next, hf.2, show dyadicStep 0 = 1 by norm_num [dyadicStep], one_smul]
  unfold fischerBurmeisterMerit
  rw [mul_pow] at he
  nlinarith only [he]

private theorem minFB_fallback_safeguard {k : ℕ}
    (h : algorithm_9_2_3_corrected F T ρ p γ x d H i) (hF : ContDiff ℝ 1 F)
    (hb : IsMinFBLineSearchTrial (Rm F) (Rf F) (θ F) ρ p γ (x k) (H k) (d k) False) :
    d k = -gradient (θ F) (x k) ∨
      d k ≠ 0 ∧ ρ * ‖d k‖ ^ p ≤ -fderiv ℝ (θ F) (x k) (d k) := by
  rcases minFB_fallback_direction hb with hg | ⟨he, hguard⟩
  · exact Or.inl hg
  · refine Or.inr ⟨fun hd => h.nonstationary k ?_, by linarith only [hguard]⟩
    have hr : Rm F (x k) = 0 := by simpa only [hd, map_zero, add_zero] using he
    have hs : IsNonlinearSolution F (x k) :=
      isNonlinearSolution_iff.mpr (minResidual_eq_zero_iff.mp hr)
    exact gradient_fischerBurmeisterMerit_eq_zero_of_residual_eq_zero
      (hF.differentiable one_ne_zero _) ((isNonlinearSolution_iff_fischerBurmeisterResidual_eq_zero
        F (x k)).mp hs)

private theorem minFB_merit_antitone (h : algorithm_9_2_3_corrected F T ρ p γ x d H i)
    (hF : ContDiff ℝ 1 F) (hρ : 0 < ρ) (hγ : γ ∈ Ioo (0 : ℝ) 1) :
    Antitone (θ F ∘ x) := by
  apply antitone_nat_of_succ_le
  intro k
  change θ F (x (k + 1)) ≤ θ F (x k)
  rcases h.trial k with hf | ⟨hb, hArm⟩
  · exact (minFB_full_merit h hf).trans
      (mul_le_of_le_one_left (by unfold fischerBurmeisterMerit; positivity)
        (pow_le_one₀ hγ.1.le hγ.2.le))
  · have hD : fderiv ℝ (θ F) (x k) (d k) ≤ 0 := by
      rcases minFB_fallback_safeguard h hF hb with hg | ⟨_, hs⟩
      · rw [hg, ← inner_gradient_left, inner_neg_right, real_inner_self_eq_norm_sq]
        exact neg_nonpos.mpr (sq_nonneg _)
      · exact neg_nonneg.mp ((mul_nonneg hρ.le (Real.rpow_nonneg (norm_nonneg _) p)).trans hs)
    rw [h.next]
    apply hArm.1.trans
    simp only [neg_one_mul]
    exact sub_le_self _ (mul_nonneg (mul_nonneg hγ.1.le (dyadicStep_pos _).le)
      (neg_nonneg.mpr hD))

private theorem minFB_tail_safeguarded (h : algorithm_9_2_3_corrected F T ρ p γ x d H i)
    (hF : ContDiff ℝ 1 F) {N : ℕ}
    (hN : ∀ k ≥ N, ¬(IsMinFBLineSearchTrial (Rm F) (Rf F) (θ F) ρ p γ
      (x k) (H k) (d k) True ∧ i k = 0)) :
    SafeguardedArmijoRun (θ F) ρ p γ (fun k => x (k + N)) (fun k => d (k + N))
      (fun k => i (k + N)) := by
  refine ⟨fun k => h.nonstationary _, ?_, ?_, ?_⟩
  · intro k
    rcases h.trial (k + N) with hf | ⟨hb, _⟩
    · exact (hN _ (by omega) hf).elim
    · exact minFB_fallback_safeguard h hF hb
  · intro k
    rcases h.trial (k + N) with hf | ⟨_, hb⟩
    · exact (hN _ (by omega) hf).elim
    · simpa only [neg_one_mul] using hb
  · intro k
    simpa only [show k + 1 + N = k + N + 1 by omega] using h.next (k + N)

set_option maxHeartbeats 800000 in
-- The proof treats infinitely many full steps and an eventual safeguarded tail separately.
/-- **Theorem 9.2.4(a)** of [facchinei2003finite] with the corrected
Armijo sign. Every cluster point is stationary for the FB merit.
FB regularity at the cluster point then implies complementarity. -/
theorem theorem_9_2_4_a_corrected (hF : ContDiff ℝ 1 F)
    (hT : ∀ a, IsLinearApproximationAt (Rm F) T a) (hρ : 0 < ρ) (hp : 1 < p)
    (hγ : γ ∈ Ioo (0 : ℝ) 1) (h : algorithm_9_2_3_corrected F T ρ p γ x d H i)
    {a : E} (ha : MapClusterPt a atTop x) :
    gradient (θ F) a = 0 ∧ (IsFischerBurmeisterRegular F a → IsNonlinearSolution F a) := by
  have hθ : ContDiff ℝ 1 (θ F) := contDiff_iff_contDiffAt.mpr fun _ =>
    contDiffAt_fischerBurmeisterMerit hF.contDiffAt
  have hθnn (y : E) : 0 ≤ θ F y := by unfold fischerBurmeisterMerit; positivity
  have hstat0 (hb : Rf F a = 0) : gradient (θ F) a = 0 :=
    gradient_fischerBurmeisterMerit_eq_zero_of_residual_eq_zero (hF.differentiable one_ne_zero a) hb
  suffices hs : gradient (θ F) a = 0 from ⟨hs, (theorem_9_1_14 hF hs).mpr⟩
  let Full (k : ℕ) : Prop := IsMinFBLineSearchTrial (Rm F) (Rf F) (θ F) ρ p γ
    (x k) (H k) (d k) True ∧ i k = 0
  by_cases hFull : ∃ᶠ k in atTop, Full k
  · let l := ⨅ k, θ F (x k)
    have hl : Tendsto (θ F ∘ x) atTop (𝓝 l) :=
      tendsto_atTop_ciInf (minFB_merit_antitone h hF hρ hγ)
        ⟨0, by rintro _ ⟨k, rfl⟩; exact hθnn _⟩
    have hl0 : 0 ≤ l := ge_of_tendsto hl (Eventually.of_forall fun k => hθnn (x k))
    have hineq : l ≤ γ ^ 2 * l := le_of_tendsto_of_tendsto_of_frequently
      (hl.comp (tendsto_add_atTop_nat 1)) (hl.const_mul (γ ^ 2))
      (hFull.mono fun k hk => minFB_full_merit h hk)
    have hlt : γ ^ 2 < 1 := by
      have hproduct := mul_pos (sub_pos.mpr hγ.2) (show 0 < 1 + γ by linarith [hγ.1])
      nlinarith only [hproduct]
    have hlz : l = 0 := by
      by_contra he
      exact (mul_lt_of_lt_one_left (lt_of_le_of_ne hl0 (Ne.symm he)) hlt).not_ge hineq
    obtain ⟨s, hmono, hs⟩ := ha.tendsto_subseq
    have he := tendsto_nhds_unique (hθ.continuous.continuousAt.tendsto.comp hs)
      (hl.comp hmono.tendsto_atTop)
    rw [hlz] at he
    apply hstat0
    exact norm_eq_zero.mp (by unfold fischerBurmeisterMerit at he; nlinarith only [he])
  · obtain ⟨N, hN⟩ := eventually_atTop.mp (not_frequently.mp hFull)
    let x' (k : ℕ) := x (k + N)
    let d' (k : ℕ) := d (k + N)
    let i' (k : ℕ) := i (k + N)
    have hRun : SafeguardedArmijoRun (θ F) ρ p γ x' d' i' :=
      minFB_tail_safeguarded h hF hN
    have ha' : MapClusterPt a atTop x' := by
      rw [show x' = x ∘ (fun k : ℕ => k + N) from rfl, mapClusterPt_comp,
        map_add_atTop_eq_nat]
      exact ha
    obtain ⟨κ, hκ, hxa⟩ := ha'.tendsto_subseq
    have hdlim := hRun.tendsto_direction_of_tendsto_subseq hρ hp hγ hθ hκ hxa
    have hgcont : Continuous (gradient (θ F)) :=
      (toDual ℝ E).symm.continuous.comp (hθ.continuous_fderiv one_ne_zero)
    have hg := (hgcont.continuousAt.tendsto.comp hxa).norm
    obtain ⟨L, U, hU, hLip⟩ := (hT a).locallyLipschitz
    have hR := ((hLip.continuousOn.continuousAt hU).tendsto.comp hxa).norm
    by_contra hga
    have hRa : 0 < ‖Rm F a‖ := by
      apply norm_pos_iff.mpr
      intro he
      have hs : IsNonlinearSolution F a :=
        isNonlinearSolution_iff.mpr (minResidual_eq_zero_iff.mp he)
      exact hga (hstat0 ((isNonlinearSolution_iff_fischerBurmeisterResidual_eq_zero F a).mp hs))
    have hgpos := norm_pos_iff.mpr hga
    obtain ⟨B, hB, hModels⟩ := (hT a).eventually_norm_le_models
    have hdn := hdlim.norm
    have hgLow := hg.eventually (lt_mem_nhds (half_lt_self hgpos))
    have hRLow := hR.eventually (lt_mem_nhds (half_lt_self hRa))
    have hDsmall := hdn.eventually (gt_mem_nhds (show ‖(0 : E)‖ <
        min (‖gradient (θ F) a‖ / 2) (‖Rm F a‖ / (2 * B)) by
      rw [norm_zero]
      exact lt_min (half_pos hgpos) (div_pos hRa (by positivity))))
    obtain ⟨k, hkG, hkR, hkD, hkM⟩ :=
      (hgLow.and (hRLow.and (hDsmall.and (hxa.eventually hModels)))).exists
    rcases h.trial (κ k + N) with hf | ⟨hb, _⟩
    · exact (hN _ (by omega) hf).elim
    · rcases minFB_fallback_direction hb with he | ⟨he, _⟩
      · have hk := hkD.trans_le (min_le_left _ _)
        change ‖d (κ k + N)‖ < ‖gradient (θ F) a‖ / 2 at hk
        rw [he, norm_neg] at hk
        exact hkG.not_ge hk.le
      · have hm := hkM _ (h.model (κ k + N))
        have hr : Rm F (x (κ k + N)) = -H (κ k + N) (d (κ k + N)) :=
          eq_neg_of_add_eq_zero_left he
        have hk := hkD.trans_le (min_le_right _ _)
        change ‖d (κ k + N)‖ < ‖Rm F a‖ / (2 * B) at hk
        have ht : ‖Rm F (x (κ k + N))‖ ≤ B * ‖d (κ k + N)‖ := by
          rw [hr, norm_neg]
          exact ((H (κ k + N)).le_opNorm _).trans
            (mul_le_mul_of_nonneg_right hm (norm_nonneg _))
        exact hkR.not_ge (ht.trans (by
          have hu := (lt_div_iff₀ (by positivity : 0 < 2 * B)).mp hk
          linarith only [hu]))

/-- The isolated-cluster conclusion for the corrected algorithm on
an eventual safeguarded Armijo tail. -/
theorem theorem_9_2_4_b_of_eventually_backtracking (hF : ContDiff ℝ 1 F)
    (hρ : 0 < ρ) (hp : 1 < p) (hγ : γ ∈ Ioo (0 : ℝ) 1)
    (h : algorithm_9_2_3_corrected F T ρ p γ x d H i)
    (hTail : ∀ᶠ k in atTop, ¬(IsMinFBLineSearchTrial (Rm F) (Rf F) (θ F) ρ p γ
      (x k) (H k) (d k) True ∧ i k = 0))
    {a : E} (ha : MapClusterPt a atTop x)
    (hIso : ∃ r > 0, ∀ y, dist y a < r → MapClusterPt y atTop x → y = a) :
    Tendsto x atTop (𝓝 a) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hTail
  let x' (k : ℕ) := x (k + N)
  have hh (y : E) : MapClusterPt y atTop x' ↔ MapClusterPt y atTop x := by
    rw [show x' = x ∘ (fun k : ℕ => k + N) from rfl, mapClusterPt_comp,
      map_add_atTop_eq_nat]
  obtain ⟨κ, hκ, hκx⟩ := ((hh a).mpr ha).tendsto_subseq
  have hθ : ContDiff ℝ 1 (θ F) := contDiff_iff_contDiffAt.mpr fun _ =>
    contDiffAt_fischerBurmeisterMerit hF.contDiffAt
  have hRun := minFB_tail_safeguarded h hF hN
  apply (tendsto_add_atTop_iff_nat N).mp
  apply hRun.tendsto_of_isolated_subseqLimit hρ hp hγ hθ hκ hκx
  obtain ⟨r, hr, hIso⟩ := hIso
  exact ⟨r, hr, fun y hy ⟨s, hs, hs'⟩ =>
    hIso y hy ((hh y).mp (MapClusterPt.of_comp hs.tendsto_atTop hs'.mapClusterPt))⟩

end FacchineiPang.Chapter09
