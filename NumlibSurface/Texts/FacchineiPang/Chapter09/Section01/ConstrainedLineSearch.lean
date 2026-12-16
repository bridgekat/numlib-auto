/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Complementarity.Coercivity
import Numlib.Analysis.Variational.Inequality.Complementarity.Connectedness
import Numlib.Analysis.Variational.Inequality.Complementarity.InteriorPoint.Coercivity
import Numlib.Analysis.Variational.Inequality.Complementarity.Merit.ModelBound
import Numlib.Analysis.Variational.Inequality.Sensitivity.StrongStability
import Numlib.Optimization.LineSearch.BouligandQuadratic
import Numlib.Optimization.LineSearch.ModifiedDini
import Numlib.Topology.MetricSpace.SequenceCluster
import NumlibSurface.Texts.FacchineiPang.Chapter09.Section01.OrthantStationarity

/-!
# Constrained Fischer–Burmeister line search

Source: [facchinei2003finite], Volume II, §9.1.8, pp. 846–849.
-/

open Bornology Complementarity Filter InnerProductSpace Metric Optimization LineSearch Set Topology

namespace FacchineiPang.Chapter09

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "K" => nonnegOrthant (Fin n)
local notation "θ" => fischerBurmeisterMerit

/-- The fallback direction from (9.1.55). -/
noncomputable def fallback_9_1_55 (F : E → E) (x : E) : E :=
  WithLp.toLp 2 (fun j ↦ -min (x j) (gradient (θ F) x j))

private theorem fallback_9_1_55_eq_zero_iff (F : E → E) (x : E) :
    fallback_9_1_55 F x = 0 ↔ equation_9_1_53_stationary F x := by
  rw [equation_9_1_53_stationary, isNonlinearSolution_iff]
  constructor
  · intro h j
    have hj := congrArg (fun w : E ↦ w j) h
    change -min (x j) (gradient (θ F) x j) = 0 at hj
    exact (isComplementarityFunction_min _ _).mp (neg_eq_zero.mp hj)
  · intro h
    ext j
    change -min (x j) (gradient (θ F) x j) = 0
    exact neg_eq_zero.mpr ((isComplementarityFunction_min _ _).mpr (h j))

private theorem sq_norm_fallback_le (F : E → E) {x : E} (hx : x ∈ K) :
    ‖fallback_9_1_55 F x‖ ^ 2 ≤ -fderiv ℝ (θ F) x (fallback_9_1_55 F x) := by
  rw [← inner_gradient_left, PiLp.inner_apply, ← Finset.sum_neg_distrib,
    EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [Real.inner_apply]
  change (-min (x j) (gradient (θ F) x j)) ^ 2 ≤
    -((gradient (θ F) x j) * (-min (x j) (gradient (θ F) x j)))
  rcases le_total (x j) (gradient (θ F) x j) with h | h
  · rw [min_eq_left h]
    nlinarith only [mul_nonneg (hx j) (sub_nonneg.mpr h)]
  · rw [min_eq_right h]
    ring_nf
    exact le_rfl

private def linearizedNcpDirection (F : E → E) (x d : E) : Prop :=
  IsNonlinearSolution (fun _ ↦ F x + fderiv ℝ F x d) (x + d)

/-- Algorithm 9.1.39 makes a linearized complementarity step when solvable and
accepted by the forcing test, and otherwise uses the projected-gradient step. -/
structure algorithm_9_1_39 (F : E → E) (ρ p γ : ℝ) (x d : ℕ → E) (i : ℕ → ℕ) : Prop where
  feasible : ∀ k, x k ∈ K
  nonstationary : ∀ k, ¬ equation_9_1_53_stationary F (x k)
  direction : ∀ k,
    (linearizedNcpDirection F (x k) (d k) ∧
      fderiv ℝ (θ F) (x k) (d k) ≤ -ρ * ‖d k‖ ^ p) ∨
      (d k = fallback_9_1_55 F (x k) ∧
        ((¬ ∃ v, linearizedNcpDirection F (x k) v) ∨
          ∃ v, linearizedNcpDirection F (x k) v ∧ -ρ * ‖v‖ ^ p < fderiv ℝ (θ F) (x k) v))
  leastIndex : ∀ k, IsModifiedDiniArmijoIndex (θ F) γ (-fderiv ℝ (θ F) (x k) (d k))
    (x k) (d k) (i k)
  next : ∀ k, x (k + 1) = x k + dyadicStep (i k) • d k

private theorem capped_merit_antitone {F : E → E} {ρ p γ : ℝ} {x d : ℕ → E} {i : ℕ → ℕ}
    (h : algorithm_9_1_39 F ρ p γ x d i) (hγ : γ ∈ Ioo 0 1)
    (hρ : 0 < ρ) : Antitone (θ F ∘ x) := by
  apply antitone_nat_of_succ_le
  intro k
  change θ F (x (k + 1)) ≤ θ F (x k)
  have hD : 0 ≤ -fderiv ℝ (θ F) (x k) (d k) := by
    rcases h.direction k with hN | ⟨hd, _⟩
    · linarith only [hN.2, mul_nonneg hρ.le (Real.rpow_nonneg (norm_nonneg (d k)) p)]
    · rw [hd]
      exact (sq_nonneg _).trans (sq_norm_fallback_le F (h.feasible k))
  rw [h.next]
  exact (h.leastIndex k).1.trans (sub_le_self _ (le_min
    (mul_nonneg (mul_nonneg hγ.1.le (dyadicStep_pos _).le) hD)
    (mul_nonneg (sub_nonneg.mpr hγ.2.le) (by unfold fischerBurmeisterMerit; positivity))))

private theorem norm_le_of_power_forcing {a b ρ p : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hρ : 0 < ρ) (hp : 1 < p)
    (h : ρ * a ^ p ≤ b * a) : a ≤ (b / ρ) ^ (p - 1)⁻¹ := by
  by_cases haz : a = 0
  · rw [haz]
    positivity
  have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm haz)
  apply (Real.le_rpow_inv_iff_of_pos ha (div_nonneg hb hρ.le) (sub_pos.mpr hp)).2
  rw [Real.rpow_sub_one haz]
  refine (div_le_iff₀ hap).mpr ?_
  rw [div_mul_eq_mul_div]
  exact (le_div_iff₀ hρ).mpr (by linarith only [h])

private def pairedComplementary (uv : E × E) : Prop :=
  ∀ j, min (uv.1 j) (uv.2 j) = 0

private theorem isClosed_pairedComplementary : IsClosed {uv : E × E | pairedComplementary uv} := by
  change IsClosed {uv : E × E | ∀ j, min (uv.1 j) (uv.2 j) = 0}
  rw [ofPred_forall]
  exact isClosed_iInter fun j ↦ isClosed_eq
    (((EuclideanSpace.proj j).continuous.comp continuous_fst).min
      ((EuclideanSpace.proj j).continuous.comp continuous_snd)) continuous_const

/-- Theorem 9.1.40(a)–(b). Cluster points are constrained stationary, and
an isolated cluster point attracts the full constrained line-search run. -/
theorem theorem_9_1_40_ab {Ω : Set E} {F : E → E} {ρ p γ : ℝ} {x d : ℕ → E} {i : ℕ → ℕ}
    (hΩ : IsOpen Ω) (hK : K ⊆ Ω) (hF : ContDiffOn ℝ 1 F Ω)
    (hρ : 0 < ρ) (hp : 1 < p) (hγ : γ ∈ Ioo 0 1)
    (h : algorithm_9_1_39 F ρ p γ x d i) {a : E} (ha : MapClusterPt a atTop x) :
    equation_9_1_53_stationary F a ∧
      (definition_9_1_13 F a → Chapter01.definition_1_1_5 F a) ∧
      ((∃ r > 0, ∀ z, dist z a < r → MapClusterPt z atTop x → z = a) → Tendsto x atTop (𝓝 a)) := by
  let g := gradient (θ F)
  let σ (z v : E) := -fderiv ℝ (θ F) z v
  have hθ (z : E) (hz : z ∈ K) : ContDiffAt ℝ 1 (θ F) z :=
    contDiffAt_fischerBurmeisterMerit (hF.contDiffAt (hΩ.mem_nhds (hK hz)))
  have hθn (z : E) : 0 ≤ θ F z := by unfold fischerBurmeisterMerit; positivity
  have hg (z : E) (hz : z ∈ K) : ContinuousAt g z :=
    (toDual ℝ E).symm.continuous.continuousAt.comp ((hθ z hz).continuousAt_fderiv one_ne_zero)
  have hPower (k : ℕ) :
      ρ * ‖d k‖ ^ p ≤ σ (x k) (d k) ∨ ‖d k‖ ^ 2 ≤ σ (x k) (d k) := by
    rcases h.direction k with hn | ⟨hf, _⟩
    · exact Or.inl (by dsimp [σ]; linarith only [hn.2])
    · exact Or.inr (by rw [hf]; exact sq_norm_fallback_le F (h.feasible k))
  have hpos (k : ℕ) : 0 < σ (x k) (d k) := by
    have hne : d k ≠ 0 := by
      intro hd
      rcases h.direction k with hn | ⟨hf, _⟩
      · have hncp : IsNonlinearSolution F (x k) := by
          have htest := isNonlinearSolution_iff.mp hn.1
          rw [hd] at htest
          exact isNonlinearSolution_iff.mpr (by simpa [PiLp.add_apply] using htest)
        have hR := (isNonlinearSolution_iff_fischerBurmeisterResidual_eq_zero F _).mp hncp
        have hgrad := gradient_fischerBurmeisterMerit_eq_zero_of_residual_eq_zero
          ((hF.contDiffAt (hΩ.mem_nhds (hK (h.feasible k)))).differentiableAt one_ne_zero) hR
        exact h.nonstationary k (isNonlinearSolution_iff.mpr fun j ↦
          ⟨h.feasible k j, by simp [hgrad], by simp [hgrad]⟩)
      · exact h.nonstationary k ((fallback_9_1_55_eq_zero_iff _ _).mp (hf.symm.trans hd))
    rcases hPower k with hn | hf
    · exact (mul_pos hρ (Real.rpow_pos_of_pos (norm_pos_iff.mpr hne) _)).trans_le hn
    · exact (sq_pos_of_pos (norm_pos_iff.mpr hne)).trans_le hf
  have hnorm (k : ℕ) : ‖d k‖ ≤ max ‖g (x k)‖ ((‖g (x k)‖ / ρ) ^ (p - 1)⁻¹) := by
    have hCS : σ (x k) (d k) ≤ ‖g (x k)‖ * ‖d k‖ := by
      change -fderiv ℝ (θ F) (x k) (d k) ≤ _
      rw [← inner_gradient_left]
      exact (neg_le_abs _).trans (norm_inner_le_norm (𝕜 := ℝ) _ _)
    rcases hPower k with hn | hf
    · exact (norm_le_of_power_forcing (norm_nonneg _) (norm_nonneg _) hρ hp
        (hn.trans hCS)).trans (le_max_right _ _)
    · have hq : ‖d k‖ ≤ ‖g (x k)‖ := by
        rcases (norm_nonneg (d k)).eq_or_lt with he | he
        · rw [← he]
          exact norm_nonneg _
        · exact le_of_mul_le_mul_right (by nlinarith only [hf.trans hCS]) he
      exact hq.trans (le_max_left _ _)
  have hsub (κ : ℕ → ℕ) (hκ : StrictMono κ) (hx : Tendsto (x ∘ κ) atTop (𝓝 a)) :
      equation_9_1_53_stationary F a ∧
        Tendsto (fun k ↦ dist (x (κ k + 1)) (x (κ k))) atTop (𝓝 0) := by
    have haK : a ∈ K := InteriorPoint.isClosed_nonnegOrthant.mem_of_tendsto hx
      (Eventually.of_forall fun k ↦ h.feasible (κ k))
    have hga := (hg a haK).tendsto.comp hx
    have hDa : Tendsto (fun k ↦ ‖d (κ k)‖) atTop (𝓝 0) := by
      by_cases hzero : θ F a = 0
      · have hr : fischerBurmeisterResidual F a = 0 := norm_eq_zero.mp (by
          unfold fischerBurmeisterMerit at hzero
          nlinarith only [hzero])
        have hgz : g a = 0 := gradient_fischerBurmeisterMerit_eq_zero_of_residual_eq_zero
          ((hF.contDiffAt (hΩ.mem_nhds (hK haK))).differentiableAt one_ne_zero) hr
        have hgn : Tendsto (fun k ↦ ‖g (x (κ k))‖) atTop (𝓝 0) := by
          change Tendsto (fun k ↦ ‖(g ∘ x ∘ κ) k‖) atTop (𝓝 0)
          simpa only [hgz, norm_zero] using hga.norm
        have hgr : Tendsto (fun k ↦ ‖g (x (κ k))‖ / ρ) atTop (𝓝 0) := by
          simpa only [zero_div] using hgn.div_const ρ
        have hm := hgn.max (hgr.rpow_const_nhds_zero (inv_pos.mpr (sub_pos.mpr hp)))
        exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ hnorm (κ k)) (by simpa using hm)
      · have hθp := lt_of_le_of_ne (hθn a) (Ne.symm hzero)
        obtain ⟨B, hB, hbound⟩ := (Metric.isBounded_range_of_tendsto _ hga).exists_pos_norm_le
        have hdir (k : ℕ) : ‖d (κ k)‖ ≤ max B ((B / ρ) ^ (p - 1)⁻¹) :=
          (hnorm (κ k)).trans (max_le_max (hbound _ (mem_range_self k))
            (Real.rpow_le_rpow (by positivity)
              (div_le_div_of_nonneg_right (hbound _ (mem_range_self k)) hρ.le)
              (inv_nonneg.mpr (sub_nonneg.mpr hp.le))))
        have hLS : DiniLineSearchCondition (θ F) σ x d κ := by
          have hStrict := (hθ a haK).hasStrictFDerivAt_fderiv one_ne_zero
          have hBoule (k : ℕ) := ((hθ _ (h.feasible (κ k))).hasStrictFDerivAt_fderiv
            one_ne_zero).hasStrongBouligandDerivativeAt.1.bouligandDerivative_eq
          have hl := strictDerivative_diniLineSearchCondition hStrict hx
            (fun k ↦ (hθ _ (h.feasible (κ k))).bouligandDifferentiableAt one_ne_zero) hdir
          intro t ht htl
          simpa only [σ, hBoule] using hl t ht htl
        have hmin := tendsto_min_objective_forcing_of_modified_indices hγ
          (fun k ↦ hθn (x k)) (capped_merit_antitone h hγ hρ) hκ
          (fun k ↦ hpos (κ k)) (fun k ↦ h.leastIndex (κ k)) (fun k ↦ h.next (κ k)) hLS
        have hmθ := (hθ a haK).continuousAt.tendsto.comp hx
        refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
        have hlim : 0 < min (θ F a / 2) (min (ρ * ε ^ p) (ε ^ 2)) :=
          lt_min (half_pos hθp) (lt_min (mul_pos hρ (Real.rpow_pos_of_pos hε _)) (by positivity))
        filter_upwards [hmin.eventually (gt_mem_nhds hlim),
          hmθ.eventually (lt_mem_nhds (show θ F a / 2 < θ F a by linarith))] with k hk hval
        rw [Real.dist_0_eq_abs, abs_of_nonneg (norm_nonneg _)]
        by_contra! he
        refine hk.not_ge (le_min ((min_le_left _ _).trans hval.le) ?_)
        rcases hPower (κ k) with hn | hf
        · exact ((min_le_right _ _).trans (min_le_left _ _)).trans
            ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hε.le he
              (by linarith : 0 ≤ p)) hρ.le).trans hn)
        · exact ((min_le_right _ _).trans (min_le_right _ _)).trans
            ((pow_le_pow_left₀ hε.le he 2).trans hf)
    have hd0 : Tendsto (d ∘ κ) atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr hDa
    have hdx : Tendsto (fun k ↦ dist (x (κ k + 1)) (x (κ k))) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ ?_) hDa
      rw [h.next, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (dyadicStep_pos _).le]
      exact mul_le_of_le_one_left (norm_nonneg _) (dyadicStep_le_one _)
    let F₁ k : E × E := (x (κ k) + d (κ k),
      F (x (κ k)) + fderiv ℝ F (x (κ k)) (d (κ k)))
    let F₂ k : E × E := (fallback_9_1_55 F (x (κ k)), d (κ k))
    have hFa := hF.contDiffAt (hΩ.mem_nhds (hK haK))
    have hF₁ : Tendsto F₁ atTop (𝓝 (a, F a)) := by
      have happly : Continuous (fun q : (E →L[ℝ] E) × E ↦ q.1 q.2) :=
        continuous_fst.clm_apply continuous_snd
      have ht := happly.continuousAt.tendsto.comp
        (((hFa.continuousAt_fderiv one_ne_zero).tendsto.comp hx).prodMk_nhds hd0)
      simpa only [F₁, Function.comp_apply, add_zero, map_zero] using
        (hx.add hd0).prodMk_nhds ((hFa.continuousAt.tendsto.comp hx).add ht)
    have hfb : ContinuousAt (fallback_9_1_55 F) a := by
      unfold fallback_9_1_55
      refine (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).continuousAt.comp ?_
      rw [continuousAt_pi]
      intro j
      exact (((EuclideanSpace.proj j).continuous.continuousAt).min
        ((EuclideanSpace.proj j).continuous.continuousAt.comp (hg a haK))).neg
    have hF₂ : Tendsto F₂ atTop (𝓝 (fallback_9_1_55 F a, 0)) :=
      (hfb.tendsto.comp hx).prodMk_nhds hd0
    let S : Set (E × E) := {uv | pairedComplementary uv}
    let D : Set (E × E) := {uv | uv.1 = uv.2}
    have hcl : IsClosed ((Prod.fst ⁻¹' S) ∪ (Prod.snd ⁻¹' D) : Set ((E × E) × (E × E))) :=
      (isClosed_pairedComplementary.preimage continuous_fst).union
        ((isClosed_eq continuous_fst continuous_snd).preimage continuous_snd)
    have hmem : ∀ k, (F₁ k, F₂ k) ∈ Prod.fst ⁻¹' S ∪ Prod.snd ⁻¹' D := by
      intro k
      rcases h.direction (κ k) with hn | ⟨hf, _⟩
      · exact Or.inl (fun j ↦ (isComplementarityFunction_min _ _).mpr
          (isNonlinearSolution_iff.mp hn.1 j))
      · exact Or.inr hf.symm
    refine ⟨?_, hdx⟩
    have hlim := hcl.mem_of_tendsto (hF₁.prodMk_nhds hF₂) (Eventually.of_forall hmem)
    rcases hlim with hsol | hfbz
    · have hncp : IsNonlinearSolution F a :=
        isNonlinearSolution_iff.mpr fun j ↦ (isComplementarityFunction_min _ _).mp (hsol j)
      have hR := (isNonlinearSolution_iff_fischerBurmeisterResidual_eq_zero F _).mp hncp
      have hgrad := gradient_fischerBurmeisterMerit_eq_zero_of_residual_eq_zero
        (hFa.differentiableAt one_ne_zero) hR
      exact isNonlinearSolution_iff.mpr fun j ↦ ⟨haK j, by simp [hgrad], by simp [hgrad]⟩
    · exact (fallback_9_1_55_eq_zero_iff F a).mp hfbz
  obtain ⟨κ, hκ, hxa⟩ := ha.tendsto_subseq
  have hstat := (hsub κ hκ hxa).1
  exact ⟨hstat, (theorem_9_1_38 hΩ hK hF hstat).mpr, fun hiso ↦
    tendsto_of_isolated_mapClusterPt_of_subseq_steps ha hiso
      (fun j hj hja ↦ (hsub j hj hja).2)⟩

/-- The full-sequence convergence conclusion of Theorem 9.1.40(c). Strong stability
makes the zero-merit accumulation point isolated. -/
theorem theorem_9_1_40_c_convergence {Ω : Set E} {F : E → E} {ρ p γ : ℝ}
    {x d : ℕ → E} {i : ℕ → ℕ} (hΩ : IsOpen Ω) (hK : K ⊆ Ω) (hF : ContDiffOn ℝ 1 F Ω)
    (hρ : 0 < ρ) (hp : 1 < p) (hγ : γ ∈ Ioo 0 1)
    (h : algorithm_9_1_39 F ρ p γ x d i) {a : E} (ha : MapClusterPt a atTop x)
    (hst : IsVIStronglyStableSolution K F a) : Tendsto x atTop (𝓝 a) := by
  have hsol := isVariationalInequalitySolution_iff_isNonlinearSolution.mp hst.1
  obtain ⟨_, c, _, r, hr, ε, hε, _, hstab⟩ := hst
  let P := bestApprox K
  let G := F ∘ P
  have hc : Convex ℝ K := (nonnegOrthantCone (Fin n)).convex
  have hcl : IsClosed K := InteriorPoint.isClosed_nonnegOrthant
  have hne : Set.Nonempty K := ⟨0, (nonnegOrthantCone (Fin n)).zero_mem⟩
  have hP : Continuous P := (lipschitzWith_bestApprox hne hcl hc).continuous
  have hPc (z : E) : P z ∈ K := by
    rw [show P z = bestApprox K z from rfl, bestApprox_nonnegOrthant]
    exact fun j ↦ le_max_left _ _
  have hG : Continuous G := (hF.continuousOn.mono hK).comp_continuous hP hPc
  have hGF {z : E} (hz : z ∈ K) : G z = F z :=
    congrArg F (bestApprox_eq_self_of_mem hc hz)
  have hpert : VIFieldPerturbationWithin K F a r ε G :=
    ⟨hG, fun z hz ↦ by rw [hGF hz.1, sub_self, norm_zero]; exact hε⟩
  have hsolG {z : E} (hz : IsNonlinearSolution F z) :
      IsVariationalInequalitySolution G 0 0 K z := by
    apply isVariationalInequalitySolution_iff_isNonlinearSolution.mpr
    have hn := isNonlinearSolution_iff.mp hz
    apply isNonlinearSolution_iff.mpr
    rw [hGF (fun j ↦ (hn j).1)]
    exact hn
  have hClusterK (b : E) (hb : MapClusterPt b atTop x) : b ∈ K := by
    obtain ⟨κ, _, hlim⟩ := hb.tendsto_subseq
    exact hcl.mem_of_tendsto hlim (Eventually.of_forall fun k ↦ h.feasible (κ k))
  have hθn (z : E) : 0 ≤ θ F z := by unfold fischerBurmeisterMerit; positivity
  let l := ⨅ k, θ F (x k)
  have hl : Tendsto (θ F ∘ x) atTop (𝓝 l) :=
    tendsto_atTop_ciInf (capped_merit_antitone h hγ hρ)
      ⟨0, by rintro _ ⟨k, rfl⟩; exact hθn _⟩
  have hval (b : E) (hb : MapClusterPt b atTop x) : θ F b = l := by
    obtain ⟨κ, hκ, hxκ⟩ := hb.tendsto_subseq
    have hθ := (contDiffAt_fischerBurmeisterMerit
      (hF.contDiffAt (hΩ.mem_nhds (hK (hClusterK b hb))))).continuousAt
    exact tendsto_nhds_unique (hθ.tendsto.comp hxκ) (hl.comp hκ.tendsto_atTop)
  have hla : l = 0 := by
    rw [← hval a ha, fischerBurmeisterMerit,
      (isNonlinearSolution_iff_fischerBurmeisterResidual_eq_zero F a).mp hsol]
    simp
  apply (theorem_9_1_40_ab hΩ hK hF hρ hp hγ h ha).2.2
  refine ⟨r, hr, fun b hb hclus ↦ ?_⟩
  have hbθ := (hval b hclus).trans hla
  have hRb : fischerBurmeisterResidual F b = 0 := norm_eq_zero.mp (by
    unfold fischerBurmeisterMerit at hbθ
    nlinarith only [hbθ])
  have hsolb := (isNonlinearSolution_iff_fischerBurmeisterResidual_eq_zero F b).mpr hRb
  have hbnd := hstab G hpert G hpert b hb a (mem_ball_self hr) (hsolG hsolb) (hsolG hsol)
  simp only [hGF (hClusterK b hclus), hGF (hClusterK a ha), sub_self,
    norm_zero, mul_zero] at hbnd
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hbnd)

/-- Remark 9.1.41. A bounded initial constrained residual norm sublevel gives bounded
iterates and an accumulation point. -/
theorem remark_9_1_41 {F : E → E} {ρ p γ : ℝ} {x d : ℕ → E} {i : ℕ → ℕ}
    (h : algorithm_9_1_39 F ρ p γ x d i) (hρ : 0 < ρ) (hγ : γ ∈ Ioo 0 1)
    (hb : IsBounded {v ∈ K | ‖fischerBurmeisterResidual F v‖ ≤
      ‖fischerBurmeisterResidual F (x 0)‖}) :
    IsBounded (range x) ∧ ∃ a, MapClusterPt a atTop x := by
  have hr : IsBounded (range x) := hb.subset (by
    rintro _ ⟨k, rfl⟩
    refine ⟨h.feasible k, ?_⟩
    have hm := capped_merit_antitone h hγ hρ (Nat.zero_le k)
    change ‖fischerBurmeisterResidual F (x k)‖ ^ 2 / 2 ≤
      ‖fischerBurmeisterResidual F (x 0)‖ ^ 2 / 2 at hm
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith))
  obtain ⟨a, _, κ, hκ, ha⟩ := hr.isCompact_closure.tendsto_subseq (x := x)
    (fun k ↦ subset_closure (mem_range_self k))
  exact ⟨hr, a, MapClusterPt.of_comp hκ.tendsto_atTop ha.mapClusterPt⟩

end FacchineiPang.Chapter09
