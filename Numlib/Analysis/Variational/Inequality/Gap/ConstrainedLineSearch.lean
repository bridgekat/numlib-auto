/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Gap.LinearizedLineSearch
import Numlib.Analysis.Variational.Inequality.Gap.Stationarity
import Numlib.Optimization.LineSearch.ModifiedDini
import Numlib.Topology.MetricSpace.SequenceCluster

/-!
# The constrained semilinearized regularized-gap line search
-/

open Bornology DGap Filter LineSearch Metric Set Topology

namespace RegularizedGap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]
  {K : Set E} {F M : E → E} {c ρ p γ : ℝ}
  {x d : ℕ → E} {i σ : ℕ → ℕ} {u : ℕ → Bool} {y : E}

/-- An infinite run of the constrained regularized-gap algorithm. A successful
subproblem direction passes the slope safeguard and uses the least capped
Armijo index. A failed solve or rejected direction invokes the fallback. -/
structure ConstrainedNewtonLineSearchRun (K : Set E) (F M : E → E) (c ρ p γ : ℝ)
    (x d : ℕ → E) (i : ℕ → ℕ) (u : ℕ → Bool) : Prop where
  feasible : ∀ k, x k ∈ K
  nonstationary : ∀ k, ¬ IsStationary K (c • LinearMap.id) F (x k)
  fallback : ∀ k, u k = false →
    let θ := value K (c • LinearMap.id) F
    x (k + 1) = M (x k) ∧
      ((¬ ∃ z, IsVariationalInequalitySolution (linearizedField F (x k)) 0 0 K z) ∨
       (∃ z, IsVariationalInequalitySolution (linearizedField F (x k)) 0 0 K z ∧
         ¬ satisfiesNewtonDescent θ ρ p (x k) (z - x k)))
  newton : ∀ k, u k = true →
    let θ := value K (c • LinearMap.id) F
    IsVariationalInequalitySolution (linearizedField F (x k)) 0 0 K (x k + d k) ∧
      satisfiesNewtonDescent θ ρ p (x k) (d k) ∧
      IsModifiedDiniArmijoIndex θ γ (-fderiv ℝ θ (x k) (d k)) (x k) (d k) (i k) ∧
      x (k + 1) = x k + dyadicStep (i k) • d k

local notation "θ" => value K (c • LinearMap.id) F

omit [CompleteSpace E] in
private theorem regularizedGap_nonneg_on_feasible (hne : K.Nonempty) (hcl : IsClosed K)
    (hcv : Convex ℝ K) (hc : 0 < c) {z : E} (hz : z ∈ K) : 0 ≤ θ z :=
  value_nonneg hne hcl hcv (isCoercive_smul isSymmetricCoercive_id.isCoercive hc)
    (isSymmetric_smul isSymmetricCoercive_id.isSymmetric c) F hz

omit [CompleteSpace E] in
private theorem regularizedGap_zero_iff_solution (hne : K.Nonempty) (hcl : IsClosed K)
    (hcv : Convex ℝ K) (hc : 0 < c) {z : E} (hz : z ∈ K) :
    θ z = 0 ↔ IsVariationalInequalitySolution F 0 0 K z := by
  constructor
  · intro h
    exact (value_eq_zero_iff hne hcl hcv (isCoercive_smul isSymmetricCoercive_id.isCoercive hc)
      (isSymmetric_smul isSymmetricCoercive_id.isSymmetric c) F z).mp ⟨hz, h⟩
  · intro h
    exact ((value_eq_zero_iff hne hcl hcv (isCoercive_smul isSymmetricCoercive_id.isCoercive hc)
      (isSymmetric_smul isSymmetricCoercive_id.isSymmetric c) F z).mpr h).2

omit [CompleteSpace E] in
private theorem contDiff_regularizedGap (hne : K.Nonempty) (hcl : IsClosed K)
    (hcv : Convex ℝ K) (hc : 0 < c) (hF : ContDiff ℝ 1 F) : ContDiff ℝ 1 θ :=
  contDiffOn_univ.mp (contDiffOn_value hne hcl hcv (isCoercive_smul
    isSymmetricCoercive_id.isCoercive hc) (isSymmetric_smul isSymmetricCoercive_id.isSymmetric c)
    hF.contDiffOn)

omit [CompleteSpace E] in
private theorem stationary_regularizedGap_of_solution (hne : K.Nonempty) (hcl : IsClosed K)
    (hcv : Convex ℝ K) (hc : 0 < c) (hF : ContDiff ℝ 1 F) {z : E}
    (hz : IsVariationalInequalitySolution F 0 0 K z) :
    IsStationary K (c • LinearMap.id) F z :=
  isStationary_of_isSolution hne hcl hcv (isCoercive_smul isSymmetricCoercive_id.isCoercive hc)
    (isSymmetric_smul isSymmetricCoercive_id.isSymmetric c)
    (hF.differentiable one_ne_zero z).hasFDerivAt hz

omit [CompleteSpace E] in
private theorem ConstrainedNewtonLineSearchRun.slope_pos
    (h : ConstrainedNewtonLineSearchRun K F M c ρ p γ x d i u)
    (hne : K.Nonempty) (hcl : IsClosed K) (hcv : Convex ℝ K)
    (hc : 0 < c) (hρ : 0 < ρ) (hF : ContDiff ℝ 1 F) (k : ℕ) (hu : u k = true) :
    0 < -fderiv ℝ θ (x k) (d k) := by
  have hd := (h.newton k hu).2.1
  have hn : d k ≠ 0 := by
    intro hz
    have hsol := (h.newton k hu).1
    rw [hz, add_zero, isVariationalInequalitySolution_zero_zero_iff] at hsol
    have he : linearizedField F (x k) (x k) = F (x k) := by simp [linearizedField]
    rw [he] at hsol
    exact h.nonstationary k (stationary_regularizedGap_of_solution hne hcl hcv hc hF
      (isVariationalInequalitySolution_zero_zero_iff.mpr hsol))
  exact (mul_pos hρ (Real.rpow_pos_of_pos (norm_pos_iff.mpr hn) _)).trans_le hd

omit [CompleteSpace E] in
/-- The objective is nonincreasing along the hybrid run when the fallback
does not increase it. -/
theorem ConstrainedNewtonLineSearchRun.merit_antitone
    (h : ConstrainedNewtonLineSearchRun K F M c ρ p γ x d i u)
    (hne : K.Nonempty) (hcl : IsClosed K) (hcv : Convex ℝ K)
    (hc : 0 < c) (hρ : 0 < ρ) (hγ : γ ∈ Ioo (0 : ℝ) 1) (hF : ContDiff ℝ 1 F)
    (hM : ∀ z ∈ K, θ (M z) ≤ θ z) : Antitone (θ ∘ x) := by
  refine antitone_nat_of_succ_le fun k => ?_
  change θ (x (k + 1)) ≤ θ (x k)
  cases huse : u k
  · rw [(h.fallback k huse).1]
    exact hM _ (h.feasible k)
  · obtain ⟨_, _, hidx, hnext⟩ := h.newton k huse
    rw [hnext]
    exact hidx.1.trans (sub_le_self _ (le_min
      (mul_nonneg (mul_nonneg hγ.1.le (dyadicStep_pos _).le)
        (h.slope_pos hne hcl hcv hc hρ hF k huse).le)
      (mul_nonneg (sub_nonneg.mpr hγ.2.le)
        (regularizedGap_nonneg_on_feasible hne hcl hcv hc (h.feasible k)))))

omit [FiniteDimensional ℝ E] in
private theorem bounded_directions_of_safeguard {f : E → ℝ} (hf : ContDiff ℝ 1 f)
    (hσ : Tendsto (x ∘ σ) atTop (𝓝 y)) (hρ : 0 < ρ) (hp : 1 < p)
    (hsafe : ∀ k, satisfiesNewtonDescent f ρ p (x (σ k)) (d (σ k))) :
    IsBounded (range (d ∘ σ)) := by
  have hG : Continuous (gradient f) :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp (hf.continuous_fderiv one_ne_zero)
  obtain ⟨C, hC, hGC⟩ :=
    (Metric.isBounded_range_of_tendsto _ (hG.continuousAt.tendsto.comp hσ)).exists_pos_norm_le
  let B := (C / ρ) ^ (p - 1)⁻¹
  have hB : 0 < B := Real.rpow_pos_of_pos (div_pos hC hρ) _
  refine isBounded_iff_forall_norm_le.mpr ⟨B, ?_⟩
  rintro _ ⟨k, rfl⟩
  by_cases hd : d (σ k) = 0
  · simp only [Function.comp_apply, hd, norm_zero]
    exact hB.le
  have hpos := norm_pos_iff.mpr hd
  have hu : -fderiv ℝ f (x (σ k)) (d (σ k)) ≤ C * ‖d (σ k)‖ := by
    rw [← inner_gradient_left, ← inner_neg_left]
    exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
      (by simpa only [norm_neg, Function.comp_apply] using hGC _ (mem_range_self k))
      (norm_nonneg _))
  have he := (hsafe k).trans hu
  change ρ * ‖d (σ k)‖ ^ p ≤ C * ‖d (σ k)‖ at he
  rw [show p = p - 1 + 1 by ring, Real.rpow_add hpos, Real.rpow_one, ← mul_assoc] at he
  have hpow := le_of_mul_le_mul_right he hpos
  have hlt : ‖d (σ k)‖ ^ (p - 1) ≤ C / ρ :=
    (le_div_iff₀ hρ).mpr (by simpa [mul_comm] using hpow)
  apply (Real.rpow_le_rpow_iff (norm_nonneg _) hB.le (sub_pos.mpr hp)).mp
  change ‖d (σ k)‖ ^ (p - 1) ≤ ((C / ρ) ^ (p - 1)⁻¹) ^ (p - 1)
  rwa [Real.rpow_inv_rpow (div_nonneg hC.le hρ.le) (sub_ne_zero.mpr hp.ne')]

/-- A limit approached through accepted Newton steps solves the VI, and its
associated full trial directions converge to zero. -/
theorem ConstrainedNewtonLineSearchRun.isSolution_of_newton_subseq
    (h : ConstrainedNewtonLineSearchRun K F M c ρ p γ x d i u)
    (hne : K.Nonempty) (hcl : IsClosed K) (hcv : Convex ℝ K)
    (hc : 0 < c) (hρ : 0 < ρ) (hp : 1 < p) (hγ : γ ∈ Ioo (0 : ℝ) 1) (hF : ContDiff ℝ 1 F)
    (hM : ∀ z ∈ K, θ (M z) ≤ θ z)
    (hσ : StrictMono σ) (hy : Tendsto (x ∘ σ) atTop (𝓝 y)) (hu : ∀ k, u (σ k) = true) :
    IsVariationalInequalitySolution F 0 0 K y ∧ Tendsto (d ∘ σ) atTop (𝓝 0) := by
  have hf := contDiff_regularizedGap hne hcl hcv hc hF
  have hyK : y ∈ K := hcl.mem_of_tendsto hy (Eventually.of_forall fun k => h.feasible (σ k))
  have hsafe k := (h.newton (σ k) (hu k)).2.1
  have hb := bounded_directions_of_safeguard hf hy hρ hp hsafe
  have hLS := UniformlyContinuousNearSet.diniLineSearchCondition
    (hf.differentiable one_ne_zero)
    ((hf.continuous_fderiv one_ne_zero).uniformlyContinuousNearSet_of_isBounded
      (Metric.isBounded_range_of_tendsto _ hy)) hb
  have hmin := tendsto_min_objective_forcing_of_modified_indices (f := θ)
    (σ := fun z w => -fderiv ℝ θ z w) (x := x) (d := d) (i := i) (κ := σ) hγ
    (fun k => regularizedGap_nonneg_on_feasible hne hcl hcv hc (h.feasible k))
    (h.merit_antitone hne hcl hcv hc hρ hγ hF hM)
    hσ (fun k => h.slope_pos hne hcl hcv hc hρ hF (σ k) (hu k))
    (fun k => (h.newton (σ k) (hu k)).2.2.1) (fun k => (h.newton (σ k) (hu k)).2.2.2) hLS
  have hlimit {τ : ℕ → ℕ} {v : E} (hτ : StrictMono τ)
      (hv : Tendsto ((d ∘ σ) ∘ τ) atTop (𝓝 v)) :
      IsVariationalInequalitySolution F 0 0 K y ∧ v = 0 := by
    have hy' := hy.comp hτ.tendsto_atTop
    have ht := hy'.add hv
    have htK : y + v ∈ K := hcl.mem_of_tendsto ht
      (Eventually.of_forall fun k => (h.newton (σ (τ k)) (hu (τ k))).1.1)
    have hft : Tendsto (fun k => F (x (σ (τ k))) + fderiv ℝ F (x (σ (τ k))) (d (σ (τ k))))
        atTop (𝓝 (F y + fderiv ℝ F y v)) := by
      have ha := (hF.continuous_fderiv one_ne_zero).continuousAt.tendsto.comp hy'
      have hApp : Continuous (fun q : (E →L[ℝ] E) × E => q.1 q.2) := by fun_prop
      exact (hF.continuous.continuousAt.tendsto.comp hy').add
        (hApp.continuousAt.tendsto.comp (ha.prodMk_nhds hv))
    have hsol : IsVariationalInequalitySolution (linearizedField F y) 0 0 K (y + v) := by
      refine isVariationalInequalitySolution_zero_zero_iff.mpr ⟨htK, fun z hz => ?_⟩
      have hv' := hft.inner (𝕜 := ℝ) ((tendsto_const_nhds (x := z)).sub ht)
      refine ge_of_tendsto'
        (by simpa only [linearizedField, add_sub_cancel_left] using hv') fun k => ?_
      have he := (isVariationalInequalitySolution_zero_zero_iff.mp
        (h.newton (σ (τ k)) (hu (τ k))).1).2 z hz
      simpa only [Function.comp_apply, linearizedField, add_sub_cancel_left] using he
    have hApp : Continuous (fun q : (E →L[ℝ] ℝ) × E => q.1 q.2) := by fun_prop
    have hs : Tendsto (fun k => -fderiv ℝ θ (x (σ (τ k))) (d (σ (τ k)))) atTop
        (𝓝 (-fderiv ℝ θ y v)) := by
      have hD := (hf.continuous_fderiv one_ne_zero).continuousAt.tendsto.comp hy'
      have hEval : ContinuousAt (fun q : (E →L[ℝ] ℝ) × E => q.1 q.2) (fderiv ℝ θ y, v) :=
        hApp.continuousAt
      exact (hEval.tendsto.comp (hD.prodMk_nhds hv)).neg
    have hn : Tendsto (fun k => ρ * ‖d (σ (τ k))‖ ^ p) atTop (𝓝 (ρ * ‖v‖ ^ p)) := by
      exact (((Real.continuousAt_rpow_const ‖v‖ p (Or.inr (zero_lt_one.trans hp).le)).tendsto.comp
        hv.norm)).const_mul ρ
    have hforce : ρ * ‖v‖ ^ p ≤ -fderiv ℝ θ y v :=
      le_of_tendsto_of_tendsto' hn hs (fun k => hsafe (τ k))
    have he := tendsto_nhds_unique
      (((hf.continuous.continuousAt.tendsto.comp hy').min hs)) (hmin.comp hτ.tendsto_atTop)
    change min (θ y) (-fderiv ℝ θ y v) = 0 at he
    by_cases hz : θ y = 0
    · have hySol := (regularizedGap_zero_iff_solution hne hcl hcv hc hyK).mp hz
      have hstat := stationary_regularizedGap_of_solution hne hcl hcv hc hF hySol
      have hsign := (isVariationalInequalitySolution_zero_zero_iff.mp hstat).2 (y + v) htK
      rw [add_sub_cancel_left, inner_gradient_left] at hsign
      refine ⟨hySol, ?_⟩
      by_contra hvn
      exact ((mul_pos hρ (Real.rpow_pos_of_pos (norm_pos_iff.mpr hvn) _)).trans_le hforce).not_ge
        (neg_nonpos.mpr hsign)
    · have hpos := lt_of_le_of_ne (regularizedGap_nonneg_on_feasible hne hcl hcv hc hyK)
        (fun he => hz he.symm)
      have hvz : v = 0 := by
        by_contra hvn
        exact (lt_min hpos ((mul_pos hρ (Real.rpow_pos_of_pos (norm_pos_iff.mpr hvn) _)).trans_le
          hforce)).ne' he
      rw [hvz, add_zero] at hsol
      have hEq : linearizedField F y y = F y := by simp [linearizedField]
      rw [isVariationalInequalitySolution_zero_zero_iff, hEq] at hsol
      exact ⟨isVariationalInequalitySolution_zero_zero_iff.mpr hsol, hvz⟩
  obtain ⟨v, _, τ, hτ, hvl⟩ := tendsto_subseq_of_bounded hb (fun k => mem_range_self k)
  refine ⟨(hlimit hτ hvl).1, ?_⟩
  by_contra hn
  rw [Metric.tendsto_nhds] at hn
  push Not at hn
  obtain ⟨ε, hε, hfreq⟩ := hn
  let Y := range (d ∘ σ) ∩ {v | ε ≤ dist v 0}
  obtain ⟨v, hv, τ, hτ, hvl⟩ := tendsto_subseq_of_frequently_bounded (hb.subset inter_subset_left)
    (hfreq.mono fun k hk => (show (d ∘ σ) k ∈ Y from ⟨mem_range_self k, hk⟩))
  have hfar := closure_minimal (s := Y) (t := {v : E | ε ≤ dist v 0})
    inter_subset_right (isClosed_le continuous_const (continuous_id.dist continuous_const)) hv
  have hvz := (hlimit hτ hvl).2
  change ε ≤ dist v 0 at hfar
  exact (not_le_of_gt hε) (by simpa only [hvz, dist_self] using hfar)

/-- A continuous fallback takes stationary fixed points whenever it preserves
the objective. This condition governs fallback steps even when they are
interleaved with Newton steps. -/
structure ConstrainedGapFallbackConsistent (K : Set E) (F M : E → E) (c : ℝ) : Prop where
  continuousOn : ContinuousOn M K
  nonincrease : ∀ z ∈ K, value K (c • LinearMap.id) F (M z) ≤ value K (c • LinearMap.id) F z
  fixed_stationary_of_equal : ∀ z ∈ K, value K (c • LinearMap.id) F (M z) =
    value K (c • LinearMap.id) F z → M z = z ∧ IsStationary K (c • LinearMap.id) F z

omit [CompleteSpace E] in
private theorem ConstrainedNewtonLineSearchRun.fixed_stationary_of_fallback_subseq
    (h : ConstrainedNewtonLineSearchRun K F M c ρ p γ x d i u)
    (hne : K.Nonempty) (hcl : IsClosed K) (hcv : Convex ℝ K)
    (hc : 0 < c) (hρ : 0 < ρ) (hγ : γ ∈ Ioo (0 : ℝ) 1) (hF : ContDiff ℝ 1 F)
    (hM : ConstrainedGapFallbackConsistent K F M c)
    (hσ : StrictMono σ) (hy : Tendsto (x ∘ σ) atTop (𝓝 y)) (hu : ∀ k, u (σ k) = false) :
    M y = y ∧ IsStationary K (c • LinearMap.id) F y := by
  have hf := contDiff_regularizedGap hne hcl hcv hc hF
  have hyK : y ∈ K := hcl.mem_of_tendsto hy (Eventually.of_forall fun k => h.feasible (σ k))
  have hyK' : Tendsto (x ∘ σ) atTop (𝓝[K] y) :=
    tendsto_nhdsWithin_iff.mpr ⟨hy, Eventually.of_forall fun k => h.feasible (σ k)⟩
  have hm := (hM.continuousOn y hyK).tendsto.comp hyK'
  have hanti := h.merit_antitone hne hcl hcv hc hρ hγ hF hM.nonincrease
  have hb : BddBelow (range (θ ∘ x)) :=
    ⟨0, by
      rintro _ ⟨k, rfl⟩
      exact regularizedGap_nonneg_on_feasible hne hcl hcv hc (h.feasible k)⟩
  have hl := tendsto_atTop_ciInf hanti hb
  have hnext (k : ℕ) : x (σ k + 1) = M (x (σ k)) := (h.fallback (σ k) (hu k)).1
  have he₁ := tendsto_nhds_unique (hf.continuous.continuousAt.tendsto.comp hy)
    (hl.comp hσ.tendsto_atTop)
  have hlim := hf.continuous.continuousAt.tendsto.comp hm
  have he₂ := tendsto_nhds_unique
    (hlim.congr fun k => congrArg θ (hnext k).symm)
    ((hl.comp (tendsto_add_atTop_nat 1)).comp hσ.tendsto_atTop)
  exact hM.fixed_stationary_of_equal y hyK (he₂.trans he₁.symm)

/-- A consistent fallback and the accepted Newton branch both yield stationary
accumulation points and vanishing successive distances along convergent subsequences. -/
theorem ConstrainedNewtonLineSearchRun.stationary_and_tendsto_steps_of_subseq
    (h : ConstrainedNewtonLineSearchRun K F M c ρ p γ x d i u)
    (hne : K.Nonempty) (hcl : IsClosed K) (hcv : Convex ℝ K)
    (hc : 0 < c) (hρ : 0 < ρ) (hp : 1 < p) (hγ : γ ∈ Ioo (0 : ℝ) 1) (hF : ContDiff ℝ 1 F)
    (hM : ConstrainedGapFallbackConsistent K F M c)
    (hσ : StrictMono σ) (hy : Tendsto (x ∘ σ) atTop (𝓝 y)) :
    IsStationary K (c • LinearMap.id) F y ∧
      Tendsto (fun k => dist (x (σ k + 1)) (x (σ k))) atTop (𝓝 0) := by
  have hgood {b : Bool} {τ : ℕ → ℕ} (hτ : StrictMono τ) (hb : ∀ k, u (σ (τ k)) = b) :
      IsStationary K (c • LinearMap.id) F y ∧
        Tendsto (fun k => dist (x (σ (τ k) + 1)) (x (σ (τ k)))) atTop (𝓝 0) := by
    have hy' : Tendsto (x ∘ (σ ∘ τ)) atTop (𝓝 y) := hy.comp hτ.tendsto_atTop
    have hστ := hσ.comp hτ
    cases b
    · obtain ⟨hfix, hstat⟩ := h.fixed_stationary_of_fallback_subseq
        hne hcl hcv hc hρ hγ hF hM hστ hy' hb
      have hyK := hcl.mem_of_tendsto hy' (Eventually.of_forall fun k => h.feasible ((σ ∘ τ) k))
      have hyK' : Tendsto (x ∘ (σ ∘ τ)) atTop (𝓝[K] y) :=
        tendsto_nhdsWithin_iff.mpr ⟨hy', Eventually.of_forall fun k => h.feasible ((σ ∘ τ) k)⟩
      have hm := (hM.continuousOn y hyK).tendsto.comp hyK'
      rw [hfix] at hm
      refine ⟨hstat, ?_⟩
      have hl := hm.dist hy'
      rw [dist_self] at hl
      exact hl.congr fun k => congrArg (fun z => dist z (x ((σ ∘ τ) k)))
        (h.fallback _ (hb k)).1.symm
    · obtain ⟨hsol, hd⟩ := h.isSolution_of_newton_subseq
        hne hcl hcv hc hρ hp hγ hF hM.nonincrease hστ hy' hb
      refine ⟨stationary_regularizedGap_of_solution hne hcl hcv hc hF hsol, ?_⟩
      refine squeeze_zero (g := fun k => ‖d ((σ ∘ τ) k)‖) (fun _ => dist_nonneg) (fun k => ?_) ?_
      · rw [dist_eq_norm, (h.newton _ (hb k)).2.2.2, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg (dyadicStep_pos _).le]
        exact mul_le_of_le_one_left (norm_nonneg _) (dyadicStep_le_one _)
      · simpa only [Function.comp_apply, norm_zero] using hd.norm
  have hex : ∃ b : Bool, ∃ᶠ k in atTop, u (σ k) = b := by
    by_cases hf : ∃ᶠ k in atTop, u (σ k) = true
    · exact ⟨true, hf⟩
    · exact ⟨false, (not_frequently.mp hf).frequently.mono fun _ hn => Bool.eq_false_iff.mpr hn⟩
  obtain ⟨b, hb⟩ := hex
  obtain ⟨τ, hτ, hτb⟩ := extraction_of_frequently_atTop hb
  refine ⟨(hgood hτ hτb).1, ?_⟩
  by_contra hn
  rw [Metric.tendsto_nhds] at hn
  push Not at hn
  obtain ⟨ε, hε, hfar⟩ := hn
  have hfar' : ∃ᶠ k in atTop, ε ≤ dist (x (σ k + 1)) (x (σ k)) := by
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] using hfar
  obtain ⟨ξ, hξ, hξfar⟩ := extraction_of_frequently_atTop hfar'
  have hex' : ∃ b : Bool, ∃ᶠ n in atTop, u (σ (ξ n)) = b := by
    by_cases hf : ∃ᶠ k in atTop, u (σ (ξ k)) = true
    · exact ⟨true, hf⟩
    · exact ⟨false, (not_frequently.mp hf).frequently.mono fun _ hn => Bool.eq_false_iff.mpr hn⟩
  obtain ⟨b, hb⟩ := hex'
  obtain ⟨ζ, hζ, hζb⟩ := extraction_of_frequently_atTop hb
  have hlim := (hgood (hξ.comp hζ) hζb).2
  have hle := ge_of_tendsto' hlim fun k => hξfar (ζ k)
  exact hε.not_ge hle

/-- An isolated accumulation point attracts the entire constrained line-search
run under the consistent fallback condition. -/
theorem ConstrainedNewtonLineSearchRun.tendsto_of_isolated_subseqLimit
    (h : ConstrainedNewtonLineSearchRun K F M c ρ p γ x d i u)
    (hne : K.Nonempty) (hcl : IsClosed K) (hcv : Convex ℝ K)
    (hc : 0 < c) (hρ : 0 < ρ) (hp : 1 < p) (hγ : γ ∈ Ioo (0 : ℝ) 1) (hF : ContDiff ℝ 1 F)
    (hM : ConstrainedGapFallbackConsistent K F M c)
    (hσ : StrictMono σ) (hy : Tendsto (x ∘ σ) atTop (𝓝 y))
    (hIso : ∃ R > 0, ∀ z, dist z y < R → MapClusterPt z atTop x → z = y) :
    Tendsto x atTop (𝓝 y) :=
  tendsto_of_isolated_mapClusterPt_of_subseq_steps
    (MapClusterPt.of_comp hσ.tendsto_atTop hy.mapClusterPt) hIso (fun _ hτ hlim =>
      (h.stationary_and_tendsto_steps_of_subseq hne hcl hcv hc hρ hp hγ hF hM hτ hlim).2)

/-- When a semistable VI solution is an accumulation point, the merit converges
to zero and every nearby accumulation point solves the VI. With consistent
fallback steps, the entire sequence converges. -/
theorem ConstrainedNewtonLineSearchRun.tendsto_of_semistable_subseqLimit
    (h : ConstrainedNewtonLineSearchRun K F M c ρ p γ x d i u)
    (hcl : IsClosed K) (hcv : Convex ℝ K)
    (hc : 0 < c) (hρ : 0 < ρ) (hp : 1 < p) (hγ : γ ∈ Ioo (0 : ℝ) 1) (hF : ContDiff ℝ 1 F)
    (hM : ConstrainedGapFallbackConsistent K F M c)
    (hσ : StrictMono σ) (hy : Tendsto (x ∘ σ) atTop (𝓝 y))
    (hst : IsVISemistableSolution K F y) : Tendsto x atTop (𝓝 y) := by
  have hne : K.Nonempty := ⟨y, hst.1.1⟩
  have hf := (contDiff_regularizedGap hne hcl hcv hc hF).continuous
  have hanti := h.merit_antitone hne hcl hcv hc hρ hγ hF hM.nonincrease
  have hb : BddBelow (range (θ ∘ x)) :=
    ⟨0, by
      rintro _ ⟨k, rfl⟩
      exact regularizedGap_nonneg_on_feasible hne hcl hcv hc (h.feasible k)⟩
  have hl := tendsto_atTop_ciInf hanti hb
  have he := tendsto_nhds_unique (hl.comp hσ.tendsto_atTop) (hf.continuousAt.tendsto.comp hy)
  rw [(regularizedGap_zero_iff_solution hne hcl hcv hc hst.1.1).mpr hst.1] at he
  rw [he] at hl
  have hsreg := (isVISemistableSolution_iff_isVISemiregularSolution hF.continuous).mp hst
  obtain ⟨r, hr, hiso⟩ := Metric.eventually_nhds_iff.mp
    hsreg.eventually_eq_of_isVariationalInequalitySolution
  refine h.tendsto_of_isolated_subseqLimit hne hcl hcv hc hρ hp hγ hF hM hσ hy
    ⟨r, hr, fun z hz hclust => hiso hz ?_⟩
  obtain ⟨τ, hτ, hτlim⟩ := hclust.tendsto_subseq
  have hzK := hcl.mem_of_tendsto hτlim (Eventually.of_forall fun k => h.feasible (τ k))
  have hv := tendsto_nhds_unique (hf.continuousAt.tendsto.comp hτlim) (hl.comp hτ.tendsto_atTop)
  exact (regularizedGap_zero_iff_solution hne hcl hcv hc hzK).mp hv

end RegularizedGap
