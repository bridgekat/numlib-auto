/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.Deriv.Slope
import Numlib.Analysis.Variational.Inequality.Gap.AdaptiveLineSearch
import Numlib.Analysis.Variational.Inequality.Gap.DGapCoercivity
import Numlib.Analysis.Variational.Inequality.Monotonicity

/-!
# Adaptive D-gap convergence under strong monotonicity
-/

open Bornology Constrained Filter Set Topology

namespace DGap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] {κ : Type*} {g : κ → E → ℝ}
  {hg : ∀ j, ContDiff ℝ 2 (g j)} {hcv : ∀ j, ConvexOn ℝ univ (g j)} {F : E → E}
  {ε ρ p γ m : ℝ} {a b c : ℕ → ℝ} {u : ℕ → Bool} {x d : ℕ → E} {i : ℕ → ℕ}

local notation "K" => inequalityFeasible g
local notation "θ" => value (inequalityFeasible g) LinearMap.id F

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
private theorem inner_fderiv_lowerBound
    (hF : Differentiable ℝ F) (hmono : ∀ x z, m * ‖x - z‖ ^ 2 ≤ inner ℝ (F x - F z) (x - z))
    (x v : E) : m * ‖v‖ ^ 2 ≤ inner ℝ (fderiv ℝ F x v) v := by
  let l (t : ℝ) := x + t • v
  have hl : HasDerivAt l v 0 := by
    simpa only [l, id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hD : HasDerivAt (F ∘ l) (fderiv ℝ F x v) 0 :=
    ((hF x).hasFDerivAt).comp_hasDerivAt_of_eq 0 hl (by simp [l])
  let f (t : ℝ) := inner ℝ (F (l t)) v
  have hf : HasDerivAt f (inner ℝ (fderiv ℝ F x v) v) 0 := by
    simpa only [f, Function.comp_apply, inner_zero_right, zero_add] using
      HasDerivAt.inner ℝ hD (hasDerivAt_const (0 : ℝ) v)
  refine ge_of_tendsto hf.tendsto_slope_zero_right ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0 < t := ht
  have hb := hmono (l t) x
  have htL : l t - x = t • v := add_sub_cancel_left _ _
  rw [htL, norm_smul, Real.norm_eq_abs, abs_of_pos ht', mul_pow, real_inner_smul_right] at hb
  change m * ‖v‖ ^ 2 ≤ t⁻¹ * (f (0 + t) - f 0)
  rw [zero_add, inv_mul_eq_div, le_div_iff₀ ht']
  have hb' := (mul_le_mul_iff_of_pos_left ht').mp (show
      t * (m * ‖v‖ ^ 2 * t) ≤ t * inner ℝ (F (l t) - F x) v by
    nlinarith only [hb])
  simpa only [f, l, zero_smul, add_zero, inner_sub_left] using hb'

omit [CompleteSpace E] in
private theorem isBounded_value_sublevel (hne : (K).Nonempty) (hcl : IsClosed K)
    (hconv : Convex ℝ K) (hF : Continuous F) (hmono : ∀ x z,
      m * ‖x - z‖ ^ 2 ≤ inner ℝ (F x - F z) (x - z))
    (hm : 0 < m) {α β : ℝ} (hα : 0 < α) (hαβ : α < β) (C : ℝ) :
    IsBounded {y | θ α β y ≤ C} := by
  have hres := tendsto_residualNorm_atTop_of_powerMonotone (F := F)
    hne hcl hconv (hα.trans hαβ) hF (show (1 : ℝ) < 2 by norm_num) hm
    (fun x z => by simpa only [Real.rpow_two] using hmono x z)
  have hcoer := tendsto_value_atTop_of_residualNorm hne hcl hconv hα hαβ hres
  rw [isBounded_def]
  filter_upwards [tendsto_atTop.mp hcoer (C + 1)] with y hy
  exact not_le.mpr (lt_of_lt_of_le (lt_add_one C) hy)

private theorem AdaptiveNewtonLineSearchRun.inverse_weight_sum_tendsto
    (h : AdaptiveNewtonLineSearchRun hg hcv F ε ρ p γ a b c x d i u)
    (ha : 0 < a 0) (hab : a 0 < b 0) (hc : 0 < c 0)
    {σ : ℕ → ℕ} (hσ : StrictMono σ) (hu : ∀ n, u (σ n) = true) :
    Tendsto (fun n => a (σ n) + (b (σ n))⁻¹) atTop (𝓝 0) := by
  let q (k : ℕ) := a k + (b k)⁻¹
  obtain ⟨hw, _⟩ := h.weight_order ha hab hc
  have hq (k : ℕ) : 0 < q k := add_pos (hw k).1 (inv_pos.mpr ((ha.trans hab).trans_le (hw k).2.2.1))
  have hqup (k : ℕ) (hk : u k = true) : q (k + 1) = q k / 2 := by
    have he := h.weights k
    simp only [hk, ite_true, Prod.mk.injEq] at he
    simp only [q, he.1, he.2.1, mul_inv]
    ring
  have hqanti : Antitone q := antitone_nat_of_succ_le fun k => by
    cases hk : u k
    · have he := h.weights k
      simp only [hk, Bool.false_eq_true, ite_false, Prod.mk.injEq] at he
      simp only [q, he.1, he.2.1, le_refl]
    · rw [hqup k hk]
      exact half_le_self (hq k).le
  have hpow (n : ℕ) : q (σ n) ≤ q 0 * (1 / 2 : ℝ) ^ n := by
    induction n with
    | zero => simpa using hqanti (Nat.zero_le (σ 0))
    | succ n ih =>
      have hstep := hqanti (Nat.succ_le_of_lt (hσ (Nat.lt_succ_self n)))
      rw [hqup _ (hu n)] at hstep
      rw [pow_succ, ← mul_assoc]
      linarith only [hstep, ih]
  exact squeeze_zero (fun n => (hq (σ n)).le) hpow (by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (show 0 ≤ (1 / 2 : ℝ) by norm_num) (by norm_num)).const_mul (q 0))

/-- A strongly monotone smooth field permits only finitely many adaptive weight updates.
Along update indices, the initial D-gap bounds the iterates in a bounded sublevel set,
and the upper spectral test threshold would vanish under infinitely many updates. -/
theorem AdaptiveNewtonLineSearchRun.eventually_no_update_of_stronglyMonotone
    (h : AdaptiveNewtonLineSearchRun hg hcv F ε ρ p γ a b c x d i u)
    (hne : (K).Nonempty) (hcl : IsClosed K) (hconv : Convex ℝ K)
    (hF : ContDiff ℝ 1 F) (hmono : IsStronglyMonotoneOn F univ)
    (ha : 0 < a 0) (hab : a 0 < b 0) (hc : 0 < c 0) :
    ∀ᶠ k in atTop, u k = false := by
  have : Nontrivial E := nontrivial_of_ne _ _ (h.nonstationary 0)
  obtain ⟨_, m, hm, hmono⟩ := hmono
  have hmono' (z w : E) : m * ‖z - w‖ ^ 2 ≤ inner ℝ (F z - F w) (z - w) := by
    simpa only [Real.rpow_two] using hmono (mem_univ z) (mem_univ w)
  by_contra hn
  have hInf : ∃ᶠ k in atTop, u k = true := by
    simpa only [Bool.not_eq_false] using (not_eventually.mp hn)
  obtain ⟨σ, hσ, hu⟩ := extraction_of_frequently_atTop hInf
  obtain ⟨hw, hanti⟩ := h.weight_order ha hab hc
  let X := {y | θ (a 0) (b 0) y ≤ c 0}
  have hbX : IsBounded X :=
    isBounded_value_sublevel hne hcl hconv hF.continuous hmono' hm ha hab (c 0)
  have hmem (n : ℕ) : x (σ n) ∈ X := by
    have ht := ((h.update_iff (σ n)).mp (hu n)).1
    exact (value_le_value_of_weight_interval_subset hne hcl hconv
      (hw (σ n)).1 (hw (σ n)).2.1 hab (hw (σ n)).2.2.1).trans
        (ht.trans (hanti (Nat.zero_le _)))
  let _ := FiniteDimensional.proper ℝ E
  obtain ⟨L, hL, hLip⟩ :=
    (hbX.isCompact_closure.image (hF.continuous_fderiv one_ne_zero)).isBounded.exists_pos_norm_le
  have hLn (n : ℕ) : ‖fderiv ℝ F (x (σ n))‖ ≤ L := hLip _ ⟨_, subset_closure (hmem n), rfl⟩
  have hlim := h.inverse_weight_sum_tendsto ha hab hc hσ hu
  let C := 2 * max 1 (L ^ 2)
  have hlim' : Tendsto (fun n => C * (a (σ n) + (b (σ n))⁻¹)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hlim.const_mul C
  have hsmall := hlim'.eventually (gt_mem_nhds (mul_pos two_pos hm))
  obtain ⟨n, hn⟩ := hsmall.exists
  let D := fderiv ℝ F (x (σ n))
  let Q := (fun v => inner ℝ ((D + D.adjoint) v) v) '' Metric.sphere (0 : E) 1
  have hQ : 2 * m ≤ sInf Q := by
    refine le_csInf ((NormedSpace.sphere_nonempty.mpr zero_le_one).image _) ?_
    rintro _ ⟨v, hv, rfl⟩
    rw [Metric.mem_sphere, dist_zero_right] at hv
    have hj := inner_fderiv_lowerBound (hF.differentiable one_ne_zero) hmono' (x (σ n)) v
    rw [hv, one_pow, mul_one] at hj
    change m ≤ inner ℝ (D v) v at hj
    change 2 * m ≤ inner ℝ ((D + D.adjoint) v) v
    rw [add_apply, inner_add_left, D.adjoint_inner_left]
    linarith only [hj, real_inner_comm v (D v)]
  have htest : sInf Q ≤ 2 * (a (σ n) + (b (σ n))⁻¹ * ‖D‖ ^ 2) :=
    ((h.update_iff (σ n)).mp (hu n)).2.2
  have hh : 2 * (a (σ n) + (b (σ n))⁻¹ * ‖D‖ ^ 2) ≤ C * (a (σ n) + (b (σ n))⁻¹) := by
    have h₁ := mul_le_mul_of_nonneg_right (le_max_left (1 : ℝ) (L ^ 2)) (hw (σ n)).1.le
    have h₂ := mul_le_mul_of_nonneg_left
      ((pow_le_pow_left₀ (norm_nonneg D) (hLn n) 2).trans (le_max_right (1 : ℝ) (L ^ 2)))
      (inv_nonneg.mpr ((ha.trans hab).le.trans (hw (σ n)).2.2.1))
    dsimp [C]
    nlinarith only [h₁, h₂]
  exact (not_lt_of_ge (hQ.trans (htest.trans hh))) hn

/-- Under strong monotonicity, the adaptive D-gap run eventually uses fixed weights
and converges to the unique solution of the VI. -/
theorem AdaptiveNewtonLineSearchRun.tendsto_uniqueSolution_of_stronglyMonotone
    (h : AdaptiveNewtonLineSearchRun hg hcv F ε ρ p γ a b c x d i u)
    (hne : (K).Nonempty) (hcl : IsClosed K) (hconv : Convex ℝ K)
    (hF : ContDiff ℝ 1 F) (hmono : IsStronglyMonotoneOn F univ)
    (ha : 0 < a 0) (hab : a 0 < b 0) (hc : 0 < c 0)
    (hρ : 0 < ρ) (hγ : γ ∈ Ioo (0 : ℝ) 1) (hp : 1 < p) :
    (∀ᶠ k in atTop, u k = false) ∧
      ∃ y, Tendsto x atTop (𝓝 y) ∧
        ∀ z, IsVariationalInequalitySolution F 0 0 K z ↔ z = y := by
  have hfin := h.eventually_no_update_of_stronglyMonotone hne hcl hconv hF hmono ha hab hc
  refine ⟨hfin, ?_⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp hfin
  obtain ⟨hw, _⟩ := h.weight_order ha hab hc
  have haN := (hw N).1
  have habN := (hw N).2.1.trans_lt (hab.trans_le (hw N).2.2.1)
  have hrun := h.fixedWeight_tail hN
  let tail (k : ℕ) := x (N + k)
  let X := {y | θ (a N) (b N) y ≤ θ (a N) (b N) (x N)}
  have hstrict : IsStrictlyMonotoneOn F K :=
    fun _ _ _ _ hne => hmono.isStrictlyMonotoneOn (mem_univ _) (mem_univ _) hne
  obtain ⟨_, m, hm, hmono⟩ := hmono
  have hmono' (z w : E) : m * ‖z - w‖ ^ 2 ≤ inner ℝ (F z - F w) (z - w) := by
    simpa only [Real.rpow_two] using hmono (mem_univ z) (mem_univ w)
  have hbX : IsBounded X :=
    isBounded_value_sublevel hne hcl hconv hF.continuous hmono' hm haN habN _
  have hweights (k : ℕ) : a (N + k) = a N ∧ b (N + k) = b N := by
    induction k with
    | zero => simp
    | succ k ih =>
      have he := h.weights (N + k)
      simp only [hN _ (Nat.le_add_right _ _), Bool.false_eq_true, ite_false, Prod.mk.injEq] at he
      exact ⟨he.1.trans ih.1, he.2.1.trans ih.2⟩
  have hmem (k : ℕ) : tail k ∈ X := by
    induction k with
    | zero => exact (by simp [tail, X])
    | succ k ih =>
      have he := h.old_merit_decreases hρ hγ.1.le (N + k)
      rw [(hweights k).1, (hweights k).2] at he
      exact he.trans ih
  have hlimSol {σ : ℕ → ℕ} {z : E} (hσ : StrictMono σ)
      (hz : Tendsto (tail ∘ σ) atTop (𝓝 z)) : IsVariationalInequalitySolution F 0 0 K z := by
    apply isSolution_of_NewtonLineSearch_subseq hg hcv hne hF haN habN hρ hp hγ hrun hσ hz
    dsimp only
    intro v hv hd
    have hn := (PointedCone.mem_dual.mp hd) hv
    rw [innerₗ_apply_apply, inner_neg_right, ContinuousLinearMap.adjoint_inner_right] at hn
    have hD := inner_fderiv_lowerBound (hF.differentiable one_ne_zero) hmono' z v
    have hh : v = 0 := by
      by_contra hv0
      have hpos := mul_pos hm (sq_pos_of_pos (norm_pos_iff.mpr hv0))
      linarith only [hn, hD, hpos, real_inner_comm v (fderiv ℝ F z v)]
    rw [hh, inner_zero_right]
  let _ := FiniteDimensional.proper ℝ E
  obtain ⟨y, _, σ, hσ, hy⟩ := tendsto_subseq_of_bounded hbX hmem
  have hys := hlimSol hσ hy
  have huniq (z : E) : IsVariationalInequalitySolution F 0 0 K z ↔ z = y :=
    ⟨fun hzs => subsingleton_setOf_isVariationalInequalitySolution_of_strictlyMonotoneOn
      hstrict hzs hys, fun hz => hz.symm ▸ hys⟩
  refine ⟨y, (tendsto_add_atTop_iff_nat N).mp ?_, huniq⟩
  suffices ht : Tendsto tail atTop (𝓝 y) by simpa only [tail, Nat.add_comm] using ht
  by_contra hn
  rw [Metric.tendsto_nhds] at hn
  push Not at hn
  obtain ⟨r, hr, hfar⟩ := hn
  let Y := X ∩ {z | r ≤ dist z y}
  have hbY : IsBounded Y := hbX.subset inter_subset_left
  obtain ⟨z, hz, τ, hτ, hzlim⟩ := tendsto_subseq_of_frequently_bounded hbY
    (hfar.mono fun n hn => ⟨hmem n, hn⟩)
  have hzfar := closure_minimal (s := Y) (t := {z | r ≤ dist z y})
    inter_subset_right (isClosed_le continuous_const (continuous_id.dist continuous_const)) hz
  have he := (huniq z).mp (hlimSol hτ hzlim)
  exact (not_le_of_gt hr) (by simpa [he] using hzfar)

end DGap
