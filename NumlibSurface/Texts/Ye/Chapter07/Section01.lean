/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter01.Section04

/-!
# Ye, Section 7.1: Rate of convergence

Following [ye1997interior], the stepwise power orders of a positive residual sequence are the ratios
of consecutive logarithms. Their geometric mean measures the average order over a finite block of
steps.

## Main definitions

* `Ye.stepConvergenceOrder` is the stepwise exponent.
* `Ye.definition_7_1` is the geometric mean of the stepwise exponents.
* `Ye.IsErrorFunction` specifies an error function for a solution set.

## Main results

* `Ye.proposition_7_1` expresses the order of convergence as a limit inferior.
* `Ye.pow_averageConvergenceOrder` expresses the terminal residual in terms of the initial
  residual and the average order.

## Deviations from the source

* **Definition 7.1** (reading). The order $p_i$ of a single step is read as the exact exponent
  with $r^{k+i}=(r^{k+i-1})^{p_i}$, for residuals in $(0,1)$. See `Ye.definition_7_1` and
  `Ye.stepConvergenceOrder`.
* **§7.1.3, composition formula** (typo). The source prints $(r^k)\prod_i p_i$ for
  $(r^k)^{\prod_i p_i}$. See `Ye.pow_averageConvergenceOrder`.
-/

open Filter Topology

namespace Ye

/-- The power order of a single step from $r_k$ to $r_{k+1}$ is the ratio of their logarithms.
For positive residuals with $r_k\ne 1$, it is the unique power of $r_k$ equal to $r_{k+1}$. -/
noncomputable def stepConvergenceOrder (r : ℕ → ℝ) (k : ℕ) : ℝ :=
  Real.log (r (k + 1)) / Real.log (r k)

/-- **Proposition 7.1** of [ye1997interior]. The order of a positive sequence tending to zero is the
limit inferior of the ratios of successive logarithms. The order and the limit
inferior are taken in the extended reals, allowing order $+\infty$. -/
theorem proposition_7_1 (r : ℕ → ℝ) (hpos : ∀ k, 0 < r k)
    (hlim : Tendsto r atTop (𝓝 0)) :
    convergenceOrder r = liminf (fun k => (stepConvergenceOrder r k : EReal)) atTop := by
  have hsmall : ∀ᶠ k in atTop, r k < 1 := hlim.eventually (eventually_lt_nhds zero_lt_one)
  have hsmall_succ : ∀ᶠ k in atTop, r (k + 1) < 1 :=
    (tendsto_add_atTop_nat 1).eventually hsmall
  have hlog : Tendsto (fun k => Real.log (r k)) atTop atBot :=
    Real.tendsto_log_nhdsGT_zero.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hlim, Filter.Eventually.of_forall hpos⟩)
  let L := liminf (fun k => (stepConvergenceOrder r k : EReal)) atTop
  have horder0 : (0 : EReal) ≤ convergenceOrder r := by
    unfold convergenceOrder
    apply le_sSup
    refine ⟨0, by simp, le_rfl, (limsup_convergenceRatio_lt_top_iff r 0).mpr ⟨1, by norm_num, ?_⟩⟩
    exact hsmall_succ.mono (fun k hk => by simpa [abs_of_pos (hpos (k + 1))] using hk.le)
  change convergenceOrder r = L
  apply le_antisymm
  · unfold convergenceOrder
    refine sSup_le ?_
    rintro _ ⟨p, rfl, _, hp⟩
    by_contra! hLp
    obtain ⟨q, hLq, hqp⟩ := EReal.exists_between_coe_real hLp
    have hgap : q < p := EReal.coe_lt_coe_iff.mp hqp
    obtain ⟨C, hC, hCbound⟩ := (limsup_convergenceRatio_lt_top_iff r p).mp hp
    have hlimq : ∀ᶠ k in atTop, Real.log (r k) < -Real.log C / (p - q) :=
      hlog.eventually (eventually_lt_atBot _)
    have hstep : ∀ᶠ k in atTop, (q : EReal) ≤ (stepConvergenceOrder r k : EReal) := by
      filter_upwards [hsmall, hlimq, hCbound] with k hk hq hCk
      have hlogneg := Real.log_neg (hpos k) hk
      rw [EReal.coe_le_coe_iff, stepConvergenceOrder, le_div_iff_of_neg hlogneg]
      have hCk' : r (k + 1) ≤ C * r k ^ p := by
        simpa only [abs_of_pos (hpos _)] using hCk
      have hlogk := Real.log_le_log (hpos (k + 1)) hCk'
      rw [Real.log_mul hC.ne' (Real.rpow_pos_of_pos (hpos k) p).ne',
        Real.log_rpow (hpos k)] at hlogk
      have hmul := (lt_div_iff₀ (sub_pos.mpr hgap)).mp hq
      nlinarith
    exact (not_le_of_gt hLq) (le_liminf_of_le (by isBoundedDefault) hstep)
  · by_contra! hL
    obtain ⟨q, hoq, hqL⟩ := EReal.exists_between_coe_real hL
    have hq0 : 0 ≤ q := by exact_mod_cast horder0.trans hoq.le
    have hstep := eventually_lt_of_lt_liminf hqL
    have hratio : limsup (convergenceRatio r q) atTop < ⊤ := by
      refine (limsup_convergenceRatio_lt_top_iff r q).mpr ⟨1, by norm_num, ?_⟩
      filter_upwards [hsmall, hstep] with k hk hstepk
      have hineq := (lt_div_iff_of_neg (Real.log_neg (hpos k) hk)).mp
        (EReal.coe_lt_coe_iff.mp hstepk)
      have hlt : r (k + 1) < r k ^ q := by
        rw [← Real.log_lt_log_iff (hpos (k + 1)) (Real.rpow_pos_of_pos (hpos k) _),
          Real.log_rpow (hpos k)]
        exact hineq
      simpa only [abs_of_pos (hpos _), one_mul] using hlt.le
    exact (not_le_of_gt hoq) (le_sSup ⟨q, rfl, hq0, hratio⟩)

/-- **Definition 7.1** of [ye1997interior]. The average order from $k$ to $k+K$ is the
geometric mean of the exponents of the $K$ steps:
$$\bar p=\Bigl(\prod_{i=1}^K p_i\Bigr)^{1/K},\qquad p_i=\frac{\log r^{k+i}}{\log r^{k+i-1}}.$$
At $K=0$ the value is $1$.

**Reading.** The source calls $p_i$ "the convergence order from $k+i-1$ to $k+i$" without a
formula. It is read as the exact exponent with $r^{k+i}=(r^{k+i-1})^{p_i}$, which is the ratio
of logarithms `Ye.stepConvergenceOrder` and is meaningful for residuals in $(0,1)$; the
composition identity `Ye.pow_averageConvergenceOrder` assumes this range. -/
noncomputable def definition_7_1 (r : ℕ → ℝ) (k K : ℕ) : ℝ :=
  (∏ i ∈ Finset.range K, stepConvergenceOrder r (k + i)) ^ (1 / (K : ℝ))

private theorem residual_eq_rpow_stepOrder (r : ℕ → ℝ)
    (hr : ∀ i, r i ∈ Set.Ioo (0 : ℝ) 1) (i : ℕ) :
    r (i + 1) = r i ^ stepConvergenceOrder r i := by
  refine Real.log_injOn_pos (Set.mem_Ioi.2 (hr (i + 1)).1)
    (Set.mem_Ioi.2 (Real.rpow_pos_of_pos (hr i).1 (stepConvergenceOrder r i))) ?_
  rw [Real.log_rpow (hr i).1, stepConvergenceOrder,
    div_mul_cancel₀ _ (Real.log_neg (hr i).1 (hr i).2).ne]

private theorem residual_eq_rpow_prod_orders (r : ℕ → ℝ)
    (hr : ∀ i, r i ∈ Set.Ioo (0 : ℝ) 1) (k K : ℕ) :
    r (k + K) = r k ^ ∏ i ∈ Finset.range K, stepConvergenceOrder r (k + i) := by
  induction K with
  | zero => simp
  | succ K ih =>
      rw [Finset.prod_range_succ, Real.rpow_mul (hr k).1.le, ← ih]
      exact residual_eq_rpow_stepOrder r hr (k + K)

/-- For residuals in $(0,1)$, the residual after $K>0$ steps equals the starting residual
raised to the $K$th power of the average order:
$$r^{k+K}=(r^k)^{\bar p^K}=(r^k)^{\prod_{i=1}^K p_i}.$$

**Typo.** The last expression of the source reads $(r^k)\prod_{i=1}^K p_i$; the product of the
stepwise orders is the exponent of $r^k$, as the first expression shows. -/
theorem pow_averageConvergenceOrder (r : ℕ → ℝ)
    (hr : ∀ i, r i ∈ Set.Ioo (0 : ℝ) 1) (k : ℕ) {K : ℕ} (hK : 0 < K) :
    r (k + K) = r k ^ (definition_7_1 r k K ^ K) := by
  have hprod : 0 ≤ ∏ i ∈ Finset.range K, stepConvergenceOrder r (k + i) :=
    Finset.prod_nonneg fun i _ =>
      div_nonneg_of_nonpos (Real.log_neg (hr (k + i + 1)).1 (hr (k + i + 1)).2).le
        (Real.log_neg (hr (k + i)).1 (hr (k + i)).2).le
  have hcast : (K : ℝ) ≠ 0 := by exact_mod_cast hK.ne'
  rw [definition_7_1, ← Real.rpow_natCast _ K, ← Real.rpow_mul hprod,
    one_div, inv_mul_cancel₀ hcast, Real.rpow_one]
  exact residual_eq_rpow_prod_orders r hr k K

/-- An error function for the solution set $S$ vanishes on $S$ and is strictly positive
at every point outside $S$. -/
def IsErrorFunction {α : Type*} (S : Set α) (r : α → ℝ) : Prop :=
  (∀ x ∈ S, r x = 0) ∧ ∀ x ∉ S, 0 < r x

end Ye
