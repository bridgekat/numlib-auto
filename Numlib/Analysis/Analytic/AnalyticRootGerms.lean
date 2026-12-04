/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Numlib.Analysis.Analytic.CenteredPolynomials
import Numlib.Analysis.Analytic.RegularProjection

/-!
# Analytic root germs of fixed positive multiplicity
-/

open Filter Set
open scoped BigOperators Topology

namespace Polynomial

/-- Evaluating a derivative of a bounded-degree polynomial is a finite expression
in the original coefficients and the evaluation point. -/
theorem eval_iterate_derivative_eq_sum_of_natDegree_le {p : ℝ[X]} {d : ℕ}
    (hd : p.natDegree ≤ d) (n : ℕ) (y : ℝ) :
    (derivative^[n] p).eval y =
      ∑ j ∈ Finset.range (d + 1), ((j + n).descFactorial n : ℝ) * p.coeff (j + n) * y ^ j := by
  have hdeg : (derivative^[n] p).natDegree < d + 1 :=
    Nat.lt_succ_of_le ((natDegree_iterate_derivative p n).trans ((Nat.sub_le _ _).trans hd))
  rw [eval_eq_sum_range' hdeg]
  simp only [coeff_iterate_derivative, nsmul_eq_mul]

/-- At the order equal to the multiplicity, the iterated derivative is nonzero
for any nonzero real polynomial. -/
theorem eval_iterate_derivative_rootMultiplicity_ne_zero {p : ℝ[X]} (hp : p ≠ 0) (y : ℝ) :
    (derivative^[p.rootMultiplicity y] p).eval y ≠ 0 := by
  rw [eval_iterate_derivative_rootMultiplicity, nsmul_eq_mul]
  exact mul_ne_zero (by positivity) (eval_divByMonic_pow_rootMultiplicity_ne_zero y hp)

variable {E : Type*} [NormedAddCommGroup E]

/-- Iterated vertical polynomial derivatives with analytic coefficients evaluate
jointly analytically in the parameter and the evaluation variable. -/
theorem analyticAt_eval_iterate_derivative_family [NormedSpace ℝ E] {p : E → ℝ[X]} {d : ℕ}
    (hd : ∀ x, (p x).natDegree ≤ d) (n : ℕ) {z : E × ℝ}
    (hc : ∀ j, AnalyticAt ℝ (fun x ↦ (p x).coeff j) z.1) :
    AnalyticAt ℝ (fun q : E × ℝ ↦ (derivative^[n] (p q.1)).eval q.2) z := by
  simp_rw [eval_iterate_derivative_eq_sum_of_natDegree_le (hd _) n]
  refine Finset.analyticAt_fun_sum _ fun j _ ↦ ?_
  exact (analyticAt_const.mul ((hc (j + n)).fun_comp_of_eq analyticAt_fst rfl)).mul
    (analyticAt_snd.pow j)

/-- A continuous root branch of locally fixed positive multiplicity agrees,
on its domain near the base point, with an analytic germ. -/
theorem exists_analytic_root_germ_of_eventually_rootMultiplicity_eq
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {p : E → ℝ[X]} {d : ℕ} (hd : ∀ t, (p t).natDegree ≤ d) {x : E}
    (hc : ∀ j, AnalyticAt ℝ (fun t ↦ (p t).coeff j) x) (hp : p x ≠ 0)
    {S : Set E} {r : E → ℝ} {n : ℕ}
    (hr : ContinuousWithinAt r S x) (hm : (p x).rootMultiplicity (r x) = n + 1)
    (he : ∀ᶠ t in 𝓝[S] x, (p t).rootMultiplicity (r t) = n + 1) :
    ∃ g : E → ℝ, AnalyticAt ℝ g x ∧ g x = r x ∧ r =ᶠ[𝓝[S] x] g := by
  let q (z : E × ℝ) := (derivative^[n] (p z.1)).eval z.2
  let z₀ : E × ℝ := (x, r x)
  have hq : AnalyticAt ℝ q z₀ := analyticAt_eval_iterate_derivative_family hd n hc
  have hbase : q z₀ = 0 :=
    isRoot_iterate_derivative_of_lt_rootMultiplicity (by rw [hm]; exact Nat.lt_succ_self n)
  have hqD : deriv (fun y ↦ q (x, y)) (r x) ≠ 0 := by
    change deriv (fun y ↦ (derivative^[n] (p x)).eval y) (r x) ≠ 0
    rw [((derivative^[n] (p x)).hasDerivAt (r x)).deriv,
      ← Function.iterate_succ_apply' (f := fun p : ℝ[X] ↦ derivative p) n (p x)]
    rw [Nat.succ_eq_add_one, ← hm]
    exact eval_iterate_derivative_rootMultiplicity_ne_zero hp _
  have hline : HasDerivAt (fun t : ℝ ↦ (x, t)) (0, 1) (r x) :=
    (hasDerivAt_const _ _).prodMk (hasDerivAt_id' _)
  have hD : deriv (fun y ↦ q (x, y)) (r x) = fderiv ℝ q z₀ (0, 1) :=
    (hq.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq (r x) hline rfl).deriv
  have hinj : Function.Injective ((fderiv ℝ q z₀).comp (ContinuousLinearMap.inr ℝ E ℝ)) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro t ht
    change fderiv ℝ q z₀ (0, t) = 0 at ht
    have heq : ((0, t) : E × ℝ) = t • ((0, 1) : E × ℝ) := by simp
    rw [heq, map_smul, smul_eq_mul, ← hD] at ht
    exact (mul_eq_zero.mp ht).resolve_right hqD
  obtain ⟨g, hg, hgraph⟩ := hq.exists_analytic_fiber_graph hinj
  have hg₀ : g x = r x :=
    congrArg Prod.snd (hgraph.self_of_nhds rfl)
  have hΓ : Tendsto (fun t ↦ (t, r t)) (𝓝[S] x) (𝓝 z₀) :=
    (continuousWithinAt_id.prodMk hr).tendsto
  refine ⟨g, hg, hg₀, ?_⟩
  filter_upwards [hΓ.eventually hgraph, he] with t ht hn
  have hzero : q (t, r t) = 0 :=
    isRoot_iterate_derivative_of_lt_rootMultiplicity (by rw [hn]; exact Nat.lt_succ_self n)
  exact (congrArg Prod.snd (ht (hzero.trans hbase.symm))).symm

/-- A continuous root of a monic family with analytic lower coefficients extends
analytically wherever its positive multiplicity is locally constant. -/
theorem exists_analytic_monic_root_germ_of_eventually_rootMultiplicity_eq
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (d : ℕ) {a : ℕ → E → ℝ} {x : E} (ha : ∀ j < d, AnalyticAt ℝ (a j) x)
    {S : Set E} {r : E → ℝ} {n : ℕ} (hr : ContinuousWithinAt r S x)
    (hm : (monicWithLowerCoefficients d (a · x)).rootMultiplicity (r x) = n + 1)
    (he : ∀ᶠ t in 𝓝[S] x, (monicWithLowerCoefficients d (a · t)).rootMultiplicity (r t) = n + 1) :
    ∃ g : E → ℝ, AnalyticAt ℝ g x ∧ g x = r x ∧ r =ᶠ[𝓝[S] x] g := by
  apply exists_analytic_root_germ_of_eventually_rootMultiplicity_eq
    (p := fun t ↦ monicWithLowerCoefficients d (a · t))
    (fun _ ↦ (natDegree_monicWithLowerCoefficients d _).le) ?_
    (monic_monicWithLowerCoefficients d _).ne_zero hr hm he
  intro j
  simp_rw [coeff_monicWithLowerCoefficients]
  by_cases hj : j < d
  · simpa only [ite_eq_left hj] using ha j hj
  · simp only [ite_eq_right hj]
    exact analyticAt_const

end Polynomial
