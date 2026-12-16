/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Numlib.Approximation.Quadrature

/-!
# Composite quadrature rules

A **composite** quadrature rule divides an interval $[a, b]$ into panels and applies one fixed rule
on each panel. The rules of `Numlib.Approximation.Quadrature` converge by the Szegő–Pólya criterion,
which needs a degree of exactness that grows. A composite rule keeps its panel rule fixed, and it
converges because the mesh tends to zero. This module proves this convergence with an explicit bound
by the oscillation of the integrand, and the error formulas of the composite trapezoidal and Simpson
rules on the uniform mesh $x_j = a + jh$, $h = (b - a)/N$. The presentation follows Example 12.4.5
of [han2009theoretical] and §9.4 of [kress1998numerical].

The composite trapezoidal sum is $T_N = h \bigl(\tfrac12 g(x_0) + g(x_1) + \dots + g(x_{N-1}) +
\tfrac12 g(x_N)\bigr)$. Its error has the mean value form $-\tfrac{h^2}{12} (b - a) g''(\xi)$ and
the Euler–Maclaurin form $-\tfrac{h^2}{12} \bigl(g'(b) - g'(a)\bigr) + O(h^4)$. The composite
Simpson sum $S_N$ has the error $-\tfrac{h^4}{2880} (b - a) g^{(4)}(\xi)$. Both error formulas come
from Peano identities on one panel. The module also has the periodic trapezoidal rule on the circle,
which converges for every continuous integrand.

## Main definitions

* `Quadrature.composite`: the rule with $N$ panels of $m$ nodes each, as one rule with $Nm$ nodes.
* `Quadrature.trapezoidSum`: the composite trapezoidal sum on the uniform mesh.
* `Quadrature.simpsonSum`: the composite Simpson sum on the uniform mesh.
* `Quadrature.circleTrapezoid`: the periodic trapezoidal rule with $n$ equally spaced nodes on the
  circle $\mathbb{R}/T\mathbb{Z}$.

## Main results

* `Quadrature.abs_sub_compositeSum_le`: the **Riemann sum bound**. A panel rule with nonnegative
  weights of sum $1$, on a partition of mesh at most $h$, differs from the integral by at most
  $(b - a)\varepsilon$, where $\varepsilon$ bounds the oscillation of the integrand over distances
  at most $h$.
* `Quadrature.tendsto_compositeSum`: such a composite rule converges for every continuous integrand
  when the mesh tends to zero.
* `Quadrature.tendsto_trapezoidSum`, `Quadrature.tendsto_simpsonSum` and
  `Quadrature.tendsto_circleTrapezoid`: the composite trapezoidal and Simpson rules, and the
  periodic trapezoidal rule, converge for every continuous integrand.
* `Quadrature.sub_trapezoid_eq_integral_peanoKernel`: the Peano identity $\int_\alpha^\beta g -
  \tfrac{\beta - \alpha}{2} (g(\alpha) + g(\beta)) = \int_\alpha^\beta \tfrac12 (t - \alpha)(t -
  \beta) g''(t) \, dt$.
* `Quadrature.sub_composite_trapezoid_eq`: $\int_a^b g - T_N = -\tfrac{h^2}{12} (b - a) g''(\xi)$
  for some $\xi \in [a, b]$.
* `Quadrature.abs_sub_trapezoidSum_add_le`: $\bigl|\int_a^b g - T_N + \tfrac{h^2}{12} (g'(b) -
  g'(a))\bigr| \le \tfrac{1}{720} (b - a) h^4 M$ when $|g^{(4)}| \le M$.
* `Quadrature.sub_simpson_eq_integral_peanoKernel`: the Peano identity of Simpson's rule on one
  panel, with a piecewise quartic kernel.
* `Quadrature.sub_composite_simpson_eq`: $\int_a^b g - S_N = -\tfrac{h^4}{2880} (b - a)
  g^{(4)}(\xi)$ for some $\xi \in [a, b]$.
* `Quadrature.abs_sub_simpson_le` and `Quadrature.integral_eq_simpson_of_natDegree_le`: the error of
  Simpson's rule on one panel is at most $M (\beta - \alpha)^5 / 2880$, and the rule is exact for
  polynomials of degree at most $3$.
* `Quadrature.abs_integral_mul_sub_eval_le`: a bound of order $(\beta - \alpha)^5$ for a weighted
  integral of a quadratic interpolation error over one panel.
* `Quadrature.norm_sub_simpsonSum_le`: the composite Simpson bound $M h^4 (b - a)/2880$ for an
  integrand with values in a real Banach space.
-/

open Filter MeasureTheory Set Topology

namespace Quadrature

section Composite

variable {X : Type*} [TopologicalSpace X] {N m : ℕ}

/-- **A composite quadrature rule.** Let $w_{ji}$ and $x_{ji}$, for $j < N$ and $i < m$, be weights
and nodes in $X$. The composite rule is the quadrature rule
$$f \mapsto \sum_{j < N} \sum_{i < m} w_{ji} f(x_{ji})$$
on $C(X)$, with $Nm$ nodes.

For a partition of an interval, $w_{ji}$ are the weights of the panel rule times the length of
panel $j$, and $x_{ji}$ are the nodes of panel $j$. The definition does only the bookkeeping: it
is `Quadrature.functional` with the index set `Fin (N * m)`, through `finProdFinEquiv`. -/
noncomputable def composite (w : Fin N → Fin m → ℝ) (x : Fin N → Fin m → X) : C(X, ℝ) →L[ℝ] ℝ :=
  functional (fun p => Function.uncurry w (finProdFinEquiv.symm p))
    (fun p => Function.uncurry x (finProdFinEquiv.symm p))

/-- The composite rule takes the value $\sum_{j < N} \sum_{i < m} w_{ji} f(x_{ji})$ at $f$. -/
@[simp]
theorem composite_apply (w : Fin N → Fin m → ℝ) (x : Fin N → Fin m → X) (f : C(X, ℝ)) :
    composite w x f = ∑ j, ∑ i, w j i * f (x j i) := by
  rw [composite, functional_apply, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by
    simp [Equiv.symm_apply_apply]

/-- Let $X$ be compact. The operator norm of a composite rule on $C(X)$ is at most the sum
$\sum_j \sum_i |w_{ji}|$ of the absolute values of its weights. -/
theorem norm_composite_le [CompactSpace X] (w : Fin N → Fin m → ℝ) (x : Fin N → Fin m → X) :
    ‖composite w x‖ ≤ ∑ j, ∑ i, |w j i| := by
  refine ContinuousLinearMap.opNorm_le_bound _
    (Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ => abs_nonneg _) fun f => ?_
  rw [composite_apply, Real.norm_eq_abs]
  calc |∑ j, ∑ i, w j i * f (x j i)| ≤ ∑ j, |∑ i, w j i * f (x j i)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, ∑ i, |w j i| * ‖f‖ := by
        refine Finset.sum_le_sum fun j _ => (Finset.abs_sum_le_sum_abs _ _).trans ?_
        refine Finset.sum_le_sum fun i _ => ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (by simpa using f.norm_coe_le_norm (x j i)) (abs_nonneg _)
    _ = (∑ j, ∑ i, |w j i|) * ‖f‖ := by rw [Finset.sum_mul]; simp [Finset.sum_mul]

end Composite

section RiemannSum

variable {a b h ε : ℝ} {g : ℝ → ℝ}

/-- **The bound on one panel.** Let $\alpha \le \beta$, let $g$ be continuous on $[\alpha, \beta]$,
let $\omega_0, \dots, \omega_{m-1} \ge 0$ with $\sum_i \omega_i = 1$, and let
$y_0, \dots, y_{m-1} \in [\alpha, \beta]$. If $|g(u) - g(v)| \le \varepsilon$ for all
$u, v \in [\alpha, \beta]$, then
$$\Bigl| \int_\alpha^\beta g - (\beta - \alpha) \sum_i \omega_i g(y_i) \Bigr| \le (\beta -
  \alpha) \varepsilon.$$
-/
theorem abs_sub_panelSum_le {α β : ℝ} (hαβ : α ≤ β) (hg : ContinuousOn g (Icc α β)) {m : ℕ}
    {ω : Fin m → ℝ} (hω : ∀ i, 0 ≤ ω i) (hωsum : ∑ i, ω i = 1) {y : Fin m → ℝ}
    (hy : ∀ i, y i ∈ Icc α β)
    (hosc : ∀ u ∈ Icc α β, ∀ v ∈ Icc α β, |g u - g v| ≤ ε) :
    |(∫ x in α..β, g x) - (β - α) * ∑ i, ω i * g (y i)| ≤ (β - α) * ε := by
  have huIcc : uIcc α β = Icc α β := uIcc_of_le hαβ
  have hint : IntervalIntegrable g volume α β :=
    (hg.mono (by rw [huIcc])).intervalIntegrable
  have h1 : ∀ i : Fin m, (∫ x in α..β, (g x - g (y i)))
      = (∫ x in α..β, g x) - (β - α) * g (y i) := fun i => by
    rw [intervalIntegral.integral_sub hint intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul]
  have key : ∑ i, ω i * ∫ x in α..β, (g x - g (y i))
      = (∫ x in α..β, g x) - (β - α) * ∑ i, ω i * g (y i) := by
    calc ∑ i, ω i * ∫ x in α..β, (g x - g (y i))
        = ∑ i, (ω i * (∫ x in α..β, g x) - ω i * ((β - α) * g (y i))) :=
          Finset.sum_congr rfl fun i _ => by rw [h1 i]; ring
      _ = (∑ i, ω i) * (∫ x in α..β, g x) - (β - α) * ∑ i, ω i * g (y i) := by
          rw [Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.mul_sum]
          congr 1
          exact Finset.sum_congr rfl fun i _ => by ring
      _ = (∫ x in α..β, g x) - (β - α) * ∑ i, ω i * g (y i) := by rw [hωsum, one_mul]
  rw [← key]
  have hbound : ∀ i : Fin m, |∫ x in α..β, (g x - g (y i))| ≤ (β - α) * ε := by
    intro i
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := α) (b := β)
      (f := fun x => g x - g (y i)) (C := ε) fun x hx => by
        rw [Real.norm_eq_abs]
        have hxmem : x ∈ Icc α β := huIcc ▸ Set.uIoc_subset_uIcc hx
        exact hosc x hxmem (y i) (hy i)
    rw [Real.norm_eq_abs, abs_of_nonneg (by linarith : (0 : ℝ) ≤ β - α)] at this
    linarith [this]
  calc |∑ i, ω i * ∫ x in α..β, (g x - g (y i))|
      ≤ ∑ i, |ω i * ∫ x in α..β, (g x - g (y i))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ω i * ((β - α) * ε) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [abs_mul, abs_of_nonneg (hω i)]
        exact mul_le_mul_of_nonneg_left (hbound i) (hω i)
    _ = (β - α) * ε := by rw [← Finset.sum_mul, hωsum, one_mul]

/-- **The Riemann sum bound for a composite rule.** Let $g$ be continuous on $[a, b]$, and let
$a = t_0 \le t_1 \le \dots \le t_N = b$ with $t_{j+1} - t_j \le h$. Let
$\omega_0, \dots, \omega_{m-1} \ge 0$ with $\sum_i \omega_i = 1$, and let the nodes $y_{ji}$ lie
in $[t_j, t_{j+1}]$. If $|g(u) - g(v)| \le \varepsilon$ for all $u, v \in [a, b]$ with
$|u - v| \le h$, then
$$\Bigl| \int_a^b g - \sum_{j < N} (t_{j+1} - t_j) \sum_i \omega_i g(y_{ji}) \Bigr| \le (b - a)
  \varepsilon.$$

The bound uses no degree of exactness, only the modulus of continuity of $g$. This is why a
composite rule converges for every continuous integrand when the mesh tends to zero
(`Quadrature.tendsto_compositeSum`). -/
theorem abs_sub_compositeSum_le {N : ℕ} {t : ℕ → ℝ} (hg : ContinuousOn g (Icc a b))
    (ht0 : t 0 = a) (htN : t N = b) (htmono : ∀ j < N, t j ≤ t (j + 1))
    (htmesh : ∀ j < N, t (j + 1) - t j ≤ h) {m : ℕ} {ω : Fin m → ℝ} (hω : ∀ i, 0 ≤ ω i)
    (hωsum : ∑ i, ω i = 1) {y : ℕ → Fin m → ℝ}
    (hy : ∀ j < N, ∀ i, y j i ∈ Icc (t j) (t (j + 1)))
    (hosc : ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, |u - v| ≤ h → |g u - g v| ≤ ε) :
    |(∫ x in a..b, g x) - ∑ j ∈ Finset.range N, (t (j + 1) - t j) * ∑ i, ω i * g (y j i)|
      ≤ (b - a) * ε := by
  have hmono : MonotoneOn t (Iic N) := monotoneOn_of_le_succ ordConnected_Iic fun j _ _ hj => by
    simp only [Order.succ_eq_add_one, mem_Iic] at hj ⊢
    exact htmono j hj
  have hmem : ∀ j ≤ N, t j ∈ Icc a b := fun j hj =>
    ⟨ht0 ▸ hmono (Nat.zero_le N) hj (Nat.zero_le j), htN ▸ hmono hj self_mem_Iic hj⟩
  have hsub : ∀ j < N, Icc (t j) (t (j + 1)) ⊆ Icc a b := fun j hj =>
    Icc_subset_Icc (hmem j hj.le).1 (hmem (j + 1) hj).2
  have hsplit : (∫ x in a..b, g x) = ∑ j ∈ Finset.range N, ∫ x in (t j)..(t (j + 1)), g x := by
    rw [intervalIntegral.sum_integral_adjacent_intervals (fun k hk => ?_), ht0, htN]
    exact (hg.mono (by rw [uIcc_of_le (htmono k hk)]; exact hsub k hk)).intervalIntegrable
  rw [hsplit, ← Finset.sum_sub_distrib]
  calc |∑ j ∈ Finset.range N,
          ((∫ x in (t j)..(t (j + 1)), g x) - (t (j + 1) - t j) * ∑ i, ω i * g (y j i))|
      ≤ ∑ j ∈ Finset.range N,
          |(∫ x in (t j)..(t (j + 1)), g x) - (t (j + 1) - t j) * ∑ i, ω i * g (y j i)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.range N, (t (j + 1) - t j) * ε := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hjN := Finset.mem_range.mp hj
        refine abs_sub_panelSum_le (htmono j hjN) (hg.mono (hsub j hjN)) hω hωsum (hy j hjN)
          fun u hu v hv => ?_
        refine hosc u (hsub j hjN hu) v (hsub j hjN hv) ?_
        rw [abs_sub_le_iff]
        exact ⟨by linarith [hu.2, hv.1, htmesh j hjN], by linarith [hv.2, hu.1, htmesh j hjN]⟩
    _ = (b - a) * ε := by rw [← Finset.sum_mul, Finset.sum_range_sub, ht0, htN]

/-- **The Riemann sum theorem.** Let $a \le b$ and let $g$ be continuous on $[a, b]$. For each $n$,
let $a = t_{n,0} \le \dots \le t_{n,N_n} = b$ be a partition with $t_{n,j+1} - t_{n,j} \le h_n$,
where $h_n \to 0$. Let $\omega_0, \dots, \omega_{m-1} \ge 0$ with $\sum_i \omega_i = 1$, and let
the nodes $y_{n,j,i}$ lie in $[t_{n,j}, t_{n,j+1}]$. Then
$$\sum_{j < N_n} (t_{n,j+1} - t_{n,j}) \sum_i \omega_i g(y_{n,j,i}) \to \int_a^b g \qquad (n \to
  \infty).$$

The panel rule is fixed and its degree of exactness does not grow, so this is not a case of the
Szegő–Pólya criterion `Quadrature.tendsto_iff_bddAbove_sum_abs`. The proof is
`Quadrature.abs_sub_compositeSum_le` together with the uniform continuity of $g$. -/
theorem tendsto_compositeSum (hab : a ≤ b) (hg : ContinuousOn g (Icc a b)) {N : ℕ → ℕ}
    {t : ℕ → ℕ → ℝ} {hs : ℕ → ℝ} (ht0 : ∀ n, t n 0 = a) (htN : ∀ n, t n (N n) = b)
    (htmono : ∀ n, ∀ j < N n, t n j ≤ t n (j + 1))
    (htmesh : ∀ n, ∀ j < N n, t n (j + 1) - t n j ≤ hs n) (hh : Tendsto hs atTop (𝓝 0))
    {m : ℕ} {ω : Fin m → ℝ} (hω : ∀ i, 0 ≤ ω i) (hωsum : ∑ i, ω i = 1) {y : ℕ → ℕ → Fin m → ℝ}
    (hy : ∀ n, ∀ j < N n, ∀ i, y n j i ∈ Icc (t n j) (t n (j + 1))) :
    Tendsto (fun n => ∑ j ∈ Finset.range (N n), (t n (j + 1) - t n j) * ∑ i, ω i * g (y n j i))
      atTop (𝓝 (∫ x in a..b, g x)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set ε' := ε / (b - a + 1) with hε'def
  have hε' : 0 < ε' := by positivity
  obtain ⟨δ, hδ, hδg⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc (a := a) (b := b)).uniformContinuousOn_of_continuous hg) ε' hε'
  obtain ⟨n₀, hn₀⟩ := Metric.tendsto_atTop.mp hh δ hδ
  refine ⟨n₀, fun n hn => ?_⟩
  have hhn : hs n < δ := by
    have := hn₀ n hn
    rw [Real.dist_eq, sub_zero] at this
    exact (le_abs_self _).trans_lt this
  have hosc : ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, |u - v| ≤ hs n → |g u - g v| ≤ ε' := by
    intro u hu v hv huv
    have := hδg u hu v hv (by rw [Real.dist_eq]; exact huv.trans_lt hhn)
    rw [Real.dist_eq] at this
    exact this.le
  have hbound := abs_sub_compositeSum_le hg (ht0 n) (htN n) (htmono n) (htmesh n) hω hωsum
    (hy n) hosc
  rw [Real.dist_eq, abs_sub_comm]
  refine hbound.trans_lt ?_
  have hpos : (0 : ℝ) < b - a + 1 := by linarith
  rw [hε'def, mul_div_assoc', div_lt_iff₀ hpos]
  linarith

end RiemannSum

/-- Let $G$ be continuous on $[a, b]$, let $u, v \in [a, b]$, let $\kappa < 0$ and let $N \ge 1$. If
the numbers $e_0, \dots, e_{N-1}$ satisfy $G(v) \kappa \le e_j \le G(u) \kappa$, then
$$\sum_{j < N} e_j = N \kappa \, G(\xi)$$
for some $\xi \in [a, b]$.

This is the last step of each composite error formula in mean value form. There $e_j$ are the
panel errors, and $G(u)$ and $G(v)$ are the extreme values of a derivative. The sum lies between
$N \kappa G(v)$ and $N \kappa G(u)$, and the intermediate value theorem between $u$ and $v$
gives $\xi$. -/
theorem exists_sum_eq_mul_of_forall_mem {a b u v κ : ℝ} {G : ℝ → ℝ}
    (hG : ContinuousOn G (Set.Icc a b)) (hu : u ∈ Set.Icc a b) (hv : v ∈ Set.Icc a b)
    (hκ : κ < 0) {N : ℕ} (hN : 0 < N) {e : ℕ → ℝ}
    (he : ∀ j < N, G v * κ ≤ e j ∧ e j ≤ G u * κ) :
    ∃ ξ ∈ Set.Icc a b, ∑ j ∈ Finset.range N, e j = N * κ * G ξ := by
  set S : ℝ := N * κ with hS
  have hSneg : S < 0 := mul_neg_of_pos_of_neg (Nat.cast_pos.mpr hN) hκ
  have hsum : ∀ c : ℝ, ∑ _j ∈ Finset.range N, c * κ = c * S := fun c => by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hS]
    ring
  have hlow : G v * S ≤ ∑ j ∈ Finset.range N, e j := by
    rw [← hsum]
    exact Finset.sum_le_sum fun j hj => (he j (Finset.mem_range.mp hj)).1
  have hhigh : ∑ j ∈ Finset.range N, e j ≤ G u * S := by
    rw [← hsum]
    exact Finset.sum_le_sum fun j hj => (he j (Finset.mem_range.mp hj)).2
  have hcmem : (∑ j ∈ Finset.range N, e j) / S ∈ Set.uIcc (G u) (G v) := by
    have h1 : G u ≤ (∑ j ∈ Finset.range N, e j) / S := by
      rw [le_div_iff_of_neg hSneg]
      linarith [hhigh]
    have h2 : (∑ j ∈ Finset.range N, e j) / S ≤ G v := by
      rw [div_le_iff_of_neg hSneg]
      linarith [hlow]
    exact Set.mem_uIcc_of_le h1 h2
  have huv : Set.uIcc u v ⊆ Set.Icc a b := Set.uIcc_subset_Icc hu hv
  obtain ⟨ξ, hξ, hξval⟩ := intermediate_value_uIcc (hG.mono huv) hcmem
  refine ⟨ξ, huv hξ, ?_⟩
  rw [hξval, mul_comm]
  exact (div_mul_cancel₀ _ hSneg.ne).symm

section Trapezoid

variable {a b h : ℝ} {g g' g'' : ℝ → ℝ}

/-- **The composite trapezoidal sum** of $g$ with $N$ panels on the uniform mesh $x_j = a + jh$:
$$T_N = \sum_{j < N} \frac{h}{2} \bigl(g(x_j) + g(x_{j+1})\bigr).$$

The usual form $h \bigl(\tfrac12 g(x_0) + g(x_1) + \dots + g(x_{N-1}) + \tfrac12 g(x_N)\bigr)$
is `Quadrature.trapezoidSum_eq`. -/
noncomputable def trapezoidSum (g : ℝ → ℝ) (a h : ℝ) (N : ℕ) : ℝ :=
  ∑ j ∈ Finset.range N, h / 2 * (g (a + j * h) + g (a + (j + 1) * h))

/-- For $N \ge 1$, the composite trapezoidal sum is
$$T_N = h \Bigl( \frac{g(a) + g(a + Nh)}{2} + \sum_{j=1}^{N-1} g(a + jh) \Bigr):$$
the interior nodes have the weight $h$ and the two endpoints the weight $h/2$. -/
theorem trapezoidSum_eq {N : ℕ} (hN : 0 < N) :
    trapezoidSum g a h N
      = h * ((g a + g (a + N * h)) / 2 + ∑ j ∈ Finset.Ico 1 N, g (a + j * h)) := by
  set f : ℕ → ℝ := fun j => g (a + j * h) with hf
  have hbot : ∑ j ∈ Finset.range N, f j = f 0 + ∑ j ∈ Finset.Ico 1 N, f j := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hN]
  have htop : ∑ j ∈ Finset.range N, f (j + 1)
      = (∑ j ∈ Finset.range N, f j) + f N - f 0 := by
    have := Finset.sum_range_succ' f N
    rw [Finset.sum_range_succ (f := f) (n := N)] at this
    linarith
  have hsplit : trapezoidSum g a h N
      = h / 2 * ((∑ j ∈ Finset.range N, f j) + ∑ j ∈ Finset.range N, f (j + 1)) := by
    rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, trapezoidSum]
    exact Finset.sum_congr rfl fun j _ => by simp only [hf]; push_cast; ring
  rw [hsplit, htop, hbot, hf]
  push_cast
  ring_nf

/-- **The Peano identity of the trapezoidal rule on one panel.** Let $g$ have the derivative $g'$,
and $g'$ the derivative $g''$, at every point between $\alpha$ and $\beta$, and let $g''$ be
integrable there. Then
$$\int_\alpha^\beta g(t) \, dt - \frac{\beta - \alpha}{2} \bigl(g(\alpha) + g(\beta)\bigr) =
  \int_\alpha^\beta \frac{(t - \alpha)(t - \beta)}{2} g''(t) \, dt.$$

The kernel $(t - \alpha)(t - \beta)/2$ is nonpositive between $\alpha$ and $\beta$. The proof is
two integrations by parts. -/
theorem sub_trapezoid_eq_integral_peanoKernel {α β : ℝ}
    (hg : ∀ x ∈ Set.uIcc α β, HasDerivAt g (g' x) x)
    (hg' : ∀ x ∈ Set.uIcc α β, HasDerivAt g' (g'' x) x)
    (hg'' : IntervalIntegrable g'' volume α β) :
    (∫ t in α..β, g t) - (β - α) / 2 * (g α + g β)
      = ∫ t in α..β, (t - α) * (t - β) / 2 * g'' t := by
  have hcg' : ContinuousOn g' (Set.uIcc α β) := fun x hx =>
    (hg' x hx).continuousAt.continuousWithinAt
  have hφ : ∀ x ∈ Set.uIcc α β,
      HasDerivAt (fun t => (t - α) * (t - β) / 2) (x - (α + β) / 2) x := by
    intro x _
    have hx : HasDerivAt (fun t : ℝ => (t - α) * (t - β) / 2)
        ((1 * (x - β) + (x - α) * 1) / 2) x :=
      (((hasDerivAt_id x).sub_const α).mul ((hasDerivAt_id x).sub_const β)).div_const 2
    convert hx using 1
    ring
  have hψ : ∀ x ∈ Set.uIcc α β, HasDerivAt (fun t : ℝ => t - (α + β) / 2) 1 x := fun x _ =>
    (hasDerivAt_id x).sub_const _
  have h1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul hφ hg'
    ((continuous_id.sub continuous_const).intervalIntegrable _ _) hg''
  have h2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul hψ hg
    (intervalIntegrable_const (c := (1 : ℝ))) (hcg'.intervalIntegrable)
  simp only [sub_self, zero_mul, zero_div, one_mul] at h1 h2
  rw [h2] at h1
  rw [h1]
  ring

/-- The Peano kernel of the trapezoidal rule has the integral
$$\int_\alpha^\beta \frac{(t - \alpha)(t - \beta)}{2} \, dt = -\frac{(\beta - \alpha)^3}{12}.$$
-/
theorem integral_peanoKernel {α β : ℝ} :
    (∫ t in α..β, (t - α) * (t - β) / 2) = -(β - α) ^ 3 / 12 := by
  have hF : ∀ x ∈ Set.uIcc α β,
      HasDerivAt (fun t : ℝ => t ^ 3 / 6 - (α + β) * t ^ 2 / 4 + α * β * t / 2)
        ((x - α) * (x - β) / 2) x := by
    intro x _
    have h3 : HasDerivAt (fun t : ℝ => t ^ 3 / 6 - (α + β) * t ^ 2 / 4 + α * β * t / 2)
        ((3 : ℕ) * x ^ 2 / 6 - (α + β) * ((2 : ℕ) * x ^ 1) / 4 + α * β * 1 / 2) x :=
      (((hasDerivAt_pow 3 x).div_const 6).sub
          (((hasDerivAt_pow 2 x).const_mul (α + β)).div_const 4)).add
        (((hasDerivAt_id x).const_mul (α * β)).div_const 2)
    convert h3 using 1
    push_cast
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
    ((continuous_id.sub continuous_const).mul (continuous_id.sub continuous_const)
      |>.div_const 2 |>.intervalIntegrable _ _)]
  ring

/-- **The error of the composite trapezoidal rule in mean value form.** Let $a < b$, let $N \ge 1$
and $h = (b - a)/N$. Let $g$ have the derivative $g'$, and $g'$ the derivative $g''$, at every
point of $[a, b]$, with $g''$ continuous on $[a, b]$. Then for some $\xi \in [a, b]$,
$$\int_a^b g(t) \, dt - T_N = -\frac{h^2 (b - a)}{12} g''(\xi),$$
where $T_N$ is the composite trapezoidal sum on the mesh $x_j = a + jh$. This is in Example
12.4.5 of [han2009theoretical] and in §9.4 of [kress1998numerical].

The error on each panel is the Peano integral of
`Quadrature.sub_trapezoid_eq_integral_peanoKernel`. The kernel does not change sign, so each
panel error lies between $-h^3 M/12$ and $-h^3 m/12$, where $m$ and $M$ are the extreme values
of $g''$. The intermediate value theorem collects the $N$ panels into one value of $g''$. -/
theorem sub_composite_trapezoid_eq (hab : a < b) {N : ℕ} (hN : 0 < N) (hh : h = (b - a) / N)
    (hg : ∀ x ∈ Set.Icc a b, HasDerivAt g (g' x) x)
    (hg' : ∀ x ∈ Set.Icc a b, HasDerivAt g' (g'' x) x) (hg'' : ContinuousOn g'' (Set.Icc a b)) :
    ∃ ξ ∈ Set.Icc a b,
      (∫ t in a..b, g t) - trapezoidSum g a h N = -(h ^ 2 * (b - a) / 12) * g'' ξ := by
  have hhpos : 0 < h := by rw [hh]; positivity
  set x : ℕ → ℝ := fun j => a + j * h with hxdef
  have hx0 : x 0 = a := by simp [hxdef]
  have hxN : x N = b := by
    have hc : (N : ℝ) * ((b - a) / N) = b - a := by field_simp
    simp only [hxdef, hh, hc]
    ring
  have hxstep : ∀ j : ℕ, x (j + 1) - x j = h := by
    intro j; rw [hxdef]; push_cast; ring
  have hxmono : ∀ j : ℕ, x j ≤ x (j + 1) := fun j => by linarith [hxstep j, hhpos]
  have hxmem : ∀ j ≤ N, x j ∈ Set.Icc a b := fun j hj =>
    ⟨hx0 ▸ monotone_nat_of_le_succ hxmono (Nat.zero_le j), hxN ▸ monotone_nat_of_le_succ hxmono hj⟩
  have hxsub : ∀ j < N, Set.Icc (x j) (x (j + 1)) ⊆ Set.Icc a b := fun j hj =>
    Set.Icc_subset_Icc (hxmem j hj.le).1 (hxmem (j + 1) hj).2
  have huIcc : ∀ j : ℕ, Set.uIcc (x j) (x (j + 1)) = Set.Icc (x j) (x (j + 1)) := fun j =>
    Set.uIcc_of_le (hxmono j)
  -- the panel identity
  have hpanel : ∀ j < N, (∫ t in (x j)..(x (j + 1)), g t) - h / 2 * (g (x j) + g (x (j + 1)))
      = ∫ t in (x j)..(x (j + 1)), (t - x j) * (t - x (j + 1)) / 2 * g'' t := by
    intro j hj
    have hsub : Set.uIcc (x j) (x (j + 1)) ⊆ Set.Icc a b := by
      rw [huIcc j]; exact hxsub j hj
    rw [← hxstep j]
    exact sub_trapezoid_eq_integral_peanoKernel (fun y hy => hg y (hsub hy))
      (fun y hy => hg' y (hsub hy))
      ((hg''.mono hsub).intervalIntegrable)
  -- the error as a sum of panel integrals
  have hint : ∀ j < N, IntervalIntegrable g volume (x j) (x (j + 1)) := by
    intro j hj
    refine ContinuousOn.intervalIntegrable fun y hy => ?_
    exact (hg y (hxsub j hj (by rwa [huIcc j] at hy))).continuousAt.continuousWithinAt
  have htrap : trapezoidSum g a h N
      = ∑ j ∈ Finset.range N, h / 2 * (g (x j) + g (x (j + 1))) := by
    rw [trapezoidSum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hxdef]
    push_cast
    ring
  have hsplit : (∫ t in a..b, g t) - trapezoidSum g a h N
      = ∑ j ∈ Finset.range N,
          ∫ t in (x j)..(x (j + 1)), (t - x j) * (t - x (j + 1)) / 2 * g'' t := by
    rw [htrap, ← hx0, ← hxN, ← intervalIntegral.sum_integral_adjacent_intervals hint,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j hj => hpanel j (Finset.mem_range.mp hj)
  -- the extreme values of the second derivative
  obtain ⟨u, hu, hmin⟩ := (isCompact_Icc (a := a) (b := b)).exists_isMinOn
    ⟨a, Set.left_mem_Icc.2 hab.le⟩ hg''
  obtain ⟨v, hv, hmax⟩ := (isCompact_Icc (a := a) (b := b)).exists_isMaxOn
    ⟨a, Set.left_mem_Icc.2 hab.le⟩ hg''
  have hpanelint : ∀ j < N, IntervalIntegrable
      (fun t => (t - x j) * (t - x (j + 1)) / 2 * g'' t) volume (x j) (x (j + 1)) := by
    intro j hj
    refine ContinuousOn.intervalIntegrable (ContinuousOn.mul ?_ ?_)
    · exact (((continuous_id.sub continuous_const).mul
        (continuous_id.sub continuous_const)).div_const 2).continuousOn
    · exact hg''.mono (by rw [huIcc j]; exact hxsub j hj)
  have hkerint : ∀ j : ℕ, IntervalIntegrable
      (fun t => (t - x j) * (t - x (j + 1)) / 2) volume (x j) (x (j + 1)) :=
    fun j => (((continuous_id.sub continuous_const).mul
      (continuous_id.sub continuous_const)).div_const 2).intervalIntegrable _ _
  have hkerneg : ∀ j : ℕ, ∀ t ∈ Set.Icc (x j) (x (j + 1)),
      (t - x j) * (t - x (j + 1)) / 2 ≤ 0 := by
    intro j t ht
    have h1 : 0 ≤ t - x j := by linarith [ht.1]
    have h2 : t - x (j + 1) ≤ 0 := by linarith [ht.2]
    nlinarith
  have hkerval : ∀ j : ℕ, (∫ t in (x j)..(x (j + 1)), (t - x j) * (t - x (j + 1)) / 2)
      = -h ^ 3 / 12 := by
    intro j
    rw [integral_peanoKernel, hxstep j]
  -- the two sided bound on one panel
  have hbound : ∀ j < N, g'' v * (-h ^ 3 / 12)
      ≤ (∫ t in (x j)..(x (j + 1)), (t - x j) * (t - x (j + 1)) / 2 * g'' t)
      ∧ (∫ t in (x j)..(x (j + 1)), (t - x j) * (t - x (j + 1)) / 2 * g'' t)
        ≤ g'' u * (-h ^ 3 / 12) := by
    intro j hj
    have hle := hxmono j
    constructor
    · have := intervalIntegral.integral_mono_on (μ := volume) (a := x j) (b := x (j + 1))
        (f := fun t => (t - x j) * (t - x (j + 1)) / 2 * g'' v)
        (g := fun t => (t - x j) * (t - x (j + 1)) / 2 * g'' t) hle
        ((hkerint j).mul_const _) (hpanelint j hj) fun t ht =>
          mul_le_mul_of_nonpos_left (hmax (hxsub j hj ht)) (hkerneg j t ht)
      rw [intervalIntegral.integral_mul_const, hkerval j] at this
      linarith
    · have := intervalIntegral.integral_mono_on (μ := volume) (a := x j) (b := x (j + 1))
        (f := fun t => (t - x j) * (t - x (j + 1)) / 2 * g'' t)
        (g := fun t => (t - x j) * (t - x (j + 1)) / 2 * g'' u) hle
        (hpanelint j hj) ((hkerint j).mul_const _) fun t ht =>
          mul_le_mul_of_nonpos_left (hmin (hxsub j hj ht)) (hkerneg j t ht)
      rw [intervalIntegral.integral_mul_const, hkerval j] at this
      linarith
  -- sum the bounds and apply the intermediate value theorem
  have hNh : (N : ℝ) * h = b - a := by rw [hh]; field_simp
  obtain ⟨ξ, hξ, hE⟩ := exists_sum_eq_mul_of_forall_mem hg'' hu hv
    (by have := pow_pos hhpos 3; linarith) hN hbound
  refine ⟨ξ, hξ, ?_⟩
  rw [hsplit, hE, ← hNh]
  ring

end Trapezoid

/-! ### Convergence of the composite trapezoidal and Simpson rules -/

section UniformMesh

variable {a b : ℝ} {g : ℝ → ℝ}

/-- **The composite Simpson sum** of $g$ with $N$ panels on the uniform mesh $x_j = a + jh$:
$$S_N = \sum_{j < N} \frac{h}{6} \Bigl(g(x_j) + 4 g\bigl(x_j + \tfrac{h}{2}\bigr) +
  g(x_{j+1})\Bigr).$$
The panel rule is Simpson's rule, with the weights $\tfrac16, \tfrac46, \tfrac16$ at the two
endpoints and the midpoint of the panel. -/
noncomputable def simpsonSum (g : ℝ → ℝ) (a h : ℝ) (N : ℕ) : ℝ :=
  ∑ j ∈ Finset.range N, h / 6 * (g (a + j * h) + 4 * g (a + j * h + h / 2) + g (a + (j + 1) * h))

/-- **The composite Simpson rule is the first Romberg column.** For all $a$, $h$ and $N$,
$$S_N = \frac{4 T_{2N} - T_N}{3},$$
where $S_N$ and $T_N$ have the mesh $h$ and $T_{2N}$ has the mesh $h/2$.

The proof writes the trapezoidal sum with $2N$ panels as a sum over even and odd indices. -/
theorem simpsonSum_eq_trapezoidSum (f : ℝ → ℝ) (a h : ℝ) (N : ℕ) :
    Quadrature.simpsonSum f a h N
      = (4 * Quadrature.trapezoidSum f a (h / 2) (2 * N) - Quadrature.trapezoidSum f a h N)
        / 3 := by
  have hsplit : ∀ (g : ℕ → ℝ) (N : ℕ),
      ∑ j ∈ Finset.range (2 * N), g j = ∑ i ∈ Finset.range N, (g (2 * i) + g (2 * i + 1)) := by
    intro g N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [show 2 * (N + 1) = 2 * N + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
        ih, Finset.sum_range_succ]
      ring
  rw [Quadrature.trapezoidSum, Quadrature.trapezoidSum, Quadrature.simpsonSum, hsplit,
    Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  push_cast
  have e1 : a + (2 * (i : ℝ) + 1) * (h / 2) = a + i * h + h / 2 := by ring
  have e2 : a + (2 * (i : ℝ) + 1 + 1) * (h / 2) = a + (i + 1) * h := by ring
  have e3 : a + 2 * (i : ℝ) * (h / 2) = a + i * h := by ring
  rw [e1, e2, e3]
  ring

/-- **Convergence of a composite rule on the uniform mesh.** Let $a \le b$, let $g$ be continuous on
$[a, b]$, let $N_n \ge 1$ and $h_n = (b - a)/N_n$ with $h_n \to 0$. Let
$\omega_0, \dots, \omega_{m-1} \ge 0$ with $\sum_i \omega_i = 1$, and let
$c_0, \dots, c_{m-1} \in [0, 1]$. Then
$$\sum_{j < N_n} h_n \sum_i \omega_i \, g(a + j h_n + c_i h_n) \to \int_a^b g \qquad (n \to
  \infty).$$

This is the common form of the convergence proofs on the uniform mesh. The partition
$x_j = a + j h_n$ satisfies the hypotheses of `Quadrature.tendsto_compositeSum`. -/
theorem tendsto_uniformMesh {N : ℕ → ℕ} {hs : ℕ → ℝ} {m : ℕ} {ω : Fin m → ℝ}
    {c : Fin m → ℝ} (hab : a ≤ b) (hg : ContinuousOn g (Set.Icc a b)) (hN : ∀ n, 0 < N n)
    (hhs : ∀ n, hs n = (b - a) / N n) (hlim : Tendsto hs atTop (𝓝 0)) (hω : ∀ i, 0 ≤ ω i)
    (hωsum : ∑ i, ω i = 1) (hc : ∀ i, c i ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto (fun n => ∑ j ∈ Finset.range (N n),
        hs n * ∑ i, ω i * g (a + j * hs n + c i * hs n)) atTop (𝓝 (∫ t in a..b, g t)) := by
  have hsnn : ∀ n, 0 ≤ hs n := fun n => by
    rw [hhs n]
    positivity
  have hmain := tendsto_compositeSum (a := a) (b := b) hab hg (N := N)
    (t := fun n j => a + j * hs n) (hs := hs) (fun n => by simp)
    (fun n => by
      have hNR : ((N n : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (hN n).ne'
      rw [hhs n]
      field_simp
      ring)
    (fun n j _ => by push_cast; nlinarith [hsnn n])
    (fun n j _ => by push_cast; nlinarith [hsnn n]) hlim hω hωsum
    (y := fun n j i => a + j * hs n + c i * hs n)
    (fun n j _ i => by
      constructor
      · nlinarith [hsnn n, (hc i).1]
      · push_cast
        nlinarith [hsnn n, (hc i).2])
  refine hmain.congr fun n => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  push_cast
  ring_nf

/-- **The composite trapezoidal rule converges.** Let $a \le b$, let $g$ be continuous on $[a, b]$,
and let $N_n \ge 1$ and $h_n = (b - a)/N_n$ with $h_n \to 0$. Then the composite trapezoidal
sums with $N_n$ panels of length $h_n$ converge to $\int_a^b g$. -/
theorem tendsto_trapezoidSum {N : ℕ → ℕ} {hs : ℕ → ℝ} (hab : a ≤ b)
    (hg : ContinuousOn g (Set.Icc a b)) (hN : ∀ n, 0 < N n) (hhs : ∀ n, hs n = (b - a) / N n)
    (hlim : Tendsto hs atTop (𝓝 0)) :
    Tendsto (fun n => trapezoidSum g a (hs n) (N n)) atTop (𝓝 (∫ t in a..b, g t)) := by
  have h := tendsto_uniformMesh (g := g) (ω := ![1 / 2, 1 / 2]) (c := ![0, 1]) hab hg hN hhs hlim
    (by intro i; fin_cases i <;> norm_num) (by simp [Fin.sum_univ_two]; norm_num)
    (by intro i; fin_cases i <;> norm_num)
  refine h.congr fun n => ?_
  rw [trapezoidSum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring_nf

/-- **The composite Simpson rule converges.** Let $a \le b$, let $g$ be continuous on $[a, b]$, and
let $N_n \ge 1$ and $h_n = (b - a)/N_n$ with $h_n \to 0$. Then the composite Simpson sums with
$N_n$ panels of length $h_n$ converge to $\int_a^b g$.

The weights of Simpson's rule are nonnegative and have sum $1$, so this is the same Riemann sum
theorem as for the trapezoidal rule. The higher order of Simpson's rule shows only in the error
formula for a smooth integrand. -/
theorem tendsto_simpsonSum {N : ℕ → ℕ} {hs : ℕ → ℝ} (hab : a ≤ b)
    (hg : ContinuousOn g (Set.Icc a b)) (hN : ∀ n, 0 < N n) (hhs : ∀ n, hs n = (b - a) / N n)
    (hlim : Tendsto hs atTop (𝓝 0)) :
    Tendsto (fun n => simpsonSum g a (hs n) (N n)) atTop (𝓝 (∫ t in a..b, g t)) := by
  have h := tendsto_uniformMesh (g := g) (ω := ![1 / 6, 4 / 6, 1 / 6]) (c := ![0, 1 / 2, 1])
    hab hg hN hhs hlim (by intro i; fin_cases i <;> norm_num)
    (by simp [Fin.sum_univ_three]; norm_num) (by intro i; fin_cases i <;> norm_num)
  refine h.congr fun n => ?_
  rw [simpsonSum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons]
  ring_nf

end UniformMesh

/-! ### The Euler–Maclaurin form of the trapezoidal error -/

section EulerMaclaurin

variable {a b h : ℝ} {g g' g'' g₃ g₄ : ℝ → ℝ}

/-- The **second Peano kernel** of the trapezoidal rule has the integral
$$\int_\alpha^\beta \frac{(t - \alpha)^2 (t - \beta)^2}{24} \, dt = \frac{(\beta -
  \alpha)^5}{720}.$$

The kernel is nonnegative. This makes the remainder of the Euler–Maclaurin expansion easy to
bound. -/
theorem integral_peanoKernel_sq {α β : ℝ} :
    (∫ t in α..β, (t - α) ^ 2 * (t - β) ^ 2 / 24) = (β - α) ^ 5 / 720 := by
  have hF : ∀ x ∈ Set.uIcc α β,
      HasDerivAt (fun t : ℝ => (t ^ 5 / 5 - (α + β) * t ^ 4 / 2
          + ((α + β) ^ 2 + 2 * (α * β)) * t ^ 3 / 3 - (α + β) * (α * β) * t ^ 2
          + (α * β) ^ 2 * t) / 24)
        ((x - α) ^ 2 * (x - β) ^ 2 / 24) x := by
    intro x _
    have hd : HasDerivAt (fun t : ℝ => t ^ 5 / 5 - (α + β) * t ^ 4 / 2
        + ((α + β) ^ 2 + 2 * (α * β)) * t ^ 3 / 3 - (α + β) * (α * β) * t ^ 2
        + (α * β) ^ 2 * t)
        ((5 : ℕ) * x ^ 4 / 5 - (α + β) * ((4 : ℕ) * x ^ 3) / 2
          + ((α + β) ^ 2 + 2 * (α * β)) * ((3 : ℕ) * x ^ 2) / 3
          - (α + β) * (α * β) * ((2 : ℕ) * x ^ 1) + (α * β) ^ 2 * 1) x :=
      ((((hasDerivAt_pow 5 x).div_const 5).sub
        (((hasDerivAt_pow 4 x).const_mul (α + β)).div_const 2)).add
          (((hasDerivAt_pow 3 x).const_mul ((α + β) ^ 2 + 2 * (α * β))).div_const 3)).sub
        ((hasDerivAt_pow 2 x).const_mul ((α + β) * (α * β))) |>.add
        ((hasDerivAt_id x).const_mul ((α * β) ^ 2))
    have heq : (x - α) ^ 2 * (x - β) ^ 2 / 24
        = ((5 : ℕ) * x ^ 4 / 5 - (α + β) * ((4 : ℕ) * x ^ 3) / 2
          + ((α + β) ^ 2 + 2 * (α * β)) * ((3 : ℕ) * x ^ 2) / 3
          - (α + β) * (α * β) * ((2 : ℕ) * x ^ 1) + (α * β) ^ 2 * 1) / 24 := by
      push_cast
      ring
    rw [heq]
    exact hd.div_const 24
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  ring

/-- **Two more integrations by parts of the Peano identity.** Let $g'$ have the derivative $g''$,
$g''$ the derivative $g'''$, and $g'''$ the derivative $g^{(4)}$ at every point between $\alpha$
and $\beta$, and let $g^{(4)}$ be integrable there. Then
$$\int_\alpha^\beta \frac{(t - \alpha)(t - \beta)}{2} g''(t) \, dt = -\frac{(\beta -
  \alpha)^2}{12} \bigl(g'(\beta) - g'(\alpha)\bigr) + \int_\alpha^\beta \frac{(t - \alpha)^2
  (t - \beta)^2}{24} g^{(4)}(t) \, dt.$$
The second term is $O((\beta - \alpha)^5)$.

The Peano kernel $(t - \alpha)(t - \beta)/2$ differs by the constant $(\beta - \alpha)^2/12$
from a kernel $Q$ of mean zero. The kernel $Q$ has two successive antiderivatives that vanish at
both endpoints. -/
theorem integral_peanoKernel_mul_eq {α β : ℝ}
    (h2 : ∀ x ∈ Set.uIcc α β, HasDerivAt g' (g'' x) x)
    (h3 : ∀ x ∈ Set.uIcc α β, HasDerivAt g'' (g₃ x) x)
    (h4 : ∀ x ∈ Set.uIcc α β, HasDerivAt g₃ (g₄ x) x)
    (hc4 : IntervalIntegrable g₄ volume α β) :
    (∫ t in α..β, (t - α) * (t - β) / 2 * g'' t)
      = -((β - α) ^ 2 / 12) * (g' β - g' α)
        + ∫ t in α..β, (t - α) ^ 2 * (t - β) ^ 2 / 24 * g₄ t := by
  have hcg'' : ContinuousOn g'' (Set.uIcc α β) := fun x hx =>
    (h3 x hx).continuousAt.continuousWithinAt
  have hcg₃ : ContinuousOn g₃ (Set.uIcc α β) := fun x hx =>
    (h4 x hx).continuousAt.continuousWithinAt
  -- the two antiderivatives of the mean-zero kernel
  have hS : ∀ x ∈ Set.uIcc α β, HasDerivAt (fun t : ℝ => (t - α) ^ 2 * (t - β) ^ 2 / 24)
      ((x - α) * (x - β) * (2 * x - α - β) / 12) x := by
    intro x _
    have hd : HasDerivAt (fun t : ℝ => (t - α) ^ 2 * (t - β) ^ 2 / 24)
        ((2 * (x - α) ^ 1 * 1 * (x - β) ^ 2 + (x - α) ^ 2 * (2 * (x - β) ^ 1 * 1)) / 24) x := by
      have h1 : HasDerivAt (fun t : ℝ => (t - α) ^ 2) (2 * (x - α) ^ 1 * 1) x :=
        (((hasDerivAt_id x).sub_const α).pow 2)
      have h2' : HasDerivAt (fun t : ℝ => (t - β) ^ 2) (2 * (x - β) ^ 1 * 1) x :=
        (((hasDerivAt_id x).sub_const β).pow 2)
      exact (h1.mul h2').div_const 24
    have heq : (x - α) * (x - β) * (2 * x - α - β) / 12
        = (2 * (x - α) ^ 1 * 1 * (x - β) ^ 2 + (x - α) ^ 2 * (2 * (x - β) ^ 1 * 1)) / 24 := by
      ring
    rw [heq]
    exact hd
  have hR : ∀ x ∈ Set.uIcc α β,
      HasDerivAt (fun t : ℝ => (t - α) * (t - β) * (2 * t - α - β) / 12)
        ((x - α) * (x - β) / 2 + (β - α) ^ 2 / 12) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ => (t - α) * (t - β)) (1 * (x - β) + (x - α) * 1) x :=
      ((hasDerivAt_id x).sub_const α).mul ((hasDerivAt_id x).sub_const β)
    have h2' : HasDerivAt (fun t : ℝ => 2 * t - α - β) (2 * 1 - 0) x := by
      simpa using (((hasDerivAt_id x).const_mul 2).sub_const α).sub_const β
    have hd := (h1.mul h2').div_const 12
    have heq : (x - α) * (x - β) / 2 + (β - α) ^ 2 / 12
        = ((1 * (x - β) + (x - α) * 1) * (2 * x - α - β)
          + (x - α) * (x - β) * (2 * 1 - 0)) / 12 := by
      ring
    rw [heq]
    exact hd
  have hRint : IntervalIntegrable
      (fun t : ℝ => (t - α) * (t - β) / 2 + (β - α) ^ 2 / 12) volume α β :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hSint : IntervalIntegrable
      (fun t : ℝ => (t - α) * (t - β) * (2 * t - α - β) / 12) volume α β :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hib1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul hS h4 hSint hc4
  have hib2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul hR h3 hRint
    hcg₃.intervalIntegrable
  simp only [sub_self, mul_zero, zero_mul, zero_div, zero_pow, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true] at hib1 hib2
  -- split the mean-zero kernel into the Peano kernel and a constant
  have hsplit : (∫ t in α..β, ((t - α) * (t - β) / 2 + (β - α) ^ 2 / 12) * g'' t)
      = (∫ t in α..β, (t - α) * (t - β) / 2 * g'' t)
        + (β - α) ^ 2 / 12 * (g' β - g' α) := by
    have hfti : (∫ t in α..β, g'' t) = g' β - g' α :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt h2 hcg''.intervalIntegrable
    rw [← hfti, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add]
    · exact intervalIntegral.integral_congr fun t _ => by ring
    · exact (ContinuousOn.mul
        ((by fun_prop : Continuous fun t : ℝ => (t - α) * (t - β) / 2).continuousOn)
        hcg'').intervalIntegrable
    · exact hcg''.intervalIntegrable.const_mul _
  rw [hsplit] at hib2
  linarith [hib1, hib2]

/-- **The Euler–Maclaurin form of the composite trapezoidal error.** Let $a < b$, let $N \ge 1$ and
$h = (b - a)/N$. Let $g$ have derivatives $g', g'', g''', g^{(4)}$ at every point of $[a, b]$,
with $g^{(4)}$ continuous and $|g^{(4)}| \le M$ on $[a, b]$. Then
$$\Bigl| \int_a^b g(t) \, dt - T_N + \frac{h^2}{12} \bigl(g'(b) - g'(a)\bigr) \Bigr| \le
  \frac{(b - a) h^4 M}{720},$$
where $T_N$ is the composite trapezoidal sum on the mesh $x_j = a + jh$.

This is a different statement from the mean value form `Quadrature.sub_composite_trapezoid_eq`:
it names the leading term of the error, and this is what lets Richardson extrapolation raise the
order. The boundary terms of the panels telescope. The remainder on each panel is the integral
against the second Peano kernel $(t - x_j)^2 (t - x_{j+1})^2/24$, which is nonnegative and has
the integral $h^5/720$. -/
theorem abs_sub_trapezoidSum_add_le (hab : a < b) {N : ℕ} (hN : 0 < N) (hh : h = (b - a) / N)
    {M : ℝ} (hg : ∀ x ∈ Set.Icc a b, HasDerivAt g (g' x) x)
    (hg' : ∀ x ∈ Set.Icc a b, HasDerivAt g' (g'' x) x)
    (hg'' : ∀ x ∈ Set.Icc a b, HasDerivAt g'' (g₃ x) x)
    (hg₃ : ∀ x ∈ Set.Icc a b, HasDerivAt g₃ (g₄ x) x) (hc₄ : ContinuousOn g₄ (Set.Icc a b))
    (hM : ∀ t ∈ Set.Icc a b, |g₄ t| ≤ M) :
    |(∫ t in a..b, g t) - trapezoidSum g a h N + h ^ 2 / 12 * (g' b - g' a)|
      ≤ (b - a) * h ^ 4 * M / 720 := by
  have hhpos : 0 < h := by rw [hh]; positivity
  have hcg'' : ContinuousOn g'' (Set.Icc a b) := fun y hy =>
    (hg'' y hy).continuousAt.continuousWithinAt
  set x : ℕ → ℝ := fun j => a + j * h with hxdef
  have hx0 : x 0 = a := by simp [hxdef]
  have hxN : x N = b := by
    have hc : (N : ℝ) * ((b - a) / N) = b - a := by field_simp
    simp only [hxdef, hh, hc]
    ring
  have hxstep : ∀ j : ℕ, x (j + 1) - x j = h := by
    intro j; rw [hxdef]; push_cast; ring
  have hxmono : ∀ j : ℕ, x j ≤ x (j + 1) := fun j => by linarith [hxstep j, hhpos]
  have hxmem : ∀ j ≤ N, x j ∈ Set.Icc a b := fun j hj =>
    ⟨hx0 ▸ monotone_nat_of_le_succ hxmono (Nat.zero_le j), hxN ▸ monotone_nat_of_le_succ hxmono hj⟩
  have hxsub : ∀ j < N, Set.Icc (x j) (x (j + 1)) ⊆ Set.Icc a b := fun j hj =>
    Set.Icc_subset_Icc (hxmem j hj.le).1 (hxmem (j + 1) hj).2
  have huIcc : ∀ j : ℕ, Set.uIcc (x j) (x (j + 1)) = Set.Icc (x j) (x (j + 1)) := fun j =>
    Set.uIcc_of_le (hxmono j)
  have hsubu : ∀ j < N, Set.uIcc (x j) (x (j + 1)) ⊆ Set.Icc a b := fun j hj => by
    rw [huIcc j]; exact hxsub j hj
  -- the panel identity, with the leading term separated
  have hpanel : ∀ j < N, (∫ t in (x j)..(x (j + 1)), g t) - h / 2 * (g (x j) + g (x (j + 1)))
      = -(h ^ 2 / 12) * (g' (x (j + 1)) - g' (x j))
        + ∫ t in (x j)..(x (j + 1)), (t - x j) ^ 2 * (t - x (j + 1)) ^ 2 / 24 * g₄ t := by
    intro j hj
    have hpe := sub_trapezoid_eq_integral_peanoKernel (g := g) (g' := g') (g'' := g'')
      (fun y hy => hg y (hsubu j hj hy)) (fun y hy => hg' y (hsubu j hj hy))
      ((hcg''.mono (hsubu j hj)).intervalIntegrable)
    have hem := integral_peanoKernel_mul_eq (α := x j) (β := x (j + 1)) (g' := g') (g'' := g'')
      (g₃ := g₃) (g₄ := g₄) (fun y hy => hg' y (hsubu j hj hy))
      (fun y hy => hg'' y (hsubu j hj hy)) (fun y hy => hg₃ y (hsubu j hj hy))
      ((hc₄.mono (hsubu j hj)).intervalIntegrable)
    rw [hxstep j] at hpe hem
    rw [hpe, hem]
  -- integrability of the remainder integrand
  have hint : ∀ j < N, IntervalIntegrable g volume (x j) (x (j + 1)) := by
    intro j hj
    refine ContinuousOn.intervalIntegrable fun y hy => ?_
    exact (hg y (hsubu j hj hy)).continuousAt.continuousWithinAt
  -- `fun_prop` must not see the local definition `x`: it unfolds it and times out
  have hkc : ∀ u v : ℝ, Continuous fun t : ℝ => (t - u) ^ 2 * (t - v) ^ 2 / 24 :=
    fun u v => by fun_prop
  have hremint : ∀ j < N, IntervalIntegrable
      (fun t => (t - x j) ^ 2 * (t - x (j + 1)) ^ 2 / 24 * g₄ t) volume (x j) (x (j + 1)) := by
    intro j hj
    exact ((hkc (x j) (x (j + 1))).continuousOn.mul (hc₄.mono (hsubu j hj))).intervalIntegrable
  have hkerint : ∀ j : ℕ, IntervalIntegrable
      (fun t => (t - x j) ^ 2 * (t - x (j + 1)) ^ 2 / 24 * M) volume (x j) (x (j + 1)) :=
    fun j => Continuous.intervalIntegrable ((hkc (x j) (x (j + 1))).mul continuous_const) _ _
  have hkerint' : ∀ j : ℕ, IntervalIntegrable
      (fun t => (t - x j) ^ 2 * (t - x (j + 1)) ^ 2 / 24 * (-M)) volume (x j) (x (j + 1)) :=
    fun j => Continuous.intervalIntegrable ((hkc (x j) (x (j + 1))).mul continuous_const) _ _
  -- each panel remainder is at most `M h⁵ / 720` in absolute value
  have hrem : ∀ j < N, |∫ t in (x j)..(x (j + 1)),
      (t - x j) ^ 2 * (t - x (j + 1)) ^ 2 / 24 * g₄ t| ≤ M * h ^ 5 / 720 := by
    intro j hj
    have hval : (∫ t in (x j)..(x (j + 1)), (t - x j) ^ 2 * (t - x (j + 1)) ^ 2 / 24)
        = h ^ 5 / 720 := by
      rw [integral_peanoKernel_sq, hxstep j]
    have hup : (∫ t in (x j)..(x (j + 1)),
        (t - x j) ^ 2 * (t - x (j + 1)) ^ 2 / 24 * g₄ t) ≤ M * h ^ 5 / 720 := by
      have := intervalIntegral.integral_mono_on (μ := volume) (a := x j) (b := x (j + 1))
        (f := fun t => (t - x j) ^ 2 * (t - x (j + 1)) ^ 2 / 24 * g₄ t)
        (g := fun t => (t - x j) ^ 2 * (t - x (j + 1)) ^ 2 / 24 * M) (hxmono j)
        (hremint j hj) (hkerint j) fun t ht => by
          have hnn : (0 : ℝ) ≤ (t - x j) ^ 2 * (t - x (j + 1)) ^ 2 / 24 := by positivity
          have := (abs_le.1 (hM t (hxsub j hj ht))).2
          exact mul_le_mul_of_nonneg_left this hnn
      rw [intervalIntegral.integral_mul_const, hval] at this
      linarith
    have hlow : -(M * h ^ 5 / 720) ≤ ∫ t in (x j)..(x (j + 1)),
        (t - x j) ^ 2 * (t - x (j + 1)) ^ 2 / 24 * g₄ t := by
      have := intervalIntegral.integral_mono_on (μ := volume) (a := x j) (b := x (j + 1))
        (f := fun t => (t - x j) ^ 2 * (t - x (j + 1)) ^ 2 / 24 * (-M))
        (g := fun t => (t - x j) ^ 2 * (t - x (j + 1)) ^ 2 / 24 * g₄ t) (hxmono j)
        (hkerint' j) (hremint j hj) fun t ht => by
          have hnn : (0 : ℝ) ≤ (t - x j) ^ 2 * (t - x (j + 1)) ^ 2 / 24 := by positivity
          have := (abs_le.1 (hM t (hxsub j hj ht))).1
          exact mul_le_mul_of_nonneg_left this hnn
      rw [intervalIntegral.integral_mul_const, hval] at this
      linarith
    exact abs_le.2 ⟨hlow, hup⟩
  -- the composite identity
  have htrap : trapezoidSum g a h N
      = ∑ j ∈ Finset.range N, h / 2 * (g (x j) + g (x (j + 1))) := by
    rw [trapezoidSum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hxdef]
    push_cast
    ring
  have htel : ∑ j ∈ Finset.range N, -(h ^ 2 / 12) * (g' (x (j + 1)) - g' (x j))
      = -(h ^ 2 / 12) * (g' b - g' a) := by
    rw [← Finset.mul_sum, Finset.sum_range_sub (fun j => g' (x j)), hx0, hxN]
  have hsplit : (∫ t in a..b, g t) - trapezoidSum g a h N + h ^ 2 / 12 * (g' b - g' a)
      = ∑ j ∈ Finset.range N,
          ∫ t in (x j)..(x (j + 1)), (t - x j) ^ 2 * (t - x (j + 1)) ^ 2 / 24 * g₄ t := by
    have hadj : (∫ t in a..b, g t) - trapezoidSum g a h N
        = ∑ j ∈ Finset.range N, ((∫ t in (x j)..(x (j + 1)), g t)
          - h / 2 * (g (x j) + g (x (j + 1)))) := by
      rw [htrap, ← hx0, ← hxN, ← intervalIntegral.sum_integral_adjacent_intervals hint,
        ← Finset.sum_sub_distrib]
    rw [hadj, Finset.sum_congr rfl fun j hj => hpanel j (Finset.mem_range.mp hj),
      Finset.sum_add_distrib, htel]
    ring
  -- sum the panel bounds
  have hNh : (N : ℝ) * h = b - a := by rw [hh]; field_simp
  rw [hsplit]
  calc |∑ j ∈ Finset.range N,
        ∫ t in (x j)..(x (j + 1)), (t - x j) ^ 2 * (t - x (j + 1)) ^ 2 / 24 * g₄ t|
      ≤ ∑ j ∈ Finset.range N,
        |∫ t in (x j)..(x (j + 1)), (t - x j) ^ 2 * (t - x (j + 1)) ^ 2 / 24 * g₄ t| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ Finset.range N, M * h ^ 5 / 720 :=
        Finset.sum_le_sum fun j hj => hrem j (Finset.mem_range.mp hj)
    _ = (b - a) * h ^ 4 * M / 720 := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← hNh]
        ring

end EulerMaclaurin

/-! ### The composite Simpson error -/

section SimpsonError

variable {a b h : ℝ} {g g' g'' g₃ g₄ : ℝ → ℝ}

/-- If $p$ has the derivatives $p_1, p_2, p_3$ and $p_3' = 1$, then
$\int_u^v p \, g^{(4)} - \int_u^v g$ equals the difference of
$p g''' - p_1 g'' + p_2 g' - p_3 g$ between $v$ and $u$. -/
private theorem integral_quartic_kernel_sub {p p₁ p₂ p₃ : ℝ → ℝ} {u v : ℝ}
    (hp : ∀ x : ℝ, HasDerivAt p (p₁ x) x) (hp₁ : ∀ x : ℝ, HasDerivAt p₁ (p₂ x) x)
    (hp₂ : ∀ x : ℝ, HasDerivAt p₂ (p₃ x) x) (hp₃ : ∀ x : ℝ, HasDerivAt p₃ 1 x)
    (hg : ∀ x ∈ Set.uIcc u v, HasDerivAt g (g' x) x)
    (hg' : ∀ x ∈ Set.uIcc u v, HasDerivAt g' (g'' x) x)
    (hg'' : ∀ x ∈ Set.uIcc u v, HasDerivAt g'' (g₃ x) x)
    (hg₃ : ∀ x ∈ Set.uIcc u v, HasDerivAt g₃ (g₄ x) x)
    (hg₄ : IntervalIntegrable g₄ volume u v) :
    (∫ t in u..v, p t * g₄ t) - ∫ t in u..v, g t
      = (p v * g₃ v - p₁ v * g'' v + p₂ v * g' v - p₃ v * g v)
        - (p u * g₃ u - p₁ u * g'' u + p₂ u * g' u - p₃ u * g u) := by
  have hdp : Differentiable ℝ p := fun y => (hp y).differentiableAt
  have hcg : ContinuousOn g (Set.uIcc u v) := fun y hy =>
    (hg y hy).continuousAt.continuousWithinAt
  have hpg : IntervalIntegrable (fun t => p t * g₄ t) volume u v :=
    hg₄.continuousOn_mul hdp.continuous.continuousOn
  have hgi : IntervalIntegrable g volume u v := hcg.intervalIntegrable
  have hΦ : ∀ y ∈ Set.uIcc u v,
      HasDerivAt (fun t => p t * g₃ t - p₁ t * g'' t + p₂ t * g' t - p₃ t * g t)
        (p y * g₄ y - g y) y := by
    intro y hy
    have h1 := (hp y).mul (hg₃ y hy)
    have h2 := (hp₁ y).mul (hg'' y hy)
    have h3 := (hp₂ y).mul (hg' y hy)
    have h4 := (hp₃ y).mul (hg y hy)
    have h : HasDerivAt (fun t => p t * g₃ t - p₁ t * g'' t + p₂ t * g' t - p₃ t * g t)
        (p₁ y * g₃ y + p y * g₄ y - (p₂ y * g'' y + p₁ y * g₃ y)
          + (p₃ y * g' y + p₂ y * g'' y) - (1 * g y + p₃ y * g' y)) y :=
      ((h1.sub h2).add h3).sub h4
    convert h using 1
    ring
  rw [← intervalIntegral.integral_sub hpg hgi]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hΦ (hpg.sub hgi)

/-- **The Peano identity of Simpson's rule on one panel.** Let $g$ have derivatives
$g', g'', g''', g^{(4)}$ at every point between $\alpha$ and $\beta$, and let $g^{(4)}$ be
integrable there. Let $\mu = (\alpha + \beta)/2$. Then
$$\int_\alpha^\beta g - \frac{\beta - \alpha}{6} \bigl(g(\alpha) + 4 g(\mu) + g(\beta)\bigr) =
  \int_\alpha^\mu \frac{(t - \alpha)^3 (3t - \alpha - 2\beta)}{72} g^{(4)}(t) \, dt +
  \int_\mu^\beta \frac{(t - \beta)^3 (3t - \beta - 2\alpha)}{72} g^{(4)}(t) \, dt.$$

The kernel of Simpson's rule is piecewise: a quartic on the left half of the panel, and its
mirror image on the right half. Each half is a quartic with fourth derivative $1$, so one
application of the fundamental theorem of calculus handles each half. The boundary terms at the
midpoint cancel, because the two halves agree there to second order and have opposite third
derivatives. What remains is Simpson's weights $(1, 4, 1)/6$. -/
theorem sub_simpson_eq_integral_peanoKernel {α β : ℝ}
    (hg : ∀ x ∈ Set.uIcc α β, HasDerivAt g (g' x) x)
    (hg' : ∀ x ∈ Set.uIcc α β, HasDerivAt g' (g'' x) x)
    (hg'' : ∀ x ∈ Set.uIcc α β, HasDerivAt g'' (g₃ x) x)
    (hg₃ : ∀ x ∈ Set.uIcc α β, HasDerivAt g₃ (g₄ x) x)
    (hg₄ : IntervalIntegrable g₄ volume α β) :
    (∫ t in α..β, g t) - (β - α) / 6 * (g α + 4 * g ((α + β) / 2) + g β)
      = (∫ t in α..(α + β) / 2, (t - α) ^ 3 * (3 * t - α - 2 * β) / 72 * g₄ t)
        + ∫ t in (α + β) / 2..β, (t - β) ^ 3 * (3 * t - β - 2 * α) / 72 * g₄ t := by
  have hmem : (α + β) / 2 ∈ Set.uIcc α β := by
    rcases le_total α β with hle | hle
    · rw [Set.uIcc_of_le hle]; exact ⟨by linarith, by linarith⟩
    · rw [Set.uIcc_of_ge hle]; exact ⟨by linarith, by linarith⟩
  have hsubL : Set.uIcc α ((α + β) / 2) ⊆ Set.uIcc α β :=
    Set.uIcc_subset_uIcc Set.left_mem_uIcc hmem
  have hsubR : Set.uIcc ((α + β) / 2) β ⊆ Set.uIcc α β :=
    Set.uIcc_subset_uIcc hmem Set.right_mem_uIcc
  -- the four derivatives of the half kernel, in a form symmetric in the two endpoints
  have hd3 : ∀ γ δ y : ℝ, HasDerivAt (fun t : ℝ => (6 * t - 5 * γ - δ) / 6) 1 y := by
    intro γ δ y
    have h : HasDerivAt (fun t : ℝ => (6 * t - 5 * γ - δ) / 6) (6 * 1 / 6) y :=
      ((((hasDerivAt_id y).const_mul 6).sub_const (5 * γ)).sub_const δ).div_const 6
    convert h using 1
    norm_num
  have hd2 : ∀ γ δ y : ℝ, HasDerivAt (fun t : ℝ => (t - γ) * (3 * t - 2 * γ - δ) / 6)
      ((6 * y - 5 * γ - δ) / 6) y := by
    intro γ δ y
    have h : HasDerivAt (fun t : ℝ => (t - γ) * (3 * t - 2 * γ - δ) / 6)
        ((1 * (3 * y - 2 * γ - δ) + (y - γ) * (3 * 1)) / 6) y :=
      (((hasDerivAt_id y).sub_const γ).mul
        ((((hasDerivAt_id y).const_mul 3).sub_const (2 * γ)).sub_const δ)).div_const 6
    convert h using 1
    ring
  have hd1 : ∀ γ δ y : ℝ, HasDerivAt (fun t : ℝ => (t - γ) ^ 2 * (2 * t - γ - δ) / 12)
      ((y - γ) * (3 * y - 2 * γ - δ) / 6) y := by
    intro γ δ y
    have h : HasDerivAt (fun t : ℝ => (t - γ) ^ 2 * (2 * t - γ - δ) / 12)
        ((2 * (y - γ) ^ 1 * 1 * (2 * y - γ - δ) + (y - γ) ^ 2 * (2 * 1)) / 12) y :=
      ((((hasDerivAt_id y).sub_const γ).pow 2).mul
        ((((hasDerivAt_id y).const_mul 2).sub_const γ).sub_const δ)).div_const 12
    convert h using 1
    ring
  have hd0 : ∀ γ δ y : ℝ, HasDerivAt (fun t : ℝ => (t - γ) ^ 3 * (3 * t - γ - 2 * δ) / 72)
      ((y - γ) ^ 2 * (2 * y - γ - δ) / 12) y := by
    intro γ δ y
    have h : HasDerivAt (fun t : ℝ => (t - γ) ^ 3 * (3 * t - γ - 2 * δ) / 72)
        ((3 * (y - γ) ^ 2 * 1 * (3 * y - γ - 2 * δ) + (y - γ) ^ 3 * (3 * 1)) / 72) y :=
      ((((hasDerivAt_id y).sub_const γ).pow 3).mul
        ((((hasDerivAt_id y).const_mul 3).sub_const γ).sub_const (2 * δ))).div_const 72
    convert h using 1
    ring
  have hL := integral_quartic_kernel_sub (u := α) (v := (α + β) / 2)
    (g := g) (g' := g') (g'' := g'') (g₃ := g₃) (g₄ := g₄)
    (p := fun t : ℝ => (t - α) ^ 3 * (3 * t - α - 2 * β) / 72)
    (p₁ := fun t : ℝ => (t - α) ^ 2 * (2 * t - α - β) / 12)
    (p₂ := fun t : ℝ => (t - α) * (3 * t - 2 * α - β) / 6)
    (p₃ := fun t : ℝ => (6 * t - 5 * α - β) / 6)
    (hd0 α β) (hd1 α β) (hd2 α β) (hd3 α β)
    (fun y hy => hg y (hsubL hy)) (fun y hy => hg' y (hsubL hy))
    (fun y hy => hg'' y (hsubL hy)) (fun y hy => hg₃ y (hsubL hy)) (hg₄.mono_set hsubL)
  have hR := integral_quartic_kernel_sub (u := (α + β) / 2) (v := β)
    (g := g) (g' := g') (g'' := g'') (g₃ := g₃) (g₄ := g₄)
    (p := fun t : ℝ => (t - β) ^ 3 * (3 * t - β - 2 * α) / 72)
    (p₁ := fun t : ℝ => (t - β) ^ 2 * (2 * t - β - α) / 12)
    (p₂ := fun t : ℝ => (t - β) * (3 * t - 2 * β - α) / 6)
    (p₃ := fun t : ℝ => (6 * t - 5 * β - α) / 6)
    (hd0 β α) (hd1 β α) (hd2 β α) (hd3 β α)
    (fun y hy => hg y (hsubR hy)) (fun y hy => hg' y (hsubR hy))
    (fun y hy => hg'' y (hsubR hy)) (fun y hy => hg₃ y (hsubR hy)) (hg₄.mono_set hsubR)
  have hgL : IntervalIntegrable g volume α ((α + β) / 2) :=
    ContinuousOn.intervalIntegrable fun y hy =>
      (hg y (hsubL hy)).continuousAt.continuousWithinAt
  have hgR : IntervalIntegrable g volume ((α + β) / 2) β :=
    ContinuousOn.intervalIntegrable fun y hy =>
      (hg y (hsubR hy)).continuousAt.continuousWithinAt
  have hadd : (∫ t in α..(α + β) / 2, g t) + (∫ t in (α + β) / 2..β, g t) = ∫ t in α..β, g t :=
    intervalIntegral.integral_add_adjacent_intervals hgL hgR
  linarith [hL, hR, hadd]

/-- The left half of the Peano kernel of Simpson's rule has the integral
$$\int_\alpha^{(\alpha + \beta)/2} \frac{(t - \alpha)^3 (3t - \alpha - 2\beta)}{72} \, dt =
  -\frac{(\beta - \alpha)^5}{5760}.$$
-/
theorem integral_simpsonKernel_left {α β : ℝ} :
    (∫ t in α..(α + β) / 2, (t - α) ^ 3 * (3 * t - α - 2 * β) / 72) = -(β - α) ^ 5 / 5760 := by
  have hF : ∀ y ∈ Set.uIcc α ((α + β) / 2),
      HasDerivAt (fun t : ℝ => (t - α) ^ 5 / 120 - (β - α) * (t - α) ^ 4 / 144)
        ((y - α) ^ 3 * (3 * y - α - 2 * β) / 72) y := by
    intro y _
    have h : HasDerivAt (fun t : ℝ => (t - α) ^ 5 / 120 - (β - α) * (t - α) ^ 4 / 144)
        (5 * (y - α) ^ 4 * 1 / 120 - (β - α) * (4 * (y - α) ^ 3 * 1) / 144) y :=
      ((((hasDerivAt_id y).sub_const α).pow 5).div_const 120).sub
        (((((hasDerivAt_id y).sub_const α).pow 4).const_mul (β - α)).div_const 144)
    convert h using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  ring

/-- The right half of the Peano kernel of Simpson's rule has the integral
$$\int_{(\alpha + \beta)/2}^\beta \frac{(t - \beta)^3 (3t - \beta - 2\alpha)}{72} \, dt =
  -\frac{(\beta - \alpha)^5}{5760}.$$
So the whole kernel has the integral $-(\beta - \alpha)^5/2880$. -/
theorem integral_simpsonKernel_right {α β : ℝ} :
    (∫ t in (α + β) / 2..β, (t - β) ^ 3 * (3 * t - β - 2 * α) / 72) = -(β - α) ^ 5 / 5760 := by
  rw [intervalIntegral.integral_symm, add_comm α β, integral_simpsonKernel_left]
  ring

/-- If $u \le v$, $k \le 0$ on $[u, v]$ and $c \le f$ on $[u, v]$, with $k$ and $f$ continuous, then
$\int_u^v k f \le c \int_u^v k$. -/
private theorem integral_nonpos_kernel_mul_le {f k : ℝ → ℝ} {u v c : ℝ} (huv : u ≤ v)
    (hk : ContinuousOn k (Set.Icc u v)) (hf : ContinuousOn f (Set.Icc u v))
    (hknp : ∀ t ∈ Set.Icc u v, k t ≤ 0) (hc : ∀ t ∈ Set.Icc u v, c ≤ f t) :
    (∫ t in u..v, k t * f t) ≤ c * ∫ t in u..v, k t := by
  have huIcc : Set.uIcc u v = Set.Icc u v := Set.uIcc_of_le huv
  have h1 : IntervalIntegrable (fun t => k t * f t) volume u v :=
    ContinuousOn.intervalIntegrable (by rw [huIcc]; exact hk.mul hf)
  have h2 : IntervalIntegrable (fun t => k t * c) volume u v :=
    ContinuousOn.intervalIntegrable (by rw [huIcc]; exact hk.mul continuousOn_const)
  have h := intervalIntegral.integral_mono_on huv h1 h2 fun t ht =>
    mul_le_mul_of_nonpos_left (hc t ht) (hknp t ht)
  rw [intervalIntegral.integral_mul_const] at h
  linarith

/-- If $u \le v$, $k \le 0$ on $[u, v]$ and $f \le c$ on $[u, v]$, with $k$ and $f$ continuous, then
$c \int_u^v k \le \int_u^v k f$. -/
private theorem le_integral_nonpos_kernel_mul {f k : ℝ → ℝ} {u v c : ℝ} (huv : u ≤ v)
    (hk : ContinuousOn k (Set.Icc u v)) (hf : ContinuousOn f (Set.Icc u v))
    (hknp : ∀ t ∈ Set.Icc u v, k t ≤ 0) (hc : ∀ t ∈ Set.Icc u v, f t ≤ c) :
    (c * ∫ t in u..v, k t) ≤ ∫ t in u..v, k t * f t := by
  have huIcc : Set.uIcc u v = Set.Icc u v := Set.uIcc_of_le huv
  have h1 : IntervalIntegrable (fun t => k t * f t) volume u v :=
    ContinuousOn.intervalIntegrable (by rw [huIcc]; exact hk.mul hf)
  have h2 : IntervalIntegrable (fun t => k t * c) volume u v :=
    ContinuousOn.intervalIntegrable (by rw [huIcc]; exact hk.mul continuousOn_const)
  have h := intervalIntegral.integral_mono_on huv h2 h1 fun t ht =>
    mul_le_mul_of_nonpos_left (hc t ht) (hknp t ht)
  rw [intervalIntegral.integral_mul_const] at h
  linarith

/-- **The error of Simpson's rule on one panel, between two bounds.** Let $\alpha \le \beta$. Let
$g$ have derivatives $g', g'', g''', g^{(4)}$ at every point of $[\alpha, \beta]$, with
$g^{(4)}$ continuous and $c \le g^{(4)} \le M$ on $[\alpha, \beta]$. Then
$$M \cdot \Bigl(-\frac{(\beta - \alpha)^5}{2880}\Bigr) \le \int_\alpha^\beta g - \frac{\beta -
  \alpha}{6} \Bigl(g(\alpha) + 4 g\bigl(\tfrac{\alpha + \beta}{2}\bigr) + g(\beta)\Bigr) \le c
  \cdot \Bigl(-\frac{(\beta - \alpha)^5}{2880}\Bigr).$$

The Peano kernel of Simpson's rule is nonpositive on both halves of the panel. This lets the
intermediate value theorem collect the panels of the composite rule into one value of $g^{(4)}$. -/
theorem sub_simpson_mem_Icc {α β c M : ℝ} (hαβ : α ≤ β)
    (hg : ∀ x ∈ Set.Icc α β, HasDerivAt g (g' x) x)
    (hg' : ∀ x ∈ Set.Icc α β, HasDerivAt g' (g'' x) x)
    (hg'' : ∀ x ∈ Set.Icc α β, HasDerivAt g'' (g₃ x) x)
    (hg₃ : ∀ x ∈ Set.Icc α β, HasDerivAt g₃ (g₄ x) x) (hc₄ : ContinuousOn g₄ (Set.Icc α β))
    (hlo : ∀ t ∈ Set.Icc α β, c ≤ g₄ t) (hhi : ∀ t ∈ Set.Icc α β, g₄ t ≤ M) :
    (∫ t in α..β, g t) - (β - α) / 6 * (g α + 4 * g ((α + β) / 2) + g β)
      ∈ Set.Icc (M * (-(β - α) ^ 5 / 2880)) (c * (-(β - α) ^ 5 / 2880)) := by
  have huIcc : Set.uIcc α β = Set.Icc α β := Set.uIcc_of_le hαβ
  have hαm : α ≤ (α + β) / 2 := by linarith
  have hmβ : (α + β) / 2 ≤ β := by linarith
  have hsubL : Set.Icc α ((α + β) / 2) ⊆ Set.Icc α β := Set.Icc_subset_Icc le_rfl hmβ
  have hsubR : Set.Icc ((α + β) / 2) β ⊆ Set.Icc α β := Set.Icc_subset_Icc hαm le_rfl
  have hkey := sub_simpson_eq_integral_peanoKernel (g := g) (g' := g') (g'' := g'') (g₃ := g₃)
    (g₄ := g₄) (by rw [huIcc]; exact hg) (by rw [huIcc]; exact hg')
    (by rw [huIcc]; exact hg'') (by rw [huIcc]; exact hg₃)
    (ContinuousOn.intervalIntegrable_of_Icc hαβ hc₄)
  -- the two halves of the kernel are nonpositive
  have hkL : ∀ t ∈ Set.Icc α ((α + β) / 2), (t - α) ^ 3 * (3 * t - α - 2 * β) / 72 ≤ 0 := by
    intro t ht
    have h1 : (0 : ℝ) ≤ (t - α) ^ 3 := pow_nonneg (by linarith [ht.1]) 3
    have h2 : 3 * t - α - 2 * β ≤ 0 := by linarith [ht.2]
    have := mul_nonpos_of_nonneg_of_nonpos h1 h2
    linarith
  have hkR : ∀ t ∈ Set.Icc ((α + β) / 2) β, (t - β) ^ 3 * (3 * t - β - 2 * α) / 72 ≤ 0 := by
    intro t ht
    have h0 : t - β ≤ 0 := by linarith [ht.2]
    have h1 : (t - β) ^ 3 ≤ 0 := by
      have hcube : (t - β) ^ 3 = (t - β) * (t - β) ^ 2 := by ring
      rw [hcube]
      exact mul_nonpos_of_nonpos_of_nonneg h0 (sq_nonneg _)
    have h2 : (0 : ℝ) ≤ 3 * t - β - 2 * α := by linarith [ht.1]
    have := mul_nonpos_of_nonpos_of_nonneg h1 h2
    linarith
  have hcL : ContinuousOn (fun t : ℝ => (t - α) ^ 3 * (3 * t - α - 2 * β) / 72)
      (Set.Icc α ((α + β) / 2)) :=
    (by fun_prop : Continuous fun t : ℝ => (t - α) ^ 3 * (3 * t - α - 2 * β) / 72).continuousOn
  have hcR : ContinuousOn (fun t : ℝ => (t - β) ^ 3 * (3 * t - β - 2 * α) / 72)
      (Set.Icc ((α + β) / 2) β) :=
    (by fun_prop : Continuous fun t : ℝ => (t - β) ^ 3 * (3 * t - β - 2 * α) / 72).continuousOn
  have hupL := integral_nonpos_kernel_mul_le hαm hcL (hc₄.mono hsubL) hkL
    fun t ht => hlo t (hsubL ht)
  have hupR := integral_nonpos_kernel_mul_le hmβ hcR (hc₄.mono hsubR) hkR
    fun t ht => hlo t (hsubR ht)
  have hloL := le_integral_nonpos_kernel_mul hαm hcL (hc₄.mono hsubL) hkL
    fun t ht => hhi t (hsubL ht)
  have hloR := le_integral_nonpos_kernel_mul hmβ hcR (hc₄.mono hsubR) hkR
    fun t ht => hhi t (hsubR ht)
  rw [integral_simpsonKernel_left] at hupL hloL
  rw [integral_simpsonKernel_right] at hupR hloR
  rw [Set.mem_Icc, hkey]
  constructor <;> linarith

/-- **The error of the composite Simpson rule in mean value form.** Let $a < b$, let $N \ge 1$ and
$h = (b - a)/N$. Let $g$ have derivatives $g', g'', g''', g^{(4)}$ at every point of $[a, b]$,
with $g^{(4)}$ continuous on $[a, b]$. Then for some $\xi \in [a, b]$,
$$\int_a^b g(t) \, dt - S_N = -\frac{h^4 (b - a)}{2880} g^{(4)}(\xi),$$
where $S_N$ is the composite Simpson sum on the mesh $x_j = a + jh$. This is in §9.4 of
[kress1998numerical].

A smooth integrand gives this order, beyond the convergence of `Quadrature.tendsto_simpsonSum`.
The error on each panel is bounded by `Quadrature.sub_simpson_mem_Icc`. It lies between
$-h^5 M/2880$ and $-h^5 m/2880$, where $m$ and $M$ are the extreme values of $g^{(4)}$. The
intermediate value theorem collects the $N$ panels into one value of $g^{(4)}$. -/
theorem sub_composite_simpson_eq (hab : a < b) {N : ℕ} (hN : 0 < N) (hh : h = (b - a) / N)
    (hg : ∀ x ∈ Set.Icc a b, HasDerivAt g (g' x) x)
    (hg' : ∀ x ∈ Set.Icc a b, HasDerivAt g' (g'' x) x)
    (hg'' : ∀ x ∈ Set.Icc a b, HasDerivAt g'' (g₃ x) x)
    (hg₃ : ∀ x ∈ Set.Icc a b, HasDerivAt g₃ (g₄ x) x) (hc₄ : ContinuousOn g₄ (Set.Icc a b)) :
    ∃ ξ ∈ Set.Icc a b,
      (∫ t in a..b, g t) - simpsonSum g a h N = -(h ^ 4 * (b - a) / 2880) * g₄ ξ := by
  have hhpos : 0 < h := by rw [hh]; positivity
  set x : ℕ → ℝ := fun j => a + j * h with hxdef
  have hx0 : x 0 = a := by simp [hxdef]
  have hxN : x N = b := by
    have hc : (N : ℝ) * ((b - a) / N) = b - a := by field_simp
    simp only [hxdef, hh, hc]
    ring
  have hxstep : ∀ j : ℕ, x (j + 1) - x j = h := by
    intro j; rw [hxdef]; push_cast; ring
  have hxmono : ∀ j : ℕ, x j ≤ x (j + 1) := fun j => by linarith [hxstep j, hhpos]
  have hxmem : ∀ j ≤ N, x j ∈ Set.Icc a b := fun j hj =>
    ⟨hx0 ▸ monotone_nat_of_le_succ hxmono (Nat.zero_le j), hxN ▸ monotone_nat_of_le_succ hxmono hj⟩
  have hxsub : ∀ j < N, Set.Icc (x j) (x (j + 1)) ⊆ Set.Icc a b := fun j hj =>
    Set.Icc_subset_Icc (hxmem j hj.le).1 (hxmem (j + 1) hj).2
  -- the extreme values of the fourth derivative
  obtain ⟨u, hu, hmin⟩ := (isCompact_Icc (a := a) (b := b)).exists_isMinOn
    ⟨a, Set.left_mem_Icc.2 hab.le⟩ hc₄
  obtain ⟨v, hv, hmax⟩ := (isCompact_Icc (a := a) (b := b)).exists_isMaxOn
    ⟨a, Set.left_mem_Icc.2 hab.le⟩ hc₄
  -- the two sided bound on one panel
  have hbound : ∀ j < N,
      g₄ v * (-h ^ 5 / 2880) ≤ (∫ t in (x j)..(x (j + 1)), g t)
          - h / 6 * (g (x j) + 4 * g (x j + h / 2) + g (x (j + 1)))
      ∧ (∫ t in (x j)..(x (j + 1)), g t)
          - h / 6 * (g (x j) + 4 * g (x j + h / 2) + g (x (j + 1)))
        ≤ g₄ u * (-h ^ 5 / 2880) := by
    intro j hj
    have hsub := hxsub j hj
    have hmid : (x j + x (j + 1)) / 2 = x j + h / 2 := by linarith [hxstep j]
    have hlen : x (j + 1) - x j = h := hxstep j
    have hmem := sub_simpson_mem_Icc (g := g) (g' := g') (g'' := g'') (g₃ := g₃) (g₄ := g₄)
      (c := g₄ u) (M := g₄ v) (hxmono j) (fun y hy => hg y (hsub hy))
      (fun y hy => hg' y (hsub hy)) (fun y hy => hg'' y (hsub hy))
      (fun y hy => hg₃ y (hsub hy)) (hc₄.mono hsub) (fun t ht => hmin (hsub ht))
      (fun t ht => hmax (hsub ht))
    rw [Set.mem_Icc, hmid, hlen] at hmem
    exact ⟨hmem.1, hmem.2⟩
  -- the error as a sum of panel errors
  have hint : ∀ j < N, IntervalIntegrable g volume (x j) (x (j + 1)) := by
    intro j hj
    refine ContinuousOn.intervalIntegrable fun y hy => ?_
    exact (hg y (hxsub j hj (by rwa [Set.uIcc_of_le (hxmono j)] at hy))).continuousAt
      |>.continuousWithinAt
  have hsimp : simpsonSum g a h N
      = ∑ j ∈ Finset.range N, h / 6 * (g (x j) + 4 * g (x j + h / 2) + g (x (j + 1))) := by
    rw [simpsonSum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hxdef]
    push_cast
    ring
  have hsplit : (∫ t in a..b, g t) - simpsonSum g a h N
      = ∑ j ∈ Finset.range N, ((∫ t in (x j)..(x (j + 1)), g t)
          - h / 6 * (g (x j) + 4 * g (x j + h / 2) + g (x (j + 1)))) := by
    rw [hsimp, ← hx0, ← hxN, ← intervalIntegral.sum_integral_adjacent_intervals hint,
      ← Finset.sum_sub_distrib]
  -- sum the panel bounds and apply the intermediate value theorem
  have hNh : (N : ℝ) * h = b - a := by rw [hh]; field_simp
  obtain ⟨ξ, hξ, hE⟩ := exists_sum_eq_mul_of_forall_mem hc₄ hu hv
    (by have := pow_pos hhpos 5; linarith) hN hbound
  refine ⟨ξ, hξ, ?_⟩
  rw [hsplit, hE, ← hNh]
  ring

/-- **The error bound of Simpson's rule on one panel.** Let $\alpha \le \beta$. Let $g$ have
derivatives $g', g'', g''', g^{(4)}$ at every point of $[\alpha, \beta]$, with $g^{(4)}$
continuous and $|g^{(4)}| \le M$ on $[\alpha, \beta]$. Then
$$\Bigl| \int_\alpha^\beta g - \frac{\beta - \alpha}{6} \Bigl(g(\alpha) + 4
  g\bigl(\tfrac{\alpha + \beta}{2}\bigr) + g(\beta)\Bigr) \Bigr| \le \frac{M (\beta -
  \alpha)^5}{2880}.$$

This is `Quadrature.sub_simpson_mem_Icc` with the bounds $\pm M$. The constant $1/2880$ comes
from the constant sign of the Peano kernel. An estimate by the absolute value of the kernel
would give a larger constant. -/
theorem abs_sub_simpson_le {α β M : ℝ} (hαβ : α ≤ β)
    (hg : ∀ x ∈ Set.Icc α β, HasDerivAt g (g' x) x)
    (hg' : ∀ x ∈ Set.Icc α β, HasDerivAt g' (g'' x) x)
    (hg'' : ∀ x ∈ Set.Icc α β, HasDerivAt g'' (g₃ x) x)
    (hg₃ : ∀ x ∈ Set.Icc α β, HasDerivAt g₃ (g₄ x) x) (hc₄ : ContinuousOn g₄ (Set.Icc α β))
    (hM : ∀ t ∈ Set.Icc α β, |g₄ t| ≤ M) :
    |(∫ t in α..β, g t) - (β - α) / 6 * (g α + 4 * g ((α + β) / 2) + g β)|
      ≤ M * (β - α) ^ 5 / 2880 := by
  have hmem := sub_simpson_mem_Icc (c := -M) (M := M) hαβ hg hg' hg'' hg₃ hc₄
    (fun t ht => neg_le_of_abs_le (hM t ht)) (fun t ht => le_of_abs_le (hM t ht))
  rw [Set.mem_Icc] at hmem
  rw [abs_le]
  constructor <;> nlinarith [hmem.1, hmem.2]

/-- **Simpson's rule is exact for polynomials of degree at most $3$.** Let $\alpha \le \beta$, and
let $p$ be a real polynomial of degree at most $3$. Then
$$\int_\alpha^\beta p(t) \, dt = \frac{\beta - \alpha}{6} \Bigl(p(\alpha) + 4
  p\bigl(\tfrac{\alpha + \beta}{2}\bigr) + p(\beta)\Bigr).$$

The fourth derivative of $p$ is zero, so `Quadrature.sub_simpson_mem_Icc` bounds the error
between two zeros. The result shows that the integral of a piecewise quadratic interpolant over
one of its panels equals Simpson's rule for the interpolated function on that panel. This is the
reason for the extra power of $h$ in the iterated piecewise quadratic collocation method. -/
theorem integral_eq_simpson_of_natDegree_le {α β : ℝ} (hαβ : α ≤ β) {p : Polynomial ℝ}
    (hp : p.natDegree ≤ 3) :
    (∫ t in α..β, p.eval t)
      = (β - α) / 6 * (p.eval α + 4 * p.eval ((α + β) / 2) + p.eval β) := by
  have hp₄ : Polynomial.derivative (Polynomial.derivative
      (Polynomial.derivative (Polynomial.derivative p))) = 0 := by
    have h4 : (Polynomial.derivative^[4] p) = 0 :=
      Polynomial.iterate_derivative_eq_zero (by omega)
    simpa [Function.iterate_succ_apply'] using h4
  have hmem := sub_simpson_mem_Icc (g := fun t => p.eval t)
    (g' := fun t => (Polynomial.derivative p).eval t)
    (g'' := fun t => (Polynomial.derivative (Polynomial.derivative p)).eval t)
    (g₃ := fun t => (Polynomial.derivative (Polynomial.derivative
      (Polynomial.derivative p))).eval t)
    (g₄ := fun _ => (0 : ℝ)) (c := 0) (M := 0) hαβ
    (fun y _ => p.hasDerivAt y)
    (fun y _ => (Polynomial.derivative p).hasDerivAt y)
    (fun y _ => (Polynomial.derivative (Polynomial.derivative p)).hasDerivAt y)
    (fun y _ => by
      have hd := (Polynomial.derivative (Polynomial.derivative
        (Polynomial.derivative p))).hasDerivAt y
      rwa [hp₄, Polynomial.eval_zero] at hd)
    continuousOn_const (fun _ _ => le_rfl) (fun _ _ => le_rfl)
  rw [Set.mem_Icc] at hmem
  linarith

/-- **A weighted integral of a quadratic interpolation error on one panel.** Let $\alpha \le \beta$.
Let $g$ have derivatives $g', g'', g''', g^{(4)}$ at every point of $[\alpha, \beta]$, with
$g^{(4)}$ continuous and $|g^{(4)}| \le M$ on $[\alpha, \beta]$. Let $q$ be a real polynomial of
degree at most $3$ that agrees with $g$ at $\alpha$, $(\alpha + \beta)/2$ and $\beta$, for
example the quadratic interpolant at these nodes. Let $\kappa$ be continuous on
$[\alpha, \beta]$ with $|\kappa(\alpha)| \le K$, and suppose that
$|\kappa(y) - \kappa(\alpha)| \le L$ and $|g(y) - q(y)| \le E$ for all $y \in [\alpha, \beta]$.
Then
$$\Bigl| \int_\alpha^\beta \kappa(y) \bigl(g(y) - q(y)\bigr) \, dy \Bigr| \le K \frac{M (\beta -
  \alpha)^5}{2880} + L E (\beta - \alpha).$$

The proof writes $\kappa = \kappa(\alpha) + (\kappa - \kappa(\alpha))$. The integral of $q$ over
the panel is Simpson's rule for $g$ (`Quadrature.integral_eq_simpson_of_natDegree_le`), so the
first part is $\kappa(\alpha)$ times the error of Simpson's rule
(`Quadrature.abs_sub_simpson_le`). If $\kappa$ is Lipschitz with constant $\Lambda$, then
$L = \Lambda (\beta - \alpha)$. With an interpolation error $E = O((\beta - \alpha)^3)$, both
parts are then $O((\beta - \alpha)^5)$. This is the gain of one power of the mesh in iterated
piecewise quadratic collocation, (12.3.31) of [han2009theoretical]. -/
theorem abs_integral_mul_sub_eval_le {α β M K L E : ℝ} (hαβ : α ≤ β)
    (hg : ∀ x ∈ Set.Icc α β, HasDerivAt g (g' x) x)
    (hg' : ∀ x ∈ Set.Icc α β, HasDerivAt g' (g'' x) x)
    (hg'' : ∀ x ∈ Set.Icc α β, HasDerivAt g'' (g₃ x) x)
    (hg₃ : ∀ x ∈ Set.Icc α β, HasDerivAt g₃ (g₄ x) x) (hc₄ : ContinuousOn g₄ (Set.Icc α β))
    (hM : ∀ t ∈ Set.Icc α β, |g₄ t| ≤ M) {q : Polynomial ℝ} (hq : q.natDegree ≤ 3)
    (hqα : q.eval α = g α) (hqm : q.eval ((α + β) / 2) = g ((α + β) / 2))
    (hqβ : q.eval β = g β) {κ : ℝ → ℝ} (hκ : ContinuousOn κ (Set.Icc α β)) (hK : |κ α| ≤ K)
    (hL : ∀ y ∈ Set.Icc α β, |κ y - κ α| ≤ L) (hE : ∀ y ∈ Set.Icc α β, |g y - q.eval y| ≤ E) :
    |∫ y in α..β, κ y * (g y - q.eval y)| ≤ K * (M * (β - α) ^ 5 / 2880) + L * E * (β - α) := by
  have hgc : ContinuousOn g (Set.Icc α β) := fun x hx =>
    (hg x hx).continuousAt.continuousWithinAt
  have hεc : ContinuousOn (fun y => g y - q.eval y) (Set.Icc α β) :=
    hgc.sub q.continuous.continuousOn
  have hu : Set.uIcc α β = Set.Icc α β := Set.uIcc_of_le hαβ
  have hint : ∀ {f : ℝ → ℝ}, ContinuousOn f (Set.Icc α β) →
      IntervalIntegrable f MeasureTheory.volume α β := fun hf =>
    ContinuousOn.intervalIntegrable (by rwa [hu])
  -- the Simpson part
  have hsimp : |∫ y in α..β, (g y - q.eval y)| ≤ M * (β - α) ^ 5 / 2880 := by
    rw [intervalIntegral.integral_sub (hint hgc) (hint q.continuous.continuousOn),
      integral_eq_simpson_of_natDegree_le hαβ hq, hqα, hqm, hqβ]
    exact abs_sub_simpson_le hαβ hg hg' hg'' hg₃ hc₄ hM
  -- the oscillation part
  have hosc : |∫ y in α..β, (κ y - κ α) * (g y - q.eval y)| ≤ L * E * (β - α) := by
    have hbnd : ∀ y ∈ Set.uIoc α β, ‖(κ y - κ α) * (g y - q.eval y)‖ ≤ L * E := by
      intro y hy
      rw [Set.uIoc_of_le hαβ] at hy
      have hy' : y ∈ Set.Icc α β := ⟨hy.1.le, hy.2⟩
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hL y hy') (hE y hy') (abs_nonneg _)
        ((abs_nonneg _).trans (hL y hy'))
    have h := intervalIntegral.norm_integral_le_of_norm_le_const hbnd
    rwa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hαβ)] at h
  have hsplit : (∫ y in α..β, κ y * (g y - q.eval y))
      = κ α * (∫ y in α..β, (g y - q.eval y))
        + ∫ y in α..β, (κ y - κ α) * (g y - q.eval y) := by
    have hcongr : (∫ y in α..β, κ y * (g y - q.eval y))
        = ∫ y in α..β, (κ α * (g y - q.eval y) + (κ y - κ α) * (g y - q.eval y)) :=
      intervalIntegral.integral_congr fun y _ => by ring
    rw [hcongr, intervalIntegral.integral_add
      (hint (f := fun y => κ α * (g y - q.eval y)) (continuousOn_const.mul hεc))
      (hint (f := fun y => (κ y - κ α) * (g y - q.eval y))
        ((hκ.sub continuousOn_const).mul hεc)), intervalIntegral.integral_const_mul]
  rw [hsplit]
  refine (abs_add_le _ _).trans (add_le_add ?_ hosc)
  rw [abs_mul]
  exact mul_le_mul hK hsimp (abs_nonneg _) ((abs_nonneg _).trans hK)

end SimpsonError

section SimpsonVector

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **The composite Simpson bound for an integrand with values in a Banach space.** Let $E$ be a
real Banach space, let $a < b$, let $N \ge 1$ and $h = (b - a)/N$. Let
$g \colon \mathbb{R} \to E$ have derivatives $g', g'', g''', g^{(4)}$ at every point of
$[a, b]$, with $g^{(4)}$ continuous and $\|g^{(4)}\| \le M$ on $[a, b]$. Then, with
$x_j = a + jh$,
$$\Bigl\| \int_a^b g - \sum_{j < N} \frac{h}{6} \Bigl(g(x_j) + 4 g\bigl(x_j +
  \tfrac{h}{2}\bigr) + g(x_{j+1})\Bigr) \Bigr\| \le \frac{M h^4 (b - a)}{2880}.$$
The constant is the constant of the scalar bound, with no factor that depends on $E$.

Each continuous linear functional $\varphi$ turns the error into the scalar error of
$\varphi \circ g$, which `Quadrature.sub_composite_simpson_eq` bounds by
$\|\varphi\| M h^4 (b - a)/2880$. The Hahn–Banach theorem (`NormedSpace.norm_le_dual_bound`)
gives the bound on the norm. The matrix Simpson bound (9.2.7) of [golub2013matrix] is the case
where $E$ is the space of complex $n \times n$ matrices with the spectral norm; there the panel
width is $h/2$. The entrywise argument of that source loses a factor $n$. -/
theorem norm_sub_simpsonSum_le {a b h M : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N)
    (hh : h = (b - a) / N) {g g' g'' g₃ g₄ : ℝ → E}
    (hg : ∀ x ∈ Set.Icc a b, HasDerivAt g (g' x) x)
    (hg' : ∀ x ∈ Set.Icc a b, HasDerivAt g' (g'' x) x)
    (hg'' : ∀ x ∈ Set.Icc a b, HasDerivAt g'' (g₃ x) x)
    (hg₃ : ∀ x ∈ Set.Icc a b, HasDerivAt g₃ (g₄ x) x) (hc₄ : ContinuousOn g₄ (Set.Icc a b))
    (hM : ∀ t ∈ Set.Icc a b, ‖g₄ t‖ ≤ M) :
    ‖(∫ t in a..b, g t) - ∑ j ∈ Finset.range N, (h / 6) • (g (a + j * h) +
      (4 : ℝ) • g (a + j * h + h / 2) + g (a + (j + 1) * h))‖ ≤ M * h ^ 4 * (b - a) / 2880 := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM a ⟨le_rfl, hab.le⟩)
  have hhpos : 0 < h := by
    rw [hh]; exact div_pos (by linarith) (Nat.cast_pos.mpr hN)
  have hgint : IntervalIntegrable g volume a b := by
    refine ContinuousOn.intervalIntegrable fun y hy => ?_
    rw [Set.uIcc_of_le hab.le] at hy
    exact (hg y hy).continuousAt.continuousWithinAt
  refine NormedSpace.norm_le_dual_bound ℝ _ (by positivity) fun φ => ?_
  have hd : ∀ u u' : ℝ → E, (∀ x ∈ Set.Icc a b, HasDerivAt u (u' x) x) →
      ∀ x ∈ Set.Icc a b, HasDerivAt (fun t => φ (u t)) (φ (u' x)) x :=
    fun u u' hu x hx => φ.hasFDerivAt.comp_hasDerivAt x (hu x hx)
  obtain ⟨ξ, hξ, heq⟩ := sub_composite_simpson_eq hab hN hh (hd _ _ hg) (hd _ _ hg')
    (hd _ _ hg'') (hd _ _ hg₃) (φ.continuous.comp_continuousOn hc₄)
  have hφ : φ ((∫ t in a..b, g t) - ∑ j ∈ Finset.range N, (h / 6) • (g (a + j * h) +
      (4 : ℝ) • g (a + j * h + h / 2) + g (a + (j + 1) * h)))
      = (∫ t in a..b, φ (g t)) - simpsonSum (fun t => φ (g t)) a h N := by
    rw [map_sub, φ.intervalIntegral_comp_comm hgint, map_sum, simpsonSum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [map_add, map_smul, smul_eq_mul]
  rw [hφ, heq, Real.norm_eq_abs, abs_mul, abs_neg,
    abs_of_pos (by positivity : 0 < h ^ 4 * (b - a) / 2880)]
  have hφg : |φ (g₄ ξ)| ≤ ‖φ‖ * M := by
    rw [← Real.norm_eq_abs]
    exact (φ.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hM ξ hξ) (norm_nonneg _))
  calc h ^ 4 * (b - a) / 2880 * |φ (g₄ ξ)| ≤ h ^ 4 * (b - a) / 2880 * (‖φ‖ * M) :=
        mul_le_mul_of_nonneg_left hφg (by positivity)
    _ = M * h ^ 4 * (b - a) / 2880 * ‖φ‖ := by ring

end SimpsonVector

section Circle

variable {T : ℝ} [hT : Fact (0 < T)]

/-- **The periodic trapezoidal rule** on the circle $\mathbb{R}/T\mathbb{Z}$: the rule with the $n$
equally spaced nodes $jT/n$, $j = 0, \dots, n - 1$, and the equal weights $T/n$.

For a periodic integrand, the composite trapezoidal rule and the composite rectangle rule are
the same rule, because the two endpoints of the parameter interval are the same node of the
circle. This is why the periodic trapezoidal rule has no half weights. -/
noncomputable def circleTrapezoid (T : ℝ) (n : ℕ) : C(AddCircle T, ℝ) →L[ℝ] ℝ :=
  functional (fun _ : Fin n => T / n) fun j : Fin n => (((j : ℕ) * (T / n) : ℝ) : AddCircle T)

omit hT in
/-- The periodic trapezoidal rule takes the value $h \sum_{j < n} v(jh)$ at $v$, with $h = T/n$. -/
theorem circleTrapezoid_apply (n : ℕ) (v : C(AddCircle T, ℝ)) :
    circleTrapezoid T n v
      = ∑ j ∈ Finset.range n, T / n * v (((j * (T / n) : ℝ) : AddCircle T)) := by
  rw [circleTrapezoid, functional_apply]
  exact Fin.sum_univ_eq_sum_range (fun j => T / n * v (((j * (T / n) : ℝ) : AddCircle T))) n

/-- Let $T > 0$. The sum of the absolute values of the weights of the periodic trapezoidal rule is
at most $T$, uniformly in $n$: $\sum_{j < n} |T/n| \le T$.

This is the hypothesis (12.4.3) of the Nyström theory in [han2009theoretical]. -/
theorem sum_abs_circleTrapezoid (n : ℕ) : ∑ _j : Fin n, |T / (n : ℝ)| ≤ T := by
  have hT0 : 0 < T := hT.out
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using hT0.le
  · have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ T / n)]
    rw [mul_div_cancel₀ _ hn0.ne']

/-- **The periodic trapezoidal rule converges for every continuous integrand.** Let $T > 0$ and let
$v$ be a continuous function on the circle $\mathbb{R}/T\mathbb{Z}$. Then the periodic
trapezoidal rule with $n$ nodes applied to $v$ converges to $\int v$ as $n \to \infty$, where
the integral is for the Haar measure of total mass $T$.

The proof transfers the Riemann sum theorem `Quadrature.tendsto_compositeSum` to the circle with
`AddCircle.intervalIntegral_preimage`. A Nyström method for a boundary integral equation asks
this convergence of its quadrature rules. -/
theorem tendsto_circleTrapezoid (v : C(AddCircle T, ℝ)) :
    Tendsto (fun n => circleTrapezoid T n v) atTop (𝓝 (∫ x, v x ∂MeasureTheory.volume)) := by
  have hT0 : 0 < T := hT.out
  have hgc : Continuous fun x : ℝ => v ((x : AddCircle T)) :=
    v.continuous.comp (AddCircle.continuous_mk' T)
  have hint : (∫ x in (0 : ℝ)..T, v ((x : AddCircle T))) = ∫ x, v x ∂MeasureTheory.volume := by
    have h := AddCircle.intervalIntegral_preimage T 0 v
    rwa [zero_add] at h
  rw [← hint, ← Filter.tendsto_add_atTop_iff_nat 1]
  have hmesh : ∀ n j : ℕ,
      ((j : ℝ) + 1) * (T / ((n : ℝ) + 1)) - (j : ℝ) * (T / ((n : ℝ) + 1)) = T / ((n : ℝ) + 1) :=
    fun n j => by ring
  have hh : Tendsto (fun n : ℕ => T / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul T
  have hmain := tendsto_compositeSum (a := 0) (b := T) hT0.le hgc.continuousOn
    (N := fun n => n + 1) (t := fun n j => (j : ℝ) * (T / ((n : ℝ) + 1)))
    (hs := fun n => T / ((n : ℝ) + 1)) (fun n => by simp)
    (fun n => by push_cast; field_simp) (fun n j _ => by
      have : (0 : ℝ) ≤ T / ((n : ℝ) + 1) := by positivity
      push_cast
      nlinarith [this])
    (fun n j _ => by push_cast; rw [hmesh n j]) hh (ω := fun _ : Fin 1 => (1 : ℝ))
    (fun _ => zero_le_one) (by simp)
    (y := fun n j _ => (j : ℝ) * (T / ((n : ℝ) + 1)))
    (fun n j hj _ => by
      refine ⟨le_rfl, ?_⟩
      have : (0 : ℝ) ≤ T / ((n : ℝ) + 1) := by positivity
      push_cast
      nlinarith [this])
  refine hmain.congr fun n => ?_
  rw [circleTrapezoid_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  push_cast
  rw [hmesh n j]
  simp

end Circle

end Quadrature
