/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Polynomial.Basic
import Numlib.Analysis.Calculus.MultivariateTaylor.Basic
import Numlib.Optimization.Subproblem.MinimizerCurve.Univariate

/-!
# The interpolation-based update of the regularization weight

Gould, Porcelli and Toint [gould2012updating] update the weight $\sigma_k$ of ARC from a
one-dimensional interpolation of $f$ along the step, and [cartis2026efficient] (§3) extends the
rule to AR$p$ with $p \ge 2$. Everything happens on the ray through the step $s_k$. Let
$\beta = \|s_k\| > 0$ and let $T \in \mathbb{R}[X]$ with $\deg T \le p$ be the Taylor expansion
along the ray, $T(\alpha) = t^p_{x_k}(\alpha s_k / \|s_k\|)$
(`FormalMultilinearSeries.taylorRayPoly`). This module works with univariate polynomials:

* the **model along the ray** $M_\sigma = T + \frac{\sigma}{p+1} X^{p+1}$ ((5) of
  [cartis2026efficient]), which agrees with the regularized model on the ray for $\alpha \ge 0$;
* the **interpolating polynomial** $P = T + c\, X^{p+1}$ with
  $c = (f_\beta - T(\beta))/\beta^{p+1}$ ((7)), the unique polynomial of degree at most $p + 1$
  with the jet of $T$ at $0$ up to order $p$ and $P(\beta) = f_\beta$ ((6));
* for $\alpha > 0$, $M_\sigma'(\alpha) = 0$ means $\sigma = \sigma(\alpha) = -T'(\alpha)/\alpha^p$
  ((13), `Subproblem.stationaryWeight`); then $M_{\sigma(\alpha)}(\alpha) = T(\alpha) -
  \frac{1}{p+1} T'(\alpha)\alpha$ and $M_{\sigma(\alpha)}''(\alpha) = q(\alpha)/\alpha$ with
  $q = X T'' - p T'$ (`Subproblem.persistenceTest`);
* the problems (12) over $(\alpha, \sigma)$ reduce to the problems (14) over $\alpha$ alone, with
  the polynomial constraints $q(\alpha) \ge 0$, $T'(\alpha) \le 0$,
  $T'(\alpha) + \sigma_k\alpha^p \le 0$ (resp. $\ge 0$) and $c(\alpha) \le 0$, where $c$ is one of
  the polynomials (15)–(17);
* the objective $\sigma(\alpha)$ has the derivative $-q(\alpha)/\alpha^{p+1}$ ((18)), so an optimal
  $\alpha$ of (14) is a root of one of the constraint polynomials.

Procedure 3.2 of [cartis2026efficient] is then a relation `Optimization.IsInterpUpdate` between
the data of one iteration and the next weight, with the safeguards of [gould2012updating].

## Main definitions

* `Optimization.rayModelPoly`: the model along the ray $M_\sigma$.
* `Optimization.interpPoly`: the interpolating polynomial $P$ of (7).
* `Optimization.unsuccessfulConstraint`, `Optimization.successfulInterpConstraint`,
  `Optimization.successfulTaylorConstraint`: the polynomials of (15), (16) and (17).
* `Optimization.interpFeasibleMin`, `Optimization.interpFeasibleMax`: the feasible sets of (14).
* `Optimization.InterpParams`: the parameters of Procedure 3.2.
* `Optimization.IsInterpUpdate`: Procedure 3.2.

## Main results

* `Optimization.interpPoly_spec`: (6)–(7), the interpolation conditions and uniqueness.
* `Optimization.eval_rayModelPoly_stationaryWeight`: (13) and the value and curvature of the model
  at a stationary point.
* `Optimization.interpProblem_min_iff`, `Optimization.interpProblem_max_iff`: (12) ⇔ (14).
* `Optimization.unsuccessfulConstraint_iff`, `Optimization.successfulInterpConstraint_iff`,
  `Optimization.successfulTaylorConstraint_iff`: (9)–(11) ⇔ (15)–(17).
* `Optimization.isRoot_of_isMinOn_interpFeasibleMin`,
  `Optimization.isRoot_of_isMaxOn_interpFeasibleMax`: an optimum of (14) is at a root of a
  constraint polynomial.
* `Optimization.IsInterpUpdate.sigma_bounds`: the bounds on the new weight.
* `Optimization.exists_isInterpUpdate`, `Optimization.IsInterpUpdate.unique`: the procedure
  determines the decision and the new weight.

## Implementation notes

* (15) is equivalent to (9) only when the model decrease $M_\sigma(0) - M_\sigma(\alpha)$ is
  positive, and `Optimization.unsuccessfulConstraint_iff` assumes it.
* (17) is stated with the sign corrected: its polynomial is
  $-\frac{1}{p+1} T'(\alpha)\alpha - \beta_{\mathrm{int}}(m_k(s_k) - t_k(s_k))$. At a stationary
  point $M_\sigma(\alpha) - T(\alpha) = -\frac{1}{p+1} T'(\alpha)\alpha$. With the printed sign the
  constraint holds at every $\alpha > 0$ with $T'(\alpha) \le 0$.
* The decrease factor $\beta$ of (10)–(11) is `βint`, to avoid a clash with $\beta = \|s_k\|$.
* Procedure 3.2 asks for "$(\alpha^*, \sigma^*)$ from (14)". The optimal value $\sigma^*$ is
  unique, an optimal $\alpha^*$ need not be. The relation uses the optimal value (`IsLeast` or
  `IsGreatest` of the values $\sigma(\alpha)$ over the feasible set) and reads
  "$\alpha^* \le \alpha_{\max}\|s_k\|$" as "for some optimal $\alpha^*$".
* The extra constraint $\alpha \le \bar\alpha$ of Remark 3 of [cartis2026efficient] is the bound
  `αbar : WithTop ℝ` of the feasible sets; `⊤` is no bound.
-/

open Set Filter Topology Polynomial
open scoped Nat

noncomputable section

namespace Optimization

variable {T : ℝ[X]} {p : ℕ} {σ α : ℝ}

/-! ### The model along the ray -/

/-- The **model along the ray** (5) of [cartis2026efficient]: for a polynomial $T$ (the Taylor
expansion along the ray), an order $p$ and a weight $\sigma$,
$$M_\sigma = T + \frac{\sigma}{p+1} X^{p+1} \in \mathbb{R}[X].$$
For $\alpha \ge 0$ its value is the regularized model `Subproblem.regularized` of $T$ at $\alpha$
(`Optimization.eval_rayModelPoly_eq_regularized`). -/
def rayModelPoly (T : ℝ[X]) (p : ℕ) (σ : ℝ) : ℝ[X] :=
  T + C (σ / (p + 1)) * X ^ (p + 1)

/-- The value of the model along the ray: $M_\sigma(\alpha) = T(\alpha) +
\frac{\sigma}{p+1}\alpha^{p+1}$. -/
@[simp]
theorem eval_rayModelPoly (T : ℝ[X]) (p : ℕ) (σ α : ℝ) :
    (rayModelPoly T p σ).eval α = T.eval α + σ / (p + 1) * α ^ (p + 1) := by
  simp [rayModelPoly]

/-- The derivative of the model along the ray: $M_\sigma' = T' + \sigma X^p$. -/
theorem derivative_rayModelPoly (T : ℝ[X]) (p : ℕ) (σ : ℝ) :
    derivative (rayModelPoly T p σ) = derivative T + C σ * X ^ p := by
  rw [rayModelPoly, derivative_add, derivative_C_mul_X_pow]
  congr 2
  have : (p : ℝ) + 1 ≠ 0 := by positivity
  push_cast
  field_simp

/-- The value of the derivative of the model along the ray:
$M_\sigma'(\alpha) = T'(\alpha) + \sigma\alpha^p$ (the left equation of (13) of
[cartis2026efficient]). -/
@[simp]
theorem eval_derivative_rayModelPoly (T : ℝ[X]) (p : ℕ) (σ α : ℝ) :
    (derivative (rayModelPoly T p σ)).eval α = (derivative T).eval α + σ * α ^ p := by
  simp [derivative_rayModelPoly]

/-- The value of the second derivative of the model along the ray:
$M_\sigma''(\alpha) = T''(\alpha) + p\sigma\alpha^{p-1}$. -/
@[simp]
theorem eval_derivative_derivative_rayModelPoly (T : ℝ[X]) (p : ℕ) (σ α : ℝ) :
    (derivative (derivative (rayModelPoly T p σ))).eval α =
      (derivative (derivative T)).eval α + p * σ * α ^ (p - 1) := by
  rw [derivative_rayModelPoly, derivative_add, derivative_C_mul_X_pow]
  simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X]
  ring

/-- For $\alpha \ge 0$ the model along the ray is the univariate regularized model:
$M_\sigma(\alpha) = T(\alpha) + \frac{\sigma}{p+1}|\alpha|^{p+1}$. -/
theorem eval_rayModelPoly_eq_regularized (hα : 0 ≤ α) :
    (rayModelPoly T p σ).eval α = Subproblem.regularized (fun a => T.eval a) p σ α := by
  rw [eval_rayModelPoly, Subproblem.regularized_def, Real.norm_of_nonneg hα]

/-- The model along the ray of a Taylor sum is the regularized model on the ray. Let $D$ be
real-valued derivative data on a real inner product space $E$, $u \in E$ a unit vector and
$\alpha \ge 0$. Then the model along the ray of `D.taylorRayPoly p u` at $\alpha$ is
$m_\sigma(\alpha u)$, where $m_\sigma(s) = T_p(s) + \frac{\sigma}{p+1}\|s\|^{p+1}$ is
`Subproblem.regularized (D.taylorSum p) p σ`. -/
theorem eval_rayModelPoly_taylorRayPoly {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (D : FormalMultilinearSeries ℝ E ℝ) {u : E} (hu : ‖u‖ = 1)
    (hα : 0 ≤ α) :
    (rayModelPoly (D.taylorRayPoly p u) p σ).eval α =
      Subproblem.regularized (D.taylorSum p) p σ (α • u) := by
  rw [eval_rayModelPoly, FormalMultilinearSeries.eval_taylorRayPoly, Subproblem.regularized_def,
    norm_smul, hu, mul_one, Real.norm_of_nonneg hα]

/-! ### The interpolating polynomial -/

/-- The **interpolating polynomial** (7) of [cartis2026efficient]: for a polynomial $T$, an order
$p$, a point $\beta$ and a value $f_\beta$,
$$P = T + \frac{f_\beta - T(\beta)}{\beta^{p+1}} X^{p+1}.$$
For $\beta \ne 0$ and $\deg T \le p$ it is the unique polynomial of degree at most $p + 1$ with the
jet of $T$ at $0$ up to order $p$ and $P(\beta) = f_\beta$ (`Optimization.interpPoly_spec`). -/
def interpPoly (T : ℝ[X]) (p : ℕ) (β fβ : ℝ) : ℝ[X] :=
  T + C ((fβ - T.eval β) / β ^ (p + 1)) * X ^ (p + 1)

/-- The value of the interpolating polynomial: $P(\alpha) = T(\alpha) +
\frac{f_\beta - T(\beta)}{\beta^{p+1}}\alpha^{p+1}$. -/
@[simp]
theorem eval_interpPoly (T : ℝ[X]) (p : ℕ) (β fβ α : ℝ) :
    (interpPoly T p β fβ).eval α = T.eval α + (fβ - T.eval β) / β ^ (p + 1) * α ^ (p + 1) := by
  simp [interpPoly]

/-- The value of a derivative of order $j$ at $0$ is $j!$ times the coefficient of $X^j$. -/
theorem eval_zero_iterate_derivative (Q : ℝ[X]) (j : ℕ) :
    (derivative^[j] Q).eval 0 = j ! * Q.coeff j := by
  rw [← coeff_zero_eq_eval_zero, coeff_iterate_derivative, zero_add, Nat.descFactorial_self,
    nsmul_eq_mul]

/-- If $\deg T \le p$, the interpolating polynomial has degree at most $p + 1$. -/
theorem natDegree_interpPoly_le (hT : T.natDegree ≤ p) (β fβ : ℝ) :
    (interpPoly T p β fβ).natDegree ≤ p + 1 :=
  (natDegree_add_le _ _).trans (max_le (hT.trans (Nat.le_succ p)) (natDegree_C_mul_X_pow_le _ _))

/-- The coefficients of the interpolating polynomial of the orders $j \le p$ are those of $T$. -/
theorem coeff_interpPoly_of_le {j : ℕ} (hj : j ≤ p) (β fβ : ℝ) :
    (interpPoly T p β fβ).coeff j = T.coeff j := by
  simp [interpPoly, show j ≠ p + 1 by omega]

/-- For $\beta \ne 0$ the interpolating polynomial takes the value $f_\beta$ at $\beta$. -/
@[simp]
theorem eval_interpPoly_self {β : ℝ} (hβ : β ≠ 0) (fβ : ℝ) :
    (interpPoly T p β fβ).eval β = fβ := by
  have hβp : β ^ (p + 1) ≠ 0 := pow_ne_zero _ hβ
  rw [eval_interpPoly]
  field_simp
  ring

/-- **Equations (6)–(7)** of [cartis2026efficient]. Let $T \in \mathbb{R}[X]$ with
$\deg T \le p$, $\beta \ne 0$ and $f_\beta \in \mathbb{R}$. The interpolating polynomial
$P = T + \frac{f_\beta - T(\beta)}{\beta^{p+1}} X^{p+1}$
1. has degree at most $p + 1$;
2. has the same derivatives as $T$ at $0$ of the orders $0, 1, \dots, p$:
   $P^{(j)}(0) = T^{(j)}(0)$;
3. takes the value $P(\beta) = f_\beta$;
4. is the only polynomial with these three properties.

In (6) the derivatives of $T$ at $0$ are $\nabla^j f(x_k)[s_k/\|s_k\|]^j$ and $T(0) = f(x_k)$. -/
theorem interpPoly_spec (hT : T.natDegree ≤ p) {β : ℝ} (hβ : β ≠ 0) (fβ : ℝ) :
    (interpPoly T p β fβ).natDegree ≤ p + 1 ∧
      (∀ j ≤ p, (derivative^[j] (interpPoly T p β fβ)).eval 0 = (derivative^[j] T).eval 0) ∧
      (interpPoly T p β fβ).eval β = fβ ∧
      ∀ Q : ℝ[X], Q.natDegree ≤ p + 1 →
        (∀ j ≤ p, (derivative^[j] Q).eval 0 = (derivative^[j] T).eval 0) → Q.eval β = fβ →
          Q = interpPoly T p β fβ := by
  refine ⟨natDegree_interpPoly_le hT β fβ, fun j hj => ?_, eval_interpPoly_self hβ fβ,
    fun Q hQ hjet hQβ => ?_⟩
  · rw [eval_zero_iterate_derivative, eval_zero_iterate_derivative, coeff_interpPoly_of_le hj]
  · set R := Q - interpPoly T p β fβ with hR
    have hRc : ∀ j ≤ p, R.coeff j = 0 := by
      intro j hj
      have h := hjet j hj
      rw [eval_zero_iterate_derivative, eval_zero_iterate_derivative] at h
      have hj' : (j ! : ℝ) ≠ 0 := by positivity
      rw [hR, coeff_sub, coeff_interpPoly_of_le hj, mul_left_cancel₀ hj' h, sub_self]
    have hRd : R.natDegree ≤ p + 1 :=
      (natDegree_sub_le _ _).trans (max_le hQ (natDegree_interpPoly_le hT β fβ))
    have hRe : R = C (R.coeff (p + 1)) * X ^ (p + 1) := by
      ext n
      rw [coeff_C_mul_X_pow]
      split_ifs with hn
      · rw [hn]
      · rcases Nat.lt_or_gt_of_ne hn with hn | hn
        · exact hRc n (by omega)
        · exact coeff_eq_zero_of_natDegree_lt (by omega)
    have hRβ : R.eval β = 0 := by
      rw [hR, eval_sub, hQβ, eval_interpPoly_self hβ, sub_self]
    have h0 : R.coeff (p + 1) = 0 := by
      rw [hRe, eval_mul, eval_C, eval_pow, eval_X] at hRβ
      exact (mul_eq_zero.1 hRβ).resolve_right (pow_ne_zero _ hβ)
    rw [h0, C_0, zero_mul] at hRe
    exact sub_eq_zero.1 hRe

/-- The leading coefficient of the interpolating polynomial: if $\deg T \le p$, the coefficient of
$X^{p+1}$ in $P$ is $(f_\beta - T(\beta))/\beta^{p+1}$. -/
theorem coeff_interpPoly_succ (hT : T.natDegree ≤ p) (β fβ : ℝ) :
    (interpPoly T p β fβ).coeff (p + 1) = (fβ - T.eval β) / β ^ (p + 1) := by
  simp [interpPoly, coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le hT)]

/-- The second scenario of §3.1 of [cartis2026efficient]. If $\deg T \le p$, $\beta > 0$ and
$f_\beta < T(\beta)$, then the leading coefficient of $P$ is negative and $P$ is unbounded below
on $(0, \infty)$: for every $M$ there is $\alpha > 0$ with $P(\alpha) < M$. -/
theorem interpPoly_unbounded (hT : T.natDegree ≤ p) {β fβ : ℝ} (hβ : 0 < β)
    (h : fβ < T.eval β) :
    (interpPoly T p β fβ).coeff (p + 1) < 0 ∧
      ∀ M : ℝ, ∃ α > 0, (interpPoly T p β fβ).eval α < M := by
  have hc : (interpPoly T p β fβ).coeff (p + 1) < 0 := by
    rw [coeff_interpPoly_succ hT]
    exact div_neg_of_neg_of_pos (by linarith) (pow_pos hβ _)
  refine ⟨hc, fun M => ?_⟩
  have hdeg : (interpPoly T p β fβ).natDegree = p + 1 :=
    natDegree_eq_of_le_of_coeff_ne_zero (natDegree_interpPoly_le hT β fβ) hc.ne
  have hlim := Polynomial.tendsto_atBot_of_leadingCoeff_nonpos (P := interpPoly T p β fβ)
    (natDegree_pos_iff_degree_pos.1 (by omega)) (by rw [leadingCoeff, hdeg]; exact hc.le)
  obtain ⟨α, hα, hα'⟩ := ((hlim.eventually (eventually_lt_atBot M)).and
    (eventually_gt_atTop 0)).exists
  exact ⟨α, hα', hα⟩

/-! ### Stationary points along the ray -/

/-- The value of the persistence test: $q(\alpha) = \alpha T''(\alpha) - p T'(\alpha)$. -/
theorem eval_persistenceTest (T : ℝ[X]) (p : ℕ) (α : ℝ) :
    (Subproblem.persistenceTest T p).eval α =
      α * (derivative (derivative T)).eval α - p * (derivative T).eval α := by
  simp [Subproblem.persistenceTest]

/-- **Equation (13)** of [cartis2026efficient] and the identities that follow it. Let $p \ge 1$
and $\alpha > 0$. Then
1. $M_\sigma'(\alpha) = T'(\alpha) + \sigma\alpha^p$;
2. $M_\sigma'(\alpha) = 0$ if and only if $\sigma = \sigma(\alpha) = -T'(\alpha)/\alpha^p$
   (`Subproblem.stationaryWeight`);
3. $M_{\sigma(\alpha)}(\alpha) = T(\alpha) - \frac{1}{p+1} T'(\alpha)\alpha$;
4. $M_{\sigma(\alpha)}''(\alpha) = q(\alpha)/\alpha$, where $q = X T'' - p T'$ is
   `Subproblem.persistenceTest T p`. -/
theorem eval_rayModelPoly_stationaryWeight (hp : 1 ≤ p) (hα : 0 < α) :
    (derivative (rayModelPoly T p σ)).eval α = (derivative T).eval α + σ * α ^ p ∧
      ((derivative (rayModelPoly T p σ)).eval α = 0 ↔
        σ = Subproblem.stationaryWeight T p α) ∧
      (rayModelPoly T p (Subproblem.stationaryWeight T p α)).eval α =
        T.eval α - (derivative T).eval α * α / (p + 1) ∧
      (derivative (derivative (rayModelPoly T p (Subproblem.stationaryWeight T p α)))).eval α =
        (Subproblem.persistenceTest T p).eval α / α := by
  have hW := Subproblem.stationaryWeight_of_pos (t := T) hp hα
  have hαp : α ^ p ≠ 0 := pow_ne_zero _ hα.ne'
  obtain ⟨n, rfl⟩ : ∃ n, p = n + 1 := ⟨p - 1, by omega⟩
  refine ⟨eval_derivative_rayModelPoly T _ σ α, ?_, ?_, ?_⟩
  · rw [eval_derivative_rayModelPoly, hW, eq_div_iff hαp]
    constructor <;> intro h <;> linarith
  · rw [eval_rayModelPoly, hW]
    field_simp
    ring
  · rw [eval_derivative_derivative_rayModelPoly, hW, eval_persistenceTest]
    field_simp
    push_cast
    ring

/-- **(12) ⇔ (14)** of [cartis2026efficient], the minimization problem. Let $p \ge 1$,
$\alpha > 0$, $\sigma, \sigma_k \in \mathbb{R}$, and let
$c : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$ be any constraint function. Then
$$M_\sigma'(\alpha) = 0,\ M_\sigma''(\alpha) \ge 0,\ c(\alpha, \sigma) \le 0,\ \sigma \ge 0,\
  \sigma \ge \sigma_k$$
hold if and only if
$$\sigma = \sigma(\alpha),\ q(\alpha) \ge 0,\ c(\alpha, \sigma(\alpha)) \le 0,\
  T'(\alpha) \le 0,\ T'(\alpha) + \sigma_k\alpha^p \le 0.$$ -/
theorem interpProblem_min_iff (hp : 1 ≤ p) (hα : 0 < α) {σk : ℝ} (c : ℝ → ℝ → ℝ) :
    ((derivative (rayModelPoly T p σ)).eval α = 0 ∧
        0 ≤ (derivative (derivative (rayModelPoly T p σ))).eval α ∧ c α σ ≤ 0 ∧ 0 ≤ σ ∧
        σk ≤ σ) ↔
      (σ = Subproblem.stationaryWeight T p α ∧ 0 ≤ (Subproblem.persistenceTest T p).eval α ∧
        c α (Subproblem.stationaryWeight T p α) ≤ 0 ∧ (derivative T).eval α ≤ 0 ∧
        (derivative T).eval α + σk * α ^ p ≤ 0) := by
  have hstat := (eval_rayModelPoly_stationaryWeight (T := T) (σ := σ) hp hα).2.1
  have hcurv := (eval_rayModelPoly_stationaryWeight (T := T) (σ := σ) hp hα).2.2.2
  have hW := Subproblem.stationaryWeight_of_pos (t := T) hp hα
  have hαp : 0 < α ^ p := pow_pos hα p
  rw [hstat]
  constructor
  · rintro ⟨rfl, h2, h3, h4, h5⟩
    rw [hcurv, le_div_iff₀ hα, zero_mul] at h2
    rw [hW, le_div_iff₀ hαp, zero_mul] at h4
    rw [hW, le_div_iff₀ hαp] at h5
    exact ⟨rfl, h2, h3, by linarith, by linarith⟩
  · rintro ⟨rfl, h2, h3, h4, h5⟩
    refine ⟨rfl, ?_, h3, ?_, ?_⟩
    · rw [hcurv]
      exact div_nonneg h2 hα.le
    · rw [hW, le_div_iff₀ hαp]
      linarith
    · rw [hW, le_div_iff₀ hαp]
      linarith

/-- **(12) ⇔ (14)** of [cartis2026efficient], the maximization problem. Let $p \ge 1$,
$\alpha > 0$, $\sigma, \sigma_k \in \mathbb{R}$, and let
$c : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$ be any constraint function. Then
$$M_\sigma'(\alpha) = 0,\ M_\sigma''(\alpha) \ge 0,\ c(\alpha, \sigma) \le 0,\ \sigma \ge 0,\
  \sigma \le \sigma_k$$
hold if and only if
$$\sigma = \sigma(\alpha),\ q(\alpha) \ge 0,\ c(\alpha, \sigma(\alpha)) \le 0,\
  T'(\alpha) \le 0,\ T'(\alpha) + \sigma_k\alpha^p \ge 0.$$ -/
theorem interpProblem_max_iff (hp : 1 ≤ p) (hα : 0 < α) {σk : ℝ} (c : ℝ → ℝ → ℝ) :
    ((derivative (rayModelPoly T p σ)).eval α = 0 ∧
        0 ≤ (derivative (derivative (rayModelPoly T p σ))).eval α ∧ c α σ ≤ 0 ∧ 0 ≤ σ ∧
        σ ≤ σk) ↔
      (σ = Subproblem.stationaryWeight T p α ∧ 0 ≤ (Subproblem.persistenceTest T p).eval α ∧
        c α (Subproblem.stationaryWeight T p α) ≤ 0 ∧ (derivative T).eval α ≤ 0 ∧
        0 ≤ (derivative T).eval α + σk * α ^ p) := by
  have hstat := (eval_rayModelPoly_stationaryWeight (T := T) (σ := σ) hp hα).2.1
  have hcurv := (eval_rayModelPoly_stationaryWeight (T := T) (σ := σ) hp hα).2.2.2
  have hW := Subproblem.stationaryWeight_of_pos (t := T) hp hα
  have hαp : 0 < α ^ p := pow_pos hα p
  rw [hstat]
  constructor
  · rintro ⟨rfl, h2, h3, h4, h5⟩
    rw [hcurv, le_div_iff₀ hα, zero_mul] at h2
    rw [hW, le_div_iff₀ hαp, zero_mul] at h4
    rw [hW, div_le_iff₀ hαp] at h5
    exact ⟨rfl, h2, h3, by linarith, by linarith⟩
  · rintro ⟨rfl, h2, h3, h4, h5⟩
    refine ⟨rfl, ?_, h3, ?_, ?_⟩
    · rw [hcurv]
      exact div_nonneg h2 hα.le
    · rw [hW, le_div_iff₀ hαp]
      linarith
    · rw [hW, div_le_iff₀ hαp]
      linarith

/-! ### The constraint polynomials -/

/-- The polynomial of **(15)** of [cartis2026efficient], for the extremely unsuccessful case:
$$\eta_1\Big(T(0) - T + \frac{1}{p+1} X T'\Big) - \big(P(0) - P\big),$$
where $P$ is the interpolating polynomial and $\eta_1$ the acceptance threshold. -/
def unsuccessfulConstraint (T P : ℝ[X]) (p : ℕ) (η₁ : ℝ) : ℝ[X] :=
  C η₁ * (C (T.eval 0) - T + C ((p + 1 : ℝ)⁻¹) * X * derivative T) - (C (P.eval 0) - P)

/-- The polynomial of **(16)** of [cartis2026efficient], for the extremely successful case with
$f(x_k + s_k) \ge t_k(s_k)$:
$$T - \frac{1}{p+1} X T' - P - \beta_{\mathrm{int}}\, d,$$
where $P$ is the interpolating polynomial, $\beta_{\mathrm{int}}$ the decrease factor and
$d = m_k(s_k) - f(x_k + s_k)$. -/
def successfulInterpConstraint (T P : ℝ[X]) (p : ℕ) (βint d : ℝ) : ℝ[X] :=
  T - C ((p + 1 : ℝ)⁻¹) * X * derivative T - P - C (βint * d)

/-- The polynomial of **(17)** of [cartis2026efficient] with the sign corrected, for the extremely
successful case with $f(x_k + s_k) < t_k(s_k)$:
$$-\frac{1}{p+1} X T' - \beta_{\mathrm{int}}\, e,$$
where $\beta_{\mathrm{int}}$ is the decrease factor and $e = m_k(s_k) - t_k(s_k)$. The source
prints $+\frac{1}{p+1} X T'$; see the module documentation. -/
def successfulTaylorConstraint (T : ℝ[X]) (p : ℕ) (βint e : ℝ) : ℝ[X] :=
  -(C ((p + 1 : ℝ)⁻¹) * X * derivative T) - C (βint * e)

/-- **(9) ⇔ (15)** of [cartis2026efficient]. Let $p \ge 1$, $\alpha > 0$,
$\sigma = \sigma(\alpha)$, and suppose that the model decrease $M_\sigma(0) - M_\sigma(\alpha)$ is
positive. Then for every polynomial $P$ and every $\eta_1$,
$$\frac{P(0) - P(\alpha)}{M_\sigma(0) - M_\sigma(\alpha)} \ge \eta_1$$
if and only if the polynomial (15) is nonpositive at $\alpha$. -/
theorem unsuccessfulConstraint_iff (hp : 1 ≤ p) (hα : 0 < α) (P : ℝ[X]) (η₁ : ℝ)
    (hpos : 0 < (rayModelPoly T p (Subproblem.stationaryWeight T p α)).eval 0 -
      (rayModelPoly T p (Subproblem.stationaryWeight T p α)).eval α) :
    η₁ ≤ (P.eval 0 - P.eval α) / ((rayModelPoly T p (Subproblem.stationaryWeight T p α)).eval 0 -
        (rayModelPoly T p (Subproblem.stationaryWeight T p α)).eval α) ↔
      (unsuccessfulConstraint T P p η₁).eval α ≤ 0 := by
  have hMα := (eval_rayModelPoly_stationaryWeight (T := T) (σ := 0) hp hα).2.2.1
  have hp1 : (p : ℝ) + 1 ≠ 0 := by positivity
  have heval : (unsuccessfulConstraint T P p η₁).eval α =
      η₁ * ((rayModelPoly T p (Subproblem.stationaryWeight T p α)).eval 0 -
        (rayModelPoly T p (Subproblem.stationaryWeight T p α)).eval α) -
        (P.eval 0 - P.eval α) := by
    rw [hMα]
    simp only [unsuccessfulConstraint, eval_sub, eval_mul, eval_C, eval_add, eval_X,
      eval_rayModelPoly]
    field_simp
    ring
  rw [heval, sub_nonpos, le_div_iff₀ hpos, mul_comm]

/-- **(10) ⇔ (16)** of [cartis2026efficient]. Let $p \ge 1$, $\alpha > 0$ and
$\sigma = \sigma(\alpha)$. Then for every polynomial $P$ and all $\beta_{\mathrm{int}}$, $d$,
$$M_\sigma(\alpha) - P(\alpha) \le \beta_{\mathrm{int}}\, d$$
if and only if the polynomial (16) is nonpositive at $\alpha$. -/
theorem successfulInterpConstraint_iff (hp : 1 ≤ p) (hα : 0 < α) (P : ℝ[X]) (βint d : ℝ) :
    (rayModelPoly T p (Subproblem.stationaryWeight T p α)).eval α - P.eval α ≤ βint * d ↔
      (successfulInterpConstraint T P p βint d).eval α ≤ 0 := by
  have hMα := (eval_rayModelPoly_stationaryWeight (T := T) (σ := 0) hp hα).2.2.1
  have hp1 : (p : ℝ) + 1 ≠ 0 := by positivity
  have heval : (successfulInterpConstraint T P p βint d).eval α =
      (rayModelPoly T p (Subproblem.stationaryWeight T p α)).eval α - P.eval α - βint * d := by
    rw [hMα]
    simp only [successfulInterpConstraint, eval_sub, eval_mul, eval_C, eval_X]
    field_simp
  rw [heval, sub_nonpos]

/-- **(11) ⇔ (17)** of [cartis2026efficient], with the sign of (17) corrected. Let $p \ge 1$,
$\alpha > 0$ and $\sigma = \sigma(\alpha)$. Then for all $\beta_{\mathrm{int}}$, $e$,
$$M_\sigma(\alpha) - T(\alpha) \le \beta_{\mathrm{int}}\, e$$
if and only if the polynomial (17) is nonpositive at $\alpha$. -/
theorem successfulTaylorConstraint_iff (hp : 1 ≤ p) (hα : 0 < α) (βint e : ℝ) :
    (rayModelPoly T p (Subproblem.stationaryWeight T p α)).eval α - T.eval α ≤ βint * e ↔
      (successfulTaylorConstraint T p βint e).eval α ≤ 0 := by
  have hMα := (eval_rayModelPoly_stationaryWeight (T := T) (σ := 0) hp hα).2.2.1
  have hp1 : (p : ℝ) + 1 ≠ 0 := by positivity
  have heval : (successfulTaylorConstraint T p βint e).eval α =
      (rayModelPoly T p (Subproblem.stationaryWeight T p α)).eval α - T.eval α - βint * e := by
    rw [hMα]
    simp only [successfulTaylorConstraint, eval_sub, eval_mul, eval_C, eval_X, eval_neg]
    field_simp
    ring
  rw [heval, sub_nonpos]

/-! ### The problems (14) -/

/-- The feasible set of the minimization problem **(14)** of [cartis2026efficient], with the
constraint polynomial $c$, the current weight $\sigma_k$ and an optional bound
$\bar\alpha \in (-\infty, \infty]$ (Remark 3):
$$\{\alpha > 0 \mid q(\alpha) \ge 0,\ c(\alpha) \le 0,\ T'(\alpha) \le 0,\
  T'(\alpha) + \sigma_k\alpha^p \le 0,\ \alpha \le \bar\alpha\}.$$ -/
def interpFeasibleMin (T c : ℝ[X]) (p : ℕ) (σk : ℝ) (αbar : WithTop ℝ) : Set ℝ :=
  {α | 0 < α ∧ 0 ≤ (Subproblem.persistenceTest T p).eval α ∧ c.eval α ≤ 0 ∧
    (derivative T).eval α ≤ 0 ∧ (derivative T).eval α + σk * α ^ p ≤ 0 ∧ (α : WithTop ℝ) ≤ αbar}

/-- The feasible set of the maximization problem **(14)** of [cartis2026efficient], with the
constraint polynomial $c$, the current weight $\sigma_k$ and an optional bound
$\bar\alpha \in (-\infty, \infty]$ (Remark 3):
$$\{\alpha > 0 \mid q(\alpha) \ge 0,\ c(\alpha) \le 0,\ T'(\alpha) \le 0,\
  T'(\alpha) + \sigma_k\alpha^p \ge 0,\ \alpha \le \bar\alpha\}.$$ -/
def interpFeasibleMax (T c : ℝ[X]) (p : ℕ) (σk : ℝ) (αbar : WithTop ℝ) : Set ℝ :=
  {α | 0 < α ∧ 0 ≤ (Subproblem.persistenceTest T p).eval α ∧ c.eval α ≤ 0 ∧
    (derivative T).eval α ≤ 0 ∧ 0 ≤ (derivative T).eval α + σk * α ^ p ∧ (α : WithTop ℝ) ≤ αbar}

/-- Near a point $\alpha > 0$ with $q(\alpha) > 0$ the stationary weight is strictly decreasing:
if $p \ge 1$ and a property $P$ holds near $\alpha$, there is $\varepsilon > 0$ such that $P$
holds on $(\alpha - \varepsilon, \alpha + \varepsilon)$ and $\sigma$ is strictly decreasing
there. -/
theorem exists_strictAntiOn_stationaryWeight (hp : 1 ≤ p) (hα : 0 < α)
    (hq : 0 < (Subproblem.persistenceTest T p).eval α) {P : ℝ → Prop} (hP : ∀ᶠ y in 𝓝 α, P y) :
    ∃ ε > 0, (∀ y ∈ Ioo (α - ε) (α + ε), P y) ∧
      StrictAntiOn (Subproblem.stationaryWeight T p) (Ioo (α - ε) (α + ε)) := by
  have hq' : ∀ᶠ y in 𝓝 α, 0 < (Subproblem.persistenceTest T p).eval y :=
    continuousAt_const.eventually_lt (Polynomial.continuous _).continuousAt hq
  have hpos : ∀ᶠ y in 𝓝 α, 0 < y := lt_mem_nhds hα
  obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.1 (hP.and (hq'.and hpos))
  refine ⟨ε, hε, fun y hy => (h ?_).1, Subproblem.strictAntiOn_stationaryWeight hp
    ordConnected_Ioo (fun y hy => (h ?_).2.2) fun y hy => (h ?_).2.1⟩ <;>
  · rw [← Real.ball_eq_Ioo] at hy
    exact hy

/-- A point strictly inside the bound $\bar\alpha$ stays below it nearby. -/
theorem eventually_coe_le_of_lt {αbar : WithTop ℝ} (h : (α : WithTop ℝ) < αbar) :
    ∀ᶠ y : ℝ in 𝓝 α, (y : WithTop ℝ) ≤ αbar := by
  induction αbar with
  | top => exact Eventually.of_forall fun _ => le_top
  | coe b =>
    filter_upwards [gt_mem_nhds (WithTop.coe_lt_coe.1 h)] with y hy
    exact WithTop.coe_le_coe.2 hy.le

/-- The optimum of the minimization problem (14) is at a root (§3.1 of [cartis2026efficient],
after (18)). Let $p \ge 1$ and let $\alpha^*$ minimize $\sigma(\alpha) = -T'(\alpha)/\alpha^p$
over the feasible set of (14)-min. Then $\alpha^*$ is a root of $q$, of $c$, of $T'$ or of
$T' + \sigma_k X^p$, or $\alpha^* = \bar\alpha$. -/
theorem isRoot_of_isMinOn_interpFeasibleMin (hp : 1 ≤ p) {c : ℝ[X]} {σk : ℝ} {αbar : WithTop ℝ}
    (hα : α ∈ interpFeasibleMin T c p σk αbar)
    (hmin : IsMinOn (Subproblem.stationaryWeight T p) (interpFeasibleMin T c p σk αbar) α) :
    (Subproblem.persistenceTest T p).IsRoot α ∨ c.IsRoot α ∨ (derivative T).IsRoot α ∨
      (derivative T).eval α + σk * α ^ p = 0 ∨ (α : WithTop ℝ) = αbar := by
  by_contra hne
  simp only [not_or, IsRoot.def] at hne
  obtain ⟨hq0, hc0, hd0, hs0, hb0⟩ := hne
  obtain ⟨hα0, hq, hc, hd, hs, hb⟩ := hα
  have hev : ∀ᶠ y in 𝓝 α, y ∈ interpFeasibleMin T c p σk αbar := by
    have h1 : ∀ᶠ y in 𝓝 α, c.eval y < 0 :=
      (Polynomial.continuous _).continuousAt.eventually_lt continuousAt_const
        (lt_of_le_of_ne hc hc0)
    have h2 : ∀ᶠ y in 𝓝 α, (derivative T).eval y < 0 :=
      (Polynomial.continuous _).continuousAt.eventually_lt continuousAt_const
        (lt_of_le_of_ne hd hd0)
    have h3 : ∀ᶠ y in 𝓝 α, (derivative T).eval y + σk * y ^ p < 0 :=
      ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (lt_of_le_of_ne hs hs0)
    have h4 : ∀ᶠ y in 𝓝 α, 0 < (Subproblem.persistenceTest T p).eval y :=
      continuousAt_const.eventually_lt (Polynomial.continuous _).continuousAt
        (lt_of_le_of_ne hq (Ne.symm hq0))
    filter_upwards [h1, h2, h3, h4, lt_mem_nhds hα0,
      eventually_coe_le_of_lt (lt_of_le_of_ne hb hb0)] with y h1 h2 h3 h4 h5 h6
    exact ⟨h5, h4.le, h1.le, h2.le, h3.le, h6⟩
  obtain ⟨ε, hε, hF, hanti⟩ := exists_strictAntiOn_stationaryWeight hp hα0
    (lt_of_le_of_ne hq (Ne.symm hq0)) hev
  have hy : α + ε / 2 ∈ Ioo (α - ε) (α + ε) := ⟨by linarith, by linarith⟩
  have hαm : α ∈ Ioo (α - ε) (α + ε) := ⟨by linarith, by linarith⟩
  exact (hanti hαm hy (by linarith)).not_ge (hmin (hF _ hy))

/-- The optimum of the maximization problem (14) is at a root (§3.1 of [cartis2026efficient],
after (18)). Let $p \ge 1$ and let $\alpha^*$ maximize $\sigma(\alpha) = -T'(\alpha)/\alpha^p$
over the feasible set of (14)-max. Then $\alpha^*$ is a root of $q$, of $c$, of $T'$ or of
$T' + \sigma_k X^p$. -/
theorem isRoot_of_isMaxOn_interpFeasibleMax (hp : 1 ≤ p) {c : ℝ[X]} {σk : ℝ} {αbar : WithTop ℝ}
    (hα : α ∈ interpFeasibleMax T c p σk αbar)
    (hmax : IsMaxOn (Subproblem.stationaryWeight T p) (interpFeasibleMax T c p σk αbar) α) :
    (Subproblem.persistenceTest T p).IsRoot α ∨ c.IsRoot α ∨ (derivative T).IsRoot α ∨
      (derivative T).eval α + σk * α ^ p = 0 := by
  by_contra hne
  simp only [not_or, IsRoot.def] at hne
  obtain ⟨hq0, hc0, hd0, hs0⟩ := hne
  obtain ⟨hα0, hq, hc, hd, hs, hb⟩ := hα
  have hev : ∀ᶠ y in 𝓝 α, y < α → y ∈ interpFeasibleMax T c p σk αbar := by
    have h1 : ∀ᶠ y in 𝓝 α, c.eval y < 0 :=
      (Polynomial.continuous _).continuousAt.eventually_lt continuousAt_const
        (lt_of_le_of_ne hc hc0)
    have h2 : ∀ᶠ y in 𝓝 α, (derivative T).eval y < 0 :=
      (Polynomial.continuous _).continuousAt.eventually_lt continuousAt_const
        (lt_of_le_of_ne hd hd0)
    have h3 : ∀ᶠ y in 𝓝 α, 0 < (derivative T).eval y + σk * y ^ p :=
      continuousAt_const.eventually_lt (by fun_prop) (lt_of_le_of_ne hs (Ne.symm hs0))
    have h4 : ∀ᶠ y in 𝓝 α, 0 < (Subproblem.persistenceTest T p).eval y :=
      continuousAt_const.eventually_lt (Polynomial.continuous _).continuousAt
        (lt_of_le_of_ne hq (Ne.symm hq0))
    filter_upwards [h1, h2, h3, h4, lt_mem_nhds hα0] with y h1 h2 h3 h4 h5 hyα
    exact ⟨h5, h4.le, h1.le, h2.le, h3.le, (WithTop.coe_le_coe.2 hyα.le).trans hb⟩
  obtain ⟨ε, hε, hF, hanti⟩ := exists_strictAntiOn_stationaryWeight hp hα0
    (lt_of_le_of_ne hq (Ne.symm hq0)) hev
  have hy : α - ε / 2 ∈ Ioo (α - ε) (α + ε) := ⟨by linarith, by linarith⟩
  have hαm : α ∈ Ioo (α - ε) (α + ε) := ⟨by linarith, by linarith⟩
  exact (hanti hy hαm (by linarith)).not_ge (hmax (hF _ hy (by linarith)))

/-! ### Procedure 3.2 -/

/-- The parameters of **Procedure 3.2** of [cartis2026efficient]:
$0 < \eta_1 \le \eta_2 < 1$, $0 < \gamma_{\min} < \gamma_1 < 1 < \gamma_2 < \gamma_{\max}$,
$0 < \beta_{\mathrm{int}} < 1$, $\alpha_{\max} > 1$, $\chi_{\min} > 0$ and $\sigma_{\min} > 0$. -/
structure InterpParams where
  /-- The acceptance threshold $\eta_1$. -/
  η₁ : ℝ
  /-- The very-successful threshold $\eta_2$. -/
  η₂ : ℝ
  /-- The least decrease factor $\gamma_{\min}$. -/
  γmin : ℝ
  /-- The decrease factor $\gamma_1$. -/
  γ₁ : ℝ
  /-- The increase factor $\gamma_2$. -/
  γ₂ : ℝ
  /-- The greatest increase factor $\gamma_{\max}$. -/
  γmax : ℝ
  /-- The decrease factor $\beta$ of (10) and (11). -/
  βint : ℝ
  /-- The bound $\alpha_{\max}$ on the interpolated step length relative to $\|s_k\|$. -/
  αmax : ℝ
  /-- The threshold $\chi_{\min}$ on the model overestimation. -/
  χmin : ℝ
  /-- The lower bound $\sigma_{\min}$ on the weight. -/
  σmin : ℝ
  η₁_pos : 0 < η₁
  η₁_le_η₂ : η₁ ≤ η₂
  η₂_lt_one : η₂ < 1
  γmin_pos : 0 < γmin
  γmin_lt_γ₁ : γmin < γ₁
  γ₁_lt_one : γ₁ < 1
  one_lt_γ₂ : 1 < γ₂
  γ₂_lt_γmax : γ₂ < γmax
  βint_pos : 0 < βint
  βint_lt_one : βint < 1
  one_lt_αmax : 1 < αmax
  χmin_pos : 0 < χmin
  σmin_pos : 0 < σmin

/-- The decrease ratio of Procedure 3.1 of [cartis2026efficient] along the ray:
$$\rho = \frac{f_x - f_{xs}}{M_\sigma(0) - M_\sigma(\beta)},$$
the actual decrease over the decrease of the model along the ray (it is $0$ when the denominator
vanishes). -/
def interpRatio (T : ℝ[X]) (p : ℕ) (fx fxs β σ : ℝ) : ℝ :=
  (fx - fxs) / ((rayModelPoly T p σ).eval 0 - (rayModelPoly T p σ).eval β)

/-- The constraint polynomial of the extremely successful case of Procedure 3.2 of
[cartis2026efficient]: (16) if $f_{xs} \ge T(\beta)$, and (17) otherwise, with the decrease factor
$\beta_{\mathrm{int}}$ and $m_k(s_k) = M_\sigma(\beta)$. -/
def successfulConstraint (T : ℝ[X]) (p : ℕ) (βint fxs β σ : ℝ) : ℝ[X] :=
  if T.eval β ≤ fxs then
    successfulInterpConstraint T (interpPoly T p β fxs) p βint ((rayModelPoly T p σ).eval β - fxs)
  else successfulTaylorConstraint T p βint ((rayModelPoly T p σ).eval β - T.eval β)

/-- The optimal values of the minimization problem (14) of [cartis2026efficient]: the least
element, if any, of $\{\sigma(\alpha) \mid \alpha \in F\}$ for the feasible set $F$ of
`Optimization.interpFeasibleMin`. The set has at most one element. -/
def interpMinValue (T c : ℝ[X]) (p : ℕ) (σk : ℝ) (αbar : WithTop ℝ) : Set ℝ :=
  {σs | IsLeast (Subproblem.stationaryWeight T p '' interpFeasibleMin T c p σk αbar) σs}

/-- The optimal values of the maximization problem (14) of [cartis2026efficient] that are attained
at some $\alpha^* \le b$: the greatest element $\sigma^*$, if any, of
$\{\sigma(\alpha) \mid \alpha \in F\}$ for the feasible set $F$ of
`Optimization.interpFeasibleMax`, provided $\sigma^* = \sigma(\alpha^*)$ for some
$\alpha^* \in F$ with $\alpha^* \le b$. The set has at most one element. -/
def interpMaxValue (T c : ℝ[X]) (p : ℕ) (σk : ℝ) (αbar : WithTop ℝ) (b : ℝ) : Set ℝ :=
  {σs | IsGreatest (Subproblem.stationaryWeight T p '' interpFeasibleMax T c p σk αbar) σs ∧
    ∃ α ∈ interpFeasibleMax T c p σk αbar, α ≤ b ∧ Subproblem.stationaryWeight T p α = σs}

/-- The minimization problem (14) has at most one optimal value. -/
theorem interpMinValue_subsingleton (T c : ℝ[X]) (p : ℕ) (σk : ℝ) (αbar : WithTop ℝ) :
    (interpMinValue T c p σk αbar).Subsingleton :=
  fun _ h₁ _ h₂ => IsLeast.unique h₁ h₂

/-- The maximization problem (14) has at most one optimal value. -/
theorem interpMaxValue_subsingleton (T c : ℝ[X]) (p : ℕ) (σk : ℝ) (αbar : WithTop ℝ) (b : ℝ) :
    (interpMaxValue T c p σk αbar b).Subsingleton :=
  fun _ h₁ _ h₂ => IsGreatest.unique h₁.1 h₂.1

/-- The two alternatives "the value of a set with at most one element" and "the fallback when the
set is empty" determine a number. -/
theorem eq_of_subsingleton_or {S : Set ℝ} (hS : S.Subsingleton) {g : ℝ → ℝ} {a x y : ℝ}
    (hx : (∃ s ∈ S, x = g s) ∨ (S = ∅ ∧ x = a)) (hy : (∃ s ∈ S, y = g s) ∨ (S = ∅ ∧ y = a)) :
    x = y := by
  rcases hx with ⟨s, hs, rfl⟩ | ⟨hS₀, rfl⟩ <;> rcases hy with ⟨t, ht, rfl⟩ | ⟨hS₁, rfl⟩
  · rw [hS hs ht]
  · simp [hS₁] at hs
  · simp [hS₀] at ht
  · rfl

/-- The two alternatives "the value of a set" and "the fallback when the set is empty" can always
be met. -/
theorem exists_or_of_set (S : Set ℝ) (g : ℝ → ℝ) (a : ℝ) :
    ∃ x, (∃ s ∈ S, x = g s) ∨ (S = ∅ ∧ x = a) := by
  rcases S.eq_empty_or_nonempty with h | ⟨s, hs⟩
  · exact ⟨a, Or.inr ⟨h, rfl⟩⟩
  · exact ⟨g s, Or.inl ⟨s, hs, rfl⟩⟩

/-- **Procedure 3.2** of [cartis2026efficient] (the interpolation update), as a relation between
the data of one iteration along the ray, the decision `accept` and the new weight $\sigma'$. The
data are the Taylor expansion $T$ along the ray, the order $p$, the values $f_x = f(x_k)$ and
$f_{xs} = f(x_k + s_k)$, the step length $\beta = \|s_k\|$, the weight $\sigma = \sigma_k$ and
the bound $\bar\alpha$ of Remark 3 (`⊤` for Procedure 3.2 itself). With the ratio $\rho$ of
`Optimization.interpRatio`, the step is accepted if and only if $\rho \ge \eta_1$, and:
* if $\rho \ge 1$ (extremely successful), let $\chi = M_\sigma(\beta) - \max\{f_{xs},
  T(\beta)\}$. If $\chi \ge \chi_{\min}$ and (14)-max with the constraint
  `Optimization.successfulConstraint` has an optimal value $\sigma^*$ attained at some
  $\alpha^* \le \alpha_{\max}\beta$, then $\sigma' = \max\{\sigma^*, \sigma_{\min}\}$; if
  $\chi \ge \chi_{\min}$ and there is no such value, then
  $\sigma' = \max\{\gamma_{\min}\sigma, \sigma_{\min}\}$; if $\chi < \chi_{\min}$, then
  $\sigma' = \max\{\gamma_1\sigma, \sigma_{\min}\}$;
* if $\eta_2 \le \rho < 1$ (very successful), $\sigma' = \max\{\gamma_1\sigma, \sigma_{\min}\}$;
* if $\eta_1 \le \rho < \eta_2$ (successful), $\sigma' = \sigma$;
* if $0 \le \rho < \eta_1$ (unsuccessful), $\sigma' = \gamma_2\sigma$;
* if $\rho < 0$ (extremely unsuccessful) and (14)-min with the constraint (15) has an optimal
  value $\sigma^*$, then $\sigma' = \min\{\max\{\sigma^*, \gamma_2\sigma\}, \gamma_{\max}\sigma\}$;
  if it has none, $\sigma' = \gamma_2\sigma$.

The optimal values are `Optimization.interpMaxValue` and `Optimization.interpMinValue`. The
procedure determines the decision and the new weight uniquely
(`Optimization.exists_isInterpUpdate` and `Optimization.IsInterpUpdate.unique`). -/
def IsInterpUpdate (P : InterpParams) (T : ℝ[X]) (p : ℕ) (fx fxs β σ : ℝ) (αbar : WithTop ℝ)
    (accept : Bool) (σ' : ℝ) : Prop :=
  (accept = true ↔ P.η₁ ≤ interpRatio T p fx fxs β σ) ∧
    if 1 ≤ interpRatio T p fx fxs β σ then
      if P.χmin ≤ (rayModelPoly T p σ).eval β - max fxs (T.eval β) then
        (∃ σs ∈ interpMaxValue T (successfulConstraint T p P.βint fxs β σ) p σ αbar
            (P.αmax * β), σ' = max σs P.σmin) ∨
          (interpMaxValue T (successfulConstraint T p P.βint fxs β σ) p σ αbar (P.αmax * β) = ∅ ∧
            σ' = max (P.γmin * σ) P.σmin)
      else σ' = max (P.γ₁ * σ) P.σmin
    else if P.η₂ ≤ interpRatio T p fx fxs β σ then σ' = max (P.γ₁ * σ) P.σmin
    else if P.η₁ ≤ interpRatio T p fx fxs β σ then σ' = σ
    else if 0 ≤ interpRatio T p fx fxs β σ then σ' = P.γ₂ * σ
    else
      (∃ σs ∈ interpMinValue T (unsuccessfulConstraint T (interpPoly T p β fxs) p P.η₁) p σ αbar,
          σ' = min (max σs (P.γ₂ * σ)) (P.γmax * σ)) ∨
        (interpMinValue T (unsuccessfulConstraint T (interpPoly T p β fxs) p P.η₁) p σ αbar = ∅ ∧
          σ' = P.γ₂ * σ)

/-- Procedure 3.2 of [cartis2026efficient] always gives a decision and a new weight: for all data
there are a decision and a weight $\sigma'$ related to them by `Optimization.IsInterpUpdate`. -/
theorem exists_isInterpUpdate (P : InterpParams) (T : ℝ[X]) (p : ℕ) (fx fxs β σ : ℝ)
    (αbar : WithTop ℝ) : ∃ accept σ', IsInterpUpdate P T p fx fxs β σ αbar accept σ' := by
  refine ⟨decide (P.η₁ ≤ interpRatio T p fx fxs β σ), ?_⟩
  simp only [IsInterpUpdate, decide_eq_true_iff, true_and]
  split_ifs
  · exact exists_or_of_set _ _ _
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  · exact exists_or_of_set _ _ _

/-- Procedure 3.2 of [cartis2026efficient] determines the decision and the new weight: two
solutions of `Optimization.IsInterpUpdate` for the same data agree. -/
theorem IsInterpUpdate.unique {P : InterpParams} {fx fxs β : ℝ} {αbar : WithTop ℝ}
    {a₁ a₂ : Bool} {σ₁ σ₂ : ℝ} (h₁ : IsInterpUpdate P T p fx fxs β σ αbar a₁ σ₁)
    (h₂ : IsInterpUpdate P T p fx fxs β σ αbar a₂ σ₂) : a₁ = a₂ ∧ σ₁ = σ₂ := by
  refine ⟨Bool.eq_iff_iff.2 (h₁.1.trans h₂.1.symm), ?_⟩
  have h₁ := h₁.2
  have h₂ := h₂.2
  split_ifs at h₁ h₂
  · exact eq_of_subsingleton_or (interpMaxValue_subsingleton _ _ _ _ _ _) h₁ h₂
  · exact h₁.trans h₂.symm
  · exact h₁.trans h₂.symm
  · exact h₁.trans h₂.symm
  · exact h₁.trans h₂.symm
  · exact eq_of_subsingleton_or (interpMinValue_subsingleton _ _ _ _ _) h₁ h₂

/-- The bounds on the new weight of **Procedure 3.2** of [cartis2026efficient], which show that it
has the general structure of Procedure 3.1. Let $\sigma \ge \sigma_{\min}$ and let the decision and
$\sigma'$ be given by Procedure 3.2, with the ratio $\rho$ of `Optimization.interpRatio`. Then
1. $\sigma' \ge \sigma_{\min} > 0$;
2. if $\rho < 0$, then $\gamma_2\sigma \le \sigma' \le \gamma_{\max}\sigma$;
3. if $0 \le \rho < \eta_1$, then $\sigma' = \gamma_2\sigma$;
4. if $\eta_1 \le \rho < \eta_2$, then $\sigma' = \sigma$;
5. if $\eta_2 \le \rho < 1$, then $\sigma' = \max\{\gamma_1\sigma, \sigma_{\min}\}$. -/
theorem IsInterpUpdate.sigma_bounds {P : InterpParams} {fx fxs β : ℝ} {αbar : WithTop ℝ}
    {accept : Bool} {σ' : ℝ} (h : IsInterpUpdate P T p fx fxs β σ αbar accept σ')
    (hσ : P.σmin ≤ σ) :
    P.σmin ≤ σ' ∧ 0 < σ' ∧
      (interpRatio T p fx fxs β σ < 0 → P.γ₂ * σ ≤ σ' ∧ σ' ≤ P.γmax * σ) ∧
      (0 ≤ interpRatio T p fx fxs β σ → interpRatio T p fx fxs β σ < P.η₁ → σ' = P.γ₂ * σ) ∧
      (P.η₁ ≤ interpRatio T p fx fxs β σ → interpRatio T p fx fxs β σ < P.η₂ → σ' = σ) ∧
      (P.η₂ ≤ interpRatio T p fx fxs β σ → interpRatio T p fx fxs β σ < 1 →
        σ' = max (P.γ₁ * σ) P.σmin) := by
  have hσ₀ : 0 < σ := P.σmin_pos.trans_le hσ
  have hγ₂ : σ ≤ P.γ₂ * σ := le_mul_of_one_le_left hσ₀.le P.one_lt_γ₂.le
  have hγmax : P.γ₂ * σ ≤ P.γmax * σ := mul_le_mul_of_nonneg_right P.γ₂_lt_γmax.le hσ₀.le
  have h12 := P.η₁_le_η₂
  have h2 := P.η₂_lt_one
  have h1 := P.η₁_pos
  have hmin := P.σmin_pos
  have h := h.2
  set ρ := interpRatio T p fx fxs β σ
  split_ifs at h with hρ1 hχ hρ2 hρ3 hρ4
  · have hσ' : P.σmin ≤ σ' := by
      rcases h with ⟨σs, -, rfl⟩ | ⟨-, rfl⟩ <;> exact le_max_right _ _
    refine ⟨hσ', by linarith, ?_, ?_, ?_, ?_⟩ <;> intros <;> linarith
  · subst h
    refine ⟨le_max_right _ _, by linarith [le_max_right (P.γ₁ * σ) P.σmin], ?_, ?_, ?_, ?_⟩ <;>
      intros <;> linarith
  · subst h
    refine ⟨le_max_right _ _, by linarith [le_max_right (P.γ₁ * σ) P.σmin], ?_, ?_, ?_,
      fun _ _ => rfl⟩ <;> intros <;> linarith
  · subst h
    refine ⟨hσ, hσ₀, ?_, ?_, fun _ _ => rfl, ?_⟩ <;> intros <;> linarith
  · subst h
    refine ⟨by linarith, by linarith, ?_, fun _ _ => rfl, ?_, ?_⟩ <;> intros <;> linarith
  · have hlo : P.γ₂ * σ ≤ σ' := by
      rcases h with ⟨σs, -, rfl⟩ | ⟨-, rfl⟩
      · exact le_min (le_max_right _ _) hγmax
      · exact le_rfl
    have hhi : σ' ≤ P.γmax * σ := by
      rcases h with ⟨σs, -, rfl⟩ | ⟨-, rfl⟩
      · exact min_le_right _ _
      · exact hγmax
    refine ⟨by linarith, by linarith, fun _ => ⟨hlo, hhi⟩, ?_, ?_, ?_⟩ <;> intros <;> linarith

end Optimization

end
