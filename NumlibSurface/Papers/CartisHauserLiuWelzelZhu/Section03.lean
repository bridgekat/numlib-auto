/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Optimization.ModelBased.InterpolationUpdate
import NumlibSurface.Papers.CartisHauserLiuWelzelZhu.Section01

/-!
# Cartis, Hauser, Liu, Welzel and Zhu, Section 3: an interpolation-based update for ARp

Section 3 of [cartis2026efficient] extends the interpolation-based update of the regularization
weight of Gould, Porcelli and Toint [gould2012updating] from ARC to AR$p$. All functions are
restricted to the ray through the step $s_k$: the Taylor expansion $t_\to$ and the model
$m_{\to,\sigma}$ along the ray (5), and the polynomial $p_f$ of degree $p + 1$ that interpolates
$f$ along the ray ((6)–(7)). The update of the weight in the extremely successful and extremely
unsuccessful cases (Procedure 3.1) solves the problems (12) over $(\alpha, \sigma)$, which reduce
by (13) to the problems (14) over $\alpha$ with the polynomial constraints (15)–(17). By (18) the
objective is monotone on the feasible set, so an optimum is at a root of a constraint polynomial.
Procedure 3.2 adds the safeguards of [gould2012updating].

The proofs specialize `Numlib.Optimization.ModelBased.InterpolationUpdate` to the Taylor expansion
along the ray, $t_\to = $ `(ftaylorSeries ℝ f x_k).taylorRayPoly p (‖s_k‖⁻¹ • s_k)`.

## Main definitions

* (5), `CartisHauserLiuWelzelZhu.eq_5` and `CartisHauserLiuWelzelZhu.eq_5_model`: the Taylor
  expansion $t_\to$ and the model $m_{\to,\sigma}$ along the ray.
* Procedure 3.1, `CartisHauserLiuWelzelZhu.procedure_3_1`: the general structure of the
  interpolation update.
* Procedure 3.2, `CartisHauserLiuWelzelZhu.procedure_3_2`: the interpolation update.
* Table 1, AR$p$-Interp, `CartisHauserLiuWelzelZhu.ARpInterp`.

## Main results

* (5), `CartisHauserLiuWelzelZhu.eq_5_spec`: $t_\to$ and $m_{\to,\sigma}$ are the restrictions of
  (1) and (2) to the ray.
* (6)–(7), `CartisHauserLiuWelzelZhu.eq_6_7`: the interpolating polynomial, its explicit form and
  its uniqueness; `CartisHauserLiuWelzelZhu.eq_6_7_unbounded`: the second scenario of §3.1.
* §3.1, `CartisHauserLiuWelzelZhu.model_decrease_lt_taylor_decrease`: the model decrease is
  smaller than the Taylor decrease.
* (12)–(14), `CartisHauserLiuWelzelZhu.eq_12_14`: the reduction of (12) to (14).
* (9)–(11) and (15)–(17), `CartisHauserLiuWelzelZhu.eq_15_17`: the polynomial form of the
  constraints.
* (18), `CartisHauserLiuWelzelZhu.eq_18`: the derivative of the objective of (14).
* §3.1 after (18), `CartisHauserLiuWelzelZhu.optimum_at_root`: an optimum of (14) is at a root of
  a constraint polynomial, and the objective blows up at $0$.
* Procedures 3.1 and 3.2, `CartisHauserLiuWelzelZhu.procedure_3_2_sigma_bounds`: Procedure 3.2
  has the structure of Procedure 3.1, with bounds on the new weight.
* Footnote 10, `CartisHauserLiuWelzelZhu.footnote_10`: for $p = 2$ the model along the ray has at
  most one local minimizer $\alpha > 0$, and exactly one along a descent direction.

## Conventions

* The step is $s_k \ne 0$, the unit direction is $u = s_k/\|s_k\|$, which is `‖s‖⁻¹ • s`, and
  the step length is $\|s_k\|$. The order is $p \ge 1$ where (13) is used (the source has
  $p \ge 2$).
* The decrease factor $\beta$ of (10)–(11) and of Procedure 3.2 is `βint`
  (`Optimization.InterpParams.βint`).

## Deviations from the source

* (17) (typo). The printed $\frac{1}{p+1} t_\to'(\alpha)\alpha - \beta(m_k(s_k) - t_k(s_k))
  \le 0$ has the wrong sign; the statement uses $-\frac{1}{p+1} t_\to'(\alpha)\alpha$. See
  `CartisHauserLiuWelzelZhu.eq_15_17`.
* (9) ⇔ (15) (reading). (9) is a ratio; the equivalence assumes that its denominator
  $m_{\to,\sigma}(0) - m_{\to,\sigma}(\alpha)$ is positive. See
  `CartisHauserLiuWelzelZhu.eq_15_17`.
* Footnote 10 (reading). "Exactly one local minimizer $\alpha > 0$" for $p = 2$ is read as "at
  most one, and exactly one when $t_\to'(0) < 0$". See `CartisHauserLiuWelzelZhu.footnote_10`.
* Procedure 3.2 (reading). "$(\alpha^*, \sigma^*)$ from (14)" is read through the optimal value
  $\sigma^*$ and "$\alpha^* \le \alpha_{\max}\|s_k\|$ for some optimal $\alpha^*$". See
  `CartisHauserLiuWelzelZhu.procedure_3_2`.

## Not formalized

* (S1)–(S3) are design principles, not mathematical claims.
* Footnote 9 and the claim of §3.1 that only Procedure 1.2 is known to give the optimal complexity
  for $p \ge 3$ are statements about the literature.
* §3.2 is numerical.
-/

open Set Filter Topology Polynomial
open scoped Nat

noncomputable section

namespace CartisHauserLiuWelzelZhu

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ### The functions along the ray -/

/-- **Equation (5)** of [cartis2026efficient], the Taylor expansion along the ray. For
$f : E \to \mathbb{R}$, an order $p$, a point $x_k$ and a step $s_k$,
$$t_\to(\alpha) = t^p_{x_k}(\alpha s_k/\|s_k\|),$$
as a polynomial in $\alpha$ of degree at most $p$.

It is `FormalMultilinearSeries.taylorRayPoly` of the jet `ftaylorSeries ℝ f x_k` in the direction
`‖s‖⁻¹ • s`; its values are those of (1) on the ray (`CartisHauserLiuWelzelZhu.eq_5_spec`). -/
def eq_5 (f : E → ℝ) (p : ℕ) (x s : E) : ℝ[X] :=
  (ftaylorSeries ℝ f x).taylorRayPoly p (‖s‖⁻¹ • s)

/-- **Equation (5)** of [cartis2026efficient], the model along the ray:
$$m_{\to,\sigma}(\alpha) = t_\to(\alpha) + \frac{\sigma}{p+1}\alpha^{p+1},$$
a polynomial in $\alpha$. For $\alpha \ge 0$ and $s_k \ne 0$ its value is
$m^p_{x_k,\sigma}(\alpha s_k/\|s_k\|)$ (`CartisHauserLiuWelzelZhu.eq_5_spec`).

It is `Optimization.rayModelPoly` of `CartisHauserLiuWelzelZhu.eq_5`. -/
def eq_5_model (f : E → ℝ) (p : ℕ) (x s : E) (σ : ℝ) : ℝ[X] :=
  Optimization.rayModelPoly (eq_5 f p x s) p σ

omit [FiniteDimensional ℝ E] in
/-- The unit direction rescaled by the step length is the step: $\|s\| (s/\|s\|) = s$ for
$s \ne 0$. -/
theorem norm_smul_inv_norm_smul {s : E} (hs : s ≠ 0) : ‖s‖ • (‖s‖⁻¹ • s) = s := by
  rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hs), one_smul]

omit [FiniteDimensional ℝ E] in
/-- The unit direction has norm $1$: $\|s/\|s\|\| = 1$ for $s \ne 0$. -/
theorem norm_inv_norm_smul {s : E} (hs : s ≠ 0) : ‖‖s‖⁻¹ • s‖ = 1 := by
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hs)]

omit [FiniteDimensional ℝ E] in
/-- **Equation (5)** of [cartis2026efficient]. Let $f : E \to \mathbb{R}$, $p \in \mathbb{N}$,
$x_k \in E$ and $s_k \ne 0$, with $u = s_k/\|s_k\|$. Then
1. $t_\to(\alpha) = t^p_{x_k}(\alpha u)$ for every $\alpha \in \mathbb{R}$;
2. $m_{\to,\sigma}(\alpha) = m^p_{x_k,\sigma}(\alpha u)$ for every $\alpha \ge 0$ and every
   $\sigma$;
3. in particular $t_\to(0) = f(x_k)$, $t_\to(\|s_k\|) = t_k(s_k)$,
   $m_{\to,\sigma}(0) = m_k(0)$ and $m_{\to,\sigma}(\|s_k\|) = m_k(s_k)$. -/
theorem eq_5_spec (f : E → ℝ) (p : ℕ) (x : E) {s : E} (hs : s ≠ 0) :
    (∀ α : ℝ, (eq_5 f p x s).eval α = eq_1 f p x (α • (‖s‖⁻¹ • s))) ∧
      (∀ σ α : ℝ, 0 ≤ α → (eq_5_model f p x s σ).eval α = eq_2 f p x σ (α • (‖s‖⁻¹ • s))) ∧
      (eq_5 f p x s).eval 0 = f x ∧ (eq_5 f p x s).eval ‖s‖ = eq_1 f p x s ∧
      (∀ σ : ℝ, (eq_5_model f p x s σ).eval 0 = eq_2 f p x σ 0) ∧
      ∀ σ : ℝ, (eq_5_model f p x s σ).eval ‖s‖ = eq_2 f p x σ s := by
  have h1 : ∀ α : ℝ, (eq_5 f p x s).eval α = eq_1 f p x (α • (‖s‖⁻¹ • s)) := fun α =>
    FormalMultilinearSeries.eval_taylorRayPoly _ _ _ _
  have h2 : ∀ σ α : ℝ, 0 ≤ α → (eq_5_model f p x s σ).eval α =
      eq_2 f p x σ (α • (‖s‖⁻¹ • s)) := fun σ α hα =>
    Optimization.eval_rayModelPoly_taylorRayPoly _ (norm_inv_norm_smul hs) hα
  refine ⟨h1, h2, ?_, ?_, fun σ => ?_, fun σ => ?_⟩
  · rw [h1, zero_smul]
    exact taylorPolynomial_zero_right f p x
  · rw [h1, norm_smul_inv_norm_smul hs]
  · rw [h2 σ 0 le_rfl, zero_smul]
  · rw [h2 σ _ (norm_nonneg s), norm_smul_inv_norm_smul hs]

/-! ### The interpolating polynomial -/

omit [FiniteDimensional ℝ E] in
/-- The derivatives at $0$ of the Taylor expansion along the ray: for $j \le p$,
$t_\to^{(j)}(0) = \nabla^j f(x_k)[s_k/\|s_k\|]^j$. -/
theorem eval_zero_iterate_derivative_eq_5 (f : E → ℝ) {p j : ℕ} (hj : j ≤ p) (x s : E) :
    (derivative^[j] (eq_5 f p x s)).eval 0 = iteratedFDeriv ℝ j f x (fun _ => ‖s‖⁻¹ • s) := by
  rw [Optimization.eval_zero_iterate_derivative, eq_5,
    FormalMultilinearSeries.coeff_taylorRayPoly]
  simp only [hj, ↓reduceIte]
  rw [← mul_assoc, mul_inv_cancel₀ (by positivity : (j ! : ℝ) ≠ 0), one_mul]
  rfl

omit [FiniteDimensional ℝ E] in
/-- The expansion of the Taylor expansion along the ray:
$t_\to(\alpha) = f(x_k) + \sum_{j=1}^p \frac{1}{j!}\nabla^j f(x_k)[u]^j \alpha^j$. -/
theorem eval_eq_5 (f : E → ℝ) (p : ℕ) (x s : E) (α : ℝ) :
    (eq_5 f p x s).eval α = f x + ∑ j ∈ Finset.Icc 1 p,
      (j ! : ℝ)⁻¹ * iteratedFDeriv ℝ j f x (fun _ => ‖s‖⁻¹ • s) * α ^ j := by
  rw [eq_5, eval_eq_sum_range' (Nat.lt_succ_of_le
    (FormalMultilinearSeries.natDegree_taylorRayPoly_le _ _ _)), Finset.range_eq_Ico,
    Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos p)]
  congr 1
  · rw [FormalMultilinearSeries.coeff_taylorRayPoly]
    simp [ftaylorSeries]
  · refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_Icc] at hj
    rw [FormalMultilinearSeries.coeff_taylorRayPoly]
    simp only [show j ≤ p by omega, ↓reduceIte]
    rfl

omit [FiniteDimensional ℝ E] in
/-- **Equations (6)–(7)** of [cartis2026efficient]. Let $f : E \to \mathbb{R}$, $p \in \mathbb{N}$,
$x_k \in E$ and $s_k \ne 0$, with $u = s_k/\|s_k\|$, and let
$p_f = $ `Optimization.interpPoly t_→ p ‖s_k‖ (f (x_k + s_k))`. Then
1. $p_f$ has degree at most $p + 1$ and satisfies (6): $p_f(0) = f(x_k)$,
   $p_f^{(j)}(0) = \nabla^j f(x_k)[u]^j$ for $1 \le j \le p$, and
   $p_f(\|s_k\|) = f(x_k + s_k)$;
2. it is the only polynomial of degree at most $p + 1$ that satisfies (6);
3. it has the explicit form (7):
   $$p_f(\alpha) = f(x_k) + \sum_{j=1}^p \frac{1}{j!}\nabla^j f(x_k)[u]^j\alpha^j +
     \frac{f(x_k + s_k) - t_k(s_k)}{\|s_k\|^{p+1}}\alpha^{p+1}.$$ -/
theorem eq_6_7 (f : E → ℝ) (p : ℕ) (x : E) {s : E} (hs : s ≠ 0) :
    let pf := Optimization.interpPoly (eq_5 f p x s) p ‖s‖ (f (x + s))
    (pf.natDegree ≤ p + 1 ∧ pf.eval 0 = f x ∧
      (∀ j, 1 ≤ j → j ≤ p →
        (derivative^[j] pf).eval 0 = iteratedFDeriv ℝ j f x (fun _ => ‖s‖⁻¹ • s)) ∧
      pf.eval ‖s‖ = f (x + s)) ∧
    (∀ Q : ℝ[X], Q.natDegree ≤ p + 1 → Q.eval 0 = f x →
      (∀ j, 1 ≤ j → j ≤ p →
        (derivative^[j] Q).eval 0 = iteratedFDeriv ℝ j f x (fun _ => ‖s‖⁻¹ • s)) →
      Q.eval ‖s‖ = f (x + s) → Q = pf) ∧
    ∀ α : ℝ, pf.eval α = f x + ∑ j ∈ Finset.Icc 1 p,
        (j ! : ℝ)⁻¹ * iteratedFDeriv ℝ j f x (fun _ => ‖s‖⁻¹ • s) * α ^ j +
      (f (x + s) - eq_1 f p x s) / ‖s‖ ^ (p + 1) * α ^ (p + 1) := by
  intro pf
  have hT := FormalMultilinearSeries.natDegree_taylorRayPoly_le (ftaylorSeries ℝ f x) p
    (‖s‖⁻¹ • s)
  have hβ : ‖s‖ ≠ 0 := norm_ne_zero_iff.2 hs
  obtain ⟨hdeg, hjet, hval, huniq⟩ := Optimization.interpPoly_spec hT hβ (f (x + s))
  have h0 := (eq_5_spec f p x hs).2.2.1
  have hjet_iff : ∀ Q : ℝ[X], (Q.eval 0 = f x ∧ ∀ j, 1 ≤ j → j ≤ p →
      (derivative^[j] Q).eval 0 = iteratedFDeriv ℝ j f x (fun _ => ‖s‖⁻¹ • s)) ↔
      ∀ j ≤ p, (derivative^[j] Q).eval 0 = (derivative^[j] (eq_5 f p x s)).eval 0 := by
    intro Q
    constructor
    · rintro ⟨hQ0, hQj⟩ j hj
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · simpa [h0] using hQ0
      · rw [hQj j hj0 hj, eval_zero_iterate_derivative_eq_5 f hj]
    · intro h
      refine ⟨by simpa [h0] using h 0 (Nat.zero_le p), fun j _ hj => ?_⟩
      rw [h j hj, eval_zero_iterate_derivative_eq_5 f hj]
  obtain ⟨hpf0, hpfj⟩ := (hjet_iff pf).2 hjet
  refine ⟨⟨hdeg, hpf0, hpfj, hval⟩, fun Q hQ hQ0 hQj hQβ =>
    huniq Q hQ ((hjet_iff Q).1 ⟨hQ0, hQj⟩) hQβ, fun α => ?_⟩
  rw [Optimization.eval_interpPoly, eval_eq_5, (eq_5_spec f p x hs).2.2.2.1]

omit [FiniteDimensional ℝ E] in
/-- The second scenario of §3.1 of [cartis2026efficient]. Let $s_k \ne 0$. If
$f(x_k + s_k) < t_k(s_k)$, the leading coefficient of the interpolating polynomial $p_f$ is
negative, and $p_f$ is not bounded below on $(0, \infty)$. -/
theorem eq_6_7_unbounded (f : E → ℝ) (p : ℕ) (x : E) {s : E} (hs : s ≠ 0)
    (h : f (x + s) < eq_1 f p x s) :
    (Optimization.interpPoly (eq_5 f p x s) p ‖s‖ (f (x + s))).coeff (p + 1) < 0 ∧
      ∀ M : ℝ, ∃ α > 0,
        (Optimization.interpPoly (eq_5 f p x s) p ‖s‖ (f (x + s))).eval α < M := by
  refine Optimization.interpPoly_unbounded
    (FormalMultilinearSeries.natDegree_taylorRayPoly_le _ _ _) (norm_pos_iff.2 hs) ?_
  have h' := (eq_5_spec f p x hs).2.2.2.1
  rw [eq_5] at h'
  rwa [h']

omit [FiniteDimensional ℝ E] in
/-- **Section 3.1** of [cartis2026efficient], comparison of the decreases. Let $s \ne 0$ and
$\sigma > 0$. The decrease of the model (2) is the decrease of the Taylor expansion (1) minus the
regularization term, and so it is strictly smaller:
$$m_k(0) - m_k(s) = (t_k(0) - t_k(s)) - \frac{\sigma}{p+1}\|s\|^{p+1} < t_k(0) - t_k(s).$$ -/
theorem model_decrease_lt_taylor_decrease (f : E → ℝ) (p : ℕ) (x : E) {σ : ℝ} (hσ : 0 < σ)
    {s : E} (hs : s ≠ 0) :
    eq_2 f p x σ 0 - eq_2 f p x σ s =
        (eq_1 f p x 0 - eq_1 f p x s) - σ / (p + 1) * ‖s‖ ^ (p + 1) ∧
      eq_2 f p x σ 0 - eq_2 f p x σ s < eq_1 f p x 0 - eq_1 f p x s := by
  have hpos : 0 < σ / (p + 1) * ‖s‖ ^ (p + 1) := by
    have := norm_pos_iff.2 hs
    positivity
  have heq : eq_2 f p x σ 0 - eq_2 f p x σ s =
      (eq_1 f p x 0 - eq_1 f p x s) - σ / (p + 1) * ‖s‖ ^ (p + 1) := by
    simp only [eq_2, Subproblem.regularized_def, norm_zero]
    ring
  exact ⟨heq, by linarith⟩

/-! ### Procedure 3.1 and the problems (12)–(14) -/

/-- **Procedure 3.1** of [cartis2026efficient] (general structure of the interpolation update), as
a relation between the data $(x_k, \sigma_k, s_k)$ of an iteration and $(x_{k+1}, \sigma_{k+1})$.
With $\delta^{\mathrm{pred}} = m_k(0) - m_k(s_k)$ and
$\rho_k = (f(x_k) - f(x_k + s_k))/\delta^{\mathrm{pred}}$ (`Optimization.reductionRatio`):
* if $\rho_k \ge 1$ (extremely successful), $x_{k+1} = x_k + s_k$ and $\sigma_{k+1} > 0$ is
  determined by interpolation;
* if $\eta_2 \le \rho_k < 1$ (very successful), $x_{k+1} = x_k + s_k$ and
  $\sigma_{k+1} = \max\{\gamma_1\sigma_k, \sigma_{\min}\}$;
* if $\eta_1 \le \rho_k < \eta_2$ (successful), $x_{k+1} = x_k + s_k$ and $\sigma_{k+1} = \sigma_k$;
* if $0 \le \rho_k < \eta_1$ (unsuccessful), $x_{k+1} = x_k$ and $\sigma_{k+1} = \gamma_2\sigma_k$;
* if $\rho_k < 0$ (extremely unsuccessful), $x_{k+1} = x_k$ and $\sigma_{k+1} > 0$ is determined
  by interpolation.

The interpolation is left unspecified: any positive weight is allowed in the two extreme cases.
The parameters are those of Procedure 1.2 (`CartisHauserLiuWelzelZhu.SimpleParams`). -/
def procedure_3_1 (P : SimpleParams) (f : E → ℝ) (p : ℕ) (x : E) (σ : ℝ) (s x' : E)
    (σ' : ℝ) : Prop :=
  let ρ := Optimization.reductionRatio f x s (eq_2 f p x σ 0 - eq_2 f p x σ s)
  if 1 ≤ ρ then x' = x + s ∧ 0 < σ'
  else if P.η₂ ≤ ρ then x' = x + s ∧ σ' = max (P.γ₁ * σ) P.σmin
  else if P.η₁ ≤ ρ then x' = x + s ∧ σ' = σ
  else if 0 ≤ ρ then x' = x ∧ σ' = P.γ₂ * σ
  else x' = x ∧ 0 < σ'

omit [FiniteDimensional ℝ E] in
/-- **(12)–(14)** of [cartis2026efficient]. Let $p \ge 1$, $s_k \in E$, $\alpha > 0$,
$\sigma, \sigma_k \in \mathbb{R}$ and let $c : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$ be a
constraint. With $t_\to$ and $m_{\to,\sigma}$ as in (5):
1. (left problem) $m_{\to,\sigma}'(\alpha) = 0$, $m_{\to,\sigma}''(\alpha) \ge 0$,
   $c(\alpha, \sigma) \le 0$, $\sigma \ge 0$ and $\sigma \ge \sigma_k$ hold if and only if
   $\sigma = -t_\to'(\alpha)/\alpha^p$ ((13)) and $\alpha$ is feasible for (14)-min:
   $t_\to''(\alpha)\alpha - p t_\to'(\alpha) \ge 0$, $c(\alpha, \sigma) \le 0$,
   $t_\to'(\alpha) \le 0$ and $t_\to'(\alpha) + \sigma_k\alpha^p \le 0$;
2. (right problem) the same with $\sigma \le \sigma_k$ and
   $t_\to'(\alpha) + \sigma_k\alpha^p \ge 0$. -/
theorem eq_12_14 (f : E → ℝ) {p : ℕ} (hp : 1 ≤ p) (x s : E) {α σ σk : ℝ} (hα : 0 < α)
    (c : ℝ → ℝ → ℝ) :
    let t := eq_5 f p x s
    (((derivative (eq_5_model f p x s σ)).eval α = 0 ∧
        0 ≤ (derivative (derivative (eq_5_model f p x s σ))).eval α ∧ c α σ ≤ 0 ∧ 0 ≤ σ ∧
        σk ≤ σ) ↔
      (σ = -(derivative t).eval α / α ^ p ∧
        0 ≤ (derivative (derivative t)).eval α * α - p * (derivative t).eval α ∧
        c α σ ≤ 0 ∧ (derivative t).eval α ≤ 0 ∧ (derivative t).eval α + σk * α ^ p ≤ 0)) ∧
    (((derivative (eq_5_model f p x s σ)).eval α = 0 ∧
        0 ≤ (derivative (derivative (eq_5_model f p x s σ))).eval α ∧ c α σ ≤ 0 ∧ 0 ≤ σ ∧
        σ ≤ σk) ↔
      (σ = -(derivative t).eval α / α ^ p ∧
        0 ≤ (derivative (derivative t)).eval α * α - p * (derivative t).eval α ∧
        c α σ ≤ 0 ∧ (derivative t).eval α ≤ 0 ∧ 0 ≤ (derivative t).eval α + σk * α ^ p)) := by
  intro t
  have hW := Subproblem.stationaryWeight_of_pos (t := t) hp hα
  have hq := Optimization.eval_persistenceTest t p α
  refine ⟨(Optimization.interpProblem_min_iff hp hα c).trans ?_,
    (Optimization.interpProblem_max_iff hp hα c).trans ?_⟩ <;>
  · rw [hW, hq, mul_comm α]
    constructor
    · rintro ⟨rfl, h⟩
      exact ⟨rfl, h⟩
    · rintro ⟨rfl, h⟩
      exact ⟨rfl, h⟩

omit [FiniteDimensional ℝ E] in
/-- **(8)–(11) ⇔ (15)–(17)** of [cartis2026efficient]. Let $p \ge 1$, $s_k \ne 0$, $\alpha > 0$,
$\sigma_k, \eta_1, \beta \in \mathbb{R}$, and let $\sigma = -t_\to'(\alpha)/\alpha^p$ be the
weight (13) for which $\alpha$ is stationary. Let $p_f$ be the interpolating polynomial (7). Then
1. $m_{\to,\sigma}(\alpha) = t_\to(\alpha) - \frac{1}{p+1} t_\to'(\alpha)\alpha$;
2. if $m_{\to,\sigma}(0) - m_{\to,\sigma}(\alpha) > 0$, then (9),
   $$\frac{p_f(0) - p_f(\alpha)}{m_{\to,\sigma}(0) - m_{\to,\sigma}(\alpha)} \ge \eta_1,$$
   is equivalent to (15),
   $\eta_1(t_\to(0) - t_\to(\alpha) + \frac{1}{p+1}t_\to'(\alpha)\alpha) - (p_f(0) - p_f(\alpha))
   \le 0$;
3. (10), $m_{\to,\sigma}(\alpha) - p_f(\alpha) \le \beta(m_{\to,\sigma_k}(\|s_k\|) -
   p_f(\|s_k\|))$, is equivalent to (16),
   $t_\to(\alpha) - \frac{1}{p+1}t_\to'(\alpha)\alpha - p_f(\alpha) - \beta(m_k(s_k) -
   f(x_k + s_k)) \le 0$, and $m_{\to,\sigma_k}(\|s_k\|) - p_f(\|s_k\|) = m_k(s_k) -
   f(x_k + s_k)$;
4. (11), $m_{\to,\sigma}(\alpha) - t_\to(\alpha) \le \beta(m_{\to,\sigma_k}(\|s_k\|) -
   t_\to(\|s_k\|))$, is equivalent to the corrected (17),
   $-\frac{1}{p+1}t_\to'(\alpha)\alpha - \beta(m_k(s_k) - t_k(s_k)) \le 0$, and
   $m_{\to,\sigma_k}(\|s_k\|) - t_\to(\|s_k\|) = m_k(s_k) - t_k(s_k)$.

**Typo.** The source prints (17) as $\frac{1}{p+1}t_\to'(\alpha)\alpha - \beta(m_k(s_k) -
t_k(s_k)) \le 0$. At a stationary point $m_{\to,\sigma}(\alpha) - t_\to(\alpha) =
\frac{\sigma}{p+1}\alpha^{p+1} = -\frac{1}{p+1}t_\to'(\alpha)\alpha$, so (11) gives the sign used
here. Since $m_k(s_k) - t_k(s_k) = \frac{\sigma_k}{p+1}\|s_k\|^{p+1} \ge 0$, with the printed
sign the constraint would hold at every $\alpha$ with $t_\to'(\alpha) \le 0$, so it would not
constrain (14).

**Reading.** (9) is a ratio, and the equivalence with (15) needs its denominator
$m_{\to,\sigma}(0) - m_{\to,\sigma}(\alpha)$ to be positive (a model decrease), which is assumed
in item 2.

The polynomials (15)–(17) are `Optimization.unsuccessfulConstraint`,
`Optimization.successfulInterpConstraint` and `Optimization.successfulTaylorConstraint`. -/
theorem eq_15_17 (f : E → ℝ) {p : ℕ} (hp : 1 ≤ p) (x : E) {s : E} (hs : s ≠ 0) {α : ℝ}
    (hα : 0 < α) (σk η₁ βint : ℝ) :
    let t := eq_5 f p x s
    let σ := -(derivative t).eval α / α ^ p
    let pf := Optimization.interpPoly t p ‖s‖ (f (x + s))
    (eq_5_model f p x s σ).eval α = t.eval α - (derivative t).eval α * α / (p + 1) ∧
    (0 < (eq_5_model f p x s σ).eval 0 - (eq_5_model f p x s σ).eval α →
      (η₁ ≤ (pf.eval 0 - pf.eval α) /
          ((eq_5_model f p x s σ).eval 0 - (eq_5_model f p x s σ).eval α) ↔
        η₁ * (t.eval 0 - t.eval α + (derivative t).eval α * α / (p + 1)) -
          (pf.eval 0 - pf.eval α) ≤ 0)) ∧
    ((eq_5_model f p x s σ).eval α - pf.eval α ≤
        βint * ((eq_5_model f p x s σk).eval ‖s‖ - pf.eval ‖s‖) ↔
      t.eval α - (derivative t).eval α * α / (p + 1) - pf.eval α -
        βint * (eq_2 f p x σk s - f (x + s)) ≤ 0) ∧
    (eq_5_model f p x s σk).eval ‖s‖ - pf.eval ‖s‖ = eq_2 f p x σk s - f (x + s) ∧
    ((eq_5_model f p x s σ).eval α - t.eval α ≤
        βint * ((eq_5_model f p x s σk).eval ‖s‖ - t.eval ‖s‖) ↔
      -((derivative t).eval α * α / (p + 1)) - βint * (eq_2 f p x σk s - eq_1 f p x s) ≤ 0) ∧
    (eq_5_model f p x s σk).eval ‖s‖ - t.eval ‖s‖ = eq_2 f p x σk s - eq_1 f p x s := by
  intro t σ pf
  have hW : σ = Subproblem.stationaryWeight t p α :=
    (Subproblem.stationaryWeight_of_pos (t := t) hp hα).symm
  have hM : (eq_5_model f p x s σ).eval α = t.eval α - (derivative t).eval α * α / (p + 1) := by
    rw [eq_5_model, hW]
    exact (Optimization.eval_rayModelPoly_stationaryWeight (σ := 0) hp hα).2.2.1
  have hpfβ : pf.eval ‖s‖ = f (x + s) :=
    Optimization.eval_interpPoly_self (norm_ne_zero_iff.2 hs) _
  have hmk : (eq_5_model f p x s σk).eval ‖s‖ = eq_2 f p x σk s :=
    (eq_5_spec f p x hs).2.2.2.2.2 σk
  have htk : t.eval ‖s‖ = eq_1 f p x s := (eq_5_spec f p x hs).2.2.2.1
  have hM0 : (eq_5_model f p x s σ).eval 0 = t.eval 0 := by
    simp [eq_5_model, t]
  refine ⟨hM, fun hpos => ?_, ?_, by rw [hmk, hpfβ], ?_, by rw [hmk, htk]⟩
  · rw [le_div_iff₀ hpos, hM0, hM]
    constructor <;> intro h' <;> linarith
  · rw [hmk, hpfβ, hM]
    constructor <;> intro h' <;> linarith
  · rw [hmk, htk, hM]
    constructor <;> intro h' <;> linarith

omit [FiniteDimensional ℝ E] in
/-- **Equation (18)** of [cartis2026efficient]. Let $p \ge 1$ and $\alpha > 0$. The objective
$\alpha \mapsto -t_\to'(\alpha)/\alpha^p$ of (14) has at $\alpha$ the derivative
$$\frac{-t_\to''(\alpha)\alpha + p t_\to'(\alpha)}{\alpha^{p+1}},$$
which is $\le 0$ whenever $\alpha$ satisfies the constraint
$t_\to''(\alpha)\alpha - p t_\to'(\alpha) \ge 0$ of (14). -/
theorem eq_18 (f : E → ℝ) {p : ℕ} (hp : 1 ≤ p) (x s : E) {α : ℝ} (hα : 0 < α) :
    let t := eq_5 f p x s
    HasDerivAt (fun a => -(derivative t).eval a / a ^ p)
        ((-(derivative (derivative t)).eval α * α + p * (derivative t).eval α) / α ^ (p + 1))
        α ∧
      (0 ≤ (derivative (derivative t)).eval α * α - p * (derivative t).eval α →
        (-(derivative (derivative t)).eval α * α + p * (derivative t).eval α) / α ^ (p + 1) ≤
          0) := by
  intro t
  refine ⟨?_, fun h => div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)⟩
  have hd := Subproblem.hasDerivAt_stationaryWeight (t := t) hp hα
  have heq : Subproblem.stationaryWeight t p =ᶠ[𝓝 α] fun a => -(derivative t).eval a / a ^ p := by
    filter_upwards [lt_mem_nhds hα] with a ha
    exact Subproblem.stationaryWeight_of_pos hp ha
  convert hd.congr_of_eventuallyEq heq.symm using 1
  rw [Optimization.eval_persistenceTest]
  ring

omit [FiniteDimensional ℝ E] in
/-- **Section 3.1** of [cartis2026efficient], the claim after (18). Let $p \ge 1$, $s_k \in E$, a
constraint polynomial $c$ and $\sigma_k \in \mathbb{R}$, and let $F_{\min}$ and $F_{\max}$ be the
feasible sets of (14)-min and (14)-max (`Optimization.interpFeasibleMin` and
`Optimization.interpFeasibleMax` without the bound of Remark 3). Then
1. if $\alpha^* \in F_{\min}$ minimizes $-t_\to'(\alpha)/\alpha^p$ over $F_{\min}$, or
   $\alpha^* \in F_{\max}$ maximizes it over $F_{\max}$, then $\alpha^*$ is a root of one of
   the polynomial left-hand sides $t_\to''(\alpha)\alpha - p t_\to'(\alpha)$, $c(\alpha)$,
   $t_\to'(\alpha)$ and $t_\to'(\alpha) + \sigma_k\alpha^p$ of (14);
2. if $t_\to'(0) \ne 0$, then $|t_\to'(\alpha)/\alpha^p| \to \infty$ as $\alpha \to 0^+$. -/
theorem optimum_at_root (f : E → ℝ) {p : ℕ} (hp : 1 ≤ p) (x s : E) (c : ℝ[X]) (σk : ℝ) :
    let t := eq_5 f p x s
    let Fmin := Optimization.interpFeasibleMin t c p σk ⊤
    let Fmax := Optimization.interpFeasibleMax t c p σk ⊤
    let roots := fun α : ℝ =>
      (derivative (derivative t)).eval α * α - p * (derivative t).eval α = 0 ∨ c.eval α = 0 ∨
        (derivative t).eval α = 0 ∨ (derivative t).eval α + σk * α ^ p = 0
    (∀ α ∈ Fmin, IsMinOn (fun a => -(derivative t).eval a / a ^ p) Fmin α → roots α) ∧
      (∀ α ∈ Fmax, IsMaxOn (fun a => -(derivative t).eval a / a ^ p) Fmax α → roots α) ∧
      ((derivative t).eval 0 ≠ 0 →
        Tendsto (fun a => |(derivative t).eval a / a ^ p|) (𝓝[>] 0) atTop) := by
  intro t Fmin Fmax roots
  have hW : ∀ a, 0 < a → Subproblem.stationaryWeight t p a = -(derivative t).eval a / a ^ p :=
    fun a ha => Subproblem.stationaryWeight_of_pos hp ha
  have hq : ∀ a, (Subproblem.persistenceTest t p).IsRoot a ↔
      (derivative (derivative t)).eval a * a - p * (derivative t).eval a = 0 := by
    intro a
    rw [IsRoot.def, Optimization.eval_persistenceTest, mul_comm a]
  refine ⟨fun α hα hmin => ?_, fun α hα hmax => ?_, fun h0 => ?_⟩
  · have hmin' : IsMinOn (Subproblem.stationaryWeight t p) Fmin α := by
      intro a ha
      simp only [mem_ofPred_eq]
      rw [hW a ha.1, hW α hα.1]
      exact hmin ha
    rcases Optimization.isRoot_of_isMinOn_interpFeasibleMin hp hα hmin' with h | h | h | h | h
    · exact Or.inl ((hq α).1 h)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
    · exact absurd h WithTop.coe_ne_top
  · have hmax' : IsMaxOn (Subproblem.stationaryWeight t p) Fmax α := by
      intro a ha
      simp only [mem_ofPred_eq]
      rw [hW a ha.1, hW α hα.1]
      exact hmax ha
    rcases Optimization.isRoot_of_isMaxOn_interpFeasibleMax hp hα hmax' with h | h | h | h
    · exact Or.inl ((hq α).1 h)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
  · have h1 : Tendsto (fun a => |(derivative t).eval a|) (𝓝[>] 0)
        (𝓝 |(derivative t).eval 0|) :=
      ((Polynomial.continuous _).abs.tendsto 0).mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun a : ℝ => a⁻¹ ^ p) (𝓝[>] 0) atTop :=
      (tendsto_pow_atTop (by omega)).comp tendsto_inv_nhdsGT_zero
    refine (h1.pos_mul_atTop (abs_pos.2 h0) h2).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with a ha
    rw [abs_div, abs_of_pos (pow_pos (mem_Ioi.1 ha) p), inv_pow, div_eq_mul_inv]

/-! ### Procedure 3.2 -/

/-- The parameters of Procedure 3.2 of [cartis2026efficient] contain those of Procedure 3.1 (and
of Procedure 1.2): $0 < \eta_1 \le \eta_2 < 1$, $0 < \gamma_1 < 1 < \gamma_2$ and
$\sigma_{\min} > 0$. -/
def _root_.Optimization.InterpParams.toSimpleParams (P : Optimization.InterpParams) :
    SimpleParams where
  η₁ := P.η₁
  η₂ := P.η₂
  γ₁ := P.γ₁
  γ₂ := P.γ₂
  σmin := P.σmin
  η₁_pos := P.η₁_pos
  η₁_le_η₂ := P.η₁_le_η₂
  η₂_lt_one := P.η₂_lt_one
  γ₁_pos := P.γmin_pos.trans P.γmin_lt_γ₁
  γ₁_lt_one := P.γ₁_lt_one
  one_lt_γ₂ := P.one_lt_γ₂
  σmin_pos := P.σmin_pos

/-- Procedure 3.2 of [cartis2026efficient] with the extra constraint $\alpha \le \bar\alpha$ of
Remark 3 in the problems (14), as a relation between the data $(x_k, \sigma_k, s_k)$ of an
iteration and $(x_{k+1}, \sigma_{k+1})$: the decision and the new weight are given by
`Optimization.IsInterpUpdate` for the Taylor expansion $t_\to$ along the ray, the values
$f(x_k)$ and $f(x_k + s_k)$ and the step length $\|s_k\|$, and $x_{k+1} = x_k + s_k$ if the
step is accepted, $x_{k+1} = x_k$ otherwise. For $\bar\alpha = \infty$ (`⊤`) this is
`CartisHauserLiuWelzelZhu.procedure_3_2`. -/
def procedure_3_2_bounded (P : Optimization.InterpParams) (αbar : WithTop ℝ) (f : E → ℝ)
    (p : ℕ) (x : E) (σ : ℝ) (s x' : E) (σ' : ℝ) : Prop :=
  ∃ accept : Bool, Optimization.IsInterpUpdate P (eq_5 f p x s) p (f x) (f (x + s)) ‖s‖ σ αbar
    accept σ' ∧ x' = if accept then x + s else x

/-- **Procedure 3.2** of [cartis2026efficient] (the interpolation update), as a relation between
the data $(x_k, \sigma_k, s_k)$ of an iteration and $(x_{k+1}, \sigma_{k+1})$. With
$\delta^{\mathrm{pred}} = m_k(0) - m_k(s_k)$ and $\rho_k = (f(x_k) - f(x_k + s_k))/
\delta^{\mathrm{pred}}$, the step is accepted ($x_{k+1} = x_k + s_k$, otherwise
$x_{k+1} = x_k$) if and only if $\rho_k \ge \eta_1$, and:
* if $\rho_k \ge 1$, let $\chi_k = m_k(s_k) - \max\{f(x_k + s_k), t_k(s_k)\}$. If
  $\chi_k \ge \chi_{\min}$, solve (14)-max with the constraint (16) if
  $f(x_k + s_k) \ge t_k(s_k)$ and (17) otherwise; if it has an optimal value $\sigma^*$ attained
  at some $\alpha^* \le \alpha_{\max}\|s_k\|$, then
  $\sigma_{k+1} = \max\{\sigma^*, \sigma_{\min}\}$, otherwise
  $\sigma_{k+1} = \max\{\gamma_{\min}\sigma_k, \sigma_{\min}\}$. If $\chi_k < \chi_{\min}$,
  $\sigma_{k+1} = \max\{\gamma_1\sigma_k, \sigma_{\min}\}$;
* if $\eta_2 \le \rho_k < 1$, $\sigma_{k+1} = \max\{\gamma_1\sigma_k, \sigma_{\min}\}$;
* if $\eta_1 \le \rho_k < \eta_2$, $\sigma_{k+1} = \sigma_k$;
* if $0 \le \rho_k < \eta_1$, $\sigma_{k+1} = \gamma_2\sigma_k$;
* if $\rho_k < 0$, solve (14)-min with the constraint (15); if it has an optimal value
  $\sigma^*$, then $\sigma_{k+1} = \min\{\max\{\sigma^*, \gamma_2\sigma_k\},
  \gamma_{\max}\sigma_k\}$, otherwise $\sigma_{k+1} = \gamma_2\sigma_k$.

**Reading.** The procedure asks to "compute $(\alpha^*, \sigma^*)$ from (14)". The optimal
value $\sigma^*$ is unique, an optimal $\alpha^*$ need not be; the test
"$\alpha^* \le \alpha_{\max}\|s_k\|$" is read as "for some optimal $\alpha^*$".

The relation is `CartisHauserLiuWelzelZhu.procedure_3_2_bounded` with $\bar\alpha = \infty$, that
is `Optimization.IsInterpUpdate` along the ray. The ratio of `Optimization.IsInterpUpdate` uses
the decrease of the model along the ray, which is $\delta^{\mathrm{pred}}$ for $s_k \ne 0$
(`CartisHauserLiuWelzelZhu.eq_5_spec`). -/
def procedure_3_2 (P : Optimization.InterpParams) (f : E → ℝ) (p : ℕ) (x : E) (σ : ℝ)
    (s x' : E) (σ' : ℝ) : Prop :=
  procedure_3_2_bounded P ⊤ f p x σ s x' σ'

/-- **Table 1** of [cartis2026efficient], AR$p$-Interp: Algorithm 1.1 with the update of
Procedure 3.2 and a given termination condition `TC`. -/
def ARpInterp (P : Optimization.InterpParams) (f : E → ℝ) (p : ℕ) (ε : ℝ) (x₀ : E) (σ₀ : ℝ)
    (TC : E → ℝ → E → Prop) (x : ℕ → E) (σ : ℕ → ℝ) (s : ℕ → E) : Prop :=
  algorithm_1_1 f p ε x₀ σ₀ TC (procedure_3_2 P f p) x σ s

omit [FiniteDimensional ℝ E] in
/-- Procedure 3.2 of [cartis2026efficient], with or without the bound of Remark 3, has the
structure of Procedure 3.1, with bounds on the new weight. Let $s_k \ne 0$ and
$\sigma_k \ge \sigma_{\min}$, let $\bar\alpha \in (-\infty, \infty]$, and let
$(x_{k+1}, \sigma_{k+1})$ be given by Procedure 3.2 with the extra constraint
$\alpha \le \bar\alpha$. With $\rho_k = (f(x_k) - f(x_k + s_k))/(m_k(0) - m_k(s_k))$:
1. Procedure 3.1 holds with the parameters $\eta_1, \eta_2, \gamma_1, \gamma_2,
   \sigma_{\min}$ of Procedure 3.2;
2. $\sigma_{k+1} \ge \sigma_{\min}$;
3. if $\rho_k < 0$, then $\gamma_2\sigma_k \le \sigma_{k+1} \le \gamma_{\max}\sigma_k$;
4. if $0 \le \rho_k < \eta_1$, then $\sigma_{k+1} = \gamma_2\sigma_k$. -/
theorem procedure_3_2_bounded_spec (P : Optimization.InterpParams) (αbar : WithTop ℝ)
    (f : E → ℝ) (p : ℕ) (x : E) {σ : ℝ} {s x' : E} {σ' : ℝ} (hs : s ≠ 0) (hσ : P.σmin ≤ σ)
    (h : procedure_3_2_bounded P αbar f p x σ s x' σ') :
    let ρ := Optimization.reductionRatio f x s (eq_2 f p x σ 0 - eq_2 f p x σ s)
    procedure_3_1 P.toSimpleParams f p x σ s x' σ' ∧ P.σmin ≤ σ' ∧
      (ρ < 0 → P.γ₂ * σ ≤ σ' ∧ σ' ≤ P.γmax * σ) ∧ (0 ≤ ρ → ρ < P.η₁ → σ' = P.γ₂ * σ) := by
  intro ρ
  obtain ⟨acc, hI, rfl⟩ := h
  have hρ : Optimization.interpRatio (eq_5 f p x s) p (f x) (f (x + s)) ‖s‖ σ = ρ := by
    have h5 := (eq_5_spec f p x hs).2.2.2.2.1 σ
    have h6 := (eq_5_spec f p x hs).2.2.2.2.2 σ
    rw [eq_5_model] at h5 h6
    rw [Optimization.interpRatio, h5, h6]
    rfl
  obtain ⟨hmin, hpos, hneg, hun, -, -⟩ := hI.sigma_bounds hσ
  have hacc := hI.1
  rw [hρ] at hneg hun hacc
  refine ⟨?_, hmin, hneg, hun⟩
  have h1 := P.η₁_pos
  have h12 := P.η₁_le_η₂
  have h2 := P.η₂_lt_one
  have hI2 := hI.2
  rw [hρ] at hI2
  simp only [procedure_3_1, Optimization.InterpParams.toSimpleParams]
  rw [show Optimization.reductionRatio f x s (eq_2 f p x σ 0 - eq_2 f p x σ s) = ρ from rfl]
  have hT : P.η₁ ≤ ρ → acc = true := hacc.2
  have hF : ρ < P.η₁ → acc = false := fun h => by
    cases acc
    · rfl
    · exact absurd (hacc.1 rfl) (not_le.2 h)
  by_cases hc : P.η₁ ≤ ρ
  · rw [hT hc]
    simp only [↓reduceIte]
    split_ifs at hI2 ⊢ <;> first | exact ⟨trivial, hpos⟩ | exact ⟨trivial, hI2⟩
  · rw [hF (not_le.1 hc)]
    simp only [Bool.false_eq_true, ↓reduceIte]
    split_ifs at hI2 ⊢ <;>
      first | exact ⟨trivial, hpos⟩ | exact ⟨trivial, hI2⟩ | (exfalso; linarith)

omit [FiniteDimensional ℝ E] in
/-- **Procedures 3.1 and 3.2** of [cartis2026efficient]: Procedure 3.2 is an instance of
Procedure 3.1. Let $s_k \ne 0$ and $\sigma_k \ge \sigma_{\min}$, and let
$(x_{k+1}, \sigma_{k+1})$ be given by Procedure 3.2. With
$\rho_k = (f(x_k) - f(x_k + s_k))/(m_k(0) - m_k(s_k))$:
1. Procedure 3.1 holds with the parameters $\eta_1, \eta_2, \gamma_1, \gamma_2,
   \sigma_{\min}$ of Procedure 3.2;
2. $\sigma_{k+1} \ge \sigma_{\min}$;
3. on an extremely unsuccessful iteration ($\rho_k < 0$),
   $\gamma_2\sigma_k \le \sigma_{k+1} \le \gamma_{\max}\sigma_k$;
4. on an unsuccessful iteration ($0 \le \rho_k < \eta_1$), $\sigma_{k+1} = \gamma_2\sigma_k$.

The proof specializes `Optimization.IsInterpUpdate.sigma_bounds`. -/
theorem procedure_3_2_sigma_bounds (P : Optimization.InterpParams) (f : E → ℝ) (p : ℕ) (x : E)
    {σ : ℝ} {s x' : E} {σ' : ℝ} (hs : s ≠ 0) (hσ : P.σmin ≤ σ)
    (h : procedure_3_2 P f p x σ s x' σ') :
    let ρ := Optimization.reductionRatio f x s (eq_2 f p x σ 0 - eq_2 f p x σ s)
    procedure_3_1 P.toSimpleParams f p x σ s x' σ' ∧ P.σmin ≤ σ' ∧
      (ρ < 0 → P.γ₂ * σ ≤ σ' ∧ σ' ≤ P.γmax * σ) ∧ (0 ≤ ρ → ρ < P.η₁ → σ' = P.γ₂ * σ) :=
  procedure_3_2_bounded_spec P ⊤ f p x hs hσ h

/-! ### Footnote 10 -/

omit [FiniteDimensional ℝ E] in
/-- For $\alpha > 0$ the local minimizers of the model along the ray are those of the univariate
regularized model of $t_\to$. -/
theorem isLocalMin_eq_5_model_iff (f : E → ℝ) (p : ℕ) (x s : E) (σ : ℝ) {α : ℝ} (hα : 0 < α) :
    IsLocalMin (fun a => (eq_5_model f p x s σ).eval a) α ↔
      IsLocalMin (Subproblem.regularized (fun a => (eq_5 f p x s).eval a) p σ) α := by
  have heq : (fun a => (eq_5_model f p x s σ).eval a) =ᶠ[𝓝 α]
      Subproblem.regularized (fun a => (eq_5 f p x s).eval a) p σ := by
    filter_upwards [lt_mem_nhds hα] with a ha
    exact Optimization.eval_rayModelPoly_eq_regularized ha.le
  exact heq.isMinFilter_iff (Optimization.eval_rayModelPoly_eq_regularized hα.le)

omit [FiniteDimensional ℝ E] in
/-- **Footnote 10** of [cartis2026efficient]. Let $p = 2$, $f : E \to \mathbb{R}$, $x_k, s_k \in E$
and $\sigma > 0$. The model along the ray $m_{\to,\sigma}$ has at most one local minimizer
$\alpha > 0$; if moreover $s_k$ is a descent direction of the Taylor expansion,
$t_\to'(0) < 0$, it has exactly one.

**Reading.** The footnote says that in [gould2012updating] ($p = 2$) "there would only ever be
exactly one local minimizer $\alpha > 0$"; existence needs a descent direction, which is the
setting of [gould2012updating].

The proof specializes `Subproblem.subsingleton_isLocalMin_regularized_of_natDegree_le_two` and
`Subproblem.exists_isLocalMin_regularized_of_natDegree_le_two`. -/
theorem footnote_10 (f : E → ℝ) (x s : E) {σ : ℝ} (hσ : 0 < σ) :
    {α : ℝ | 0 < α ∧ IsLocalMin (fun a => (eq_5_model f 2 x s σ).eval a) α}.Subsingleton ∧
      ((derivative (eq_5 f 2 x s)).eval 0 < 0 →
        ∃! α : ℝ, 0 < α ∧ IsLocalMin (fun a => (eq_5_model f 2 x s σ).eval a) α) := by
  have ht : (eq_5 f 2 x s).natDegree ≤ 2 :=
    FormalMultilinearSeries.natDegree_taylorRayPoly_le _ _ _
  have hset : {α : ℝ | 0 < α ∧ IsLocalMin (fun a => (eq_5_model f 2 x s σ).eval a) α} =
      {α | 0 < α ∧ IsLocalMin (Subproblem.regularized (fun a => (eq_5 f 2 x s).eval a) 2 σ) α} := by
    ext α
    simp only [mem_ofPred_eq]
    exact and_congr_right fun hα => isLocalMin_eq_5_model_iff f 2 x s σ hα
  have hsub := Subproblem.subsingleton_isLocalMin_regularized_of_natDegree_le_two ht hσ
  rw [← hset] at hsub
  refine ⟨hsub, fun h0 => ?_⟩
  obtain ⟨α, hα, hmin⟩ := Subproblem.exists_isLocalMin_regularized_of_natDegree_le_two ht hσ h0
  have hmem : α ∈ {α : ℝ | 0 < α ∧ IsLocalMin (fun a => (eq_5_model f 2 x s σ).eval a) α} :=
    ⟨hα, (isLocalMin_eq_5_model_iff f 2 x s σ hα).2 hmin⟩
  exact ⟨α, hmem, fun β hβ => hsub hβ hmem⟩

end CartisHauserLiuWelzelZhu

end
