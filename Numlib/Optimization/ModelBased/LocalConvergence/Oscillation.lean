/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Optimization.ModelBased.LocalConvergence.Basin

/-!
# Oscillation of the regularization weight for global model minimizers

This file formalizes Section 4.2 of [welzel2025local]. Let $f \colon E \to \mathbb{R}$ be $p$ times
continuously differentiable on a finite-dimensional real inner product space, with $\nabla^p f$
Lipschitz continuous with constant $L$. For an expansion point $x$ and a weight $\sigma$ the
regularized model is
$$m_{x,\sigma}(s) = T_{f,p}(x, s) + \frac{\sigma}{(p+1)!}\|s\|^{p+1},$$
in step coordinates $s = y - x$. Let $x_*$ be a global minimizer of $f$ that is not a global
minimizer of its own Taylor polynomial $T_{f,p}(x_*, \cdot)$ (for example, $p$ odd with
$\nabla^p f(x_*) \ne 0$). The **regularization threshold**
$$\sigma_* = \inf\{\sigma > 0 \mid m_{x_*,\sigma}(s) \ge f(x_*) \text{ for all } s\}$$
satisfies $0 < \sigma_* \le L$, and the model at $x_*$ stays above $f(x_*)$ exactly for
$\sigma \ge \sigma_*$.

If the trial step is a global minimizer of the model and $x_k \ne x_*$ is close to $x_*$, the
iteration is unsuccessful when $\sigma_k < \sigma_* - \varepsilon$ and successful when
$\sigma_k > \sigma_* + \varepsilon$ (Theorem 4.3). With exact updates $\sigma_{k+1} = \gamma_1
\sigma_k$ (successful) and $\sigma_{k+1} = \gamma_2\sigma_k$ (unsuccessful) and
$\gamma_1 = \gamma_2^{-a/b}$, the weights are $\sigma_k = \gamma_2^{c_k/b}\sigma_0$ with integers
$c_k$ that perform a threshold walk; the walk is eventually periodic with period $a + b$, so the
weights eventually cycle and every cycle has exactly $a$ unsuccessful and $b$ successful
iterations (Theorem 4.4).

## Main definitions

* `Optimization.regularizationThreshold`: the threshold $\sigma_*$.

## Main results

* `Optimization.abs_regularizedModel_sub_le`: Lemma 4.2, the comparison of the models at nearby
  expansion points.
* `Optimization.regularizationThreshold_spec`: $0 < \sigma_* \le L$, and the model at $x_*$ stays
  above $f(x_*)$ if and only if $\sigma \ge \sigma_*$.
* `Optimization.exists_radius_reductionRatio_of_regularizationThreshold`: Theorem 4.3.
* `Optimization.eventually_periodic_of_threshold_walk`: the threshold walk on $\mathbb{Z}$ is
  eventually periodic with period $a + b$ and exactly $a$ up-steps per period.
* `Optimization.IsFirstOrderARpRun.eventually_periodic_sigma`: Theorem 4.4.

## Proof outline

Lemma 4.2 compares the two Taylor sums term by term with the tensor estimate
$\|A[a]^j - A[b]^j\| \le j\|A\|\,\|a - b\|\max(\|a\|, \|b\|)^{j-1}$ and local Lipschitz constants of
$\nabla^j f$. For $\sigma < \sigma_*$ the model at $x_*$ dips below $f(x_*)$ at some point, and by
Lemma 4.2 so does the model at $x_k$, which makes the ratio small. For $\sigma > \sigma_*$ the
model at $x_k$ exceeds $f(x_k)$ far from $x_*$, so the global minimizer lies near $x_*$, where
Lemma 3.11 makes the iteration successful. The walk enters the window $[c_* - a, c_* + b)$ and
stays there; each step changes $c_k$ by $b$ modulo $a + b$, so two values $a + b$ steps apart
agree, and the net displacement $0$ over a period forces $a$ up-steps.

## Implementation notes

* The weights use the backbone scaling of `Optimization.regularizedModel`: the paper's weight
  $\sigma$ in $\sigma\|y - x\|^{p+1}$ is $\sigma/(p+1)!$ here. In particular the paper's
  threshold is `Optimization.regularizationThreshold f p xs` divided by $(p+1)!$, and the factor
  $2^p(p+1)\sigma$ of Lemma 4.2 becomes $2^p\sigma/p!$.
* The constant of Lemma 4.2 is existential; the proof uses a cruder constant than the one of the
  paper.
* The threshold walk needs neither coprimality of $a$ and $b$ nor $a > 0$.
* Theorem 4.4 assumes $\gamma_2^{c/b}\sigma_0 \ne \sigma_*$ for every $c \in \mathbb{Z}$, rather
  than the paper's $\sigma_0 \ne \sigma_*$. The paper's proof chooses $\varepsilon$ below the
  distance of $\sigma_*$ to the grid $\{\gamma_2^{c/b}\sigma_0\}$, which is $0$ when $\sigma_*$ lies
  on the grid; then Theorem 4.3 says nothing about the iterations with $\sigma_k = \sigma_*$.
-/

open Set Metric Filter
open scoped Nat

/-! ### Two elementary estimates -/

section

variable {E : Type*} [SeminormedAddCommGroup E]

/-- For vectors $a, b$ of a seminormed group and $p \in \mathbb{N}$,
$$\bigl|\|a\|^{p+1} - \|b\|^{p+1}\bigr| \le (p + 1)\,\|a - b\|\max(\|a\|, \|b\|)^p.$$ -/
theorem abs_norm_pow_succ_sub_norm_pow_succ_le (a b : E) (p : ℕ) :
    |‖a‖ ^ (p + 1) - ‖b‖ ^ (p + 1)| ≤ (p + 1) * ‖a - b‖ * max ‖a‖ ‖b‖ ^ p := by
  have h := abs_pow_sub_pow_le (‖a‖) (‖b‖) (p + 1)
  rw [abs_norm, abs_norm, Nat.add_sub_cancel] at h
  refine h.trans ?_
  push_cast
  have : |‖a‖ - ‖b‖| ≤ ‖a - b‖ := abs_norm_sub_norm_le a b
  calc |‖a‖ - ‖b‖| * (p + 1) * max ‖a‖ ‖b‖ ^ p ≤ ‖a - b‖ * (p + 1) * max ‖a‖ ‖b‖ ^ p := by
        gcongr
    _ = _ := by ring

end

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The **tensor estimate** (4.3) of [welzel2025local], with a second map. Let $A, B$ be continuous
$j$-linear forms on a real normed space $E$ and $a, b \in E$. Then
$$\|A[a]^j - B[b]^j\| \le j\,\|A\|\max(\|a\|, \|b\|)^{j-1}\|a - b\| + \|A - B\|\,\|b\|^j,$$
where $A[a]^j$ is $A$ applied to $j$ copies of $a$. The first term is
`ContinuousMultilinearMap.norm_image_sub_le`. -/
theorem ContinuousMultilinearMap.norm_apply_const_sub_apply_const_le {j : ℕ}
    (A B : ContinuousMultilinearMap ℝ (fun _ : Fin j => E) ℝ) (a b : E) :
    ‖A (fun _ => a) - B (fun _ => b)‖ ≤
      ‖A‖ * j * max ‖a‖ ‖b‖ ^ (j - 1) * ‖a - b‖ + ‖A - B‖ * ‖b‖ ^ j := by
  have h1 := A.norm_image_sub_le (fun _ => a) (fun _ => b)
  have h2 := (A - B).le_opNorm (fun _ => b)
  simp only [Fintype.card_fin, Finset.prod_const, Finset.card_univ] at h1 h2
  have ha : ‖(fun _ : Fin j => a)‖ ≤ ‖a‖ := pi_norm_le_iff_of_nonneg (norm_nonneg _) |>.2
    fun _ => le_rfl
  have hb : ‖(fun _ : Fin j => b)‖ ≤ ‖b‖ := pi_norm_le_iff_of_nonneg (norm_nonneg _) |>.2
    fun _ => le_rfl
  have hab : ‖(fun _ : Fin j => a) - fun _ => b‖ ≤ ‖a - b‖ :=
    pi_norm_le_iff_of_nonneg (norm_nonneg _) |>.2 fun _ => le_rfl
  have h3 : ‖A (fun _ => a) - A (fun _ => b)‖ ≤ ‖A‖ * j * max ‖a‖ ‖b‖ ^ (j - 1) * ‖a - b‖ := by
    refine h1.trans ?_
    gcongr
  calc ‖A (fun _ => a) - B (fun _ => b)‖
      = ‖(A (fun _ => a) - A (fun _ => b)) + (A (fun _ => b) - B (fun _ => b))‖ := by
        rw [sub_add_sub_cancel]
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add h3 h2)

end

namespace Optimization

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {f : E → ℝ} {p : ℕ}
  {L q μ rq : ℝ} {xs : E}

/-! ### The model at nearby expansion points -/

/-- Changing the weight of the model: for all weights $\sigma, \sigma'$,
$$m_\sigma(s) = m_{\sigma'}(s) + \frac{\sigma - \sigma'}{(p+1)!}\|s\|^{p+1}.$$ -/
theorem regularizedModel_eq_add_sub (D : FormalMultilinearSeries ℝ E ℝ) (p : ℕ) (σ σ' : ℝ)
    (s : E) : regularizedModel D p σ s =
      regularizedModel D p σ' s + (σ - σ') / ((p + 1)! : ℝ) * ‖s‖ ^ (p + 1) := by
  simp only [regularizedModel_def]; ring

/-- The model is monotone in the weight: if $\sigma \le \sigma'$, then
$m_\sigma(s) \le m_{\sigma'}(s)$ for every $s$. -/
theorem regularizedModel_le_regularizedModel (D : FormalMultilinearSeries ℝ E ℝ) (p : ℕ)
    {σ σ' : ℝ} (h : σ ≤ σ') (s : E) : regularizedModel D p σ s ≤ regularizedModel D p σ' s := by
  rw [regularizedModel_eq_add_sub D p σ' σ]
  have : 0 ≤ (σ' - σ) / ((p + 1)! : ℝ) * ‖s‖ ^ (p + 1) := by
    have : 0 ≤ σ' - σ := sub_nonneg.2 h
    positivity
  linarith

/-- If $0 < r \le R$ and $i \le p$, then $R^i \le \max(1, 1/r)^p R^p$. -/
private theorem pow_le_mul_pow_of_le {R r : ℝ} (hr : 0 < r) (hR : r ≤ R) {i p : ℕ} (hi : i ≤ p) :
    R ^ i ≤ max 1 (1 / r) ^ p * R ^ p := by
  set A := max 1 (1 / r)
  have hA1 : 1 ≤ A := le_max_left _ _
  have hAr : 1 ≤ A * r := by
    have := mul_le_mul_of_nonneg_right (le_max_right 1 (1 / r)) hr.le
    rwa [one_div_mul_cancel hr.ne'] at this
  have hR0 : 0 ≤ R := hr.le.trans hR
  calc R ^ i ≤ R ^ i * (A * r) ^ (p - i) := le_mul_of_one_le_right (by positivity)
        (one_le_pow₀ hAr)
    _ = A ^ (p - i) * (R ^ i * r ^ (p - i)) := by ring
    _ ≤ A ^ p * (R ^ i * R ^ (p - i)) := by
        gcongr
        all_goals omega
    _ = A ^ p * R ^ p := by rw [← pow_add, Nat.add_sub_cancel' hi]

/-- Local Lipschitz constants of the derivatives. Let $E$ be finite-dimensional, $f$ of class $C^p$
with $\nabla^p f$ Lipschitz with constant $L$ on $E$, $x \in E$, $r \ge 0$ and $j \le p$. Then there
is $K \ge 0$ with
$$\|\nabla^j f(y) - \nabla^j f(x)\| \le K\|y - x\| \quad \text{for all } y \in \bar B(x, r).$$
For $j < p$ this follows from the continuity of $\nabla^{j+1} f$ on the compact ball. -/
theorem exists_norm_iteratedFDeriv_sub_le [FiniteDimensional ℝ E] (hf : ContDiff ℝ p f)
    (hL : IteratedFDerivLipschitzOn f p L univ) (x : E) {r : ℝ} (hr : 0 ≤ r) {j : ℕ}
    (hj : j ≤ p) :
    ∃ K, 0 ≤ K ∧ ∀ y ∈ closedBall x r,
      ‖iteratedFDeriv ℝ j f y - iteratedFDeriv ℝ j f x‖ ≤ K * ‖y - x‖ := by
  rcases hj.lt_or_eq with hj | rfl
  · have h1 : ContDiff ℝ 1 (iteratedFDeriv ℝ j f) :=
      hf.iteratedFDeriv_right (by norm_cast; omega)
    obtain ⟨K, hK⟩ := h1.contDiffOn.exists_lipschitzOnWith one_ne_zero (convex_closedBall x r)
      (isCompact_closedBall x r)
    exact ⟨K, K.2, fun y hy => hK.norm_sub_le hy (mem_closedBall_self hr)⟩
  · refine ⟨max L 0, le_max_right _ _, fun y _ => ?_⟩
    exact (iteratedFDerivLipschitzOn_iff.1 hL y trivial x trivial).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))

/-- The Taylor part of (4.5) of [welzel2025local]. Let $E$ be finite-dimensional, $f$ of class
$C^p$ with $\nabla^p f$ Lipschitz with constant $L$ on $E$, $x \in E$ and $r > 0$. There is
$C \ge 0$ such that for every $x' \in \bar B(x, r)$ and all steps $a, b$ with $a - b = x' - x$ and
$R = \max(\|a\|, \|b\|) \ge r$,
$$|T_{f,p}(x, a) - T_{f,p}(x', b)| \le C\,\|x - x'\|\,R^p.$$
For a target point $y$, the steps are $a = y - x$ and $b = y - x'$. -/
theorem exists_abs_taylorSum_sub_le [FiniteDimensional ℝ E] (hf : ContDiff ℝ p f)
    (hL : IteratedFDerivLipschitzOn f p L univ) (x : E) {r : ℝ} (hr : 0 < r) :
    ∃ C, 0 ≤ C ∧ ∀ x' ∈ closedBall x r, ∀ a b : E, a - b = x' - x → r ≤ max ‖a‖ ‖b‖ →
      |(ftaylorSeries ℝ f x).taylorSum p a - (ftaylorSeries ℝ f x').taylorSum p b| ≤
        C * ‖x - x'‖ * max ‖a‖ ‖b‖ ^ p := by
  have hK : ∀ j, ∃ K, 0 ≤ K ∧ (j ≤ p → ∀ y ∈ closedBall x r,
      ‖iteratedFDeriv ℝ j f y - iteratedFDeriv ℝ j f x‖ ≤ K * ‖y - x‖) := by
    intro j
    by_cases hj : j ≤ p
    · obtain ⟨K, hK0, hK⟩ := exists_norm_iteratedFDeriv_sub_le hf hL x hr.le hj
      exact ⟨K, hK0, fun _ => hK⟩
    · exact ⟨0, le_rfl, fun h => absurd h hj⟩
  choose K hK0 hK using hK
  set A := max 1 (1 / r)
  refine ⟨A ^ p * ∑ j ∈ Finset.range (p + 1), (‖iteratedFDeriv ℝ j f x‖ * j + K j),
    mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => add_nonneg (by positivity) (hK0 j)),
    fun x' hx' a b hab hR => ?_⟩
  set R := max ‖a‖ ‖b‖
  have hd : ‖a - b‖ = ‖x - x'‖ := by rw [hab, norm_sub_rev]
  simp only [FormalMultilinearSeries.taylorSum_def, ← Finset.sum_sub_distrib, ← smul_sub]
  rw [← Real.norm_eq_abs, mul_assoc, mul_assoc, Finset.sum_mul, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
  have hjp : j ≤ p := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  have hfac : ‖((j ! : ℝ))⁻¹‖ ≤ 1 := by
    rw [norm_inv, Real.norm_natCast]
    exact inv_le_one_of_one_le₀
      (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero j))
  rw [norm_smul]
  refine (mul_le_of_le_one_left (norm_nonneg _) hfac).trans ?_
  refine (ContinuousMultilinearMap.norm_apply_const_sub_apply_const_le _ _ a b).trans ?_
  have h1 : R ^ (j - 1) ≤ A ^ p * R ^ p := pow_le_mul_pow_of_le hr hR (by omega)
  have h2 : ‖b‖ ^ j ≤ A ^ p * R ^ p :=
    (pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) j).trans (pow_le_mul_pow_of_le hr hR hjp)
  have h3 : ‖ftaylorSeries ℝ f x j - ftaylorSeries ℝ f x' j‖ ≤ K j * ‖x - x'‖ := by
    rw [norm_sub_rev, norm_sub_rev x]
    exact hK j hjp x' hx'
  rw [hd]
  have hM : ‖ftaylorSeries ℝ f x j‖ = ‖iteratedFDeriv ℝ j f x‖ := rfl
  rw [hM]
  calc ‖iteratedFDeriv ℝ j f x‖ * j * R ^ (j - 1) * ‖x - x'‖ +
        ‖ftaylorSeries ℝ f x j - ftaylorSeries ℝ f x' j‖ * ‖b‖ ^ j
      ≤ ‖iteratedFDeriv ℝ j f x‖ * j * (A ^ p * R ^ p) * ‖x - x'‖ +
        K j * ‖x - x'‖ * (A ^ p * R ^ p) := by
        gcongr
        exact mul_nonneg (hK0 j) (norm_nonneg _)
    _ = A ^ p * ((‖iteratedFDeriv ℝ j f x‖ * j + K j) * (‖x - x'‖ * R ^ p)) := by ring

/-- (4.5) of [welzel2025local]. Let $E$ be finite-dimensional, $f$ of class $C^p$ with
$\nabla^p f$ Lipschitz with constant $L$ on $E$, $x \in E$ and $r > 0$. There is $C \ge 0$ such that
for every $\sigma \ge 0$, $x' \in \bar B(x, r)$ and all steps $a, b$ with $a - b = x' - x$ and
$R = \max(\|a\|, \|b\|) \ge r$,
$$|m_{x,\sigma}(a) - m_{x',\sigma}(b)| \le \Bigl(C + \frac{\sigma}{p!}\Bigr)\|x - x'\|\,R^p.$$ -/
theorem exists_abs_regularizedModel_sub_le [FiniteDimensional ℝ E] (hf : ContDiff ℝ p f)
    (hL : IteratedFDerivLipschitzOn f p L univ) (x : E) {r : ℝ} (hr : 0 < r) :
    ∃ C, 0 ≤ C ∧ ∀ σ : ℝ, 0 ≤ σ → ∀ x' ∈ closedBall x r, ∀ a b : E, a - b = x' - x →
      r ≤ max ‖a‖ ‖b‖ →
      |regularizedModel (ftaylorSeries ℝ f x) p σ a -
          regularizedModel (ftaylorSeries ℝ f x') p σ b| ≤
        (C + σ / p !) * ‖x - x'‖ * max ‖a‖ ‖b‖ ^ p := by
  obtain ⟨C, hC0, hC⟩ := exists_abs_taylorSum_sub_le hf hL x hr
  refine ⟨C, hC0, fun σ hσ x' hx' a b hab hR => ?_⟩
  have hT := hC x' hx' a b hab hR
  have hN := abs_norm_pow_succ_sub_norm_pow_succ_le a b p
  have hd : ‖a - b‖ = ‖x - x'‖ := by rw [hab, norm_sub_rev]
  rw [hd] at hN
  simp only [regularizedModel_def]
  have heq : (ftaylorSeries ℝ f x).taylorSum p a + σ / ((p + 1)! : ℝ) * ‖a‖ ^ (p + 1) -
      ((ftaylorSeries ℝ f x').taylorSum p b + σ / ((p + 1)! : ℝ) * ‖b‖ ^ (p + 1)) =
      ((ftaylorSeries ℝ f x).taylorSum p a - (ftaylorSeries ℝ f x').taylorSum p b) +
        σ / ((p + 1)! : ℝ) * (‖a‖ ^ (p + 1) - ‖b‖ ^ (p + 1)) := by ring
  rw [heq]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ σ / ((p + 1)! : ℝ))]
  have hfac : σ / ((p + 1)! : ℝ) * ((p + 1) * ‖x - x'‖ * max ‖a‖ ‖b‖ ^ p) =
      σ / p ! * ‖x - x'‖ * max ‖a‖ ‖b‖ ^ p := by
    rw [Nat.factorial_succ]; push_cast; field_simp
  calc _ ≤ C * ‖x - x'‖ * max ‖a‖ ‖b‖ ^ p +
        σ / ((p + 1)! : ℝ) * ((p + 1) * ‖x - x'‖ * max ‖a‖ ‖b‖ ^ p) := by gcongr
    _ = _ := by rw [hfac]; ring

/-- **Lemma 4.2** of [welzel2025local]. Let $E$ be a finite-dimensional real inner product space,
let $f \colon E \to \mathbb{R}$ be of class $C^p$ with $\nabla^p f$ Lipschitz with constant $L$
on $E$, and let $x \in E$ and $r > 0$. There is a constant $C \ge 0$ such that for all
$\sigma \ge 0$, $x' \in \bar B(x, r)$ and $y$ with $\|y - x\| > 2r$,
$$|m_{x,\sigma}(y - x) - m_{x',\sigma}(y - x')| \le \Bigl(C + \frac{2^p\sigma}{p!}\Bigr)
  \|x - x'\|\,\|y - x\|^p \quad (4.2a)$$
and the same bound holds with $\|y - x'\|^p$ in place of $\|y - x\|^p$ (4.2b).

The model $m_{z,\sigma}$ is `Optimization.regularizedModel (ftaylorSeries ℝ f z) p σ` in step
coordinates. In the paper's scaling the factor $2^p\sigma/p!$ is $2^p(p+1)\sigma$. -/
theorem abs_regularizedModel_sub_le [FiniteDimensional ℝ E] (hf : ContDiff ℝ p f)
    (hL : IteratedFDerivLipschitzOn f p L univ) (x : E) {r : ℝ} (hr : 0 < r) :
    ∃ C, 0 ≤ C ∧ ∀ σ : ℝ, 0 ≤ σ → ∀ x' ∈ closedBall x r, ∀ y : E, 2 * r < ‖y - x‖ →
      |regularizedModel (ftaylorSeries ℝ f x) p σ (y - x) -
          regularizedModel (ftaylorSeries ℝ f x') p σ (y - x')| ≤
        (C + 2 ^ p * σ / p !) * ‖x - x'‖ * ‖y - x‖ ^ p ∧
      |regularizedModel (ftaylorSeries ℝ f x) p σ (y - x) -
          regularizedModel (ftaylorSeries ℝ f x') p σ (y - x')| ≤
        (C + 2 ^ p * σ / p !) * ‖x - x'‖ * ‖y - x'‖ ^ p := by
  obtain ⟨C, hC0, hC⟩ := exists_abs_regularizedModel_sub_le hf hL x hr
  refine ⟨2 ^ p * C, by positivity, fun σ hσ x' hx' y hy => ?_⟩
  have hxx' : ‖x - x'‖ ≤ r := by rw [norm_sub_rev, ← dist_eq_norm]; exact hx'
  have hab : (y - x) - (y - x') = x' - x := by abel
  have h1 : ‖y - x'‖ ≤ ‖y - x‖ + ‖x - x'‖ := by
    rw [show y - x' = (y - x) + (x - x') by abel]; exact norm_add_le _ _
  have h2 : ‖y - x‖ ≤ ‖y - x'‖ + ‖x - x'‖ := by
    rw [show y - x = (y - x') - (x - x') by abel]; exact norm_sub_le _ _
  have hR : r ≤ max ‖y - x‖ ‖y - x'‖ := (le_max_left _ _).trans' (by linarith)
  have h := hC σ hσ x' hx' (y - x) (y - x') hab hR
  have hRa : max ‖y - x‖ ‖y - x'‖ ≤ 2 * ‖y - x‖ := max_le (by linarith [norm_nonneg (y - x)])
    (by linarith)
  have hRb : max ‖y - x‖ ‖y - x'‖ ≤ 2 * ‖y - x'‖ :=
    max_le (by linarith) (by linarith [norm_nonneg (y - x')])
  have key : ∀ t : ℝ, 0 ≤ t → max ‖y - x‖ ‖y - x'‖ ≤ 2 * t →
      (C + σ / p !) * ‖x - x'‖ * max ‖y - x‖ ‖y - x'‖ ^ p ≤
        (2 ^ p * C + 2 ^ p * σ / p !) * ‖x - x'‖ * t ^ p := by
    intro t ht hRt
    calc (C + σ / p !) * ‖x - x'‖ * max ‖y - x‖ ‖y - x'‖ ^ p
        ≤ (C + σ / p !) * ‖x - x'‖ * (2 * t) ^ p := by gcongr
      _ = _ := by rw [mul_pow]; ring
  exact ⟨h.trans (key _ (norm_nonneg _) hRa), h.trans (key _ (norm_nonneg _) hRb)⟩

/-! ### The regularization threshold -/

/-- The **regularization threshold** of the proof of Theorem 4.3 of [welzel2025local]:
$$\sigma_* = \inf\{\sigma > 0 \mid f(x_*) \le m_{x_*,\sigma}(s) \text{ for all } s\},$$
where $m_{x_*,\sigma}$ is `Optimization.regularizedModel (ftaylorSeries ℝ f xs) p σ`.

The infimum is `sInf`, which is $0$ for an empty set. In the paper's scaling the threshold is
$\sigma_*/(p+1)!$. Its properties are `Optimization.regularizationThreshold_spec`. -/
noncomputable def regularizationThreshold (f : E → ℝ) (p : ℕ) (xs : E) : ℝ :=
  sInf {σ : ℝ | 0 < σ ∧ ∀ s, f xs ≤ regularizedModel (ftaylorSeries ℝ f xs) p σ s}

/-- The threshold $\sigma_*$ is the infimum of the weights $\sigma > 0$ for which
$f(x_*) \le m_{x_*,\sigma}(s)$ for all $s$. -/
theorem regularizationThreshold_def (f : E → ℝ) (p : ℕ) (xs : E) :
    regularizationThreshold f p xs =
      sInf {σ : ℝ | 0 < σ ∧ ∀ s, f xs ≤ regularizedModel (ftaylorSeries ℝ f xs) p σ s} := rfl

/-- Overestimation at a global minimizer. Let $f$ be of class $C^p$ with $\nabla^p f$ Lipschitz with
constant $L$ on $E$, and let $x_*$ be a global minimizer of $f$. Then for every $\sigma \ge L$ and
every $s$, $f(x_*) \le m_{x_*,\sigma}(s)$. -/
theorem forall_le_regularizedModel_of_lipschitz (hf : ContDiff ℝ p f)
    (hL : IteratedFDerivLipschitzOn f p L univ) (hmin : IsMinOn f univ xs) {σ : ℝ}
    (hσ : L ≤ σ) (s : E) : f xs ≤ regularizedModel (ftaylorSeries ℝ f xs) p σ s :=
  (isMinOn_univ_iff.1 hmin (xs + s)).trans
    (le_taylorPolynomial_add_of_lipschitz convex_univ (fun _ _ => hf.contDiffAt) hL trivial
      trivial hσ)

/-- If $0$ is not a global minimizer of $T_{f,p}(x_*, \cdot)$, the weights for which the model at
$x_*$ stays above $f(x_*)$ are bounded below by a positive constant. -/
private theorem exists_pos_le_of_forall_le_regularizedModel
    (hT : ¬ IsMinOn (taylorPolynomial f p xs) univ 0) :
    ∃ σ₀ > 0, ∀ σ, (∀ s, f xs ≤ regularizedModel (ftaylorSeries ℝ f xs) p σ s) → σ₀ ≤ σ := by
  rw [isMinOn_univ_iff] at hT
  push Not at hT
  obtain ⟨s₀, hs₀⟩ := hT
  rw [taylorPolynomial_zero_right] at hs₀
  have hne : s₀ ≠ 0 := by rintro rfl; rw [taylorPolynomial_zero_right] at hs₀; exact lt_irrefl _ hs₀
  have hn : 0 < ‖s₀‖ ^ (p + 1) := by positivity
  have hfac : (0 : ℝ) < (p + 1)! := by positivity
  refine ⟨(f xs - taylorPolynomial f p xs s₀) * (p + 1)! / ‖s₀‖ ^ (p + 1),
    by have := sub_pos.2 hs₀; positivity, fun σ hσ => ?_⟩
  have h := hσ s₀
  rw [regularizedModel_def, ← taylorPolynomial_eq_taylorSum] at h
  rw [div_le_iff₀ hn]
  have : f xs - taylorPolynomial f p xs s₀ ≤ σ / ((p + 1)! : ℝ) * ‖s₀‖ ^ (p + 1) := by linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ hfac] at this
  linarith

/-- Properties of the regularization threshold, from the proof of Theorem 4.3 of
[welzel2025local]. Let $f$ be of class $C^p$ with $\nabla^p f$ Lipschitz with constant $L$ on $E$,
let $x_*$ be a global minimizer of $f$, and suppose that $0$ is not a global minimizer of
$T_{f,p}(x_*, \cdot)$. Then $\sigma_* = $ `Optimization.regularizationThreshold f p xs` satisfies
* $0 < \sigma_* \le L$;
* $f(x_*) \le m_{x_*,\sigma}(s)$ for every $\sigma \ge \sigma_*$ and every $s$;
* for every $\sigma < \sigma_*$ there is $s$ with $m_{x_*,\sigma}(s) < f(x_*)$.

The bound $\sigma_* \le L$ is the overestimation property
`le_taylorPolynomial_add_of_lipschitz`. -/
theorem regularizationThreshold_spec (hf : ContDiff ℝ p f)
    (hL : IteratedFDerivLipschitzOn f p L univ) (hmin : IsMinOn f univ xs)
    (hT : ¬ IsMinOn (taylorPolynomial f p xs) univ 0) :
    0 < regularizationThreshold f p xs ∧ regularizationThreshold f p xs ≤ L ∧
      (∀ σ, regularizationThreshold f p xs ≤ σ → ∀ s,
        f xs ≤ regularizedModel (ftaylorSeries ℝ f xs) p σ s) ∧
      ∀ σ < regularizationThreshold f p xs, ∃ s,
        regularizedModel (ftaylorSeries ℝ f xs) p σ s < f xs := by
  obtain ⟨σ₀, hσ₀, hlow⟩ := exists_pos_le_of_forall_le_regularizedModel hT
  set S := {σ : ℝ | 0 < σ ∧ ∀ s, f xs ≤ regularizedModel (ftaylorSeries ℝ f xs) p σ s}
  have hLS : L ∈ S := by
    have hL' := forall_le_regularizedModel_of_lipschitz hf hL hmin le_rfl
    exact ⟨hσ₀.trans_le (hlow L hL'), hL'⟩
  have hbdd : BddBelow S := ⟨0, fun σ hσ => hσ.1.le⟩
  have hlb : σ₀ ≤ sInf S := le_csInf ⟨L, hLS⟩ fun σ hσ => hlow σ hσ.2
  have hgt : ∀ σ, sInf S < σ → ∀ s, f xs ≤ regularizedModel (ftaylorSeries ℝ f xs) p σ s := by
    intro σ hσ s
    obtain ⟨σ', hσ'S, hσ'⟩ := exists_lt_of_csInf_lt ⟨L, hLS⟩ hσ
    exact (hσ'S.2 s).trans (regularizedModel_le_regularizedModel _ p hσ'.le s)
  refine ⟨hσ₀.trans_le hlb, csInf_le hbdd hLS, fun σ hσ s => ?_, fun σ hσ => ?_⟩
  · have hcl : IsClosed {t : ℝ | f xs ≤ regularizedModel (ftaylorSeries ℝ f xs) p t s} :=
      isClosed_le continuous_const (by simp only [regularizedModel_def]; fun_prop)
    have hsub : Ioi (sInf S) ⊆ {t : ℝ | f xs ≤ regularizedModel (ftaylorSeries ℝ f xs) p t s} :=
      fun t ht => hgt t ht s
    have := hcl.closure_subset_iff.2 hsub
    rw [closure_Ioi] at this
    exact this hσ
  · by_contra h
    push Not at h
    have hσS : σ ∈ S := ⟨hσ₀.trans_le (hlow σ h), h⟩
    exact absurd (csInf_le hbdd hσS) (not_le.2 hσ)

/-- Let $f$ be of class $C^p$ with $\nabla^p f$ Lipschitz with constant $L$ on $E$, let $x_*$ be a
global minimizer of $f$, and suppose that $0$ is not a global minimizer of $T_{f,p}(x_*, \cdot)$.
Then $f(x_*) \le m_{x_*,\sigma}(s)$ for all $s$ if and only if $\sigma \ge \sigma_*$. -/
theorem forall_le_regularizedModel_iff (hf : ContDiff ℝ p f)
    (hL : IteratedFDerivLipschitzOn f p L univ) (hmin : IsMinOn f univ xs)
    (hT : ¬ IsMinOn (taylorPolynomial f p xs) univ 0) (σ : ℝ) :
    (∀ s, f xs ≤ regularizedModel (ftaylorSeries ℝ f xs) p σ s) ↔
      regularizationThreshold f p xs ≤ σ := by
  obtain ⟨-, -, hge, hlt⟩ := regularizationThreshold_spec hf hL hmin hT
  refine ⟨fun h => not_lt.1 fun hσ => ?_, fun h => hge σ h⟩
  obtain ⟨s, hs⟩ := hlt σ hσ
  exact absurd (h s) (not_le.2 hs)

/-! ### Successful and unsuccessful iterations near $x_*$ -/

/-- For a weight $\sigma \ge 0$, the decrease of the Taylor polynomial dominates the decrease of the
model: $f(x) - m_{x,\sigma}(s) \le T_{f,p}(x, 0) - T_{f,p}(x, s)$. -/
theorem sub_regularizedModel_le_taylorDecrement (f : E → ℝ) (p : ℕ) (x : E) {σ : ℝ}
    (hσ : 0 ≤ σ) (s : E) :
    f x - regularizedModel (ftaylorSeries ℝ f x) p σ s ≤
      (ftaylorSeries ℝ f x).taylorDecrement p s := by
  have h0 := regularizedModel_ftaylorSeries_zero_right p σ f x
  rw [regularizedModel_zero_right] at h0
  rw [FormalMultilinearSeries.taylorDecrement_def, h0, regularizedModel_def]
  have : 0 ≤ σ / ((p + 1)! : ℝ) * ‖s‖ ^ (p + 1) := by positivity
  linarith

/-- (3.4) of [welzel2025local]. If $f$ is uniformly convex of degree $q$ around the critical point
$x_*$ on $K$, then $\nabla f(x) \ne 0$ for every $x \in K$ with $x \ne x_*$. -/
theorem _root_.IsUniformConvexMinOn.fderiv_ne_zero {K : Set E}
    (hxs : IsUniformConvexMinOn f K xs q μ) {x : E} (hx : x ∈ K) (hne : x ≠ xs) :
    fderiv ℝ f x ≠ 0 := by
  intro h0
  have h := hxs.uniformMonotone.mul_rpow_le_norm_fderiv hxs.one_lt hxs.mem hx hxs.fderiv_eq_zero
  rw [h0, norm_zero] at h
  have : 0 < μ * ‖x - xs‖ ^ (q - 1) :=
    mul_pos hxs.pos (Real.rpow_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 hne)) _)
  linarith

/-- Theorem 4.3 of [welzel2025local], unsuccessful iterations. Let $E$ be finite-dimensional, $f$ of
class $C^p$ with $\nabla^p f$ Lipschitz with constant $L$ on $E$, $x_*$ a global minimizer of $f$
that is not a global minimizer of $T_{f,p}(x_*, \cdot)$, $0 < \eta < 1$ and $\sigma_1 < \sigma_*$.
There is $r > 0$ such that for all $x \in B(x_*, r)$, all $\sigma \in [0, \sigma_1]$ and every
global minimizer $s$ of $m_{x,\sigma}$, the ratio satisfies $\rho < \eta$. -/
theorem exists_radius_reductionRatio_lt [FiniteDimensional ℝ E] (hf : ContDiff ℝ p f)
    (hL : IteratedFDerivLipschitzOn f p L univ) (hmin : IsMinOn f univ xs)
    (hT : ¬ IsMinOn (taylorPolynomial f p xs) univ 0) {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1)
    {σ₁ : ℝ} (hσ₁ : σ₁ < regularizationThreshold f p xs) :
    ∃ r > 0, ∀ x ∈ ball xs r, ∀ σ : ℝ, 0 ≤ σ → σ ≤ σ₁ → ∀ s : E,
      IsMinOn (regularizedModel (ftaylorSeries ℝ f x) p σ) univ s →
      reductionRatio f x s ((ftaylorSeries ℝ f x).taylorDecrement p s) < η := by
  obtain ⟨hpos, -, -, hlt⟩ := regularizationThreshold_spec hf hL hmin hT
  set σ₂ := max σ₁ 0
  obtain ⟨t, ht⟩ := hlt σ₂ (max_lt hσ₁ hpos)
  set c := f xs - regularizedModel (ftaylorSeries ℝ f xs) p σ₂ t
  have hc : 0 < c := sub_pos.2 ht
  have ht0 : t ≠ 0 := by
    rintro rfl
    rw [regularizedModel_ftaylorSeries_zero_right] at ht
    exact lt_irrefl _ ht
  have htpos : 0 < ‖t‖ := norm_pos_iff.2 ht0
  obtain ⟨C, hC0, hC⟩ := exists_abs_regularizedModel_sub_le hf hL xs (half_pos htpos)
  set K := (C + σ₂ / p !) * (2 * ‖t‖) ^ p
  have hK : 0 ≤ K := by positivity
  obtain ⟨δ, hδ, hδf⟩ := Metric.continuousAt_iff.1 hf.continuous.continuousAt
    (ε := η * c / (2 * (1 - η))) (by have := sub_pos.2 hη1; positivity)
  refine ⟨min (‖t‖ / 2) (min δ (c / (2 * (K + 1)))), by positivity,
    fun x hx σ hσ0 hσ s hs => ?_⟩
  simp only [mem_ball, lt_min_iff, dist_eq_norm] at hx
  obtain ⟨hx1, hx2, hx3⟩ := hx
  -- the model at `x` goes below `f xs - c / 2`
  set b := xs + t - x
  have hab : t - b = x - xs := by simp only [b]; abel
  have hb : ‖b‖ ≤ 2 * ‖t‖ := by
    have : b = t - (x - xs) := by simp only [b]; abel
    rw [this]; linarith [norm_sub_le t (x - xs)]
  have h42 := hC σ₂ (le_max_right _ _) x (by rw [mem_closedBall, dist_eq_norm]; exact hx1.le)
    t b hab ((le_max_left _ _).trans' (by linarith))
  have hmax : max ‖t‖ ‖b‖ ≤ 2 * ‖t‖ := max_le (by linarith) hb
  have h42' : |regularizedModel (ftaylorSeries ℝ f xs) p σ₂ t -
      regularizedModel (ftaylorSeries ℝ f x) p σ₂ b| ≤ K * ‖x - xs‖ := by
    refine h42.trans ?_
    rw [norm_sub_rev xs x]
    calc (C + σ₂ / p !) * ‖x - xs‖ * max ‖t‖ ‖b‖ ^ p
        ≤ (C + σ₂ / p !) * ‖x - xs‖ * (2 * ‖t‖) ^ p := by gcongr
      _ = K * ‖x - xs‖ := by ring
  have hKx : K * ‖x - xs‖ < c / 2 := by
    calc K * ‖x - xs‖ ≤ (K + 1) * ‖x - xs‖ := by nlinarith [norm_nonneg (x - xs)]
      _ < (K + 1) * (c / (2 * (K + 1))) := by gcongr
      _ = c / 2 := by field_simp
  have hms : regularizedModel (ftaylorSeries ℝ f x) p σ s < f xs - c / 2 := by
    have h1 := isMinOn_univ_iff.1 hs b
    have h2 := regularizedModel_le_regularizedModel (ftaylorSeries ℝ f x) p
      (hσ.trans (le_max_left σ₁ 0)) b
    have h3 := (abs_le.1 h42').1
    linarith
  -- the ratio
  have hd0 : 0 ≤ f x - f xs := sub_nonneg.2 (isMinOn_univ_iff.1 hmin x)
  have hd : f x - f xs < η * c / (2 * (1 - η)) := by
    have := hδf (by rw [dist_eq_norm]; exact hx2)
    rw [Real.dist_eq] at this
    exact (le_abs_self _).trans_lt this
  have hΔ := sub_regularizedModel_le_taylorDecrement f p x hσ0 s
  have hΔpos : 0 < (ftaylorSeries ℝ f x).taylorDecrement p s := by linarith
  rw [reductionRatio_def, div_lt_iff₀ hΔpos]
  have hnum : f x - f (x + s) ≤ f x - f xs := by
    linarith [isMinOn_univ_iff.1 hmin (x + s)]
  have h1η : 0 < 1 - η := sub_pos.2 hη1
  have : (1 - η) * (f x - f xs) < η * (c / 2) := by
    rw [lt_div_iff₀ (by positivity)] at hd
    linarith
  nlinarith

/-- Theorem 4.3 of [welzel2025local], successful iterations. Under the hypotheses of
`Optimization.exists_radius_reductionRatio_of_regularizationThreshold`, with $\eta < 1$, let
$\sigma_1 > \sigma_*$. There is $r > 0$ such that for all $x \in B(x_*, r)$ with $x \ne x_*$, all
$\sigma \ge \sigma_1$ and every global minimizer $s$ of $m_{x,\sigma}$, the ratio satisfies
$\rho \ge \eta$. -/
theorem exists_radius_le_reductionRatio [FiniteDimensional ℝ E] (hf : ContDiff ℝ p f)
    (hp : 1 ≤ p) (hL : IteratedFDerivLipschitzOn f p L univ)
    (hxs : IsUniformConvexMinOn f (closedBall xs rq) xs q μ) (hrq : 0 < rq) (hqp : q - 1 < p)
    (hmin : IsMinOn f univ xs) (hT : ¬ IsMinOn (taylorPolynomial f p xs) univ 0) {η : ℝ}
    (hη1 : η < 1) {σ₁ : ℝ} (hσ₁ : regularizationThreshold f p xs < σ₁) :
    ∃ r > 0, ∀ x ∈ ball xs r, x ≠ xs → ∀ σ : ℝ, σ₁ ≤ σ → ∀ s : E,
      IsMinOn (regularizedModel (ftaylorSeries ℝ f x) p σ) univ s →
      η ≤ reductionRatio f x s ((ftaylorSeries ℝ f x).taylorDecrement p s) := by
  obtain ⟨hpos, -, hge, -⟩ := regularizationThreshold_spec hf hL hmin hT
  set σs := regularizationThreshold f p xs
  obtain ⟨rx, ry, hrx, hrxy, hryq, H⟩ :=
    exists_radii_isLocalMin_regularizedModel hf hp hL hxs hrq hqp le_rfl hη1
  have hry : 0 < ry := by linarith
  obtain ⟨C, hC0, hC⟩ := abs_regularizedModel_sub_le hf hL xs (half_pos hry)
  set K := C + 2 ^ p * σs / (p ! : ℝ)
  have hK : 0 ≤ K := by positivity
  set ε := (σ₁ - σs) / ((p + 1)! : ℝ)
  have hε : 0 < ε := div_pos (sub_pos.2 hσ₁) (by positivity)
  set δ₀ := ε / 2 * (ry / 2) ^ (p + 1)
  have hδ₀ : 0 < δ₀ := by positivity
  obtain ⟨δ, hδ, hδf⟩ := Metric.continuousAt_iff.1 hf.continuous.continuousAt (ε := δ₀) hδ₀
  refine ⟨min rx (min δ (ε * ry / (4 * (K + 1)))), by positivity,
    fun x hx hne σ hσ s hs => ?_⟩
  simp only [mem_ball, lt_min_iff, dist_eq_norm] at hx
  obtain ⟨hx1, hx2, hx3⟩ := hx
  have hσ0 : 0 ≤ σ := (hpos.trans hσ₁).le.trans hσ
  -- points outside `closedBall xs ry` are not global minimizers
  have hout : ∀ b : E, ry < ‖x + b - xs‖ →
      regularizedModel (ftaylorSeries ℝ f x) p σ 0 <
        regularizedModel (ftaylorSeries ℝ f x) p σ b := by
    intro b hb
    set y := x + b
    have hxb : ‖x - xs‖ ≤ ry / 2 := by linarith
    have h42 := (hC σs hpos.le x (by rw [mem_closedBall, dist_eq_norm]; linarith) y
      (by linarith)).2
    have hyx : y - x = b := by simp only [y]; abel
    rw [hyx, norm_sub_rev xs x] at h42
    have hβ : ry / 2 < ‖b‖ := by
      have : y - xs = b + (x - xs) := by simp only [y]; abel
      have := norm_add_le b (x - xs)
      rw [← ‹y - xs = b + (x - xs)›] at this
      linarith
    have hmodel := regularizedModel_eq_add_sub (ftaylorSeries ℝ f x) p σ σs b
    have hσε : ε ≤ (σ - σs) / ((p + 1)! : ℝ) :=
      div_le_div_of_nonneg_right (sub_le_sub_right hσ σs) (by positivity)
    have hfs := hge σs le_rfl (y - xs)
    have hKd : K * ‖x - xs‖ ≤ ε * ry / 4 := by
      calc K * ‖x - xs‖ ≤ (K + 1) * ‖x - xs‖ := by nlinarith [norm_nonneg (x - xs)]
        _ ≤ (K + 1) * (ε * ry / (4 * (K + 1))) := by gcongr
        _ = ε * ry / 4 := by field_simp
    have hbp : (ry / 2) ^ p ≤ ‖b‖ ^ p := pow_le_pow_left₀ (by positivity) hβ.le p
    have key : f xs + δ₀ ≤ regularizedModel (ftaylorSeries ℝ f x) p σ b := by
      have h3 := (abs_le.1 h42).2
      have hpow : ‖b‖ ^ (p + 1) = ‖b‖ ^ p * ‖b‖ := pow_succ _ _
      have hb4 : ε * ‖b‖ ^ p * (‖b‖ / 2) ≥ δ₀ := by
        simp only [δ₀, pow_succ]
        have : ry / 2 / 2 ≤ ‖b‖ / 2 := by linarith
        have : 0 ≤ ε / 2 := by positivity
        calc ε / 2 * ((ry / 2) ^ p * (ry / 2)) ≤ ε / 2 * (‖b‖ ^ p * ‖b‖) := by gcongr
          _ = ε * ‖b‖ ^ p * (‖b‖ / 2) := by ring
      have hmid : K * ‖x - xs‖ * ‖b‖ ^ p ≤ ε * ‖b‖ ^ p * (‖b‖ / 2) := by
        have : K * ‖x - xs‖ ≤ ε * (‖b‖ / 2) := hKd.trans (by nlinarith)
        calc K * ‖x - xs‖ * ‖b‖ ^ p ≤ ε * (‖b‖ / 2) * ‖b‖ ^ p := by gcongr
          _ = _ := by ring
      have hreg : ε * ‖b‖ ^ (p + 1) ≤ (σ - σs) / ((p + 1)! : ℝ) * ‖b‖ ^ (p + 1) := by gcongr
      rw [hpow] at hreg
      nlinarith
    rw [regularizedModel_ftaylorSeries_zero_right]
    have := hδf (by rw [dist_eq_norm]; exact hx2)
    rw [Real.dist_eq] at this
    linarith [le_abs_self (f x - f xs)]
  have hmem : x + s ∈ closedBall xs ry := by
    rw [mem_closedBall, dist_eq_norm]
    by_contra h
    exact absurd (isMinOn_univ_iff.1 hs 0) (not_le.2 (hout s (not_le.1 h)))
  have hxK : x ∈ closedBall xs rq := by rw [mem_closedBall, dist_eq_norm]; linarith
  have hstep : IsFirstOrderARpStep f p 0 x σ s := by
    refine ⟨regularizedModel_lt_of_isMinOn_of_fderiv_ne_zero hs ?_, ?_⟩
    · rw [fderiv_regularizedModel_ftaylorSeries_zero hf.contDiffAt hp]
      exact hxs.fderiv_ne_zero hxK hne
    · rw [(hs.isLocalMin univ_mem).fderiv_eq_zero, norm_zero, zero_mul]
  exact (H x (by rw [mem_closedBall, dist_eq_norm]; exact hx1.le) σ hσ0).2 s hstep hmem

/-- **Theorem 4.3** of [welzel2025local]. Let $E$ be a finite-dimensional real inner product space,
let $f$ be of class $C^p$ with $p \ge 1$ and $\nabla^p f$ Lipschitz with constant $L$ on $E$, and
let $f$ be uniformly convex of degree $q$ with constant $\mu$ around the critical point $x_*$ on
$\bar B(x_*, r_q)$, $r_q > 0$, with $q - 1 < p$. Suppose that $x_*$ is a global minimizer of $f$
but $0$ is not a global minimizer of $T_{f,p}(x_*, \cdot)$, and let $0 < \eta < 1$. Let
$\sigma_* = $ `Optimization.regularizationThreshold f p xs`, which does not depend on $\eta$. For
every $\varepsilon > 0$ there is $r_\varepsilon > 0$ such that for all $x \in B(x_*, r_\varepsilon)$
with $x \ne x_*$, all $\sigma > 0$ and every global minimizer $s$ of $m_{x,\sigma}$, the ratio
$$\rho = \frac{f(x) - f(x + s)}{T_{f,p}(x, 0) - T_{f,p}(x, s)}$$
satisfies $\rho < \eta$ if $\sigma < \sigma_* - \varepsilon$, and $\rho \ge \eta$ if
$\sigma > \sigma_* + \varepsilon$.

The hypothesis $x \ne x_*$ replaces the paper's standing assumption $\nabla f(x_k) \ne 0$; at
$x = x_*$ the zero step can be a global minimizer of the model. Uniform convexity is
`IsUniformConvexMinOn`. The ratio is `Optimization.reductionRatio` with the predicted decrease
`FormalMultilinearSeries.taylorDecrement`. -/
theorem exists_radius_reductionRatio_of_regularizationThreshold [FiniteDimensional ℝ E]
    (hf : ContDiff ℝ p f) (hp : 1 ≤ p) (hL : IteratedFDerivLipschitzOn f p L univ)
    (hxs : IsUniformConvexMinOn f (closedBall xs rq) xs q μ) (hrq : 0 < rq) (hqp : q - 1 < p)
    (hmin : IsMinOn f univ xs) (hT : ¬ IsMinOn (taylorPolynomial f p xs) univ 0) {η : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ r > 0, ∀ x ∈ ball xs r, x ≠ xs → ∀ σ : ℝ, 0 < σ → ∀ s : E,
      IsMinOn (regularizedModel (ftaylorSeries ℝ f x) p σ) univ s →
      (σ < regularizationThreshold f p xs - ε →
          reductionRatio f x s ((ftaylorSeries ℝ f x).taylorDecrement p s) < η) ∧
        (regularizationThreshold f p xs + ε < σ →
          η ≤ reductionRatio f x s ((ftaylorSeries ℝ f x).taylorDecrement p s)) := by
  obtain ⟨r₁, hr₁, h₁⟩ := exists_radius_reductionRatio_lt hf hL hmin hT hη0 hη1
    (σ₁ := regularizationThreshold f p xs - ε) (by linarith)
  obtain ⟨r₂, hr₂, h₂⟩ := exists_radius_le_reductionRatio hf hp hL hxs hrq hqp hmin hT hη1
    (σ₁ := regularizationThreshold f p xs + ε) (by linarith)
  exact ⟨min r₁ r₂, lt_min hr₁ hr₂, fun x hx hne σ hσ s hs =>
    ⟨fun h => h₁ x (ball_subset_ball (min_le_left _ _) hx) σ hσ.le h.le s hs,
      fun h => h₂ x (ball_subset_ball (min_le_right _ _) hx) hne σ h.le s hs⟩⟩

/-! ### The threshold walk -/

section Walk

variable {a b : ℕ} {cs : ℤ} {c : ℕ → ℤ}

/-- The displacement of the threshold walk $c_{k+1} = c_k - a$ if $c_* \le c_k$ and
$c_{k+1} = c_k + b$ otherwise: over $n$ steps from $k$,
$$c_{k+n} - c_k = U\,(a + b) - n\,a,$$
where $U$ is the number of $j \in [k, k + n)$ with $c_j < c_*$. -/
theorem sub_eq_card_mul_of_threshold_walk
    (hc : ∀ k, c (k + 1) = if cs ≤ c k then c k - a else c k + b) (k n : ℕ) :
    c (k + n) - c k =
      ((Finset.Ico k (k + n)).filter (fun j => c j < cs)).card * ((a : ℤ) + b) - n * a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← add_assoc, hc, Finset.card_filter, Finset.sum_Ico_succ_top (by omega),
      ← Finset.card_filter]
    push_cast
    split_ifs with h₁ h₂ h₂
    · omega
    · linarith
    · linarith
    · omega

/-- The threshold walk with $b > 0$ reaches $c_k \ge c_*$. -/
theorem exists_le_of_threshold_walk
    (hc : ∀ k, c (k + 1) = if cs ≤ c k then c k - a else c k + b) (hb : 0 < b) :
    ∃ K, cs ≤ c K := by
  suffices ∀ n k, (cs - c k).toNat ≤ n → ∃ K, cs ≤ c K from this _ 0 le_rfl
  intro n
  induction n with
  | zero => intro k hk; exact ⟨k, by omega⟩
  | succ n ih =>
    intro k hk
    by_cases h : cs ≤ c k
    · exact ⟨k, h⟩
    · refine ih (k + 1) ?_
      rw [hc]
      split_ifs
      omega

/-- The window $[c_* - a, c_* + b)$ is invariant under the threshold walk. -/
theorem mem_Ico_succ_of_threshold_walk
    (hc : ∀ k, c (k + 1) = if cs ≤ c k then c k - a else c k + b) {k : ℕ}
    (hk : c k ∈ Set.Ico (cs - a) (cs + b)) : c (k + 1) ∈ Set.Ico (cs - a) (cs + b) := by
  rw [hc]
  simp only [Set.mem_Ico] at hk ⊢
  split_ifs <;> omega

/-- If $a, b > 0$, the threshold walk enters the window $[c_* - a, c_* + b)$. -/
theorem exists_mem_Ico_of_threshold_walk
    (hc : ∀ k, c (k + 1) = if cs ≤ c k then c k - a else c k + b) (ha : 0 < a) (hb : 0 < b) :
    ∃ K, c K ∈ Set.Ico (cs - a) (cs + b) := by
  suffices ∀ n k, (c k - cs).natAbs ≤ n → ∃ K, c K ∈ Set.Ico (cs - a) (cs + b) from
    this _ 0 le_rfl
  intro n
  induction n with
  | zero => intro k hk; exact ⟨k, by simp only [Set.mem_Ico]; omega⟩
  | succ n ih =>
    intro k hk
    by_cases h : c k ∈ Set.Ico (cs - a) (cs + b)
    · exact ⟨k, h⟩
    by_cases h' : c (k + 1) ∈ Set.Ico (cs - a) (cs + b)
    · exact ⟨k + 1, h'⟩
    refine ih (k + 1) ?_
    simp only [Set.mem_Ico, not_and_or, not_le, not_lt] at h h'
    rw [hc] at h' ⊢
    split_ifs at h' ⊢ <;> omega

/-- The **threshold walk** of the proof of Theorem 4.4 of [welzel2025local]. Let $a, b \in
\mathbb{N}$ with $b > 0$, $c_* \in \mathbb{Z}$ and $c \colon \mathbb{N} \to \mathbb{Z}$ with
$c_{k+1} = c_k - a$ if $c_* \le c_k$ and $c_{k+1} = c_k + b$ otherwise. There is $K$ such that for
every $k \ge K$, $c_{k+a+b} = c_k$ and exactly $a$ of the indices $j \in [k, k + a + b)$ satisfy
$c_j < c_*$.

Neither coprimality of $a$ and $b$ nor $a > 0$ is needed. For $a > 0$ the walk enters the window
$[c_* - a, c_* + b)$ and stays there; for $a = 0$ it is eventually constant. -/
theorem eventually_periodic_of_threshold_walk (hb : 0 < b)
    (hc : ∀ k, c (k + 1) = if cs ≤ c k then c k - a else c k + b) :
    ∃ K, ∀ k ≥ K, c (k + a + b) = c k ∧
      ((Finset.Ico k (k + a + b)).filter (fun j => c j < cs)).card = a := by
  suffices h : ∃ K, ∀ k ≥ K, |c (k + a + b) - c k| < a + b by
    obtain ⟨K, hK⟩ := h
    refine ⟨K, fun k hk => ?_⟩
    have h1 := hK k hk
    have h2 := sub_eq_card_mul_of_threshold_walk hc k (a + b)
    rw [← add_assoc] at h2
    rw [h2] at h1
    set U := ((Finset.Ico k (k + a + b)).filter (fun j => c j < cs)).card
    have hab : (0 : ℤ) < a + b := by omega
    have hU : (U : ℤ) = a := by
      have : ((U : ℤ) - a) * (a + b) = U * (a + b) - ((a + b : ℕ) : ℤ) * a := by push_cast; ring
      rw [← this, abs_mul, abs_of_pos hab] at h1
      have : |(U : ℤ) - a| < 1 := by nlinarith [abs_nonneg ((U : ℤ) - a)]
      rw [abs_lt] at this
      omega
    refine ⟨?_, by exact_mod_cast hU⟩
    rw [← sub_eq_zero, h2, hU]; push_cast; ring
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · obtain ⟨K, hK⟩ := exists_le_of_threshold_walk hc hb
    have hconst : ∀ n, c (K + n) = c K := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih => rw [← add_assoc, hc, ih]; simp [hK]
    refine ⟨K, fun k hk => ?_⟩
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [show K + n + 0 + b = K + (n + b) by ring, hconst, hconst]
    simpa using hb
  · obtain ⟨K, hK⟩ := exists_mem_Ico_of_threshold_walk hc ha hb
    have hW : ∀ n, c (K + n) ∈ Set.Ico (cs - a) (cs + b) := by
      intro n
      induction n with
      | zero => exact hK
      | succ n ih => exact mem_Ico_succ_of_threshold_walk hc ih
    refine ⟨K, fun k hk => ?_⟩
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hk
    have h1 := hW n
    have h2 := hW (n + a + b)
    rw [← add_assoc, ← add_assoc] at h2
    simp only [Set.mem_Ico] at h1 h2
    rw [abs_lt]
    constructor <;> omega

end Walk

/-! ### Oscillation of the regularization weight -/

/-- Let $\gamma > 1$, $\sigma_0 > 0$, $\sigma_* > 0$ and $b > 0$, and suppose that
$\gamma^{c/b}\sigma_0 \ne \sigma_*$ for every $c \in \mathbb{Z}$. Then there are
$c_* \in \mathbb{Z}$ and $\varepsilon > 0$ such that for every $c \in \mathbb{Z}$,
$\gamma^{c/b}\sigma_0 > \sigma_* + \varepsilon$ if $c \ge c_*$, and
$\gamma^{c/b}\sigma_0 < \sigma_* - \varepsilon$ if $c < c_*$. -/
theorem exists_threshold_index_gap {γ σ₀ σs : ℝ} (hγ : 1 < γ) (hσ₀ : 0 < σ₀) (hσs : 0 < σs)
    {b : ℕ} (hb : 0 < b) (hne : ∀ c : ℤ, γ ^ ((c : ℝ) / b) * σ₀ ≠ σs) :
    ∃ cs : ℤ, ∃ ε > 0, ∀ c : ℤ, (cs ≤ c → σs + ε < γ ^ ((c : ℝ) / b) * σ₀) ∧
      (c < cs → γ ^ ((c : ℝ) / b) * σ₀ < σs - ε) := by
  set g : ℤ → ℝ := fun c => γ ^ ((c : ℝ) / b) * σ₀ with hg
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hmono : Monotone g := fun c c' h => mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le hγ.le
      (div_le_div_of_nonneg_right (by exact_mod_cast h) hb'.le)) hσ₀.le
  set l := b * Real.log (σs / σ₀) / Real.log γ
  have hiff : ∀ c : ℤ, σs < g c ↔ l < c := by
    intro c
    have hlog : 0 < Real.log γ := Real.log_pos hγ
    simp only [hg, l]
    rw [← div_lt_iff₀ hσ₀, Real.lt_rpow_iff_log_lt (div_pos hσs hσ₀) (by linarith),
      div_lt_iff₀ hlog, div_mul_eq_mul_div, lt_div_iff₀ hb', mul_comm]
  set cs := ⌊l⌋ + 1
  have h1 : σs < g cs := (hiff cs).2 (by simp only [cs]; push_cast; exact Int.lt_floor_add_one l)
  have h2 : g (cs - 1) < σs := by
    refine lt_of_le_of_ne (not_lt.1 fun h => ?_) (hne _)
    have := (hiff _).1 h
    simp only [cs, add_sub_cancel_right] at this
    exact absurd (Int.floor_le l) (not_le.2 this)
  set ε := min (g cs - σs) (σs - g (cs - 1)) / 2
  have hε : 0 < ε := by simp only [ε]; exact half_pos (lt_min (by linarith) (by linarith))
  have hε1 : ε < g cs - σs := by
    have := min_le_left (g cs - σs) (σs - g (cs - 1)); simp only [ε]; linarith
  have hε2 : ε < σs - g (cs - 1) := by
    have := min_le_right (g cs - σs) (σs - g (cs - 1)); simp only [ε]; linarith
  refine ⟨cs, ε, hε, fun c => ⟨fun hc => ?_, fun hc => ?_⟩⟩
  · have := hmono hc; simp only [hg] at this ⊢; linarith
  · have := hmono (show c ≤ cs - 1 by omega); simp only [hg] at this ⊢; linarith

/-- **Theorem 4.4** of [welzel2025local], with a corrected hypothesis on $\sigma_0$. Let $f$, $x_*$,
$q$, $\mu$ and $r_q$ be as in `Optimization.exists_radius_reductionRatio_of_regularizationThreshold`
($x_*$ is a global minimizer of $f$ but $0$ is not a global minimizer of $T_{f,p}(x_*, \cdot)$), and
let $\sigma_* = $ `Optimization.regularizationThreshold f p xs`. Let $a, b \in \mathbb{N}$ with
$b > 0$, $\theta \in \mathbb{R}$, and let $P$ be AR constants with
$\gamma_1 = \gamma_2^{-a/b}$ and $\gamma_2^{c/b}\sigma_0 \ne \sigma_*$ for every $c \in \mathbb{Z}$.
There is $\delta > 0$ such that every first-order ARp run $(x_k, s_k, \sigma_k)$ with
$\|x_0 - x_*\| \le \delta$, with the exact updates $\sigma_{k+1} = \gamma_1\sigma_k$ if
$\rho_k \ge \eta_1$ and $\sigma_{k+1} = \gamma_2\sigma_k$ otherwise, and with $s_k$ a global
minimizer of $m_{x_k,\sigma_k}$ for every $k$, has the following property: there is $K$ such that
for every $k \ge K$, $\sigma_{k+a+b} = \sigma_k$ and exactly $a$ of the iterations
$j \in [k, k + a + b)$ are unsuccessful ($\rho_j < \eta_1$). Hence the weights eventually cycle,
and the ratio of unsuccessful to successful iterations in each cycle is $a/b$.

**Correction.** The paper assumes only $\sigma_0 \ne \sigma_*$. Its proof chooses
$\varepsilon < \inf_{c \in \mathbb{Z}} |\gamma_2^{c/b}\sigma_0 - \sigma_*|$, which is $0$ when
$\sigma_*$ lies on the grid $\{\gamma_2^{c/b}\sigma_0\}$; then Theorem 4.3 decides nothing at the
iterations with $\sigma_k = \sigma_*$. The hypothesis here excludes this case.

The run is `Optimization.IsFirstOrderARpRun f p θ P x s σ` and $\rho_k$ is
`Optimization.taylorRatio f p x s k`; the paper's single threshold $\eta$ is $\eta_1$. The iterates
stay near $x_*$ by `Optimization.IsFirstOrderARpRun.mem_closedBall_or_lt`, since $x_*$ is a global
minimizer; then Theorem 4.3 and `Optimization.eventually_periodic_of_threshold_walk` apply to the
exponents $c_k$ with $\sigma_k = \gamma_2^{c_k/b}\sigma_0$. -/
theorem IsFirstOrderARpRun.eventually_periodic_sigma [FiniteDimensional ℝ E]
    (hf : ContDiff ℝ p f) (hp : 1 ≤ p) (hL : IteratedFDerivLipschitzOn f p L univ)
    (hxs : IsUniformConvexMinOn f (closedBall xs rq) xs q μ) (hrq : 0 < rq) (hqp : q - 1 < p)
    (hmin : IsMinOn f univ xs) (hT : ¬ IsMinOn (taylorPolynomial f p xs) univ 0) {a b : ℕ}
    (hb : 0 < b) (θ : ℝ) (P : ARParams)
    (hγ : P.γ₁ = P.γ₂ ^ (-(a : ℝ) / b))
    (hσ₀ : ∀ c : ℤ, P.γ₂ ^ ((c : ℝ) / b) * P.σ₀ ≠ regularizationThreshold f p xs) :
    ∃ δ > 0, ∀ (x s : ℕ → E) (σ : ℕ → ℝ), IsFirstOrderARpRun f p θ P x s σ →
      ‖x 0 - xs‖ ≤ δ →
      (∀ k, σ (k + 1) = if P.η₁ ≤ taylorRatio f p x s k then P.γ₁ * σ k else P.γ₂ * σ k) →
      (∀ k, IsMinOn (regularizedModel (ftaylorSeries ℝ f (x k)) p (σ k)) univ (s k)) →
      ∃ K, ∀ k ≥ K, σ (k + a + b) = σ k ∧
        ((Finset.Ico k (k + a + b)).filter (fun j => taylorRatio f p x s j < P.η₁)).card = a := by
  obtain ⟨hpos, -, hge, -⟩ := regularizationThreshold_spec hf hL hmin hT
  set σs := regularizationThreshold f p xs
  set g : ℤ → ℝ := fun c => P.γ₂ ^ ((c : ℝ) / b) * P.σ₀ with hg
  obtain ⟨cs, ε, hε, hcs⟩ := exists_threshold_index_gap P.one_lt_γ₂ P.σ₀_pos hpos hb hσ₀
  have hη1 : P.η₁ < 1 := P.η₁_le_η₂.trans_lt P.η₂_lt_one
  obtain ⟨r, hr, H⟩ := exists_radius_reductionRatio_of_regularizationThreshold hf hp hL hxs hrq
    hqp hmin hT P.η₁_pos hη1 hε
  set r' := min rq (r / 2)
  have hr' : 0 < r' := lt_min hrq (half_pos hr)
  have hxs' : IsUniformConvexMinOn f (closedBall xs r') xs q μ :=
    hxs.mono (closedBall_subset_closedBall (min_le_left _ _)) (mem_closedBall_self hr'.le)
  obtain ⟨δ, hδ, Hδ⟩ := IsFirstOrderARpRun.mem_closedBall_or_lt hf hp hL hxs' hr' hqp P θ
  refine ⟨δ, hδ, fun x s σ hrun hx0 hupd hglob => ?_⟩
  have hin : ∀ k, x k ∈ ball xs r := by
    rcases Hδ x s σ hrun hx0 with h | ⟨k, -, hlt, -⟩
    · exact fun k => closedBall_subset_ball (lt_of_le_of_lt (min_le_right _ _)
        (half_lt_self hr)) (h k)
    · exact absurd (isMinOn_univ_iff.1 hmin (x k)) (not_le.2 hlt)
  -- the outcome of each iteration is decided by the side of `σs` on which `σ k` lies
  have key : ∀ k, (σs + ε < σ k → P.η₁ ≤ taylorRatio f p x s k) ∧
      (σ k < σs - ε → taylorRatio f p x s k < P.η₁) := by
    intro k
    rw [taylorRatio_def]
    by_cases hk : x k = xs
    · have hdec := (hrun.step k).decrease
      rw [regularizedModel_ftaylorSeries_zero_right] at hdec
      refine ⟨fun h => ?_, fun _ => ?_⟩
      · rw [hk] at hdec
        exact absurd (hge (σ k) (by linarith) (s k)) (not_le.2 hdec)
      · have hΔ := lt_taylorDecrement_of_regularizedModel_lt (hrun.step k).decrease
        have h0 : 0 ≤ σ k / ((p + 1)! : ℝ) * ‖s k‖ ^ (p + 1) := by
          have := hrun.sigma_pos k; positivity
        have hΔpos : 0 < (ftaylorSeries ℝ f (x k)).taylorDecrement p (s k) := by linarith
        have hfs := isMinOn_univ_iff.1 hmin (x k + s k)
        rw [hk] at hΔpos hfs ⊢
        rw [reductionRatio_def, div_lt_iff₀ hΔpos]
        nlinarith [mul_pos P.η₁_pos hΔpos]
    · exact (H (x k) (hin k) hk (σ k) (hrun.sigma_pos k) (s k) (hglob k)).symm
  -- the exponents
  let c : ℕ → ℤ := fun k =>
    Nat.rec (motive := fun _ => ℤ) 0 (fun _ ck => if cs ≤ ck then ck - a else ck + b) k
  have hc : ∀ k, c (k + 1) = if cs ≤ c k then c k - a else c k + b := fun k => rfl
  have hγ₂ : 0 < P.γ₂ := P.γ₂_pos
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  have hσc : ∀ k, σ k = g (c k) := by
    intro k
    induction k with
    | zero => simp [hg, c, hrun.sigma_zero]
    | succ k ih =>
      rw [hupd, hc]
      rcases le_or_gt cs (c k) with hck | hck
      · have h1 : P.η₁ ≤ taylorRatio f p x s k := (key k).1 (by rw [ih]; exact (hcs _).1 hck)
        simp only [h1, hck, ↓reduceIte, ih, hγ, hg]
        rw [← mul_assoc, ← Real.rpow_add hγ₂]
        congr 2
        push_cast; field_simp; ring
      · have h1 : ¬ P.η₁ ≤ taylorRatio f p x s k :=
          not_le.2 ((key k).2 (by rw [ih]; exact (hcs _).2 hck))
        simp only [h1, not_le.2 hck, ↓reduceIte, ih, hg]
        rw [← mul_assoc]
        congr 1
        rw [show P.γ₂ * P.γ₂ ^ ((c k : ℝ) / b) = P.γ₂ ^ (1 + (c k : ℝ) / b) by
          rw [Real.rpow_add hγ₂, Real.rpow_one]]
        congr 1
        push_cast; field_simp; ring
  have hsucc : ∀ k, taylorRatio f p x s k < P.η₁ ↔ c k < cs := by
    intro k
    constructor
    · intro h
      refine lt_of_not_ge fun hck => ?_
      exact absurd ((key k).1 (hσc k ▸ (hcs (c k)).1 hck)) (not_le.2 h)
    · intro h
      exact (key k).2 (hσc k ▸ (hcs (c k)).2 h)
  obtain ⟨K, hK⟩ := eventually_periodic_of_threshold_walk hb hc
  refine ⟨K, fun k hk => ⟨by rw [hσc, hσc, (hK k hk).1], ?_⟩⟩
  rw [Finset.filter_congr (fun j _ => hsucc j)]
  exact (hK k hk).2

end Optimization
