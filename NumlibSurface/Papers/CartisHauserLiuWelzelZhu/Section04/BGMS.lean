/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import NumlibSurface.Papers.CartisHauserLiuWelzelZhu.Section01

/-!
# Cartis, Hauser, Liu, Welzel and Zhu, §4.6: the BGMS step control strategy

§4.6 of [cartis2026efficient] compares Procedure 4.1 with the update of Birgin, Gardenghi,
Martínez and Santos [birgin2020use] (their Algorithm 4.1), stated as Procedure 4.2. That update
first tries a step without regularization ($\sigma_k = 0$), rejects long or overly optimistic steps
without evaluating $f$ by the test (29), skips the test after $J$ consecutive rejections, and
accepts a step only under the sufficient decrease $f(x_k + s_k) \le f(x_k) - \alpha\|s_k\|^{p+1}$.
It keeps a counter $j_k$ of consecutive rejections and an initial weight $\sigma^{\mathrm{ini}}_k$.
This module states (29), Procedure 4.2 and the variant AR$p$-BGMS of Table 1, with the elementary
properties of the procedure. The setting is $\mathbb{R}^d$ in coordinates
(`EuclideanSpace ℝ (Fin d)`), since (29) uses the sup norm.

## Main definitions

* (29), `CartisHauserLiuWelzelZhu.eq_29`: the BGMS pre-rejection test.
* Procedure 4.2, `CartisHauserLiuWelzelZhu.BGMSParams`: its parameters.
* Procedure 4.2, `CartisHauserLiuWelzelZhu.procedure_4_2`: the BGMS update on the state
  $(x_k, \sigma_k, j_k, \sigma^{\mathrm{ini}}_k)$.
* Table 1, `CartisHauserLiuWelzelZhu.ARpBGMS`: AR$p$-BGMS.

## Main results

* Procedure 4.2, `CartisHauserLiuWelzelZhu.procedure_4_2_spec`: $\sigma^{\mathrm{ini}}_{k+1} \ge
  \sigma_{\min}$, and a step is either accepted with sufficient decrease and $j_{k+1} = 0$,
  $\sigma_{k+1} = 0$, or rejected with $j_{k+1} = j_k + 1$.
* Procedure 4.2, `CartisHauserLiuWelzelZhu.exists_procedure_4_2`: the procedure is well posed.
* §4.6, `CartisHauserLiuWelzelZhu.procedure_4_2_accept_of_le` and
  `CartisHauserLiuWelzelZhu.procedure_4_2_reject_of_not_eq_29`: the safeguarded pre-rejection.
* Procedure 4.2, `CartisHauserLiuWelzelZhu.procedure_4_2_sigma_nonneg`: the weights stay
  nonnegative, and positive after a rejection.
* Table 1, `CartisHauserLiuWelzelZhu.ARpBGMS.sigma_nonneg`: along AR$p$-BGMS,
  $\sigma_k \ge 0$ and $\sigma^{\mathrm{ini}}_k \ge \sigma_{\min}$ for $k \ge 1$.

## Conventions

* A step that "could not be found" is `none : Option (EuclideanSpace ℝ (Fin d))`.
* $\|s\|_\infty$ is `CartisHauserLiuWelzelZhu.supNorm`, the norm of the coordinate vector.

## Deviations from the source

* **Procedure 4.2** (reading). The procedure is a relation on the extended state
  $(x_k, \sigma_k, j_k, \sigma^{\mathrm{ini}}_k)$, and the missing step of line 1 is an explicit
  option; a missing step is admitted only for $\sigma_k = 0$. The OCR's "$t_k(\theta)$" and
  "$t_k(()$" in line 4 are $t_k(\mathbf{0})$. See `CartisHauserLiuWelzelZhu.procedure_4_2`.
* **AR$p$-BGMS** (reading). The initial weight $\sigma^{\mathrm{ini}}_0$, computed in the source by
  (3), is a parameter $\sigma^{\mathrm{ini}}_0 > 0$; Algorithm 1.1 is restated for the extended
  state, with $\sigma_0 = 0$. See `CartisHauserLiuWelzelZhu.ARpBGMS`.

## Not formalized

* **The complexity guarantee of BGMS.** A result of [birgin2020use], not of this paper.
* **The comparison of §4.6 and Figures 11–12.** Numerical observations.
-/

noncomputable section

namespace CartisHauserLiuWelzelZhu

variable {d : ℕ}

/-- The sup norm $\|v\|_\infty = \max_i |v_i|$ of $v \in \mathbb{R}^d$, in coordinates (it is $0$
for $d = 0$). -/
def supNorm (v : EuclideanSpace ℝ (Fin d)) : ℝ := ‖WithLp.ofLp v‖

/-- For $r \ge 0$, $\|v\|_\infty \le r$ if and only if $|v_i| \le r$ for every coordinate $i$. -/
theorem supNorm_le_iff {v : EuclideanSpace ℝ (Fin d)} {r : ℝ} (hr : 0 ≤ r) :
    supNorm v ≤ r ↔ ∀ i, |v i| ≤ r :=
  pi_norm_le_iff_of_nonneg hr

/-- **Equation (29)** of [cartis2026efficient], the pre-rejection test of [birgin2020use]. Let
$\hat\eta_1, \hat\eta_2 \in \mathbb{R}$, $f : \mathbb{R}^d \to \mathbb{R}$, $p \in \mathbb{N}$ and
$x_k, s_k \in \mathbb{R}^d$. The step passes the test if
$$\frac{t_k(0) - t_k(s_k)}{\max\{1, |t_k(0)|\}} \le \hat\eta_1 \quad\text{and}\quad
  \frac{\|s_k\|_\infty}{\max\{1, \|x_k\|_\infty\}} \le \hat\eta_2,$$
where $t_k = t^p_{x_k}$ is the Taylor expansion (1). The step is rejected without evaluating $f$
when the test fails. -/
def eq_29 (ηhat₁ ηhat₂ : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) (p : ℕ)
    (x s : EuclideanSpace ℝ (Fin d)) : Prop :=
  (eq_1 f p x 0 - eq_1 f p x s) / max 1 |eq_1 f p x 0| ≤ ηhat₁ ∧
    supNorm s / max 1 (supNorm x) ≤ ηhat₂

/-- The parameters of **Procedure 4.2** of [cartis2026efficient]: $\hat\eta_1, \hat\eta_2 > 0$,
$J \in \mathbb{N}$, $\alpha > 0$, $0 < \gamma_1 < 1 < \gamma_2$ and $\sigma_{\min} > 0$. -/
structure BGMSParams where
  /-- The threshold $\hat\eta_1$ on the relative predicted decrease. -/
  ηhat₁ : ℝ
  /-- The threshold $\hat\eta_2$ on the relative step size. -/
  ηhat₂ : ℝ
  /-- The number $J$ of consecutive rejections after which (29) is skipped. -/
  J : ℕ
  /-- The constant $\alpha$ of the sufficient decrease condition. -/
  α : ℝ
  /-- The decrease factor $\gamma_1$. -/
  γ₁ : ℝ
  /-- The increase factor $\gamma_2$. -/
  γ₂ : ℝ
  /-- The lower bound $\sigma_{\min}$ on the initial weight. -/
  σmin : ℝ
  ηhat₁_pos : 0 < ηhat₁
  ηhat₂_pos : 0 < ηhat₂
  α_pos : 0 < α
  γ₁_pos : 0 < γ₁
  γ₁_lt_one : γ₁ < 1
  one_lt_γ₂ : 1 < γ₂
  σmin_pos : 0 < σmin

open Classical in
/-- **Procedure 4.2** of [cartis2026efficient] (the BGMS update, Algorithm 4.1 of
[birgin2020use]), as a relation between the state $(x_k, \sigma_k, j_k, \sigma^{\mathrm{ini}}_k)$
with the step $s_k$ (`none` if no step could be found) and the next state
$(x_{k+1}, \sigma_{k+1}, j_{k+1}, \sigma^{\mathrm{ini}}_{k+1})$:
* if $\sigma_k = 0$ and no $s_k$ could be found, then $j_{k+1} = j_k + 1$, $x_{k+1} = x_k$ and
  $\sigma_{k+1} = \sigma^{\mathrm{ini}}_k$;
* otherwise, if $j_k \ge J$ or the test (29) holds, and
  $f(x_k + s_k) \le f(x_k) - \alpha\|s_k\|^{p+1}$, then $j_{k+1} = 0$,
  $x_{k+1} = x_k + s_k$ and $\sigma_{k+1} = 0$;
* otherwise $j_{k+1} = j_k + 1$, $x_{k+1} = x_k$, and $\sigma_{k+1} = \sigma^{\mathrm{ini}}_k$ if
  $\sigma_k = 0$ and $\sigma_{k+1} = \gamma_2\sigma_k$ if $\sigma_k \ne 0$;

and in every case (line 14)
$\sigma^{\mathrm{ini}}_{k+1} = \max\{\gamma_1\sigma_k, \gamma_1\sigma^{\mathrm{ini}}_k,
\sigma_{\min}\}$.

**Reading.** The branch of lines 3–13 needs a step $s_k$; a missing step with $\sigma_k \ne 0$
admits no outcome (for $\sigma_k > 0$ the model has a global minimizer). In line 4 the OCR prints
$t_k(\theta)$ and $t_k(()$ for $t_k(\mathbf{0})$. -/
def procedure_4_2 (P : BGMSParams) (f : EuclideanSpace ℝ (Fin d) → ℝ) (p : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) (σ : ℝ) (j : ℕ) (σini : ℝ)
    (s : Option (EuclideanSpace ℝ (Fin d))) (x' : EuclideanSpace ℝ (Fin d)) (σ' : ℝ) (j' : ℕ)
    (σini' : ℝ) : Prop :=
  (match s with
    | none => σ = 0 ∧ j' = j + 1 ∧ x' = x ∧ σ' = σini
    | some s =>
      if P.J ≤ j ∨ eq_29 P.ηhat₁ P.ηhat₂ f p x s then
        if f (x + s) ≤ f x - P.α * ‖s‖ ^ (p + 1) then j' = 0 ∧ x' = x + s ∧ σ' = 0
        else j' = j + 1 ∧ x' = x ∧ σ' = if σ = 0 then σini else P.γ₂ * σ
      else j' = j + 1 ∧ x' = x ∧ σ' = if σ = 0 then σini else P.γ₂ * σ) ∧
    σini' = max (max (P.γ₁ * σ) (P.γ₁ * σini)) P.σmin

section Spec

variable {P : BGMSParams} {f : EuclideanSpace ℝ (Fin d) → ℝ} {p : ℕ}
  {x x' : EuclideanSpace ℝ (Fin d)} {σ σ' σini σini' : ℝ} {j j' : ℕ}
  {s : Option (EuclideanSpace ℝ (Fin d))}

/-- **Procedure 4.2** of [cartis2026efficient], properties. For every outcome of the procedure,
$\sigma^{\mathrm{ini}}_{k+1} \ge \sigma_{\min}$, and either
1. a step $s_k$ was found, $x_{k+1} = x_k + s_k$,
   $f(x_k + s_k) \le f(x_k) - \alpha\|s_k\|^{p+1}$, $j_{k+1} = 0$ and $\sigma_{k+1} = 0$; or
2. $x_{k+1} = x_k$, $j_{k+1} = j_k + 1$, and $\sigma_{k+1}$ is $\sigma^{\mathrm{ini}}_k$ if
   $\sigma_k = 0$ and $\gamma_2\sigma_k$ otherwise.

So a step is accepted only with sufficient decrease, and $j_k$ counts the consecutive
rejections. -/
theorem procedure_4_2_spec (h : procedure_4_2 P f p x σ j σini s x' σ' j' σini') :
    P.σmin ≤ σini' ∧
      ((∃ s₀, s = some s₀ ∧ x' = x + s₀ ∧ f (x + s₀) ≤ f x - P.α * ‖s₀‖ ^ (p + 1) ∧ j' = 0 ∧
          σ' = 0) ∨
        (x' = x ∧ j' = j + 1 ∧ σ' = if σ = 0 then σini else P.γ₂ * σ)) := by
  obtain ⟨hs, hini⟩ := h
  refine ⟨hini ▸ le_max_right _ _, ?_⟩
  rcases s with _ | s₀
  · obtain ⟨hσ, hj, hx, hσ'⟩ := hs
    exact Or.inr ⟨hx, hj, by rw [ite_eq_left hσ, hσ']⟩
  · dsimp only at hs
    by_cases h₁ : P.J ≤ j ∨ eq_29 P.ηhat₁ P.ηhat₂ f p x s₀
    · rw [ite_eq_left h₁] at hs
      by_cases h₂ : f (x + s₀) ≤ f x - P.α * ‖s₀‖ ^ (p + 1)
      · rw [ite_eq_left h₂] at hs
        exact Or.inl ⟨s₀, rfl, hs.2.1, h₂, hs.1, hs.2.2⟩
      · rw [ite_eq_right h₂] at hs
        exact Or.inr ⟨hs.2.1, hs.1, hs.2.2⟩
    · rw [ite_eq_right h₁] at hs
      exact Or.inr ⟨hs.2.1, hs.1, hs.2.2⟩

/-- **Procedure 4.2** of [cartis2026efficient] is well posed: if a step was found or
$\sigma_k = 0$, the procedure has an outcome. -/
theorem exists_procedure_4_2 (hs : s = none → σ = 0) :
    ∃ x' σ' j' σini', procedure_4_2 P f p x σ j σini s x' σ' j' σini' := by
  unfold procedure_4_2
  rcases s with _ | s₀
  · exact ⟨x, σini, j + 1, _, ⟨hs rfl, rfl, rfl, rfl⟩, rfl⟩
  · dsimp only
    by_cases h₁ : P.J ≤ j ∨ eq_29 P.ηhat₁ P.ηhat₂ f p x s₀
    · by_cases h₂ : f (x + s₀) ≤ f x - P.α * ‖s₀‖ ^ (p + 1)
      · refine ⟨x + s₀, 0, 0, _, ?_, rfl⟩
        rw [ite_eq_left h₁, ite_eq_left h₂]
        exact ⟨rfl, rfl, rfl⟩
      · refine ⟨x, if σ = 0 then σini else P.γ₂ * σ, j + 1, _, ?_, rfl⟩
        rw [ite_eq_left h₁, ite_eq_right h₂]
        exact ⟨rfl, rfl, rfl⟩
    · refine ⟨x, if σ = 0 then σini else P.γ₂ * σ, j + 1, _, ?_, rfl⟩
      rw [ite_eq_right h₁]
      exact ⟨rfl, rfl, rfl⟩

/-- **§4.6** of [cartis2026efficient], safeguarded pre-rejection: after $J$ consecutive rejections
($j_k \ge J$) the test (29) is skipped, so a step $s_k$ with
$f(x_k + s_k) \le f(x_k) - \alpha\|s_k\|^{p+1}$ is accepted: $j_{k+1} = 0$,
$x_{k+1} = x_k + s_k$ and $\sigma_{k+1} = 0$. -/
theorem procedure_4_2_accept_of_le {s₀ : EuclideanSpace ℝ (Fin d)} (hj : P.J ≤ j)
    (hdec : f (x + s₀) ≤ f x - P.α * ‖s₀‖ ^ (p + 1))
    (h : procedure_4_2 P f p x σ j σini (some s₀) x' σ' j' σini') :
    j' = 0 ∧ x' = x + s₀ ∧ σ' = 0 := by
  have hs := h.1
  dsimp only at hs
  rwa [ite_eq_left (Or.inl hj), ite_eq_left hdec] at hs

/-- **§4.6** of [cartis2026efficient], pre-rejection: if $j_k < J$ and the step $s_k$ fails the
test (29), it is rejected whatever $f(x_k + s_k)$ is: $j_{k+1} = j_k + 1$, $x_{k+1} = x_k$, and
$\sigma_{k+1}$ is $\sigma^{\mathrm{ini}}_k$ if $\sigma_k = 0$ and $\gamma_2\sigma_k$ otherwise. -/
theorem procedure_4_2_reject_of_not_eq_29 {s₀ : EuclideanSpace ℝ (Fin d)} (hj : j < P.J)
    (h29 : ¬ eq_29 P.ηhat₁ P.ηhat₂ f p x s₀)
    (h : procedure_4_2 P f p x σ j σini (some s₀) x' σ' j' σini') :
    j' = j + 1 ∧ x' = x ∧ σ' = if σ = 0 then σini else P.γ₂ * σ := by
  have hs := h.1
  dsimp only at hs
  rwa [ite_eq_right (by rintro (h | h) <;> [omega; exact h29 h])] at hs

/-- The weights of **Procedure 4.2** of [cartis2026efficient] stay nonnegative: if
$\sigma_k \ge 0$ and $\sigma^{\mathrm{ini}}_k > 0$, then $\sigma_{k+1} \ge 0$, and
$\sigma_{k+1} > 0$ after a rejection ($x_{k+1} = x_k$ and $j_{k+1} = j_k + 1$). -/
theorem procedure_4_2_sigma_nonneg (hσ : 0 ≤ σ) (hini : 0 < σini)
    (h : procedure_4_2 P f p x σ j σini s x' σ' j' σini') :
    0 ≤ σ' ∧ (x' = x ∧ j' = j + 1 → 0 < σ') := by
  have hσ' : (if σ = 0 then σini else P.γ₂ * σ) > 0 := by
    split_ifs with h0
    · exact hini
    · exact mul_pos (zero_lt_one.trans P.one_lt_γ₂) (lt_of_le_of_ne hσ (Ne.symm h0))
  rcases (procedure_4_2_spec h).2 with ⟨s₀, -, -, -, hj0, h0⟩ | ⟨-, -, h0⟩
  · exact ⟨h0.ge, fun ⟨_, hj⟩ => by omega⟩
  · exact ⟨h0 ▸ hσ'.le, fun _ => h0 ▸ hσ'⟩

end Spec

/-- **Table 1** of [cartis2026efficient], AR$p$-BGMS: Algorithm 1.1 with the update of
Procedure 4.2, as a predicate on sequences $(x_k, \sigma_k, j_k, \sigma^{\mathrm{ini}}_k, s_k)$,
for a termination condition `TC`, a tolerance $\varepsilon$, a starting point $x_0$ and an initial
weight $\sigma^{\mathrm{ini}}_0 > 0$. The run starts with $\sigma_0 = 0$ and $j_0 = 0$, and for
every $k$ such that $\|\nabla f(x_i)\| \ge \varepsilon$ for all $i \le k$: if a step $s_k$ was
found, it decreases the model, $m^p_{x_k,\sigma_k}(s_k) < m^p_{x_k,\sigma_k}(0)$, and satisfies
the termination condition; and the next state is given by Procedure 4.2.

**Reading.** The source stores the initial regularization parameter of (3) in
$\sigma^{\mathrm{ini}}_0$; here $\sigma^{\mathrm{ini}}_0$ is a parameter. Algorithm 1.1
(`CartisHauserLiuWelzelZhu.algorithm_1_1`) asks $\sigma_0 > 0$ and has no extended state, so the
run is restated. -/
def ARpBGMS (P : BGMSParams) (f : EuclideanSpace ℝ (Fin d) → ℝ) (p : ℕ) (ε : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (σini₀ : ℝ)
    (TC : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) → Prop)
    (x : ℕ → EuclideanSpace ℝ (Fin d)) (σ : ℕ → ℝ) (j : ℕ → ℕ) (σini : ℕ → ℝ)
    (s : ℕ → Option (EuclideanSpace ℝ (Fin d))) : Prop :=
  x 0 = x₀ ∧ σ 0 = 0 ∧ j 0 = 0 ∧ σini 0 = σini₀ ∧ 0 < σini₀ ∧
    ∀ k, (∀ i ≤ k, ε ≤ ‖fderiv ℝ f (x i)‖) →
      (∀ sk, s k = some sk →
        eq_2 f p (x k) (σ k) sk < eq_2 f p (x k) (σ k) 0 ∧ TC (x k) (σ k) sk) ∧
      procedure_4_2 P f p (x k) (σ k) (j k) (σini k) (s k) (x (k + 1)) (σ (k + 1)) (j (k + 1))
        (σini (k + 1))

/-- Invariants of AR$p$-BGMS (**Table 1** and Procedure 4.2 of [cartis2026efficient]): along a
run, for every $k$ such that $\|\nabla f(x_i)\| \ge \varepsilon$ for all $i < k$,
$\sigma_k \ge 0$, $\sigma^{\mathrm{ini}}_k > 0$, and $\sigma^{\mathrm{ini}}_k \ge \sigma_{\min}$ if
$k \ge 1$. -/
theorem ARpBGMS.sigma_nonneg {P : BGMSParams} {f : EuclideanSpace ℝ (Fin d) → ℝ} {p : ℕ}
    {ε : ℝ} {x₀ : EuclideanSpace ℝ (Fin d)} {σini₀ : ℝ}
    {TC : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) → Prop}
    {x : ℕ → EuclideanSpace ℝ (Fin d)} {σ : ℕ → ℝ} {j : ℕ → ℕ} {σini : ℕ → ℝ}
    {s : ℕ → Option (EuclideanSpace ℝ (Fin d))}
    (h : ARpBGMS P f p ε x₀ σini₀ TC x σ j σini s) :
    ∀ k, (∀ i < k, ε ≤ ‖fderiv ℝ f (x i)‖) → 0 ≤ σ k ∧ 0 < σini k ∧
      (0 < k → P.σmin ≤ σini k) := by
  obtain ⟨-, hσ0, -, hini0, hpos, hstep⟩ := h
  intro k
  induction k with
  | zero => exact fun _ => ⟨hσ0.ge, hini0 ▸ hpos, fun h => absurd h (lt_irrefl 0)⟩
  | succ k ih =>
    intro hk
    obtain ⟨hσk, hinik, -⟩ := ih fun i hi => hk i (hi.trans (Nat.lt_succ_self k))
    have hproc := (hstep k fun i hi => hk i (Nat.lt_succ_of_le hi)).2
    have hmin := (procedure_4_2_spec hproc).1
    exact ⟨(procedure_4_2_sigma_nonneg hσk hinik hproc).1, P.σmin_pos.trans_le hmin,
      fun _ => hmin⟩

end CartisHauserLiuWelzelZhu

end
