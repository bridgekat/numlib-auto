/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Papers.CartisHauserLiuWelzelZhu.Section04.Persistence

/-!
# Cartis, Hauser, Liu, Welzel and Zhu, §4.3: Detecting transient minimizers in one dimension

§4.3 of [cartis2026efficient]. For a univariate polynomial $t$ of degree at most $p$ with
$t'(0) < 0$, the persistent regularized minimizers are determined by the set $\mathcal{R}_+$ of
positive roots of $t'$ and of $q(\alpha) = \alpha t''(\alpha) - p\,t'(\alpha)$ (19): if
$\mathcal{R}_+ = \emptyset$ they are all $\alpha > 0$, and otherwise they lie in $(0, \bar\alpha]$
with $\bar\alpha = \min \mathcal{R}_+$ (Theorem 3). The theory is in
`Numlib.Optimization.Subproblem.MinimizerCurve.Univariate`, with the stationary weight
$\sigma(\alpha) = -t'(\alpha)/(|\alpha|^{p-1}\alpha)$ (`Subproblem.stationaryWeight`) and $q$
(`Subproblem.persistenceTest`).

## Main definitions

* (19), `CartisHauserLiuWelzelZhu.eq_19`: the set $\mathcal{R}_+$.

## Main results

* (20)–(23), `CartisHauserLiuWelzelZhu.eq_20_23`: the optimality conditions for the univariate
  regularized model.
* (24)–(25), `CartisHauserLiuWelzelZhu.eq_25`: the derivative of the stationary weight.
* Theorem 3, `CartisHauserLiuWelzelZhu.theorem_3`: the persistent regularized minimizers.
* Corollary 1, `CartisHauserLiuWelzelZhu.corollary_1`: a bounded globally persistent minimizer curve
  exists iff $t'(\bar\alpha) = 0$.
* Remark 1, `CartisHauserLiuWelzelZhu.remark_1`: $\mathcal{R}_+$ is finite.
* Remark 2, `CartisHauserLiuWelzelZhu.remark_2` and `CartisHauserLiuWelzelZhu.remark_2_theorem_3`:
  the case $t'(0) > 0$ by reflection.
* §4.3, `CartisHauserLiuWelzelZhu.persistent_curve_unique`: there is exactly one persistent maximal
  minimizer curve, bounded iff $\mathcal{R}_+ \ne \emptyset$.
* §4.3, `CartisHauserLiuWelzelZhu.example_4_3`: the example
  $t(\alpha) = -5\alpha + 12\alpha^2 - 10\alpha^3$, $p = 3$.

## Proof outline

For $\alpha > 0$ the model has derivative $\alpha^p(\sigma - \sigma(\alpha))$, so a local minimizer
of $m_\sigma$ is a point where the stationary weight takes the value $\sigma$ and does not increase
through it. Between $0$ and $\bar\alpha$ the stationary weight decreases strictly from $+\infty$,
and its inverse there is the persistent curve. All of this is proved in the backbone; the statements
here specialize it.

## Conventions

* The source assumes that $t$ has degree $p$; the statements assume $\deg t \le p$.
* Simple roots in Theorem 3 and Corollary 1 are expressed with `Polynomial.rootMultiplicity`; the
  backbone versions only need odd multiplicity.
-/

open Set Filter Topology Polynomial

noncomputable section

namespace CartisHauserLiuWelzelZhu

open Subproblem

variable {t : ℝ[X]} {p : ℕ}

/-- **Equation (19)** of [cartis2026efficient]. For a univariate polynomial $t$ and
$p \in \mathbb{N}$,
$$\mathcal{R}_+ = \{\alpha > 0 : t'(\alpha) = 0 \text{ or } q(\alpha) = 0\},
\qquad q(\alpha) = \alpha t''(\alpha) - p\,t'(\alpha).$$

This is `Subproblem.criticalRoots`. -/
abbrev eq_19 (t : ℝ[X]) (p : ℕ) : Set ℝ := criticalRoots t p

/-- **Equations (20)–(23)** of [cartis2026efficient]. Let $t$ be a univariate polynomial, $p \ge 1$,
$\sigma \ge 0$ and $t'(0) < 0$. If $\alpha$ is a local minimizer of $m_\sigma(\alpha) =
t(\alpha) + \frac{\sigma}{p+1}|\alpha|^{p+1}$, then $\alpha \ne 0$ and
1. (20) $t'(\alpha) + \sigma|\alpha|^{p-1}\alpha = 0$;
2. (21) $\sigma = -t'(\alpha)/(|\alpha|^{p-1}\alpha)$;
3. (22) $t''(\alpha) + p\,(-t'(\alpha)/\alpha) \ge 0$ and $-t'(\alpha)/\alpha \ge 0$;
4. (23) if $\alpha > 0$: $-t'(\alpha) \ge 0$ and $\alpha t''(\alpha) - p\,t'(\alpha) \ge 0$.

The second-order condition (22) is written with $\sigma|\alpha|^{p-1} = -t'(\alpha)/\alpha$ from
(20). -/
theorem eq_20_23 {σ α : ℝ} (hp : 1 ≤ p) (hσ : 0 ≤ σ) (h₀ : (derivative t).eval 0 < 0)
    (hmin : IsLocalMin (regularized (fun α => t.eval α) p σ) α) :
    α ≠ 0 ∧ (derivative t).eval α + σ * |α| ^ (p - 1) * α = 0 ∧
      σ = -(derivative t).eval α / (|α| ^ (p - 1) * α) ∧
      0 ≤ (derivative (derivative t)).eval α + p * (-(derivative t).eval α / α) ∧
      0 ≤ -(derivative t).eval α / α ∧
      (0 < α → 0 ≤ -(derivative t).eval α ∧
        0 ≤ (derivative (derivative t)).eval α * α - p * (derivative t).eval α) := by
  have hα : α ≠ 0 := ne_zero_of_isLocalMin_regularized_eval hp h₀.ne hmin
  obtain ⟨h1, h2, h3⟩ := conditions_of_isLocalMin_regularized hp hσ hα hmin
  have hpow : |α| ^ (p - 1) * α ≠ 0 := mul_ne_zero (pow_ne_zero _ (abs_ne_zero.2 hα)) hα
  refine ⟨hα, ?_, h1, by linarith [h2, show (p : ℝ) * (-(derivative t).eval α / α) =
    -((p : ℝ) * (derivative t).eval α / α) by ring], h3, fun hpos => ?_⟩
  · rw [h1, stationaryWeight]
    field_simp
    ring
  · obtain ⟨-, h4, h5⟩ := conditions_of_isLocalMin_regularized_of_pos hp hσ hpos hmin
    refine ⟨by linarith, ?_⟩
    simpa [persistenceTest, mul_comm] using h5

/-- **Equations (24)–(25)** of [cartis2026efficient]. Let $t$ be a univariate polynomial and
$p \ge 1$. For $\alpha > 0$ the stationary weight $\sigma(\alpha) = -t'(\alpha)/\alpha^p$ has
derivative
$$\sigma'(\alpha) = \frac{-t''(\alpha)\alpha + p\,t'(\alpha)}{\alpha^{p+1}},$$
which is negative when $q(\alpha) = \alpha t''(\alpha) - p\,t'(\alpha) > 0$. -/
theorem eq_25 (hp : 1 ≤ p) {α : ℝ} (hα : 0 < α) :
    HasDerivAt (stationaryWeight t p)
      ((-(derivative (derivative t)).eval α * α + p * (derivative t).eval α) / α ^ (p + 1)) α ∧
    (0 < (derivative (derivative t)).eval α * α - p * (derivative t).eval α →
      deriv (stationaryWeight t p) α < 0) := by
  have h := hasDerivAt_stationaryWeight (t := t) hp hα
  have hq : -(persistenceTest t p).eval α =
      -(derivative (derivative t)).eval α * α + p * (derivative t).eval α := by
    simp [persistenceTest]; ring
  rw [hq] at h
  refine ⟨h, fun hpos => ?_⟩
  rw [h.deriv]
  exact div_neg_of_neg_of_pos (by linarith) (pow_pos hα _)

/-- **Theorem 3** of [cartis2026efficient]. Let $t$ be a univariate polynomial of degree at most
$p$, $p \ge 1$, with $t'(0) < 0$.
1. If $\mathcal{R}_+ = \emptyset$, the persistent regularized minimizers of $t$ are exactly the
   $\alpha > 0$.
2. If $\bar\alpha = \min\mathcal{R}_+$ is a simple root of $t'$ or of $q$, then every persistent
   regularized minimizer lies in $(0, \bar\alpha]$, and every $\alpha \in (0, \bar\alpha)$ is a
   persistent regularized minimizer.

The backbone (`Subproblem.le_of_isPersistentRegularizedMinimizer`) needs only odd multiplicity. -/
theorem theorem_3 (hp : 1 ≤ p) (ht : t.natDegree ≤ p) (h₀ : (derivative t).eval 0 < 0) :
    (criticalRoots t p = ∅ →
      ∀ α, IsPersistentRegularizedMinimizer (fun α => t.eval α) p α ↔ 0 < α) ∧
    ∀ αbar, IsLeast (criticalRoots t p) αbar →
      ((derivative t).rootMultiplicity αbar = 1 ∨
        (persistenceTest t p).rootMultiplicity αbar = 1) →
      (∀ α, IsPersistentRegularizedMinimizer (fun α => t.eval α) p α → α ∈ Ioc 0 αbar) ∧
      ∀ α ∈ Ioo 0 αbar, IsPersistentRegularizedMinimizer (fun α => t.eval α) p α := by
  refine ⟨fun hR α => isPersistentRegularizedMinimizer_iff_of_criticalRoots_eq_empty hp ht h₀ hR,
    fun αbar hbar hsimple => ⟨fun α h => ?_, fun α hα => ?_⟩⟩
  · have hodd : Odd ((derivative t).rootMultiplicity αbar) ∨
        Odd ((persistenceTest t p).rootMultiplicity αbar) := by
      rcases hsimple with h | h <;> [left; right] <;> rw [h] <;> exact odd_one
    exact le_of_isPersistentRegularizedMinimizer hp ht h₀ hbar hodd h
  · exact isPersistentRegularizedMinimizer_of_lt_criticalRoots hp h₀ hα.1 fun r hr =>
      hα.2.trans_le (hbar.2 hr)

/-- A simple root of $t'$ or of $q$ has odd multiplicity in that polynomial. -/
theorem odd_rootMultiplicity_of_simple {αbar : ℝ}
    (hsimple : (derivative t).rootMultiplicity αbar = 1 ∨
      (persistenceTest t p).rootMultiplicity αbar = 1) :
    Odd ((derivative t).rootMultiplicity αbar) ∨
      Odd ((persistenceTest t p).rootMultiplicity αbar) := by
  rcases hsimple with h | h <;> [left; right] <;> rw [h] <;> exact odd_one

/-- **Corollary 1** of [cartis2026efficient]. Under the hypotheses of Theorem 3, with
$\bar\alpha = \min\mathcal{R}_+$ a simple root of $t'$ or of $q$, there is a bounded globally
persistent minimizer curve of $t$ iff $t'(\bar\alpha) = 0$.

The proof specializes `Subproblem.exists_bounded_globallyPersistent_iff`. -/
theorem corollary_1 (hp : 1 ≤ p) (ht : t.natDegree ≤ p) (h₀ : (derivative t).eval 0 < 0)
    {αbar : ℝ} (hbar : IsLeast (criticalRoots t p) αbar)
    (hsimple : (derivative t).rootMultiplicity αbar = 1 ∨
      (persistenceTest t p).rootMultiplicity αbar = 1) :
    (∃ (I : Set ℝ) (ψ : ℝ → ℝ), IsMinimizerCurve (fun α => t.eval α) p I ψ ∧
      PersistsFrom I 0 ∧ Bornology.IsBounded (ψ '' I)) ↔ (derivative t).eval αbar = 0 :=
  exists_bounded_globallyPersistent_iff hp ht h₀ hbar (odd_rootMultiplicity_of_simple hsimple)

/-- **Remark 1** of [cartis2026efficient]. Let $t$ be a univariate polynomial of degree at most $p$,
$p \ge 1$, with $t'(0) \ne 0$. Then $t'$ and $q$ are nonzero polynomials of degree at most
$p - 1$, so $\mathcal{R}_+$ is finite, and it has a least element when it is nonempty. -/
theorem remark_1 (hp : 1 ≤ p) (ht : t.natDegree ≤ p) (h₀ : (derivative t).eval 0 ≠ 0) :
    derivative t ≠ 0 ∧ persistenceTest t p ≠ 0 ∧ (derivative t).natDegree ≤ p - 1 ∧
      (persistenceTest t p).natDegree ≤ p - 1 ∧ (criticalRoots t p).Finite ∧
      ((criticalRoots t p).Nonempty → ∃ a, IsLeast (criticalRoots t p) a) :=
  ⟨(persistenceTest_ne_zero hp h₀).1, (persistenceTest_ne_zero hp h₀).2,
    (natDegree_derivative_le t).trans (Nat.sub_le_sub_right ht 1),
    natDegree_persistenceTest_le ht, criticalRoots_finite hp h₀,
    exists_isLeast_criticalRoots hp h₀⟩

/-- The regularized model of $\tilde t(\alpha) = t(-\alpha)$ is that of $t$ composed with the
reflection $\alpha \mapsto -\alpha$. -/
theorem eval_comp_neg_X_eq (t : ℝ[X]) :
    (fun α => (t.comp (-X)).eval α) =
      (fun α => t.eval α) ∘ (LinearIsometryEquiv.neg ℝ (E := ℝ)) := by
  funext α
  simp

/-- **Remark 2** of [cartis2026efficient]. For a univariate polynomial $t$ let
$\tilde t(\alpha) = t(-\alpha)$. Then $\tilde t'(0) = -t'(0)$, and $\alpha$ is a (persistent)
regularized minimizer of $\tilde t$ iff $-\alpha$ is one of $t$. So the case $t'(0) > 0$ reduces
to Theorem 3 for $\tilde t$. -/
theorem remark_2 (t : ℝ[X]) (p : ℕ) :
    (derivative (t.comp (-X))).eval 0 = -(derivative t).eval 0 ∧
    (∀ α, IsRegularizedMinimizer (fun α => (t.comp (-X)).eval α) p α ↔
      IsRegularizedMinimizer (fun α => t.eval α) p (-α)) ∧
    ∀ α, IsPersistentRegularizedMinimizer (fun α => (t.comp (-X)).eval α) p α ↔
      IsPersistentRegularizedMinimizer (fun α => t.eval α) p (-α) := by
  refine ⟨by simp [derivative_comp], fun α => ?_, fun α => ?_⟩
  · rw [eval_comp_neg_X_eq, isRegularizedMinimizer_comp_linearIsometryEquiv_iff]
    rfl
  · rw [eval_comp_neg_X_eq, isPersistentRegularizedMinimizer_comp_linearIsometryEquiv_iff]
    rfl

/-- **Remark 2** of [cartis2026efficient] applied to Theorem 3. Let $t$ be a univariate polynomial
of degree at most $p$, $p \ge 1$, with $t'(0) > 0$, and let $\tilde t(\alpha) = t(-\alpha)$.
1. If $\mathcal{R}_+(\tilde t) = \emptyset$, the persistent regularized minimizers of $t$ are
   exactly the $\alpha < 0$.
2. If $\bar\alpha = \min\mathcal{R}_+(\tilde t)$ is a simple root of $\tilde t'$ or of
   $\tilde q$, then every persistent regularized minimizer of $t$ lies in $[-\bar\alpha, 0)$,
   and every $\alpha \in (-\bar\alpha, 0)$ is one. -/
theorem remark_2_theorem_3 (hp : 1 ≤ p) (ht : t.natDegree ≤ p) (h₀ : 0 < (derivative t).eval 0) :
    (criticalRoots (t.comp (-X)) p = ∅ →
      ∀ α, IsPersistentRegularizedMinimizer (fun α => t.eval α) p α ↔ α < 0) ∧
    ∀ αbar, IsLeast (criticalRoots (t.comp (-X)) p) αbar →
      ((derivative (t.comp (-X))).rootMultiplicity αbar = 1 ∨
        (persistenceTest (t.comp (-X)) p).rootMultiplicity αbar = 1) →
      (∀ α, IsPersistentRegularizedMinimizer (fun α => t.eval α) p α → α ∈ Ico (-αbar) 0) ∧
      ∀ α ∈ Ioo (-αbar) 0, IsPersistentRegularizedMinimizer (fun α => t.eval α) p α := by
  obtain ⟨hd, -, hpers⟩ := remark_2 t p
  have ht' : (t.comp (-X)).natDegree ≤ p := by
    rw [natDegree_comp]
    simpa using ht
  have h₀' : (derivative (t.comp (-X))).eval 0 < 0 := by rw [hd]; linarith
  have hiff : ∀ α, IsPersistentRegularizedMinimizer (fun α => t.eval α) p α ↔
      IsPersistentRegularizedMinimizer (fun α => (t.comp (-X)).eval α) p (-α) := fun α => by
    rw [hpers, neg_neg]
  obtain ⟨h1, h2⟩ := theorem_3 hp ht' h₀'
  refine ⟨fun hR α => by rw [hiff, h1 hR, neg_pos], fun αbar hbar hsimple => ⟨fun α h => ?_,
    fun α hα => ?_⟩⟩
  · have := (h2 αbar hbar hsimple).1 _ ((hiff α).1 h)
    exact ⟨by linarith [this.2], by linarith [this.1]⟩
  · exact (hiff α).2 ((h2 αbar hbar hsimple).2 _ ⟨by linarith [hα.2], by linarith [hα.1]⟩)

/-- **Section 4.3** of [cartis2026efficient], after Theorem 3. Let $t$ be a univariate polynomial of
degree at most $p$, $p \ge 1$, with $t'(0) < 0$, and assume that $\mathcal{R}_+ = \emptyset$ or
that $\bar\alpha = \min\mathcal{R}_+$ is a simple root of $t'$ or of $q$. Then $t$ has a
persistent maximal minimizer curve; any two persistent maximal minimizer curves have the same
domain and agree on it; and such a curve is bounded iff $\mathcal{R}_+ \ne \emptyset$.

The proof specializes `Subproblem.existsUnique_isMaximalMinimizerCurve_isPersistent`. -/
theorem persistent_curve_unique (hp : 1 ≤ p) (ht : t.natDegree ≤ p)
    (h₀ : (derivative t).eval 0 < 0)
    (hR : criticalRoots t p = ∅ ∨ ∃ αbar, IsLeast (criticalRoots t p) αbar ∧
      ((derivative t).rootMultiplicity αbar = 1 ∨
        (persistenceTest t p).rootMultiplicity αbar = 1)) :
    (∃ (I : Set ℝ) (ψ : ℝ → ℝ), IsMaximalMinimizerCurve (fun α => t.eval α) p I ψ ∧
      IsPersistent I) ∧
    (∀ (I J : Set ℝ) (ψ χ : ℝ → ℝ), IsMaximalMinimizerCurve (fun α => t.eval α) p I ψ →
      IsPersistent I → IsMaximalMinimizerCurve (fun α => t.eval α) p J χ → IsPersistent J →
      I = J ∧ EqOn ψ χ I) ∧
    ∀ (I : Set ℝ) (ψ : ℝ → ℝ), IsMaximalMinimizerCurve (fun α => t.eval α) p I ψ →
      IsPersistent I → (Bornology.IsBounded (ψ '' I) ↔ (criticalRoots t p).Nonempty) := by
  refine existsUnique_isMaximalMinimizerCurve_isPersistent hp ht h₀ ?_
  rcases hR with hR | ⟨αbar, hbar, hsimple⟩
  · exact Or.inl hR
  · exact Or.inr ⟨αbar, hbar, odd_rootMultiplicity_of_simple hsimple⟩

/-! ### The example of §4.3 -/

/-- For the cubic of Figure 6, $q = 30(X - \alpha_l)(X - \alpha_r)$. -/
theorem persistenceTest_figure6Taylor3 :
    persistenceTest figure6Taylor3 3 =
      C 30 * ((X - C figure6AlphaLeft) * (X - C figure6AlphaRight)) :=
  Polynomial.funext fun α => by rw [eval_persistenceTest_figure6Taylor3]; simp; ring

/-- For the cubic of Figure 6, $\mathcal{R}_+ = \{\alpha_l, \alpha_r\}$: $t' < 0$ has no roots. -/
theorem criticalRoots_figure6Taylor3 :
    criticalRoots figure6Taylor3 3 = {figure6AlphaLeft, figure6AlphaRight} := by
  ext α
  simp only [criticalRoots, eval_persistenceTest_figure6Taylor3, mem_ofPred_eq, mem_insert_iff,
    mem_singleton_iff]
  constructor
  · rintro ⟨-, h | h⟩
    · exact absurd h (eval_derivative_figure6Taylor3_neg α).ne
    · rcases mul_eq_zero.1 h with h | h
      · rcases mul_eq_zero.1 h with h | h
        · norm_num at h
        · exact Or.inl (sub_eq_zero.1 h)
      · exact Or.inr (sub_eq_zero.1 h)
  · rintro (rfl | rfl)
    · exact ⟨figure6AlphaLeft_pos, Or.inr (by ring)⟩
    · exact ⟨figure6AlphaRight_pos, Or.inr (by ring)⟩

/-- **Section 4.3** of [cartis2026efficient], the example. Let
$t(\alpha) = -5\alpha + 12\alpha^2 - 10\alpha^3$ (Figure 6, $p = 3$) and
$\alpha_{l,r} = (4 \mp \sqrt{7/2})/5$. Then:
1. $\mathcal{R}_+ = \{\alpha_l, \alpha_r\}$ with least element $\bar\alpha = \alpha_l$, a simple
   root of $q(\alpha) = 30\alpha^2 - 48\alpha + 15$;
2. no $\alpha \in [\alpha_l, \alpha_r]$ is a local minimizer of $m_\sigma$ for any value
   $\sigma \ge 0$, so in particular none is a regularized minimizer;
3. every $\alpha \in (0, \alpha_l)$ is a persistent regularized minimizer;
4. every $\alpha > \alpha_r$ is a transient regularized minimizer. -/
theorem example_4_3 :
    criticalRoots figure6Taylor3 3 = {figure6AlphaLeft, figure6AlphaRight} ∧
    IsLeast (criticalRoots figure6Taylor3 3) figure6AlphaLeft ∧
    (persistenceTest figure6Taylor3 3).rootMultiplicity figure6AlphaLeft = 1 ∧
    (∀ σ, 0 ≤ σ → ∀ α ∈ Icc figure6AlphaLeft figure6AlphaRight,
      ¬ IsLocalMin (regularized (fun α => figure6Taylor3.eval α) 3 σ) α) ∧
    (∀ α ∈ Icc figure6AlphaLeft figure6AlphaRight,
      ¬ IsRegularizedMinimizer (fun α => figure6Taylor3.eval α) 3 α) ∧
    (∀ α ∈ Ioo 0 figure6AlphaLeft,
      IsPersistentRegularizedMinimizer (fun α => figure6Taylor3.eval α) 3 α) ∧
    ∀ α ∈ Ioi figure6AlphaRight,
      IsTransientRegularizedMinimizer (fun α => figure6Taylor3.eval α) 3 α := by
  have hR := criticalRoots_figure6Taylor3
  have hlt := figure6AlphaLeft_lt_alphaRight
  have hleast : IsLeast (criticalRoots figure6Taylor3 3) figure6AlphaLeft := by
    rw [hR]
    refine ⟨by simp, ?_⟩
    rintro x (rfl | rfl)
    · exact le_rfl
    · exact hlt.le
  have hmult : (persistenceTest figure6Taylor3 3).rootMultiplicity figure6AlphaLeft = 1 := by
    rw [persistenceTest_figure6Taylor3, rootMultiplicity_mul (mul_ne_zero (C_ne_zero.2
      (by norm_num)) (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _))), rootMultiplicity_C,
      rootMultiplicity_mul (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)),
      rootMultiplicity_X_sub_C_self, rootMultiplicity_X_sub_C]
    simp [hlt.ne]
  have h₀ : (derivative figure6Taylor3).eval 0 < 0 := eval_derivative_figure6Taylor3_neg 0
  obtain ⟨-, h3⟩ := theorem_3 (by norm_num) natDegree_figure6Taylor3 h₀
  obtain ⟨hle, hpers⟩ := h3 _ hleast (Or.inr hmult)
  have hnot : ∀ σ, 0 ≤ σ → ∀ α ∈ Icc figure6AlphaLeft figure6AlphaRight,
      ¬ IsLocalMin (regularized (fun α => figure6Taylor3.eval α) 3 σ) α := by
    intro σ hσ α hα hmin
    rcases ((isLocalMin_figure6_iff hσ).1 hmin).1 with h | h
    · linarith [h.2, hα.1]
    · linarith [mem_Ioi.1 h, hα.2]
  refine ⟨hR, hleast, hmult, hnot, fun α hα ⟨σ, hσ, hmin⟩ => hnot σ hσ.le α hα hmin, hpers,
    fun α hα => ⟨?_, fun h => ?_⟩⟩
  · have hpos : 0 < α := figure6AlphaRight_pos.trans hα
    exact ⟨_, stationaryWeight_figure6_pos hpos,
      (isLocalMin_figure6_iff (stationaryWeight_figure6_pos hpos).le).2 ⟨Or.inr hα, rfl⟩⟩
  · linarith [(hle α h).2, mem_Ioi.1 hα]

end CartisHauserLiuWelzelZhu
