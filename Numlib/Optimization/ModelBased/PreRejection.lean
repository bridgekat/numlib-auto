/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Optimization.ModelBased.InterpolationUpdate

/-!
# Pre-rejection of directionally transient steps

Let $D$ be real-valued derivative data on a real inner product space $E$ (the jet of $f$ at an
iterate $x_k$), $p \ge 1$, and let $m_\sigma(s) = T_p(s) + \frac{\sigma}{p+1}\|s\|^{p+1}$ be the
regularized model of its Taylor sum $T_p$ (`Subproblem.regularized (D.taylorSum p) p σ`). For a
step $s \ne 0$ let $u = s/\|s\|$ and let
$$T(\alpha) = T_p(\alpha u), \qquad M_\sigma(\alpha) = T(\alpha) + \frac{\sigma}{p+1}\alpha^{p+1}$$
be the Taylor expansion and the model along the ray through $s$
(`FormalMultilinearSeries.taylorRayPoly` and `Optimization.rayModelPoly`). The pre-rejection
technique of §4.4 of [cartis2026efficient] rejects $s$ without evaluating $f$ when $\|s\|$ is not
a persistent regularized minimizer of $T$, in the sense of
`Numlib.Optimization.Subproblem.MinimizerCurve`. This module connects the subproblem in $E$ with
the univariate theory of `Numlib.Optimization.Subproblem.MinimizerCurve.Univariate`.

The step $s$ is **directionally persistent** if $\|s\|$ is a persistent regularized minimizer of
$T$. On the ray, $M_\sigma'(\|s\|) = \nabla m_\sigma(s)[u] \le \|\nabla m_\sigma(s)\|$ ((28) of
[cartis2026efficient]). For a relaxation $\xi \ge 0$ of the stationarity condition, Procedure 4.1
of [cartis2026efficient] computes the root set
$$\mathcal{R}_\xi = \{\alpha > 0 \mid \xi - T'(\alpha) = 0 \text{ or }
  T''(\alpha)\alpha + p(\xi - T'(\alpha)) = 0\},$$
its least element $\bar\alpha$ ($\bar\alpha = \infty$ if $\mathcal{R}_\xi = \emptyset$), and accepts
the step if $\|s\| \le \bar\alpha$. For $\xi = 0$ the set $\mathcal{R}_0$ is the set
$\mathcal{R}_+$ of Theorem 3 of [cartis2026efficient], and the test is exact away from
$\bar\alpha$.

## Main definitions

* `Optimization.IsDirectionallyPersistent`: $\|s\|$ is a persistent regularized minimizer of the
  Taylor expansion along the ray through $s$.
* `Optimization.relaxedRoots`: the root set $\mathcal{R}_\xi$ of line 6 of Procedure 4.1.
* `Optimization.preRejectionBound`: the bound $\bar\alpha \in \mathbb{R} \cup \{\infty\}$ of
  line 7.
* `Optimization.PreRejectionAccepts`: the test $\beta \le \bar\alpha$ of line 8.

## Main results

* `Optimization.hasDerivAt_regularized_taylorRayPoly`,
  `Optimization.eval_derivative_rayModelPoly_taylorRayPoly_le`: the model along the ray is the
  regularized model on the ray, and (28).
* `Optimization.preRejectionAccepts_iff`: the test accepts $\beta$ iff $\beta \le r$ for every
  $r \in \mathcal{R}_\xi$.
* `Optimization.exists_isLeast_relaxedRoots`: for $\xi \ge 0$ and $T'(0) < 0$, a nonempty
  $\mathcal{R}_\xi$ has a least element.
* `Optimization.relaxed_conditions_of_deriv_rayModelPoly_le`: the relaxed conditions (26)–(27).
* `Optimization.relaxed_conditions_of_accepts`: if the test accepts $\beta$, the relaxed conditions
  (27) hold strictly on $(0, \beta)$.
* `Optimization.preRejectionAccepts_mono`: a larger $\xi$ accepts more steps.
* `Optimization.isDirectionallyPersistent_of_lt`,
  `Optimization.not_isDirectionallyPersistent_of_lt`: exactness of the test with $\xi = 0$
  (Theorem 3 of [cartis2026efficient] along the ray).
* `Optimization.not_isDirectionallyPersistent_of_pos`: an ascent step is directionally transient.

## Proof outline

On $(0, \beta)$ the two polynomials $\xi - T'$ and $T''X + p(\xi - T')$ are positive at $0$ (as
$\xi \ge 0 > T'(0)$) and have no root, so they stay positive by the intermediate value theorem.
Both polynomials increase with $\xi$, which gives the monotonicity of the test.

## Implementation notes

* The bound $\bar\alpha$ is an element of `WithTop ℝ`: the infimum of $\mathcal{R}_\xi$ if it is
  nonempty, and `⊤` otherwise. It is the least element of $\mathcal{R}_\xi$ when there is one
  (`Optimization.preRejectionBound_eq_of_isLeast`), which is the case for $\xi \ge 0$,
  $T'(0) < 0$ and $\mathcal{R}_\xi \ne \emptyset$.
* `Optimization.IsDirectionallyPersistent D p 0` is about the constant polynomial $D_0$; the
  definition is meant for $s \ne 0$.
-/

open Set Filter Topology Polynomial

noncomputable section

namespace Optimization

/-! ### Directional persistence and the model along the ray -/

section Directional

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (D : FormalMultilinearSeries ℝ E ℝ) {p : ℕ}

/-- **Directional persistence** (§4.4 of [cartis2026efficient]). Let $D$ be real-valued derivative
data on $E$, $p \in \mathbb{N}$ and $s \in E$. The step $s$ is **directionally persistent** if
$\alpha = \|s\|$ is a persistent regularized minimizer
(`Subproblem.IsPersistentRegularizedMinimizer`) of the Taylor expansion along the ray through $s$,
$$T(\alpha) = T_p(\alpha s / \|s\|),$$
for the order $p$. It is **directionally transient** otherwise.

The polynomial $T$ is `D.taylorRayPoly p (‖s‖⁻¹ • s)`. For $s = 0$ it is the constant $D_0$. -/
def IsDirectionallyPersistent (p : ℕ) (s : E) : Prop :=
  Subproblem.IsPersistentRegularizedMinimizer
    (fun α => (D.taylorRayPoly p (‖s‖⁻¹ • s)).eval α) p ‖s‖

/-- For $p \ge 1$ the slope at $0$ of the Taylor expansion along $u$ is $T'(0) = D_1[u]$. -/
theorem eval_derivative_taylorRayPoly_zero (hp : 1 ≤ p) (u : E) :
    (derivative (D.taylorRayPoly p u)).eval 0 = D 1 (fun _ => u) := by
  rw [← coeff_zero_eq_eval_zero, coeff_derivative, FormalMultilinearSeries.coeff_taylorRayPoly,
    ite_eq_left (by omega)]
  simp

/-- For $p \ge 1$ the slope at $0$ of the Taylor expansion along the ray through $s$ is
$T'(0) = D_1[s] / \|s\|$. -/
theorem eval_derivative_taylorRayPoly_inv_smul_zero (hp : 1 ≤ p) (s : E) :
    (derivative (D.taylorRayPoly p (‖s‖⁻¹ • s))).eval 0 = ‖s‖⁻¹ * D 1 (fun _ => s) := by
  rw [eval_derivative_taylorRayPoly_zero D hp]
  simpa using (D 1).map_smul_univ (fun _ => ‖s‖⁻¹) (fun _ => s)

/-- For $p \ge 1$ the regularized model $m_\sigma$ of the Taylor sum is differentiable on $E$. -/
theorem differentiable_regularized_taylorSum (hp : 1 ≤ p) (σ : ℝ) :
    Differentiable ℝ (Subproblem.regularized (D.taylorSum p) p σ) := fun s =>
  (Subproblem.hasFDerivAt_regularized hp σ
    (((D.contDiff_taylorSum p (n := 1)).differentiable one_ne_zero) s).hasFDerivAt).differentiableAt

/-- The model along the ray is the regularized model on the ray, to first order. Let
$p \in \mathbb{N}$, $\sigma \in \mathbb{R}$, $u \in E$ with $\|u\| = 1$ and $\alpha > 0$. Then
$a \mapsto m_\sigma(a u)$ has the derivative $M_\sigma'(\alpha)$ at $\alpha$, where $M_\sigma$ is
the model along the ray (`Optimization.rayModelPoly`) of $T = $ `D.taylorRayPoly p u`. -/
theorem hasDerivAt_regularized_taylorRayPoly (σ : ℝ) {u : E} (hu : ‖u‖ = 1)
    {α : ℝ} (hα : 0 < α) :
    HasDerivAt (fun a : ℝ => Subproblem.regularized (D.taylorSum p) p σ (a • u))
      ((derivative (rayModelPoly (D.taylorRayPoly p u) p σ)).eval α) α := by
  refine (Polynomial.hasDerivAt _ α).congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds hα] with a ha
  exact (eval_rayModelPoly_taylorRayPoly D hu ha.le).symm

/-- Let $p \ge 1$, $\sigma \in \mathbb{R}$ and $s \ne 0$. The derivative of the model along the
ray at $\|s\|$ is the directional derivative of the regularized model:
$$M_\sigma'(\|s\|) = \nabla m_\sigma(s)[s/\|s\|].$$
This is the equality in (28) of [cartis2026efficient]. -/
theorem eval_derivative_rayModelPoly_taylorRayPoly (hp : 1 ≤ p) (σ : ℝ) {s : E} (hs : s ≠ 0) :
    (derivative (rayModelPoly (D.taylorRayPoly p (‖s‖⁻¹ • s)) p σ)).eval ‖s‖ =
      fderiv ℝ (Subproblem.regularized (D.taylorSum p) p σ) s (‖s‖⁻¹ • s) := by
  have hs' : 0 < ‖s‖ := norm_pos_iff.2 hs
  have hu : ‖‖s‖⁻¹ • s‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hs'.ne']
  have hsu : ‖s‖ • (‖s‖⁻¹ • s) = s := by rw [smul_smul, mul_inv_cancel₀ hs'.ne', one_smul]
  have hl : HasDerivAt (fun a : ℝ => a • (‖s‖⁻¹ • s)) (‖s‖⁻¹ • s) ‖s‖ := by
    simpa using (hasDerivAt_id ‖s‖).smul_const (‖s‖⁻¹ • s)
  have hm : HasFDerivAt (Subproblem.regularized (D.taylorSum p) p σ)
      (fderiv ℝ (Subproblem.regularized (D.taylorSum p) p σ) s)
      ((fun a : ℝ => a • (‖s‖⁻¹ • s)) ‖s‖) := by
    simp only [hsu]
    exact (differentiable_regularized_taylorSum D hp σ s).hasFDerivAt
  have h2 := HasFDerivAt.comp_hasDerivAt ‖s‖ hm hl
  exact (hasDerivAt_regularized_taylorRayPoly D σ hu hs').unique h2

/-- Let $p \ge 1$, $\sigma \in \mathbb{R}$ and $s \ne 0$. The derivative of the model along the
ray at $\|s\|$ is bounded by the norm of the gradient of the regularized model:
$$M_\sigma'(\|s\|) = \nabla m_\sigma(s)[s/\|s\|] \le \|\nabla m_\sigma(s)\|.$$
This is (28) of [cartis2026efficient].

The equality is `Optimization.eval_derivative_rayModelPoly_taylorRayPoly`. -/
theorem eval_derivative_rayModelPoly_taylorRayPoly_le (hp : 1 ≤ p) (σ : ℝ) {s : E}
    (hs : s ≠ 0) :
    (derivative (rayModelPoly (D.taylorRayPoly p (‖s‖⁻¹ • s)) p σ)).eval ‖s‖ ≤
      ‖fderiv ℝ (Subproblem.regularized (D.taylorSum p) p σ) s‖ := by
  have hu : ‖‖s‖⁻¹ • s‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_pos_iff.2 hs).ne']
  rw [eval_derivative_rayModelPoly_taylorRayPoly D hp σ hs]
  calc _ ≤ ‖fderiv ℝ (Subproblem.regularized (D.taylorSum p) p σ) s (‖s‖⁻¹ • s)‖ :=
        Real.le_norm_self _
    _ ≤ ‖fderiv ℝ (Subproblem.regularized (D.taylorSum p) p σ) s‖ * ‖‖s‖⁻¹ • s‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ = _ := by rw [hu, mul_one]

end Directional

/-! ### The root set and the bound of Procedure 4.1 -/

section Relaxed

variable {T : ℝ[X]} {p : ℕ} {ξ ξ' β α : ℝ}

/-- The **root set** of line 6 of Procedure 4.1 of [cartis2026efficient]: for $T \in \mathbb{R}[X]$,
$p \in \mathbb{N}$ and a relaxation $\xi \in \mathbb{R}$,
$$\mathcal{R}_\xi = \{\alpha > 0 \mid \xi - T'(\alpha) = 0 \text{ or }
  T''(\alpha)\alpha + p(\xi - T'(\alpha)) = 0\}.$$
For $\xi = 0$ it is the set $\mathcal{R}_+$ of (19), `Subproblem.criticalRoots T p`
(`Optimization.relaxedRoots_zero`). -/
def relaxedRoots (T : ℝ[X]) (p : ℕ) (ξ : ℝ) : Set ℝ :=
  {α | 0 < α ∧ (ξ - (derivative T).eval α = 0 ∨
    (derivative (derivative T)).eval α * α + p * (ξ - (derivative T).eval α) = 0)}

/-- Membership in the root set $\mathcal{R}_\xi$, by definition. -/
theorem mem_relaxedRoots : α ∈ relaxedRoots T p ξ ↔ 0 < α ∧ (ξ - (derivative T).eval α = 0 ∨
    (derivative (derivative T)).eval α * α + p * (ξ - (derivative T).eval α) = 0) :=
  Iff.rfl

/-- For $\xi = 0$ the root set of Procedure 4.1 is the set $\mathcal{R}_+$ of (19) of
[cartis2026efficient]: $\mathcal{R}_0 = $ `Subproblem.criticalRoots T p`. -/
theorem relaxedRoots_zero : relaxedRoots T p 0 = Subproblem.criticalRoots T p := by
  ext α
  simp only [relaxedRoots, Subproblem.criticalRoots, Subproblem.persistenceTest, mem_ofPred_eq,
    eval_sub, eval_mul, eval_X, eval_natCast]
  refine and_congr Iff.rfl (or_congr ⟨fun h => by linarith, fun h => by linarith⟩
    ⟨fun h => by linear_combination h, fun h => by linear_combination h⟩)

/-- The root set $\mathcal{R}_\xi$ is bounded below by $0$. -/
theorem bddBelow_relaxedRoots : BddBelow (relaxedRoots T p ξ) := ⟨0, fun _ h => h.1.le⟩

/-- If $p \ge 1$, $\xi \ge 0$ and $T'(0) < 0$, the root set $\mathcal{R}_\xi$ is finite: the
polynomials $\xi - T'$ and $T''X + p(\xi - T')$ are positive at $0$, hence nonzero. -/
theorem relaxedRoots_finite (hp : 1 ≤ p) (hξ : 0 ≤ ξ) (h₀ : (derivative T).eval 0 < 0) :
    (relaxedRoots T p ξ).Finite := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have h₁ : C ξ - derivative T ≠ 0 := by
    intro h
    have := congrArg (eval 0) h
    simp only [eval_sub, eval_C, eval_zero] at this
    linarith
  have h₂ : derivative (derivative T) * X + C (p : ℝ) * (C ξ - derivative T) ≠ 0 := by
    intro h
    have := congrArg (eval 0) h
    simp only [eval_add, eval_mul, eval_X, mul_zero, eval_C, eval_sub, zero_add,
      eval_zero] at this
    nlinarith
  refine ((finite_setOfPred_isRoot h₁).union (finite_setOfPred_isRoot h₂)).subset ?_
  rintro a ⟨-, h | h⟩
  · left
    simpa [IsRoot] using h
  · right
    simp only [mem_ofPred_eq, IsRoot, eval_add, eval_mul, eval_X, eval_C, eval_sub]
    exact h

/-- If $p \ge 1$, $\xi \ge 0$, $T'(0) < 0$ and $\mathcal{R}_\xi \ne \emptyset$, then
$\mathcal{R}_\xi$ has a least element, the smallest positive root $\bar\alpha$ of line 7 of
Procedure 4.1 of [cartis2026efficient]. -/
theorem exists_isLeast_relaxedRoots (hp : 1 ≤ p) (hξ : 0 ≤ ξ) (h₀ : (derivative T).eval 0 < 0)
    (hne : (relaxedRoots T p ξ).Nonempty) : ∃ a, IsLeast (relaxedRoots T p ξ) a := by
  obtain ⟨a, ha, hmin⟩ := (relaxedRoots T p ξ).exists_min_image id
    (relaxedRoots_finite hp hξ h₀) hne
  exact ⟨a, ha, fun b hb => hmin b hb⟩

open Classical in
/-- The **bound** $\bar\alpha$ of line 7 of Procedure 4.1 of [cartis2026efficient]: the infimum of
the root set $\mathcal{R}_\xi$ (`Optimization.relaxedRoots`) if it is nonempty, and $\infty$
otherwise, as an element of $\mathbb{R} \cup \{\infty\}$. It is the smallest positive root when
$\mathcal{R}_\xi$ has a least element (`Optimization.preRejectionBound_eq_of_isLeast`), as it has
for $p \ge 1$, $\xi \ge 0$ and $T'(0) < 0$ (`Optimization.exists_isLeast_relaxedRoots`).

The value is in `WithTop ℝ`, with `⊤` for $\infty$. -/
def preRejectionBound (T : ℝ[X]) (p : ℕ) (ξ : ℝ) : WithTop ℝ :=
  if (relaxedRoots T p ξ).Nonempty then ((sInf (relaxedRoots T p ξ) : ℝ) : WithTop ℝ) else ⊤

/-- The **test** of line 8 of Procedure 4.1 of [cartis2026efficient]: the step length $\beta$ is
accepted if $\beta \le \bar\alpha$, where $\bar\alpha$ is `Optimization.preRejectionBound T p ξ`.
Equivalently, $\beta \le r$ for every $r \in \mathcal{R}_\xi$
(`Optimization.preRejectionAccepts_iff`). -/
def PreRejectionAccepts (T : ℝ[X]) (p : ℕ) (ξ β : ℝ) : Prop :=
  (β : WithTop ℝ) ≤ preRejectionBound T p ξ

/-- The bound $\bar\alpha$ is $\infty$ if and only if $\mathcal{R}_\xi = \emptyset$. -/
theorem preRejectionBound_eq_top_iff : preRejectionBound T p ξ = ⊤ ↔ relaxedRoots T p ξ = ∅ := by
  unfold preRejectionBound
  split_ifs with h
  · simp [h.ne_empty]
  · simp [Set.not_nonempty_iff_eq_empty.1 h]

/-- If $a$ is the least element of $\mathcal{R}_\xi$, the bound $\bar\alpha$ is $a$. -/
theorem preRejectionBound_eq_of_isLeast {a : ℝ} (h : IsLeast (relaxedRoots T p ξ) a) :
    preRejectionBound T p ξ = a := by
  unfold preRejectionBound
  rw [ite_eq_left ⟨a, h.1⟩, h.csInf_eq]

/-- The test of Procedure 4.1 accepts $\beta$ if and only if $\beta \le r$ for every
$r \in \mathcal{R}_\xi$. -/
theorem preRejectionAccepts_iff :
    PreRejectionAccepts T p ξ β ↔ ∀ r ∈ relaxedRoots T p ξ, β ≤ r := by
  unfold PreRejectionAccepts preRejectionBound
  split_ifs with h
  · rw [WithTop.coe_le_coe, le_csInf_iff bddBelow_relaxedRoots h]
  · simp [Set.not_nonempty_iff_eq_empty.1 h]

/-- If $\beta < \bar\alpha$, then $\beta < r$ for every $r \in \mathcal{R}_\xi$. -/
theorem lt_of_lt_preRejectionBound (h : (β : WithTop ℝ) < preRejectionBound T p ξ) :
    ∀ r ∈ relaxedRoots T p ξ, β < r := by
  intro r hr
  unfold preRejectionBound at h
  rw [ite_eq_left ⟨r, hr⟩, WithTop.coe_lt_coe] at h
  exact h.trans_le (csInf_le bddBelow_relaxedRoots hr)

/-- A continuous $g$ with $g(0) > 0$ and $g(\alpha) \le 0$ at some $\alpha > 0$ has a zero in
$(0, \alpha]$. -/
private theorem exists_zero_of_nonpos {g : ℝ → ℝ} (hg : Continuous g) (h0 : 0 < g 0)
    (hα : 0 < α) (hle : g α ≤ 0) : ∃ c ∈ Ioc 0 α, g c = 0 := by
  obtain ⟨c, hc, hgc⟩ := intermediate_value_Icc' hα.le hg.continuousOn ⟨hle, h0.le⟩
  refine ⟨c, ⟨?_, hc.2⟩, hgc⟩
  rcases hc.1.eq_or_lt with h | h
  · subst h
    linarith
  · exact h

/-- If $\xi \ge 0$, $T'(0) < 0$, $\alpha > 0$ and $\xi - T'(\alpha) \le 0$, then
$\xi - T'$ has a zero in $(0, \alpha]$. -/
private theorem exists_root_deriv_of_nonpos (hξ : 0 ≤ ξ) (h₀ : (derivative T).eval 0 < 0)
    (hα : 0 < α) (hle : ξ - (derivative T).eval α ≤ 0) :
    ∃ c ∈ Ioc 0 α, ξ - (derivative T).eval c = 0 :=
  exists_zero_of_nonpos (g := fun a => ξ - (derivative T).eval a)
    (continuous_const.sub (derivative T).continuous)
    (show (0 : ℝ) < ξ - (derivative T).eval 0 by linarith) hα hle

/-- If $p \ge 1$, $\xi \ge 0$, $T'(0) < 0$, $\alpha > 0$ and
$T''(\alpha)\alpha + p(\xi - T'(\alpha)) \le 0$, then $T''X + p(\xi - T')$ has a zero in
$(0, \alpha]$. -/
private theorem exists_root_test_of_nonpos (hp : 1 ≤ p) (hξ : 0 ≤ ξ)
    (h₀ : (derivative T).eval 0 < 0) (hα : 0 < α)
    (hle : (derivative (derivative T)).eval α * α + p * (ξ - (derivative T).eval α) ≤ 0) :
    ∃ c ∈ Ioc 0 α,
      (derivative (derivative T)).eval c * c + p * (ξ - (derivative T).eval c) = 0 := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  exact exists_zero_of_nonpos
    (g := fun a => (derivative (derivative T)).eval a * a + p * (ξ - (derivative T).eval a))
    (((derivative (derivative T)).continuous.mul continuous_id).add
      (continuous_const.mul (continuous_const.sub (derivative T).continuous)))
    (show (0 : ℝ) < (derivative (derivative T)).eval 0 * 0 + p * (ξ - (derivative T).eval 0) by
      nlinarith) hα hle

/-- **Soundness of the relaxation** (27) of [cartis2026efficient]. Let $p \ge 1$, $\xi \ge 0$ and
$T'(0) < 0$, and let the test of Procedure 4.1 accept $\beta$. Then every $\alpha \in (0, \beta)$
satisfies the relaxed conditions (27) strictly:
$$\xi - T'(\alpha) > 0 \quad\text{and}\quad T''(\alpha)\alpha + p(\xi - T'(\alpha)) > 0.$$ -/
theorem relaxed_conditions_of_accepts (hp : 1 ≤ p) (hξ : 0 ≤ ξ)
    (h₀ : (derivative T).eval 0 < 0) (h : PreRejectionAccepts T p ξ β) (hα : 0 < α)
    (hαβ : α < β) :
    0 < ξ - (derivative T).eval α ∧
      0 < (derivative (derivative T)).eval α * α + p * (ξ - (derivative T).eval α) := by
  rw [preRejectionAccepts_iff] at h
  by_contra hne
  rw [not_and_or, not_lt, not_lt] at hne
  rcases hne with hle | hle
  · obtain ⟨c, hc, hgc⟩ := exists_root_deriv_of_nonpos hξ h₀ hα hle
    exact absurd (h c ⟨hc.1, Or.inl hgc⟩) (not_le.2 (hc.2.trans_lt hαβ))
  · obtain ⟨c, hc, hgc⟩ := exists_root_test_of_nonpos hp hξ h₀ hα hle
    exact absurd (h c ⟨hc.1, Or.inr hgc⟩) (not_le.2 (hc.2.trans_lt hαβ))

/-- The relaxed conditions (27) of [cartis2026efficient] at an accepted step length. Let $p \ge 1$,
$\xi \ge 0$ and $T'(0) < 0$, and let the test of Procedure 4.1 accept $\beta > 0$. Then
$\xi - T'(\beta) \ge 0$ and $T''(\beta)\beta + p(\xi - T'(\beta)) \ge 0$. -/
theorem relaxed_conditions_of_accepts_self (hp : 1 ≤ p) (hξ : 0 ≤ ξ)
    (h₀ : (derivative T).eval 0 < 0) (h : PreRejectionAccepts T p ξ β) (hβ : 0 < β) :
    0 ≤ ξ - (derivative T).eval β ∧
      0 ≤ (derivative (derivative T)).eval β * β + p * (ξ - (derivative T).eval β) := by
  rw [preRejectionAccepts_iff] at h
  by_contra hne
  rw [not_and_or, not_le, not_le] at hne
  rcases hne with hlt | hlt
  · obtain ⟨c, hc, hgc⟩ := exists_root_deriv_of_nonpos hξ h₀ hβ hlt.le
    have hcβ : c = β := le_antisymm hc.2 (h c ⟨hc.1, Or.inl hgc⟩)
    subst hcβ
    linarith
  · obtain ⟨c, hc, hgc⟩ := exists_root_test_of_nonpos hp hξ h₀ hβ hlt.le
    have hcβ : c = β := le_antisymm hc.2 (h c ⟨hc.1, Or.inr hgc⟩)
    subst hcβ
    linarith

/-- The relaxed conditions (26)–(27) of [cartis2026efficient] for the model along the ray. Let
$p \ge 1$, $\alpha > 0$, $\sigma \ge 0$ and $\xi \in \mathbb{R}$, and let the model along the ray
satisfy $M_\sigma'(\alpha) \le \xi$ and $M_\sigma''(\alpha) \ge 0$. Then
$$\sigma \le \frac{\xi - T'(\alpha)}{\alpha^p}, \qquad \xi - T'(\alpha) \ge 0, \qquad
  T''(\alpha)\alpha + p(\xi - T'(\alpha)) \ge 0.$$

This is `Subproblem.relaxed_conditions_of_deriv_le` for `Optimization.rayModelPoly`. -/
theorem relaxed_conditions_of_deriv_rayModelPoly_le {σ : ℝ} (hp : 1 ≤ p) (hα : 0 < α)
    (hσ : 0 ≤ σ) (h₁ : (derivative (rayModelPoly T p σ)).eval α ≤ ξ)
    (h₂ : 0 ≤ (derivative (derivative (rayModelPoly T p σ))).eval α) :
    σ ≤ (ξ - (derivative T).eval α) / α ^ p ∧ 0 ≤ ξ - (derivative T).eval α ∧
      0 ≤ (derivative (derivative T)).eval α * α + p * (ξ - (derivative T).eval α) := by
  rw [eval_derivative_rayModelPoly] at h₁
  rw [eval_derivative_derivative_rayModelPoly] at h₂
  exact Subproblem.relaxed_conditions_of_deriv_le hp hα hσ h₁ h₂

/-- **Monotonicity of the test** in the relaxation (§4.4 and Figure 8 of [cartis2026efficient]:
"increasing $\xi$ relaxes the requirements on $\alpha$"). Let $p \ge 1$, $T'(0) < 0$ and
$0 \le \xi \le \xi'$. If the test of Procedure 4.1 with $\xi$ accepts $\beta$, then the test with
$\xi'$ accepts $\beta$. -/
theorem preRejectionAccepts_mono (hp : 1 ≤ p) (hξ : 0 ≤ ξ) (hξξ' : ξ ≤ ξ')
    (h₀ : (derivative T).eval 0 < 0) (h : PreRejectionAccepts T p ξ β) :
    PreRejectionAccepts T p ξ' β := by
  rw [preRejectionAccepts_iff]
  intro r hr
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨h₁, h₂⟩ := relaxed_conditions_of_accepts hp hξ h₀ h hr.1 hlt
  have hp' : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  rcases hr.2 with h | h
  · linarith
  · nlinarith [mul_nonneg hp' (sub_nonneg.2 hξξ')]

/-- For $\xi \ge 0$, the bound with $\xi = 0$ is at most the bound with $\xi$, in the sense that
the test with $\xi$ accepts every $\beta$ accepted with $\xi = 0$. -/
theorem preRejectionAccepts_of_zero (hp : 1 ≤ p) (hξ : 0 ≤ ξ) (h₀ : (derivative T).eval 0 < 0)
    (h : PreRejectionAccepts T p 0 β) : PreRejectionAccepts T p ξ β :=
  preRejectionAccepts_mono hp le_rfl hξ h₀ h

end Relaxed

/-! ### Exactness of the test and ascent steps -/

section Exact

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (D : FormalMultilinearSeries ℝ E ℝ) {p : ℕ} {s : E}

/-- The slope at $0$ along the ray through $s \ne 0$ has the sign of $D_1[s]$: it is negative when
$D_1[s] < 0$. -/
theorem eval_derivative_taylorRayPoly_inv_smul_zero_neg (hp : 1 ≤ p) (hs : s ≠ 0)
    (h₀ : D 1 (fun _ => s) < 0) : (derivative (D.taylorRayPoly p (‖s‖⁻¹ • s))).eval 0 < 0 := by
  rw [eval_derivative_taylorRayPoly_inv_smul_zero D hp]
  exact mul_neg_of_pos_of_neg (inv_pos.2 (norm_pos_iff.2 hs)) h₀

/-- **Exactness of the test with $\xi = 0$**, persistent side (Theorem 3 of [cartis2026efficient]
along the ray). Let $p \ge 1$, $s \ne 0$ and $D_1[s] < 0$, and let $T$ be the Taylor expansion
along the ray through $s$. If $\|s\| < r$ for every $r \in \mathcal{R}_+$
(`Subproblem.criticalRoots T p`), then $s$ is directionally persistent. -/
theorem isDirectionallyPersistent_of_lt (hp : 1 ≤ p) (hs : s ≠ 0) (h₀ : D 1 (fun _ => s) < 0)
    (hlt : ∀ r ∈ Subproblem.criticalRoots (D.taylorRayPoly p (‖s‖⁻¹ • s)) p, ‖s‖ < r) :
    IsDirectionallyPersistent D p s :=
  Subproblem.isPersistentRegularizedMinimizer_of_lt_criticalRoots hp
    (eval_derivative_taylorRayPoly_inv_smul_zero_neg D hp hs h₀) (norm_pos_iff.2 hs) hlt

/-- **Exactness of the test with $\xi = 0$**, in terms of the bound: let $p \ge 1$, $s \ne 0$ and
$D_1[s] < 0$. If $\|s\| < \bar\alpha$, where $\bar\alpha$ is `Optimization.preRejectionBound` of
the Taylor expansion along the ray with $\xi = 0$, then $s$ is directionally persistent. -/
theorem isDirectionallyPersistent_of_lt_preRejectionBound (hp : 1 ≤ p) (hs : s ≠ 0)
    (h₀ : D 1 (fun _ => s) < 0)
    (h : (‖s‖ : WithTop ℝ) < preRejectionBound (D.taylorRayPoly p (‖s‖⁻¹ • s)) p 0) :
    IsDirectionallyPersistent D p s :=
  isDirectionallyPersistent_of_lt D hp hs h₀ fun r hr =>
    lt_of_lt_preRejectionBound h r (by rwa [relaxedRoots_zero])

/-- **Exactness of the test with $\xi = 0$**, transient side (Theorem 3 of [cartis2026efficient]
along the ray). Let $p \ge 1$, $s \ne 0$ and $D_1[s] < 0$, let $T$ be the Taylor expansion along
the ray through $s$, and let $\bar\alpha$ be the least element of $\mathcal{R}_+$
(`Subproblem.criticalRoots T p`), a root of odd multiplicity of $T'$ or of
$q = X T'' - p T'$ (`Subproblem.persistenceTest`). If $\|s\| > \bar\alpha$, then $s$ is
directionally transient. -/
theorem not_isDirectionallyPersistent_of_lt (hp : 1 ≤ p) (hs : s ≠ 0)
    (h₀ : D 1 (fun _ => s) < 0) {αbar : ℝ}
    (hbar : IsLeast (Subproblem.criticalRoots (D.taylorRayPoly p (‖s‖⁻¹ • s)) p) αbar)
    (hodd : Odd ((derivative (D.taylorRayPoly p (‖s‖⁻¹ • s))).rootMultiplicity αbar) ∨
      Odd ((Subproblem.persistenceTest (D.taylorRayPoly p (‖s‖⁻¹ • s)) p).rootMultiplicity
        αbar))
    (hgt : αbar < ‖s‖) : ¬ IsDirectionallyPersistent D p s := fun h =>
  ((Subproblem.le_of_isPersistentRegularizedMinimizer hp (D.natDegree_taylorRayPoly_le p _)
    (eval_derivative_taylorRayPoly_inv_smul_zero_neg D hp hs h₀) hbar hodd h).2).not_gt hgt

/-- **Ascent steps are directionally transient** (§4.4 of [cartis2026efficient], corrected). Let
$p \ge 1$ and $D_1[s] > 0$. Then $s$ is directionally transient.

The source claims this also for $D_1[s] = 0$, which is false. -/
theorem not_isDirectionallyPersistent_of_pos (hp : 1 ≤ p) (h : 0 < D 1 (fun _ => s)) :
    ¬ IsDirectionallyPersistent D p s := by
  have hs : s ≠ 0 := by
    rintro rfl
    have h0 : D 1 (fun _ => (0 : E)) = 0 := (D 1).map_zero
    linarith
  have h₀ : 0 < (derivative (D.taylorRayPoly p (‖s‖⁻¹ • s))).eval 0 := by
    rw [eval_derivative_taylorRayPoly_inv_smul_zero D hp]
    exact mul_pos (inv_pos.2 (norm_pos_iff.2 hs)) h
  intro hP
  exact (Subproblem.neg_of_isPersistentRegularizedMinimizer hp
    (D.natDegree_taylorRayPoly_le p _) h₀ hP).not_ge (norm_nonneg s)

end Exact

end Optimization

end
