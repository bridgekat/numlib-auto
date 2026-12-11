/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ConnGouldToint.Chapter06.Section04

/-!
# Conn, Gould and Toint, Section 6.5: Asymptotically convex models

This module formalizes Section 6.5 of [conn2000trust], which studies runs of the basic trust-region
algorithm whose models become uniformly convex near a limit point. If a model has curvature at least
$\varepsilon$ along a step that does not increase it, the step is at most
$(2/\varepsilon) \|\nabla m(x)\|$ (Lemma 6.5.1). If the model Hessians agree with the objective
Hessian at the centers (assumption AM.5) and the steps give a decrease proportional to $\|s_k\|^2$,
then late iterations are very successful (Lemma 6.5.3) and the radii stay bounded away from zero
(Lemma 6.5.4). Near a critical point with a nonsingular Hessian, convergence of a subsequence then
forces convergence of the whole sequence (Theorems 6.5.2 and 6.5.5).

The printed Lemmas 6.5.3 and 6.5.4 need uniform control of the Hessians along the trial segments,
which pointwise twice differentiability does not give. The corrected statements assume that the
Hessian variation on the trial segments vanishes, and a counterexample shows that the printed
statements fail without it.

## Main definitions

* Assumption AM.5, (6.5.14), `ConnGouldToint.Chapter06.ModelHessianAgreement`: if the objective
  derivatives at the centers tend to zero, the model Hessians at the centers approach the objective
  Hessians.
* `ConnGouldToint.Chapter06.HessianVariationVanishes`: the variation of the Hessians on the trial
  segments tends to zero uniformly.
* Equation (6.5.6), `ConnGouldToint.Chapter06.asymptoticConvexEntryRadius`: the entry radius
  $\mu R / (2c + \mu)$.

## Main results

* Lemma 6.5.1, `ConnGouldToint.Chapter06.lemma_6_5_1`: the step bound (6.5.2)
  $\|s\| \le (2/\varepsilon) \|Dm(x)\|$.
* Theorem 6.5.2, `ConnGouldToint.Chapter06.theorem_6_5_2`: with locally convex models, a subsequence
  converging to a critical point with a nonsingular Hessian makes the whole sequence converge.
* Lemma 6.5.3, `ConnGouldToint.Chapter06.lemma_6_5_3`: along a subsequence with quadratic model
  decrease and vanishing Hessian variation, the iterations are eventually very successful.
* Lemma 6.5.4, `ConnGouldToint.Chapter06.lemma_6_5_4`: under the same conditions along the whole
  run, the iterations are eventually very successful and the radii are bounded away from zero.
* Theorem 6.5.5, `ConnGouldToint.Chapter06.theorem_6_5_5`: near a critical point with a positive
  definite Hessian, the run converges, is eventually very successful, and has radii bounded away
  from zero.
* `ConnGouldToint.Chapter06.lemma_6_5_3_4_counterexample`: a run with exact center data for which
  the printed Lemmas 6.5.3 and 6.5.4 fail.
* `ConnGouldToint.Chapter06.abs_model_error_le`, `ConnGouldToint.Chapter06.norm_fderiv_lower_bound`,
  `ConnGouldToint.Chapter06.tendsto_of_local_step_bound`,
  `ConnGouldToint.Chapter06.BTRRun.exists_delta_lower_bound_of_eventually_verySuccessful` and
  `ConnGouldToint.Chapter06.asymptoticConvexEntryRadius_controls_step`: the estimates in the proofs
  of Lemmas 6.5.3 and 6.5.4 and Theorem 6.5.2.

## Conventions

* The gradient norm of the source is the norm of the derivative `fderiv ℝ f x`. The two agree in a
  Euclidean space.
* A subsequence $(x_{k_i})$ is `x ∘ j`, for a map `j : ℕ → ℕ` with `Tendsto j atTop atTop`. The
  indices need not increase.

## Deviations from the source

* **Lemma 6.5.1 and Theorem 6.5.2** (generalization). The curvature estimates use a lower bound
  along the trial segment. The entry-radius argument uses Fréchet derivatives and takes the
  relevant first-order limits as hypotheses.
* **Lemma 6.5.3** (correction). The statement adds uniform vanishing of the objective and model
  Hessian variation along the trial segments. See `ConnGouldToint.Chapter06.lemma_6_5_3`.
* **Lemma 6.5.4** (correction). The statement adds uniform vanishing of the objective and model
  Hessian variation along the trial segments. See `ConnGouldToint.Chapter06.lemma_6_5_4`.
* **Theorem 6.5.5** (correction). The statement adds local model curvature on the trial segments
  near the limit and vanishing model Hessian variation once the steps vanish. See
  `ConnGouldToint.Chapter06.theorem_6_5_5`.
-/

open Set Filter Topology

namespace ConnGouldToint.Chapter06

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Lemma 6.5.1** of [conn2000trust]. Let $E$ be a real normed space, $m : E \to \mathbb{R}$,
$x, s \in E$ and $\varepsilon > 0$. Suppose that $m$ and $Dm$ are differentiable at every point
$x + ts$ with $t \in [0, 1]$, that
$$\varepsilon \|s\|^2 \le D^2 m(x + ts)(s, s) \quad \text{for all } t \in [0, 1],$$
and that $m(x + s) \le m(x)$. Then the step bound (6.5.2) holds:
$$\|s\| \le \frac{2}{\varepsilon} \|Dm(x)\|.$$

The Hessian bound (6.5.1) is stated only for the quadratic form in the direction of the step.
The decrease condition of the basic trust-region algorithm supplies $m(x + s) \le m(x)$. The
norm of the derivative $Dm(x)$ equals the gradient norm in a Euclidean space.

**Reading.** A lower bound along the accepted trial direction suffices for the step estimate.
-/
theorem lemma_6_5_1 {m : E → ℝ} {x s : E} {ε : ℝ} (hε : 0 < ε)
    (hm : ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ m (x + t • s))
    (hDm : ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ (fderiv ℝ m) (x + t • s))
    (hH : ∀ t ∈ Icc (0 : ℝ) 1, ε * ‖s‖ ^ 2 ≤
      fderiv ℝ (fderiv ℝ m) (x + t • s) s s)
    (hdec : m (x + s) ≤ m x) : ‖s‖ ≤ 2 / ε * ‖fderiv ℝ m x‖ := by
  let c := ε * ‖s‖ ^ 2
  let a := fderiv ℝ m x s
  let v (t : ℝ) := fderiv ℝ m (x + t • s) s - c * t
  have hv (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt v (fderiv ℝ (fderiv ℝ m) (x + t • s) s s - c) t := by
    simpa [v] using ((hDm t ht).hasDerivAt_comp_add_smul.clm_apply
      (hasDerivAt_const t s)).fun_sub ((hasDerivAt_id t).const_mul c)
  have hmono : MonotoneOn v (Icc (0 : ℝ) 1) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (fun t ht ↦ (hv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        rw [(hv t (interior_subset ht)).deriv]
        exact sub_nonneg.mpr (hH t (interior_subset ht)))
  let w (t : ℝ) := m (x + t • s) - (a * t + c * t ^ 2 / 2)
  have hw (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivAt w (v t - a) t := by
    refine ((hm t ht).hasDerivAt_comp_add_smul.sub
      (((hasDerivAt_id t).const_mul a).add
        ((((hasDerivAt_id t).fun_pow 2).const_mul c).div_const 2))).congr_deriv ?_
    simp [v]
    ring
  have hmono' : MonotoneOn w (Icc (0 : ℝ) 1) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (fun t ht ↦ (hw t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hw t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        rw [(hw t (interior_subset ht)).deriv, sub_nonneg]
        simpa [v, a] using hmono (by simp) (interior_subset ht) (interior_subset ht).1)
  have hstep : m x ≤ m (x + s) - (a + c / 2) := by
    simpa [w] using hmono' (show (0 : ℝ) ∈ Icc 0 1 by simp)
      (show (1 : ℝ) ∈ Icc 0 1 by simp) zero_le_one
  have ha : -a ≤ ‖fderiv ℝ m x‖ * ‖s‖ :=
    (neg_le_abs a).trans ((Real.norm_eq_abs a).symm ▸ (fderiv ℝ m x).le_opNorm s)
  rcases eq_or_ne s 0 with rfl | hs
  · rw [norm_zero]
    positivity
  have hs' := norm_pos_iff.mpr hs
  have hprod : (ε * ‖s‖) * ‖s‖ ≤ (2 * ‖fderiv ℝ m x‖) * ‖s‖ := by
    dsimp [c] at hstep
    nlinarith only [hstep, hdec, ha]
  have hb := le_of_mul_le_mul_right hprod hs'
  rw [div_mul_eq_mul_div]
  exact (le_div_iff₀ hε).mpr (by linarith)

/-- **Assumption AM.5** of [conn2000trust], (6.5.14). Let $f : E \to \mathbb{R}$, models
$m_k : E \to \mathbb{R}$ and centers $x_k \in E$. The models satisfy **Hessian agreement** if
$$\lim_{k \to \infty} \|Df(x_k)\| = 0 \implies \lim_{k \to \infty} \|D^2 f(x_k) - D^2
  m_k(x_k)\| = 0.$$

**Reading.** Abstract Fréchet Hessian comparison in operator norm.
-/
def ModelHessianAgreement (f : E → ℝ) (m : ℕ → E → ℝ) (x : ℕ → E) : Prop :=
  Tendsto (fun k ↦ ‖fderiv ℝ f (x k)‖) atTop (𝓝 0) →
    Tendsto (fun k ↦ ‖fderiv ℝ (fderiv ℝ f) (x k) - fderiv ℝ (fderiv ℝ (m k)) (x k)‖)
      atTop (𝓝 0)

/-- Let $m_k : E \to \mathbb{R}$ be functions and $x_k, s_k \in E$. The **Hessian variation
vanishes** on the segments $[x_k, x_k + s_k]$ if for every $\varepsilon > 0$, for all large $k$,
$$\|D^2 m_k(x_k + t s_k) - D^2 m_k(x_k)\| \le \varepsilon \quad \text{for all } t \in [0, 1].$$

This condition supports the corrected Lemmas 6.5.3 and 6.5.4. For a single function $f$ it is
`HessianVariationVanishes (fun _ ↦ f) x s`.

**Reading.** New uniform control on objective and model Hessian variation along trial segments.
-/
def HessianVariationVanishes (m : ℕ → E → ℝ) (x s : ℕ → E) : Prop :=
  ∀ ε > (0 : ℝ), ∀ᶠ k in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
    ‖fderiv ℝ (fderiv ℝ (m k)) (x k + t • s k) - fderiv ℝ (fderiv ℝ (m k)) (x k)‖ ≤ ε

/-- **Proof of Lemma 6.5.3** of [conn2000trust], model error estimate. Let $f, m : E \to \mathbb{R}$
and $x, s \in E$, with $f$ twice continuously differentiable, $f(x) = m(x)$ and $Df(x) = Dm(x)$.
Suppose that $m$ and $Dm$ are differentiable on the segment $[x, x + s]$, and that
$\|D^2 f(z) - D^2 m(z)\| \le B$ for all $z$ in the segment. Then
$$|f(x + s) - m(x + s)| \le \tfrac12 B \|s\|^2.$$

**Reading.** Error bound assumes explicit Hessian variation estimates on the normed-space segment.
-/
theorem abs_model_error_le {f m : E → ℝ} {x s : E} {B : ℝ}
    (hf : ContDiff ℝ 2 f) (hval : f x = m x) (hgrad : fderiv ℝ f x = fderiv ℝ m x)
    (hm : ∀ z ∈ segment ℝ x (x + s), DifferentiableAt ℝ m z)
    (hDm : ∀ z ∈ segment ℝ x (x + s), DifferentiableAt ℝ (fderiv ℝ m) z)
    (hB : ∀ z ∈ segment ℝ x (x + s),
      ‖fderiv ℝ (fderiv ℝ f) z - fderiv ℝ (fderiv ℝ m) z‖ ≤ B) :
    |f (x + s) - m (x + s)| ≤ (1 / 2 : ℝ) * B * ‖s‖ ^ 2 := by
  have hDf : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  let S := segment ℝ x (x + s)
  let D := f - m
  have hS : Convex ℝ S := convex_segment ..
  have hx : x ∈ S := left_mem_segment ..
  have hs : x + s ∈ S := right_mem_segment ..
  have hdiff (z : E) (hz : z ∈ S) : DifferentiableAt ℝ D z :=
    (hf.differentiable (by norm_num) z).sub (hm z hz)
  have hderiv (z : E) (hz : z ∈ S) :
      fderiv ℝ D z = fderiv ℝ f z - fderiv ℝ m z :=
    fderiv_sub (hf.differentiable (by norm_num) z) (hm z hz)
  have hd (z : E) (hz : z ∈ S) :
      HasFDerivWithinAt (fderiv ℝ D)
        (fderiv ℝ (fderiv ℝ f) z - fderiv ℝ (fderiv ℝ m) z) S z :=
    (((hDf.differentiable (by norm_num) z).hasFDerivAt.sub
      (hDm z hz).hasFDerivAt).hasFDerivWithinAt).congr hderiv (hderiv z hz)
  have hseg (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : x + t • s ∈ S := by
    simpa only [add_sub_cancel_left] using hS.add_smul_sub_mem hx hs ht
  have hbound := norm_sub_firstOrder_le_of_lipschitz_on_segment
    (f := D) (x := x) (s := s) (γ := B) (fun t ht ↦ hdiff _ (hseg t ht)) (by
      intro t ht
      have hb := hS.norm_image_sub_le_of_norm_hasFDerivWithin_le hd hB hx (hseg t ht)
      simpa only [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1, mul_assoc] using hb)
  simpa [D, hval, hderiv x hx, hgrad, Real.norm_eq_abs] using hbound

/-- **Lemma 6.5.3** of [conn2000trust]. Let $f : E \to \mathbb{R}$ be twice continuously
differentiable, let $m_k : E \to \mathbb{R}$ be models with centers $x_k$ and steps $s_k$, and
let $\eta_2$ be the very successful threshold of the parameters $P$. Let $(k_i)$ be a sequence
of indices with $k_i \to \infty$, and let $\kappa > 0$. Suppose that, for all $k$, $m_k$ and
$Dm_k$ are differentiable on the segment $[x_k, x_k + s_k]$, $f(x_k) = m_k(x_k)$ and
$Df(x_k) = Dm_k(x_k)$. Suppose that $\|Df(x_k)\| \to 0$, that the models satisfy AM.5, and that
the Hessian variation of $f$ and of $m_{k_i}$ vanishes on the segments
$[x_{k_i}, x_{k_i} + s_{k_i}]$. If for all large $i$
$$0 < \kappa \|s_{k_i}\|^2 \le m_{k_i}(x_{k_i}) - m_{k_i}(x_{k_i} + s_{k_i}),$$
then $\rho_{k_i} \ge \eta_2$ for all large $i$.

**Correction.** The printed proof needs uniform control of the Hessians along vanishing steps,
which pointwise twice differentiability does not give. The statement adds the two Hessian
variation hypotheses. Without them the lemma fails, as
`ConnGouldToint.Chapter06.lemma_6_5_3_4_counterexample` shows.

For a run of the basic trust-region algorithm, Theorem 6.4.6 supplies the limit
$\|Df(x_k)\| \to 0$. The two variation hypotheses are
`ConnGouldToint.Chapter06.HessianVariationVanishes`. -/
theorem lemma_6_5_3 {P : BTRParams} {f : E → ℝ}
    {x s : ℕ → E} {m : ℕ → E → ℝ} {j : ℕ → ℕ} (hj : Tendsto j atTop atTop)
    {κ : ℝ} (hκ : 0 < κ) (hf : ContDiff ℝ 2 f)
    (hm : ∀ k z, z ∈ segment ℝ (x k) (x k + s k) → DifferentiableAt ℝ (m k) z)
    (hDm : ∀ k z, z ∈ segment ℝ (x k) (x k + s k) →
      DifferentiableAt ℝ (fderiv ℝ (m k)) z)
    (hval : ∀ k, f (x k) = m k (x k))
    (hgrad : ∀ k, fderiv ℝ f (x k) = fderiv ℝ (m k) (x k))
    (hcrit : Tendsto (fun k ↦ ‖fderiv ℝ f (x k)‖) atTop (𝓝 0))
    (hagree : ModelHessianAgreement f m x)
    (hFvar : HessianVariationVanishes (fun _ ↦ f) (x ∘ j) (s ∘ j))
    (hMvar : HessianVariationVanishes (m ∘ j) (x ∘ j) (s ∘ j))
    (hdec : ∀ᶠ i in atTop, 0 < κ * ‖s (j i)‖ ^ 2 ∧
      κ * ‖s (j i)‖ ^ 2 ≤ m (j i) (x (j i)) - m (j i) (x (j i) + s (j i))) :
    ∀ᶠ i in atTop, P.η₂ ≤ btrRatio f (m (j i)) (x (j i)) (s (j i)) := by
  let δ := κ * (1 - P.η₂) / 2
  have hδ : 0 < δ := by dsimp [δ]; positivity [sub_pos.mpr P.eta₂_lt_one]
  have hc := ((hagree hcrit).comp hj).eventually (gt_mem_nhds hδ)
  filter_upwards [hFvar δ hδ, hMvar δ hδ, hc, hdec] with i hF hM hc hi
  let k := j i
  let Hf := fderiv ℝ (fderiv ℝ f)
  let Hm := fderiv ℝ (fderiv ℝ (m k))
  have hB (z : E) (hz : z ∈ segment ℝ (x k) (x k + s k)) :
      ‖Hf z - Hm z‖ ≤ 3 * δ := by
    rw [segment_eq_image] at hz
    rcases hz with ⟨t, ht, rfl⟩
    have heq : (1 - t) • x k + t • (x k + s k) = x k + t • s k := by
      rw [smul_add, ← add_assoc, ← add_smul, sub_add_cancel, one_smul]
    dsimp only
    rw [heq]
    have hEq :
        Hf (x k + t • s k) - Hm (x k + t • s k) =
          (Hf (x k + t • s k) - Hf (x k)) + (Hf (x k) - Hm (x k)) -
            (Hm (x k + t • s k) - Hm (x k)) := by abel
    rw [hEq]
    have h₁ : ‖Hf (x k + t • s k) - Hf (x k)‖ ≤ δ := hF t ht
    have h₂ : ‖Hf (x k) - Hm (x k)‖ ≤ δ := le_of_lt hc
    have h₃ : ‖Hm (x k + t • s k) - Hm (x k)‖ ≤ δ := hM t ht
    have hb := norm_sub_le
      (Hf (x k + t • s k) - Hf (x k) + (Hf (x k) - Hm (x k)))
      (Hm (x k + t • s k) - Hm (x k))
    linarith only [hb, norm_add_le (Hf (x k + t • s k) - Hf (x k))
      (Hf (x k) - Hm (x k)), h₁, h₂, h₃]
  have he := abs_model_error_le hf (hval k) (hgrad k) (hm k) (hDm k) hB
  have hp := hi.1.trans_le hi.2
  have hcoef : (1 / 2 : ℝ) * (3 * δ) ≤ (1 - P.η₂) * κ := by
    dsimp [δ]
    nlinarith only [mul_nonneg hκ.le (sub_nonneg.mpr P.eta₂_lt_one.le)]
  have herr : |f (x k + s k) - m k (x k + s k)| ≤
      (1 - P.η₂) * (m k (x k) - m k (x k + s k)) := calc
    _ ≤ (1 / 2 : ℝ) * (3 * δ) * ‖s k‖ ^ 2 := he
    _ ≤ ((1 - P.η₂) * κ) * ‖s k‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)
    _ = (1 - P.η₂) * (κ * ‖s k‖ ^ 2) := mul_assoc ..
    _ ≤ _ := mul_le_mul_of_nonneg_left hi.2 (sub_nonneg.mpr P.eta₂_lt_one.le)
  have hfit : f (x k) - (m k (x k) - m k (x k + s k)) = m k (x k + s k) := by
    rw [hval k, sub_sub_cancel]
  have h := Optimization.le_reductionRatio_of_abs_sub_le
    (f := f) (x := x k) (s := s k) hp (by rwa [hfit])
  simpa [btrRatio] using h

/-- **Proof of Lemma 6.5.4** of [conn2000trust], radius floor, also used for Theorem 12.4.5. If all
iterations of a run of the basic trust-region algorithm from some index on are very successful,
then there is $\delta > 0$ with $\Delta_k \ge \delta$ for all $k$. -/
theorem BTRRun.exists_delta_lower_bound_of_eventually_verySuccessful
    {P : BTRParams} {f : E → ℝ} {sufficient : ℕ → (E → ℝ) → E → E → Prop}
    (run : BTRRun f P sufficient) (hv : ∀ᶠ k in atTop, k ∈ run.verySuccessful) :
    ∃ δ > 0, ∀ k, δ ≤ run.Δ k := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hv
  have hprefix (n : ℕ) : ∃ δ > 0, ∀ k ≤ n, δ ≤ run.Δ k := by
    induction n with
    | zero =>
      exact ⟨run.Δ 0, run.delta_pos 0, fun k hk ↦ by simp [Nat.eq_zero_of_le_zero hk]⟩
    | succ n ih =>
      obtain ⟨δ, hδ, hδn⟩ := ih
      refine ⟨min δ (run.Δ (n + 1)), lt_min hδ (run.delta_pos _), fun k hk ↦ ?_⟩
      rcases Nat.lt_or_eq_of_le hk with h | rfl
      · exact (min_le_left _ _).trans (hδn k (Nat.le_of_lt_succ h))
      · exact min_le_right _ _
  obtain ⟨δ, hδ, hδN⟩ := hprefix N
  refine ⟨δ, hδ, fun k ↦ ?_⟩
  induction k with
  | zero => exact hδN 0 (Nat.zero_le _)
  | succ k ih =>
    by_cases hk : N ≤ k
    · exact ih.trans ((run.radius_update k).very_successful (hN k hk))
    · exact hδN (k + 1) (Nat.succ_le_of_lt (lt_of_not_ge hk))

/-- **Lemma 6.5.4** of [conn2000trust]. Consider a run of the basic trust-region algorithm for a
twice continuously differentiable $f : E \to \mathbb{R}$, with iterates $x_k$, steps $s_k$,
radii $\Delta_k$ and models $m_k$, and let $\kappa > 0$. Suppose that, for all $k$, $m_k$ and
$Dm_k$ are differentiable on the segment $[x_k, x_k + s_k]$, $f(x_k) = m_k(x_k)$ and
$Df(x_k) = Dm_k(x_k)$. Suppose that $\|Df(x_k)\| \to 0$, that the models satisfy AM.5, and that
the Hessian variation of $f$ and of $m_k$ vanishes on the segments $[x_k, x_k + s_k]$. If for
all large $k$
$$0 < \kappa \|s_k\|^2 \le m_k(x_k) - m_k(x_k + s_k),$$
then all iterations from some index on are very successful, and there is $\delta > 0$ with
$\Delta_k \ge \delta$ for all $k$.

**Correction.** As in Lemma 6.5.3, the statement adds the two Hessian variation hypotheses, here
along the whole sequence. Without them the lemma fails, as
`ConnGouldToint.Chapter06.lemma_6_5_3_4_counterexample` shows.

The lower bound covers the finite prefix of the run as well as the tail. -/
theorem lemma_6_5_4 {P : BTRParams} {f : E → ℝ}
    {sufficient : ℕ → (E → ℝ) → E → E → Prop} (run : BTRRun f P sufficient)
    {κ : ℝ} (hκ : 0 < κ) (hf : ContDiff ℝ 2 f)
    (hm : ∀ k z, z ∈ segment ℝ (run.x k) (run.x k + run.s k) →
      DifferentiableAt ℝ (run.model k) z)
    (hDm : ∀ k z, z ∈ segment ℝ (run.x k) (run.x k + run.s k) →
      DifferentiableAt ℝ (fderiv ℝ (run.model k)) z)
    (hval : ∀ k, f (run.x k) = run.model k (run.x k))
    (hgrad : ∀ k, fderiv ℝ f (run.x k) = fderiv ℝ (run.model k) (run.x k))
    (hcrit : Tendsto (fun k ↦ ‖fderiv ℝ f (run.x k)‖) atTop (𝓝 0))
    (hagree : ModelHessianAgreement f run.model run.x)
    (hFvar : HessianVariationVanishes (fun _ ↦ f) run.x run.s)
    (hMvar : HessianVariationVanishes run.model run.x run.s)
    (hdec : ∀ᶠ k in atTop, 0 < κ * ‖run.s k‖ ^ 2 ∧
      κ * ‖run.s k‖ ^ 2 ≤ run.model k (run.x k) - run.model k (run.x k + run.s k)) :
    (∀ᶠ k in atTop, k ∈ run.verySuccessful) ∧ ∃ δ > 0, ∀ k, δ ≤ run.Δ k := by
  have hv : ∀ᶠ k in atTop, k ∈ run.verySuccessful :=
    lemma_6_5_3 (P := P) (j := id) tendsto_id hκ hf hm hDm hval hgrad hcrit hagree hFvar hMvar hdec
  exact ⟨hv, run.exists_delta_lower_bound_of_eventually_verySuccessful hv⟩

/-- **Proofs of Theorems 6.5.2 and 8.4.8** of [conn2000trust], local derivative lower bound. Let
$f : E \to \mathbb{R}$ and $x_0 \in E$, with $Df$ differentiable at $x_0$ and $Df(x_0) = 0$. Let
$\sigma > 0$ with $\|D^2 f(x_0) v\| \ge \sigma \|v\|$ for all $v$. Then there is $R > 0$ such
that
$$\tfrac{\sigma}{2} \|x - x_0\| \le \|Df(x)\| \quad \text{whenever } \|x - x_0\| < R.$$

**Reading.** Abstract normed-space derivative estimate with quantitative nonsingularity.
-/
theorem norm_fderiv_lower_bound {f : E → ℝ} {x₀ : E}
    (hf : DifferentiableAt ℝ (fderiv ℝ f) x₀) (hzero : fderiv ℝ f x₀ = 0)
    {σ : ℝ} (hσ : 0 < σ) (hH : ∀ v, σ * ‖v‖ ≤ ‖fderiv ℝ (fderiv ℝ f) x₀ v‖) :
    ∃ R > 0, ∀ x, ‖x - x₀‖ < R → (σ / 2) * ‖x - x₀‖ ≤ ‖fderiv ℝ f x‖ := by
  have h := Asymptotics.isLittleO_iff.mp hf.hasFDerivAt.isLittleO (half_pos hσ)
  obtain ⟨R, hR, hRsub⟩ := Metric.eventually_nhds_iff_ball.mp h
  refine ⟨R, hR, fun x hx ↦ ?_⟩
  have hx' := hRsub x (show x ∈ Metric.ball x₀ R by simpa [dist_eq_norm] using hx)
  rw [hzero, sub_zero] at hx'
  have ht := norm_sub_le (fderiv ℝ f x)
    (fderiv ℝ f x - fderiv ℝ (fderiv ℝ f) x₀ (x - x₀))
  rw [sub_sub_cancel] at ht
  linarith only [ht, hx', hH (x - x₀)]

/-- **Equation (6.5.6)** of [conn2000trust]. For a neighborhood radius $R$, a model curvature $\mu$
and a local upper slope $c$ of the gradient, the **entry radius** is
$$\frac{\mu R}{2c + \mu}.$$

Its value is $0$ when $2c + \mu = 0$. -/
noncomputable def asymptoticConvexEntryRadius (R μ c : ℝ) : ℝ :=
  μ * R / (2 * c + μ)

/-- **Equation (6.5.6)** of [conn2000trust], step control. Let $\mu > 0$ and $c \ge 0$. If
$d \le \mu R / (2c + \mu)$ and $t \le (2 / \mu) c d$, then $d + t \le R$.

Here $d$ is the distance of an iterate to the limit point and $t$ is the length of the next
step, so the next iterate stays within distance $R$. -/
theorem asymptoticConvexEntryRadius_controls_step {R μ c d step : ℝ}
    (hμ : 0 < μ) (hc : 0 ≤ c)
    (hd : d ≤ asymptoticConvexEntryRadius R μ c)
    (hstep : step ≤ (2 / μ) * c * d) : d + step ≤ R := by
  have hden : 0 < 2 * c + μ := by positivity
  have hfactor : 0 ≤ (2 / μ) * c := by positivity
  have hscaled := add_le_add hd (mul_le_mul_of_nonneg_left hd hfactor)
  refine (add_le_add (le_refl d) hstep).trans (hscaled.trans_eq ?_)
  unfold asymptoticConvexEntryRadius
  field_simp
  ring

omit [NormedSpace ℝ E] in
/-- **Proofs of Theorems 6.5.2 and 8.4.8** of [conn2000trust], neighborhood trapping argument. Let
$E$ be a normed group, $x_k, x_0 \in E$, and $u_k \to 0$ in $\mathbb{R}$. Let $R > 0$, $c > 0$
and $C \in \mathbb{R}$. Suppose that a subsequence $x_{k_i}$ converges to $x_0$, that
$c \|x_k - x_0\| \le u_k$ for every $k$ with $\|x_k - x_0\| < R$, and that, for all large $k$,
$\|x_k - x_0\| < R$ implies $\|x_{k+1} - x_k\| \le C u_k$. Then $x_k \to x_0$.

**Reading.** Abstract neighborhood trapping argument with explicit local step control.
-/
theorem tendsto_of_local_step_bound {x : ℕ → E} {x₀ : E} {u : ℕ → ℝ}
    {R C c : ℝ} (hR : 0 < R) (hc : 0 < c)
    (hu : Tendsto u atTop (𝓝 0))
    {j : ℕ → ℕ} (hj : Tendsto j atTop atTop) (hx : Tendsto (x ∘ j) atTop (𝓝 x₀))
    (hlower : ∀ k, ‖x k - x₀‖ < R → c * ‖x k - x₀‖ ≤ u k)
    (hstep : ∀ᶠ k in atTop, ‖x k - x₀‖ < R → ‖x (k + 1) - x k‖ ≤ C * u k) :
    Tendsto x atTop (𝓝 x₀) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let r := min (R / 2) ε
  have hr : 0 < r := lt_min (half_pos hR) hε
  have hrR : r ≤ R / 2 := min_le_left _ _
  have ht : ∀ᶠ k in atTop, C * u k < R / 2 :=
    (by simpa using (tendsto_const_nhds (x := C)).mul hu : Tendsto (C * u ·) atTop (𝓝 0)).eventually
      (gt_mem_nhds (half_pos hR))
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (hstep.and (ht.and (hu.eventually (gt_mem_nhds (mul_pos hc hr)))))
  have hentry := (hx.eventually (Metric.ball_mem_nhds x₀ hr)).and
    (hj.eventually (eventually_ge_atTop N))
  obtain ⟨i, hi, hiN⟩ := hentry.exists
  have hstart : ‖x (j i) - x₀‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hi
  have hind (d : ℕ) : ‖x (j i + d) - x₀‖ < r := by
    induction d with
    | zero => simpa using hstart
    | succ d ih =>
      let k := j i + d
      have hkN : N ≤ k := hiN.trans (Nat.le_add_right _ _)
      have hkR : ‖x k - x₀‖ < R := ih.trans_le (hrR.trans (by linarith))
      have hs := ((hN k hkN).1 hkR).trans_lt (hN k hkN).2.1
      have htri := norm_add_le (x (k + 1) - x k) (x k - x₀)
      rw [sub_add_sub_cancel] at htri
      have hnext : ‖x (k + 1) - x₀‖ < R := by linarith only [htri, hs, ih, hrR]
      have hbound := (hlower (k + 1) hnext).trans_lt
        (hN (k + 1) (hkN.trans (Nat.le_succ _))).2.2
      exact lt_of_mul_lt_mul_left hbound hc.le
  refine ⟨j i, fun k hk ↦ ?_⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [dist_eq_norm]
  exact (hind d).trans_le (min_le_right _ _)

/-- **Lemma 6.5.1 proof** of [conn2000trust].

**Reading.** Fréchet Taylor estimate uses the curvature along the trial segment.
-/
private theorem step_norm_le_of_model_curvature {P : BTRParams} {f : E → ℝ}
    {sufficient : ℕ → (E → ℝ) → E → E → Prop} (run : BTRRun f P sufficient)
    {k : ℕ} {μ : ℝ} (hμ : 0 < μ)
    (hm : ∀ z ∈ segment ℝ (run.x k) (run.x k + run.s k), DifferentiableAt ℝ (run.model k) z)
    (hDm : ∀ z ∈ segment ℝ (run.x k) (run.x k + run.s k),
      DifferentiableAt ℝ (fderiv ℝ (run.model k)) z)
    (hgrad : fderiv ℝ f (run.x k) = fderiv ℝ (run.model k) (run.x k))
    (hcurv : ∀ z ∈ segment ℝ (run.x k) (run.x k + run.s k), μ * ‖run.s k‖ ^ 2 ≤
      fderiv ℝ (fderiv ℝ (run.model k)) z (run.s k) (run.s k)) :
    ‖run.s k‖ ≤ 2 / μ * ‖fderiv ℝ f (run.x k)‖ := by
  have hseg (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      run.x k + t • run.s k ∈ segment ℝ (run.x k) (run.x k + run.s k) := by
    simpa only [add_sub_cancel_left] using
      (convex_segment (𝕜 := ℝ) (run.x k) (run.x k + run.s k)).add_smul_sub_mem
        (left_mem_segment ℝ (run.x k) _) (right_mem_segment ℝ (run.x k) _) ht
  rw [hgrad]
  exact lemma_6_5_1 hμ (fun t ht ↦ hm _ (hseg t ht)) (fun t ht ↦ hDm _ (hseg t ht))
    (fun t ht ↦ hcurv _ (hseg t ht)) (sub_nonneg.mp (run.predicted_pos k).le)

/-- **Theorem 6.5.2** of [conn2000trust]. Consider a run of the basic trust-region algorithm for a
twice continuously differentiable $f : E \to \mathbb{R}$, with iterates $x_k$, steps $s_k$ and
models $m_k$. Let $x_0 \in E$ be the limit of a subsequence $x_{k_i}$, with $Df(x_0) = 0$, and
suppose that $\|Df(x_k)\| \to 0$. Let $\sigma, R, \mu > 0$ with
$\|D^2 f(x_0) v\| \ge \sigma \|v\|$ for all $v$. Suppose that, for all $k$, $m_k$ and $Dm_k$ are
differentiable on the segment $[x_k, x_k + s_k]$ and $Df(x_k) = Dm_k(x_k)$. Suppose also that,
for all large $k$ with $\|x_k - x_0\| < R$,
$$\mu \|s_k\|^2 \le D^2 m_k(z)(s_k, s_k) \quad \text{for all } z \in [x_k, x_k + s_k].$$
Then $x_k \to x_0$.

The lower bound on $D^2 f(x_0)$ as a linear map is the finite-dimensional form of
nonsingularity. The convexity of the models is needed only along the trial steps near $x_0$. For
a run of the basic trust-region algorithm, Theorem 6.4.6 supplies the limit $\|Df(x_k)\| \to 0$.

**Reading.** Explicit first-order limits and a model curvature hypothesis along trial segments.
-/
theorem theorem_6_5_2 {P : BTRParams} {f : E → ℝ}
    {sufficient : ℕ → (E → ℝ) → E → E → Prop} (run : BTRRun f P sufficient)
    {x₀ : E} {j : ℕ → ℕ} (hj : Tendsto j atTop atTop)
    (hx : Tendsto (run.x ∘ j) atTop (𝓝 x₀)) (hf : ContDiff ℝ 2 f)
    (hzero : fderiv ℝ f x₀ = 0)
    (hcrit : Tendsto (fun k ↦ ‖fderiv ℝ f (run.x k)‖) atTop (𝓝 0))
    {σ R μ : ℝ} (hσ : 0 < σ) (hR : 0 < R) (hμ : 0 < μ)
    (hH : ∀ v, σ * ‖v‖ ≤ ‖fderiv ℝ (fderiv ℝ f) x₀ v‖)
    (hm : ∀ k z, z ∈ segment ℝ (run.x k) (run.x k + run.s k) →
      DifferentiableAt ℝ (run.model k) z)
    (hDm : ∀ k z, z ∈ segment ℝ (run.x k) (run.x k + run.s k) →
      DifferentiableAt ℝ (fderiv ℝ (run.model k)) z)
    (hgrad : ∀ k, fderiv ℝ f (run.x k) = fderiv ℝ (run.model k) (run.x k))
    (hcurv : ∀ᶠ k in atTop, ‖run.x k - x₀‖ < R →
      ∀ z ∈ segment ℝ (run.x k) (run.x k + run.s k), μ * ‖run.s k‖ ^ 2 ≤
        fderiv ℝ (fderiv ℝ (run.model k)) z (run.s k) (run.s k)) :
    Tendsto run.x atTop (𝓝 x₀) := by
  have hd := (hf.fderiv_right (show (1 : WithTop ℕ∞) + 1 ≤ 2 by norm_num)).differentiable
    (by norm_num) x₀
  obtain ⟨r, hr, hlow⟩ := norm_fderiv_lower_bound hd hzero hσ hH
  refine tendsto_of_local_step_bound (C := 2 / μ) (lt_min hR hr) (half_pos hσ)
    hcrit hj hx (fun k hk ↦ hlow _ (hk.trans_le (min_le_right _ _))) ?_
  filter_upwards [hcurv] with k hk hnear
  have hb := step_norm_le_of_model_curvature run hμ (hm k) (hDm k) (hgrad k)
    (hk (hnear.trans_le (min_le_left _ _)))
  by_cases hs : k ∈ run.successful
  · rw [run.iterate_update, Optimization.acceptStep_of_le hs, add_sub_cancel_left]
    exact hb
  · rw [run.iterate_eq_of_unsuccessful hs, sub_self, norm_zero]
    exact mul_nonneg (div_nonneg (by norm_num) hμ.le) (norm_nonneg _)

/-- **Theorem 6.5.5 proof** of [conn2000trust].

**Reading.** Abstract local convergence and continuity yield uniform objective Hessian variation.
-/
private theorem hessianVariationVanishes_of_tendsto {f : E → ℝ} (hf : ContDiff ℝ 2 f)
    {x s : ℕ → E} {x₀ : E} (hx : Tendsto x atTop (𝓝 x₀)) (hs : Tendsto s atTop (𝓝 0)) :
    HessianVariationVanishes (fun _ ↦ f) x s := by
  intro ε hε
  let H := fderiv ℝ (fderiv ℝ f)
  have hH : ContinuousAt H x₀ :=
    ((hf.fderiv_right (show (1 : WithTop ℕ∞) + 1 ≤ 2 by norm_num)).fderiv_right
      (show (0 : WithTop ℕ∞) + 1 ≤ 1 by norm_num)).continuous.continuousAt
  obtain ⟨δ, hδ, hd⟩ := Metric.continuousAt_iff.mp hH (ε / 2) (half_pos hε)
  filter_upwards [hx.eventually (Metric.ball_mem_nhds x₀ (half_pos hδ)),
    hs.eventually (Metric.ball_mem_nhds 0 (half_pos hδ))] with k hxk hsk t ht
  have hxk' : ‖x k - x₀‖ < δ / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hxk
  have hsk' : ‖s k‖ < δ / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hsk
  have hts : ‖t • s k‖ ≤ ‖s k‖ := by
    rw [norm_smul, Real.norm_of_nonneg ht.1]
    exact mul_le_of_le_one_left (norm_nonneg _) ht.2
  have hseg : dist (x k + t • s k) x₀ < δ := by
    rw [dist_eq_norm, add_comm (x k), add_sub_assoc]
    linarith only [norm_add_le (t • s k) (x k - x₀), hts, hxk', hsk']
  have h₁ := hd hseg
  have h₂ := hd (show dist (x k) x₀ < δ by rw [dist_eq_norm]; linarith)
  rw [dist_eq_norm] at h₁ h₂
  have hb := norm_sub_le (H (x k + t • s k) - H x₀) (H (x k) - H x₀)
  rw [sub_sub_sub_cancel_right] at hb
  exact hb.trans (by linarith)

/-- **Theorem 6.5.5** of [conn2000trust]. Let $F$ be a real Hilbert space, and consider a run of the
basic trust-region algorithm for a twice continuously differentiable $f : F \to \mathbb{R}$,
with iterates $x_k$, steps $s_k$, radii $\Delta_k$, models $m_k$ and trust-region norms
$\|\cdot\|_k$. Let $x_0$ be the limit of a subsequence $x_{k_i}$, with $Df(x_0) = 0$, and
suppose that $\|Df(x_k)\| \to 0$. Let $\sigma, R, \mu, K, B, \kappa > 0$, and suppose:

* $D^2 f(x_0)(v, v) \ge \sigma \|v\|^2$ for all $v$, and $\|v\| \le K \|v\|_k$ for all $k$ and
  $v$;
* $0 < \beta_k \le B$, and the step satisfies the sufficient decrease condition $\kappa \|\nabla
  f(x_k)\| \min\{\|\nabla f(x_k)\| / \beta_k, \Delta_k\} \le m_k(x_k) - m_k(x_k + s_k)$ with
  $\kappa < 1$, for all $k$;
* for all $k$, $m_k$ and $Dm_k$ are differentiable on $[x_k, x_k + s_k]$, $f(x_k) = m_k(x_k)$
  and $Df(x_k) = Dm_k(x_k)$, and the models satisfy AM.5;
* for all large $k$ with $\|x_k - x_0\| < R$, $\mu \|s_k\|^2 \le D^2 m_k(z)(s_k, s_k)$ for all
  $z \in [x_k, x_k + s_k]$;
* if $s_k \to 0$, then the Hessian variation of the models vanishes on the segments
  $[x_k, x_k + s_k]$.

Then $x_k \to x_0$, all iterations from some index on are very successful, and there is
$\delta > 0$ with $\Delta_k \ge \delta$ for all $k$.

**Correction.** Agreement of the Hessians at the centers alone does not control the models on
whole trial segments. The statement adds the local model curvature condition, which keeps the
trial steps near $x_0$ once the iterates enter its neighborhood, and the model variation
condition, which supplies the remaining hypothesis of Lemma 6.5.4 once the steps vanish. -/
theorem theorem_6_5_5 {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] {P : BTRParams} {f : F → ℝ}
    {sufficient : ℕ → (F → ℝ) → F → F → Prop} (run : BTRRun f P sufficient)
    {x₀ : F} {j : ℕ → ℕ} (hj : Tendsto j atTop atTop)
    (hx : Tendsto (run.x ∘ j) atTop (𝓝 x₀)) (hf : ContDiff ℝ 2 f)
    (hzero : fderiv ℝ f x₀ = 0)
    (hcrit : Tendsto (fun k ↦ ‖fderiv ℝ f (run.x k)‖) atTop (𝓝 0))
    {σ R μ K B κ : ℝ} (hσ : 0 < σ) (hR : 0 < R) (hμ : 0 < μ)
    (hK : 0 < K) (hB : 0 < B) (hκ : 0 < κ)
    (hH : ∀ v, σ * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ f) x₀ v v)
    (hnorm : ∀ k v, ‖v‖ ≤ K * run.p k v)
    (β : ℕ → ℝ) (hβ : ∀ k, 0 < β k) (hβB : ∀ k, β k ≤ B)
    (hm : ∀ k z, z ∈ segment ℝ (run.x k) (run.x k + run.s k) →
      DifferentiableAt ℝ (run.model k) z)
    (hDm : ∀ k z, z ∈ segment ℝ (run.x k) (run.x k + run.s k) →
      DifferentiableAt ℝ (fderiv ℝ (run.model k)) z)
    (hval : ∀ k, f (run.x k) = run.model k (run.x k))
    (hgrad : ∀ k, fderiv ℝ f (run.x k) = fderiv ℝ (run.model k) (run.x k))
    (hagree : ModelHessianAgreement f run.model run.x)
    (hcurv : ∀ᶠ k in atTop, ‖run.x k - x₀‖ < R →
      ∀ z ∈ segment ℝ (run.x k) (run.x k + run.s k), μ * ‖run.s k‖ ^ 2 ≤
        fderiv ℝ (fderiv ℝ (run.model k)) z (run.s k) (run.s k))
    (hMvar : Tendsto run.s atTop (𝓝 0) → HessianVariationVanishes run.model run.x run.s)
    (hdec : ∀ k, HasSufficientModelDecrease (run.model k) (run.x k) (run.s k)
      (gradient f (run.x k)) (β k) (run.Δ k) κ) :
    Tendsto run.x atTop (𝓝 x₀) ∧ (∀ᶠ k in atTop, k ∈ run.verySuccessful) ∧
      ∃ δ > 0, ∀ k, δ ≤ run.Δ k := by
  have hlower (v : F) : σ * ‖v‖ ≤ ‖fderiv ℝ (fderiv ℝ f) x₀ v‖ := by
    rcases eq_or_ne v 0 with rfl | hv
    · simp
    have hop := (fderiv ℝ (fderiv ℝ f) x₀ v).le_opNorm v
    rw [Real.norm_eq_abs] at hop
    have hb := (hH v).trans ((le_abs_self _).trans hop)
    exact le_of_mul_le_mul_right (by simpa [pow_two, mul_assoc] using hb) (norm_pos_iff.mpr hv)
  have hconv := theorem_6_5_2 run hj hx hf hzero hcrit hσ hR hμ hlower
    hm hDm hgrad hcurv
  have hstep : ∀ᶠ k in atTop, ‖run.s k‖ ≤ 2 / μ * ‖fderiv ℝ f (run.x k)‖ := by
    filter_upwards [hcurv, hconv.eventually (Metric.ball_mem_nhds x₀ hR)] with k hk hnear
    exact step_norm_le_of_model_curvature run hμ (hm k) (hDm k) (hgrad k)
      (hk (by simpa [Metric.mem_ball, dist_eq_norm] using hnear))
  have ht : Tendsto (fun k ↦ 2 / μ * ‖fderiv ℝ f (run.x k)‖) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := 2 / μ)).mul hcrit
  have hsnorm : Tendsto (fun k ↦ ‖run.s k‖) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
      (Eventually.of_forall fun _ ↦ norm_nonneg _) hstep
  have hs : Tendsto run.s atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr hsnorm
  let a := μ / 2
  let b := min (a / B) (1 / K)
  have ha : 0 < a := half_pos hμ
  have hb : 0 < b := lt_min (div_pos ha hB) (div_pos zero_lt_one hK)
  have hq : ∀ᶠ k in atTop, 0 < (κ * a * b) * ‖run.s k‖ ^ 2 ∧
      (κ * a * b) * ‖run.s k‖ ^ 2 ≤
        run.model k (run.x k) - run.model k (run.x k + run.s k) := by
    filter_upwards [hstep] with k hk
    let u := ‖run.s k‖
    let g := ‖gradient f (run.x k)‖
    have hgnorm : g = ‖fderiv ℝ f (run.x k)‖ := by
      unfold g gradient
      exact LinearIsometryEquiv.norm_map _ _
    have hgu : a * u ≤ g := by
      rw [hgnorm]
      change u ≤ 2 / μ * ‖fderiv ℝ f (run.x k)‖ at hk
      rw [div_mul_eq_mul_div] at hk
      dsimp [a]
      linarith only [(le_div_iff₀ hμ).mp hk]
    have hfeas : run.p k (run.s k) ≤ run.Δ k := by
      have h := run.feasible k
      simpa [trustRegion] using h
    have hΔ : u / K ≤ run.Δ k :=
      (div_le_iff₀ hK).mpr ((hnorm k (run.s k)).trans
        (by simpa [mul_comm] using mul_le_mul_of_nonneg_left hfeas hK.le))
    have hmin : b * u ≤ min (g / β k) (run.Δ k) := by
      refine le_min ?_ ?_
      · calc
          _ ≤ (a / B) * u := mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _)
          _ = (a * u) / B := by ring
          _ ≤ g / β k := div_le_div₀ (norm_nonneg _) hgu (hβ k) (hβB k)
      · exact (mul_le_mul_of_nonneg_right (min_le_right (a / B) (1 / K))
          (norm_nonneg _)).trans (by simpa [one_div, div_eq_mul_inv, mul_comm] using hΔ)
    have hu : 0 < u := by
      apply norm_pos_iff.mpr
      intro hz
      have hp := run.predicted_pos k
      simp [hz] at hp
    refine ⟨mul_pos (mul_pos (mul_pos hκ ha) hb) (pow_pos hu _), ?_⟩
    calc
      _ = (κ * (a * u)) * (b * u) := by ring
      _ ≤ (κ * g) * min (g / β k) (run.Δ k) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hgu hκ.le) hmin
          (mul_nonneg hb.le hu.le) (mul_nonneg hκ.le (norm_nonneg _))
      _ ≤ _ := (hdec k).2
  exact ⟨hconv, lemma_6_5_4 run (mul_pos (mul_pos hκ ha) hb) hf hm hDm hval hgrad hcrit
    hagree (hessianVariationVanishes_of_tendsto hf hconv hs) (hMvar hs) hq⟩

private noncomputable def shrinkingRadius (k : ℕ) : ℝ := (1 / 2 : ℝ) ^ k

private theorem shrinkingRadius_pos (k : ℕ) : 0 < shrinkingRadius k :=
  pow_pos (by norm_num) k

private noncomputable def shrinkingQuartic (k : ℕ) (y : ℝ) : ℝ :=
  -(shrinkingRadius k ^ 2)⁻¹ * y ^ 4

private theorem shrinkingQuartic_drop (k : ℕ) :
    shrinkingQuartic k 0 - shrinkingQuartic k (shrinkingRadius k) = shrinkingRadius k ^ 2 := by
  have h := (shrinkingRadius_pos k).ne'
  simp only [shrinkingQuartic, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero, zero_sub]
  field_simp

private theorem contDiff_shrinkingQuartic (k : ℕ) : ContDiff ℝ 2 (shrinkingQuartic k) :=
  contDiff_const.mul (contDiff_id.pow 4)

open ContinuousLinearMap in
private theorem shrinkingQuartic_fderiv (k : ℕ) (y : ℝ) :
    fderiv ℝ (shrinkingQuartic k) y =
      toSpanSingleton ℝ (-(shrinkingRadius k ^ 2)⁻¹ * (4 * y ^ 3)) := by
  unfold shrinkingQuartic
  convert (((hasDerivAt_id y).fun_pow 4).const_mul
    (-(shrinkingRadius k ^ 2)⁻¹)).hasFDerivAt.fderiv using 1 <;> norm_num

open ContinuousLinearMap in
private theorem shrinkingQuartic_hessian_norm (k : ℕ) (y : ℝ) :
    ‖fderiv ℝ (fderiv ℝ (shrinkingQuartic k)) y‖ =
      |-(shrinkingRadius k ^ 2)⁻¹ * (12 * y ^ 2)| := by
  let L := toSpanSingletonLIE ℝ ℝ
  have h : HasDerivAt (fun z : ℝ ↦ -(shrinkingRadius k ^ 2)⁻¹ * (4 * z ^ 3))
      (-(shrinkingRadius k ^ 2)⁻¹ * (12 * y ^ 2)) y := by
    convert (((hasDerivAt_id y).fun_pow 3).const_mul 4).const_mul
      (-(shrinkingRadius k ^ 2)⁻¹) using 1 <;> norm_num
    ring_nf
    simp
  have hL := L.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp y h.hasFDerivAt
  rw [show fderiv ℝ (shrinkingQuartic k) = fun z ↦ L (-(shrinkingRadius k ^ 2)⁻¹ * (4 * z ^ 3))
    from funext (shrinkingQuartic_fderiv k)]
  change ‖fderiv ℝ (⇑L.toContinuousLinearEquiv.toContinuousLinearMap ∘ _) y‖ = _
  rw [← norm_deriv_eq_norm_fderiv, ← fderiv_apply_one_eq_deriv, hL.fderiv]
  change ‖L ((toSpanSingleton ℝ (-(shrinkingRadius k ^ 2)⁻¹ * (12 * y ^ 2))) 1)‖ = _
  simp [L, Real.norm_eq_abs]

private noncomputable def shrinkingQuarticRun :
    BTRRun (fun _ : ℝ ↦ 0) defaultBTRParams
      (fun _ m x s ↦ HasSufficientModelDecrease m x s 0 13 s (1 / 2)) where
  x := fun _ ↦ 0
  s := shrinkingRadius
  Δ := shrinkingRadius
  p := fun _ ↦ normSeminorm ℝ ℝ
  norm_separates := by simp
  model := shrinkingQuartic
  delta_initial_pos := shrinkingRadius_pos 0
  feasible k := by simp [Real.norm_eq_abs, abs_of_pos (shrinkingRadius_pos k)]
  sufficient_decrease k := by
    refine ⟨by norm_num, ?_⟩
    simpa [shrinkingQuartic_drop] using (sq_nonneg (shrinkingRadius k))
  predicted_pos k := by rw [zero_add, shrinkingQuartic_drop]; positivity [shrinkingRadius_pos k]
  iterate_update k := by
    rw [Optimization.acceptStep_of_lt]
    norm_num [Optimization.reductionRatio, defaultBTRParams]
  radius_update k := by
    have hρ : btrRatio (fun _ : ℝ ↦ 0) (shrinkingQuartic k) 0 (shrinkingRadius k) = 0 := by
      simp [btrRatio, Optimization.reductionRatio]
    rw [hρ]
    refine ⟨fun h ↦ ?_, fun h _ ↦ ?_, fun _ ↦ ?_⟩
    · norm_num [defaultBTRParams] at h
    · norm_num [defaultBTRParams] at h
    · simp [defaultBTRParams, shrinkingRadius, pow_succ, mul_comm]

/-- **Counterexample** to Lemmas 6.5.3 and 6.5.4 of [conn2000trust] as printed. There is a run of
the basic trust-region algorithm for the objective $f = 0$ on $\mathbb{R}$, with the parameters
(6.1.6) and the absolute value as trust-region norm, such that:

* each model $m_k$ is twice continuously differentiable, with $m_k(x_k) = 0$, $Dm_k(x_k) = 0$
  and $D^2 m_k(x_k) = 0$;
* $\|D^2 m_k(y)\| \le 12$ for every $y$ in the trust region, and $\|D^2 m_k(x_k + s_k)\| = 12$;
* the model decrease is $m_k(x_k) - m_k(x_k + s_k) = \|s_k\|^2$;
* $\|s_k\| \to 0$ and $\Delta_k \to 0$;
* the reduction ratio is $\rho_k = 0$ for every $k$.

So the models agree exactly with the objective in value, gradient and Hessian at the centers and
the decrease is quadratic in the vanishing step, but every trial is rejected and the radius
tends to zero. The model Hessians are uniformly bounded on the trust regions, but their
variation on the trial segments does not vanish.

The run has $x_k = 0$, $s_k = \Delta_k = 2^{-k}$ and $m_k(y) = -y^4 / \Delta_k^2$. Its
sufficient decrease test is `ConnGouldToint.Chapter06.HasSufficientModelDecrease` with gradient
$0$, which holds for every step that does not increase the model.

**Correction.** Formal counterexample shows the printed assumptions alone are insufficient.
-/
theorem lemma_6_5_3_4_counterexample :
    ∃ run : BTRRun (fun _ : ℝ ↦ 0) defaultBTRParams
      (fun _ m x s ↦ HasSufficientModelDecrease m x s 0 13 s (1 / 2)),
      (∀ k, run.p k = normSeminorm ℝ ℝ) ∧
      (∀ k, ContDiff ℝ 2 (run.model k)) ∧
      (∀ k, run.model k (run.x k) = 0 ∧ fderiv ℝ (run.model k) (run.x k) = 0 ∧
        fderiv ℝ (fderiv ℝ (run.model k)) (run.x k) = 0) ∧
      (∀ k y, y ∈ trustRegion (run.p k) (run.x k) (run.Δ k) →
        ‖fderiv ℝ (fderiv ℝ (run.model k)) y‖ ≤ 12) ∧
      (∀ k, run.model k (run.x k) - run.model k (run.x k + run.s k) = ‖run.s k‖ ^ 2) ∧
      (∀ k, ‖fderiv ℝ (fderiv ℝ (run.model k)) (run.x k + run.s k)‖ = 12) ∧
      Tendsto (fun k ↦ ‖run.s k‖) atTop (𝓝 0) ∧ Tendsto run.Δ atTop (𝓝 0) ∧
      (∀ k, btrRatio (fun _ : ℝ ↦ 0) (run.model k) (run.x k) (run.s k) = 0) := by
  refine ⟨shrinkingQuarticRun, fun _ ↦ rfl, contDiff_shrinkingQuartic, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    change shrinkingQuartic k 0 = 0 ∧ fderiv ℝ (shrinkingQuartic k) 0 = 0 ∧
      fderiv ℝ (fderiv ℝ (shrinkingQuartic k)) 0 = 0
    refine ⟨by simp [shrinkingQuartic], by rw [shrinkingQuartic_fderiv]; simp,
      norm_eq_zero.mp (by rw [shrinkingQuartic_hessian_norm]; simp)⟩
  · intro k y hy
    have h : |y| ≤ shrinkingRadius k := by
      simpa [shrinkingQuarticRun, trustRegion, Real.norm_eq_abs] using hy
    change ‖fderiv ℝ (fderiv ℝ (shrinkingQuartic k)) y‖ ≤ 12
    rw [shrinkingQuartic_hessian_norm, abs_mul, abs_neg,
      abs_of_nonneg (inv_nonneg.mpr (sq_nonneg _)), abs_of_nonneg (by positivity)]
    rw [inv_mul_eq_div]
    apply (div_le_iff₀ (sq_pos_of_pos (shrinkingRadius_pos k))).mpr
    have hs := pow_le_pow_left₀ (abs_nonneg y) h 2
    rw [sq_abs] at hs
    exact mul_le_mul_of_nonneg_left hs (by norm_num)
  · intro k
    change shrinkingQuartic k 0 - shrinkingQuartic k (0 + shrinkingRadius k) =
      ‖shrinkingRadius k‖ ^ 2
    rw [zero_add, shrinkingQuartic_drop, Real.norm_of_nonneg (shrinkingRadius_pos k).le]
  · intro k
    change ‖fderiv ℝ (fderiv ℝ (shrinkingQuartic k)) (0 + shrinkingRadius k)‖ = 12
    rw [zero_add, shrinkingQuartic_hessian_norm, abs_mul, abs_neg,
      abs_of_nonneg (inv_nonneg.mpr (sq_nonneg _)), abs_of_nonneg (by positivity)]
    field_simp [(shrinkingRadius_pos k).ne']
  · have h : Tendsto shrinkingRadius atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa [shrinkingQuarticRun] using h.norm
  · exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  · intro k
    simp [btrRatio, Optimization.reductionRatio]

end ConnGouldToint.Chapter06
