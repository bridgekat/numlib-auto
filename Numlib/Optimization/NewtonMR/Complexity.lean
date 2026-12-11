/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.NumericalLinearAlgebra.Eigen.RandomizedLanczos
import Numlib.Optimization.NewtonMR.Nonconvex
import Numlib.Probability.AdaptiveTrials

/-!
# Iteration and operation complexity of Newton-MR

The complexity theorems of [liu2023newton] for the methods of
`Numlib.Optimization.NewtonMR.Nonconvex`. Algorithm 4 reaches $\|\nabla f(x_k)\| \le
\varepsilon_g$ within $\lceil K\rceil$ iterations,
$K = (f(x_0) - f_{low})\varepsilon_g^{-3/2}/\min\{c_1, c_2, c_3\}$ (Theorem 3), and its number of
Hessian-vector products until then is at most $T\lceil K\rceil$ when every call of the MINRES
solver stops within $T$ iterations (the deterministic core of Theorem 4). Algorithm 5 reaches an
$(\varepsilon_g, \varepsilon_H)$-approximate second-order point within $\bar K_2$ iterations for
almost every seed sequence (Theorem 5); with the randomized Lanczos estimate of
`Numlib.NumericalLinearAlgebra.Eigen.RandomizedLanczos` it does so within an explicit number of
Hessian-vector products with probability at least $(1 - \delta)^{\bar K_2}$ (Theorem 6), and with
a dimension-free count under the benign saddle property (Corollary 4).

## Main definitions

* `NewtonMR.kBar1`, `NewtonMR.kBar2`: the iteration bounds of Theorems 3 and 5.
* `NewtonMR.iterationCost`: the Hessian-vector products of one iteration, `stopIndex + 1` of the
  solver call made at that iteration; `NewtonMR.runCost` sums it over the first $k$ iterations of
  Algorithm 5.
* `NewtonMR.TerminatesAt`: Algorithm 5 stops at iteration $k$.

## Main results

* `NewtonMR.exists_norm_gradient_le`: Theorem 3.
* `NewtonMR.cost_le_of_forall_stopIndex_le`: Theorem 4 with explicit counts.
* `NewtonMR.exists_isApproxSecondOrder_of_forall_good`, `NewtonMR.ae_exists_isApproxSecondOrder`,
  `NewtonMR.measure_exists_isApproxSecondOrder_eq_one`: Theorem 5.
* `Krylov.ae_relevantEigenvalues_eq`: for a random vector every eigenvalue is relevant.
* `NewtonMR.measure_secondOrderCost_gt_le`, `NewtonMR.measure_secondOrderCost_gt_le_of_le_neg`:
  the per-call bounds (22) and (24).
* `NewtonMR.measure_cost_le_ge`: Theorem 6.
* `NewtonMR.measure_cost_le_ge_of_benignSaddle`: Corollary 4.

## Implementation notes

* The big-O statements of the paper are stated with explicit counts, as in
  `Numlib.Optimization.NewtonCG.Complexity`. Probabilities are outer measures under
  `Measure.infinitePi (fun _ => uniformSphere E)` of sets of seed sequences; the almost-everywhere
  form of Theorem 5 assumes the event measurable.
* A run "satisfies (3) after $N$ operations" means: Algorithm 5 terminates at some iteration $k$ at
  an approximate second-order point and the iterations before $k$ used at most $N$
  Hessian-vector products. The call of the terminating iteration, which certifies termination, is
  not counted; it costs at most $\dim E + 1$ (`NewtonMR.secondOrderCost_le_finrank`).
* Every step of Algorithm 5 that is not a first-order step landing at a small gradient decreases
  $f$ strictly, so the terminating index is $k < \bar K_2$.
* Theorem 6 assumes a gap condition that the paper does not state: at the points with
  $\|\nabla f(x)\| \le \varepsilon_g$, $\lambda_{\min}(\nabla^2 f(x)) \notin
  (-\varepsilon_H, -\varepsilon_H/2]$; see `NewtonMR.measure_cost_le_ge`.
* (24) and Corollary 4 carry $\frac{4c(n)^2}{\delta^2}$ in place of
  $\frac{4c(n)^2}{\delta^2} - 1$, from the weaker constant of
  `MeasureTheory.Measure.uniformSphere_inner_sq_le` in (23).
-/

open Set Krylov MeasureTheory
open scoped RealInnerProductSpace ENNReal

namespace NewtonMR

/-! ### Iteration bounds -/

section Bounds

/-- The **iteration bound of Theorem 3** of [liu2023newton]:
$$\bar K_1 = \frac{\Delta\,\varepsilon_g^{-3/2}}{\min\{c_1, c_2, c_3\}},$$
for $\Delta = f(x_0) - f_{low}$ with $f_{low}$ a lower bound of $f$ (the paper has
$f^\star = \min f$). It is a real number; Theorem 3 bounds the first index with a small gradient
by $\lceil\bar K_1\rceil$ (`NewtonMR.exists_norm_gradient_le`). -/
noncomputable def kBar1 (P : NonconvexParams) (Lg LH σ ω Δ : ℝ) : ℝ :=
  Δ * P.εg ^ (-(3 / 2 : ℝ)) / min (min (c1 P LH σ) (c2 P Lg LH σ)) (c3 P LH ω)

/-- The **iteration bound of Theorem 5** of [liu2023newton]:
$$\bar K_2 = \Big\lceil \frac{2\Delta}{\min\{c_1, c_2, c_3, c_4\}}
\max\{\varepsilon_g^{-3/2}, \varepsilon_H^{-3}\} + 1\Big\rceil,$$
for $\Delta = f(x_0) - f_{low}$. The ceiling is `Nat.ceil`. -/
noncomputable def kBar2 (P : NonconvexParams) (Lg LH σ ω Δ : ℝ) : ℕ :=
  ⌈2 * Δ / min (min (min (c1 P LH σ) (c2 P Lg LH σ)) (c3 P LH ω)) (c4 P LH) *
    max (P.εg ^ (-(3 / 2 : ℝ))) (P.εH ^ (-3 : ℝ)) + 1⌉₊

variable {P : NonconvexParams} {Lg LH σ ω : ℝ}

/-- $\min\{c_1, c_2, c_3\} > 0$. -/
theorem min_c123_pos (hP : P.Valid) (hLg : 0 ≤ Lg) (hLH : 0 < LH) (hσ : 0 < σ) (hω : 0 < ω) :
    0 < min (min (c1 P LH σ) (c2 P Lg LH σ)) (c3 P LH ω) :=
  lt_min (lt_min (c1_pos hP hLH hσ) (c2_pos hP hLg hLH hσ)) (c3_pos hP hLH hω)

/-- $\min\{c_1, c_2, c_3, c_4\} > 0$. -/
theorem min_c1234_pos (hP : P.Valid) (hLg : 0 ≤ Lg) (hLH : 0 < LH) (hσ : 0 < σ) (hω : 0 < ω) :
    0 < min (min (min (c1 P LH σ) (c2 P Lg LH σ)) (c3 P LH ω)) (c4 P LH) :=
  lt_min (min_c123_pos hP hLg hLH hσ hω) (c4_pos hP hLH)

/-- $\bar K_1 = \Delta/(\min\{c_1, c_2, c_3\}\,\varepsilon_g^{3/2})$, the form with the decrease per
step in the denominator. -/
theorem kBar1_eq (hP : P.Valid) (Δ : ℝ) :
    kBar1 P Lg LH σ ω Δ =
      Δ / (min (min (c1 P LH σ) (c2 P Lg LH σ)) (c3 P LH ω) * P.εg ^ (3 / 2 : ℝ)) := by
  rw [kBar1, Real.rpow_neg hP.εg_pos.le]
  ring

/-- $\bar K_2 = \lceil 2\Delta/(\min\{c_1, \dots, c_4\}\min\{\varepsilon_g^{3/2},
\varepsilon_H^3\}) + 1\rceil$, the form with the decrease per step in the denominator. -/
theorem kBar2_eq (hP : P.Valid) (Δ : ℝ) :
    kBar2 P Lg LH σ ω Δ =
      ⌈2 * Δ / (min (min (min (c1 P LH σ) (c2 P Lg LH σ)) (c3 P LH ω)) (c4 P LH) *
        min (P.εg ^ (3 / 2 : ℝ)) (P.εH ^ 3)) + 1⌉₊ := by
  have hg : 0 < P.εg ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hP.εg_pos _
  have hH : 0 < P.εH ^ 3 := pow_pos hP.εH_pos 3
  have hmax : max (P.εg ^ (-(3 / 2 : ℝ))) (P.εH ^ (-3 : ℝ)) =
      (min (P.εg ^ (3 / 2 : ℝ)) (P.εH ^ 3))⁻¹ := by
    rw [Real.rpow_neg hP.εg_pos.le, show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg hP.εH_pos.le, Real.rpow_natCast]
    rcases le_total (P.εg ^ (3 / 2 : ℝ)) (P.εH ^ 3) with h | h
    · rw [min_eq_left h, max_eq_left ((inv_le_inv₀ hH hg).2 h)]
    · rw [min_eq_right h, max_eq_right ((inv_le_inv₀ hg hH).2 h)]
  rw [kBar2, hmax]
  ring_nf

end Bounds

/-! ### Algorithm 4: Theorems 3 and 4 -/

section FirstOrder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {f : E → ℝ} {x₀ x : E} {P : NonconvexParams} {flow Lg LH σ ω : ℝ}

variable (f P) in
/-- The number of Hessian-vector products of an iteration of Algorithm 4 of [liu2023newton] at
$x$ (and of Algorithm 5 at $x$ with $\|\nabla f(x)\| > \varepsilon_g$): the number
`stopIndex H g η + 1` of iterations of the solver call `NewtonMR.subsolve H g η`,
$H = \nabla^2 f(x)$, $g = \nabla f(x)$, $\eta = \theta\sqrt{\varepsilon_g}$. Each iteration of
Algorithm 1 costs one Hessian-vector product. -/
noncomputable def firstOrderCost (x : E) : ℕ :=
  stopIndex (Optimization.hessianOperator f x) (gradient f x) P.η + 1

/-- The cost of a first-order iteration, unfolded. -/
theorem firstOrderCost_def :
    firstOrderCost f P x = stopIndex (Optimization.hessianOperator f x) (gradient f x) P.η + 1 :=
  rfl

/-- **Every step of Algorithm 4 decreases $f$.** Under `NewtonMR.NonconvexAssumptions`, at $x$ with
$f(x) \le f(x_0)$ and $\|\nabla f(x)\| > \varepsilon_g$, the step $x^+$ =
`NewtonMR.firstOrderStep f P x` has $f(x^+) < f(x)$. An NPC step decreases $f$ by
$c_3\|\nabla f(x)\|^{3/2} > 0$ (Lemma 9 of [liu2023newton]); a SOL step $x + \alpha d$ decreases it
by at least $\rho\sigma\min\{\delta^2, \|d\|^2\}$, $d \ne 0$ (the step-size part of Lemma 8,
which also covers $\nabla f(x^+) = 0$). -/
theorem firstOrderStep_lt (hA : NonconvexAssumptions f x₀ P flow Lg LH σ ω) (hx : f x ≤ f x₀)
    (hg : P.εg < ‖gradient f x‖) : f (firstOrderStep f P x) < f x := by
  have hP := hA.valid
  have hg0 : gradient f x ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hg; linarith [hP.εg_pos]
  rcases hs : subsolve (Optimization.hessianOperator f x) (gradient f x) P.η with ⟨D, d⟩
  cases D with
  | sol =>
    have hsym := Optimization.hessianOperator_isSymmetric (hA.contDiff.contDiffAt (x := x))
    obtain ⟨-, -, hdK, hd0, -, hpd, h13, -⟩ := subsolve_sol_spec hsym hg0 hP.η_pos.le hs
    have hσd : σ * ‖d‖ ^ 2 ≤ ⟪Optimization.hessianOperator f x d, d⟫ :=
      hA.krylov_regular x hx _ hpd d (subspace_mono _ _ (Nat.le_succ _) hdK)
    have h13' : ⟪gradient f x, d⟫ + ⟪Optimization.hessianOperator f x d, d⟫ ≤ 0 := by
      rwa [real_inner_comm]
    obtain ⟨-, hcase⟩ := decrease_sol_of hA.contDiff hA.lipschitz hA.LH_pos hP.ρS_pos
      hP.ρS_lt_half hA.σ_pos hd0 h13' hσd
    have hρσ : 0 < P.ρS * σ := mul_pos hP.ρS_pos hA.σ_pos
    rw [firstOrderStep_of_sol hs]
    rcases hcase with ⟨-, h2⟩ | ⟨h1, h2⟩
    · have : 0 < 3 * σ * (1 - 2 * P.ρS) / LH :=
        div_pos (mul_pos (mul_pos (by norm_num) hA.σ_pos) (by linarith [hP.ρS_lt_half]))
          hA.LH_pos
      have : 0 < P.ρS * σ * (3 * σ * (1 - 2 * P.ρS) / LH) ^ 2 := by positivity
      linarith
    · rw [h1, one_smul]
      have : 0 < ‖d‖ ^ 2 := by have := norm_pos_iff.2 hd0; positivity
      have : 0 < P.ρS * σ * ‖d‖ ^ 2 := mul_pos hρσ this
      linarith
  | npc =>
    have h := decrease_npc hA hx hg hs
    have : 0 < c3 P LH ω * ‖gradient f x‖ ^ (3 / 2 : ℝ) :=
      mul_pos (c3_pos hP hA.LH_pos hA.ω_pos)
        (Real.rpow_pos_of_pos (hP.εg_pos.trans hg) _)
    linarith

omit [FiniteDimensional ℝ E] in
/-- The output of the solver from its type. -/
private theorem subsolve_eq_of_fst_eq {H : E →L[ℝ] E} {g : E} {η : ℝ} {D : DType}
    (h : (subsolve H g η).1 = D) : subsolve H g η = (D, (subsolve H g η).2) := by
  rw [← h]

/-- **Decrease of a SOL step followed by a large gradient** (Lemma 8 of [liu2023newton]). Under
`NewtonMR.NonconvexAssumptions`, at $x$ with $f(x) \le f(x_0)$ and $\|\nabla f(x)\| >
\varepsilon_g$, if the solver returns SOL and $\|\nabla f(x^+)\| > \varepsilon_g$ for $x^+$ =
`NewtonMR.firstOrderStep f P x`, then $f(x) - f(x^+) \ge \min\{c_1, c_2\}\varepsilon_g$. -/
theorem decrease_firstOrder_of_sol (hA : NonconvexAssumptions f x₀ P flow Lg LH σ ω)
    (hx : f x ≤ f x₀) (hg : P.εg < ‖gradient f x‖)
    (hs : (subsolve (Optimization.hessianOperator f x) (gradient f x) P.η).1 = .sol)
    (hg' : P.εg < ‖gradient f (firstOrderStep f P x)‖) :
    min (c1 P LH σ) (c2 P Lg LH σ) * P.εg ≤ f x - f (firstOrderStep f P x) := by
  have hP := hA.valid
  have hε := hP.εg_pos
  have h := (decrease_sol hA hx hg (subsolve_eq_of_fst_eq hs)).1
  set G := ‖gradient f (firstOrderStep f P x)‖
  have hmin : min P.εg (G ^ 2 / P.εg) = P.εg := by
    refine min_eq_left ?_
    rw [le_div_iff₀ hε]
    nlinarith
  rw [hmin] at h
  have hc1 := c1_pos hP hA.LH_pos hA.σ_pos
  have h1 : min (c1 P LH σ) (c2 P Lg LH σ) * P.εg ≤ min (c1 P LH σ) (c2 P Lg LH σ * P.εg) := by
    refine le_min ?_ ?_
    · calc min (c1 P LH σ) (c2 P Lg LH σ) * P.εg ≤ c1 P LH σ * P.εg := by
            gcongr; exact min_le_left _ _
        _ ≤ c1 P LH σ := mul_le_of_le_one_right hc1.le hP.εg_le_one
    · gcongr; exact min_le_right _ _
  linarith

/-- **Decrease of an NPC step** (Lemma 9 of [liu2023newton]). Under
`NewtonMR.NonconvexAssumptions`, at $x$ with $f(x) \le f(x_0)$ and $\|\nabla f(x)\| >
\varepsilon_g$, if the solver returns NPC then $f(x) - f(x^+) \ge c_3\varepsilon_g^{3/2}$. -/
theorem decrease_firstOrder_of_npc (hA : NonconvexAssumptions f x₀ P flow Lg LH σ ω)
    (hx : f x ≤ f x₀) (hg : P.εg < ‖gradient f x‖)
    (hs : (subsolve (Optimization.hessianOperator f x) (gradient f x) P.η).1 = .npc) :
    c3 P LH ω * P.εg ^ (3 / 2 : ℝ) ≤ f x - f (firstOrderStep f P x) := by
  have hP := hA.valid
  have h := decrease_npc hA hx hg (subsolve_eq_of_fst_eq hs)
  have : c3 P LH ω * P.εg ^ (3 / 2 : ℝ) ≤ c3 P LH ω * ‖gradient f x‖ ^ (3 / 2 : ℝ) :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hP.εg_pos.le hg.le (by norm_num))
      (c3_pos hP hA.LH_pos hA.ω_pos).le
  linarith

/-- $\varepsilon^{3/2} \le \varepsilon$ for $\varepsilon \in [0, 1]$. -/
private theorem rpow_three_halves_le {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    ε ^ (3 / 2 : ℝ) ≤ ε := by
  rw [rpow_three_halves h0]
  exact mul_le_of_le_one_right h0 (Real.sqrt_le_one.2 h1)

/-- **Decrease of a step followed by a large gradient** (Lemmas 8 and 9 of [liu2023newton]).
Under `NewtonMR.NonconvexAssumptions`, at $x$ with $f(x) \le f(x_0)$, $\|\nabla f(x)\| >
\varepsilon_g$ and $\|\nabla f(x^+)\| > \varepsilon_g$:
$f(x) - f(x^+) \ge \min\{c_1, c_2, c_3\}\varepsilon_g^{3/2}$. -/
theorem decrease_firstOrder (hA : NonconvexAssumptions f x₀ P flow Lg LH σ ω)
    (hx : f x ≤ f x₀) (hg : P.εg < ‖gradient f x‖)
    (hg' : P.εg < ‖gradient f (firstOrderStep f P x)‖) :
    min (min (c1 P LH σ) (c2 P Lg LH σ)) (c3 P LH ω) * P.εg ^ (3 / 2 : ℝ) ≤
      f x - f (firstOrderStep f P x) := by
  have hP := hA.valid
  have hpow : 0 ≤ P.εg ^ (3 / 2 : ℝ) := Real.rpow_nonneg hP.εg_pos.le _
  cases hD : (subsolve (Optimization.hessianOperator f x) (gradient f x) P.η).1 with
  | sol =>
    have h := decrease_firstOrder_of_sol hA hx hg hD hg'
    have hm := (min_c123_pos hP hA.Lg_nonneg hA.LH_pos hA.σ_pos hA.ω_pos).le
    calc _ ≤ min (c1 P LH σ) (c2 P Lg LH σ) * P.εg ^ (3 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) hpow
      _ ≤ min (c1 P LH σ) (c2 P Lg LH σ) * P.εg := by
          gcongr
          · exact le_min (c1_pos hP hA.LH_pos hA.σ_pos).le
              (c2_pos hP hA.Lg_nonneg hA.LH_pos hA.σ_pos).le
          · exact rpow_three_halves_le hP.εg_pos.le hP.εg_le_one
      _ ≤ _ := h
  | npc =>
    exact le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hpow)
      (decrease_firstOrder_of_npc hA hx hg hD)

/-- **The iterates of Algorithm 4 stay in the sublevel set**: under
`NewtonMR.NonconvexAssumptions`, $f(x_k) \le f(x_0)$ for every $k$. -/
theorem runFirstOrder_le (hA : NonconvexAssumptions f x₀ P flow Lg LH σ ω) (k : ℕ) :
    f (runFirstOrder f P x₀ k) ≤ f x₀ := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [runFirstOrder_succ]
    split_ifs with hg
    · exact (firstOrderStep_lt hA ih hg).le.trans ih
    · exact ih

/-- The invariant of the proofs of Theorems 3 and 4 of [liu2023newton]. Under
`NewtonMR.NonconvexAssumptions`, if $\|\nabla f(x_l)\| > \varepsilon_g$ for all $l \le m$, then the
iterations $l < m$ of Algorithm 4 split into $n_S$ iterations at which the solver returns SOL and
$n_N$ at which it returns NPC, with $n_S + n_N = m$,
$$n_S\min\{c_1, c_2\}\varepsilon_g + n_N c_3\varepsilon_g^{3/2} \le f(x_0) - f(x_m),$$
and the iterations $l < m$ use at most $T_S n_S + T_N n_N$ Hessian-vector products when the SOL
calls among them take at most $T_S$ and the NPC calls at most $T_N$ solver iterations. -/
theorem firstOrder_invariant (hA : NonconvexAssumptions f x₀ P flow Lg LH σ ω) :
    ∀ m : ℕ, (∀ l ≤ m, P.εg < ‖gradient f (runFirstOrder f P x₀ l)‖) →
      ∃ nS nN : ℕ, nS + nN = m ∧
        nS * (min (c1 P LH σ) (c2 P Lg LH σ) * P.εg) + nN * (c3 P LH ω * P.εg ^ (3 / 2 : ℝ)) ≤
          f x₀ - f (runFirstOrder f P x₀ m) ∧
        ∀ TS TN : ℕ,
          (∀ l < m, (subsolve (Optimization.hessianOperator f (runFirstOrder f P x₀ l))
              (gradient f (runFirstOrder f P x₀ l)) P.η).1 = .sol →
            firstOrderCost f P (runFirstOrder f P x₀ l) ≤ TS) →
          (∀ l < m, (subsolve (Optimization.hessianOperator f (runFirstOrder f P x₀ l))
              (gradient f (runFirstOrder f P x₀ l)) P.η).1 = .npc →
            firstOrderCost f P (runFirstOrder f P x₀ l) ≤ TN) →
          ∑ l ∈ Finset.range m, firstOrderCost f P (runFirstOrder f P x₀ l) ≤
            TS * nS + TN * nN := by
  intro m
  induction m with
  | zero => intro _; exact ⟨0, 0, rfl, by simp, fun _ _ _ _ => by simp⟩
  | succ m ih =>
    intro h
    obtain ⟨nS, nN, hm, hdec, hcost⟩ := ih fun l hl => h l (by omega)
    set x := runFirstOrder f P x₀ m
    have hgm := h m (by omega)
    have hx1 : runFirstOrder f P x₀ (m + 1) = firstOrderStep f P x := by
      simp only [runFirstOrder_succ, hgm, ↓reduceIte]
      rfl
    have hg1 := h (m + 1) le_rfl
    rw [hx1] at hg1 ⊢
    have hxL := runFirstOrder_le hA m
    cases hD : (subsolve (Optimization.hessianOperator f x) (gradient f x) P.η).1 with
    | sol =>
      have hd := decrease_firstOrder_of_sol hA hxL hgm hD hg1
      refine ⟨nS + 1, nN, by omega, by push_cast; linarith, fun TS TN hS hN => ?_⟩
      rw [Finset.sum_range_succ]
      have h1 := hcost TS TN (fun l hl => hS l (by omega)) (fun l hl => hN l (by omega))
      have h2 := hS m (by omega) hD
      nlinarith
    | npc =>
      have hd := decrease_firstOrder_of_npc hA hxL hgm hD
      refine ⟨nS, nN + 1, by omega, by push_cast; linarith, fun TS TN hS hN => ?_⟩
      rw [Finset.sum_range_succ]
      have h1 := hcost TS TN (fun l hl => hS l (by omega)) (fun l hl => hN l (by omega))
      have h2 := hN m (by omega) hD
      nlinarith

/-- The counting step of the proof of Theorem 3 of [liu2023newton]: if $\|\nabla f(x_l)\| >
\varepsilon_g$ for all $l \le m$, then $m < \bar K_1$. The $m$ steps before $x_m$ decrease $f$ by at
least $\min\{c_1, c_2, c_3\}\varepsilon_g^{3/2}$ each, and the step from $x_m$ decreases it
strictly. -/
theorem lt_kBar1_of_forall (hA : NonconvexAssumptions f x₀ P flow Lg LH σ ω) {m : ℕ}
    (h : ∀ l ≤ m, P.εg < ‖gradient f (runFirstOrder f P x₀ l)‖) :
    (m : ℝ) < kBar1 P Lg LH σ ω (f x₀ - flow) := by
  have hP := hA.valid
  obtain ⟨nS, nN, hm, hdec, -⟩ := firstOrder_invariant hA m h
  have hlt := firstOrderStep_lt hA (runFirstOrder_le hA m) (h m le_rfl)
  have hlow := hA.flow_le (firstOrderStep f P (runFirstOrder f P x₀ m))
  have hc := min_c123_pos hP hA.Lg_nonneg hA.LH_pos hA.σ_pos hA.ω_pos
  have hpow : 0 < P.εg ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hP.εg_pos _
  set a := min (min (c1 P LH σ) (c2 P Lg LH σ)) (c3 P LH ω) * P.εg ^ (3 / 2 : ℝ) with ha
  have ha0 : 0 < a := mul_pos hc hpow
  have haS : a ≤ min (c1 P LH σ) (c2 P Lg LH σ) * P.εg :=
    mul_le_mul (min_le_left _ _) (rpow_three_halves_le hP.εg_pos.le hP.εg_le_one) hpow.le
      (le_min (c1_pos hP hA.LH_pos hA.σ_pos).le (c2_pos hP hA.Lg_nonneg hA.LH_pos hA.σ_pos).le)
  have haN : a ≤ c3 P LH ω * P.εg ^ (3 / 2 : ℝ) :=
    mul_le_mul_of_nonneg_right (min_le_right _ _) hpow.le
  have hma : (m : ℝ) * a < f x₀ - flow := by
    have : (m : ℝ) = nS + nN := by rw [← hm]; push_cast; ring
    rw [this]
    have : (nS : ℝ) * a + nN * a ≤
        nS * (min (c1 P LH σ) (c2 P Lg LH σ) * P.εg) + nN * (c3 P LH ω * P.εg ^ (3 / 2 : ℝ)) := by
      gcongr
    linarith
  rw [kBar1_eq hP, lt_div_iff₀ ha0]
  exact hma

/-- **Theorem 3 of [liu2023newton]** (optimal iteration complexity of Algorithm 4). Under
`NewtonMR.NonconvexAssumptions f x₀ P flow Lg LH σ ω` (Assumptions 1–4 and $f \ge f_{low}$), the
first index $k$ with $\|\nabla f(x_k)\| \le \varepsilon_g$, $x_k$ = `runFirstOrder f P x₀ k`, exists
and satisfies $k \le \lceil\bar K_1\rceil$, where
$$\bar K_1 = \frac{(f(x_0) - f_{low})\,\varepsilon_g^{-3/2}}{\min\{c_1, c_2, c_3\}}$$
is `NewtonMR.kBar1 P Lg LH σ ω (f x₀ - flow)`; "after at most $K$ iterations" in the paper, rounded
up. The iterates stay in the sublevel set (`NewtonMR.runFirstOrder_le`).

As long as $\|\nabla f(x_k)\|, \|\nabla f(x_{k+1})\| > \varepsilon_g$, Lemmas 8 and 9 decrease $f$
by at least $\min\{c_1, c_2, c_3\}\varepsilon_g^{3/2}$ (using $\varepsilon_g \le 1$), and every step
decreases $f$ strictly (`NewtonMR.lt_kBar1_of_forall`). -/
theorem exists_norm_gradient_le (hA : NonconvexAssumptions f x₀ P flow Lg LH σ ω) :
    ∃ k ≤ ⌈kBar1 P Lg LH σ ω (f x₀ - flow)⌉₊,
      ‖gradient f (runFirstOrder f P x₀ k)‖ ≤ P.εg ∧
        ∀ l < k, P.εg < ‖gradient f (runFirstOrder f P x₀ l)‖ := by
  classical
  set N := ⌈kBar1 P Lg LH σ ω (f x₀ - flow)⌉₊
  have hN : ¬ ∀ l ≤ N, P.εg < ‖gradient f (runFirstOrder f P x₀ l)‖ := fun h =>
    absurd (Nat.le_ceil _) (not_le.2 (lt_kBar1_of_forall hA h))
  have hex : ∃ k, ‖gradient f (runFirstOrder f P x₀ k)‖ ≤ P.εg := by
    by_contra hne
    push Not at hne
    exact hN fun l _ => hne l
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex, fun l hl => not_le.1 (Nat.find_min hex hl)⟩
  by_contra hlt
  exact hN fun l hl => not_le.1 (Nat.find_min hex (by omega))

/-- **Theorem 4 of [liu2023newton]** (operation complexity of Algorithm 4), explicit form. Under
`NewtonMR.NonconvexAssumptions`, let $T \in \mathbb{N}$ bound the number of iterations
`stopIndex H g η + 1` of every solver call at a point $x$ with $f(x) \le f(x_0)$ and
$\|\nabla f(x)\| > \varepsilon_g$ (for instance $T$ of (19)–(20) under Assumption 5). Then the first
index $k$ with $\|\nabla f(x_k)\| \le \varepsilon_g$ satisfies $k \le \lceil\bar K_1\rceil$
(Theorem 3), and the iterations $l < k$ use at most $T\lceil\bar K_1\rceil$ Hessian-vector products
(`NewtonMR.firstOrderCost`). Moreover, if $T_S$ bounds the calls returning SOL and $T_N$ those
returning NPC, they use at most $T_S(\lfloor K_S\rfloor + 1) + T_N(\lfloor K_N\rfloor + 1)$, with
$$K_S = \frac{(f(x_0) - f_{low})\,\varepsilon_g^{-1}}{\min\{c_1, c_2\}}, \qquad
K_N = \frac{(f(x_0) - f_{low})\,\varepsilon_g^{-3/2}}{c_3},$$
the bound $T_S K_S + T_N K_N$ of the proof in the paper, up to rounding: the last SOL step before
$x_k$ need not decrease $f$ by $\min\{c_1, c_2\}\varepsilon_g$. -/
theorem cost_le_of_forall_stopIndex_le (hA : NonconvexAssumptions f x₀ P flow Lg LH σ ω) {T : ℕ}
    (hT : ∀ x, f x ≤ f x₀ → P.εg < ‖gradient f x‖ →
      stopIndex (Optimization.hessianOperator f x) (gradient f x) P.η + 1 ≤ T) :
    ∃ k ≤ ⌈kBar1 P Lg LH σ ω (f x₀ - flow)⌉₊,
      ‖gradient f (runFirstOrder f P x₀ k)‖ ≤ P.εg ∧
      (∀ l < k, P.εg < ‖gradient f (runFirstOrder f P x₀ l)‖) ∧
      ∑ l ∈ Finset.range k, firstOrderCost f P (runFirstOrder f P x₀ l) ≤
        T * ⌈kBar1 P Lg LH σ ω (f x₀ - flow)⌉₊ ∧
      ∀ TS TN : ℕ,
        (∀ x, f x ≤ f x₀ → P.εg < ‖gradient f x‖ →
          (subsolve (Optimization.hessianOperator f x) (gradient f x) P.η).1 = .sol →
          stopIndex (Optimization.hessianOperator f x) (gradient f x) P.η + 1 ≤ TS) →
        (∀ x, f x ≤ f x₀ → P.εg < ‖gradient f x‖ →
          (subsolve (Optimization.hessianOperator f x) (gradient f x) P.η).1 = .npc →
          stopIndex (Optimization.hessianOperator f x) (gradient f x) P.η + 1 ≤ TN) →
        ∑ l ∈ Finset.range k, firstOrderCost f P (runFirstOrder f P x₀ l) ≤
          TS * (⌊(f x₀ - flow) * P.εg⁻¹ / min (c1 P LH σ) (c2 P Lg LH σ)⌋₊ + 1) +
            TN * (⌊(f x₀ - flow) * P.εg ^ (-(3 / 2 : ℝ)) / c3 P LH ω⌋₊ + 1) := by
  have hP := hA.valid
  obtain ⟨k, hk, hgk, hbig⟩ := exists_norm_gradient_le hA
  refine ⟨k, hk, hgk, hbig, ?_, fun TS TN hS hN => ?_⟩
  · refine (Finset.sum_le_card_nsmul _ _ T fun l hl => ?_).trans ?_
    · exact hT _ (runFirstOrder_le hA l) (hbig l (Finset.mem_range.1 hl))
    · rw [Finset.card_range, smul_eq_mul, mul_comm]
      exact Nat.mul_le_mul_left _ hk
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · simp
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  obtain ⟨nS, nN, hm, hdec, hcost⟩ := firstOrder_invariant hA m fun l hl => hbig l (by omega)
  have hlt := firstOrderStep_lt hA (runFirstOrder_le hA m) (hbig m (by omega))
  have hlow := hA.flow_le (firstOrderStep f P (runFirstOrder f P x₀ m))
  have hc12 : 0 < min (c1 P LH σ) (c2 P Lg LH σ) :=
    lt_min (c1_pos hP hA.LH_pos hA.σ_pos) (c2_pos hP hA.Lg_nonneg hA.LH_pos hA.σ_pos)
  have hc3 := c3_pos hP hA.LH_pos hA.ω_pos
  have hpow : 0 < P.εg ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hP.εg_pos _
  have haS : 0 < min (c1 P LH σ) (c2 P Lg LH σ) * P.εg := mul_pos hc12 hP.εg_pos
  have haN : 0 < c3 P LH ω * P.εg ^ (3 / 2 : ℝ) := mul_pos hc3 hpow
  have hsum : (nS : ℝ) * (min (c1 P LH σ) (c2 P Lg LH σ) * P.εg) +
      nN * (c3 P LH ω * P.εg ^ (3 / 2 : ℝ)) ≤ f x₀ - flow := by linarith
  have hnS : nS ≤ ⌊(f x₀ - flow) * P.εg⁻¹ / min (c1 P LH σ) (c2 P Lg LH σ)⌋₊ := by
    refine Nat.le_floor ?_
    rw [show (f x₀ - flow) * P.εg⁻¹ / min (c1 P LH σ) (c2 P Lg LH σ) =
      (f x₀ - flow) / (min (c1 P LH σ) (c2 P Lg LH σ) * P.εg) by ring, le_div_iff₀ haS]
    have : (0 : ℝ) ≤ nN * (c3 P LH ω * P.εg ^ (3 / 2 : ℝ)) := by positivity
    linarith
  have hnN : nN ≤ ⌊(f x₀ - flow) * P.εg ^ (-(3 / 2 : ℝ)) / c3 P LH ω⌋₊ := by
    refine Nat.le_floor ?_
    rw [Real.rpow_neg hP.εg_pos.le, show (f x₀ - flow) * (P.εg ^ (3 / 2 : ℝ))⁻¹ / c3 P LH ω =
      (f x₀ - flow) / (c3 P LH ω * P.εg ^ (3 / 2 : ℝ)) by ring, le_div_iff₀ haN]
    have : (0 : ℝ) ≤ nS * (min (c1 P LH σ) (c2 P Lg LH σ) * P.εg) := by positivity
    linarith
  have h1 := hcost TS TN
    (fun l hl hD => hS _ (runFirstOrder_le hA l) (hbig l (by omega)) hD)
    (fun l hl hD => hN _ (runFirstOrder_le hA l) (hbig l (by omega)) hD)
  have h2 : firstOrderCost f P (runFirstOrder f P x₀ m) ≤ TS + TN := by
    have hxL := runFirstOrder_le hA m
    have hgm := hbig m (by omega)
    cases hD : (subsolve (Optimization.hessianOperator f (runFirstOrder f P x₀ m))
      (gradient f (runFirstOrder f P x₀ m)) P.η).1 with
    | sol => exact (hS _ hxL hgm hD).trans (Nat.le_add_right _ _)
    | npc => exact (hN _ hxL hgm hD).trans (Nat.le_add_left _ _)
  rw [Finset.sum_range_succ]
  calc _ ≤ TS * nS + TN * nN + (TS + TN) := Nat.add_le_add h1 h2
    _ ≤ _ := by nlinarith

end FirstOrder

/-! ### Algorithm 5: runs and costs -/

section SecondOrderRun

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {f : E → ℝ} {x₀ x y : E} {P : NonconvexParams} {flow Lg LH σ ω : ℝ}
  {ξ : ℕ → Metric.sphere (0 : E) 1} {k l : ℕ}

variable (f P) in
/-- **Algorithm 5 terminates at iteration $k$ at $x$**: $x_k = x$ for the seeds
$\xi = (\xi_k)$, $\|\nabla f(x)\| \le \varepsilon_g$, and the solver applied to
$(\nabla^2 f(x) + \frac{\varepsilon_H}{2}I, \xi_k, 0)$ returns SOL
(`NewtonMR.secondOrderDirection f P x ξ_k = none`). Then $x_{k+1}$ is `none`
(`NewtonMR.TerminatesAt.runSecondOrder_succ`) and $x$ is the output of the method. -/
def TerminatesAt (x₀ : E) (ξ : ℕ → Metric.sphere (0 : E) 1) (k : ℕ) (x : E) : Prop :=
  runSecondOrder f P x₀ ξ k = some x ∧ ‖gradient f x‖ ≤ P.εg ∧
    secondOrderDirection f P x (ξ k) = none

/-- Termination at iteration $k$ at $x$, unfolded. -/
theorem terminatesAt_iff : TerminatesAt f P x₀ ξ k x ↔
    runSecondOrder f P x₀ ξ k = some x ∧ ‖gradient f x‖ ≤ P.εg ∧
      secondOrderDirection f P x (ξ k) = none := Iff.rfl

/-- The iterate after $x_k$ of Algorithm 5, in terms of the case taken at $x_k$. -/
theorem runSecondOrder_succ_eq_some_iff : runSecondOrder f P x₀ ξ (k + 1) = some x ↔
    ∃ y, runSecondOrder f P x₀ ξ k = some y ∧
      ((P.εg < ‖gradient f y‖ ∧ x = firstOrderStep f P y) ∨
        (‖gradient f y‖ ≤ P.εg ∧ ∃ d, secondOrderDirection f P y (ξ k) = some d ∧
          x = secondOrderStep f P y d)) := by
  cases hy : runSecondOrder f P x₀ ξ k with
  | none => simp [runSecondOrder_succ_of_eq_none hy]
  | some y =>
    rw [runSecondOrder_succ_of_eq_some hy]
    simp only [Option.some.injEq, exists_eq_left']
    split_ifs with hg
    · simp [hg, eq_comm]
    · simp only [Option.map_eq_some_iff, hg, false_and, false_or, not_lt.1 hg, true_and]
      exact exists_congr fun d => and_congr_right fun _ => eq_comm

/-- After termination at iteration $k$, $x_{k+1}$ is `none`. -/
theorem TerminatesAt.runSecondOrder_succ (h : TerminatesAt f P x₀ ξ k x) :
    runSecondOrder f P x₀ ξ (k + 1) = none := by
  rw [runSecondOrder_succ_of_eq_some h.1, ite_eq_right (not_lt.2 h.2.1), h.2.2, Option.map_none]

/-- Once undefined, the iterates of Algorithm 5 stay undefined. -/
theorem runSecondOrder_eq_none_of_le (h : runSecondOrder f P x₀ ξ k = none) (hkl : k ≤ l) :
    runSecondOrder f P x₀ ξ l = none := by
  induction l, hkl using Nat.le_induction with
  | base => exact h
  | succ l _ ih => exact runSecondOrder_succ_of_eq_none ih

/-- Algorithm 5 terminates at most once: if it terminates at iteration $k$, it does not terminate
at any earlier iteration. -/
theorem TerminatesAt.not_terminatesAt_of_lt (h : TerminatesAt f P x₀ ξ k x) (hl : l < k) (y : E) :
    ¬ TerminatesAt f P x₀ ξ l y := fun hy => by
  have := runSecondOrder_eq_none_of_le hy.runSecondOrder_succ hl
  rw [h.1] at this
  exact Option.some_ne_none _ this

/-- If $x_k = x$ and the method does not terminate at iteration $k$, then either
$\|\nabla f(x)\| > \varepsilon_g$ and $x_{k+1}$ is the first-order step, or
$\|\nabla f(x)\| \le \varepsilon_g$, the second-order direction $d$ exists and $x_{k+1}$ is the
step along $d$. -/
theorem runSecondOrder_succ_of_not_terminatesAt (hx : runSecondOrder f P x₀ ξ k = some x)
    (hn : ¬ TerminatesAt f P x₀ ξ k x) :
    (P.εg < ‖gradient f x‖ ∧ runSecondOrder f P x₀ ξ (k + 1) = some (firstOrderStep f P x)) ∨
      (‖gradient f x‖ ≤ P.εg ∧ ∃ d, secondOrderDirection f P x (ξ k) = some d ∧
        runSecondOrder f P x₀ ξ (k + 1) = some (secondOrderStep f P x d)) := by
  rw [runSecondOrder_succ_of_eq_some hx]
  rcases lt_or_ge P.εg ‖gradient f x‖ with hg | hg
  · exact Or.inl ⟨hg, ite_eq_left hg⟩
  · refine Or.inr ⟨hg, ?_⟩
    cases hd : secondOrderDirection f P x (ξ k) with
    | none => exact absurd ⟨hx, hg, hd⟩ hn
    | some d => exact ⟨d, rfl, by rw [ite_eq_right (not_lt.2 hg), Option.map_some]⟩

/-- The iterate $x_k$ of Algorithm 5 depends only on the seeds $\xi_0, \dots, \xi_{k-1}$. -/
theorem runSecondOrder_congr {ξ' : ℕ → Metric.sphere (0 : E) 1} (h : ∀ i < k, ξ i = ξ' i) :
    runSecondOrder f P x₀ ξ k = runSecondOrder f P x₀ ξ' k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [runSecondOrder]
    rw [ih fun i hi => h i (by omega), h k (by omega)]

/-- **The iterates of Algorithm 5 stay in the sublevel set**: under
`NewtonMR.NonconvexAssumptions`, every defined iterate $x_k$ has $f(x_k) \le f(x_0)$. -/
theorem runSecondOrder_le (hA : NonconvexAssumptions f x₀ P flow Lg LH σ ω)
    (hk : runSecondOrder f P x₀ ξ k = some x) : f x ≤ f x₀ := by
  induction k generalizing x with
  | zero => obtain rfl := Option.some_injective _ hk; exact le_rfl
  | succ k ih =>
    obtain ⟨y, hy, ⟨hg, rfl⟩ | ⟨-, d, hd, rfl⟩⟩ := runSecondOrder_succ_eq_some_iff.1 hk
    · exact (firstOrderStep_lt hA (ih hy) hg).le.trans (ih hy)
    · have := decrease_secondOrder hA.valid hA.contDiff hA.lipschitz hA.LH_pos hA.flow_le hd
      have : 0 ≤ c4 P LH * P.εH ^ 3 :=
        mul_nonneg (c4_pos hA.valid hA.LH_pos).le (pow_pos hA.valid.εH_pos 3).le
      linarith [ih hy]

variable (f P) in
/-- The number of Hessian-vector products of an iteration of Algorithm 5 of [liu2023newton] at
$x$ with $\|\nabla f(x)\| \le \varepsilon_g$ and seed $\tilde g$: the number `stopIndex H̃ g̃ 0 + 1`
of iterations of the solver call `NewtonMR.subsolve H̃ g̃ 0`,
$\tilde H = \nabla^2 f(x) + \frac{\varepsilon_H}{2}I$. -/
noncomputable def secondOrderCost (x g' : E) : ℕ :=
  stopIndex (Optimization.hessianOperator f x + (P.εH / 2) • (1 : E →L[ℝ] E)) g' 0 + 1

variable (f P) in
/-- The **number of Hessian-vector products of an iteration** of Algorithm 5 of [liu2023newton]
at $x$ with seed $\tilde g$: `NewtonMR.firstOrderCost f P x` (the solver call on
$(\nabla^2 f(x), \nabla f(x), \theta\sqrt{\varepsilon_g})$) if $\|\nabla f(x)\| > \varepsilon_g$,
and `NewtonMR.secondOrderCost f P x g̃` (the call on
$(\nabla^2 f(x) + \frac{\varepsilon_H}{2}I, \tilde g, 0)$) otherwise. Each iteration of
Algorithm 1 costs one Hessian-vector product, so a call stopping at index `stopIndex` costs
`stopIndex + 1`. For Algorithm 4 only the first case occurs. -/
noncomputable def iterationCost (x g' : E) : ℕ :=
  if P.εg < ‖gradient f x‖ then firstOrderCost f P x else secondOrderCost f P x g'

variable (f P) in
/-- The **cost of the first $k$ iterations** of Algorithm 5 of [liu2023newton] with seeds $\xi$:
the sum of `NewtonMR.iterationCost` over the defined iterates $x_l$, $l < k$, with seeds $\xi_l$. -/
noncomputable def runCost (x₀ : E) (ξ : ℕ → Metric.sphere (0 : E) 1) (k : ℕ) : ℕ :=
  ∑ l ∈ Finset.range k, (runSecondOrder f P x₀ ξ l).elim 0 fun x => iterationCost f P x (ξ l)

/-- The cost of a second-order iteration, unfolded. -/
theorem secondOrderCost_def {g' : E} : secondOrderCost f P x g' =
    stopIndex (Optimization.hessianOperator f x + (P.εH / 2) • (1 : E →L[ℝ] E)) g' 0 + 1 := rfl

/-- The cost of an iteration with $\|\nabla f(x)\| > \varepsilon_g$. -/
theorem iterationCost_of_lt {g' : E} (hg : P.εg < ‖gradient f x‖) :
    iterationCost f P x g' = firstOrderCost f P x := ite_eq_left hg

/-- The cost of an iteration with $\|\nabla f(x)\| \le \varepsilon_g$. -/
theorem iterationCost_of_le {g' : E} (hg : ‖gradient f x‖ ≤ P.εg) :
    iterationCost f P x g' = secondOrderCost f P x g' := ite_eq_right (not_lt.2 hg)

/-- No iterations cost nothing. -/
@[simp] theorem runCost_zero : runCost f P x₀ ξ 0 = 0 := by simp [runCost]

/-- If $x_k = x$, the first $k + 1$ iterations cost the first $k$ plus iteration $k$. -/
theorem runCost_succ_of_eq_some (h : runSecondOrder f P x₀ ξ k = some x) :
    runCost f P x₀ ξ (k + 1) = runCost f P x₀ ξ k + iterationCost f P x (ξ k) := by
  simp [runCost, Finset.sum_range_succ, h]

/-- $\tilde H = \nabla^2 f(x) + \frac{\varepsilon_H}{2}I$ is symmetric when $f$ is $C^2$ at $x$. -/
theorem isSymmetric_hessianOperator_add (hf : ContDiffAt ℝ 2 f x) (c : ℝ) :
    ((Optimization.hessianOperator f x + c • (1 : E →L[ℝ] E) : E →L[ℝ] E) :
      E →ₗ[ℝ] E).IsSymmetric := fun u v => by
  have := Optimization.hessianOperator_isSymmetric hf u v
  simp only [ContinuousLinearMap.coe_coe] at this ⊢
  simp [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, this]

/-- A first-order iteration costs at most $\dim E + 1$ Hessian-vector products. -/
theorem firstOrderCost_le_finrank (hf : ContDiffAt ℝ 2 f x) (hP : P.Valid) :
    firstOrderCost f P x ≤ Module.finrank ℝ E + 1 := by
  have := (stopIndex_le_grade (g := gradient f x)
    (Optimization.hessianOperator_isSymmetric hf) hP.η_pos.le).1
  have := grade_le_finrank (A := (Optimization.hessianOperator f x : E →ₗ[ℝ] E))
    (v := gradient f x)
  rw [firstOrderCost_def]
  omega

/-- A second-order iteration costs at most $\dim E + 1$ Hessian-vector products. -/
theorem secondOrderCost_le_finrank (hf : ContDiffAt ℝ 2 f x) {g' : E} :
    secondOrderCost f P x g' ≤ Module.finrank ℝ E + 1 := by
  have := (stopIndex_le_grade (g := g') (isSymmetric_hessianOperator_add hf (P.εH / 2))
    le_rfl).1
  have := grade_le_finrank
    (A := ((Optimization.hessianOperator f x + (P.εH / 2) • (1 : E →L[ℝ] E) : E →L[ℝ] E) :
      E →ₗ[ℝ] E)) (v := g')
  rw [secondOrderCost_def]
  omega

end SecondOrderRun

/-! ### Algorithm 5: Theorem 5, deterministic part -/

section SecondOrder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {f : E → ℝ} {x₀ x : E} {P : NonconvexParams} {flow Lg LH σ ω : ℝ}
  {ξ : ℕ → Metric.sphere (0 : E) 1}

/-- The invariant of the proofs of Theorems 5 and 6 of [liu2023newton]. Under
`NewtonMR.NonconvexAssumptions`, let Algorithm 5 with seeds $\xi$ not terminate before iteration
$m$. Then $x_m$ is defined, $f(x_m) \le f(x_0)$, and the iterations $l < m$ split into
$n_1$ first-order iterations followed by a large gradient ($\mathcal{K}_1$), $n_2$ second-order
iterations ($\mathcal{K}_2$) and $n_3$ first-order iterations followed by a small gradient
($\mathcal{K}_3$), with $m = n_1 + n_2 + n_3$, $n_3 \le n_2 + 1$ ($n_3 \le n_2$ if
$\|\nabla f(x_m)\| > \varepsilon_g$),
$$n_1\min\{c_1, c_2, c_3\}\varepsilon_g^{3/2} + n_2 c_4\varepsilon_H^3 \le f(x_0) - f(x_m),$$
strictly if $n_3 \ge 1$, and the first $m$ iterations cost at most $T(n_1 + n_3) + T_2 n_2$
Hessian-vector products when the first-order iterations among them cost at most $T$ and the
second-order ones at most $T_2$. -/
theorem secondOrder_invariant (hA : NonconvexAssumptions f x₀ P flow Lg LH σ ω)
    (ξ : ℕ → Metric.sphere (0 : E) 1) :
    ∀ m : ℕ, (∀ l < m, ∀ y, ¬ TerminatesAt f P x₀ ξ l y) →
      ∃ x, ∃ n₁ n₂ n₃ : ℕ, runSecondOrder f P x₀ ξ m = some x ∧ f x ≤ f x₀ ∧
        m = n₁ + n₂ + n₃ ∧ n₃ ≤ n₂ + 1 ∧ (P.εg < ‖gradient f x‖ → n₃ ≤ n₂) ∧
        (n₁ : ℝ) * (min (min (c1 P LH σ) (c2 P Lg LH σ)) (c3 P LH ω) * P.εg ^ (3 / 2 : ℝ)) +
            n₂ * (c4 P LH * P.εH ^ 3) ≤ f x₀ - f x ∧
        (0 < n₃ → (n₁ : ℝ) * (min (min (c1 P LH σ) (c2 P Lg LH σ)) (c3 P LH ω) *
            P.εg ^ (3 / 2 : ℝ)) + n₂ * (c4 P LH * P.εH ^ 3) < f x₀ - f x) ∧
        ∀ T T₂ : ℕ,
          (∀ l < m, ∀ y, runSecondOrder f P x₀ ξ l = some y → P.εg < ‖gradient f y‖ →
            firstOrderCost f P y ≤ T) →
          (∀ l < m, ∀ y, runSecondOrder f P x₀ ξ l = some y → ‖gradient f y‖ ≤ P.εg →
            secondOrderCost f P y (ξ l) ≤ T₂) →
          runCost f P x₀ ξ m ≤ T * (n₁ + n₃) + T₂ * n₂ := by
  have hP := hA.valid
  set a₁ := min (min (c1 P LH σ) (c2 P Lg LH σ)) (c3 P LH ω) * P.εg ^ (3 / 2 : ℝ)
  set a₂ := c4 P LH * P.εH ^ 3
  intro m
  induction m with
  | zero =>
    intro _
    exact ⟨x₀, 0, 0, 0, rfl, le_rfl, rfl, by omega, fun _ => le_rfl, by simp,
      fun h => absurd h (lt_irrefl 0), fun _ _ _ _ => by simp⟩
  | succ m ih =>
    intro hnt
    obtain ⟨x, n₁, n₂, n₃, hx, hxL, hm, h31, h3, hdec, hstr, hcost⟩ :=
      ih fun l hl => hnt l (by omega)
    have hcost' : ∀ T T₂ : ℕ,
        (∀ l < m + 1, ∀ y, runSecondOrder f P x₀ ξ l = some y → P.εg < ‖gradient f y‖ →
          firstOrderCost f P y ≤ T) →
        (∀ l < m + 1, ∀ y, runSecondOrder f P x₀ ξ l = some y → ‖gradient f y‖ ≤ P.εg →
          secondOrderCost f P y (ξ l) ≤ T₂) →
        runCost f P x₀ ξ m ≤ T * (n₁ + n₃) + T₂ * n₂ := fun T T₂ h1 h2 =>
      hcost T T₂ (fun l hl => h1 l (by omega)) (fun l hl => h2 l (by omega))
    rcases runSecondOrder_succ_of_not_terminatesAt hx (hnt m (by omega) x) with
      ⟨hg, hx1⟩ | ⟨hg, d, hd, hx1⟩
    · -- a first-order iteration
      have hlt := firstOrderStep_lt hA hxL hg
      have hn3 := h3 hg
      rcases lt_or_ge P.εg ‖gradient f (firstOrderStep f P x)‖ with hg' | hg'
      · -- 𝒦₁
        have hd1 := decrease_firstOrder hA hxL hg hg'
        refine ⟨_, n₁ + 1, n₂, n₃, hx1, hlt.le.trans hxL, by omega, by omega, fun _ => hn3,
          by push_cast; linarith, fun h => by push_cast; linarith [hstr h],
          fun T T₂ h1 h2 => ?_⟩
        rw [runCost_succ_of_eq_some hx, iterationCost_of_lt hg]
        have := hcost' T T₂ h1 h2
        have := h1 m (by omega) x hx hg
        nlinarith
      · -- 𝒦₃
        refine ⟨_, n₁, n₂, n₃ + 1, hx1, hlt.le.trans hxL, by omega, by omega,
          fun h => absurd hg' (not_le.2 h), by linarith, fun _ => by linarith,
          fun T T₂ h1 h2 => ?_⟩
        rw [runCost_succ_of_eq_some hx, iterationCost_of_lt hg]
        have := hcost' T T₂ h1 h2
        have := h1 m (by omega) x hx hg
        nlinarith
    · -- a second-order iteration (𝒦₂)
      have hd2 := decrease_secondOrder hP hA.contDiff hA.lipschitz hA.LH_pos hA.flow_le hd
      have ha₂ : 0 ≤ a₂ := mul_nonneg (c4_pos hP hA.LH_pos).le (pow_pos hP.εH_pos 3).le
      refine ⟨_, n₁, n₂ + 1, n₃, hx1, by linarith, by omega, by omega, fun _ => by omega,
        by push_cast; linarith, fun h => by push_cast; linarith [hstr h],
        fun T T₂ h1 h2 => ?_⟩
      rw [runCost_succ_of_eq_some hx, iterationCost_of_le hg]
      have := hcost' T T₂ h1 h2
      have := h2 m (by omega) x hx hg
      nlinarith

/-- The counting step of the proof of Theorem 5 of [liu2023newton]: if
$n_1\min\{c_1, c_2, c_3\}\varepsilon_g^{3/2} + n_2c_4\varepsilon_H^3 \le f(x_0) - f(x)$ for a point
$x$ with $f(x) \le f(x_0)$, strictly if $n_3 \ge 1$, and $n_3 \le n_2 + 1$, then
$n_1 + n_2 + n_3 < \bar K_2$. Both $\mathcal{K}_1$ and $\mathcal{K}_2$ steps decrease $f$ by at
least $a = \min\{c_1, \dots, c_4\}\min\{\varepsilon_g^{3/2}, \varepsilon_H^3\}$, so
$n_1 + n_2 \le \Delta/a$ and $n_1 + n_2 + n_3 \le 2\Delta/a + 1$. -/
theorem lt_kBar2_of_counts (hA : NonconvexAssumptions f x₀ P flow Lg LH σ ω) {n₁ n₂ n₃ : ℕ}
    {x : E} (h31 : n₃ ≤ n₂ + 1)
    (hdec : (n₁ : ℝ) * (min (min (c1 P LH σ) (c2 P Lg LH σ)) (c3 P LH ω) * P.εg ^ (3 / 2 : ℝ)) +
      n₂ * (c4 P LH * P.εH ^ 3) ≤ f x₀ - f x)
    (hstr : 0 < n₃ → (n₁ : ℝ) * (min (min (c1 P LH σ) (c2 P Lg LH σ)) (c3 P LH ω) *
      P.εg ^ (3 / 2 : ℝ)) + n₂ * (c4 P LH * P.εH ^ 3) < f x₀ - f x) :
    n₁ + n₂ + n₃ < kBar2 P Lg LH σ ω (f x₀ - flow) := by
  have hP := hA.valid
  have hlow := hA.flow_le x
  set c := min (min (c1 P LH σ) (c2 P Lg LH σ)) (c3 P LH ω)
  have hc := min_c123_pos hP hA.Lg_nonneg hA.LH_pos hA.σ_pos hA.ω_pos
  have hc4 := c4_pos hP hA.LH_pos
  have hpg : 0 < P.εg ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hP.εg_pos _
  have hpH : 0 < P.εH ^ 3 := pow_pos hP.εH_pos 3
  set a := min c (c4 P LH) * min (P.εg ^ (3 / 2 : ℝ)) (P.εH ^ 3) with ha
  have ha0 : 0 < a := mul_pos (lt_min hc hc4) (lt_min hpg hpH)
  have ha1 : a ≤ c * P.εg ^ (3 / 2 : ℝ) :=
    mul_le_mul (min_le_left _ _) (min_le_left _ _) (le_min hpg.le hpH.le) hc.le
  have ha2 : a ≤ c4 P LH * P.εH ^ 3 :=
    mul_le_mul (min_le_right _ _) (min_le_right _ _) (le_min hpg.le hpH.le) hc4.le
  have hS : ((n₁ + n₂ : ℕ) : ℝ) * a ≤
      (n₁ : ℝ) * (c * P.εg ^ (3 / 2 : ℝ)) + n₂ * (c4 P LH * P.εH ^ 3) := by
    push_cast; rw [add_mul]; gcongr
  rw [kBar2_eq hP, Nat.lt_ceil]
  set r := (f x₀ - flow) / a
  have hr : ((n₁ + n₂ : ℕ) : ℝ) ≤ r := by rw [le_div_iff₀ ha0]; linarith
  rcases Nat.eq_zero_or_pos n₃ with h0 | h0
  · subst h0
    have : 0 ≤ r := (Nat.cast_nonneg _).trans hr
    have : 2 * (f x₀ - flow) / a = 2 * r := by rw [mul_div_assoc]
    push_cast at hr ⊢
    linarith
  · have hr' : ((n₁ + n₂ : ℕ) : ℝ) < r := by rw [lt_div_iff₀ ha0]; linarith [hstr h0]
    have : 2 * (f x₀ - flow) / a = 2 * r := by rw [mul_div_assoc]
    have h3 : (n₃ : ℝ) ≤ n₂ + 1 := by exact_mod_cast h31
    push_cast at hr' ⊢
    have : (0 : ℝ) ≤ n₁ := Nat.cast_nonneg _
    linarith

/-- **Algorithm 5 terminates within $\bar K_2$ iterations, deterministic form.** Under
`NewtonMR.NonconvexAssumptions`, let $Q$ be a property of points, $T$ bound the cost
`NewtonMR.firstOrderCost` at the points $x$ with $f(x) \le f(x_0)$ and $\|\nabla f(x)\| >
\varepsilon_g$, and let the seeds $\xi$ be such that at every iteration $k < \bar K_2$ with
$\|\nabla f(x_k)\| \le \varepsilon_g$: if the method terminates then $Q(x_k)$, and otherwise the
second-order iteration costs at most $T_2$. Then the method terminates at some iteration
$k < \bar K_2$ at a point $x$ with $Q(x)$, and the iterations before $k$ use at most
$$T(\lfloor K_1\rfloor + \lfloor K_2\rfloor + 1) + T_2\lfloor K_2\rfloor$$
Hessian-vector products, $K_1 = \bar K_1 = \Delta\varepsilon_g^{-3/2}/\min\{c_1, c_2, c_3\}$ and
$K_2 = \Delta\varepsilon_H^{-3}/c_4$, $\Delta = f(x_0) - f_{low}$. The cost of the terminating
iteration is not counted. The proof partitions the iterations into $\mathcal{K}_1$,
$\mathcal{K}_2$, $\mathcal{K}_3$ as in the proof of Theorem 5 of [liu2023newton]
(`NewtonMR.secondOrder_invariant`). -/
theorem exists_terminatesAt_cost_le (hA : NonconvexAssumptions f x₀ P flow Lg LH σ ω)
    (ξ : ℕ → Metric.sphere (0 : E) 1) (Q : E → Prop) {T T₂ : ℕ}
    (hT : ∀ x, f x ≤ f x₀ → P.εg < ‖gradient f x‖ → firstOrderCost f P x ≤ T)
    (h : ∀ k < kBar2 P Lg LH σ ω (f x₀ - flow), ∀ x, runSecondOrder f P x₀ ξ k = some x →
      ‖gradient f x‖ ≤ P.εg →
        (secondOrderDirection f P x (ξ k) = none → Q x) ∧
        (secondOrderDirection f P x (ξ k) ≠ none → secondOrderCost f P x (ξ k) ≤ T₂)) :
    ∃ k < kBar2 P Lg LH σ ω (f x₀ - flow), ∃ x, TerminatesAt f P x₀ ξ k x ∧ Q x ∧
      runCost f P x₀ ξ k ≤
        T * (⌊kBar1 P Lg LH σ ω (f x₀ - flow)⌋₊ +
          ⌊(f x₀ - flow) * P.εH ^ (-3 : ℝ) / c4 P LH⌋₊ + 1) +
        T₂ * ⌊(f x₀ - flow) * P.εH ^ (-3 : ℝ) / c4 P LH⌋₊ := by
  have hP := hA.valid
  set K := kBar2 P Lg LH σ ω (f x₀ - flow)
  have hex : ∃ k < K, ∃ x, TerminatesAt f P x₀ ξ k x := by
    by_contra hne
    push Not at hne
    obtain ⟨x, n₁, n₂, n₃, -, -, hm, h31, -, hdec, hstr, -⟩ :=
      secondOrder_invariant hA ξ K fun l hl y => hne l hl y
    have := lt_kBar2_of_counts hA h31 hdec hstr
    omega
  obtain ⟨k, hk, x, ht⟩ := hex
  obtain ⟨x', n₁, n₂, n₃, hx', -, hm, h31, -, hdec, -, hcost⟩ :=
    secondOrder_invariant hA ξ k fun l hl y => ht.not_terminatesAt_of_lt hl y
  obtain rfl : x = x' := Option.some_injective _ (ht.1.symm.trans hx')
  refine ⟨k, hk, x, ht, (h k hk x ht.1 ht.2.1).1 ht.2.2, ?_⟩
  have hc := hcost T T₂ (fun l _ y hy hg => hT y (runSecondOrder_le hA hy) hg)
    fun l hl y hy hg => (h l (hl.trans hk) y hy hg).2 fun hn =>
      ht.not_terminatesAt_of_lt hl y ⟨hy, hg, hn⟩
  have hlow := hA.flow_le x
  have hc123 := min_c123_pos hP hA.Lg_nonneg hA.LH_pos hA.σ_pos hA.ω_pos
  have hc4 := c4_pos hP hA.LH_pos
  have hpg : 0 < P.εg ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hP.εg_pos _
  have hpH : 0 < P.εH ^ 3 := pow_pos hP.εH_pos 3
  have hn₁ : n₁ ≤ ⌊kBar1 P Lg LH σ ω (f x₀ - flow)⌋₊ := by
    refine Nat.le_floor ?_
    rw [kBar1_eq hP, le_div_iff₀ (mul_pos hc123 hpg)]
    have : (0 : ℝ) ≤ n₂ * (c4 P LH * P.εH ^ 3) := by positivity
    linarith
  have hn₂ : n₂ ≤ ⌊(f x₀ - flow) * P.εH ^ (-3 : ℝ) / c4 P LH⌋₊ := by
    refine Nat.le_floor ?_
    rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hP.εH_pos.le,
      Real.rpow_natCast, show (f x₀ - flow) * (P.εH ^ 3)⁻¹ / c4 P LH =
        (f x₀ - flow) / (c4 P LH * P.εH ^ 3) by ring, le_div_iff₀ (mul_pos hc4 hpH)]
    have : (0 : ℝ) ≤ n₁ * (min (min (c1 P LH σ) (c2 P Lg LH σ)) (c3 P LH ω) *
      P.εg ^ (3 / 2 : ℝ)) := by positivity
    linarith
  calc runCost f P x₀ ξ k ≤ T * (n₁ + n₃) + T₂ * n₂ := hc
    _ ≤ _ := Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) (Nat.mul_le_mul_left _ hn₂)

/-- **Theorem 5 of [liu2023newton], deterministic core.** Under `NewtonMR.NonconvexAssumptions`,
let the seeds $\xi$ be such that at every iteration $k < \bar K_2$ at which Algorithm 5 terminates,
at $x$ say, $\lambda_{\min}(\nabla^2 f(x)) \ge -\varepsilon_H$. Then the method terminates at some
iteration $k < \bar K_2$ (so after at most $\bar K_2$ iterations, the terminating one included) at
an $(\varepsilon_g, \varepsilon_H)$-approximate second-order point
(`Optimization.IsApproxSecondOrder f x P.εg P.εH`), where
$\bar K_2$ = `NewtonMR.kBar2 P Lg LH σ ω (f x₀ - flow)`.

The proof uses the sets $\mathcal{K}_1, \mathcal{K}_2, \mathcal{K}_3$ of the paper with one shared
decrease budget for $\mathcal{K}_1 \cup \mathcal{K}_2$ and $|\mathcal{K}_3| \le |\mathcal{K}_2| + 1$
(`NewtonMR.lt_kBar2_of_counts`); the paper's last display budgets $\mathcal{K}_1$ and
$\mathcal{K}_2$ separately, which would need the factor $3$ in $\bar K_2$. -/
theorem exists_isApproxSecondOrder_of_forall_good
    (hA : NonconvexAssumptions f x₀ P flow Lg LH σ ω) (ξ : ℕ → Metric.sphere (0 : E) 1)
    (h : ∀ k < kBar2 P Lg LH σ ω (f x₀ - flow), ∀ x, TerminatesAt f P x₀ ξ k x →
      -P.εH ≤ minCurvature (iteratedFDeriv ℝ 2 f x)) :
    ∃ k < kBar2 P Lg LH σ ω (f x₀ - flow), ∃ x, TerminatesAt f P x₀ ξ k x ∧
      Optimization.IsApproxSecondOrder f x P.εg P.εH := by
  obtain ⟨k, hk, x, ht, hQ, -⟩ := exists_terminatesAt_cost_le hA ξ
    (fun x => Optimization.IsApproxSecondOrder f x P.εg P.εH)
    (T := Module.finrank ℝ E + 1) (T₂ := Module.finrank ℝ E + 1)
    (fun x _ _ => firstOrderCost_le_finrank hA.contDiff.contDiffAt hA.valid)
    fun k hk x hx hg => ⟨fun hn => ⟨by rw [← Optimization.norm_gradient_eq]; exact hg,
      h k hk x ⟨hx, hg, hn⟩⟩, fun _ => secondOrderCost_le_finrank hA.contDiff.contDiffAt⟩
  exact ⟨k, hk, x, ht, hQ⟩

end SecondOrder

/-! ### Random seeds -/

section Relevant

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- If $u$ lies in the eigenspace $\mathcal{E}_\mu(A)$ and $\langle u, b\rangle \ne 0$, then $\mu$
is a $b$-relevant eigenvalue: $\langle u, P_\mu b\rangle = \langle P_\mu u, b\rangle =
\langle u, b\rangle \ne 0$. -/
theorem _root_.Krylov.mem_relevantEigenvalues_of_inner_ne_zero {A : E →ₗ[ℝ] E} {μ : ℝ} {u b : E}
    (hu : u ∈ Module.End.eigenspace A μ) (h : ⟪u, b⟫ ≠ 0) : μ ∈ relevantEigenvalues A b := by
  refine mem_relevantEigenvalues.2 fun h0 => h ?_
  rw [← Submodule.starProjection_eq_self_iff.2 hu,
    Submodule.inner_starProjection_left_eq_right, h0, inner_zero_right]

variable [MeasurableSpace E] [BorelSpace E]

open MeasureTheory.Measure in
/-- **All eigenvalues are relevant for a random vector.** For an operator $A$ on a
finite-dimensional real inner product space, for `uniformSphere E`-almost every unit vector $b$,
every eigenvalue of $A$ is $b$-relevant: $\Psi(A, b) = \Theta(A)$, the set of all eigenvalues.
For each of the finitely many eigenvalues $\mu$ pick an eigenvector $u_\mu \ne 0$; if $\mu$ is not
$b$-relevant, then $\langle u_\mu, b\rangle = 0$, a null set
(`MeasureTheory.Measure.uniformSphere_inner_eq_zero`). This is the claim before Theorem 5 of
[liu2023newton] that $\Psi(\tilde H, \tilde g) = \Theta(\tilde H)$ with probability one; no symmetry
is needed. -/
theorem _root_.Krylov.ae_relevantEigenvalues_eq (A : E →ₗ[ℝ] E) :
    ∀ᵐ b : Metric.sphere (0 : E) 1 ∂(uniformSphere E),
      (relevantEigenvalues A (b : E) : Set ℝ) = {μ | Module.End.HasEigenvalue A μ} := by
  classical
  choose u hu using fun μ : {μ : ℝ // Module.End.HasEigenvalue A μ} => μ.2.exists_hasEigenvector
  have : Countable {μ : ℝ // Module.End.HasEigenvalue A μ} :=
    (Module.End.finite_hasEigenvalue A).countable.to_subtype
  have hnull : uniformSphere E (⋃ μ : {μ : ℝ // Module.End.HasEigenvalue A μ},
      {b : Metric.sphere (0 : E) 1 | ⟪u μ, (b : E)⟫ = 0}) = 0 :=
    measure_iUnion_null fun μ => uniformSphere_inner_eq_zero (hu μ).2
  refine measure_mono_null (fun b hb => ?_) hnull
  simp only [mem_iUnion, mem_ofPred_eq]
  by_contra hne
  push Not at hne
  refine hb (Set.Subset.antisymm (fun μ hμ => hasEigenvalue_of_mem_relevantEigenvalues hμ)
    fun μ hμ => ?_)
  exact mem_relevantEigenvalues_of_inner_ne_zero (hu ⟨μ, hμ⟩).1 (hne ⟨μ, hμ⟩)

end Relevant

section Probability

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {f : E → ℝ} {x₀ x : E} {P : NonconvexParams} {flow Lg LH σ ω : ℝ}
  {ξ : ℕ → Metric.sphere (0 : E) 1} {k : ℕ}

/-- A symmetric operator on a nonzero finite-dimensional space has a unit eigenvector for
$\lambda_{\min}(A) = \inf_{y \ne 0} R_A(y)$. -/
theorem exists_unit_eigenvector_iInf [Nontrivial E] {A : E →L[ℝ] E}
    (hA : (A : E →ₗ[ℝ] E).IsSymmetric) :
    ∃ u : E, ‖u‖ = 1 ∧ A u = (⨅ y : {y : E // y ≠ 0}, A.rayleighQuotient y) • u := by
  have h := hA.hasEigenvalue_iInf_of_finiteDimensional
  obtain ⟨v, hv⟩ := h.exists_hasEigenvector
  have hv0 : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv.2
  refine ⟨‖v‖⁻¹ • v, by simp [norm_smul, hv0], ?_⟩
  have hAv := Module.End.mem_eigenspace_iff.1 hv.1
  rw [map_smul]
  change ‖v‖⁻¹ • (A : E →ₗ[ℝ] E) v = _
  rw [hAv, smul_comm]
  rfl

/-- If $\lambda_{\min}(\nabla^2 f(x)) > -\varepsilon_H/2$, then $\nabla^2 f(x) +
\frac{\varepsilon_H}{2}I$ is positive definite, the solver never returns NPC, and Algorithm 5
terminates at $x$ whatever the seed. -/
theorem secondOrderDirection_eq_none_of_lt (hf : ContDiffAt ℝ 2 f x)
    (h : -(P.εH / 2) < minCurvature (iteratedFDeriv ℝ 2 f x)) (g' : E) :
    secondOrderDirection f P x g' = none := by
  rw [Optimization.minCurvature_iteratedFDeriv_two_eq_iInf_rayleigh hf] at h
  cases hd : secondOrderDirection f P x g' with
  | none => rfl
  | some d =>
    obtain ⟨hd1, -, hHd, -⟩ := secondOrderDirection_spec hd
    have := (Optimization.hessianOperator f x).iInf_rayleigh_mul_norm_sq_le d
    rw [hd1] at this
    linarith

/-- If $\tilde H = \nabla^2 f(x) + \frac{\varepsilon_H}{2}I$ has $\xi_{\min}(\tilde H, \tilde g, t)
\le 0$ for a unit vector $\tilde g$ and $t \ge 1$, the solver applied to $(\tilde H, \tilde g, 0)$
stops within $t$ iterations: `secondOrderCost f P x g̃ ≤ t`. -/
theorem secondOrderCost_le_of_minRitz_nonpos (hf : ContDiffAt ℝ 2 f x) {g' : E} (hg' : g' ≠ 0)
    {t : ℕ} (ht : 0 < t)
    (h : Lanczos.minRitz (Optimization.hessianOperator f x + (P.εH / 2) • (1 : E →L[ℝ] E)) g' t ≤
      0) :
    secondOrderCost f P x g' ≤ t := by
  rw [secondOrderCost_def]
  by_contra hlt
  have hpd := isStrictlyCopositiveOn_of_le_stopIndex (g := g') (η := 0)
    (isSymmetric_hessianOperator_add hf (P.εH / 2)) (m := t) (by omega)
  exact absurd ((isStrictlyCopositiveOn_subspace_iff_minRitz_pos _ hg' ht).1 hpd) (not_lt.2 h)

/-- If $\lambda_{\min}(\tilde H) < 0$ is a $\tilde g$-relevant eigenvalue of
$\tilde H = \nabla^2 f(x) + \frac{\varepsilon_H}{2}I$, then the solver applied to $(\tilde H,
\tilde g, 0)$ returns NPC below the grade, so it costs at most $\dim E$ Hessian-vector products
(Theorem 1 of [liu2023newton]). -/
theorem secondOrderCost_le_finrank_of_mem (hf : ContDiffAt ℝ 2 f x) {g' : E} {lam : ℝ}
    (hlam : lam ∈ relevantEigenvalues
      ((Optimization.hessianOperator f x + (P.εH / 2) • (1 : E →L[ℝ] E) : E →L[ℝ] E) :
        E →ₗ[ℝ] E) g') (hlam0 : lam ≤ 0) :
    secondOrderCost f P x g' ≤ Module.finrank ℝ E := by
  obtain ⟨m, hm, hnpc⟩ := (exists_isNPCAt_iff (g := g')
    (isSymmetric_hessianOperator_add hf (P.εH / 2))).2 ⟨lam, hlam, hlam0⟩
  have h1 := stopIndex_le_of_isNPCAt_or_isSOLAt (η := 0) (Or.inl hnpc)
  have h2 := grade_le_finrank
    (A := ((Optimization.hessianOperator f x + (P.εH / 2) • (1 : E →L[ℝ] E) : E →L[ℝ] E) :
      E →ₗ[ℝ] E)) (v := g')
  rw [secondOrderCost_def]
  omega

variable [MeasurableSpace E] [BorelSpace E]

open MeasureTheory.Measure

/-- **A false certificate has probability zero.** If $f$ is $C^2$ at $x$, then for
`uniformSphere E`-almost every seed $\tilde g$, if Algorithm 5 terminates at $x$ with seed $\tilde
g$ then $\lambda_{\min}(\nabla^2 f(x)) > -\varepsilon_H/2$. Termination means that $\tilde H =
\nabla^2 f(x) + \frac{\varepsilon_H}{2}I$ is positive definite on the full Krylov space
(`NewtonMR.secondOrderDirection_eq_none`), so every $\tilde g$-relevant eigenvalue of $\tilde H$ is
positive (`Krylov.isStrictlyCopositiveOn_fullSubspace_iff`, Theorem 2 of [liu2023newton]); almost
surely every eigenvalue is relevant (`Krylov.ae_relevantEigenvalues_eq`), in particular
$\lambda_{\min}(\tilde H) = \lambda_{\min}(\nabla^2 f(x)) + \frac{\varepsilon_H}{2}$. -/
theorem measure_secondOrderDirection_eq_none_eq_zero (hf : ContDiffAt ℝ 2 f x) :
    uniformSphere E {s | secondOrderDirection f P x s = none ∧
      minCurvature (iteratedFDeriv ℝ 2 f x) ≤ -(P.εH / 2)} = 0 := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · have : IsEmpty (Metric.sphere (0 : E) 1) := inferInstance
    rw [Set.eq_empty_of_isEmpty {s : Metric.sphere (0 : E) 1 | _}, measure_empty]
  set Ht := Optimization.hessianOperator f x + (P.εH / 2) • (1 : E →L[ℝ] E)
  have hsym := Optimization.hessianOperator_isSymmetric hf
  obtain ⟨u, hu1, hu⟩ := exists_unit_eigenvector_iInf hsym
  set lam := ⨅ y : {y : E // y ≠ 0}, (Optimization.hessianOperator f x).rayleighQuotient y
  have hmem : u ∈ Module.End.eigenspace (Ht : E →ₗ[ℝ] E) (lam + P.εH / 2) := by
    rw [Module.End.mem_eigenspace_iff]
    change Optimization.hessianOperator f x u + (P.εH / 2) • u = _
    rw [hu, add_smul]
  have hev : Module.End.HasEigenvalue (Ht : E →ₗ[ℝ] E) (lam + P.εH / 2) :=
    Module.End.hasEigenvalue_of_hasEigenvector ⟨hmem, by rintro rfl; simp at hu1⟩
  have hae := ae_relevantEigenvalues_eq (Ht : E →ₗ[ℝ] E)
  rw [ae_iff] at hae
  refine measure_mono_null (fun s hs => ?_) hae
  obtain ⟨hn, hle⟩ := hs
  intro hall
  have hpd := secondOrderDirection_eq_none hf hn
  have hrel : lam + P.εH / 2 ∈ relevantEigenvalues (Ht : E →ₗ[ℝ] E) (s : E) := by
    have : lam + P.εH / 2 ∈ (relevantEigenvalues (Ht : E →ₗ[ℝ] E) (s : E) : Set ℝ) := by
      rw [hall]; exact hev
    exact this
  have := (isStrictlyCopositiveOn_fullSubspace_iff
    (isSymmetric_hessianOperator_add hf (P.εH / 2)) (s : E)).1 hpd _ hrel
  rw [Optimization.minCurvature_iteratedFDeriv_two_eq_iInf_rayleigh hf] at hle
  linarith

variable (f P) in
/-- **Failure of iteration $k$** of Algorithm 5 with seeds $\xi$ and second-order cost bound
$T_2$: $x_k = x$ is defined with $\|\nabla f(x)\| \le \varepsilon_g$, and either the method
terminates at $x$ although $\lambda_{\min}(\nabla^2 f(x)) \le -\varepsilon_H/2$, or it does not
terminate and the solver call costs more than $T_2$ Hessian-vector products. -/
def IsSecondOrderFailure (T₂ : ℕ) (x₀ : E) (ξ : ℕ → Metric.sphere (0 : E) 1) (k : ℕ) : Prop :=
  ∃ x, runSecondOrder f P x₀ ξ k = some x ∧ ‖gradient f x‖ ≤ P.εg ∧
    ((secondOrderDirection f P x (ξ k) = none ∧
        minCurvature (iteratedFDeriv ℝ 2 f x) ≤ -(P.εH / 2)) ∨
      (secondOrderDirection f P x (ξ k) ≠ none ∧ T₂ < secondOrderCost f P x (ξ k)))

omit [MeasurableSpace E] [BorelSpace E] in
/-- Whether iteration $k$ fails depends only on the seeds $\xi_0, \dots, \xi_k$. -/
theorem isSecondOrderFailure_congr {T₂ : ℕ} {ξ' : ℕ → Metric.sphere (0 : E) 1}
    (h : ∀ i ≤ k, ξ i = ξ' i) (hξ : IsSecondOrderFailure f P T₂ x₀ ξ k) :
    IsSecondOrderFailure f P T₂ x₀ ξ' k := by
  rwa [IsSecondOrderFailure, ← runSecondOrder_congr fun i hi => h i hi.le, ← h k le_rfl]

/-- **The per-iteration failure bound.** Under `NewtonMR.NonconvexAssumptions`, let the solver
calls of Algorithm 5 at every point $x$ with $f(x) \le f(x_0)$ and $\|\nabla f(x)\| \le
\varepsilon_g$ return NPC after more than $T_2$ iterations on a set of seeds of outer measure at
most $\delta$. Then for all seeds $\xi$ and every $k$, the seeds $s$ for which iteration $k$ of the
run with seeds $\xi[k \mapsto s]$ fails have outer measure at most $\delta$: false certificates
have probability zero (`NewtonMR.measure_secondOrderDirection_eq_none_eq_zero`). -/
theorem measure_update_isSecondOrderFailure_le (hA : NonconvexAssumptions f x₀ P flow Lg LH σ ω)
    {T₂ : ℕ} {δ : ℝ≥0∞}
    (hfail : ∀ x, f x ≤ f x₀ → ‖gradient f x‖ ≤ P.εg →
      uniformSphere E {s | secondOrderDirection f P x s ≠ none ∧
        T₂ < secondOrderCost f P x s} ≤ δ)
    (ξ : ℕ → Metric.sphere (0 : E) 1) (k : ℕ) :
    uniformSphere E {s | IsSecondOrderFailure f P T₂ x₀ (Function.update ξ k s) k} ≤ δ := by
  have hrun : ∀ s, runSecondOrder f P x₀ (Function.update ξ k s) k = runSecondOrder f P x₀ ξ k :=
    fun s => runSecondOrder_congr fun i hi => Function.update_of_ne hi.ne _ _
  cases hr : runSecondOrder f P x₀ ξ k with
  | none =>
    refine (measure_mono (t := ∅) fun s hs => ?_).trans (by simp)
    obtain ⟨x, hx, -⟩ := hs
    rw [hrun, hr] at hx
    exact Option.some_ne_none _ hx.symm
  | some x =>
    by_cases hg : ‖gradient f x‖ ≤ P.εg
    · refine (measure_mono (t := {s : Metric.sphere (0 : E) 1 |
          secondOrderDirection f P x s = none ∧
            minCurvature (iteratedFDeriv ℝ 2 f x) ≤ -(P.εH / 2)} ∪
          {s : Metric.sphere (0 : E) 1 | secondOrderDirection f P x s ≠ none ∧
            T₂ < secondOrderCost f P x s})
          fun s hs => ?_).trans ((measure_union_le _ _).trans ?_)
      · obtain ⟨y, hy, -, hfy⟩ := hs
        rw [hrun, hr] at hy
        obtain rfl := Option.some_injective _ hy
        simpa using hfy
      · rw [measure_secondOrderDirection_eq_none_eq_zero hA.contDiff.contDiffAt, zero_add]
        exact hfail x (runSecondOrder_le hA hr) hg
    · refine (measure_mono (t := ∅) fun s hs => ?_).trans (by simp)
      obtain ⟨y, hy, hgy, -⟩ := hs
      rw [hrun, hr] at hy
      obtain rfl := Option.some_injective _ hy
      exact absurd hgy hg

/-- **Algorithm 5 with random seeds, general form.** Under `NewtonMR.NonconvexAssumptions` on a
nonzero space, let $T$ bound the cost of the first-order iterations at the points of the sublevel
set with $\|\nabla f(x)\| > \varepsilon_g$, and let the second-order solver calls at the points of
the sublevel set with $\|\nabla f(x)\| \le \varepsilon_g$ return NPC after more than $T_2$
iterations with probability at most $\delta$. Then, with seeds $\xi_k$ drawn independently and
uniformly from the unit sphere, with probability at least $(1 - \delta)^{\bar K_2}$ (outer measure)
Algorithm 5 terminates at some iteration $k < \bar K_2$ at a point $x$ with
$\lambda_{\min}(\nabla^2 f(x)) > -\varepsilon_H/2$, and the iterations before $k$ use at most
$T(\lfloor K_1\rfloor + \lfloor K_2\rfloor + 1) + T_2\lfloor K_2\rfloor$ Hessian-vector products
(as in `NewtonMR.exists_terminatesAt_cost_le`). The bad events are the failures
`NewtonMR.IsSecondOrderFailure`, combined by `ProbabilityTheory.measure_iInter_compl_ge_pow`. -/
theorem measure_cost_le_ge_of_le [Nontrivial E] (hA : NonconvexAssumptions f x₀ P flow Lg LH σ ω)
    {T T₂ : ℕ} {δ : ℝ≥0∞}
    (hT : ∀ x, f x ≤ f x₀ → P.εg < ‖gradient f x‖ → firstOrderCost f P x ≤ T)
    (hfail : ∀ x, f x ≤ f x₀ → ‖gradient f x‖ ≤ P.εg →
      uniformSphere E {s | secondOrderDirection f P x s ≠ none ∧
        T₂ < secondOrderCost f P x s} ≤ δ) :
    (1 - δ) ^ kBar2 P Lg LH σ ω (f x₀ - flow) ≤
      Measure.infinitePi (fun _ : ℕ => uniformSphere E)
        {ξ | ∃ k < kBar2 P Lg LH σ ω (f x₀ - flow), ∃ x, TerminatesAt f P x₀ ξ k x ∧
          -(P.εH / 2) < minCurvature (iteratedFDeriv ℝ 2 f x) ∧
          runCost f P x₀ ξ k ≤
            T * (⌊kBar1 P Lg LH σ ω (f x₀ - flow)⌋₊ +
              ⌊(f x₀ - flow) * P.εH ^ (-3 : ℝ) / c4 P LH⌋₊ + 1) +
            T₂ * ⌊(f x₀ - flow) * P.εH ^ (-3 : ℝ) / c4 P LH⌋₊} := by
  refine (ProbabilityTheory.measure_iInter_compl_ge_pow
    (B := fun k => {ξ | IsSecondOrderFailure f P T₂ x₀ ξ k})
    (fun k _ ξ ξ' h hξ => isSecondOrderFailure_congr h hξ)
    (fun k _ ξ => measure_update_isSecondOrderFailure_le hA hfail ξ k)).trans
    (measure_mono fun ξ hξ => ?_)
  simp only [mem_iInter, mem_compl_iff, mem_ofPred_eq] at hξ
  refine exists_terminatesAt_cost_le hA ξ _ hT fun k hk x hx hg => ⟨fun hn => ?_, fun hn => ?_⟩
  · exact not_le.1 fun hle => hξ k hk ⟨x, hx, hg, Or.inl ⟨hn, hle⟩⟩
  · exact not_lt.1 fun hlt => hξ k hk ⟨x, hx, hg, Or.inr ⟨hn, hlt⟩⟩

/-- **Theorem 5 of [liu2023newton]**, outer-measure form: under `NewtonMR.NonconvexAssumptions`
on a nonzero space, with seeds drawn independently and uniformly from the unit sphere, Algorithm 5
terminates at some iteration $k < \bar K_2$ at an $(\varepsilon_g, \varepsilon_H)$-approximate
second-order point with outer probability one. (`NewtonMR.measure_cost_le_ge_of_le` with
$\delta = 0$: every solver call costs at most $\dim E + 1$.) -/
theorem measure_exists_isApproxSecondOrder_eq_one [Nontrivial E]
    (hA : NonconvexAssumptions f x₀ P flow Lg LH σ ω) :
    Measure.infinitePi (fun _ : ℕ => uniformSphere E)
      {ξ | ∃ k < kBar2 P Lg LH σ ω (f x₀ - flow), ∃ x, TerminatesAt f P x₀ ξ k x ∧
        Optimization.IsApproxSecondOrder f x P.εg P.εH} = 1 := by
  refine le_antisymm prob_le_one ?_
  have h := measure_cost_le_ge_of_le hA (T := Module.finrank ℝ E + 1)
    (T₂ := Module.finrank ℝ E + 1) (δ := 0)
    (fun x _ _ => firstOrderCost_le_finrank hA.contDiff.contDiffAt hA.valid)
    fun x _ _ => by
      rw [show {s : Metric.sphere (0 : E) 1 | secondOrderDirection f P x s ≠ none ∧
          Module.finrank ℝ E + 1 < secondOrderCost f P x s} = ∅ from
        eq_empty_of_forall_notMem fun s hs =>
          absurd hs.2 (not_lt.2 (secondOrderCost_le_finrank hA.contDiff.contDiffAt)),
        measure_empty]
  rw [tsub_zero, one_pow] at h
  refine h.trans (measure_mono fun ξ hξ => ?_)
  obtain ⟨k, hk, x, ht, hlam, -⟩ := hξ
  refine ⟨k, hk, x, ht, ?_, by linarith [hA.valid.εH_pos]⟩
  rw [← Optimization.norm_gradient_eq]
  exact ht.2.1

/-- **Theorem 5 of [liu2023newton]** (optimal iteration complexity of Algorithm 5). Under
`NewtonMR.NonconvexAssumptions` on a nonzero space, for almost every seed sequence $\xi$ (under
`Measure.infinitePi (fun _ => uniformSphere E)`), Algorithm 5 terminates at some iteration
$k < \bar K_2$, so after at most $\bar K_2$ iterations, at an $(\varepsilon_g,
\varepsilon_H)$-approximate second-order point, where
$$\bar K_2 = \Big\lceil \frac{2(f(x_0) - f_{low})}{\min\{c_1, c_2, c_3, c_4\}}
\max\{\varepsilon_g^{-3/2}, \varepsilon_H^{-3}\} + 1\Big\rceil$$
is `NewtonMR.kBar2 P Lg LH σ ω (f x₀ - flow)`. The event is assumed measurable; without that,
`NewtonMR.measure_exists_isApproxSecondOrder_eq_one` states that its outer measure is one.

At a terminating point, $\tilde H = \nabla^2 f(x) + \frac{\varepsilon_H}{2}I$ is positive definite
on the full Krylov space; if all its eigenvalues are $\tilde g$-relevant, then $\tilde H \succ 0$
(`Krylov.isStrictlyCopositiveOn_fullSubspace_iff`, the corrected Theorem 2), so
$\lambda_{\min}(\nabla^2 f(x)) > -\varepsilon_H/2$; the bad event has probability $0$ at each
iteration (`Krylov.ae_relevantEigenvalues_eq`), and
`ProbabilityTheory.measure_iInter_compl_ge_pow` with $\delta = 0$ combines the iterations. -/
theorem ae_exists_isApproxSecondOrder [Nontrivial E]
    (hA : NonconvexAssumptions f x₀ P flow Lg LH σ ω)
    (hmeas : MeasurableSet {ξ : ℕ → Metric.sphere (0 : E) 1 |
      ∃ k < kBar2 P Lg LH σ ω (f x₀ - flow), ∃ x, TerminatesAt f P x₀ ξ k x ∧
        Optimization.IsApproxSecondOrder f x P.εg P.εH}) :
    ∀ᵐ ξ ∂(Measure.infinitePi (fun _ : ℕ => uniformSphere E)),
      ∃ k < kBar2 P Lg LH σ ω (f x₀ - flow), ∃ x, TerminatesAt f P x₀ ξ k x ∧
        Optimization.IsApproxSecondOrder f x P.εg P.εH := by
  rw [ae_iff, ← compl_ofPred]
  exact (prob_compl_eq_zero_iff hmeas).2 (measure_exists_isApproxSecondOrder_eq_one hA)

omit [MeasurableSpace E] [BorelSpace E] in
/-- The iteration count $T_L$ of (22) is positive and is at least the count of
`Lanczos.measure_minRitz_gt_le` for $M = L_g$, $\varepsilon = \varepsilon_H$. -/
private theorem iterationsL_spec [Nontrivial E] {Lg εH δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    0 < min ⌈√(Lg / εH) / 2 * Real.log (2.75 * Module.finrank ℝ E / δ ^ 2) + 1⌉₊
      (Module.finrank ℝ E) ∧
    min (Module.finrank ℝ E)
        (1 + ⌈1 / 2 * Real.log (2.75 * Module.finrank ℝ E / δ ^ 2) * √(Lg / εH)⌉₊) ≤
      min ⌈√(Lg / εH) / 2 * Real.log (2.75 * Module.finrank ℝ E / δ ^ 2) + 1⌉₊
        (Module.finrank ℝ E) := by
  have hn : 0 < Module.finrank ℝ E := Module.finrank_pos
  have hn1 : (1 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hn
  have hlog : 0 ≤ Real.log (2.75 * Module.finrank ℝ E / δ ^ 2) := by
    refine Real.log_nonneg ?_
    rw [le_div_iff₀ (by positivity)]
    have : δ ^ 2 < 1 := by nlinarith
    nlinarith
  have hy : 0 ≤ √(Lg / εH) / 2 * Real.log (2.75 * Module.finrank ℝ E / δ ^ 2) := by positivity
  refine ⟨lt_min (Nat.ceil_pos.2 (by linarith)) hn, ?_⟩
  rw [Nat.ceil_add_one hy, min_comm, add_comm 1]
  apply le_of_eq
  congr 3
  ring

/-- **(22) of [liu2023newton] at one point.** Let $f$ be $C^2$ at $x$ with
$\|\nabla^2 f(x)\| \le L_g$ and $\lambda_{\min}(\nabla^2 f(x)) \le -\varepsilon_H$, $\delta \in (0,
1)$, and $T_L = \min\{\lceil\frac12\sqrt{L_g/\varepsilon_H}\log(2.75n/\delta^2) + 1\rceil, n\}$,
$n = \dim E$. Then for a uniformly random unit vector $\tilde g$, the solver applied to
$(\nabla^2 f(x) + \frac{\varepsilon_H}{2}I, \tilde g, 0)$ stops within $T_L$ iterations except with
probability at most $\delta$. By `Lanczos.measure_minRitz_gt_le` (Kuczyński–Woźniakowski),
$\xi_{\min}(\nabla^2 f(x), \tilde g, T_L) \le \lambda_{\min} + \varepsilon_H/2$ except with
probability $\delta$, and then $\xi_{\min}(\tilde H, \tilde g, T_L) \le \lambda_{\min} +
\varepsilon_H \le 0$ (`Lanczos.minRitz_add_smul_one`). -/
theorem measure_secondOrderCost_gt_le [Nontrivial E] (hf : ContDiffAt ℝ 2 f x)
    (hH : ‖Optimization.hessianOperator f x‖ ≤ Lg) (hεH : 0 < P.εH)
    (hneg : minCurvature (iteratedFDeriv ℝ 2 f x) ≤ -P.εH) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    uniformSphere E {s | min ⌈√(Lg / P.εH) / 2 *
        Real.log (2.75 * Module.finrank ℝ E / δ ^ 2) + 1⌉₊ (Module.finrank ℝ E) <
      secondOrderCost f P x s} ≤ ENNReal.ofReal δ := by
  set TL := min ⌈√(Lg / P.εH) / 2 * Real.log (2.75 * Module.finrank ℝ E / δ ^ 2) + 1⌉₊
    (Module.finrank ℝ E)
  obtain ⟨hTL, hk⟩ := iterationsL_spec (E := E) (Lg := Lg) (εH := P.εH) hδ0 hδ1
  rw [Optimization.minCurvature_iteratedFDeriv_two_eq_iInf_rayleigh hf] at hneg
  refine (measure_mono fun s hs => ?_).trans (Lanczos.measure_minRitz_gt_le
    (Optimization.hessianOperator_isSymmetric hf) hH hεH hδ0 hδ1 hk)
  simp only [mem_ofPred_eq] at hs ⊢
  by_contra hle
  push Not at hle
  have hs0 : (s : E) ≠ 0 := by
    intro h; have := s.2; simp [h] at this
  refine absurd hs (not_lt.2 (secondOrderCost_le_of_minRitz_nonpos hf hs0 hTL ?_))
  rw [Lanczos.minRitz_add_smul_one hs0 hTL]
  linarith

/-- **Theorem 6 of [liu2023newton]** (operation complexity of Algorithm 5), explicit form. Assume
`NewtonMR.NonconvexAssumptions` on a nonzero space $E$ of dimension $n$, a first-order per-call
bound $T$ as in `NewtonMR.cost_le_of_forall_stopIndex_le`, $\|\nabla^2 f(x)\| \le L_g$ on the
sublevel set (the full Hessian bound used in (22), stronger than Assumption 1), $\delta \in (0, 1)$,
and the **gap condition**: at every point of the sublevel set with $\|\nabla f(x)\| \le
\varepsilon_g$, $\lambda_{\min}(\nabla^2 f(x)) \le -\varepsilon_H$ or
$\lambda_{\min}(\nabla^2 f(x)) > -\varepsilon_H/2$. Let
$T_L = \min\{\lceil\frac12\sqrt{L_g/\varepsilon_H}\log(2.75n/\delta^2) + 1\rceil, n\}$ ((22)). Then,
with seeds drawn independently and uniformly from the unit sphere, with probability at least
$(1 - \delta)^{\bar K_2}$ (outer measure) Algorithm 5 terminates at some iteration $k < \bar K_2$
at an $(\varepsilon_g, \varepsilon_H)$-approximate second-order point, and the iterations before
$k$ use at most
$$T(\lfloor K_1\rfloor + \lfloor K_2\rfloor + 1) + T_L\lfloor K_2\rfloor$$
Hessian-vector products, $K_1 = \Delta\varepsilon_g^{-3/2}/\min\{c_1, c_2, c_3\}$,
$K_2 = \Delta\varepsilon_H^{-3}/c_4$. This is $T(|\mathcal{K}_1| + |\mathcal{K}_3|) +
T_L|\mathcal{K}_2|$ of the paper with $|\mathcal{K}_3| \le |\mathcal{K}_2| + 1$.

The gap condition is not in the paper: its proof bounds the cost of every second-order iteration
by $T_L$, but (22) only covers $\lambda_{\min}(\nabla^2 f(x)) \le -\varepsilon_H$; when
$-\varepsilon_H < \lambda_{\min}(\nabla^2 f(x)) \le -\varepsilon_H/2$, Algorithm 5 may still find a
direction of negative curvature of $\nabla^2 f(x) + \frac{\varepsilon_H}{2}I$, at a cost that $T_L$
does not bound. Without the gap condition the statement holds with $n + 1$ in place of $T_L$
(`NewtonMR.measure_cost_le_ge_of_le`). -/
theorem measure_cost_le_ge [Nontrivial E] (hA : NonconvexAssumptions f x₀ P flow Lg LH σ ω)
    {T : ℕ} (hT : ∀ x, f x ≤ f x₀ → P.εg < ‖gradient f x‖ →
      stopIndex (Optimization.hessianOperator f x) (gradient f x) P.η + 1 ≤ T)
    (hH : ∀ x, f x ≤ f x₀ → ‖Optimization.hessianOperator f x‖ ≤ Lg)
    (hgap : ∀ x, f x ≤ f x₀ → ‖gradient f x‖ ≤ P.εg →
      minCurvature (iteratedFDeriv ℝ 2 f x) ≤ -P.εH ∨
        -(P.εH / 2) < minCurvature (iteratedFDeriv ℝ 2 f x))
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (1 - ENNReal.ofReal δ) ^ kBar2 P Lg LH σ ω (f x₀ - flow) ≤
      Measure.infinitePi (fun _ : ℕ => uniformSphere E)
        {ξ | ∃ k < kBar2 P Lg LH σ ω (f x₀ - flow), ∃ x, TerminatesAt f P x₀ ξ k x ∧
          Optimization.IsApproxSecondOrder f x P.εg P.εH ∧
          runCost f P x₀ ξ k ≤
            T * (⌊kBar1 P Lg LH σ ω (f x₀ - flow)⌋₊ +
              ⌊(f x₀ - flow) * P.εH ^ (-3 : ℝ) / c4 P LH⌋₊ + 1) +
            min ⌈√(Lg / P.εH) / 2 * Real.log (2.75 * Module.finrank ℝ E / δ ^ 2) + 1⌉₊
                (Module.finrank ℝ E) *
              ⌊(f x₀ - flow) * P.εH ^ (-3 : ℝ) / c4 P LH⌋₊} := by
  have hP := hA.valid
  refine (measure_cost_le_ge_of_le hA (T := T) (T₂ := min ⌈√(Lg / P.εH) / 2 *
    Real.log (2.75 * Module.finrank ℝ E / δ ^ 2) + 1⌉₊ (Module.finrank ℝ E)) hT
      fun x hx hg => ?_).trans
    (measure_mono fun ξ hξ => ?_)
  · have hf := hA.contDiff.contDiffAt (x := x)
    rcases hgap x hx hg with hneg | hpos
    · exact (measure_mono fun s (hs : s ∈ {s : Metric.sphere (0 : E) 1 |
        secondOrderDirection f P x s ≠ none ∧ _}) => hs.2).trans
        (measure_secondOrderCost_gt_le hf (hH x hx) hP.εH_pos hneg hδ0 hδ1)
    · rw [show {s : Metric.sphere (0 : E) 1 | secondOrderDirection f P x s ≠ none ∧ _} = ∅ from
        eq_empty_of_forall_notMem fun s hs => hs.1 (secondOrderDirection_eq_none_of_lt hf hpos _),
        measure_empty]
      exact zero_le
  · obtain ⟨k, hk, x, ht, hlam, hcost⟩ := hξ
    refine ⟨k, hk, x, ht, ⟨?_, by linarith [hP.εH_pos]⟩, hcost⟩
    rw [← Optimization.norm_gradient_eq]
    exact ht.2.1

omit [MeasurableSpace E] [BorelSpace E] in
/-- The arithmetic of (24): if $0 \le \kappa$, $\kappa + 1 \le K$, $0 < \nu \le 1$ and
$4\kappa(1 - \nu)/\nu \le Y$, then the count of `NewtonMR.stopIndex_le_of_neg` is at most
$\max\{\lceil\frac14\sqrt K\log Y + 1\rceil, 3\}$. -/
private theorem max_ceil_le_of_le {κ ν K Y : ℝ} (hκ0 : 0 ≤ κ) (hκK : κ + 1 ≤ K) (hν0 : 0 < ν)
    (hν1 : ν ≤ 1) (hX : 4 * κ * (1 - ν) / ν ≤ Y) :
    max 1 ⌈√(κ + 1) / 4 * Real.log (4 * κ * (1 - ν) / ν) + 1⌉₊ ≤
      max ⌈1 / 4 * √K * Real.log Y + 1⌉₊ 3 := by
  set X := 4 * κ * (1 - ν) / ν
  have hX0 : 0 ≤ X := div_nonneg (mul_nonneg (by positivity) (by linarith)) hν0.le
  rcases le_or_gt X 1 with hX1 | hX1
  · have hlog := Real.log_nonpos hX0 hX1
    have : ⌈√(κ + 1) / 4 * Real.log X + 1⌉₊ ≤ 1 := by
      rw [Nat.ceil_le, Nat.cast_one]
      have : √(κ + 1) / 4 * Real.log X ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) hlog
      linarith
    exact (max_le le_rfl this).trans (by omega)
  · have hlog0 : 0 < Real.log X := Real.log_pos hX1
    have hlog : Real.log X ≤ Real.log Y := Real.log_le_log (by linarith) hX
    have hsq : √(κ + 1) ≤ √K := Real.sqrt_le_sqrt hκK
    have : √(κ + 1) / 4 * Real.log X ≤ 1 / 4 * √K * Real.log Y := by
      calc √(κ + 1) / 4 * Real.log X = 1 / 4 * √(κ + 1) * Real.log X := by ring
        _ ≤ 1 / 4 * √K * Real.log Y := by gcongr
    exact max_le (le_max_of_le_right (by omega)) (le_max_of_le_left (Nat.ceil_mono (by linarith)))

omit [MeasurableSpace E] [BorelSpace E] in
/-- The eigenvalues of $\tilde H = \nabla^2 f(x) + cI$ are at most $L_g + c$ when
$\|\nabla^2 f(x)\| \le L_g$. -/
private theorem le_of_mem_relevantEigenvalues_add {H : E →L[ℝ] E} {Lg c : ℝ} (hH : ‖H‖ ≤ Lg)
    {g' : E} {μ : ℝ}
    (hμ : μ ∈ relevantEigenvalues ((H + c • (1 : E →L[ℝ] E) : E →L[ℝ] E) : E →ₗ[ℝ] E) g') :
    μ ≤ Lg + c := by
  obtain ⟨v, hv⟩ := (hasEigenvalue_of_mem_relevantEigenvalues hμ).exists_hasEigenvector
  have hHv : H v + c • v = μ • v := Module.End.mem_eigenspace_iff.1 hv.1
  have hv0 : 0 < ‖v‖ ^ 2 := by have := norm_pos_iff.2 hv.2; positivity
  have h1 : ⟪H v + c • v, v⟫ = μ * ‖v‖ ^ 2 := by
    rw [hHv, real_inner_smul_left, real_inner_self_eq_norm_sq]
  have h2 : ⟪H v, v⟫ ≤ Lg * ‖v‖ ^ 2 := by
    calc ⟪H v, v⟫ ≤ ‖H v‖ * ‖v‖ := real_inner_le_norm _ _
      _ ≤ ‖H‖ * ‖v‖ * ‖v‖ := by gcongr; exact H.le_opNorm v
      _ ≤ Lg * ‖v‖ ^ 2 := by rw [mul_assoc, ← sq]; gcongr
  rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq] at h1
  nlinarith

/-- **(24) of [liu2023newton] at one point**, with the constant of the backbone (23). Let $f$ be
$C^2$ at $x$ with $\|\nabla^2 f(x)\| \le L_g$ and $\lambda_{\min}(\nabla^2 f(x)) \le -\mu$, where
$\varepsilon_H/2 < \mu$, let $n = \dim E \ge 3$, $\delta \in (0, 1)$,
$c(n) = \Gamma(\frac n2)/(\sqrt\pi\,\Gamma(\frac{n-1}2))$ and
$$T_P = \min\Big\{\max\Big\{\Big\lceil\frac14\sqrt{\frac{L_g + \mu}{\mu - \varepsilon_H/2}}
\log\Big[\frac{4(L_g + \mu)}{\mu - \varepsilon_H/2}\cdot\frac{4c(n)^2}{\delta^2}\Big] + 1\Big\rceil,
3\Big\}, n\Big\}.$$
Then for a uniformly random unit vector $\tilde g$, the solver applied to
$(\nabla^2 f(x) + \frac{\varepsilon_H}{2}I, \tilde g, 0)$ stops within $T_P$ iterations except with
probability at most $\delta$.

With $u$ a unit eigenvector of $\lambda = \lambda_{\min}(\tilde H) \le -(\mu - \varepsilon_H/2)$,
$\nu \ge \langle u, \tilde g\rangle^2 > \delta^2/(4c(n)^2 + \delta^2)$ except with probability
$\delta$ (`MeasureTheory.Measure.uniformSphere_inner_sq_le`), so $(1 - \nu)/\nu < 4c(n)^2/\delta^2$;
then `NewtonMR.stopIndex_le_of_neg` with $\lambda_1 = L_g + \varepsilon_H/2$ and
$\kappa + 1 \le (L_g + \mu)/(\mu - \varepsilon_H/2)$ gives the count, and the NPC test holds below
the grade (Theorem 1). The paper has $\frac{4c(n)^2}{\delta^2} - 1$ in place of
$\frac{4c(n)^2}{\delta^2}$, from the sharper form of (23). -/
theorem measure_secondOrderCost_gt_le_of_le_neg (hf : ContDiffAt ℝ 2 f x)
    (hH : ‖Optimization.hessianOperator f x‖ ≤ Lg) (hLg : 0 ≤ Lg) (hεH : 0 < P.εH) {μ : ℝ}
    (hμ : P.εH / 2 < μ) (hneg : minCurvature (iteratedFDeriv ℝ 2 f x) ≤ -μ)
    (hn : 3 ≤ Module.finrank ℝ E) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    uniformSphere E {s | min (max ⌈1 / 4 * √((Lg + μ) / (μ - P.εH / 2)) *
        Real.log (4 * (Lg + μ) / (μ - P.εH / 2) *
          (4 * (Real.Gamma (Module.finrank ℝ E / 2) /
            (√Real.pi * Real.Gamma ((Module.finrank ℝ E - 1) / 2))) ^ 2 / δ ^ 2)) + 1⌉₊ 3)
          (Module.finrank ℝ E) <
      secondOrderCost f P x s} ≤ ENNReal.ofReal δ := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  set c := Real.Gamma (Module.finrank ℝ E / 2) /
    (√Real.pi * Real.Gamma ((Module.finrank ℝ E - 1) / 2)) with hc
  have hn3 : (3 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hn
  have hc0 : 0 < c := div_pos (Real.Gamma_pos_of_pos (by linarith))
    (mul_pos (Real.sqrt_pos.2 Real.pi_pos) (Real.Gamma_pos_of_pos (by linarith)))
  set Ht := Optimization.hessianOperator f x + (P.εH / 2) • (1 : E →L[ℝ] E)
  have hsym := Optimization.hessianOperator_isSymmetric hf
  have hsymt := isSymmetric_hessianOperator_add hf (P.εH / 2)
  obtain ⟨u, hu1, hu⟩ := exists_unit_eigenvector_iInf hsym
  set lam₀ := ⨅ y : {y : E // y ≠ 0}, (Optimization.hessianOperator f x).rayleighQuotient y
  rw [Optimization.minCurvature_iteratedFDeriv_two_eq_iInf_rayleigh hf] at hneg
  set lam := lam₀ + P.εH / 2 with hlamdef
  have hlam0 : lam < 0 := by linarith
  have hmem : u ∈ Module.End.eigenspace (Ht : E →ₗ[ℝ] E) lam := by
    rw [Module.End.mem_eigenspace_iff]
    change Optimization.hessianOperator f x u + (P.εH / 2) • u = _
    rw [hu, add_smul]
  set ν₀ := δ ^ 2 / (4 * c ^ 2 + δ ^ 2) with hν₀
  have hν₀0 : 0 < ν₀ := by positivity
  have hν₀1 : ν₀ < 1 := by rw [hν₀, div_lt_one (by positivity)]; nlinarith
  -- the probability of a small coordinate
  have hprob : uniformSphere E {s : Metric.sphere (0 : E) 1 | ⟪u, (s : E)⟫ ^ 2 ≤ ν₀} ≤
      ENNReal.ofReal δ := by
    refine (uniformSphere_inner_sq_le (by omega) hu1 hν₀0.le hν₀1).trans_eq ?_
    congr 1
    have h1 : ν₀ / (1 - ν₀) = (δ / (2 * c)) ^ 2 := by
      rw [hν₀, one_sub_div (show 4 * c ^ 2 + δ ^ 2 ≠ 0 by positivity)]
      field_simp
      ring
    have hG : Real.Gamma ((Module.finrank ℝ E - 1) / 2) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by linarith)).ne'
    rw [h1, Real.sqrt_sq (by positivity), hc]
    field_simp
  refine (measure_mono fun s hs => ?_).trans hprob
  simp only [mem_ofPred_eq] at hs ⊢
  by_contra hbig
  push Not at hbig
  refine absurd hs (not_lt.2 ?_)
  have hs0 : (s : E) ≠ 0 := by
    intro h; have := s.2; simp [h] at this
  have hus : ⟪u, (s : E)⟫ ≠ 0 := fun h => by rw [h] at hbig; simp at hbig; linarith
  have hrel : lam ∈ relevantEigenvalues (Ht : E →ₗ[ℝ] E) (s : E) :=
    mem_relevantEigenvalues_of_inner_ne_zero hmem hus
  refine le_min ?_ (secondOrderCost_le_finrank_of_mem hf hrel hlam0.le)
  -- the count of Corollary 2
  set w : ℝ → ℝ := fun μ' => ‖(Module.End.eigenspace (Ht : E →ₗ[ℝ] E) μ').starProjection s‖ ^ 2
  set num := ∑ μ' ∈ relevantEigenvalues (Ht : E →ₗ[ℝ] E) (s : E) with μ' ≤ lam, w μ'
  set den := ∑ μ' ∈ relevantEigenvalues (Ht : E →ₗ[ℝ] E) (s : E) with μ' ≠ 0, w μ'
  have hw : ∀ μ', 0 ≤ w μ' := fun _ => by positivity
  have hPu : ⟪u, (s : E)⟫ ^ 2 ≤ w lam := by
    have : ⟪u, (s : E)⟫ = ⟪u, (Module.End.eigenspace (Ht : E →ₗ[ℝ] E) lam).starProjection s⟫ := by
      rw [← Submodule.inner_starProjection_left_eq_right,
        Submodule.starProjection_eq_self_iff.2 hmem]
    rw [this]
    have h := abs_real_inner_le_norm u
      ((Module.End.eigenspace (Ht : E →ₗ[ℝ] E) lam).starProjection s)
    rw [hu1, one_mul] at h
    calc _ = |⟪u, (Module.End.eigenspace (Ht : E →ₗ[ℝ] E) lam).starProjection s⟫| ^ 2 :=
          (sq_abs _).symm
      _ ≤ _ := pow_le_pow_left₀ (abs_nonneg _) h 2
  have hnum : w lam ≤ num :=
    Finset.single_le_sum (f := w) (fun μ' _ => hw μ') (Finset.mem_filter.2 ⟨hrel, le_rfl⟩)
  have hnumden : num ≤ den := Finset.sum_le_sum_of_subset_of_nonneg
    (fun μ' hμ' => by
      simp only [Finset.mem_filter] at hμ' ⊢
      exact ⟨hμ'.1, (hμ'.2.trans_lt hlam0).ne⟩) fun _ _ _ => hw _
  have hden1 : den ≤ 1 := by
    have h := norm_sq_eq_sum hsymt (s : E)
    have hs1 : ‖(s : E)‖ = 1 := by simp
    rw [hs1, one_pow] at h
    rw [h]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => hw _
  have hden0 : 0 < den := by linarith
  set ν := num / den with hνdef
  have hν1 : ν ≤ 1 := (div_le_one hden0).2 hnumden
  have hνge : ν₀ < ν := by
    calc ν₀ < ⟪u, (s : E)⟫ ^ 2 := hbig
      _ ≤ num := hPu.trans hnum
      _ ≤ ν := by rw [hνdef, le_div_iff₀ hden0]; nlinarith [hw lam]
  have hν0 : 0 < ν := hν₀0.trans hνge
  set κ := (Lg + P.εH / 2) / -lam with hκdef
  have hlampos : μ - P.εH / 2 ≤ -lam := by linarith
  have hμε : 0 < μ - P.εH / 2 := by linarith
  have hκ0 : 0 ≤ κ := div_nonneg (by linarith) (by linarith)
  have hκle : κ ≤ (Lg + P.εH / 2) / (μ - P.εH / 2) :=
    div_le_div_of_nonneg_left (by linarith) hμε hlampos
  have hκK : κ + 1 ≤ (Lg + μ) / (μ - P.εH / 2) := by
    have : (Lg + P.εH / 2) / (μ - P.εH / 2) + 1 = (Lg + μ) / (μ - P.εH / 2) := by
      rw [div_add_one hμε.ne']; congr 1; ring
    linarith
  have hratio : (1 - ν) / ν ≤ 4 * c ^ 2 / δ ^ 2 := by
    rw [div_le_div_iff₀ hν0 (by positivity)]
    have : δ ^ 2 < ν * (4 * c ^ 2 + δ ^ 2) := by
      rwa [hν₀, div_lt_iff₀ (by positivity)] at hνge
    nlinarith
  have hX : 4 * κ * (1 - ν) / ν ≤
      4 * (Lg + μ) / (μ - P.εH / 2) * (4 * c ^ 2 / δ ^ 2) := by
    rw [mul_div_assoc]
    have h4κ : 4 * κ ≤ 4 * (Lg + μ) / (μ - P.εH / 2) := by
      rw [mul_div_assoc]
      have : (Lg + P.εH / 2) / (μ - P.εH / 2) ≤ (Lg + μ) / (μ - P.εH / 2) :=
        div_le_div_of_nonneg_right (by linarith) hμε.le
      linarith
    exact mul_le_mul h4κ hratio (div_nonneg (by linarith) hν0.le)
      ((mul_nonneg (by norm_num) hκ0).trans h4κ)
  have hcount := stopIndex_le_of_neg (η := 0) hsymt hs0 (lam₁ := Lg + P.εH / 2)
    (by linarith) (fun μ' hμ' => le_of_mem_relevantEigenvalues_add hH hμ') hrel hlam0 hκdef hνdef
  rw [secondOrderCost_def]
  refine hcount.trans ?_
  have := max_ceil_le_of_le hκ0 hκK hν0 hν1 hX
  rwa [show 4 * (c ^ 2) = 4 * c ^ 2 by ring] at this

/-- **Corollary 4 of [liu2023newton]** (operation complexity of Algorithm 5 under the benign saddle
property), explicit form. Assume `NewtonMR.NonconvexAssumptions`, a first-order per-call bound
$T$ as in `NewtonMR.cost_le_of_forall_stopIndex_le`, $\|\nabla^2 f(x)\| \le L_g$ on the sublevel
set, and the $(\iota, \mu, \varsigma)$-benign saddle property on the sublevel set: every $x$ with
$f(x) \le f(x_0)$ has $\|\nabla f(x)\| \ge \iota$, $\lambda_{\min}(\nabla^2 f(x)) \le -\mu$, or
$\lambda_{\min}(\nabla^2 f(x)) \ge -\varsigma$ (Assumption 6). Let $n = \dim E \ge 3$,
$\varepsilon_g < \iota$, $\varsigma < \varepsilon_H/2 < \mu$, $\delta \in (0, 1)$,
$c(n) = \Gamma(\frac n2)/(\sqrt\pi\,\Gamma(\frac{n-1}2))$ and $T_P$ as in (24) with
$\frac{4c(n)^2}{\delta^2}$ in place of $\frac{4c(n)^2}{\delta^2} - 1$
(`NewtonMR.measure_secondOrderCost_gt_le_of_le_neg`). Then, with seeds drawn independently and
uniformly from the unit sphere, with probability at least $(1 - \delta)^{\bar K_2}$ (outer
measure) Algorithm 5 terminates at some iteration $k < \bar K_2$ at a point $x$ with
$\|\nabla f(x)\| \le \varepsilon_g$ and $\lambda_{\min}(\nabla^2 f(x)) \ge -\varsigma$, and the
iterations before $k$ use at most $T(\lfloor K_1\rfloor + \lfloor K_2\rfloor + 1) + T_P\lfloor
K_2\rfloor$ Hessian-vector products ($K_1$, $K_2$ as in `NewtonMR.measure_cost_le_ge`).

At termination $\lambda_{\min}(\nabla^2 f(x)) > -\varepsilon_H/2 > -\mu$ almost surely, so the
benign saddle property gives $\lambda_{\min} \ge -\varsigma$; at a point with
$\|\nabla f(x)\| \le \varepsilon_g$ and $\lambda_{\min} \ge -\varsigma > -\varepsilon_H/2$ the
method terminates, and otherwise $\lambda_{\min} \le -\mu$ and (24) applies. -/
theorem measure_cost_le_ge_of_benignSaddle [Nontrivial E]
    (hA : NonconvexAssumptions f x₀ P flow Lg LH σ ω)
    {T : ℕ} (hT : ∀ x, f x ≤ f x₀ → P.εg < ‖gradient f x‖ →
      stopIndex (Optimization.hessianOperator f x) (gradient f x) P.η + 1 ≤ T)
    (hH : ∀ x, f x ≤ f x₀ → ‖Optimization.hessianOperator f x‖ ≤ Lg) {ι μ ς : ℝ}
    (hbenign : ∀ x, f x ≤ f x₀ → ι ≤ ‖gradient f x‖ ∨
      minCurvature (iteratedFDeriv ℝ 2 f x) ≤ -μ ∨ -ς ≤ minCurvature (iteratedFDeriv ℝ 2 f x))
    (hι : P.εg < ι) (hς : ς < P.εH / 2) (hμ : P.εH / 2 < μ) (hn : 3 ≤ Module.finrank ℝ E)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (1 - ENNReal.ofReal δ) ^ kBar2 P Lg LH σ ω (f x₀ - flow) ≤
      Measure.infinitePi (fun _ : ℕ => uniformSphere E)
        {ξ | ∃ k < kBar2 P Lg LH σ ω (f x₀ - flow), ∃ x, TerminatesAt f P x₀ ξ k x ∧
          -ς ≤ minCurvature (iteratedFDeriv ℝ 2 f x) ∧
          runCost f P x₀ ξ k ≤
            T * (⌊kBar1 P Lg LH σ ω (f x₀ - flow)⌋₊ +
              ⌊(f x₀ - flow) * P.εH ^ (-3 : ℝ) / c4 P LH⌋₊ + 1) +
            min (max ⌈1 / 4 * √((Lg + μ) / (μ - P.εH / 2)) *
              Real.log (4 * (Lg + μ) / (μ - P.εH / 2) *
                (4 * (Real.Gamma (Module.finrank ℝ E / 2) /
                  (√Real.pi * Real.Gamma ((Module.finrank ℝ E - 1) / 2))) ^ 2 / δ ^ 2)) + 1⌉₊ 3)
                (Module.finrank ℝ E) *
              ⌊(f x₀ - flow) * P.εH ^ (-3 : ℝ) / c4 P LH⌋₊} := by
  have hP := hA.valid
  refine (measure_cost_le_ge_of_le hA (T := T) (T₂ := min (max ⌈1 / 4 *
      √((Lg + μ) / (μ - P.εH / 2)) * Real.log (4 * (Lg + μ) / (μ - P.εH / 2) *
        (4 * (Real.Gamma (Module.finrank ℝ E / 2) /
          (√Real.pi * Real.Gamma ((Module.finrank ℝ E - 1) / 2))) ^ 2 / δ ^ 2)) + 1⌉₊ 3)
        (Module.finrank ℝ E)) hT fun x hx hg => ?_).trans (measure_mono fun ξ hξ => ?_)
  · have hf := hA.contDiff.contDiffAt (x := x)
    rcases hbenign x hx with hι' | hneg | hpos
    · exact absurd (hι.trans_le hι') (not_lt.2 hg)
    · exact (measure_mono fun s (hs : s ∈ {s : Metric.sphere (0 : E) 1 |
        secondOrderDirection f P x s ≠ none ∧ _}) => hs.2).trans
        (measure_secondOrderCost_gt_le_of_le_neg hf (hH x hx) hA.Lg_nonneg hP.εH_pos hμ hneg hn
          hδ0 hδ1)
    · rw [show {s : Metric.sphere (0 : E) 1 | secondOrderDirection f P x s ≠ none ∧ _} = ∅ from
        eq_empty_of_forall_notMem fun s hs =>
          hs.1 (secondOrderDirection_eq_none_of_lt hf (by linarith) _),
        measure_empty]
      exact zero_le
  · obtain ⟨k, hk, x, ht, hlam, hcost⟩ := hξ
    refine ⟨k, hk, x, ht, ?_, hcost⟩
    rcases hbenign x (runSecondOrder_le hA ht.1) with hι' | hneg | hpos
    · exact absurd (hι.trans_le hι') (not_lt.2 ht.2.1)
    · linarith
    · exact hpos

end Probability

end NewtonMR
