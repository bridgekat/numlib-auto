/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Optimization.LineSearch.Backtracking
import Numlib.Optimization.LineSearch.CubicDecrease
import Numlib.Optimization.NewtonMR.Subsolver

/-!
# The Newton-MR method with nonpositive curvature steps

The two methods of [liu2023newton] for minimizing a twice continuously differentiable
$f : E \to \mathbb{R}$ on a finite-dimensional real inner product space. At an iterate $x_k$ with
$g_k = \nabla f(x_k)$, $H_k = \nabla^2 f(x_k)$ and $\|g_k\| > \varepsilon_g$, the MINRES solver
`NewtonMR.subsolve H_k g_k (θ √ε_g)` (`Numlib.Optimization.NewtonMR.Subsolver`) returns an inexact
solution $d_k$ (SOL), followed by the largest step $\alpha_k \in (0, 1]$ satisfying the Armijo
condition (17), or a nonpositive curvature direction (NPC), followed by the largest step
$\alpha_k > 0$ satisfying (17). Algorithm 4 stops when $\|g_k\| \le \varepsilon_g$. Algorithm 5
instead runs MINRES on $(H_k + \frac{\varepsilon_H}{2} I, \tilde g, 0)$ for a random unit vector
$\tilde g$: an NPC output is normalized, oriented against $g_k$, and followed by the largest step
satisfying (21); a SOL output stops the method.

This module defines the methods and proves the per-iteration estimates: the descent inequality of
Corollary 3, the step-size bound of Lemma 7, and the decrease Lemmas 8, 9 and 10. This variant of
Newton-MR decreases $f$ itself; the variant of [roosta2022newton], which decreases
$\frac12\|\nabla f\|^2$, is `Numlib.Optimization.NewtonMR.Basic`.

## Main definitions

* `NewtonMR.NonconvexParams`, `NewtonMR.NonconvexParams.Valid`: tolerances, inexactness parameter,
  line-search parameters.
* `NewtonMR.largestStep`: the largest step satisfying an acceptance condition.
* `NewtonMR.IsCurvatureDecrease`: the line-search condition (21).
* `NewtonMR.c0` … `NewtonMR.c4`: the constants of Lemmas 7–10.
* `NewtonMR.firstOrderStep`, `NewtonMR.runFirstOrder`: Algorithm 4.
* `NewtonMR.secondOrderDirection`, `NewtonMR.secondOrderStep`, `NewtonMR.runSecondOrder`:
  Algorithm 5, driven by a sequence of unit vectors.
* `NewtonMR.NonconvexAssumptions`: Assumptions 1–4 of [liu2023newton] on the sublevel set.

## Main results

* `NewtonMR.largestStep_spec`: the largest step is attained.
* `NewtonMR.le_add_inner_of_mem_krylov`: Corollary 3.
* `NewtonMR.norm_sol_ge_of_le`, `NewtonMR.norm_sol_ge`: Lemma 7.
* `NewtonMR.decrease_sol_of_le`, `NewtonMR.decrease_sol`, `NewtonMR.decrease_npc`,
  `NewtonMR.decrease_secondOrder`: Lemmas 8–10.
* `NewtonMR.secondOrderDirection_spec`, `NewtonMR.secondOrderDirection_eq_none`: the direction of
  Algorithm 5 and the certificate of its termination.

## Implementation notes

* **Step sizes.** The analysis of [liu2023newton] uses the *largest* step satisfying the line-search
  condition, and so does this module: `NewtonMR.largestStep` is the supremum of the accepted
  steps, attained because $f$ is continuous and bounded below. Algorithms 2 and 3 (backtracking,
  forward tracking) need not return the largest step.
* **Smoothness.** $f$ is $C^2$ on all of $E$ with $\nabla^2 f$ $L_H$-Lipschitz on $E$
  (`IteratedFDerivLipschitzOn f 2 L_H Set.univ`), as in Assumption 2: forward tracking makes the
  trial points unbounded, so the Lipschitz condition is not restricted to a neighbourhood of the
  sublevel set as in `Numlib.Optimization.NewtonCG`.
* **Assumptions 1, 3, 4** are stated pointwise on the sublevel set $\{f \le f(x_0)\}$, which
  contains every iterate. Assumption 4 is about the solver's output only, so it is a statement
  about the point, not the run.
* The analytic cores of the lemmas (`NewtonMR.norm_ge_of_sol`, `NewtonMR.decrease_sol_of`,
  `NewtonMR.decrease_npc_of`, `NewtonMR.decrease_secondOrder_of`) take the properties of the
  direction as hypotheses.
* Relation to the source (classified in `NumlibSurface.Papers.LiuRoostaNewtonMR`): $c_0$ is the
  value derived in the proof of Lemma 7, $c_4 > 0$, and the proof of Corollary 3 uses the cubic
  term $\frac{L_H}{6}\|d\|^3$.
* The gradient is `gradient f x` and the Hessian `Optimization.hessianOperator f x`.
-/

open Set Krylov
open scoped RealInnerProductSpace

namespace NewtonMR

/-! ### Parameters and step sizes -/

/-- The parameters of Algorithms 4 and 5 of [liu2023newton]: the tolerances $\varepsilon_g$ and
$\varepsilon_H$, the inexactness parameter $\theta$ (the solver tolerance is
$\eta = \theta\sqrt{\varepsilon_g}$, `NewtonMR.NonconvexParams.η`), and the line-search parameters
$\rho_S$ of the Armijo condition (17) for SOL steps, $\rho_N$ of (17) for NPC steps and $\rho_C$ of
(21). The paper uses one symbol $\rho$ for the three. The conditions on them are
`NewtonMR.NonconvexParams.Valid`. -/
structure NonconvexParams where
  /-- The first-order tolerance $\varepsilon_g$. -/
  εg : ℝ
  /-- The second-order tolerance $\varepsilon_H$. -/
  εH : ℝ
  /-- The inexactness parameter $\theta$. -/
  θ : ℝ
  /-- The Armijo parameter $\rho$ of (17) for SOL directions. -/
  ρS : ℝ
  /-- The Armijo parameter $\rho$ of (17) for NPC directions. -/
  ρN : ℝ
  /-- The parameter $\rho$ of the line-search condition (21). -/
  ρC : ℝ

/-- The parameters of Algorithms 4 and 5 of [liu2023newton] are **valid** if
$\varepsilon_g, \varepsilon_H \in (0, 1]$, $\theta > 0$, $\rho_S \in (0, \frac12)$ and
$\rho_N, \rho_C \in (0, 1)$. -/
structure NonconvexParams.Valid (P : NonconvexParams) : Prop where
  /-- $\varepsilon_g > 0$. -/
  εg_pos : 0 < P.εg
  /-- $\varepsilon_g \le 1$. -/
  εg_le_one : P.εg ≤ 1
  /-- $\varepsilon_H > 0$. -/
  εH_pos : 0 < P.εH
  /-- $\varepsilon_H \le 1$. -/
  εH_le_one : P.εH ≤ 1
  /-- $\theta > 0$. -/
  θ_pos : 0 < P.θ
  /-- $\rho_S > 0$. -/
  ρS_pos : 0 < P.ρS
  /-- $\rho_S < \frac12$. -/
  ρS_lt_half : P.ρS < 1 / 2
  /-- $\rho_N > 0$. -/
  ρN_pos : 0 < P.ρN
  /-- $\rho_N < 1$. -/
  ρN_lt_one : P.ρN < 1
  /-- $\rho_C > 0$. -/
  ρC_pos : 0 < P.ρC
  /-- $\rho_C < 1$. -/
  ρC_lt_one : P.ρC < 1

/-- The tolerance $\eta = \theta\sqrt{\varepsilon_g}$ of the inexactness condition (6) used by
Algorithms 4 and 5 of [liu2023newton]. -/
noncomputable def NonconvexParams.η (P : NonconvexParams) : ℝ := P.θ * Real.sqrt P.εg

/-- $\eta = \theta\sqrt{\varepsilon_g}$, by definition. -/
theorem NonconvexParams.η_def (P : NonconvexParams) : P.η = P.θ * Real.sqrt P.εg := rfl

/-- For valid parameters, $\eta > 0$. -/
theorem NonconvexParams.Valid.η_pos {P : NonconvexParams} (hP : P.Valid) : 0 < P.η :=
  mul_pos hP.θ_pos (Real.sqrt_pos.2 hP.εg_pos)

/-- The **largest step** satisfying an acceptance condition: the supremum
$\sup\{\alpha > 0 \mid \mathrm{accept}(\alpha)\}$ (`sSup`, so $0$ if the set is empty or
unbounded). The analysis of [liu2023newton] uses the largest step satisfying the line-search
condition; `NewtonMR.largestStep_spec` gives conditions under which it is attained. -/
noncomputable def largestStep (accept : ℝ → Prop) : ℝ := sSup {α | 0 < α ∧ accept α}

/-- **The largest step is attained.** If some $\alpha_0 > 0$ is accepted, the accepted positive
steps are bounded above, and $\{\alpha \ge \alpha_0 \mid \mathrm{accept}(\alpha)\}$ is closed, then
`NewtonMR.largestStep accept` is accepted, is at least $\alpha_0$ (so positive), and is at least
every accepted $\alpha > 0$. -/
theorem largestStep_spec {accept : ℝ → Prop} {α₀ : ℝ} (h0 : 0 < α₀) (hacc : accept α₀)
    (hbdd : BddAbove {α | 0 < α ∧ accept α}) (hclosed : IsClosed {α | α₀ ≤ α ∧ accept α}) :
    accept (largestStep accept) ∧ α₀ ≤ largestStep accept ∧
      ∀ α, 0 < α → accept α → α ≤ largestStep accept := by
  set S := {α | 0 < α ∧ accept α}
  set T := {α | α₀ ≤ α ∧ accept α}
  have hTne : T.Nonempty := ⟨α₀, le_rfl, hacc⟩
  have hTS : T ⊆ S := fun α hα => ⟨h0.trans_le hα.1, hα.2⟩
  have hbddT : BddAbove T := hbdd.mono hTS
  have hle : ∀ α, 0 < α → accept α → α ≤ sSup T := fun α hα ha => by
    rcases le_total α₀ α with h | h
    · exact le_csSup hbddT ⟨h, ha⟩
    · exact h.trans (le_csSup hbddT ⟨le_rfl, hacc⟩)
  have heq : largestStep accept = sSup T :=
    le_antisymm (csSup_le ⟨α₀, h0, hacc⟩ fun α hα => hle α hα.1 hα.2)
      (csSup_le_csSup hbdd hTne hTS)
  have hmem : sSup T ∈ T := hclosed.csSup_mem hTne hbddT
  rw [heq]
  exact ⟨hmem.2, hmem.1, hle⟩

section Conditions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The line-search condition (21) of [liu2023newton] for the second-order steps of Algorithm 5:
the step $\alpha$ along $d$ at $x$ satisfies
$$f(x + \alpha d) \le f(x) + \frac12\rho\alpha^2\langle \nabla^2 f(x) d, d\rangle.$$ -/
def IsCurvatureDecrease (f : E → ℝ) (ρ : ℝ) (x d : E) (α : ℝ) : Prop :=
  f (x + α • d) ≤ f x + 1 / 2 * ρ * α ^ 2 * ⟪Optimization.hessianOperator f x d, d⟫

end Conditions

/-! ### Taylor bounds and Corollary 3 -/

section Taylor

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {f : E → ℝ} {LH : ℝ}

/-- The cubic upper bound along a ray. If $f$ is $C^2$ with $L_H$-Lipschitz Hessian, then for
$\alpha \ge 0$,
$$f(x + \alpha d) \le f(x) + \alpha\langle \nabla f(x), d\rangle + \frac{\alpha^2}{2}
\langle \nabla^2 f(x) d, d\rangle + \frac{L_H}{6}\alpha^3\|d\|^3.$$ -/
theorem le_add_smul_cubic (hf : ContDiff ℝ 2 f) (hL : IteratedFDerivLipschitzOn f 2 LH univ)
    (x d : E) {α : ℝ} (hα : 0 ≤ α) :
    f (x + α • d) ≤ f x + α * ⟪gradient f x, d⟫ +
      α ^ 2 / 2 * ⟪Optimization.hessianOperator f x d, d⟫ + LH / 6 * α ^ 3 * ‖d‖ ^ 3 := by
  have h := LineSearch.le_add_inner_add_hessian_add_cube convex_univ
    (fun y _ => hf.contDiffAt) hL (mem_univ x) (mem_univ (x + α • d))
  rw [map_smul, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right, norm_smul,
    Real.norm_of_nonneg hα] at h
  calc _ ≤ _ := h
    _ = _ := by ring

/-- The cubic lower bound. If $f$ is $C^2$ with $L_H$-Lipschitz Hessian, then
$$f(x + d) \ge f(x) + \langle \nabla f(x), d\rangle + \frac12\langle \nabla^2 f(x) d, d\rangle
- \frac{L_H}{6}\|d\|^3.$$ -/
theorem add_inner_add_hessian_sub_cube_le (hf : ContDiff ℝ 2 f)
    (hL : IteratedFDerivLipschitzOn f 2 LH univ) (x d : E) :
    f x + ⟪gradient f x, d⟫ + 1 / 2 * ⟪Optimization.hessianOperator f x d, d⟫ -
      LH / 6 * ‖d‖ ^ 3 ≤ f (x + d) := by
  have h := taylorPolynomial_sub_le_of_lipschitz (p := 2) convex_univ
    (by simpa using fun y (_ : y ∈ univ) => hf.contDiffAt) hL (mem_univ x) (mem_univ (x + d))
    le_rfl
  rw [Optimization.taylorPolynomial_two_eq_quadModel hf.contDiffAt, Subproblem.quadModel_def] at h
  rw [real_inner_comm d (Optimization.hessianOperator f x d)]
  refine le_trans (le_of_eq ?_) h
  simp only [Nat.factorial]
  push_cast
  ring

/-- **Corollary 3 of [liu2023newton].** Let $f$ be $C^2$ with $L_H$-Lipschitz Hessian,
$x \in E$, $H = \nabla^2 f(x)$, $g = \nabla f(x)$, and $\sigma > 0$ with
$\langle H z, z\rangle \ge \sigma\|z\|^2$ on $\mathcal{K}_t(H, g)$. Then for every
$d \in \mathcal{K}_t(H, g)$ with $L_H\|d\| \le 2\sigma$ (that is $\|d\| \le 2\sigma/L_H$, no
bound if $L_H = 0$),
$$f(x + d) \ge f(x) + \langle g, d\rangle + \frac\sigma2\|d\|^2 - \frac{L_H}{6}\|d\|^3
\ge f(x) + \langle g, d\rangle.$$
The proof in the source has $\frac{L_H}{4}$ in place of $\frac{L_H}{6}$. -/
theorem le_add_inner_of_mem_krylov (hf : ContDiff ℝ 2 f)
    (hL : IteratedFDerivLipschitzOn f 2 LH univ) {x : E} {t : ℕ} {σ : ℝ}
    (hσ0 : 0 < σ)
    (hσ : ∀ z ∈ subspace (Optimization.hessianOperator f x : E →ₗ[ℝ] E) (gradient f x) t,
      σ * ‖z‖ ^ 2 ≤ ⟪Optimization.hessianOperator f x z, z⟫)
    {d : E} (hd : d ∈ subspace (Optimization.hessianOperator f x : E →ₗ[ℝ] E) (gradient f x) t)
    (hLd : LH * ‖d‖ ≤ 2 * σ) :
    f x + ⟪gradient f x, d⟫ + σ / 2 * ‖d‖ ^ 2 - LH / 6 * ‖d‖ ^ 3 ≤ f (x + d) ∧
      f x + ⟪gradient f x, d⟫ ≤ f (x + d) := by
  have h1 := add_inner_add_hessian_sub_cube_le hf hL x d
  have h2 := hσ d hd
  have hfirst : f x + ⟪gradient f x, d⟫ + σ / 2 * ‖d‖ ^ 2 - LH / 6 * ‖d‖ ^ 3 ≤ f (x + d) := by
    linarith
  refine ⟨hfirst, ?_⟩
  have : LH / 6 * ‖d‖ ^ 3 ≤ σ / 2 * ‖d‖ ^ 2 := by
    have h3 : LH / 6 * ‖d‖ ^ 3 = (LH * ‖d‖) * (‖d‖ ^ 2 / 6) := by ring
    rw [h3]
    calc (LH * ‖d‖) * (‖d‖ ^ 2 / 6) ≤ (2 * σ) * (‖d‖ ^ 2 / 6) := by gcongr
      _ ≤ σ / 2 * ‖d‖ ^ 2 := by nlinarith [sq_nonneg ‖d‖]
  linarith

end Taylor

/-! ### Step sizes along the directions of the solver -/

section Steps

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {f : E → ℝ} {LH : ℝ}

local notation "∇²" => Optimization.hessianOperator

/-- The Armijo condition (17) in terms of the gradient. -/
theorem armijo_iff {ρ : ℝ} {x d : E} {α : ℝ} :
    LineSearch.Armijo f (fderiv ℝ f) ρ x d α ↔ f (x + α • d) ≤ f x + ρ * α * ⟪gradient f x, d⟫ := by
  rw [LineSearch.Armijo, LineSearch.fderiv_apply_eq_inner_gradient]

/-- The steps satisfying the Armijo condition (17) form a closed set. -/
theorem isClosed_armijo (hf : Continuous f) (ρ : ℝ) (x d : E) :
    IsClosed {α | LineSearch.Armijo f (fderiv ℝ f) ρ x d α} := by
  simp only [armijo_iff]
  exact isClosed_le (hf.comp (by fun_prop)) (by fun_prop)

/-- The steps satisfying the line-search condition (21) form a closed set. -/
theorem isClosed_isCurvatureDecrease (hf : Continuous f) (ρ : ℝ) (x d : E) :
    IsClosed {α | IsCurvatureDecrease f ρ x d α} :=
  isClosed_le (hf.comp (by fun_prop)) (by fun_prop)

/-- $x^{3/2} = x\sqrt x$ for $x \ge 0$. -/
theorem rpow_three_halves {x : ℝ} (hx : 0 ≤ x) : x ^ (3 / 2 : ℝ) = x * Real.sqrt x := by
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add' hx (by norm_num), Real.rpow_one,
    Real.sqrt_eq_rpow]

/-- **A short SOL step satisfies (17).** Let $f$ be $C^2$ with $L_H$-Lipschitz Hessian, $\rho <
\frac12$, $\sigma \ge 0$, and let $d$ satisfy $\langle g, d\rangle + \langle H d, d\rangle \le 0$
(Lemma 13 of [liu2023newton]) and $\langle H d, d\rangle \ge \sigma\|d\|^2$ (Assumption 3). Then
every $\alpha \in [0, 1]$ with $\alpha^2 L_H\|d\| \le 3\sigma(1 - 2\rho)$ satisfies the Armijo
condition (17) with parameter $\rho$. -/
theorem armijo_of_sol (hf : ContDiff ℝ 2 f) (hL : IteratedFDerivLipschitzOn f 2 LH univ)
    {x d : E} {ρ σ α : ℝ} (hρ : ρ < 1 / 2) (hσ : 0 ≤ σ)
    (h13 : ⟪gradient f x, d⟫ + ⟪∇² f x d, d⟫ ≤ 0) (hσd : σ * ‖d‖ ^ 2 ≤ ⟪∇² f x d, d⟫)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hα : α ^ 2 * (LH * ‖d‖) ≤ 3 * σ * (1 - 2 * ρ)) :
    LineSearch.Armijo f (fderiv ℝ f) ρ x d α := by
  rw [armijo_iff]
  have hc := le_add_smul_cubic hf hL x d hα0
  set G := ⟪gradient f x, d⟫
  set q := ⟪∇² f x d, d⟫
  set n := ‖d‖
  have hq0 : 0 ≤ q := (by positivity : 0 ≤ σ * n ^ 2).trans hσd
  have h1 : α ^ 2 / 2 * q ≤ α / 2 * q := by
    have : α ^ 2 ≤ α := by nlinarith
    nlinarith
  have h2 : LH / 6 * α ^ 3 * n ^ 3 ≤ α * n ^ 2 / 6 * (3 * σ * (1 - 2 * ρ)) := by
    rw [show LH / 6 * α ^ 3 * n ^ 3 = α * n ^ 2 / 6 * (α ^ 2 * (LH * n)) by ring]
    exact mul_le_mul_of_nonneg_left hα (by positivity)
  have h3 : α * (1 - ρ) * G ≤ α * (1 - ρ) * (-q) :=
    mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hα0 (by linarith))
  have h4 : α * (1 - 2 * ρ) / 2 * (σ * n ^ 2 - q) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (div_nonneg (mul_nonneg hα0 (by linarith)) (by norm_num))
      (by linarith)
  nlinarith

/-- **The SOL step of Algorithm 4** (the step-size part of Lemma 8 of [liu2023newton]). Under the
hypotheses of `NewtonMR.armijo_of_sol`, with $L_H > 0$, $\rho \in (0, \frac12)$, $\sigma > 0$ and
$d \ne 0$, let $\alpha$ be the largest step in $(0, 1]$ satisfying (17) and
$\delta = 3\sigma(1 - 2\rho)/L_H$. Then $\alpha$ satisfies (17), and either $\|d\| \ge \delta$ and
$f(x + \alpha d) \le f(x) - \rho\sigma\delta^2$, or $\alpha = 1$ and
$f(x + d) \le f(x) - \rho\sigma\|d\|^2$. -/
theorem decrease_sol_of (hf : ContDiff ℝ 2 f) (hL : IteratedFDerivLipschitzOn f 2 LH univ)
    (hLH : 0 < LH) {x d : E} {ρ σ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ < 1 / 2) (hσ : 0 < σ) (hd0 : d ≠ 0)
    (h13 : ⟪gradient f x, d⟫ + ⟪∇² f x d, d⟫ ≤ 0) (hσd : σ * ‖d‖ ^ 2 ≤ ⟪∇² f x d, d⟫) :
    LineSearch.Armijo f (fderiv ℝ f) ρ x d
        (largestStep fun α => α ≤ 1 ∧ LineSearch.Armijo f (fderiv ℝ f) ρ x d α) ∧
      ((3 * σ * (1 - 2 * ρ) / LH ≤ ‖d‖ ∧
        f (x + (largestStep fun α => α ≤ 1 ∧ LineSearch.Armijo f (fderiv ℝ f) ρ x d α) • d) ≤
          f x - ρ * σ * (3 * σ * (1 - 2 * ρ) / LH) ^ 2) ∨
      ((largestStep fun α => α ≤ 1 ∧ LineSearch.Armijo f (fderiv ℝ f) ρ x d α) = 1 ∧
        f (x + d) ≤ f x - ρ * σ * ‖d‖ ^ 2)) := by
  set α := largestStep fun α => α ≤ 1 ∧ LineSearch.Armijo f (fderiv ℝ f) ρ x d α with hαdef
  set n := ‖d‖ with hn
  have hn0 : 0 < n := norm_pos_iff.2 hd0
  set δ := 3 * σ * (1 - 2 * ρ) / LH with hδ
  have hc : 0 < 3 * σ * (1 - 2 * ρ) := mul_pos (mul_pos (by norm_num) hσ) (by linarith)
  have hδ0 : 0 < δ := div_pos hc hLH
  have hacc : ∀ β, 0 < β → β ≤ 1 → β ^ 2 * (LH * n) ≤ 3 * σ * (1 - 2 * ρ) →
      β ≤ 1 ∧ LineSearch.Armijo f (fderiv ℝ f) ρ x d β := fun β hβ0 hβ1 hβ =>
    ⟨hβ1, armijo_of_sol hf hL hρ hσ.le h13 hσd hβ0.le hβ1 hβ⟩
  have hbdd : BddAbove {α | 0 < α ∧ α ≤ 1 ∧ LineSearch.Armijo f (fderiv ℝ f) ρ x d α} :=
    ⟨1, fun α hα => hα.2.1⟩
  have hclosed : ∀ β, IsClosed {α | β ≤ α ∧ α ≤ 1 ∧ LineSearch.Armijo f (fderiv ℝ f) ρ x d α} :=
    fun β => isClosed_Ici.inter (isClosed_Iic.inter (isClosed_armijo hf.continuous ρ x d))
  -- the step $\beta = \min\{1, \sqrt{\delta/n}\}$ is accepted
  set β := min 1 (Real.sqrt (δ / n)) with hβ
  have hβ0 : 0 < β := lt_min one_pos (Real.sqrt_pos.2 (div_pos hδ0 hn0))
  have hβsq : β ^ 2 * (LH * n) ≤ 3 * σ * (1 - 2 * ρ) := by
    have h1 : β ^ 2 ≤ δ / n := by
      calc β ^ 2 ≤ Real.sqrt (δ / n) ^ 2 := by gcongr; exact min_le_right _ _
        _ = δ / n := Real.sq_sqrt (div_pos hδ0 hn0).le
    calc β ^ 2 * (LH * n) ≤ δ / n * (LH * n) := by gcongr
      _ = 3 * σ * (1 - 2 * ρ) := by rw [hδ]; field_simp
  obtain ⟨⟨hα1, harm⟩, hβα, -⟩ := largestStep_spec hβ0 (hacc β hβ0 (min_le_left _ _) hβsq) hbdd
    (hclosed β)
  have hα0 : 0 < α := hβ0.trans_le hβα
  refine ⟨harm, ?_⟩
  have hdec : f (x + α • d) ≤ f x - ρ * σ * (α * n ^ 2) := by
    rw [armijo_iff] at harm
    have : α * ⟪gradient f x, d⟫ ≤ -(α * (σ * n ^ 2)) := by
      rw [← mul_neg]; exact mul_le_mul_of_nonneg_left (by linarith) hα0.le
    nlinarith
  by_cases hnδ : δ ≤ n
  · refine Or.inl ⟨hnδ, hdec.trans ?_⟩
    have hle : δ ^ 2 ≤ α * n ^ 2 := by
      have hβe : β = Real.sqrt (δ / n) :=
        min_eq_right (Real.sqrt_le_one.2 ((div_le_one hn0).2 hnδ))
      have hsq : (δ ^ 2) ^ 2 ≤ (β * n ^ 2) ^ 2 := by
        rw [mul_pow, hβe, Real.sq_sqrt (div_pos hδ0 hn0).le]
        have : δ ^ 3 ≤ n ^ 3 := by gcongr
        have : δ / n * (n ^ 2) ^ 2 = δ * n ^ 3 := by field_simp
        nlinarith
      have := le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq
      nlinarith
    have : 0 ≤ ρ * σ := by positivity
    nlinarith
  · refine Or.inr ?_
    have hβ1 : β = 1 := min_eq_left (Real.one_le_sqrt.2 ((one_le_div hn0).2 (by linarith)))
    have hα1' : α = 1 := le_antisymm hα1 (hβ1 ▸ hβα)
    refine ⟨hα1', ?_⟩
    simpa [hα1'] using hdec

/-- **The NPC step of Algorithm 4** (the step-size part of Lemma 9 of [liu2023newton]). Let $f$
be $C^2$ with $L_H$-Lipschitz Hessian, $L_H > 0$, $f \ge f_{low}$, $\rho \in (0, 1)$, and let
$d \ne 0$ satisfy $\langle g, d\rangle = -\|d\|^2$ and $\langle H d, d\rangle \le 0$. Then the
largest step $\alpha > 0$ satisfying (17) exists, and
$$f(x + \alpha d) \le f(x) - \rho\sqrt{6(1 - \rho)/L_H}\,\|d\|^{3/2}.$$
Only $\langle H d, d\rangle \le 0$ is used, so zero curvature suffices. -/
theorem decrease_npc_of (hf : ContDiff ℝ 2 f) (hL : IteratedFDerivLipschitzOn f 2 LH univ)
    (hLH : 0 < LH) {flow : ℝ} (hflow : ∀ y, flow ≤ f y) {x d : E} {ρ : ℝ} (hρ0 : 0 < ρ)
    (hρ1 : ρ < 1) (hd0 : d ≠ 0) (hdg : ⟪gradient f x, d⟫ = -‖d‖ ^ 2)
    (hHd : ⟪∇² f x d, d⟫ ≤ 0) :
    LineSearch.Armijo f (fderiv ℝ f) ρ x d (largestStep (LineSearch.Armijo f (fderiv ℝ f) ρ x d)) ∧
      f (x + largestStep (LineSearch.Armijo f (fderiv ℝ f) ρ x d) • d) ≤
        f x - ρ * Real.sqrt (6 * (1 - ρ) / LH) * ‖d‖ ^ (3 / 2 : ℝ) := by
  set α := largestStep (LineSearch.Armijo f (fderiv ℝ f) ρ x d)
  set n := ‖d‖ with hn
  have hn0 : 0 < n := norm_pos_iff.2 hd0
  have hacc : ∀ β, 0 ≤ β → β ^ 2 * (LH * n) ≤ 6 * (1 - ρ) →
      LineSearch.Armijo f (fderiv ℝ f) ρ x d β := fun β hβ0 hβ => by
    rw [armijo_iff, hdg]
    have hc := le_add_smul_cubic hf hL x d hβ0
    rw [hdg] at hc
    have h2 : LH / 6 * β ^ 3 * n ^ 3 ≤ β * n ^ 2 / 6 * (6 * (1 - ρ)) := by
      rw [show LH / 6 * β ^ 3 * n ^ 3 = β * n ^ 2 / 6 * (β ^ 2 * (LH * n)) by ring]
      exact mul_le_mul_of_nonneg_left hβ (by positivity)
    have h1 : β ^ 2 / 2 * ⟪∇² f x d, d⟫ ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hHd
    nlinarith
  have hbdd : BddAbove {α | 0 < α ∧ LineSearch.Armijo f (fderiv ℝ f) ρ x d α} := by
    refine ⟨(f x - flow) / (ρ * n ^ 2), fun α ⟨hα0, hα⟩ => ?_⟩
    rw [armijo_iff, hdg] at hα
    have := hflow (x + α • d)
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  set a := Real.sqrt (6 * (1 - ρ) / (LH * n)) with ha
  have hpos : 0 < 6 * (1 - ρ) / (LH * n) := div_pos (by linarith) (by positivity)
  have ha0 : 0 < a := Real.sqrt_pos.2 hpos
  have hasq : a ^ 2 * (LH * n) = 6 * (1 - ρ) := by
    rw [ha, Real.sq_sqrt hpos.le]; field_simp
  obtain ⟨harm, haα, -⟩ := largestStep_spec ha0 (hacc a ha0.le hasq.le) hbdd
    (isClosed_Ici.inter (isClosed_armijo hf.continuous ρ x d))
  refine ⟨harm, ?_⟩
  rw [armijo_iff, hdg] at harm
  have hkey : a * n ^ 2 = Real.sqrt (6 * (1 - ρ) / LH) * n ^ (3 / 2 : ℝ) := by
    rw [rpow_three_halves hn0.le, ha, show 6 * (1 - ρ) / (LH * n) = 6 * (1 - ρ) / LH / n by
      field_simp, Real.sqrt_div' _ hn0.le]
    have hs : Real.sqrt n ^ 2 = n := Real.sq_sqrt hn0.le
    have hs0 : 0 < Real.sqrt n := Real.sqrt_pos.2 hn0
    field_simp
    nlinarith
  have : ρ * (a * n ^ 2) ≤ ρ * (α * n ^ 2) := by gcongr
  nlinarith

/-- **The step of Algorithm 5 along a direction of negative curvature** (the step-size part of
Lemma 10 of [liu2023newton]). Let $f$ be $C^2$ with $L_H$-Lipschitz Hessian, $L_H > 0$,
$f \ge f_{low}$, $\rho \in (0, 1)$, $\varepsilon_H > 0$, and let $\|d\| = 1$,
$\langle g, d\rangle \le 0$ and $\langle H d, d\rangle \le -\varepsilon_H/2$. Then the largest step
$\alpha > 0$ satisfying (21) exists, $\alpha \ge 3(1 - \rho)\varepsilon_H/(2L_H)$, and
$$f(x + \alpha d) \le f(x) - \frac{9\rho(1 - \rho)^2}{16L_H^2}\varepsilon_H^3.$$ -/
theorem decrease_secondOrder_of (hf : ContDiff ℝ 2 f)
    (hL : IteratedFDerivLipschitzOn f 2 LH univ) (hLH : 0 < LH) {flow : ℝ}
    (hflow : ∀ y, flow ≤ f y) {x d : E} {ρ εH : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hεH : 0 < εH)
    (hd1 : ‖d‖ = 1) (hdg : ⟪gradient f x, d⟫ ≤ 0) (hHd : ⟪∇² f x d, d⟫ ≤ -(εH / 2)) :
    IsCurvatureDecrease f ρ x d (largestStep (IsCurvatureDecrease f ρ x d)) ∧
      3 * (1 - ρ) * εH / (2 * LH) ≤ largestStep (IsCurvatureDecrease f ρ x d) ∧
      f (x + largestStep (IsCurvatureDecrease f ρ x d) • d) ≤
        f x - 9 * ρ * (1 - ρ) ^ 2 / (16 * LH ^ 2) * εH ^ 3 := by
  set α := largestStep (IsCurvatureDecrease f ρ x d)
  set q := ⟪∇² f x d, d⟫
  set a := 3 * (1 - ρ) * εH / (2 * LH) with ha
  have ha0 : 0 < a := div_pos (mul_pos (mul_pos (by norm_num) (by linarith)) hεH) (by positivity)
  have hacc : ∀ β, 0 ≤ β → β ≤ a → IsCurvatureDecrease f ρ x d β := fun β hβ0 hβ => by
    have hc := le_add_smul_cubic hf hL x d hβ0
    rw [hd1] at hc
    unfold IsCurvatureDecrease
    have hLβ : LH * β ≤ 3 * (1 - ρ) * εH / 2 := by
      rw [ha, le_div_iff₀ (by positivity)] at hβ
      nlinarith
    have h1 : β * ⟪gradient f x, d⟫ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hβ0 hdg
    have h2 : (1 - ρ) / 2 * β ^ 2 * q ≤ (1 - ρ) / 2 * β ^ 2 * (-(εH / 2)) :=
      mul_le_mul_of_nonneg_left hHd (mul_nonneg (div_nonneg (by linarith) (by norm_num))
        (sq_nonneg β))
    have h3 : LH / 6 * β ^ 3 ≤ β ^ 2 / 6 * (3 * (1 - ρ) * εH / 2) := by
      rw [show LH / 6 * β ^ 3 = β ^ 2 / 6 * (LH * β) by ring]
      exact mul_le_mul_of_nonneg_left hLβ (by positivity)
    nlinarith
  have hbdd : BddAbove {α | 0 < α ∧ IsCurvatureDecrease f ρ x d α} := by
    refine ⟨1 + 4 * (f x - flow) / (ρ * εH), fun α ⟨hα0, hα⟩ => ?_⟩
    unfold IsCurvatureDecrease at hα
    have hfl := hflow (x + α • d)
    have hq : 1 / 2 * ρ * α ^ 2 * q ≤ 1 / 2 * ρ * α ^ 2 * (-(εH / 2)) :=
      mul_le_mul_of_nonneg_left hHd (by positivity)
    have hsq : α ^ 2 ≤ 4 * (f x - flow) / (ρ * εH) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    have hnn : 0 ≤ 4 * (f x - flow) / (ρ * εH) := by
      have := hflow x
      apply div_nonneg <;> nlinarith
    rcases le_total α 1 with h | h
    · linarith
    · nlinarith
  obtain ⟨hdec, haα, -⟩ := largestStep_spec ha0 (hacc a ha0.le le_rfl) hbdd
    (isClosed_Ici.inter (isClosed_isCurvatureDecrease hf.continuous ρ x d))
  refine ⟨hdec, haα, ?_⟩
  have hdec' : f (x + α • d) ≤ f x + 1 / 2 * ρ * α ^ 2 * q := hdec
  have hq : 1 / 2 * ρ * α ^ 2 * q ≤ 1 / 2 * ρ * α ^ 2 * (-(εH / 2)) :=
    mul_le_mul_of_nonneg_left hHd (by positivity)
  have ha2 : a ^ 2 ≤ α ^ 2 := by gcongr
  have hval : ρ * εH / 4 * a ^ 2 = 9 * ρ * (1 - ρ) ^ 2 / (16 * LH ^ 2) * εH ^ 3 := by
    rw [ha]; field_simp; ring
  have : ρ * εH / 4 * a ^ 2 ≤ ρ * εH / 4 * α ^ 2 := by gcongr
  nlinarith

end Steps

/-! ### The constants of Lemmas 7–10 -/

section Constants

/-- The constant $c_0 = \frac{2\sigma}{\theta L_g + \sqrt{\theta^2 L_g^2 + 2\sigma^2 L_H}}$ of
Lemma 7 of [liu2023newton], the value derived in its proof (the statement prints
$\frac{2\sigma}{\theta^2 L_g^2 + \sqrt{\theta L_g + 2\sigma^2 L_H}}$). -/
noncomputable def c0 (P : NonconvexParams) (Lg LH σ : ℝ) : ℝ :=
  2 * σ / (P.θ * Lg + Real.sqrt (P.θ ^ 2 * Lg ^ 2 + 2 * σ ^ 2 * LH))

/-- The constant $c_1 = \rho\sigma\big(\frac{3\sigma(1 - 2\rho)}{L_H}\big)^2$ of Lemma 8 of
[liu2023newton], with $\rho = \rho_S$. -/
noncomputable def c1 (P : NonconvexParams) (LH σ : ℝ) : ℝ :=
  P.ρS * σ * (3 * σ * (1 - 2 * P.ρS) / LH) ^ 2

/-- The constant $c_2 = \rho\sigma c_0^2$ of Lemma 8 of [liu2023newton], with $\rho = \rho_S$. -/
noncomputable def c2 (P : NonconvexParams) (Lg LH σ : ℝ) : ℝ := P.ρS * σ * c0 P Lg LH σ ^ 2

/-- The constant $c_3 = \rho\omega^{3/2}\sqrt{6(1 - \rho)/L_H}$ of Lemma 9 of [liu2023newton], with
$\rho = \rho_N$. -/
noncomputable def c3 (P : NonconvexParams) (LH ω : ℝ) : ℝ :=
  P.ρN * ω ^ (3 / 2 : ℝ) * Real.sqrt (6 * (1 - P.ρN) / LH)

/-- The constant $c_4 = \frac{9\rho(1 - \rho)^2}{16L_H^2}$ of Lemma 10 of [liu2023newton], with
$\rho = \rho_C$ (the paper prints $c_4$ with a minus sign). -/
noncomputable def c4 (P : NonconvexParams) (LH : ℝ) : ℝ := 9 * P.ρC * (1 - P.ρC) ^ 2 / (16 * LH ^ 2)

variable {P : NonconvexParams} {Lg LH σ ω : ℝ}

/-- $c_0 > 0$. -/
theorem c0_pos (hP : P.Valid) (hLg : 0 ≤ Lg) (hLH : 0 < LH) (hσ : 0 < σ) : 0 < c0 P Lg LH σ :=
  div_pos (by positivity) (add_pos_of_nonneg_of_pos (mul_nonneg hP.θ_pos.le hLg)
    (Real.sqrt_pos.2 (by have := hP.θ_pos; positivity)))

/-- $c_0$ is the positive root of $\frac{L_H}{2}c^2 + \frac{\theta L_g}{\sigma}c = 1$. -/
theorem c0_spec (hP : P.Valid) (hLg : 0 ≤ Lg) (hLH : 0 < LH) (hσ : 0 < σ) :
    LH / 2 * c0 P Lg LH σ ^ 2 + P.θ * Lg / σ * c0 P Lg LH σ = 1 := by
  have hθ := hP.θ_pos
  set D := Real.sqrt (P.θ ^ 2 * Lg ^ 2 + 2 * σ ^ 2 * LH) with hD
  have hD0 : 0 < D := Real.sqrt_pos.2 (by positivity)
  have hD2 : D ^ 2 = P.θ ^ 2 * Lg ^ 2 + 2 * σ ^ 2 * LH := Real.sq_sqrt (by positivity)
  have hden : 0 < P.θ * Lg + D := by positivity
  rw [c0, ← hD]
  field_simp
  nlinarith [hD2]

/-- $c_1 > 0$. -/
theorem c1_pos (hP : P.Valid) (hLH : 0 < LH) (hσ : 0 < σ) : 0 < c1 P LH σ := by
  have := hP.ρS_pos; have : 0 < 1 - 2 * P.ρS := by linarith [hP.ρS_lt_half]
  unfold c1; positivity

/-- $c_2 > 0$. -/
theorem c2_pos (hP : P.Valid) (hLg : 0 ≤ Lg) (hLH : 0 < LH) (hσ : 0 < σ) :
    0 < c2 P Lg LH σ := by
  have := hP.ρS_pos; have := c0_pos hP hLg hLH hσ
  unfold c2; positivity

/-- $c_3 > 0$. -/
theorem c3_pos (hP : P.Valid) (hLH : 0 < LH) (hω : 0 < ω) : 0 < c3 P LH ω := by
  have := hP.ρN_pos; have : 0 < 1 - P.ρN := by linarith [hP.ρN_lt_one]
  unfold c3
  exact mul_pos (mul_pos hP.ρN_pos (Real.rpow_pos_of_pos hω _))
    (Real.sqrt_pos.2 (div_pos (by linarith) hLH))

/-- $c_4 > 0$. -/
theorem c4_pos (hP : P.Valid) (hLH : 0 < LH) : 0 < c4 P LH := by
  have := hP.ρC_pos; have : 0 < 1 - P.ρC := by linarith [hP.ρC_lt_one]
  unfold c4; positivity

end Constants

/-! ### Lemma 7 -/

section Lemma7

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {f : E → ℝ} {LH : ℝ}

/-- **Lemma 7 of [liu2023newton]**, analytic form. Let $f$ be $C^2$ with $L_H$-Lipschitz Hessian,
$L_H > 0$, $P$ valid, $\sigma > 0$, $L_g \ge 0$, $H = \nabla^2 f(x)$, $g = \nabla f(x)$, and let
$d \in E$ with residual $r = -g - H d$ satisfy $\sigma\|r\|^2 \le \langle H r, r\rangle$,
$\|H r\| \le \theta\sqrt{\varepsilon_g}\|H d\|$ and $\|H d\| \le L_g\|d\|$. Then
$$\|d\| \ge c_0\min\{\|\nabla f(x + d)\|/\sqrt{\varepsilon_g}, \sqrt{\varepsilon_g}\}.$$ -/
theorem norm_ge_of_sol {P : NonconvexParams} (hP : P.Valid) {Lg σ : ℝ} (hf : ContDiff ℝ 2 f)
    (hL : IteratedFDerivLipschitzOn f 2 LH univ) (hLH : 0 < LH) (hLg : 0 ≤ Lg) (hσ : 0 < σ)
    {x d : E}
    (hr : σ * ‖-gradient f x - Optimization.hessianOperator f x d‖ ^ 2 ≤
      ⟪Optimization.hessianOperator f x (-gradient f x - Optimization.hessianOperator f x d),
        -gradient f x - Optimization.hessianOperator f x d⟫)
    (hHr : ‖Optimization.hessianOperator f x
        (-gradient f x - Optimization.hessianOperator f x d)‖ ≤
      P.η * ‖Optimization.hessianOperator f x d‖)
    (hHd : ‖Optimization.hessianOperator f x d‖ ≤ Lg * ‖d‖) :
    c0 P Lg LH σ * min (‖gradient f (x + d)‖ / Real.sqrt P.εg) (Real.sqrt P.εg) ≤ ‖d‖ := by
  set H := Optimization.hessianOperator f x
  set r := -gradient f x - H d with hrdef
  set G := ‖gradient f (x + d)‖
  set n := ‖d‖
  set e := Real.sqrt P.εg with he
  have he0 : 0 < e := Real.sqrt_pos.2 hP.εg_pos
  have hθ := hP.θ_pos
  -- $\sigma\|r\| \le \|H r\|$
  have hσr : σ * ‖r‖ ≤ ‖H r‖ := by
    rcases (norm_nonneg r).eq_or_lt with h0 | h0
    · rw [← h0, mul_zero]; exact norm_nonneg _
    · have h1 : σ * ‖r‖ ^ 2 ≤ ‖H r‖ * ‖r‖ :=
        hr.trans ((real_inner_le_norm _ _))
      nlinarith
  -- the gradient bound
  have hgrad : G ≤ LH / 2 * n ^ 2 + P.θ * e * Lg / σ * n := by
    have h1 := LineSearch.norm_gradient_add_sub_sub_le convex_univ (fun y _ => hf.contDiffAt) hL
      (mem_univ x) (mem_univ (x + d))
    have h2 : gradient f (x + d) = (gradient f (x + d) - gradient f x - H d) - r := by
      rw [hrdef]; abel
    have h3 : ‖r‖ ≤ P.θ * e * Lg / σ * n := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hσ]
      have : ‖H r‖ ≤ P.θ * e * (Lg * n) := by
        calc ‖H r‖ ≤ P.η * ‖H d‖ := hHr
          _ ≤ P.η * (Lg * n) := by gcongr; exact hP.η_pos.le
          _ = _ := by rw [NonconvexParams.η_def]
      nlinarith
    calc G = ‖(gradient f (x + d) - gradient f x - H d) - r‖ := by rw [← h2]
      _ ≤ ‖gradient f (x + d) - gradient f x - H d‖ + ‖r‖ := norm_sub_le _ _
      _ ≤ _ := add_le_add h1 h3
  -- solve the quadratic inequality
  set c := c0 P Lg LH σ
  have hc0 : 0 < c := c0_pos hP hLg hLH hσ
  have hcs := c0_spec hP hLg hLH hσ
  set u := min (G / e) e
  have hu0 : 0 ≤ u := le_min (div_nonneg (norm_nonneg _) he0.le) he0.le
  have hue : u ≤ e := min_le_right _ _
  have huG : e * u ≤ G := by
    have := min_le_left (G / e) e
    rw [le_div_iff₀ he0] at this
    linarith
  by_contra hlt
  rw [not_le] at hlt
  have hn0 : 0 ≤ n := norm_nonneg _
  have hq1 : LH / 2 * n ^ 2 < LH / 2 * (c * u) ^ 2 := by
    have : n ^ 2 < (c * u) ^ 2 := by gcongr
    exact mul_lt_mul_of_pos_left this (by positivity)
  have hq2 : P.θ * e * Lg / σ * n ≤ P.θ * e * Lg / σ * (c * u) := by
    gcongr
  have hu2 : u ^ 2 ≤ e * u := by nlinarith
  have hfin : LH / 2 * (c * u) ^ 2 + P.θ * e * Lg / σ * (c * u) ≤ e * u := by
    have h1 : LH / 2 * (c * u) ^ 2 ≤ LH / 2 * c ^ 2 * (e * u) := by
      rw [mul_pow, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left hu2 (by positivity)
    have h2 : P.θ * e * Lg / σ * (c * u) = P.θ * Lg / σ * c * (e * u) := by ring
    have h3 : LH / 2 * c ^ 2 * (e * u) + P.θ * Lg / σ * c * (e * u) = e * u := by
      rw [← add_mul, hcs, one_mul]
    linarith
  linarith

end Lemma7

/-! ### Algorithms 4 and 5 -/

section Method

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (f : E → ℝ) (P : NonconvexParams)

/-- The step size of an iteration of Algorithms 4 and 5 of [liu2023newton] at a point $x$ with
$\|\nabla f(x)\| > \varepsilon_g$: with $(D, d)$ = `subsolve H g (θ √εg)`, the largest step
$\alpha \in (0, 1]$ satisfying the Armijo condition (17) with parameter $\rho_S$ if
$D = \mathtt{sol}$, and the largest $\alpha > 0$ satisfying (17) with parameter $\rho_N$ if
$D = \mathtt{npc}$. -/
noncomputable def firstOrderStepSize (x : E) : ℝ :=
  match subsolve (Optimization.hessianOperator f x) (gradient f x) P.η with
  | (.sol, d) => largestStep fun α => α ≤ 1 ∧ LineSearch.Armijo f (fderiv ℝ f) P.ρS x d α
  | (.npc, d) => largestStep (LineSearch.Armijo f (fderiv ℝ f) P.ρN x d)

/-- **One iteration of Algorithms 4 and 5** of [liu2023newton] at a point $x$ with
$\|\nabla f(x)\| > \varepsilon_g$: $x + \alpha d$, with $d$ the direction returned by
`NewtonMR.subsolve` for $H = \nabla^2 f(x)$, $g = \nabla f(x)$, $\eta = \theta\sqrt{\varepsilon_g}$,
and $\alpha$ = `NewtonMR.firstOrderStepSize f P x`. -/
noncomputable def firstOrderStep (x : E) : E :=
  x + firstOrderStepSize f P x •
    (subsolve (Optimization.hessianOperator f x) (gradient f x) P.η).2

/-- The **iterates of Algorithm 4** of [liu2023newton] from $x_0$: $x_{k+1}$ =
`NewtonMR.firstOrderStep f P x_k` if $\|\nabla f(x_k)\| > \varepsilon_g$, and $x_{k+1} = x_k$
otherwise (the method has stopped). -/
noncomputable def runFirstOrder (x₀ : E) : ℕ → E
  | 0 => x₀
  | k + 1 =>
    if P.εg < ‖gradient f (runFirstOrder x₀ k)‖ then firstOrderStep f P (runFirstOrder x₀ k)
    else runFirstOrder x₀ k

/-- The **direction of Algorithm 5** of [liu2023newton] at $x$ with seed $\tilde g$, used when
$\|\nabla f(x)\| \le \varepsilon_g$: with $(D, r)$ = `subsolve (H + (εH/2) • 1) g̃ 0`, it is `none`
(the method terminates) if $D = \mathtt{sol}$, and `some d` with $d = -\operatorname{sgn}(\langle
\nabla f(x), r\rangle) r/\|r\|$ if $D = \mathtt{npc}$, where the sign of $0$ is taken to be $1$. -/
noncomputable def secondOrderDirection (x g' : E) : Option E :=
  match subsolve (Optimization.hessianOperator f x + (P.εH / 2) • (1 : E →L[ℝ] E)) g' 0 with
  | (.sol, _) => none
  | (.npc, r) => some ((if 0 ≤ ⟪gradient f x, r⟫ then (-1 : ℝ) else 1) • (‖r‖⁻¹ • r))

/-- The step of Algorithm 5 of [liu2023newton] along a second-order direction $d$: $x + \alpha d$
with $\alpha$ the largest step satisfying (21) with parameter $\rho_C$. -/
noncomputable def secondOrderStep (x d : E) : E :=
  x + largestStep (IsCurvatureDecrease f P.ρC x d) • d

/-- The **iterates of Algorithm 5** of [liu2023newton] from $x_0$, with seed $\omega_k$ (a unit
vector) for the second-order direction of iteration $k$. The value at $0$ is `some x₀`; at $k + 1$
it is `none` after termination, the first-order step if $\|\nabla f(x_k)\| > \varepsilon_g$, and
the step along `NewtonMR.secondOrderDirection f P x_k ω_k` otherwise (`none` if that direction is
`none`). -/
noncomputable def runSecondOrder (x₀ : E) (ω : ℕ → Metric.sphere (0 : E) 1) : ℕ → Option E
  | 0 => some x₀
  | k + 1 => (runSecondOrder x₀ ω k).bind fun x =>
      if P.εg < ‖gradient f x‖ then some (firstOrderStep f P x)
      else (secondOrderDirection f P x (ω k)).map (secondOrderStep f P x)

variable {f P} {x d x₀ : E} {k : ℕ}

/-- The first-order step along an inexact solution. -/
theorem firstOrderStep_of_sol
    (h : subsolve (Optimization.hessianOperator f x) (gradient f x) P.η = (.sol, d)) :
    firstOrderStep f P x =
      x + (largestStep fun α => α ≤ 1 ∧ LineSearch.Armijo f (fderiv ℝ f) P.ρS x d α) • d := by
  simp [firstOrderStep, firstOrderStepSize, h]

/-- The first-order step along an NPC direction. -/
theorem firstOrderStep_of_npc
    (h : subsolve (Optimization.hessianOperator f x) (gradient f x) P.η = (.npc, d)) :
    firstOrderStep f P x = x + largestStep (LineSearch.Armijo f (fderiv ℝ f) P.ρN x d) • d := by
  simp [firstOrderStep, firstOrderStepSize, h]

/-- The iterate $x_0$ of Algorithm 4 is the starting point. -/
@[simp] theorem runFirstOrder_zero : runFirstOrder f P x₀ 0 = x₀ := rfl

/-- The recursion of the iterates of Algorithm 4. -/
theorem runFirstOrder_succ (k : ℕ) : runFirstOrder f P x₀ (k + 1) =
    if P.εg < ‖gradient f (runFirstOrder f P x₀ k)‖ then
      firstOrderStep f P (runFirstOrder f P x₀ k) else runFirstOrder f P x₀ k := rfl

/-- The iterate $x_0$ of Algorithm 5 is the starting point. -/
@[simp] theorem runSecondOrder_zero (ω : ℕ → Metric.sphere (0 : E) 1) :
    runSecondOrder f P x₀ ω 0 = some x₀ := rfl

/-- If $x_k = x$, then $x_{k+1}$ is the step from $x$ of Algorithm 5, if any. -/
theorem runSecondOrder_succ_of_eq_some {ω : ℕ → Metric.sphere (0 : E) 1}
    (h : runSecondOrder f P x₀ ω k = some x) :
    runSecondOrder f P x₀ ω (k + 1) =
      if P.εg < ‖gradient f x‖ then some (firstOrderStep f P x)
      else (secondOrderDirection f P x (ω k)).map (secondOrderStep f P x) := by
  rw [runSecondOrder, h, Option.bind_some]

/-- After termination the iterates of Algorithm 5 stay `none`. -/
theorem runSecondOrder_succ_of_eq_none {ω : ℕ → Metric.sphere (0 : E) 1}
    (h : runSecondOrder f P x₀ ω k = none) : runSecondOrder f P x₀ ω (k + 1) = none := by
  rw [runSecondOrder, h, Option.bind_none]

/-- **The second-order direction.** If `NewtonMR.secondOrderDirection f P x g̃ = some d`, then
$\|d\| = 1$, $\langle \nabla f(x), d\rangle \le 0$ and $\langle H d, d\rangle \le
-\varepsilon_H/2$ for $H = \nabla^2 f(x)$; more precisely $d = \pm r/\|r\|$ for the NPC direction
$r \ne 0$ returned by the solver for $\tilde H = H + \frac{\varepsilon_H}{2}I$, and
$\langle H d, d\rangle = \langle \tilde H r, r\rangle/\|r\|^2 - \frac{\varepsilon_H}{2}$ (the
computation before Lemma 10 of [liu2023newton]; $\langle \tilde H r, r\rangle/\|r\|^2 =
-c_{t-1}\gamma_t$ in the MINRES scalars). -/
theorem secondOrderDirection_spec {g' : E} (h : secondOrderDirection f P x g' = some d) :
    ‖d‖ = 1 ∧ ⟪gradient f x, d⟫ ≤ 0 ∧
      ⟪Optimization.hessianOperator f x d, d⟫ ≤ -(P.εH / 2) ∧
      ∃ r, r ≠ 0 ∧ subsolve (Optimization.hessianOperator f x + (P.εH / 2) • (1 : E →L[ℝ] E))
          g' 0 = (.npc, r) ∧
        ⟪Optimization.hessianOperator f x d, d⟫ =
          ⟪(Optimization.hessianOperator f x + (P.εH / 2) • (1 : E →L[ℝ] E)) r, r⟫ / ‖r‖ ^ 2 -
            P.εH / 2 := by
  set H := Optimization.hessianOperator f x
  set Ht := H + (P.εH / 2) • (1 : E →L[ℝ] E)
  unfold secondOrderDirection at h
  rcases hs : subsolve Ht g' 0 with ⟨D, r⟩
  rw [hs] at h
  cases D with
  | sol => exact absurd h (by simp)
  | npc =>
    obtain ⟨⟨hr0, hcurv⟩, -⟩ := subsolve_eq_npc_iff.1 hs
    obtain ⟨-, rfl⟩ := subsolve_eq_npc_iff.1 hs
    simp only [Option.some.injEq] at h
    subst h
    set r := residual Ht g' (stopIndex Ht g' 0)
    have hn0 : 0 < ‖r‖ := norm_pos_iff.2 hr0
    set s : ℝ := if 0 ≤ ⟪gradient f x, r⟫ then -1 else 1 with hs'
    have hs2 : s * s = 1 := by rw [hs']; split_ifs <;> norm_num
    have habs : |s| = 1 := by rw [hs']; split_ifs <;> norm_num
    have hHt : ∀ z, Ht z = H z + (P.εH / 2) • z := fun z => by simp [Ht]
    have hq : ⟪H (s • ‖r‖⁻¹ • r), s • ‖r‖⁻¹ • r⟫ = ⟪Ht r, r⟫ / ‖r‖ ^ 2 - P.εH / 2 := by
      rw [hHt, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
      simp only [map_smul, real_inner_smul_left, real_inner_smul_right]
      field_simp
      rw [show s ^ 2 = 1 by rw [sq]; exact hs2]
      ring
    have hcurv' : ⟪Ht r, r⟫ / ‖r‖ ^ 2 ≤ 0 := div_nonpos_of_nonpos_of_nonneg hcurv (by positivity)
    refine ⟨?_, ?_, by rw [hq]; linarith, r, hr0, rfl, hq⟩
    · rw [norm_smul, norm_smul, Real.norm_eq_abs, habs, norm_inv, norm_norm,
        inv_mul_cancel₀ hn0.ne', mul_one]
    · rw [real_inner_smul_right, real_inner_smul_right, hs']
      split_ifs with hg
      · have : 0 ≤ ‖r‖⁻¹ * ⟪gradient f x, r⟫ := mul_nonneg (by positivity) hg
        linarith
      · have : ‖r‖⁻¹ * ⟪gradient f x, r⟫ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity)
          (le_of_lt (not_le.1 hg))
        linarith

/-- **Certificate of termination of Algorithm 5.** If $f$ is twice continuously differentiable at
$x$ and `NewtonMR.secondOrderDirection f P x g̃ = none`, then $\tilde H = \nabla^2 f(x) +
\frac{\varepsilon_H}{2}I$ is positive definite on the full Krylov space $\mathcal{K}_n(\tilde H,
\tilde g)$, $n$ the grade of $\tilde g$. -/
theorem secondOrderDirection_eq_none {g' : E} (hf : ContDiffAt ℝ 2 f x)
    (h : secondOrderDirection f P x g' = none) :
    ((Optimization.hessianOperator f x + (P.εH / 2) • (1 : E →L[ℝ] E) : E →L[ℝ] E) :
      E →ₗ[ℝ] E).IsStrictlyCopositiveOn
      (subspace ((Optimization.hessianOperator f x + (P.εH / 2) • (1 : E →L[ℝ] E) : E →L[ℝ] E) :
        E →ₗ[ℝ] E) g'
        (grade ((Optimization.hessianOperator f x + (P.εH / 2) • (1 : E →L[ℝ] E) : E →L[ℝ] E) :
          E →ₗ[ℝ] E) g')) := by
  have hsym : ((Optimization.hessianOperator f x + (P.εH / 2) • (1 : E →L[ℝ] E) : E →L[ℝ] E) :
      E →ₗ[ℝ] E).IsSymmetric := fun u v => by
    have := Optimization.hessianOperator_isSymmetric hf u v
    simp only [ContinuousLinearMap.coe_coe] at this ⊢
    simp [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, this]
  refine (subsolve_sol_zero_spec hsym ?_).2.2
  unfold secondOrderDirection at h
  rcases hs : subsolve (Optimization.hessianOperator f x + (P.εH / 2) • (1 : E →L[ℝ] E)) g' 0
    with ⟨D, r⟩
  rw [hs] at h
  cases D with
  | sol => rfl
  | npc => exact absurd h (by simp)

/-- **Lemma 10 of [liu2023newton]**. Let $f$ be $C^2$ with
$L_H$-Lipschitz Hessian (Assumption 2), $L_H > 0$, bounded below by $f_{low}$, and $P$ valid. If
`NewtonMR.secondOrderDirection f P x g̃ = some d`, then the step $x^+$ =
`NewtonMR.secondOrderStep f P x d` satisfies
$$f(x^+) \le f(x) - c_4\varepsilon_H^3, \qquad c_4 = \frac{9\rho_C(1 - \rho_C)^2}{16L_H^2} > 0.$$
The hypothesis $\lambda_{\min}(\nabla^2 f(x)) \le -\varepsilon_H$ of the paper is not needed: only
the curvature $\le -\varepsilon_H/2$ of the returned direction is used. -/
theorem decrease_secondOrder (hP : P.Valid) {LH flow : ℝ} (hf : ContDiff ℝ 2 f)
    (hL : IteratedFDerivLipschitzOn f 2 LH univ) (hLH : 0 < LH) (hflow : ∀ y, flow ≤ f y)
    {g' : E} (h : secondOrderDirection f P x g' = some d) :
    f (secondOrderStep f P x d) ≤ f x - c4 P LH * P.εH ^ 3 := by
  obtain ⟨hd1, hdg, hHd, -⟩ := secondOrderDirection_spec h
  have := (decrease_secondOrder_of hf hL hLH hflow hP.ρC_pos hP.ρC_lt_one hP.εH_pos hd1 hdg
    hHd).2.2
  exact this

end Method

section Assumptions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Assumptions 1–4 of [liu2023newton]**, with the bound $f_{low}$ of Theorem 3, for the
objective $f$, the starting point $x_0$ and the parameters $P$. With $H(x) = \nabla^2 f(x)$ and
$g(x) = \nabla f(x)$:
* $f$ is $C^2$ with $L_H$-Lipschitz Hessian on $E$, $L_H > 0$ (Assumption 2), and $f \ge f_{low}$;
* every $g(x)$-relevant eigenvalue of $H(x)$ has modulus at most $L_g \ge 0$, for $f(x) \le f(x_0)$
  (Assumption 1);
* if $\langle H(x) z, z\rangle$ is positive definite on a Krylov space $\mathcal{K}_t(H(x), g(x))$,
  then $\langle H(x) z, z\rangle \ge \sigma\|z\|^2$ there, $\sigma > 0$ (Assumption 3);
* an NPC direction $d$ returned by the solver at $x$ with $\|g(x)\| > \varepsilon_g$ has
  $\|d\| \ge \omega\|g(x)\|$, $\omega > 0$ (Assumption 4).

Assumptions 1, 3 and 4 are required on the sublevel set $\{f \le f(x_0)\}$, which contains every
iterate. The field `Lg_nonneg` is implied by Assumption 1 as soon as some $g(x) \ne 0$. -/
structure NonconvexAssumptions (f : E → ℝ) (x₀ : E) (P : NonconvexParams)
    (flow Lg LH σ ω : ℝ) : Prop where
  valid : P.Valid
  flow_le : ∀ x, flow ≤ f x
  contDiff : ContDiff ℝ 2 f
  lipschitz : IteratedFDerivLipschitzOn f 2 LH univ
  LH_pos : 0 < LH
  Lg_nonneg : 0 ≤ Lg
  relevant_le : ∀ x, f x ≤ f x₀ → ∀ μ ∈ relevantEigenvalues
    (Optimization.hessianOperator f x : E →ₗ[ℝ] E) (gradient f x), |μ| ≤ Lg
  σ_pos : 0 < σ
  krylov_regular : ∀ x, f x ≤ f x₀ → ∀ t,
    (Optimization.hessianOperator f x : E →ₗ[ℝ] E).IsStrictlyCopositiveOn
      (subspace (Optimization.hessianOperator f x : E →ₗ[ℝ] E) (gradient f x) t) →
    ∀ z ∈ subspace (Optimization.hessianOperator f x : E →ₗ[ℝ] E) (gradient f x) t,
      σ * ‖z‖ ^ 2 ≤ ⟪Optimization.hessianOperator f x z, z⟫
  ω_pos : 0 < ω
  npc_regular : ∀ x, f x ≤ f x₀ → P.εg < ‖gradient f x‖ → ∀ d,
    subsolve (Optimization.hessianOperator f x) (gradient f x) P.η = (.npc, d) →
      ω * ‖gradient f x‖ ≤ ‖d‖

variable {f : E → ℝ} {x₀ x d : E} {P : NonconvexParams} {flow Lg LH σ ω : ℝ}

/-- **Lemma 7 of [liu2023newton]**, pointwise form. Let $f$ be $C^2$ with $L_H$-Lipschitz
Hessian, $L_H > 0$, $P$ valid, $L_g \ge 0$, $\sigma > 0$, and at $x$ with $\nabla f(x) \ne 0$ let
every $\nabla f(x)$-relevant eigenvalue of $H = \nabla^2 f(x)$ have modulus at most $L_g$
(Assumption 1 at $x$) and let $H$ satisfy the Krylov regularity of Assumption 3 at $x$. If the
solver returns $(\mathtt{sol}, d)$, then
$$\|d\| \ge c_0\min\{\|\nabla f(x + d)\|/\sqrt{\varepsilon_g}, \sqrt{\varepsilon_g}\}.$$
The residual $r \in \mathcal{K}_{m+1}$ has $\sigma\|r\|^2 \le \langle H r, r\rangle$
(Assumption 3), and $\|H d\| \le L_g\|U U^\top d\| \le L_g\|d\|$ (Assumption 1 and Lemma 3);
the rest is `NewtonMR.norm_ge_of_sol`. -/
theorem norm_sol_ge_of_le (hP : P.Valid) (hf : ContDiff ℝ 2 f)
    (hL : IteratedFDerivLipschitzOn f 2 LH univ) (hLH : 0 < LH) (hLg : 0 ≤ Lg) (hσ : 0 < σ)
    (hrel : ∀ μ ∈ relevantEigenvalues (Optimization.hessianOperator f x : E →ₗ[ℝ] E)
      (gradient f x), |μ| ≤ Lg)
    (hkr : ∀ t, (Optimization.hessianOperator f x : E →ₗ[ℝ] E).IsStrictlyCopositiveOn
      (subspace (Optimization.hessianOperator f x : E →ₗ[ℝ] E) (gradient f x) t) →
      ∀ z ∈ subspace (Optimization.hessianOperator f x : E →ₗ[ℝ] E) (gradient f x) t,
        σ * ‖z‖ ^ 2 ≤ ⟪Optimization.hessianOperator f x z, z⟫)
    (hg : gradient f x ≠ 0)
    (h : subsolve (Optimization.hessianOperator f x) (gradient f x) P.η = (.sol, d)) :
    c0 P Lg LH σ * min (‖gradient f (x + d)‖ / Real.sqrt P.εg) (Real.sqrt P.εg) ≤ ‖d‖ := by
  have hsym := Optimization.hessianOperator_isSymmetric (hf.contDiffAt (x := x))
  obtain ⟨-, hdit, hdK, -, hHr, hpd, -⟩ := subsolve_sol_spec hsym hg hP.η_pos.le h
  set H := Optimization.hessianOperator f x
  set m := stopIndex H (gradient f x) P.η
  have hres : residual H (gradient f x) m = -gradient f x - H d := by rw [residual_def, hdit]
  have hHd : ‖H d‖ ≤ Lg * ‖d‖ := by
    have h1 := norm_apply_le_mul_norm_relevantProjection hsym hdK hLg
      (fun μ hμ _ => hrel μ hμ)
    have h2 : ‖relevantProjection (H : E →ₗ[ℝ] E) (gradient f x) d‖ ≤ ‖d‖ := by
      unfold relevantProjection; exact Submodule.norm_starProjection_apply_le _ d
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hLg)
  have hr := hkr (m + 1) hpd _ residual_mem_subspace_succ
  rw [hres] at hr hHr
  exact norm_ge_of_sol hP hf hL hLH hLg hσ hr hHr hHd

/-- **Lemma 7 of [liu2023newton].** Under `NewtonMR.NonconvexAssumptions`, at $x$ with
$f(x) \le f(x_0)$ and $\nabla f(x) \ne 0$: if the solver returns $(\mathtt{sol}, d)$, then
$$\|d\| \ge c_0\min\{\|\nabla f(x + d)\|/\sqrt{\varepsilon_g}, \sqrt{\varepsilon_g}\}.$$
This is `NewtonMR.norm_sol_ge_of_le`. -/
theorem norm_sol_ge (hA : NonconvexAssumptions f x₀ P flow Lg LH σ ω) (hx : f x ≤ f x₀)
    (hg : gradient f x ≠ 0)
    (h : subsolve (Optimization.hessianOperator f x) (gradient f x) P.η = (.sol, d)) :
    c0 P Lg LH σ * min (‖gradient f (x + d)‖ / Real.sqrt P.εg) (Real.sqrt P.εg) ≤ ‖d‖ :=
  norm_sol_ge_of_le hA.valid hA.contDiff hA.lipschitz hA.LH_pos hA.Lg_nonneg hA.σ_pos
    (hA.relevant_le x hx) (hA.krylov_regular x hx) hg h

/-- **Lemma 8 of [liu2023newton]**, pointwise form. Under the hypotheses of
`NewtonMR.norm_sol_ge_of_le` (Assumptions 1–3 at $x$), with $\|\nabla f(x)\| > \varepsilon_g$,
if the solver returns $(\mathtt{sol}, d)$, the step $x^+$ = `NewtonMR.firstOrderStep f P x`
satisfies
$$f(x^+) \le f(x) - \min\{c_1, c_2\varepsilon_g, c_2\|\nabla f(x^+)\|^2/\varepsilon_g\}.$$
More precisely, either $\|d\| \ge 3\sigma(1 - 2\rho_S)/L_H$ and $f(x^+) \le f(x) - c_1$, or
$x^+ = x + d$ (unit step) and $f(x^+) \le f(x) - c_2\min\{\varepsilon_g, \|\nabla f(x + d)\|^2 /
\varepsilon_g\}$. The proof combines `NewtonMR.decrease_sol_of` (with Lemma 13 and Assumption 3)
and Lemma 7. -/
theorem decrease_sol_of_le (hP : P.Valid) (hf : ContDiff ℝ 2 f)
    (hL : IteratedFDerivLipschitzOn f 2 LH univ) (hLH : 0 < LH) (hLg : 0 ≤ Lg) (hσ : 0 < σ)
    (hrel : ∀ μ ∈ relevantEigenvalues (Optimization.hessianOperator f x : E →ₗ[ℝ] E)
      (gradient f x), |μ| ≤ Lg)
    (hkr : ∀ t, (Optimization.hessianOperator f x : E →ₗ[ℝ] E).IsStrictlyCopositiveOn
      (subspace (Optimization.hessianOperator f x : E →ₗ[ℝ] E) (gradient f x) t) →
      ∀ z ∈ subspace (Optimization.hessianOperator f x : E →ₗ[ℝ] E) (gradient f x) t,
        σ * ‖z‖ ^ 2 ≤ ⟪Optimization.hessianOperator f x z, z⟫)
    (hgε : P.εg < ‖gradient f x‖)
    (h : subsolve (Optimization.hessianOperator f x) (gradient f x) P.η = (.sol, d)) :
    f (firstOrderStep f P x) ≤ f x - min (c1 P LH σ) (c2 P Lg LH σ *
        min P.εg (‖gradient f (firstOrderStep f P x)‖ ^ 2 / P.εg)) ∧
      ((3 * σ * (1 - 2 * P.ρS) / LH ≤ ‖d‖ ∧ f (firstOrderStep f P x) ≤ f x - c1 P LH σ) ∨
        (firstOrderStep f P x = x + d ∧ f (firstOrderStep f P x) ≤
          f x - c2 P Lg LH σ * min P.εg (‖gradient f (x + d)‖ ^ 2 / P.εg))) := by
  have hg : gradient f x ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hgε; linarith [hP.εg_pos]
  have hsym := Optimization.hessianOperator_isSymmetric (hf.contDiffAt (x := x))
  obtain ⟨-, -, hdK, hd0, -, hpd, h13, -⟩ := subsolve_sol_spec hsym hg hP.η_pos.le h
  set H := Optimization.hessianOperator f x
  have hσd : σ * ‖d‖ ^ 2 ≤ ⟪H d, d⟫ :=
    hkr _ hpd d (subspace_mono _ _ (Nat.le_succ _) hdK)
  have h13' : ⟪gradient f x, d⟫ + ⟪H d, d⟫ ≤ 0 := by rwa [real_inner_comm]
  obtain ⟨-, hcase⟩ := decrease_sol_of hf hL hLH hP.ρS_pos hP.ρS_lt_half
    hσ hd0 h13' hσd
  have hstep := firstOrderStep_of_sol h
  have hc1 := c1_pos hP hLH hσ
  have hc2 := c2_pos hP hLg hLH hσ
  have hdisj : (3 * σ * (1 - 2 * P.ρS) / LH ≤ ‖d‖ ∧ f (firstOrderStep f P x) ≤ f x - c1 P LH σ) ∨
      (firstOrderStep f P x = x + d ∧ f (firstOrderStep f P x) ≤
        f x - c2 P Lg LH σ * min P.εg (‖gradient f (x + d)‖ ^ 2 / P.εg)) := by
    rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1, by rw [hstep]; exact h2⟩
    · have hxd : firstOrderStep f P x = x + d := by rw [hstep, h1, one_smul]
      refine Or.inr ⟨hxd, ?_⟩
      rw [hxd]
      have h7 := norm_sol_ge_of_le hP hf hL hLH hLg hσ hrel hkr hg h
      have he := Real.sqrt_pos.2 hP.εg_pos
      set G := ‖gradient f (x + d)‖
      have hmin : c0 P Lg LH σ ^ 2 * min P.εg (G ^ 2 / P.εg) ≤ ‖d‖ ^ 2 := by
        have hm0 : 0 ≤ min (G / Real.sqrt P.εg) (Real.sqrt P.εg) :=
          le_min (div_nonneg (norm_nonneg _) he.le) he.le
        have hsq : min P.εg (G ^ 2 / P.εg) = min (G / Real.sqrt P.εg) (Real.sqrt P.εg) ^ 2 := by
          rw [min_comm]
          have h1 : G ^ 2 / P.εg = (G / Real.sqrt P.εg) ^ 2 := by
            rw [div_pow, Real.sq_sqrt hP.εg_pos.le]
          have ha : 0 ≤ G / Real.sqrt P.εg := div_nonneg (norm_nonneg _) he.le
          calc min (G ^ 2 / P.εg) P.εg
              = min ((G / Real.sqrt P.εg) ^ 2) (Real.sqrt P.εg ^ 2) := by
                rw [h1, Real.sq_sqrt hP.εg_pos.le]
            _ = _ := by
                rcases le_total (Real.sqrt P.εg) (G / Real.sqrt P.εg) with hle | hle
                · rw [min_eq_right (pow_le_pow_left₀ he.le hle 2), min_eq_right hle]
                · rw [min_eq_left (pow_le_pow_left₀ ha hle 2), min_eq_left hle]
        rw [hsq, ← mul_pow]
        exact pow_le_pow_left₀ (mul_nonneg (c0_pos hP hLg hLH hσ).le hm0)
          h7 2
      have : c2 P Lg LH σ * min P.εg (G ^ 2 / P.εg) ≤ P.ρS * σ * ‖d‖ ^ 2 := by
        unfold c2
        have := mul_le_mul_of_nonneg_left hmin (mul_pos hP.ρS_pos hσ).le
        linarith
      linarith
  refine ⟨?_, hdisj⟩
  rcases hdisj with ⟨-, h2⟩ | ⟨h1, h2⟩
  · exact h2.trans (by linarith [min_le_left (c1 P LH σ) (c2 P Lg LH σ *
      min P.εg (‖gradient f (firstOrderStep f P x)‖ ^ 2 / P.εg))])
  · rw [← h1] at h2
    exact h2.trans (by linarith [min_le_right (c1 P LH σ) (c2 P Lg LH σ *
      min P.εg (‖gradient f (firstOrderStep f P x)‖ ^ 2 / P.εg))])

/-- **Lemma 8 of [liu2023newton].** Under `NewtonMR.NonconvexAssumptions`, at $x$ with
$f(x) \le f(x_0)$ and $\|\nabla f(x)\| > \varepsilon_g$, if the solver returns
$(\mathtt{sol}, d)$, the conclusion of `NewtonMR.decrease_sol_of_le` holds. -/
theorem decrease_sol (hA : NonconvexAssumptions f x₀ P flow Lg LH σ ω) (hx : f x ≤ f x₀)
    (hgε : P.εg < ‖gradient f x‖)
    (h : subsolve (Optimization.hessianOperator f x) (gradient f x) P.η = (.sol, d)) :
    f (firstOrderStep f P x) ≤ f x - min (c1 P LH σ) (c2 P Lg LH σ *
        min P.εg (‖gradient f (firstOrderStep f P x)‖ ^ 2 / P.εg)) ∧
      ((3 * σ * (1 - 2 * P.ρS) / LH ≤ ‖d‖ ∧ f (firstOrderStep f P x) ≤ f x - c1 P LH σ) ∨
        (firstOrderStep f P x = x + d ∧ f (firstOrderStep f P x) ≤
          f x - c2 P Lg LH σ * min P.εg (‖gradient f (x + d)‖ ^ 2 / P.εg))) :=
  decrease_sol_of_le hA.valid hA.contDiff hA.lipschitz hA.LH_pos hA.Lg_nonneg hA.σ_pos
    (hA.relevant_le x hx) (hA.krylov_regular x hx) hgε h

/-- **Lemma 9 of [liu2023newton].** Under `NewtonMR.NonconvexAssumptions`, at $x$ with
$f(x) \le f(x_0)$ and $\|\nabla f(x)\| > \varepsilon_g$, if the solver returns
$(\mathtt{npc}, d)$, the step $x^+$ = `NewtonMR.firstOrderStep f P x` satisfies
$$f(x^+) \le f(x) - c_3\|\nabla f(x)\|^{3/2}.$$
The proof uses $\langle d, g\rangle = -\|d\|^2$ and $\langle H d, d\rangle \le 0$ (only
nonpositive curvature is needed) in `NewtonMR.decrease_npc_of`, and Assumption 4. -/
theorem decrease_npc (hA : NonconvexAssumptions f x₀ P flow Lg LH σ ω) (hx : f x ≤ f x₀)
    (hgε : P.εg < ‖gradient f x‖)
    (h : subsolve (Optimization.hessianOperator f x) (gradient f x) P.η = (.npc, d)) :
    f (firstOrderStep f P x) ≤ f x - c3 P LH ω * ‖gradient f x‖ ^ (3 / 2 : ℝ) := by
  have hP := hA.valid
  have hsym := Optimization.hessianOperator_isSymmetric (hA.contDiff.contDiffAt (x := x))
  obtain ⟨-, hd0, hHd, hdg, -⟩ := subsolve_npc_spec hsym h
  have hdg' : ⟪gradient f x, d⟫ = -‖d‖ ^ 2 := by rw [real_inner_comm]; exact hdg
  obtain ⟨-, hdec⟩ := decrease_npc_of hA.contDiff hA.lipschitz hA.LH_pos hA.flow_le hP.ρN_pos
    hP.ρN_lt_one hd0 hdg' hHd
  rw [firstOrderStep_of_npc h]
  refine hdec.trans ?_
  have hω := hA.npc_regular x hx hgε d h
  have hpow : ω ^ (3 / 2 : ℝ) * ‖gradient f x‖ ^ (3 / 2 : ℝ) ≤ ‖d‖ ^ (3 / 2 : ℝ) := by
    rw [← Real.mul_rpow hA.ω_pos.le (norm_nonneg _)]
    exact Real.rpow_le_rpow (by have := hA.ω_pos; positivity) hω (by norm_num)
  have hk : 0 ≤ P.ρN * Real.sqrt (6 * (1 - P.ρN) / LH) := by
    have := hP.ρN_pos; positivity
  have := mul_le_mul_of_nonneg_left hpow hk
  unfold c3
  nlinarith

end Assumptions

end NewtonMR
