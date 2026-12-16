/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Optimization.InteriorPoint.GradientCentering
import NumlibSurface.Texts.Ye.Chapter01.Section03

/-!
# Ye, Section 4.3: Potential reduction algorithm

The potential reduction algorithm considers distinct primal and dual trials.
A small scaled projected gradient guarantees a positive, nearly centered dual slack
with improved dual objective [ye1997interior].

## Main definitions

* `Ye.dualPotentialTrial`: the candidate multiplier and slack.
* `Ye.primalPotentialProjectedGradient`: the scaled projected objective gradient.
* `Ye.primalPotentialStep`: the primal trial from the projected gradient.

## Main results

* Lemma 4.8, `Ye.lemma_4_8`: positivity, proximity, and gap reduction for the dual trial.
-/

open Matrix
open scoped BigOperators Matrix

namespace Ye

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- **Equations (4.12)–(4.13)** of [ye1997interior]. The **dual potential trial** at a
primal iterate $x$, a dual objective value $z$, and parameter $\rho$ is $(y,c-A^Ty)$.
Writing $X=\operatorname{diag}(x)$ and $G=AX^2A^T$, its multiplier is
$$y=G^{-1}AX^2c-\frac{c^Tx-z}{n+\rho}G^{-1}b.$$ -/
noncomputable def dualPotentialTrial (P : LinearProgram m n) (x : n → ℝ) (z ρ : ℝ) :
    (m → ℝ) × (n → ℝ) :=
  let X := Matrix.diagonal x
  let G := P.A * X * X * P.Aᵀ
  let y := G⁻¹ *ᵥ ((P.A * X * X) *ᵥ P.c) -
    ((P.primalObjective x - z) / (Fintype.card n + ρ)) • (G⁻¹ *ᵥ P.b)
  (y, P.c - P.Aᵀ *ᵥ y)

/-- **Equation (4.11)** of [ye1997interior]. The **projected potential gradient**
is $(n+\rho)Xs/(c^T x-z)-e$, where $s$ is the trial slack from the dual potential step.

Its interpretation as a projection onto the scaled null space uses an invertible Gram
matrix $AX^2A^T$. -/
noncomputable def primalPotentialProjectedGradient (P : LinearProgram m n) (x : n → ℝ)
    (z ρ : ℝ) : n → ℝ :=
  fun i => ((Fintype.card n + ρ) / (P.primalObjective x - z)) *
    (x i * (dualPotentialTrial P x z ρ).2 i) - 1

/-- **Equation (4.10)** of [ye1997interior]. For scaled projected gradient $p$,
the **primal potential trial** from $x$ takes the step $x-\alpha Xp/\|p\|_2$. -/
noncomputable def primalPotentialStep (P : LinearProgram m n) (x : n → ℝ) (z ρ α : ℝ) :
    n → ℝ :=
  let p := primalPotentialProjectedGradient P x z ρ
  x - (α / ‖(WithLp.toLp 2 p : EuclideanSpace ℝ n)‖) • (Matrix.diagonal x *ᵥ p)

/-- **Lemma 4.8** of [ye1997interior]. For strictly feasible primal and dual iterates
$(x,y,s^k)$ let $z=b^Ty$, $\rho=\sqrt n$, and $\mu^k=x^Ts^k/n$.
Write $s=s(z)$ for the trial slack, $p=p(z)$ for the projected gradient, and
$\mu=x^Ts/n$. If $\|p\|_2<\min(\eta\sqrt{n/(n+\eta^2)},1-\eta)$, then
$s>0$, $\|Xs-\mu e\|_2<\eta\mu$, and $\mu<(1-\eta/(2\sqrt n))\mu^k$. -/
theorem lemma_4_8 [Nonempty n] {P : LinearProgram m n} {x : n → ℝ}
    {ys : (m → ℝ) × (n → ℝ)} (hx : x ∈ P.primalInterior) (hy : ys ∈ P.dualInterior)
    {η : ℝ}
    (hsmall : ‖(WithLp.toLp 2 (primalPotentialProjectedGradient P x (P.dualObjective ys)
      (Real.sqrt (Fintype.card n : ℝ))) : EuclideanSpace ℝ n)‖ <
        min (η * Real.sqrt ((Fintype.card n : ℝ) / (Fintype.card n + η ^ 2))) (1 - η)) :
    let s := (dualPotentialTrial P x (P.dualObjective ys) (Real.sqrt (Fintype.card n : ℝ))).2
    let μ := (x ⬝ᵥ s) / (Fintype.card n : ℝ)
    let μ₀ := (x ⬝ᵥ ys.2) / (Fintype.card n : ℝ)
    (∀ i, 0 < s i) ∧ ‖(WithLp.toLp 2 (fun i => x i * s i - μ) : EuclideanSpace ℝ n)‖ <
      η * μ ∧ μ < (1 - η / (2 * Real.sqrt (Fintype.card n : ℝ))) * μ₀ := by
  let N : ℝ := Fintype.card n
  let μ₀ := (x ⬝ᵥ ys.2) / N
  let s := (dualPotentialTrial P x (P.dualObjective ys) (Real.sqrt N)).2
  have hN : 0 < N := by
    change (0 : ℝ) < (Fintype.card n : ℝ)
    exact_mod_cast Fintype.card_pos_iff.mpr ‹Nonempty n›
  have hμ₀ : 0 < μ₀ := div_pos
    (Finset.sum_pos (fun i _ => mul_pos (hx.2 i) (hy.2 i)) Finset.univ_nonempty) hN
  have hgap :
      P.primalObjective x - P.dualObjective ys = N * μ₀ := by
    change P.dualityGap x ys = N * μ₀
    rw [LinearProgram.dualityGap_eq_dotProduct hx.1 hy.1]
    exact (mul_div_cancel₀ _ hN.ne').symm
  unfold primalPotentialProjectedGradient at hsmall
  rw [hgap] at hsmall
  have h := InteriorPoint.centered_of_small_scaledGradient (fun i => x i * s i) hμ₀ (by
    simpa only [EuclideanSpace.norm_eq, PiLp.toLp_apply, Real.norm_eq_abs, sq_abs] using hsmall)
  refine ⟨fun i => pos_of_mul_pos_right (h.1 i) (hx.2 i).le, ?_, h.2.2⟩
  simpa only [EuclideanSpace.norm_eq, PiLp.toLp_apply, Real.norm_eq_abs, sq_abs, dotProduct]
    using h.2.1

end Ye
