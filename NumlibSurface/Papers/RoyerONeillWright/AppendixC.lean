/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.NumericalLinearAlgebra.Krylov.CappedCG
import NumlibSurface.Papers.RoyerONeillWright.AppendixA

/-!
# Royer, O'Neill and Wright, Appendix C: Proof of Theorem 2

This module formalizes the displayed steps of the proof of Theorem 2 in Appendix C of
[royer2020newton]. Suppose that Capped CG (Algorithm 1) stops at $\hat J \ge 1$ because the
residual decays too slowly,
$$\|r_{\hat J}\| > \max\{\hat\zeta, \sqrt T \tau^{\hat J/2}\} \|r_0\|, \tag{11}$$
and, for contradiction, that every candidate direction has curvature at least $\varepsilon$:
$$(y_{\hat J+1} - y_i)^\top \bar H (y_{\hat J+1} - y_i) \ge \varepsilon \|y_{\hat J+1} - y_i\|^2
  \quad (i = 0, \dots, \hat J - 1). \tag{57}$$
Then $q$ (38) is $\varepsilon$-strongly convex along the iterates (59)–(60). An estimate
sequence $\Phi_j$ (61)–(62) is bounded above (64) and below (65) in terms of $q$, which gives the
geometric decay (72)–(75) of $q(y_j) - q(y_{\hat J+1})$, and hence the residual bound
$\|r_{\hat J}\| \le \sqrt T \tau^{\hat J/2} \|r_0\|$ (76)–(77), contradicting (11).

Each step specializes a lemma of `Numlib.NumericalLinearAlgebra.Krylov.CG.GeometricDecay`, applied
to the CG iterates of Capped CG (`Numlib.NumericalLinearAlgebra.Krylov.CappedCG`).

Since (11) and (57) together are contradictory (Theorem 2), a statement assuming both would be
vacuous. Each step therefore assumes only the facts about the termination at $\hat J$ that its
proof uses: $p_{\hat J}^\top \bar H p_{\hat J} \ge \varepsilon\|p_{\hat J}\|^2$ (from the third
test), $r_{\hat J} \ne 0$, and for (76)–(77) the non-strict form
$\sqrt T \tau^{\hat J/2}\|r_0\| \le \|r_{\hat J}\|$ of (11). The facts at the indices
$i < \hat J$ hold for every run of Algorithm 1 (`CappedCG.curvature_ge_of_lt_termIndex`).

## Main definitions

* Display (57), `RoyerONeillWright.equation_57`: the hypothesis of the proof by contradiction.

## Main results

* Displays (59)–(60), `RoyerONeillWright.equation_60`: strong convexity of $q$ along the
  iterates.
* Displays (63)–(64), `RoyerONeillWright.equation_64`: the upper bound on the estimate sequence.
* Displays (65)–(71), `RoyerONeillWright.equation_65`: the lower bound on the estimate sequence.
* Displays (72)–(75), `RoyerONeillWright.equation_74`: geometric decay of $q$.
* Displays (76)–(77), `RoyerONeillWright.equation_77`: the residual bound that contradicts (11).

## Conventions

* $\bar H = H + 2\varepsilon I$ is `CappedCG.damped H ε`, and $y_j$, $r_j$, $p_j$ are
  `CappedCG.y`, `CappedCG.r`, `CappedCG.p`, the sequences of Algorithm 4
  (`RoyerONeillWright.algorithm_4`) for $\bar H$ and $g$. The quadratic $q$ of (38) is
  `RoyerONeillWright.equation_38 (CappedCG.damped H ε) g`.
* $\hat J$ is `CappedCG.termIndex H g ε ζ M₀`; the values $M$, $\tau$ and $T$ returned by
  Algorithm 1 are `CappedCG.finalBound H g ε ζ M₀`, `CappedCG.tau M ε` and `CappedCG.capT M ε`.
* The estimate sequence of (61)–(62),
  $$\Phi_0(z) = q(y_0) + \tfrac{\varepsilon}{2}\|z - y_0\|^2, \quad \Phi_{j+1}(z) = \tau \Phi_j(z) +
    (1 - \tau)\big(q(y_j) + r_j^\top (z - y_j) + \tfrac{\varepsilon}{2}\|z - y_j\|^2\big),$$
  is `CG.estimateFun`, and its minimizer $v_j$ of (67) is `CG.estimateCenter`, for the library
  CG iterates `CG.iterate (CappedCG.damped H ε) (-g) 0`.
* $\tau^{j/2}$ is written $(\sqrt\tau)^j$.
-/

open Real
open scoped RealInnerProductSpace

namespace RoyerONeillWright

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Display (57)** of [royer2020newton]. For an operator $H$ on $E$, $g \in E$ and
$\varepsilon, \zeta, M_0 \in \mathbb{R}$, let $\hat J$ be the termination index of Algorithm 1 and
$\bar H = H + 2\varepsilon I$. The hypothesis (57) of the proof by contradiction of Theorem 2 is
$$(y_{\hat J+1} - y_i)^\top \bar H (y_{\hat J+1} - y_i) \ge \varepsilon \|y_{\hat J+1} - y_i\|^2
  \qquad \text{for all } i \in \{0, \dots, \hat J - 1\}.$$ -/
def equation_57 (H : E →L[ℝ] E) (g : E) (ε ζ M₀ : ℝ) : Prop :=
  ∀ i < CappedCG.termIndex H g ε ζ M₀,
    ε * ‖CappedCG.y H g ε (CappedCG.termIndex H g ε ζ M₀ + 1) - CappedCG.y H g ε i‖ ^ 2 ≤
      ⟪CappedCG.y H g ε (CappedCG.termIndex H g ε ζ M₀ + 1) - CappedCG.y H g ε i,
        CappedCG.damped H ε
          (CappedCG.y H g ε (CappedCG.termIndex H g ε ζ M₀ + 1) - CappedCG.y H g ε i)⟫

section Setup

variable {H : E →L[ℝ] E} {g : E} {ε ζ M₀ : ℝ}

/-- The library CG residual for $\bar H$ is $-r_j$. -/
private theorem iterate_r (j : ℕ) :
    (CG.iterate (CappedCG.damped H ε : E →ₗ[ℝ] E) (-g) 0 j).r = -CappedCG.r H g ε j := by
  rw [CappedCG.r_eq_neg, neg_neg]

/-- The quadratic (38) for $\bar H$ is the energy functional of the library CG. -/
private theorem equation_38_damped (y : E) :
    equation_38 (CappedCG.damped H ε) g y =
      energyFunctional (CappedCG.damped H ε : E →ₗ[ℝ] E) (-g) y := rfl

/-- The library form of (57). -/
private theorem equation_57_lib (h57 : equation_57 H g ε ζ M₀) :
    ∀ i < CappedCG.termIndex H g ε ζ M₀,
      ε * ‖(CG.iterate (CappedCG.damped H ε : E →ₗ[ℝ] E) (-g) 0
          (CappedCG.termIndex H g ε ζ M₀ + 1)).x -
        (CG.iterate (CappedCG.damped H ε : E →ₗ[ℝ] E) (-g) 0 i).x‖ ^ 2 ≤
      inner ℝ ((CappedCG.damped H ε : E →ₗ[ℝ] E)
          ((CG.iterate (CappedCG.damped H ε : E →ₗ[ℝ] E) (-g) 0
            (CappedCG.termIndex H g ε ζ M₀ + 1)).x -
          (CG.iterate (CappedCG.damped H ε : E →ₗ[ℝ] E) (-g) 0 i).x))
        ((CG.iterate (CappedCG.damped H ε : E →ₗ[ℝ] E) (-g) 0
            (CappedCG.termIndex H g ε ζ M₀ + 1)).x -
          (CG.iterate (CappedCG.damped H ε : E →ₗ[ℝ] E) (-g) 0 i).x) := fun i hi => by
  have := h57 i hi
  rw [real_inner_comm] at this
  exact this

/-- The facts about Algorithm 1 used throughout the proof, given
$p_{\hat J}^\top \bar H p_{\hat J} \ge \varepsilon\|p_{\hat J}\|^2$: the curvature of the directions
is at least $\varepsilon$ up to $\hat J$, and the returned bound controls $\bar H$ along the
residuals and along $p_{\hat J}$. -/
private theorem run_facts (hε : 0 < ε)
    (hpJ : ε * ‖CappedCG.p H g ε (CappedCG.termIndex H g ε ζ M₀)‖ ^ 2 ≤
      ⟪CappedCG.p H g ε (CappedCG.termIndex H g ε ζ M₀),
        CappedCG.damped H ε (CappedCG.p H g ε (CappedCG.termIndex H g ε ζ M₀))⟫) :
    (∀ i ≤ CappedCG.termIndex H g ε ζ M₀,
      ε * ‖(CG.iterate (CappedCG.damped H ε : E →ₗ[ℝ] E) (-g) 0 i).p‖ ^ 2 ≤
        inner ℝ ((CappedCG.damped H ε : E →ₗ[ℝ] E)
          (CG.iterate (CappedCG.damped H ε : E →ₗ[ℝ] E) (-g) 0 i).p)
          (CG.iterate (CappedCG.damped H ε : E →ₗ[ℝ] E) (-g) 0 i).p) ∧
    (∀ i ≤ CappedCG.termIndex H g ε ζ M₀,
      inner ℝ ((CappedCG.damped H ε : E →ₗ[ℝ] E)
          (CG.iterate (CappedCG.damped H ε : E →ₗ[ℝ] E) (-g) 0 i).r)
          (CG.iterate (CappedCG.damped H ε : E →ₗ[ℝ] E) (-g) 0 i).r ≤
        (CappedCG.finalBound H g ε ζ M₀ + 2 * ε) *
          ‖(CG.iterate (CappedCG.damped H ε : E →ₗ[ℝ] E) (-g) 0 i).r‖ ^ 2) ∧
    ‖(CappedCG.damped H ε : E →ₗ[ℝ] E)
        (CG.iterate (CappedCG.damped H ε : E →ₗ[ℝ] E) (-g) 0
          (CappedCG.termIndex H g ε ζ M₀)).p‖ ≤
      (CappedCG.finalBound H g ε ζ M₀ + 2 * ε) *
        ‖(CG.iterate (CappedCG.damped H ε : E →ₗ[ℝ] E) (-g) 0
          (CappedCG.termIndex H g ε ζ M₀)).p‖ := by
  refine ⟨fun i hi => ?_, fun i hi => ?_, ?_⟩
  · rcases lt_or_eq_of_le hi with hi | rfl
    · exact (CappedCG.curvature_ge_of_lt_termIndex H g ε ζ M₀ hi).1
    · rw [real_inner_comm] at hpJ
      exact hpJ
  · rw [iterate_r, map_neg, inner_neg_left, inner_neg_right, neg_neg, norm_neg]
    exact CappedCG.inner_damped_le_bound H g M₀ hε.le hi (Or.inr (Or.inr rfl))
  · exact CappedCG.norm_damped_apply_le_bound H g M₀ hε.le le_rfl (Or.inl rfl)

end Setup

variable {H : E →L[ℝ] E} {g : E} {ε ζ M₀ : ℝ}

/-- **Displays (59)–(60)** of [royer2020newton]. Let $H$ be a symmetric operator on $E$,
$g \in E$ and $\varepsilon > 0$, let $\hat J$ be the termination index of Algorithm 1, and suppose
that $p_{\hat J}^\top \bar H p_{\hat J} \ge \varepsilon\|p_{\hat J}\|^2$ and that (57) holds.
Then for $i = 0, 1, \dots, \hat J$,
$$q(y_{\hat J+1}) \ge q(y_i) + r_i^\top (y_{\hat J+1} - y_i) +
  \frac{\varepsilon}{2}\|y_{\hat J+1} - y_i\|^2.$$

For $i < \hat J$ this is (59) with (57); for $i = \hat J$ it follows from
$p_{\hat J}^\top \bar H p_{\hat J} \ge \varepsilon\|p_{\hat J}\|^2$. The proof specializes
`CG.le_energyFunctional_iterate_of_curvature_ge`. -/
theorem equation_60 (hH : (H : E →ₗ[ℝ] E).IsSymmetric) (hε : 0 < ε)
    (hpJ : ε * ‖CappedCG.p H g ε (CappedCG.termIndex H g ε ζ M₀)‖ ^ 2 ≤
      ⟪CappedCG.p H g ε (CappedCG.termIndex H g ε ζ M₀),
        CappedCG.damped H ε (CappedCG.p H g ε (CappedCG.termIndex H g ε ζ M₀))⟫)
    (h57 : equation_57 H g ε ζ M₀) {i : ℕ}
    (hi : i ≤ CappedCG.termIndex H g ε ζ M₀) :
    equation_38 (CappedCG.damped H ε) g (CappedCG.y H g ε i) +
        ⟪CappedCG.r H g ε i, CappedCG.y H g ε (CappedCG.termIndex H g ε ζ M₀ + 1) -
          CappedCG.y H g ε i⟫ +
        ε / 2 * ‖CappedCG.y H g ε (CappedCG.termIndex H g ε ζ M₀ + 1) - CappedCG.y H g ε i‖ ^ 2 ≤
      equation_38 (CappedCG.damped H ε) g
        (CappedCG.y H g ε (CappedCG.termIndex H g ε ζ M₀ + 1)) := by
  obtain ⟨hp, -⟩ := run_facts hε hpJ
  have := CG.le_energyFunctional_iterate_of_curvature_ge (-g) (CappedCG.isSymmetric_damped hH)
    (hp _ le_rfl) (equation_57_lib h57) hi
  rw [iterate_r, inner_neg_left, sub_neg_eq_add] at this
  exact this

/-- **Displays (63)–(64)** of [royer2020newton]. Under the hypotheses of
`RoyerONeillWright.equation_60`, let $\tau$ be the value returned by Algorithm 1 and
$$\psi(y) = q(y_0) - q(y) + \frac{\varepsilon}{2}\|y - y_0\|^2. \tag{63}$$
Then for $j = 0, 1, \dots, \hat J$,
$$\Phi_j(y_{\hat J+1}) \le q(y_{\hat J+1}) + \tau^j \psi(y_{\hat J+1}).$$

$\Phi_j$ is `CG.estimateFun (CappedCG.damped H ε) (-g) ε τ j`. The proof specializes
`CG.estimateFun_le_energyFunctional_add`. -/
theorem equation_64 (hH : (H : E →ₗ[ℝ] E).IsSymmetric) (hε : 0 < ε)
    (hpJ : ε * ‖CappedCG.p H g ε (CappedCG.termIndex H g ε ζ M₀)‖ ^ 2 ≤
      ⟪CappedCG.p H g ε (CappedCG.termIndex H g ε ζ M₀),
        CappedCG.damped H ε (CappedCG.p H g ε (CappedCG.termIndex H g ε ζ M₀))⟫)
    (h57 : equation_57 H g ε ζ M₀) {j : ℕ}
    (hj : j ≤ CappedCG.termIndex H g ε ζ M₀) :
    CG.estimateFun (CappedCG.damped H ε : E →ₗ[ℝ] E) (-g) ε
        (CappedCG.tau (CappedCG.finalBound H g ε ζ M₀) ε) j
        (CappedCG.y H g ε (CappedCG.termIndex H g ε ζ M₀ + 1)) ≤
      equation_38 (CappedCG.damped H ε) g
          (CappedCG.y H g ε (CappedCG.termIndex H g ε ζ M₀ + 1)) +
        CappedCG.tau (CappedCG.finalBound H g ε ζ M₀) ε ^ j *
          (equation_38 (CappedCG.damped H ε) g (CappedCG.y H g ε 0) -
            equation_38 (CappedCG.damped H ε) g
              (CappedCG.y H g ε (CappedCG.termIndex H g ε ζ M₀ + 1)) +
            ε / 2 * ‖CappedCG.y H g ε (CappedCG.termIndex H g ε ζ M₀ + 1) -
              CappedCG.y H g ε 0‖ ^ 2) := by
  have h := CG.estimateFun_le_energyFunctional_add (-g) (ε := ε)
    (CappedCG.tau_nonneg (CappedCG.finalBound H g ε ζ M₀) ε)
    (CappedCG.tau_lt_one (CappedCG.finalBound H g ε ζ M₀) ε).le
    (J := CappedCG.termIndex H g ε ζ M₀ + 1)
    (w := CappedCG.y H g ε (CappedCG.termIndex H g ε ζ M₀ + 1)) (fun i hi => by
      have := equation_60 hH hε hpJ h57 (Nat.le_of_lt_succ hi)
      rw [iterate_r, inner_neg_left, sub_neg_eq_add]
      exact this) (hj.trans (Nat.le_succ _))
  simp only [CappedCG.y_zero, sub_zero]
  exact h

/-- **Displays (65)–(71)** of [royer2020newton]. Let $H$ be a symmetric operator on $E$,
$g \ne 0$, $\varepsilon > 0$, $\zeta \ge 0$ and $M_0 \ge 0$, and let $\hat J$, $M$ and $\tau$ be
the termination index and the values returned by Algorithm 1. Then for $j = 0, 1, \dots, \hat J$,
$$q(y_j) \le \Phi_j^* = \Phi_j(v_j).$$

This step does not use (57) or the outcome; it uses $\|\bar H r_j\| \le (M + 2\varepsilon)\|r_j\|$
and Properties 7 and 8 of Lemma 7. $v_j$ is
`CG.estimateCenter (CappedCG.damped H ε) (-g) ε τ j`. The proof specializes
`CG.energyFunctional_le_estimateFun_center`. -/
theorem equation_65 (hH : (H : E →ₗ[ℝ] E).IsSymmetric) (hg : g ≠ 0) (hε : 0 < ε) (hζ : 0 ≤ ζ)
    (hM₀ : 0 ≤ M₀) {j : ℕ} (hj : j ≤ CappedCG.termIndex H g ε ζ M₀) :
    equation_38 (CappedCG.damped H ε) g (CappedCG.y H g ε j) ≤
      CG.estimateFun (CappedCG.damped H ε : E →ₗ[ℝ] E) (-g) ε
        (CappedCG.tau (CappedCG.finalBound H g ε ζ M₀) ε) j
        (CG.estimateCenter (CappedCG.damped H ε : E →ₗ[ℝ] E) (-g) ε
          (CappedCG.tau (CappedCG.finalBound H g ε ζ M₀) ε) j) := by
  have hM : 0 ≤ CappedCG.finalBound H g ε ζ M₀ := CappedCG.bound_nonneg H g ε hM₀ _
  exact CG.energyFunctional_le_estimateFun_center (-g) (CappedCG.isSymmetric_damped hH) hε
    (L := CappedCG.finalBound H g ε ζ M₀ + 2 * ε) (by linarith) (CappedCG.tau_nonneg _ ε)
    (CappedCG.tau_lt_one _ ε).le (CappedCG.sq_one_sub_tau_le hε hM)
    (fun i hi => (CappedCG.inner_damped_p_pos_of_test_eq_none hH hg hε hζ hM₀
      (fun l hl => CappedCG.test_eq_none_of_lt_termIndex H g ε ζ M₀ hl) i hi).2)
    (fun i hi => by
      rw [iterate_r, map_neg, inner_neg_left, inner_neg_right, neg_neg, norm_neg]
      exact CappedCG.inner_damped_le_bound H g M₀ hε.le hi.le (Or.inr (Or.inr rfl))) hj

/-- **Displays (72)–(75)** of [royer2020newton]. Under the hypotheses of
`RoyerONeillWright.equation_60`, suppose also $M_0 \ge 0$ and $r_{\hat J} \ne 0$. Then, with $M$ and
$\tau$ the values returned by Algorithm 1,
$$\frac{\varepsilon}{2(M + 2\varepsilon)^2}\|r_{\hat J}\|^2 \le q(y_{\hat J}) - q(y_{\hat J+1})
  \le \tau^{\hat J}\Big(q(y_0) - q(y_{\hat J+1}) + \frac{\varepsilon}{2}\|y_0 -
  y_{\hat J+1}\|^2\Big) \le \tau^{\hat J}\|r_0\|\frac{1}{\varepsilon}\sum_{i=0}^{\hat J}\|r_i\|.$$

The first inequality is (74), the second combines (72)–(73), and the third is (75). The proof
specializes `CG.norm_residual_sq_le_energyFunctional_sub`, `CG.energyFunctional_sub_le_pow_mul`
and `CG.energyFunctional_zero_sub_add_le_sum`. -/
theorem equation_74 (hH : (H : E →ₗ[ℝ] E).IsSymmetric) (hε : 0 < ε) (hM₀ : 0 ≤ M₀)
    (hpJ : ε * ‖CappedCG.p H g ε (CappedCG.termIndex H g ε ζ M₀)‖ ^ 2 ≤
      ⟪CappedCG.p H g ε (CappedCG.termIndex H g ε ζ M₀),
        CappedCG.damped H ε (CappedCG.p H g ε (CappedCG.termIndex H g ε ζ M₀))⟫)
    (hrJ : CappedCG.r H g ε (CappedCG.termIndex H g ε ζ M₀) ≠ 0) (h57 : equation_57 H g ε ζ M₀) :
    ε / (2 * (CappedCG.finalBound H g ε ζ M₀ + 2 * ε) ^ 2) *
        ‖CappedCG.r H g ε (CappedCG.termIndex H g ε ζ M₀)‖ ^ 2 ≤
      equation_38 (CappedCG.damped H ε) g (CappedCG.y H g ε (CappedCG.termIndex H g ε ζ M₀)) -
        equation_38 (CappedCG.damped H ε) g
          (CappedCG.y H g ε (CappedCG.termIndex H g ε ζ M₀ + 1)) ∧
    equation_38 (CappedCG.damped H ε) g (CappedCG.y H g ε (CappedCG.termIndex H g ε ζ M₀)) -
        equation_38 (CappedCG.damped H ε) g
          (CappedCG.y H g ε (CappedCG.termIndex H g ε ζ M₀ + 1)) ≤
      CappedCG.tau (CappedCG.finalBound H g ε ζ M₀) ε ^ CappedCG.termIndex H g ε ζ M₀ *
        (equation_38 (CappedCG.damped H ε) g (CappedCG.y H g ε 0) -
          equation_38 (CappedCG.damped H ε) g
            (CappedCG.y H g ε (CappedCG.termIndex H g ε ζ M₀ + 1)) +
          ε / 2 * ‖CappedCG.y H g ε 0 -
            CappedCG.y H g ε (CappedCG.termIndex H g ε ζ M₀ + 1)‖ ^ 2) ∧
    CappedCG.tau (CappedCG.finalBound H g ε ζ M₀) ε ^ CappedCG.termIndex H g ε ζ M₀ *
        (equation_38 (CappedCG.damped H ε) g (CappedCG.y H g ε 0) -
          equation_38 (CappedCG.damped H ε) g
            (CappedCG.y H g ε (CappedCG.termIndex H g ε ζ M₀ + 1)) +
          ε / 2 * ‖CappedCG.y H g ε 0 -
            CappedCG.y H g ε (CappedCG.termIndex H g ε ζ M₀ + 1)‖ ^ 2) ≤
      CappedCG.tau (CappedCG.finalBound H g ε ζ M₀) ε ^ CappedCG.termIndex H g ε ζ M₀ *
        ‖CappedCG.r H g ε 0‖ *
          (1 / ε * ∑ i ∈ Finset.range (CappedCG.termIndex H g ε ζ M₀ + 1),
            ‖CappedCG.r H g ε i‖) := by
  obtain ⟨hp, hr, hAp⟩ := run_facts hε hpJ
  have hrJ' : (CG.iterate (CappedCG.damped H ε : E →ₗ[ℝ] E) (-g) 0
      (CappedCG.termIndex H g ε ζ M₀)).r ≠ 0 := by
    rw [iterate_r, neg_ne_zero]; exact hrJ
  have hM : 0 ≤ CappedCG.finalBound H g ε ζ M₀ := CappedCG.bound_nonneg H g ε hM₀ _
  have hL : 0 < CappedCG.finalBound H g ε ζ M₀ + 2 * ε := by linarith
  have hA := CappedCG.isSymmetric_damped (ε := ε) hH
  have hpos := CG.inner_apply_direction_pos_of_curvature_ge (-g) hA hε hp hrJ'
  have h60 : ∀ i ≤ CappedCG.termIndex H g ε ζ M₀,
      energyFunctional (CappedCG.damped H ε : E →ₗ[ℝ] E) (-g)
          (CG.iterate (CappedCG.damped H ε : E →ₗ[ℝ] E) (-g) 0 i).x -
        inner ℝ (CG.iterate (CappedCG.damped H ε : E →ₗ[ℝ] E) (-g) 0 i).r
          ((CG.iterate (CappedCG.damped H ε : E →ₗ[ℝ] E) (-g) 0
            (CappedCG.termIndex H g ε ζ M₀ + 1)).x -
            (CG.iterate (CappedCG.damped H ε : E →ₗ[ℝ] E) (-g) 0 i).x) +
        ε / 2 * ‖(CG.iterate (CappedCG.damped H ε : E →ₗ[ℝ] E) (-g) 0
            (CappedCG.termIndex H g ε ζ M₀ + 1)).x -
          (CG.iterate (CappedCG.damped H ε : E →ₗ[ℝ] E) (-g) 0 i).x‖ ^ 2 ≤
      energyFunctional (CappedCG.damped H ε : E →ₗ[ℝ] E) (-g)
        (CG.iterate (CappedCG.damped H ε : E →ₗ[ℝ] E) (-g) 0
          (CappedCG.termIndex H g ε ζ M₀ + 1)).x := fun i hi => by
    have := equation_60 hH hε hpJ h57 hi
    rw [iterate_r, inner_neg_left, sub_neg_eq_add]
    exact this
  have h74 := CG.norm_residual_sq_le_energyFunctional_sub (-g) hA hL hpos
    (hp _ le_rfl) hAp
  have h73 := CG.energyFunctional_sub_le_pow_mul (-g) hA hε hL (CappedCG.tau_nonneg _ ε)
    (CappedCG.tau_lt_one _ ε).le (CappedCG.sq_one_sub_tau_le hε hM)
    (fun i hi => hpos i hi.le) (fun i hi => hr i hi.le) (fun i hi => h60 i hi.le)
  have h75 := CG.energyFunctional_zero_sub_add_le_sum (-g) hA hε hpos hp
    (by simpa using h60 0 (Nat.zero_le _))
  simp only [iterate_r, norm_neg] at h74 h75
  have hy0 : CappedCG.y H g ε 0 = 0 := CappedCG.y_zero H g ε
  refine ⟨h74, ?_, ?_⟩
  · rw [hy0, zero_sub, norm_neg]
    exact h73
  · rw [hy0, zero_sub, norm_neg, mul_assoc _ ‖CappedCG.r H g ε 0‖]
    simp only [CappedCG.r_zero] at h75 ⊢
    exact mul_le_mul_of_nonneg_left h75 (pow_nonneg (CappedCG.tau_nonneg _ ε) _)

/-- **Displays (76)–(77)** of [royer2020newton]. Under the hypotheses of
`RoyerONeillWright.equation_60`, let $M_0 \ge 0$, let $M$, $\tau$ and $T$ be the values returned
by Algorithm 1, and suppose the non-strict form of (11),
$\sqrt T \tau^{\hat J/2}\|r_0\| \le \|r_{\hat J}\|$. Then
$$\|r_{\hat J}\| \le \frac{2(M + 2\varepsilon)^2}{\varepsilon^2}
  \frac{\tau^{\hat J/2}}{1 - \sqrt\tau}\|r_0\| = \sqrt T \tau^{\hat J/2} \|r_0\|.$$
Under the strict inequality (11) this is a contradiction, which proves Theorem 2
(`CappedCG.exists_slow_direction`).

The proof specializes `CG.norm_residual_le_of_curvature_ge` with $c = \sqrt T$, using the
expected decay $\|r_i\| \le \sqrt{T(M_i)} \tau(M_i)^{i/2} \|r_0\|$ for $i < \hat J$ checked by
Algorithm 1 and the monotonicity of $T$ and $\tau$ in $M$. -/
theorem equation_77 (hH : (H : E →ₗ[ℝ] E).IsSymmetric) (hε : 0 < ε) (hM₀ : 0 ≤ M₀)
    (hpJ : ε * ‖CappedCG.p H g ε (CappedCG.termIndex H g ε ζ M₀)‖ ^ 2 ≤
      ⟪CappedCG.p H g ε (CappedCG.termIndex H g ε ζ M₀),
        CappedCG.damped H ε (CappedCG.p H g ε (CappedCG.termIndex H g ε ζ M₀))⟫)
    (hslow : √(CappedCG.capT (CappedCG.finalBound H g ε ζ M₀) ε) *
        √(CappedCG.tau (CappedCG.finalBound H g ε ζ M₀) ε) ^ (CappedCG.termIndex H g ε ζ M₀) *
          ‖CappedCG.r H g ε 0‖ ≤ ‖CappedCG.r H g ε (CappedCG.termIndex H g ε ζ M₀)‖)
    (h57 : equation_57 H g ε ζ M₀) :
    ‖CappedCG.r H g ε (CappedCG.termIndex H g ε ζ M₀)‖ ≤
      2 * (CappedCG.finalBound H g ε ζ M₀ + 2 * ε) ^ 2 / ε ^ 2 *
        (√(CappedCG.tau (CappedCG.finalBound H g ε ζ M₀) ε) ^ CappedCG.termIndex H g ε ζ M₀ /
          (1 - √(CappedCG.tau (CappedCG.finalBound H g ε ζ M₀) ε))) * ‖CappedCG.r H g ε 0‖ ∧
    2 * (CappedCG.finalBound H g ε ζ M₀ + 2 * ε) ^ 2 / ε ^ 2 *
        (√(CappedCG.tau (CappedCG.finalBound H g ε ζ M₀) ε) ^ CappedCG.termIndex H g ε ζ M₀ /
          (1 - √(CappedCG.tau (CappedCG.finalBound H g ε ζ M₀) ε))) * ‖CappedCG.r H g ε 0‖ =
      √(CappedCG.capT (CappedCG.finalBound H g ε ζ M₀) ε) *
        √(CappedCG.tau (CappedCG.finalBound H g ε ζ M₀) ε) ^ CappedCG.termIndex H g ε ζ M₀ *
          ‖CappedCG.r H g ε 0‖ := by
  obtain ⟨hp, hr, hAp⟩ := run_facts hε hpJ
  set J := CappedCG.termIndex H g ε ζ M₀
  set M := CappedCG.finalBound H g ε ζ M₀ with hMdef
  have hM : 0 ≤ M := CappedCG.bound_nonneg H g ε hM₀ J
  have hL : 0 < M + 2 * ε := by linarith
  have key := CG.norm_residual_le_of_curvature_ge (-g) (CappedCG.isSymmetric_damped hH) hε hL
    (CappedCG.tau_nonneg M ε) (CappedCG.tau_lt_one M ε) (CappedCG.sq_one_sub_tau_le hε hM)
    hp (fun i hi => hr i hi.le) hAp (equation_57_lib h57)
    (c := √(CappedCG.capT M ε)) (fun i hi => by
      rw [iterate_r, iterate_r, norm_neg, norm_neg]
      rcases eq_or_ne i 0 with rfl | hi0
      · have := CappedCG.one_le_sqrt_capT hε hM
        simp only [pow_zero, mul_one]
        nlinarith [norm_nonneg (CappedCG.r H g ε 0)]
      · have h3 := ((CappedCG.curvature_ge_of_lt_termIndex H g ε ζ M₀ hi).2 hi0).2.2
        have hle : CappedCG.bound H g ε M₀ i ≤ M := CappedCG.bound_mono H g ε M₀ hi.le
        have h4 := CappedCG.decayBound_mono hε (CappedCG.bound_nonneg H g ε hM₀ i) hle i
        have := mul_le_mul_of_nonneg_right h4 (norm_nonneg (CappedCG.r H g ε 0))
        change _ ≤ CappedCG.decayBound M ε i * _
        linarith)
    (by
      rw [iterate_r, iterate_r, norm_neg, norm_neg]
      exact hslow)
  rw [iterate_r, iterate_r, norm_neg, norm_neg] at key
  exact ⟨key, CappedCG.two_mul_sq_div_mul_eq_sqrt_capT hε hM J _⟩

end RoyerONeillWright
