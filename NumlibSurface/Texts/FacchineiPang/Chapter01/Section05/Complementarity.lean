/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Complementarity.Function
import Numlib.Optimization.FischerBurmeister
import NumlibSurface.Texts.FacchineiPang.Chapter01.Section01

/-!
# Equation reformulations of nonlinear complementarity

Section 1.5.1 of [facchinei2003finite] introduces complementarity functions, whose zeros are the
nonnegative semiaxes. Applying one to the components of two vectors replaces nonnegativity and
orthogonality by a vector equation. The constrained slack formulation is also included.

## Main results

* `FacchineiPang.Chapter01.equation_1_5_1` characterizes nonlinear complementarity through slack
  equations.
* `FacchineiPang.Chapter01.definition_1_5_1` defines complementarity functions.
* `FacchineiPang.Chapter01.equation_1_5_2` replaces nonlinear complementarity by an unconstrained
  equation.
* Propositions 1.5.2–1.5.4 establish the Mangasarian, Fischer–Burmeister and LTKYF functions.

## Deviations from the source

* **Correction.** The Chen–Chen–Kanzow function is nondifferentiable at $(0,1)$, where the
  Fischer–Burmeister function is differentiable. Its square is continuously differentiable.
-/

namespace FacchineiPang.Chapter01

variable {n m : ℕ}

/-- **Equation (1.5.1)** of [facchinei2003finite]. A vector $x$ solves the nonlinear
complementarity problem for $F$ if and only if there is a vector $w$ such that
$(x,w)\ge 0$, $w-F(x)=0$, and $w\circ x=0$. The product is coordinatewise. -/
theorem equation_1_5_1
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    definition_1_1_5 F x ↔ ∃ w : Fin n → ℝ, 0 ≤ (WithLp.ofLp x, w) ∧
      Complementarity.slackResidual (fun y ↦ WithLp.ofLp (F (WithLp.toLp 2 y)))
        (WithLp.ofLp x, w) = 0 := by
  rw [equation_1_1_5, Complementarity.exists_nonneg_slackResidual_eq_zero_iff]

/-- **Definition 1.5.1** of [facchinei2003finite]. A **C-function** is a scalar function $\psi$ on
the real plane with $\psi(a,b)=0$ if and only if $a,b\ge 0$ and $ab=0$. -/
abbrev definition_1_5_1 := Complementarity.IsComplementarityFunction

/-- **Section 1.5.1** of [facchinei2003finite]. The minimum of two real coordinates is a
C-function. -/
theorem min_isCFunction : definition_1_5_1 (fun p ↦ min p.1 p.2) :=
  Complementarity.isComplementarityFunction_min

/-- **Section 1.5.1** of [facchinei2003finite]. For a C-function $\psi$, a point $x$ solves
the nonlinear complementarity problem for $F$ if and only if all the entries
$\psi(x_i,F_i(x))$ vanish. -/
theorem ncp_iff_residual_eq_zero (ψ : ℝ × ℝ → ℝ) (hψ : definition_1_5_1 ψ)
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    definition_1_1_5 F x ↔
      Complementarity.residual ψ WithLp.ofLp (fun y ↦ WithLp.ofLp (F y)) x = 0 :=
  equation_1_1_5.trans
    (hψ.residual_eq_zero_iff WithLp.ofLp (fun y ↦ WithLp.ofLp (F y)) x).symm

/-- **Equation (1.5.2)** of [facchinei2003finite]. A point $x$ solves the nonlinear
complementarity problem for $F$ if and only if the coordinatewise minimum of $x$ and $F(x)$
vanishes. -/
theorem equation_1_5_2
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    definition_1_1_5 F x ↔ (fun i ↦ min (x i) (F x i)) = 0 :=
  ncp_iff_residual_eq_zero _ min_isCFunction F x

/-- **Equation (1.5.3)** of [facchinei2003finite]. Let $G,H:\mathbb R^n\to\mathbb R^m$.
The vectors $G(x),H(x)$ are nonnegative and complementary exactly when their
coordinatewise minimum is zero. -/
theorem equation_1_5_3
    (G H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    (∀ i, 0 ≤ G x i ∧ 0 ≤ H x i ∧ G x i * H x i = 0) ↔
      Complementarity.residual (fun p ↦ min p.1 p.2)
        (fun y ↦ WithLp.ofLp (G y)) (fun y ↦ WithLp.ofLp (H y)) x = 0 :=
  (Complementarity.isComplementarityFunction_min.residual_eq_zero_iff
    (fun y ↦ WithLp.ofLp (G y)) (fun y ↦ WithLp.ofLp (H y)) x).symm

/-- **Equation (1.5.4)** of [facchinei2003finite]. The mixed complementarity system with
stationarity $\mathbf L(x,\mu,\lambda)=0$, equality constraints $h(x)=0$, and
$0\le\lambda\perp-g(x)\ge 0$ is equivalent to the same stationarity and equality equations
together with $\min(\lambda,-g(x))=0$ coordinatewise. -/
theorem equation_1_5_4 {l : ℕ}
    (L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℝ (Fin n))
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin l))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (μ : EuclideanSpace ℝ (Fin l))
    (lam : EuclideanSpace ℝ (Fin m)) :
    (L x μ lam = 0 ∧ h x = 0 ∧ (∀ i, 0 ≤ lam i ∧ 0 ≤ -g x i ∧ lam i * (-g x i) = 0)) ↔
      L x μ lam = 0 ∧ h x = 0 ∧ (fun i ↦ min (lam i) (-g x i)) = 0 :=
  and_congr_right fun _ ↦ and_congr_right fun _ ↦
    (Complementarity.isComplementarityFunction_min.residual_eq_zero_iff
      (fun _ : Unit ↦ WithLp.ofLp lam) (fun _ ↦ fun i ↦ -g x i) ()).symm

/-- **Section 1.5.1** of [facchinei2003finite]. The Mangasarian function is
$\psi_{\mathrm{Man}}(a,b)=\zeta(|a-b|)-\zeta(b)-\zeta(a)$. -/
abbrev mangasarianFunction := Complementarity.mangasarian

/-- **Proposition 1.5.2** of [facchinei2003finite]. For any strictly increasing real function
$\zeta$ with $\zeta(0)=0$, its Mangasarian function is a C-function. -/
theorem proposition_1_5_2 (ζ : ℝ → ℝ) (hζ : StrictMono ζ) (h₀ : ζ 0 = 0) :
    definition_1_5_1 (mangasarianFunction ζ) :=
  Complementarity.isComplementarityFunction_mangasarian hζ h₀

/-- **Section 1.5.1** of [facchinei2003finite]. For $\zeta(t)=t$, the Mangasarian function
is $-2\min(a,b)$. -/
theorem mangasarianFunction_id (a b : ℝ) : mangasarianFunction id (a, b) = -2 * min a b :=
  Complementarity.mangasarian_id a b

/-- **Section 1.5.1** of [facchinei2003finite]. The Fischer–Burmeister function is
$\psi_{\mathrm{FB}}(a,b)=\sqrt{a^2+b^2}-(a+b)$. -/
noncomputable def fischerBurmeisterFunction (p : ℝ × ℝ) : ℝ :=
  Numlib.Optimization.fischerBurmeister p.1 p.2

/-- **Proposition 1.5.3** of [facchinei2003finite]. The Fischer–Burmeister function is a
C-function, and its square is continuously differentiable on the real plane. -/
theorem proposition_1_5_3 :
    definition_1_5_1 fischerBurmeisterFunction ∧
      ContDiff ℝ 1 (fun p ↦ fischerBurmeisterFunction p ^ 2) :=
  ⟨fun _ _ ↦ Numlib.Optimization.fischerBurmeister_eq_zero_iff,
    Numlib.Optimization.contDiff_fischerBurmeister_sq⟩

/-- **Section 1.5.1** of [facchinei2003finite]. The Chen–Chen–Kanzow function is
$\psi_{\mathrm{CCK}}(a,b)=\psi_{\mathrm{FB}}(a,b)-\tau\max(0,a)\max(0,b)$. -/
noncomputable def chenChenKanzowFunction (τ : ℝ) (p : ℝ × ℝ) : ℝ :=
  Numlib.Optimization.chenChenKanzow τ p.1 p.2

/-- **Section 1.5.1** of [facchinei2003finite]. For $\tau>0$, the Chen–Chen–Kanzow function
is a C-function and its square is continuously differentiable.

**Correction.** The printed text attributes the differentiability properties of the
Fischer–Burmeister function to this variant. The square is continuously differentiable.
The variant itself fails to be differentiable at $(0,1)$, where the Fischer–Burmeister
function is differentiable. See `FacchineiPang.Chapter01.chenChenKanzowFunction_not_differentiable`.
-/
theorem chenChenKanzowFunction_isCFunction {τ : ℝ} (hτ : 0 < τ) :
    definition_1_5_1 (chenChenKanzowFunction τ) ∧
      ContDiff ℝ 1 (fun p ↦ chenChenKanzowFunction τ p ^ 2) :=
  ⟨fun _ _ ↦ Numlib.Optimization.chenChenKanzow_eq_zero_iff hτ.le,
    Numlib.Optimization.contDiff_chenChenKanzow_sq hτ.le⟩

/-- For $\tau>0$, the Chen–Chen–Kanzow function fails to be differentiable at $(0,1)$,
where the Fischer–Burmeister function is differentiable. -/
theorem chenChenKanzowFunction_not_differentiable {τ : ℝ} (hτ : 0 < τ) :
    (¬ DifferentiableAt ℝ (chenChenKanzowFunction τ) (0, 1)) ∧
      DifferentiableAt ℝ fischerBurmeisterFunction (0, 1) :=
  ⟨Numlib.Optimization.not_differentiableAt_chenChenKanzow_zero_one hτ,
    (Numlib.Optimization.contDiffAt_fischerBurmeister (n := 1) (p := (0, 1))
      (by simp)).differentiableAt one_ne_zero⟩

/-- **Section 1.5.1** of [facchinei2003finite]. A function belongs to $\Phi_1$ or $\Phi_2$
if it is continuous, takes nonnegative real values, and vanishes at $t$ exactly when
$t\le 0$. The input type is the real line or the real plane, respectively. -/
abbrev isPhi {α : Type*} [TopologicalSpace α] [Preorder α] [Zero α] (φ : α → ℝ) :=
  Complementarity.IsNonpositivePenalty φ

/-- **Section 1.5.1** of [facchinei2003finite]. The LTKYF function associated with scalar penalties
$\phi_1,\phi_2$ is $\psi_{\mathrm{LTKYF}}(a,b)=\phi_1(ab)+\phi_2(-a,-b)$. -/
abbrev ltkyfFunction := Complementarity.ltkyf

/-- **Proposition 1.5.4** of [facchinei2003finite]. If $\phi_1\in\Phi_1$ and $\phi_2\in\Phi_2$,
then the LTKYF function built from the two penalties is a C-function. -/
theorem proposition_1_5_4 (φ₁ : ℝ → ℝ) (φ₂ : ℝ × ℝ → ℝ)
    (h₁ : isPhi φ₁) (h₂ : isPhi φ₂) :
    definition_1_5_1 (ltkyfFunction φ₁ φ₂) :=
  Complementarity.isComplementarityFunction_ltkyf h₁ h₂

/-- **Section 1.5.1** of [facchinei2003finite]. For a positive integer $r$, the function
$(t_1,t_2)\mapsto(\max(0,t_1)^2+\max(0,t_2)^2)^r$ belongs to $\Phi_2$. -/
theorem sum_sq_max_pow_isPhi {r : ℕ} (hr : 0 < r) :
    isPhi (fun p : ℝ × ℝ ↦ (max 0 p.1 ^ 2 + max 0 p.2 ^ 2) ^ r) :=
  Complementarity.isNonpositivePenalty_sum_sq_max_pow hr

/-- **Section 1.5.1** of [facchinei2003finite]. For a positive integer $r$, the penalty
$(t_1,t_2)\mapsto(\max(0,t_1)^2+\max(0,t_2)^2)^r$ is continuously differentiable. -/
theorem contDiff_sum_sq_max_pow {r : ℕ} (_hr : 0 < r) :
    ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ (max 0 p.1 ^ 2 + max 0 p.2 ^ 2) ^ r) :=
  Complementarity.contDiff_one_sum_sq_max_pow r

/-- **Equation (1.5.5)** of [facchinei2003finite]. The LTKYF function from the positive part and
the sum of the positive parts gives the equation
$\max(0,x_iF_i(x))+\max(0,-x_i)+\max(0,-F_i(x))=0$ at each coordinate of the nonlinear
complementarity problem. -/
theorem equation_1_5_5
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    definition_1_1_5 F x ↔
      ∀ i, max 0 (x i * F x i) + max 0 (-x i) + max 0 (-F x i) = 0 := by
  rw [equation_1_1_5]
  refine forall_congr' fun i ↦ ?_
  simpa only [Complementarity.ltkyf, add_assoc] using
    (proposition_1_5_4 _ _ Complementarity.isNonpositivePenalty_max
      Complementarity.isNonpositivePenalty_sum_max (x i) (F x i)).symm

/-- **Equation (1.5.6)** of [facchinei2003finite]. The absolute product and the two negative parts
give the equation $|x_iF_i(x)|+\max(0,-x_i)+\max(0,-F_i(x))=0$ at each coordinate of the
nonlinear complementarity problem. -/
theorem equation_1_5_6
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    definition_1_1_5 F x ↔
      ∀ i, |x i * F x i| + max 0 (-x i) + max 0 (-F x i) = 0 := by
  rw [equation_1_1_5]
  exact forall_congr' fun i ↦
    (Complementarity.isComplementarityFunction_abs_mul_add_max (x i) (F x i)).symm

end FacchineiPang.Chapter01
