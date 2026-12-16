/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Numlib.Analysis.InnerProductSpace.Energy
import Numlib.NumericalLinearAlgebra.Krylov.Convergence.Polynomial
import Numlib.Optimization.Subproblem.KrylovConvergence

/-!
# Decrease of the objective at the Krylov subproblem solutions

Let $E$ be a finite-dimensional real inner product space, $H : E \to E$ a symmetric continuous
linear operator with extreme eigenvalues $\lambda_1 \le \lambda_n$, $g \in E$, and
$\mathcal{K}_k = \mathcal{K}_k(H, g)$ the Krylov subspaces. Write $q$ for the quadratic model
`Subproblem.quadModel g H` and $q^R$ for the regularized model `Subproblem.regModel g H σ p`. A
global solution $x_*$ of the trust-region or the regularization subproblem solves
$(H + \mu_* I) x_* = -g$ with $H + \mu_* I \succeq 0$. This file proves that the minimizers $x_k$ of
the subproblems restricted to $\mathcal{K}_k$ approach the optimal value at a linear rate:
$$q(x_k) - q(x_*) \le 36 \bigl[q(0) - q(x_*)\bigr]
  \exp\Bigl(-4k\sqrt{\tfrac{\lambda_1 + \mu_*}{\lambda_n + \mu_*}}\Bigr),$$
and the same with $q^R$ for every regularization power $p > 2$. This is Theorem 1 (4) and Corollary
3 of [carmon2018analysis], in the form of Theorem 3.1 of [gould2020error]. Applied to the data
compressed to $\mathcal{K}_G$, $G = \operatorname{grade}(H, g)$, it compares $x_k$ with the solution
on $\mathcal{K}_G$ (Corollary 3.2 of [gould2020error]). The file ends with the algebraic relation
between the objective error and the residual of Appendix A of [gould2020error].

## Main results

* `Subproblem.exists_mem_krylov_sub_le_of_shifted`: if $A = H + \mu I$ has spectrum in
  $[\alpha, \beta]$ with $\alpha > 0$ and $A z = -g$, some $y \in \mathcal{K}_k$ has
  $\|y - z\| \le \varepsilon \|z\|$ and $\|y - z\|_A \le \varepsilon \|z\|_A$ for
  $\varepsilon = 2 e^{-2k\sqrt{\alpha/\beta}}$.
* `Subproblem.exists_mem_krylov_norm_le_quadModel_sub_le`: a competitor $x \in \mathcal{K}_k$ with
  $\|x\| \le \|z\|$ and $q(x) - q(z) \le (18 \|z\|_A^2 + 4\mu\|z\|^2) e^{-4k\sqrt{\alpha/\beta}}$.
* `Subproblem.quadModel_krylov_sub_le_trustRegion`: the linear rate for the trust region.
* `Subproblem.regModel_sub_eq_of_shifted`, `Subproblem.regRadial_sub_le`: the shifted-system
  identity for $q^R$, and a second-order bound on its radial part for $2 \le p \le 3$.
* `Subproblem.exists_mem_krylov_regModel_sub_le`, `Subproblem.regModel_krylov_sub_le`: the linear
  rate for the regularization, for every $p > 2$.
* `Subproblem.quadModel_krylov_sub_le_grade_trustRegion`, `Subproblem.regModel_krylov_sub_le_grade`:
  the comparison with the solutions on $\mathcal{K}_{\operatorname{grade}}$.
* `Subproblem.inner_residual_inverse_eq`, `Subproblem.norm_sq_le_mul_inner_inverse`: the identity
  between $\langle r, (H + \mu_m I)^{-1} r \rangle$ and the objective error, and the bound
  $\|r\|^2 \le \beta \langle r, B r \rangle$.

## Proof outline

Following §2.4 of [carmon2018analysis], the Krylov spaces of $H$ and of $A = H + \mu_* I$ agree, and
the Chebyshev residual polynomial $r$ of degree $k$ on $[\alpha, \beta]$,
$\alpha = \lambda_1 + \mu_*$, $\beta = \lambda_n + \mu_*$, gives $y = -p(A) g \in \mathcal{K}_k$
with $y - x_* = -r(A) x_*$. For the trust region, $y$ is rescaled to a point $x$ with
$\|x\| \le \|x_*\|$ and a norm deficit of second order, and the shifted-system identity
$q(x) - q(x_*) = \frac12\|x - x_*\|_A^2 + \frac{\mu_*}{2}(\|x_*\|^2 - \|x\|^2)$ gives the bound. For
the regularization with $p \ge 3$ the same point works, because
$q^R(x) - q^R(x_*) \le q(x) - q(x_*)$ for $\|x\| \le \|x_*\|$. For $2 < p < 3$ the unscaled point
$y$ is used instead: the radial part $\psi(\rho) = \frac{\sigma}{p}\rho^p - \frac{\mu_*}{2}\rho^2$
has a critical point at $\|x_*\|$, so its error is of second order. In the degenerate cases
$\alpha = 0$ or $36 e^{-4k\sqrt{\alpha/\beta}} \ge 1$ the competitor $0$ suffices.

The compressed problems on $\mathcal{K}_G$ have the same values on $\mathcal{K}_k$, $k \le G$, and
their $k$-th Krylov spaces are the $\mathcal{K}_k$; for $k \ge G$ the bound holds because
$\mathcal{K}_G \subseteq \mathcal{K}_k$.

## Implementation notes

* The spectral bounds of `Subproblem.exists_mem_krylov_sub_le_of_shifted` and
  `Subproblem.exists_mem_krylov_norm_le_quadModel_sub_le` are `LinearMap.IsSymmetricBoundedBy`
  for $H + \mu I$; these two results hold in every real inner product space. The extreme
  eigenvalues give such bounds by `Subproblem.isSymmetricBoundedBy_add_smul_one`.
* The minimizers $x_k$ enter only through `IsMinOn` on $\mathcal{K}_k$ (or
  $\mathcal{K}_k \cap \bar B(0, \Delta)$); their membership in the set is not needed.
* In the comparison with the grade, $\theta_1$ and $\theta_G$ are `Subproblem.leftmost` and
  `Subproblem.rightmost` of the compression `Subproblem.compressionL H K` with
  $K = \mathcal{K}_G$, and the solution $x_G$ is described through the compressed data
  $(P g, P H|)$ on $\mathcal{K}_G$.
* The radial bound `Subproblem.regRadial_sub_le` has the constant $(p - 2)(3 + 2\varepsilon)/(2p)$,
  which comes from Bernoulli's inequality $t^{p-2} \le 1 + (p - 2)(t - 1)$; it is at most
  $\frac{11}{12}(p - 2)$ for $\varepsilon \le 1/3$.
-/

open Set Metric Polynomial Krylov
open scoped RealInnerProductSpace

namespace Subproblem

/-! ### Polynomial approximation in the Krylov space -/

section Approximation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {H : E →L[ℝ] E} {g : E}

/-- $\mathcal{K}_k$ denotes the Krylov subspace $\mathcal{K}_k(H, g)$. -/
local notation "𝒦ₕ[" k "]" => 𝒦[(H : E →ₗ[ℝ] E), g] k

/-- For $0 < \alpha \le \beta$ and every $k \in \mathbb{N}$,
$$2 q(\beta/\alpha)^k \le 2 \exp\bigl(-2k\sqrt{\alpha/\beta}\bigr),$$
where $q$ is the convergence factor `Subproblem.convFactor`. -/
theorem two_mul_convFactor_pow_le_exp {α β : ℝ} (hα : 0 < α) (hαβ : α ≤ β) (k : ℕ) :
    2 * convFactor (β / α) ^ k ≤ 2 * Real.exp (-2 * k * √(α / β)) := by
  have hκ : 1 ≤ β / α := (one_le_div hα).2 hαβ
  have h1 := convFactor_le_exp hκ
  have h0 := convFactor_nonneg hκ
  have hβ : 0 < β := hα.trans_le hαβ
  have hs : √(α / β) = (√(β / α))⁻¹ := by rw [← Real.sqrt_inv, inv_div]
  calc 2 * convFactor (β / α) ^ k ≤ 2 * Real.exp (-2 / √(β / α)) ^ k := by gcongr
    _ = 2 * Real.exp (-2 * k * √(α / β)) := by
      rw [← Real.exp_natCast_mul, hs, div_eq_mul_inv]
      ring_nf

/-- In the energy norm $\|x\|_A$ of a symmetric coercive operator $A$ (a symmetric positive
definite operator in finite dimension), $\|c u + d v\|_A \le |c| \, \|u\|_A + |d| \, \|v\|_A$. -/
theorem energyNorm_smul_add_smul_le {A : E →ₗ[ℝ] E} (hA : A.IsSymmetricCoercive) (c d : ℝ)
    (u v : E) :
    energyNorm A (c • u + d • v) ≤ |c| * energyNorm A u + |d| * energyNorm A v := by
  rw [← WithEnergy.norm_equiv A hA, ← WithEnergy.norm_equiv A hA u,
    ← WithEnergy.norm_equiv A hA v, map_add, map_smul, map_smul]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]

/-- For a symmetric coercive operator $A$ on a real inner product space,
$\|x\|_A^2 = \langle x, A x \rangle$. -/
private theorem energyNorm_sq_eq_inner {A : E →ₗ[ℝ] E} (hA : A.IsSymmetricCoercive) (x : E) :
    energyNorm A x ^ 2 = ⟪x, A x⟫ := by
  rw [hA.energyNorm_sq, RCLike.re_to_real, real_inner_comm]

/-- **Polynomial approximation of a shifted solution in the Krylov space** (Lemma 1 of
[carmon2018analysis]). Let $H$ be a continuous linear operator on a real inner product space $E$,
let $\mu \in \mathbb{R}$, $A = H + \mu I$, and let $0 < \alpha$ and $\beta$ satisfy
$$\alpha \|v\|^2 \le \langle A v, v \rangle \le \beta \|v\|^2 \quad \text{for all } v \in E,$$
with $A$ symmetric. Let $z \in E$ solve $A z = -g$, let $k \in \mathbb{N}$, and put
$\varepsilon = 2 \exp\bigl(-2k\sqrt{\alpha/\beta}\bigr)$. Then there is
$y \in \mathcal{K}_k(H, g)$ with
$$\|y - z\| \le \varepsilon \|z\| \quad \text{and} \quad
  \langle y - z, A (y - z) \rangle \le \varepsilon^2 \langle z, A z \rangle.$$

The bounds on $A$ are `LinearMap.IsSymmetricBoundedBy`. The vector is $y = -p(A) g$ for the
polynomial $p$ of `Matrix.exists_degree_lt_abs_one_sub_mul_eval_le`, of degree less than $k$
with $|1 - t p(t)| \le 2 q(\beta/\alpha)^k$ on $[\alpha, \beta]$; then
$y - z = -(1 - A p(A)) z$, and `Subproblem.convFactor_le_exp` gives the exponential form. -/
theorem exists_mem_krylov_sub_le_of_shifted {μ α β : ℝ}
    (hA : ((H + μ • (1 : E →L[ℝ] E) : E →L[ℝ] E) : E →ₗ[ℝ] E).IsSymmetricBoundedBy α β)
    (hα : 0 < α) {z : E} (hz : (H + μ • (1 : E →L[ℝ] E)) z = -g) (k : ℕ) :
    ∃ y ∈ 𝒦ₕ[k], ‖y - z‖ ≤ 2 * Real.exp (-2 * k * √(α / β)) * ‖z‖ ∧
      ⟪y - z, (H + μ • (1 : E →L[ℝ] E)) (y - z)⟫ ≤
        (2 * Real.exp (-2 * k * √(α / β))) ^ 2 * ⟪z, (H + μ • (1 : E →L[ℝ] E)) z⟫ := by
  set S : E →L[ℝ] E := H + μ • (1 : E →L[ℝ] E) with hS
  set A : E →ₗ[ℝ] E := (S : E →ₗ[ℝ] E) with hAdef
  set ε := 2 * Real.exp (-2 * k * √(α / β)) with hε
  rcases lt_or_ge β α with hβα | hαβ
  · -- Only the zero space admits bounds with `β < α`.
    have h0 : ∀ v : E, v = 0 := fun v => by
      have h1 := hA.le_re_inner v
      have h2 := hA.re_inner_le v
      have h3 : (α - β) * ‖v‖ ^ 2 ≤ 0 := by nlinarith
      have h4 : ‖v‖ ^ 2 ≤ 0 :=
        nonpos_of_mul_nonpos_right (by linarith) (by linarith : (0 : ℝ) < α - β) |>.trans le_rfl
      exact norm_eq_zero.1 (by nlinarith [norm_nonneg v])
    refine ⟨0, zero_mem _, ?_, ?_⟩ <;> simp [h0 z]
  have hcoer : A.IsSymmetricCoercive := hA.isSymmetricCoercive hα
  obtain ⟨p, hpdeg, hp⟩ := Matrix.exists_degree_lt_abs_one_sub_mul_eval_le hα hαβ k
  set r : ℝ[X] := 1 - p * X with hr
  have hsup : sSup ((fun t => |r.eval t|) '' Set.Icc α β) ≤ ε := by
    refine csSup_le ((Set.nonempty_Icc.2 hαβ).image _) ?_
    rintro _ ⟨t, ht, rfl⟩
    have h1 : |r.eval t| = |1 - t * p.eval t| := by simp [r, mul_comm]
    exact h1.le.trans ((hp t ht).trans (two_mul_convFactor_pow_le_exp hα hαβ k))
  have hmap : r.map (algebraMap ℝ ℝ) = r := by simp
  set y : E := aeval A p (-g) with hy
  have hymem : y ∈ 𝒦ₕ[k] := by
    rw [← subspace_add_smul_one H μ g k, hy, map_neg]
    exact neg_mem (Krylov.aeval_apply_mem_subspace _ _ hpdeg)
  have hyz : y - z = -(aeval A r z) := by
    have hAz : A z = -g := hz
    rw [hy, ← hAz, hr, map_sub, map_one, map_mul, aeval_X, LinearMap.sub_apply,
      Module.End.mul_apply, Module.End.one_apply]
    abel
  refine ⟨y, hymem, ?_, ?_⟩
  · have h := hA.norm_aeval_map_apply_le r z
    rw [hmap] at h
    rw [hyz, norm_neg]
    exact h.trans (mul_le_mul_of_nonneg_right hsup (norm_nonneg z))
  · have h := hA.energyNorm_aeval_map_apply_le hα r z
    rw [hmap] at h
    have h' : energyNorm A (aeval A r z) ≤ ε * energyNorm A z :=
      h.trans (mul_le_mul_of_nonneg_right hsup (energyNorm_nonneg A z))
    have hsq := pow_le_pow_left₀ (energyNorm_nonneg A _) h' 2
    rw [mul_pow, energyNorm_sq_eq_inner hcoer, energyNorm_sq_eq_inner hcoer] at hsq
    have hneg : ⟪y - z, S (y - z)⟫ = ⟪aeval A r z, A (aeval A r z)⟫ := by
      rw [hyz, map_neg, inner_neg_neg]
      rfl
    rw [hneg]
    exact hsq

/-- $(2 e^{-2kx})^2 = 4 e^{-4kx}$. -/
theorem two_mul_exp_sq (k x : ℝ) :
    (2 * Real.exp (-2 * k * x)) ^ 2 = 4 * Real.exp (-4 * k * x) := by
  rw [mul_pow, sq (Real.exp _), ← Real.exp_add]
  ring_nf

/-- The rescaling of the Krylov competitor. Let $Y, \varepsilon \ge 0$ and $Z$ satisfy
$|Y - Z| \le \varepsilon Z$ (so $Z \ge 0$). Then there is $c \in [0, 2]$ with
$|c - 1| \le \varepsilon$, $c Y \le Z$ and $Z^2 - (c Y)^2 \le 2 \varepsilon^2 Z^2$. The choice is
$c = Z / Y$ if $Y > Z$, and $c = (2Z - Y)/Z$ if $Y \le Z$ and $Z > 0$. -/
theorem exists_scale_of_abs_sub_le {Y Z ε : ℝ} (hY : 0 ≤ Y) (hε : 0 ≤ ε)
    (h : |Y - Z| ≤ ε * Z) :
    ∃ c : ℝ, 0 ≤ c ∧ c ≤ 2 ∧ |c - 1| ≤ ε ∧ c * Y ≤ Z ∧ Z ^ 2 - (c * Y) ^ 2 ≤ 2 * ε ^ 2 * Z ^ 2 := by
  have hZ : 0 ≤ Z := by
    by_contra hZ
    have hZ' : Z < 0 := lt_of_not_ge hZ
    nlinarith [le_abs_self (Y - Z), mul_nonpos_of_nonneg_of_nonpos hε hZ'.le]
  have h1 := le_abs_self (Y - Z)
  have h2 := neg_abs_le (Y - Z)
  rcases lt_or_ge Z Y with hZY | hYZ
  · have hY0 : 0 < Y := hZ.trans_lt hZY
    refine ⟨Z / Y, div_nonneg hZ hY0.le, ?_, ?_, ?_, ?_⟩
    · rw [div_le_iff₀ hY0]; linarith
    · rw [abs_le]
      constructor
      · rw [le_sub_iff_add_le, ← sub_eq_neg_add, le_div_iff₀ hY0]
        nlinarith
      · rw [sub_le_iff_le_add, div_le_iff₀ hY0]; nlinarith
    · rw [div_mul_cancel₀ _ hY0.ne']
    · rw [div_mul_cancel₀ _ hY0.ne', sub_self]; positivity
  rcases hZ.eq_or_lt with rfl | hZ0
  · have : Y = 0 := le_antisymm hYZ hY
    subst this
    refine ⟨1, zero_le_one, by norm_num, by simpa using hε, by simp, by simp⟩
  · have hc : (2 * Z - Y) / Z = 1 + (Z - Y) / Z := by field_simp; ring
    have hd0 : 0 ≤ (Z - Y) / Z := div_nonneg (by linarith) hZ0.le
    have hd1 : (Z - Y) / Z ≤ ε := by rw [div_le_iff₀ hZ0]; linarith
    have hd2 : (Z - Y) / Z ≤ 1 := by rw [div_le_iff₀ hZ0]; linarith
    have hw : (2 * Z - Y) / Z * Y = Z - (Z - Y) ^ 2 / Z := by field_simp; ring
    have hq : (Z - Y) ^ 2 / Z ≤ ε ^ 2 * Z := by
      rw [div_le_iff₀ hZ0]
      have : (Z - Y) ^ 2 ≤ (ε * Z) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
      nlinarith
    have hq0 : 0 ≤ (Z - Y) ^ 2 / Z := by positivity
    have hwle : (Z - Y) ^ 2 / Z ≤ Z := by
      rw [div_le_iff₀ hZ0]; nlinarith
    refine ⟨(2 * Z - Y) / Z, by rw [hc]; linarith, by rw [hc]; linarith, ?_, ?_, ?_⟩
    · rw [hc, add_sub_cancel_left, abs_of_nonneg hd0]; exact hd1
    · rw [hw]; linarith
    · rw [hw]
      nlinarith

/-- **The feasible Krylov competitor** ([carmon2018analysis], (7)–(10)). Let $H$ be a continuous
linear operator on a real inner product space $E$, $\mu \ge 0$, $A = H + \mu I$ symmetric with
$\alpha \|v\|^2 \le \langle A v, v \rangle \le \beta \|v\|^2$ for all $v$ and some $\alpha > 0$,
and let $A z = -g$. Then for every $k \in \mathbb{N}$ there is $x \in \mathcal{K}_k(H, g)$ with
$\|x\| \le \|z\|$ and
$$q(x) - q(z) \le \bigl(18 \langle z, A z \rangle + 4 \mu \|z\|^2\bigr)
  \exp\bigl(-4k\sqrt{\alpha/\beta}\bigr),$$
where $q$ is the quadratic model `Subproblem.quadModel g H`.

The bounds on $A$ are `LinearMap.IsSymmetricBoundedBy`; for the extreme eigenvalues one takes
$\alpha = \lambda_1 + \mu$ and $\beta = \lambda_n + \mu$. The point is $x = c y$ for the vector $y$
of `Subproblem.exists_mem_krylov_sub_le_of_shifted`, rescaled so that $\|x\| \le \|z\|$ with a
norm deficit of second order in $\varepsilon = 2\exp(-2k\sqrt{\alpha/\beta})$; the bound follows
from the shifted-system identity `Subproblem.quadModel_sub_eq_of_shifted`. -/
theorem exists_mem_krylov_norm_le_quadModel_sub_le {μ α β : ℝ} (hμ : 0 ≤ μ)
    (hA : ((H + μ • (1 : E →L[ℝ] E) : E →L[ℝ] E) : E →ₗ[ℝ] E).IsSymmetricBoundedBy α β)
    (hα : 0 < α) {z : E} (hz : (H + μ • (1 : E →L[ℝ] E)) z = -g) (k : ℕ) :
    ∃ x ∈ 𝒦ₕ[k], ‖x‖ ≤ ‖z‖ ∧ quadModel g H x - quadModel g H z ≤
      (18 * ⟪z, (H + μ • (1 : E →L[ℝ] E)) z⟫ + 4 * μ * ‖z‖ ^ 2) *
        Real.exp (-4 * k * √(α / β)) := by
  set S : E →L[ℝ] E := H + μ • (1 : E →L[ℝ] E) with hS
  set A : E →ₗ[ℝ] E := (S : E →ₗ[ℝ] E) with hAdef
  set ε := 2 * Real.exp (-2 * k * √(α / β)) with hε
  have hcoer : A.IsSymmetricCoercive := hA.isSymmetricCoercive hα
  have hHsym : (H : E →ₗ[ℝ] E).IsSymmetric := by
    have h := hA.isSymmetric
    intro u v
    have := h u v
    simp only [hAdef, hS, ContinuousLinearMap.coe_coe, add_apply,
      smul_apply, one_apply_eq_self, inner_add_left,
      inner_add_right, inner_smul_left, inner_smul_right, conj_trivial] at this
    rw [real_inner_comm v u] at this
    simpa using this
  obtain ⟨y, hy, hyn, hye⟩ := exists_mem_krylov_sub_le_of_shifted hA hα hz k
  have hε0 : 0 ≤ ε := by positivity
  have hε2 : ε ^ 2 = 4 * Real.exp (-4 * k * √(α / β)) := two_mul_exp_sq _ _
  have habs : |‖y‖ - ‖z‖| ≤ ε * ‖z‖ := (abs_norm_sub_norm_le y z).trans hyn
  obtain ⟨c, hc0, hc2, hc1, hcy, hcsq⟩ := exists_scale_of_abs_sub_le (norm_nonneg y) hε0 habs
  have hnx : ‖c • y‖ = c * ‖y‖ := by rw [norm_smul, Real.norm_of_nonneg hc0]
  refine ⟨c • y, Submodule.smul_mem _ c hy, by rw [hnx]; exact hcy, ?_⟩
  -- the energy-norm bound
  have hdecomp : c • y - z = c • (y - z) + (c - 1) • z := by
    rw [smul_sub, sub_smul, one_smul]; abel
  have hEyz : energyNorm A (y - z) ≤ ε * energyNorm A z := by
    have h1 : energyNorm A (y - z) ^ 2 ≤ (ε * energyNorm A z) ^ 2 := by
      rw [mul_pow, energyNorm_sq_eq_inner hcoer, energyNorm_sq_eq_inner hcoer]
      exact hye
    exact (pow_le_pow_iff_left₀ (energyNorm_nonneg A _)
      (mul_nonneg hε0 (energyNorm_nonneg A _)) two_ne_zero).1 h1
  have hE : energyNorm A (c • y - z) ≤ 3 * ε * energyNorm A z := by
    rw [hdecomp]
    refine (energyNorm_smul_add_smul_le hcoer c (c - 1) (y - z) z).trans ?_
    rw [abs_of_nonneg hc0]
    have hEz := energyNorm_nonneg A z
    calc c * energyNorm A (y - z) + |c - 1| * energyNorm A z
        ≤ 2 * (ε * energyNorm A z) + ε * energyNorm A z :=
          add_le_add (mul_le_mul hc2 hEyz (energyNorm_nonneg A _) (by norm_num))
            (mul_le_mul_of_nonneg_right hc1 hEz)
      _ = 3 * ε * energyNorm A z := by ring
  have hE2 : ⟪c • y - z, S (c • y - z)⟫ ≤ 9 * ε ^ 2 * ⟪z, S z⟫ := by
    have h := pow_le_pow_left₀ (energyNorm_nonneg A _) hE 2
    rw [energyNorm_sq_eq_inner hcoer, mul_pow, energyNorm_sq_eq_inner hcoer] at h
    calc _ = ⟪c • y - z, A (c • y - z)⟫ := rfl
      _ ≤ _ := h
      _ = 9 * ε ^ 2 * ⟪z, S z⟫ := by change (3 * ε) ^ 2 * ⟪z, S z⟫ = _; ring
  rw [quadModel_sub_eq_of_shifted hHsym hz, hnx]
  have hz0 : 0 ≤ ⟪z, S z⟫ := by
    have h := energyNorm_sq_eq_inner hcoer z
    change _ = ⟪z, S z⟫ at h
    rw [← h]; positivity
  have hmu : μ / 2 * (‖z‖ ^ 2 - (c * ‖y‖) ^ 2) ≤ μ * ε ^ 2 * ‖z‖ ^ 2 := by
    have := mul_le_mul_of_nonneg_left hcsq (by linarith : 0 ≤ μ / 2)
    linarith
  have hexp : 0 ≤ Real.exp (-4 * k * √(α / β)) := (Real.exp_pos _).le
  calc 1 / 2 * ⟪c • y - z, S (c • y - z)⟫ + μ / 2 * (‖z‖ ^ 2 - (c * ‖y‖) ^ 2)
      ≤ 1 / 2 * (9 * ε ^ 2 * ⟪z, S z⟫) + μ * ε ^ 2 * ‖z‖ ^ 2 := by linarith
    _ = (18 * ⟪z, S z⟫ + 4 * μ * ‖z‖ ^ 2) * Real.exp (-4 * k * √(α / β)) := by
      rw [hε2]; ring

/-! ### The shifted-system identity for the regularized model -/

/-- The shifted-system identity for the regularized model. Let $H$ be symmetric, let
$\sigma, p, \mu \in \mathbb{R}$, and let $z \in E$ satisfy $(H + \mu I) z = -g$. Then for every
$x \in E$, with $q^R$ the regularized model `Subproblem.regModel g H σ p` and
$\psi(\rho) = \frac{\sigma}{p}\rho^p - \frac{\mu}{2}\rho^2$,
$$q^R(x) - q^R(z) = \tfrac12 \langle x - z, (H + \mu I)(x - z) \rangle + \psi(\|x\|) -
  \psi(\|z\|).$$
-/
theorem regModel_sub_eq_of_shifted (hH : (H : E →ₗ[ℝ] E).IsSymmetric) (σ p : ℝ) {μ : ℝ} {z : E}
    (hz : (H + μ • (1 : E →L[ℝ] E)) z = -g) (x : E) :
    regModel g H σ p x - regModel g H σ p z =
      1 / 2 * ⟪x - z, (H + μ • (1 : E →L[ℝ] E)) (x - z)⟫ +
        (σ / p * ‖x‖ ^ p - μ / 2 * ‖x‖ ^ 2) - (σ / p * ‖z‖ ^ p - μ / 2 * ‖z‖ ^ 2) := by
  have h := quadModel_sub_eq_of_shifted hH hz x
  rw [regModel_def, regModel_def]
  linarith

/-- For $2 \le p \le 3$ and $t \ge 0$,
$$\frac{t^p}{p} - \frac{t^2}{2} - \Bigl(\frac1p - \frac12\Bigr) \le
  \frac{p - 2}{2p} (2t + 1)(t - 1)^2.$$
The proof bounds $t^{p-2} \le 1 + (p - 2)(t - 1)$ by Bernoulli's inequality. -/
private theorem rpow_div_sub_le {p t : ℝ} (hp2 : 2 ≤ p) (hp3 : p ≤ 3) (ht : 0 ≤ t) :
    t ^ p / p - t ^ 2 / 2 - (1 / p - 1 / 2) ≤ (p - 2) / (2 * p) * (2 * t + 1) * (t - 1) ^ 2 := by
  have hp0 : 0 < p := by linarith
  have hb := rpow_one_add_le_one_add_mul_self (s := t - 1) (by linarith) (p := p - 2)
    (by linarith) (by linarith)
  rw [add_sub_cancel] at hb
  have hsplit : t ^ p = t ^ (p - 2) * t ^ 2 := by
    rw [← Real.rpow_two, ← Real.rpow_add' ht (by linarith)]
    ring_nf
  have key : t ^ p ≤ t ^ 2 * (1 + (p - 2) * (t - 1)) := by
    rw [hsplit, mul_comm]
    exact mul_le_mul_of_nonneg_left hb (sq_nonneg t)
  have hid : (p - 2) / (2 * p) * (2 * t + 1) * (t - 1) ^ 2 =
      t ^ 2 * (1 + (p - 2) * (t - 1)) / p - t ^ 2 / 2 - (1 / p - 1 / 2) := by
    field_simp
    ring
  rw [hid]
  have := div_le_div_of_nonneg_right key hp0.le
  linarith

/-- **A bound on the radial part of the regularized model.** Let $2 \le p \le 3$, $\sigma \ge 0$,
$\rho_* > 0$, $\mu = \sigma \rho_*^{p-2}$, and let $\rho \ge 0$ and $\varepsilon$ satisfy
$|\rho - \rho_*| \le \varepsilon \rho_*$. With
$\psi(\rho) = \frac{\sigma}{p}\rho^p - \frac{\mu}{2}\rho^2$,
$$\psi(\rho) - \psi(\rho_*) \le \frac{(p - 2)(3 + 2\varepsilon)}{2p} \, \mu \, \varepsilon^2
  \rho_*^2.$$

The point $\rho_*$ is a critical point of $\psi$, so the difference is of second order in
$\rho - \rho_*$. The proof writes $\rho = t \rho_*$ and bounds $t^{p-2} \le 1 + (p - 2)(t - 1)$ by
Bernoulli's inequality. For $\varepsilon \le 1/3$ and $p > 2$ the constant
$(p - 2)(3 + 2\varepsilon)/(2p)$ is at most $\frac{11}{12}(p - 2)$. -/
theorem regRadial_sub_le {σ p ρ ρs ε : ℝ} (hσ : 0 ≤ σ) (hp2 : 2 ≤ p) (hp3 : p ≤ 3) (hρs : 0 < ρs)
    (hρ : 0 ≤ ρ) (hε : |ρ - ρs| ≤ ε * ρs) :
    σ / p * ρ ^ p - σ * ρs ^ (p - 2) / 2 * ρ ^ 2 -
        (σ / p * ρs ^ p - σ * ρs ^ (p - 2) / 2 * ρs ^ 2) ≤
      (p - 2) * (3 + 2 * ε) / (2 * p) * (σ * ρs ^ (p - 2)) * ε ^ 2 * ρs ^ 2 := by
  have hp0 : 0 < p := by linarith
  set t := ρ / ρs with ht
  have ht0 : 0 ≤ t := div_nonneg hρ hρs.le
  have hρt : ρ = t * ρs := by rw [ht, div_mul_cancel₀ _ hρs.ne']
  set P := ρs ^ (p - 2) with hP
  have hP0 : 0 ≤ P := Real.rpow_nonneg hρs.le _
  have hpow : ρ ^ p = t ^ p * (P * ρs ^ 2) := by
    rw [hρt, Real.mul_rpow ht0 hρs.le, hP, ← Real.rpow_two, ← Real.rpow_add hρs]
    ring_nf
  have hpows : ρs ^ p = P * ρs ^ 2 := by
    rw [hP, ← Real.rpow_two, ← Real.rpow_add hρs]
    ring_nf
  have hLHS : σ / p * ρ ^ p - σ * P / 2 * ρ ^ 2 - (σ / p * ρs ^ p - σ * P / 2 * ρs ^ 2) =
      σ * P * ρs ^ 2 * (t ^ p / p - t ^ 2 / 2 - (1 / p - 1 / 2)) := by
    rw [hpow, hpows, hρt]
    field_simp
  rw [hLHS]
  have ht1 : |t - 1| ≤ ε := by
    have : t - 1 = (ρ - ρs) / ρs := by rw [ht]; field_simp
    rw [this, abs_div, abs_of_pos hρs, div_le_iff₀ hρs]
    exact hε
  have hε0 : 0 ≤ ε := (abs_nonneg _).trans ht1
  have hsq : (t - 1) ^ 2 ≤ ε ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ht1 2
  have hlin : 2 * t + 1 ≤ 3 + 2 * ε := by linarith [le_abs_self (t - 1)]
  have hcore := rpow_div_sub_le hp2 hp3 ht0
  have hM : 0 ≤ σ * P * ρs ^ 2 := by positivity
  have hc : 0 ≤ (p - 2) / (2 * p) := div_nonneg (by linarith) (by linarith)
  calc σ * P * ρs ^ 2 * (t ^ p / p - t ^ 2 / 2 - (1 / p - 1 / 2))
      ≤ σ * P * ρs ^ 2 * ((p - 2) / (2 * p) * ((2 * t + 1) * (t - 1) ^ 2)) := by
        rw [← mul_assoc ((p - 2) / (2 * p))]
        exact mul_le_mul_of_nonneg_left hcore hM
    _ ≤ σ * P * ρs ^ 2 * ((p - 2) / (2 * p) * ((3 + 2 * ε) * ε ^ 2)) := by
        gcongr
    _ = (p - 2) * (3 + 2 * ε) / (2 * p) * (σ * P) * ε ^ 2 * ρs ^ 2 := by ring

/-- The optimal decrease of the regularized model. Let $\sigma \in \mathbb{R}$, $p \ne 0$, and let
$s \in E$ satisfy $(H + \mu I) s = -g$ with $\mu = \sigma \|s\|^{p-2}$. Then
$$q^R(0) - q^R(s) = \tfrac12 \langle s, (H + \mu I) s \rangle + \frac{p - 2}{2p} \mu \|s\|^2.$$
-/
theorem regModel_zero_sub_eq_of_shifted {σ p : ℝ} (hp : p ≠ 0) {s : E}
    (hs : (H + (σ * ‖s‖ ^ (p - 2)) • (1 : E →L[ℝ] E)) s = -g) :
    regModel g H σ p 0 - regModel g H σ p s =
      1 / 2 * ⟪s, (H + (σ * ‖s‖ ^ (p - 2)) • (1 : E →L[ℝ] E)) s⟫ +
        (p - 2) / (2 * p) * (σ * ‖s‖ ^ (p - 2)) * ‖s‖ ^ 2 := by
  rw [regModel_zero g H σ hp, regModel_eq_of_shifted_general σ p hs]
  field_simp
  ring

end Approximation

/-! ### The linear rate for the trust-region and regularization subproblems -/

section Rate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : E →L[ℝ] E} {g : E}

/-- $\mathcal{K}_k$ denotes the Krylov subspace $\mathcal{K}_k(H, g)$. -/
local notation "𝒦ₕ[" k "]" => 𝒦[(H : E →ₗ[ℝ] E), g] k

/-- Let $H$ be symmetric with extreme eigenvalues $\lambda_1 \le \lambda_n$, and $\mu \in
\mathbb{R}$. Then $H + \mu I$ is symmetric with
$(\lambda_1 + \mu)\|v\|^2 \le \langle (H + \mu I) v, v \rangle \le (\lambda_n + \mu)\|v\|^2$. -/
theorem isSymmetricBoundedBy_add_smul_one (hH : (H : E →ₗ[ℝ] E).IsSymmetric) (μ : ℝ) :
    ((H + μ • (1 : E →L[ℝ] E) : E →L[ℝ] E) : E →ₗ[ℝ] E).IsSymmetricBoundedBy
      (leftmost hH + μ) (rightmost hH + μ) := by
  refine ⟨ContinuousLinearMap.isSymmetric_add_smul_one hH μ, fun x => ?_, fun x => ?_⟩
  · rw [add_comm]; exact add_leftmost_mul_norm_sq_le (hH := hH) μ x
  · rw [add_comm (rightmost hH)]; exact inner_add_smul_le_add_rightmost (hH := hH) μ x

/-- If $\mu \ge 0$ and $H + \mu I$ is positive semidefinite, then $\lambda_1 + \mu \ge 0$. -/
theorem leftmost_add_nonneg (hH : (H : E →ₗ[ℝ] E).IsSymmetric) {μ : ℝ} (hμ : 0 ≤ μ)
    (hpos : ((H + μ • (1 : E →L[ℝ] E) : E →L[ℝ] E) : E →ₗ[ℝ] E).IsPositive) :
    0 ≤ leftmost hH + μ := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · rw [leftmost_eq_zero_of_subsingleton]; simpa using hμ
  · linarith [(isPositive_add_smul_iff (hH := hH) μ).1 hpos]

/-- $\exp(-4k\sqrt{0/\beta}) = 1$: the rate factor is trivial when $\alpha = 0$. -/
private theorem exp_neg_mul_sqrt_zero_div (k : ℕ) (β : ℝ) :
    Real.exp (-4 * k * √(0 / β)) = 1 := by simp

/-- **A Krylov competitor for the trust-region subproblem.** Let $H$ be symmetric, and let $x_*$
with $\|x_*\| \le \Delta$ have the trust-region multiplier $\mu_*$
(`Subproblem.IsTrustRegionMultiplier g H Δ x_* μ_*`). Then for every $k \in \mathbb{N}$ there is
$x \in \mathcal{K}_k$ with $\|x\| \le \Delta$ and
$$q(x) - q(x_*) \le 36 \bigl[q(0) - q(x_*)\bigr]
  \exp\Bigl(-4k\sqrt{\tfrac{\lambda_1 + \mu_*}{\lambda_n + \mu_*}}\Bigr).$$
-/
theorem exists_mem_krylov_quadModel_sub_le_trustRegion (hH : (H : E →ₗ[ℝ] E).IsSymmetric)
    {Δ μ : ℝ} {s : E} (h : IsTrustRegionMultiplier g H Δ s μ) (hs : ‖s‖ ≤ Δ) (k : ℕ) :
    ∃ x ∈ 𝒦ₕ[k], ‖x‖ ≤ Δ ∧ quadModel g H x - quadModel g H s ≤
      36 * (quadModel g H 0 - quadModel g H s) *
        Real.exp (-4 * k * √((leftmost hH + μ) / (rightmost hH + μ))) := by
  have hD : 0 ≤ quadModel g H 0 - quadModel g H s := by
    have := h.isMinOn hH (mem_closedBall_zero_iff.2 (by simpa using (norm_nonneg s).trans hs) :
      (0 : E) ∈ closedBall 0 Δ)
    simp only [mem_ofPred_eq] at this
    linarith
  rcases (leftmost_add_nonneg hH h.nonneg h.isPositive).eq_or_lt with h0 | hα
  · refine ⟨0, zero_mem _, by simpa using (norm_nonneg s).trans hs, ?_⟩
    rw [← h0, exp_neg_mul_sqrt_zero_div]
    linarith
  obtain ⟨x, hx, hxn, hxq⟩ := exists_mem_krylov_norm_le_quadModel_sub_le h.nonneg
    (isSymmetricBoundedBy_add_smul_one hH μ) hα h.shifted k
  refine ⟨x, hx, hxn.trans hs, hxq.trans ?_⟩
  have hval : quadModel g H 0 - quadModel g H s =
      1 / 2 * ⟪s, (H + μ • (1 : E →L[ℝ] E)) s⟫ + μ / 2 * ‖s‖ ^ 2 := by
    rw [quadModel_sub_eq_of_shifted hH h.shifted 0, zero_sub, map_neg, inner_neg_neg]
    simp
  have hle : 18 * ⟪s, (H + μ • (1 : E →L[ℝ] E)) s⟫ + 4 * μ * ‖s‖ ^ 2 ≤
      36 * (quadModel g H 0 - quadModel g H s) := by
    rw [hval]; nlinarith [mul_nonneg h.nonneg (sq_nonneg ‖s‖)]
  exact mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le

/-- **Linear rate for the Krylov trust-region solutions** ([carmon2018analysis], Theorem 1 (4);
[gould2020error], Theorem 3.1 (i)). Let $H$ be a symmetric operator on a finite-dimensional real
inner product space with extreme eigenvalues $\lambda_1 \le \lambda_n$, let $g \in E$, and let
$x_*$ with $\|x_*\| \le \Delta$ have the trust-region multiplier $\mu_*$
(`Subproblem.IsTrustRegionMultiplier g H Δ x_* μ_*`), so that $x_*$ is a global minimizer of $q$
over $\|x\| \le \Delta$. Let $k \in \mathbb{N}$ and let $x_k$ satisfy $q(x_k) \le q(x)$ for every
$x \in \mathcal{K}_k$ with $\|x\| \le \Delta$. Then
$$q(x_k) - q(x_*) \le 36 \bigl[q(0) - q(x_*)\bigr]
  \exp\Bigl(-4k\sqrt{\tfrac{\lambda_1 + \mu_*}{\lambda_n + \mu_*}}\Bigr).$$

The minimizing property of $x_k$ is `IsMinOn` on $\mathcal{K}_k \cap \bar B(0, \Delta)$; that
$x_k$ lies in this set is not needed. The proof compares $x_k$ with the competitor of
`Subproblem.exists_mem_krylov_quadModel_sub_le_trustRegion`. -/
theorem quadModel_krylov_sub_le_trustRegion (hH : (H : E →ₗ[ℝ] E).IsSymmetric) {Δ μ : ℝ} {s : E}
    (h : IsTrustRegionMultiplier g H Δ s μ) (hs : ‖s‖ ≤ Δ) {k : ℕ} {x : E}
    (hmin : IsMinOn (quadModel g H) ((𝒦ₕ[k] : Set E) ∩ closedBall 0 Δ) x) :
    quadModel g H x - quadModel g H s ≤
      36 * (quadModel g H 0 - quadModel g H s) *
        Real.exp (-4 * k * √((leftmost hH + μ) / (rightmost hH + μ))) := by
  obtain ⟨y, hy, hyΔ, hyq⟩ := exists_mem_krylov_quadModel_sub_le_trustRegion hH h hs k
  have := hmin ⟨hy, mem_closedBall_zero_iff.2 hyΔ⟩
  simp only [mem_ofPred_eq] at this
  linarith

/-- **A Krylov competitor for the regularization subproblem** ([carmon2018analysis], Corollary 3,
and [gould2020error], Theorem 3.1 (ii)). Let $H$ be symmetric, $\sigma > 0$ and $p > 2$, let $x_*$
be a global minimizer of the regularized model $q^R$ (`Subproblem.regModel g H σ p`), and let
$\mu_* = \sigma \|x_*\|^{p-2}$. Then for every $k \in \mathbb{N}$ there is $x \in \mathcal{K}_k$
with
$$q^R(x) - q^R(x_*) \le 36 \bigl[q^R(0) - q^R(x_*)\bigr]
  \exp\Bigl(-4k\sqrt{\tfrac{\lambda_1 + \mu_*}{\lambda_n + \mu_*}}\Bigr).$$

With $A = H + \mu_* I$, $\alpha = \lambda_1 + \mu_*$, $\beta = \lambda_n + \mu_*$ and
$\varepsilon = 2\exp(-2k\sqrt{\alpha/\beta})$, the competitor is $x = 0$ if $\alpha = 0$, if
$x_* = 0$, or if $36 \exp(-4k\sqrt{\alpha/\beta}) \ge 1$. Otherwise there are two cases. For
$p \ge 3$ it is the rescaled point of
`Subproblem.exists_mem_krylov_norm_le_quadModel_sub_le`, which has $\|x\| \le \|x_*\|$, so that
$q^R(x) - q^R(x_*) \le q(x) - q(x_*)$; this uses $4 \le 18(p - 2)/p$. For $2 < p < 3$ it is
the unscaled point $y$ of `Subproblem.exists_mem_krylov_sub_le_of_shifted`, whose radial error is of
second order by `Subproblem.regRadial_sub_le`. The second case is needed for $p < 18/7$, where the
rescaled point does not give the constant $36$. -/
theorem exists_mem_krylov_regModel_sub_le (hH : (H : E →ₗ[ℝ] E).IsSymmetric) {σ p : ℝ}
    (hσ : 0 < σ) (hp : 2 < p) {s : E} (hs : IsMinOn (regModel g H σ p) univ s) (k : ℕ) :
    ∃ x ∈ 𝒦ₕ[k], regModel g H σ p x - regModel g H σ p s ≤
      36 * (regModel g H σ p 0 - regModel g H σ p s) *
        Real.exp (-4 * k * √((leftmost hH + σ * ‖s‖ ^ (p - 2)) /
          (rightmost hH + σ * ‖s‖ ^ (p - 2)))) := by
  set μ := σ * ‖s‖ ^ (p - 2) with hμdef
  set e := Real.exp (-4 * k * √((leftmost hH + μ) / (rightmost hH + μ))) with he
  set D := regModel g H σ p 0 - regModel g H σ p s with hDdef
  obtain ⟨hshift, hpos⟩ := (isMinOn_regModel_iff hH hσ hp).1 hs
  have hp0 : 0 < p := by linarith
  have hμ : 0 ≤ μ := mul_nonneg hσ.le (Real.rpow_nonneg (norm_nonneg _) _)
  have hD : 0 ≤ D := by
    have := hs (mem_univ (0 : E))
    simp only [mem_ofPred_eq] at this
    linarith
  have he0 : 0 ≤ e := (Real.exp_pos _).le
  -- The competitor `0` covers the degenerate cases.
  have hzero : (1 ≤ 36 * e ∨ s = 0) →
      ∃ x ∈ 𝒦ₕ[k], regModel g H σ p x - regModel g H σ p s ≤ 36 * D * e := by
    rintro (h1 | rfl)
    · exact ⟨0, zero_mem _, by nlinarith⟩
    · exact ⟨0, zero_mem _, by simp [hDdef]⟩
  by_cases htriv : 1 ≤ 36 * e ∨ s = 0
  · exact hzero htriv
  rw [not_or, not_le] at htriv
  obtain ⟨hsmall, hs0⟩ := htriv
  have hα : 0 < leftmost hH + μ := by
    rcases (leftmost_add_nonneg hH hμ hpos).eq_or_lt with h0 | h0
    · rw [he, ← h0, exp_neg_mul_sqrt_zero_div] at hsmall; norm_num at hsmall
    · exact h0
  have hval := regModel_zero_sub_eq_of_shifted (σ := σ) hp0.ne' hshift
  rw [← hμdef] at hval
  have hA0 : 0 ≤ ⟪s, (H + μ • (1 : E →L[ℝ] E)) s⟫ :=
    ContinuousLinearMap.inner_apply_nonneg_of_isPositive hpos s
  have hN : 0 ≤ μ * ‖s‖ ^ 2 := mul_nonneg hμ (sq_nonneg _)
  have hc : 0 ≤ (p - 2) / (2 * p) := div_nonneg (by linarith) (by linarith)
  rcases le_or_gt 3 p with hp3 | hp3
  · -- The rescaled competitor, for `p ≥ 3`.
    obtain ⟨x, hx, hxn, hxq⟩ := exists_mem_krylov_norm_le_quadModel_sub_le hμ
      (isSymmetricBoundedBy_add_smul_one hH μ) hα hshift k
    refine ⟨x, hx, ?_⟩
    have hrp : ‖x‖ ^ p ≤ ‖s‖ ^ p := Real.rpow_le_rpow (norm_nonneg _) hxn hp0.le
    have hreg : regModel g H σ p x - regModel g H σ p s ≤
        quadModel g H x - quadModel g H s := by
      rw [regModel_def, regModel_def]
      have := mul_le_mul_of_nonneg_left hrp (div_nonneg hσ.le hp0.le)
      linarith
    have h418 : 4 ≤ 18 * ((p - 2) / (2 * p)) * 2 := by
      rw [show 18 * ((p - 2) / (2 * p)) * 2 = 18 * (p - 2) / p by field_simp, le_div_iff₀ hp0]
      linarith
    have hle : 18 * ⟪s, (H + μ • (1 : E →L[ℝ] E)) s⟫ + 4 * μ * ‖s‖ ^ 2 ≤ 36 * D := by
      rw [hDdef, hval]
      nlinarith [mul_le_mul_of_nonneg_right h418 hN]
    exact hreg.trans (hxq.trans (mul_le_mul_of_nonneg_right hle he0))
  · -- The unscaled competitor, for `p < 3`.
    obtain ⟨y, hy, hyn, hye⟩ := exists_mem_krylov_sub_le_of_shifted
      (isSymmetricBoundedBy_add_smul_one hH μ) hα hshift k
    set ε := 2 * Real.exp (-2 * k * √((leftmost hH + μ) / (rightmost hH + μ))) with hε
    have hε2 : ε ^ 2 = 4 * e := two_mul_exp_sq _ _
    have hε0 : 0 ≤ ε := by positivity
    have hε3 : ε ≤ 3 := by nlinarith
    refine ⟨y, hy, ?_⟩
    have hrad := regRadial_sub_le hσ.le hp.le hp3.le (norm_pos_iff.2 hs0) (norm_nonneg y)
      ((abs_norm_sub_norm_le y s).trans hyn)
    rw [regModel_sub_eq_of_shifted hH σ p hshift y]
    have hrad' : (p - 2) * (3 + 2 * ε) / (2 * p) * μ * ε ^ 2 * ‖s‖ ^ 2 ≤
        9 * ε ^ 2 * ((p - 2) / (2 * p) * μ * ‖s‖ ^ 2) := by
      have h1 : (p - 2) * (3 + 2 * ε) / (2 * p) = (p - 2) / (2 * p) * (3 + 2 * ε) := by ring
      rw [h1]
      have h2 : 0 ≤ (p - 2) / (2 * p) * μ * ‖s‖ ^ 2 * ε ^ 2 := by positivity
      nlinarith
    have hgoal : 36 * D * e = 9 * ε ^ 2 * D := by rw [hε2]; ring
    rw [hgoal, hDdef, hval]
    nlinarith

/-- **Linear rate for the Krylov regularization solutions** ([carmon2018analysis], Corollary 3 for
$p = 3$; [gould2020error], Theorem 3.1 (ii) for $p > 2$). Let $H$ be a symmetric operator on a
finite-dimensional real inner product space with extreme eigenvalues $\lambda_1 \le \lambda_n$,
let $g \in E$, $\sigma > 0$ and $p > 2$, let $x_*$ be a global minimizer of the regularized model
$q^R$ (`Subproblem.regModel g H σ p`), and let $\mu_* = \sigma \|x_*\|^{p-2}$. Let
$k \in \mathbb{N}$ and let $x_k$ satisfy $q^R(x_k) \le q^R(x)$ for every $x \in \mathcal{K}_k$.
Then
$$q^R(x_k) - q^R(x_*) \le 36 \bigl[q^R(0) - q^R(x_*)\bigr]
  \exp\Bigl(-4k\sqrt{\tfrac{\lambda_1 + \mu_*}{\lambda_n + \mu_*}}\Bigr).$$

The minimizing property of $x_k$ is `IsMinOn` on $\mathcal{K}_k$; that $x_k$ lies in
$\mathcal{K}_k$ is not needed. The proof compares $x_k$ with the competitor of
`Subproblem.exists_mem_krylov_regModel_sub_le`. -/
theorem regModel_krylov_sub_le (hH : (H : E →ₗ[ℝ] E).IsSymmetric) {σ p : ℝ} (hσ : 0 < σ)
    (hp : 2 < p) {s : E} (hs : IsMinOn (regModel g H σ p) univ s) {k : ℕ} {x : E}
    (hmin : IsMinOn (regModel g H σ p) (𝒦ₕ[k] : Set E) x) :
    regModel g H σ p x - regModel g H σ p s ≤
      36 * (regModel g H σ p 0 - regModel g H σ p s) *
        Real.exp (-4 * k * √((leftmost hH + σ * ‖s‖ ^ (p - 2)) /
          (rightmost hH + σ * ‖s‖ ^ (p - 2)))) := by
  obtain ⟨y, hy, hyq⟩ := exists_mem_krylov_regModel_sub_le hH hσ hp hs k
  have := hmin hy
  simp only [mem_ofPred_eq] at this
  linarith

/-! ### Comparison with the solution at the grade -/

/-- **Comparison with the trust-region solution at the grade** (Corollary 3.2 (i) of
[gould2020error]). Let $H$ be a symmetric operator on a finite-dimensional real inner product
space, let $g \in E$, let $G = \operatorname{grade}(H, g)$, and let $\theta_1 \le \theta_G$ be the
least and greatest eigenvalues of the compression $P H|$ of $H$ to $\mathcal{K}_G$. Let
$x_G \in \mathcal{K}_G$ with $\|x_G\| \le \Delta$ have the trust-region multiplier $\mu_G$ for the
compressed data $(P g, P H|)$ on $\mathcal{K}_G$, so that $x_G$ minimizes $q$ over
$\mathcal{K}_G \cap \bar B(0, \Delta)$. Let $k \in \mathbb{N}$ and let $x_k$ satisfy
$q(x_k) \le q(x)$ for every $x \in \mathcal{K}_k$ with $\|x\| \le \Delta$. Then
$$q(x_k) - q(x_G) \le 36 \bigl[q(0) - q(x_G)\bigr]
  \exp\Bigl(-4k\sqrt{\tfrac{\theta_1 + \mu_G}{\theta_G + \mu_G}}\Bigr).$$

With $K = \mathcal{K}_G$, the compression is `Subproblem.compressionL H K` and the projected
gradient is `K.orthogonalProjectionOnto g`. The numbers $\theta_1$ and $\theta_G$ are
`Subproblem.leftmost` and `Subproblem.rightmost` of the compression; for $g \ne 0$ they are the
least and greatest eigenvalues $\lambda_+^{\min}, \lambda_+^{\max}$ of $H$ among those with an
eigenvector not orthogonal to $g$, by `Subproblem.leftmost_compressionL_grade`. No hypothesis
$g \ne 0$ is needed: for $g = 0$ the grade is $0$. For $k \ge G$ the left side is at most $0$,
because $\mathcal{K}_G \subseteq \mathcal{K}_k$. For $k < G$ the proof applies
`Subproblem.exists_mem_krylov_quadModel_sub_le_trustRegion` to the compressed data, whose $k$-th
Krylov space is $\mathcal{K}_k$ (`Subproblem.mem_subspace_compressionL_iff`). -/
theorem quadModel_krylov_sub_le_grade_trustRegion (hH : (H : E →ₗ[ℝ] E).IsSymmetric)
    {Δ μ : ℝ} {s : E} (hs : s ∈ 𝒦ₕ[Krylov.grade (H : E →ₗ[ℝ] E) g]) (hsΔ : ‖s‖ ≤ Δ)
    (h : IsTrustRegionMultiplier
      ((𝒦ₕ[Krylov.grade (H : E →ₗ[ℝ] E) g]).orthogonalProjectionOnto g)
      (compressionL H (𝒦ₕ[Krylov.grade (H : E →ₗ[ℝ] E) g])) Δ ⟨s, hs⟩ μ)
    {k : ℕ} {x : E} (hmin : IsMinOn (quadModel g H) ((𝒦ₕ[k] : Set E) ∩ closedBall 0 Δ) x) :
    quadModel g H x - quadModel g H s ≤
      36 * (quadModel g H 0 - quadModel g H s) *
        Real.exp (-4 * k * √(
          (leftmost (isSymmetric_compressionL (K := 𝒦ₕ[Krylov.grade (H : E →ₗ[ℝ] E) g]) hH) + μ) /
          (rightmost (isSymmetric_compressionL (K := 𝒦ₕ[Krylov.grade (H : E →ₗ[ℝ] E) g]) hH) +
            μ))) := by
  set G := Krylov.grade (H : E →ₗ[ℝ] E) g with hGdef
  have hΔ : 0 ≤ Δ := (norm_nonneg s).trans hsΔ
  have hsmin : IsMinOn (quadModel g H) ((𝒦ₕ[G] : Set E) ∩ closedBall 0 Δ) s :=
    (isMinOn_subspace_iff_compression hs).2 (h.isMinOn (isSymmetric_compressionL hH))
  have hD : 0 ≤ quadModel g H 0 - quadModel g H s := by
    have := hsmin ⟨zero_mem _, mem_closedBall_zero_iff.2 (by simpa using hΔ)⟩
    simp only [mem_ofPred_eq] at this
    linarith
  rcases le_or_gt G k with hGk | hkG
  · have := hmin ⟨Krylov.subspace_mono _ _ hGk hs, mem_closedBall_zero_iff.2 hsΔ⟩
    simp only [mem_ofPred_eq] at this
    have : 0 ≤ 36 * (quadModel g H 0 - quadModel g H s) * Real.exp (-4 * k * √(
        (leftmost (isSymmetric_compressionL (K := 𝒦ₕ[G]) hH) + μ) /
          (rightmost (isSymmetric_compressionL (K := 𝒦ₕ[G]) hH) + μ))) := by positivity
    linarith
  have hG1 : 1 ≤ G := by omega
  obtain ⟨y, hy, hyΔ, hyq⟩ :=
    exists_mem_krylov_quadModel_sub_le_trustRegion (isSymmetric_compressionL hH) h hsΔ k
  have hyk : (y : E) ∈ 𝒦ₕ[k] := (mem_subspace_compressionL_iff hG1 hkG.le y).1 hy
  rw [quadModel_compressionL, quadModel_compressionL, quadModel_compressionL] at hyq
  have := hmin ⟨hyk, mem_closedBall_zero_iff.2 hyΔ⟩
  simp only [mem_ofPred_eq] at this
  simp only [ZeroMemClass.coe_zero] at hyq
  linarith

/-- **Comparison with the regularization solution at the grade** (Corollary 3.2 (ii) of
[gould2020error]). Let $H$ be a symmetric operator on a finite-dimensional real inner product
space, let $g \in E$, $\sigma > 0$, $p > 2$, let $G = \operatorname{grade}(H, g)$, and let
$\theta_1 \le \theta_G$ be the least and greatest eigenvalues of the compression $P H|$ of $H$ to
$\mathcal{K}_G$. Let $x_G \in \mathcal{K}_G$ minimize the regularized model $q^R$ over
$\mathcal{K}_G$, and let $\mu_G = \sigma \|x_G\|^{p-2}$. Let $k \in \mathbb{N}$ and let $x_k$
satisfy $q^R(x_k) \le q^R(x)$ for every $x \in \mathcal{K}_k$. Then
$$q^R(x_k) - q^R(x_G) \le 36 \bigl[q^R(0) - q^R(x_G)\bigr]
  \exp\Bigl(-4k\sqrt{\tfrac{\theta_1 + \mu_G}{\theta_G + \mu_G}}\Bigr).$$

With $K = \mathcal{K}_G$, the compression is `Subproblem.compressionL H K`. The numbers
$\theta_1$ and $\theta_G$ are `Subproblem.leftmost` and `Subproblem.rightmost` of the
compression; for $g \ne 0$ they are $\lambda_+^{\min}$ and $\lambda_+^{\max}$ by
`Subproblem.leftmost_compressionL_grade`. No hypothesis $g \ne 0$ is needed. For $k \ge G$ the
left side is at most $0$. For $k < G$ the proof applies
`Subproblem.exists_mem_krylov_regModel_sub_le` to the compressed data
(`Subproblem.isMinOn_regModel_subspace_iff_compression`). -/
theorem regModel_krylov_sub_le_grade (hH : (H : E →ₗ[ℝ] E).IsSymmetric) {σ p : ℝ} (hσ : 0 < σ)
    (hp : 2 < p) {s : E} (hs : s ∈ 𝒦ₕ[Krylov.grade (H : E →ₗ[ℝ] E) g])
    (hsmin : IsMinOn (regModel g H σ p) (𝒦ₕ[Krylov.grade (H : E →ₗ[ℝ] E) g] : Set E) s)
    {k : ℕ} {x : E} (hmin : IsMinOn (regModel g H σ p) (𝒦ₕ[k] : Set E) x) :
    regModel g H σ p x - regModel g H σ p s ≤
      36 * (regModel g H σ p 0 - regModel g H σ p s) *
        Real.exp (-4 * k * √(
          (leftmost (isSymmetric_compressionL (K := 𝒦ₕ[Krylov.grade (H : E →ₗ[ℝ] E) g]) hH) +
            σ * ‖s‖ ^ (p - 2)) /
          (rightmost (isSymmetric_compressionL (K := 𝒦ₕ[Krylov.grade (H : E →ₗ[ℝ] E) g]) hH) +
            σ * ‖s‖ ^ (p - 2)))) := by
  set G := Krylov.grade (H : E →ₗ[ℝ] E) g with hGdef
  have hD : 0 ≤ regModel g H σ p 0 - regModel g H σ p s := by
    have := hsmin (zero_mem (𝒦ₕ[G]))
    simp only [mem_ofPred_eq] at this
    linarith
  rcases le_or_gt G k with hGk | hkG
  · have := hmin (Krylov.subspace_mono _ _ hGk hs)
    simp only [mem_ofPred_eq] at this
    have : 0 ≤ 36 * (regModel g H σ p 0 - regModel g H σ p s) * Real.exp (-4 * k * √(
        (leftmost (isSymmetric_compressionL (K := 𝒦ₕ[G]) hH) + σ * ‖s‖ ^ (p - 2)) /
          (rightmost (isSymmetric_compressionL (K := 𝒦ₕ[G]) hH) + σ * ‖s‖ ^ (p - 2)))) := by
      positivity
    linarith
  have hG1 : 1 ≤ G := by omega
  obtain ⟨y, hy, hyq⟩ := exists_mem_krylov_regModel_sub_le (isSymmetric_compressionL hH) hσ hp
    ((isMinOn_regModel_subspace_iff_compression hs).1 hsmin) k
  have hyk : (y : E) ∈ 𝒦ₕ[k] := (mem_subspace_compressionL_iff hG1 hkG.le y).1 hy
  rw [regModel_compressionL, regModel_compressionL, regModel_compressionL] at hyq
  have := hmin hyk
  simp only [mem_ofPred_eq] at this
  simp only [ZeroMemClass.coe_zero] at hyq
  have hn : ‖(⟨s, hs⟩ : 𝒦ₕ[G])‖ = ‖s‖ := rfl
  rw [hn] at hyq
  linarith

end Rate

/-! ### Objective error and residual -/

section Residual

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {H : E →L[ℝ] E} {g : E}

/-- **Objective error and residual** ((A.1)–(A.2) of [gould2020error]). Let $E$ be a real inner
product space, $H$ symmetric, $\mu_m, \mu_k \in \mathbb{R}$, $A = H + \mu_m I$, and let $B$ be
an inverse of $A$: $A B = B A = I$. Let $x_m$ solve $(H + \mu_m I) x_m = -g$, let $x_k \in E$, and
let $r = g + H x_k + \mu_k x_k$. Then
$$\langle r, B r \rangle = 2 \bigl[q(x_k) - q(x_m)\bigr] + \mu_k \bigl(\|x_k\|^2 -
  \|x_m\|^2\bigr) - (\mu_m - \mu_k) \|x_m - x_k\|^2
  + (\mu_m - \mu_k)^2 \langle x_k, B x_k \rangle,$$
where $q$ is the quadratic model `Subproblem.quadModel g H`.

The proof writes $r = A(x_k - x_m) + (\mu_k - \mu_m) x_k$ and uses the shifted-system identity
`Subproblem.quadModel_sub_eq_of_shifted`. In [gould2020error] the inverse is taken on the Krylov
space $\mathcal{K}_m$ only; that use is the case of the compressed data
$(P g, P H|)$ on $\mathcal{K}_m$, where $P H| + \mu_m I$ is invertible. -/
theorem inner_residual_inverse_eq (hH : (H : E →ₗ[ℝ] E).IsSymmetric) {μm μk : ℝ}
    {B : E →L[ℝ] E} (hAB : (H + μm • (1 : E →L[ℝ] E)) * B = 1)
    (hBA : B * (H + μm • (1 : E →L[ℝ] E)) = 1) {xm : E}
    (hxm : (H + μm • (1 : E →L[ℝ] E)) xm = -g) (xk : E) :
    ⟪g + H xk + μk • xk, B (g + H xk + μk • xk)⟫ =
      2 * (quadModel g H xk - quadModel g H xm) + μk * (‖xk‖ ^ 2 - ‖xm‖ ^ 2) -
        (μm - μk) * ‖xm - xk‖ ^ 2 + (μm - μk) ^ 2 * ⟪xk, B xk⟫ := by
  set A : E →L[ℝ] E := H + μm • (1 : E →L[ℝ] E) with hA
  have hAsym : (A : E →ₗ[ℝ] E).IsSymmetric := ContinuousLinearMap.isSymmetric_add_smul_one hH μm
  set d := xk - xm with hd
  have hr : g + H xk + μk • xk = A d + (μk - μm) • xk := by
    have hg : g = -(A xm) := by rw [hxm, neg_neg]
    rw [hg, hd, map_sub, hA]
    simp only [add_apply, smul_apply, one_apply_eq_self, sub_smul]
    abel
  have hBAd : B (A d) = d := by
    change (B * A) d = d
    rw [hBA]; rfl
  have hcross : ⟪A d, B xk⟫ = ⟪d, xk⟫ := by
    rw [show ⟪A d, B xk⟫ = ⟪d, A (B xk)⟫ from hAsym d (B xk)]
    change ⟪d, (A * B) xk⟫ = _
    rw [hAB]; rfl
  have hquad := quadModel_sub_eq_of_shifted hH hxm xk
  have hAdd : ⟪A d, d⟫ = ⟪d, A d⟫ := real_inner_comm _ _
  rw [hr, map_add, map_smul, hBAd]
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, conj_trivial,
    hcross]
  rw [← hd, ← hA] at hquad
  have hn : ‖xm - xk‖ ^ 2 = 2 * ⟪d, xk⟫ - ‖xk‖ ^ 2 + ‖xm‖ ^ 2 := by
    rw [norm_sub_rev, hd, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq]
    simp only [inner_sub_left, inner_sub_right, real_inner_comm xk xm]
    ring
  have hdx : ⟪xk, d⟫ = ⟪d, xk⟫ := real_inner_comm _ _
  rw [hn, hdx, hAdd]
  linarith

/-- Let $A$ be a positive semidefinite symmetric operator on a real inner product space with
$\langle v, A v \rangle \le \beta \|v\|^2$ for all $v$, and let $B$ be a right inverse of $A$:
$A B = I$. Then for every $r \in E$
$$\|r\|^2 \le \beta \langle r, B r \rangle.$$

This is the step from the residual to the objective error in Appendix A of [gould2020error]. With
$u = B r$, so that $r = A u$, it is $\|A u\|^2 \le \beta \langle u, A u \rangle$, which follows from
the Cauchy–Schwarz inequality $\langle u, A w \rangle^2 \le \langle u, A u \rangle \langle w, A w
\rangle$ for $w = A u$. -/
theorem norm_sq_le_mul_inner_inverse {A B : E →L[ℝ] E} (hA : (A : E →ₗ[ℝ] E).IsPositive)
    {β : ℝ} (hβ : ∀ v, ⟪v, A v⟫ ≤ β * ‖v‖ ^ 2) (hAB : A * B = 1) (r : E) :
    ‖r‖ ^ 2 ≤ β * ⟪r, B r⟫ := by
  have hr : A (B r) = r := by
    change (A * B) r = r
    rw [hAB]; rfl
  generalize B r = u at hr ⊢
  subst hr
  have hnonneg : ∀ v, 0 ≤ ⟪v, A v⟫ := fun v => by
    rw [real_inner_comm]; exact hA.inner_nonneg_left v
  have hsym : ⟪u, A (A u)⟫ = ‖A u‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]; exact (hA.isSymmetric u (A u)).symm
  have hquad : ∀ t : ℝ, 0 ≤ ⟪A u, A (A u)⟫ * (t * t) + 2 * ‖A u‖ ^ 2 * t + ⟪u, A u⟫ :=
    fun t => by
      have h := hnonneg (u + t • A u)
      simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
        inner_smul_right, conj_trivial, hsym, real_inner_self_eq_norm_sq] at h
      nlinarith
  have hdisc := discrim_le_zero hquad
  rw [discrim] at hdisc
  have hc := hβ (A u)
  have ha := hnonneg u
  have hβu := hβ u
  rw [real_inner_comm]
  -- From $(2\|Au\|^2)^2 \le 4 \langle Au, A^2 u \rangle \langle u, A u \rangle \le
  -- 4 \beta \|Au\|^2 \langle u, A u \rangle$.
  rcases (sq_nonneg ‖A u‖).eq_or_lt with h0 | hpos
  · rw [← h0]
    rcases le_or_gt 0 β with hb | hb
    · positivity
    · have : ⟪u, A u⟫ = 0 :=
        le_antisymm (hβu.trans (mul_nonpos_of_nonpos_of_nonneg hb.le (sq_nonneg _))) ha
      rw [this, mul_zero]
  · nlinarith [mul_le_mul_of_nonneg_right hc ha]

end Residual

end Subproblem

