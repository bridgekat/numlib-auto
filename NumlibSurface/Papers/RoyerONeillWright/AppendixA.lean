/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.NumericalLinearAlgebra.Krylov.CG.PositivePrefix

/-!
# Royer, O'Neill and Wright, Appendix A: Linear conjugate gradient: relevant properties

This module formalizes Appendix A of [royer2020newton]. For a symmetric operator $\bar H$ on $E$,
which may be indefinite, and a vector $g \in E$, the standard conjugate gradient method
(Algorithm 4) runs on $\bar H y = -g$ from $y_0 = 0$, with the residual $r_j = g + \bar H y_j$,
the directions $p_j$ and the step lengths $\alpha_j = \|r_j\|^2 / p_j^\top \bar H p_j$, and it
stops at the first $j$ with $p_j^\top \bar H p_j \le 0$ or $r_j = 0$. It minimizes the quadratic
$$q(y) = \tfrac12 y^\top \bar H y + g^\top y \tag{38}$$
as long as it meets only directions of positive curvature. Lemma 7 collects the properties of CG
in this regime, and Lemma 8 computes the curvature ratio (6) of $y_{j+1} - y_i$ from the scalars
$\alpha_k$ and $\|r_k\|^2$ alone.

The algorithm is the backbone CG recurrence `CG.iterate` of
`Numlib.NumericalLinearAlgebra.Krylov.CG` for the right-hand side $-g$, and all results specialize
`Numlib.NumericalLinearAlgebra.Krylov.CG.PositivePrefix`.

## Main definitions

* Algorithm 4, `RoyerONeillWright.algorithm_4`: the iterates $y_j$, residuals $r_j$ and directions
  $p_j$ of CG; `RoyerONeillWright.algorithm_4_alpha` is the step length $\alpha_j$ and
  `RoyerONeillWright.Algorithm4Loop` the loop condition.
* Display (38), `RoyerONeillWright.equation_38`: the quadratic
  $q(y) = \frac12 y^\top \bar H y + g^\top y$.

## Main results

* Algorithm 4, `RoyerONeillWright.algorithm_4_init` and `RoyerONeillWright.algorithm_4_step`: the
  initialization and the updates of Algorithm 4.
* Display (39), `RoyerONeillWright.equation_39`: the curvature ratios
  $p_i^\top \bar H p_i / \|p_i\|^2$ met by the loop are positive.
* Lemma 7, `RoyerONeillWright.lemma_7`: Properties 1–8 of CG under positive curvature, also
  stated one by one as `RoyerONeillWright.lemma_7_property_1` to
  `RoyerONeillWright.lemma_7_property_8`.
* Display (40), `RoyerONeillWright.equation_40`: $(y_{j+1} - y_i)^\top \bar H (y_{j+1} - y_i) =
  \sum_{k=i}^{j} \alpha_k \|r_k\|^2$.
* Lemma 8, `RoyerONeillWright.lemma_8`: the closed form of the curvature ratio (6).

## Conventions

* The matrix $\bar H$ is a bounded operator `H : E →L[ℝ] E`; "symmetric" is
  `(H : E →ₗ[ℝ] E).IsSymmetric`.
* The product $u^\top v$ is the inner product `⟪u, v⟫`.
* The state `RoyerONeillWright.algorithm_4 H g j` has the fields `x` $= y_j$, `r` $= r_j$ and
  `p` $= p_j$.
* "$j$ iterations of the CG loop are performed" is the hypothesis $p_i^\top \bar H p_i > 0$ for
  all $i < j$. This is the loop condition of Algorithm 4 for $i < j$, because its second half
  $r_i \ne 0$ follows (`RoyerONeillWright.algorithm4Loop_iff`).

## Implementation notes

* The backbone residual is $b - A x_j$, here with $b = -g$, so $r_j$ of the paper is the negative
  of the backbone residual; the iterates and the directions agree. This explains the signs in
  Properties 4 and 6.
* The quadratic $q$ is the energy functional `energyFunctional H (-g)` of
  `Numlib.Analysis.InnerProductSpace.Energy`.
* The algorithm is total: its recurrence is defined for every $j$, with Lean's convention
  $t / 0 = 0$ after the loop would stop. Every statement restricts to the indices that the loop
  reaches.

## Deviations from the source

* **Lemma 7, Properties 1 and 6** (generalization). Property 1 holds for every $i$, and Property 6
  needs no symmetry. See `RoyerONeillWright.lemma_7_property_1` and
  `RoyerONeillWright.lemma_7_property_6`.
* **Lemma 8** (generalization). Stated for Algorithm 4 with any symmetric $\bar H$ that has
  positive curvature along $p_0, \dots, p_j$, which covers Algorithm 1. See
  `RoyerONeillWright.lemma_8`.
-/

open scoped RealInnerProductSpace

namespace RoyerONeillWright

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### Algorithm 4 and the quadratic (38) -/

/-- **Algorithm 4** of [royer2020newton] (conjugate gradient). Let $\bar H$ be an operator on $E$
and $g \in E$. The state after $j$ iterations consists of the iterate $y_j$, the residual $r_j$
and the direction $p_j$, defined by $y_0 = 0$, $r_0 = g$, $p_0 = -r_0$ and
$$\alpha_j = \frac{r_j^\top r_j}{p_j^\top \bar H p_j}, \quad y_{j+1} = y_j + \alpha_j p_j, \quad
  r_{j+1} = r_j + \alpha_j \bar H p_j,$$
$$\beta_{j+1} = \frac{r_{j+1}^\top r_{j+1}}{r_j^\top r_j}, \quad p_{j+1} = -r_{j+1} +
  \beta_{j+1} p_j.$$
The loop of the source runs while $p_j^\top \bar H p_j > 0$ and $r_j \ne 0$
(`RoyerONeillWright.Algorithm4Loop`); `RoyerONeillWright.algorithm_4_init` and
`RoyerONeillWright.algorithm_4_step` verify the recurrences.

The state is a `CG.State E` with `x` $= y_j$, `r` $= r_j$ and `p` $= p_j$. It is defined from the
backbone recurrence `CG.iterate H (-g) 0 j` for $\bar H y = -g$, whose residual is
$-g - \bar H y_j = -r_j$. The recurrence is continued after the loop stops, with Lean's
convention $t / 0 = 0$. -/
noncomputable def algorithm_4 (H : E →L[ℝ] E) (g : E) (j : ℕ) : CG.State E where
  x := (CG.iterate (H : E →ₗ[ℝ] E) (-g) 0 j).x
  r := -(CG.iterate (H : E →ₗ[ℝ] E) (-g) 0 j).r
  p := (CG.iterate (H : E →ₗ[ℝ] E) (-g) 0 j).p

variable (H : E →L[ℝ] E) (g : E)

/-- The iterate $y_j$ of Algorithm 4 is the backbone CG iterate for $\bar H y = -g$. -/
@[simp] theorem algorithm_4_x (j : ℕ) :
    (algorithm_4 H g j).x = (CG.iterate (H : E →ₗ[ℝ] E) (-g) 0 j).x := rfl

/-- The residual $r_j$ of Algorithm 4 is the negative of the backbone CG residual for
$\bar H y = -g$. -/
@[simp] theorem algorithm_4_r (j : ℕ) :
    (algorithm_4 H g j).r = -(CG.iterate (H : E →ₗ[ℝ] E) (-g) 0 j).r := rfl

/-- The direction $p_j$ of Algorithm 4 is the backbone CG direction for $\bar H y = -g$. -/
@[simp] theorem algorithm_4_p (j : ℕ) :
    (algorithm_4 H g j).p = (CG.iterate (H : E →ₗ[ℝ] E) (-g) 0 j).p := rfl

/-- The **step length** $\alpha_j$ of Algorithm 4 of [royer2020newton]:
$$\alpha_j = \frac{\|r_j\|^2}{p_j^\top \bar H p_j},$$
with the value $0$ when $p_j^\top \bar H p_j = 0$. -/
noncomputable def algorithm_4_alpha (j : ℕ) : ℝ :=
  ‖(algorithm_4 H g j).r‖ ^ 2 / ⟪(algorithm_4 H g j).p, H (algorithm_4 H g j).p⟫

/-- The **loop condition** of Algorithm 4 of [royer2020newton] at iteration $j$:
$p_j^\top \bar H p_j > 0$ and $r_j \ne 0$. -/
def Algorithm4Loop (j : ℕ) : Prop :=
  0 < ⟪(algorithm_4 H g j).p, H (algorithm_4 H g j).p⟫ ∧ (algorithm_4 H g j).r ≠ 0

/-- The curvature $p_j^\top \bar H p_j$ in backbone form. -/
private theorem re_inner_eq (j : ℕ) :
    RCLike.re (inner ℝ ((H : E →ₗ[ℝ] E) (CG.iterate (H : E →ₗ[ℝ] E) (-g) 0 j).p)
      (CG.iterate (H : E →ₗ[ℝ] E) (-g) 0 j).p) =
      ⟪(algorithm_4 H g j).p, H (algorithm_4 H g j).p⟫ := by
  simp [real_inner_comm]

/-- A positive prefix in the notation of the source gives the backbone positive prefix. -/
private theorem re_pos_of_pos {k : ℕ}
    (hpos : ∀ i < k, 0 < ⟪(algorithm_4 H g i).p, H (algorithm_4 H g i).p⟫) :
    ∀ i < k, 0 < RCLike.re (inner ℝ ((H : E →ₗ[ℝ] E) (CG.iterate (H : E →ₗ[ℝ] E) (-g) 0 i).p)
      (CG.iterate (H : E →ₗ[ℝ] E) (-g) 0 i).p) := fun i hi => by
  rw [re_inner_eq]; exact hpos i hi

/-- The loop condition of Algorithm 4 reduces to its curvature test: $p_j^\top \bar H p_j > 0$
forces $r_j \ne 0$. -/
theorem algorithm4Loop_iff (j : ℕ) :
    Algorithm4Loop H g j ↔ 0 < ⟪(algorithm_4 H g j).p, H (algorithm_4 H g j).p⟫ := by
  refine ⟨And.left, fun h => ⟨h, ?_⟩⟩
  have := CG.residual_ne_zero_of_re_inner_apply_pos (A := (H : E →ₗ[ℝ] E)) (-g) 0
    (k := j) (by rw [re_inner_eq]; exact h)
  simpa using this

/-- The step length of Algorithm 4 is the backbone CG step length. -/
private theorem alpha_eq (j : ℕ) :
    CG.alpha (H : E →ₗ[ℝ] E) (CG.iterate (H : E →ₗ[ℝ] E) (-g) 0 j) =
      algorithm_4_alpha H g j := by
  rw [CG.alpha, algorithm_4_alpha, real_inner_self_eq_norm_sq, algorithm_4_r, norm_neg,
    algorithm_4_p, real_inner_comm]
  rfl

/-- **Algorithm 4** of [royer2020newton], initialization: $y_0 = 0$, $r_0 = g$ and
$p_0 = -r_0 = -g$. -/
theorem algorithm_4_init :
    (algorithm_4 H g 0).x = 0 ∧ (algorithm_4 H g 0).r = g ∧ (algorithm_4 H g 0).p = -g := by
  simp

/-- **Algorithm 4** of [royer2020newton], one iteration: with
$\alpha_j = \|r_j\|^2 / p_j^\top \bar H p_j$ (`RoyerONeillWright.algorithm_4_alpha`),
$$y_{j+1} = y_j + \alpha_j p_j, \qquad r_{j+1} = r_j + \alpha_j \bar H p_j, \qquad
  p_{j+1} = -r_{j+1} + \frac{\|r_{j+1}\|^2}{\|r_j\|^2} p_j.$$
The divisions use Lean's convention $t / 0 = 0$. -/
theorem algorithm_4_step (j : ℕ) :
    (algorithm_4 H g (j + 1)).x =
        (algorithm_4 H g j).x + algorithm_4_alpha H g j • (algorithm_4 H g j).p ∧
      (algorithm_4 H g (j + 1)).r =
        (algorithm_4 H g j).r + algorithm_4_alpha H g j • H (algorithm_4 H g j).p ∧
      (algorithm_4 H g (j + 1)).p = -(algorithm_4 H g (j + 1)).r +
        (‖(algorithm_4 H g (j + 1)).r‖ ^ 2 / ‖(algorithm_4 H g j).r‖ ^ 2) •
          (algorithm_4 H g j).p := by
  refine ⟨?_, ?_, ?_⟩
  · rw [algorithm_4_x, algorithm_4_x, CG.iterate_succ_x, alpha_eq]; rfl
  · rw [algorithm_4_r, algorithm_4_r, CG.iterate_succ_r, alpha_eq, neg_sub]
    simp only [ContinuousLinearMap.coe_coe, algorithm_4_p]
    abel
  · simp only [algorithm_4_p, algorithm_4_r, neg_neg, norm_neg]
    rw [CG.iterate_succ_p, CG.beta_iterate, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq]

/-- **Display (38)** of [royer2020newton]. For an operator $\bar H$ on $E$ and $g \in E$, the
quadratic $q : E \to \mathbb{R}$ is
$$q(y) = \tfrac12 y^\top \bar H y + g^\top y.$$

It is defined as the energy functional `energyFunctional H (-g)` of the system $\bar H y = -g$;
`RoyerONeillWright.equation_38_apply` gives the formula of the source. -/
noncomputable def equation_38 : E → ℝ :=
  energyFunctional (H : E →ₗ[ℝ] E) (-g)

/-- The quadratic (38) of [royer2020newton] at $y$: $q(y) = \frac12 y^\top \bar H y + g^\top y$. -/
theorem equation_38_apply (y : E) : equation_38 H g y = 1 / 2 * ⟪y, H y⟫ + ⟪g, y⟫ := by
  simp only [equation_38, energyFunctional, RCLike.re_to_real, ContinuousLinearMap.coe_coe,
    inner_neg_right, real_inner_comm y]
  ring

/-- The gradient of the quadratic (38) of [royer2020newton]: for a symmetric $\bar H$,
$\nabla q(y) = \bar H y + g$. -/
theorem hasGradientAt_eq_38 [CompleteSpace E] (hH : (H : E →ₗ[ℝ] E).IsSymmetric) (y : E) :
    HasGradientAt (equation_38 H g) (H y + g) y := by
  have := hasGradientAt_energyFunctional hH (-g) y
  rwa [sub_neg_eq_add] at this

/-- The residual of Algorithm 4 of [royer2020newton] is the gradient of the quadratic (38) at the
iterate: $r_j = g + \bar H y_j$. -/
theorem algorithm_4_r_eq (j : ℕ) : (algorithm_4 H g j).r = g + H (algorithm_4 H g j).x := by
  rw [algorithm_4_r, CG.residual_eq, algorithm_4_x]
  simp [add_comm]

/-! ### Lemma 7 -/

variable {H g}

/-- **Display (39)** of [royer2020newton]. Let $\bar H$ be an operator on $E$, $g \in E$ and
$j \in \mathbb{N}$, and suppose that the loop of Algorithm 4 runs at the iterations
$0, \dots, j - 1$. Then
$$\frac{p_i^\top \bar H p_i}{\|p_i\|^2} > 0 \qquad (i = 0, 1, \dots, j - 1).$$
-/
theorem equation_39 {j : ℕ} (hj : ∀ i < j, Algorithm4Loop H g i) :
    ∀ i < j,
      0 < ⟪(algorithm_4 H g i).p, H (algorithm_4 H g i).p⟫ / ‖(algorithm_4 H g i).p‖ ^ 2 := by
  intro i hi
  have h := (hj i hi).1
  have hp : (algorithm_4 H g i).p ≠ 0 := by
    intro h0; rw [h0, map_zero, inner_zero_left] at h; exact lt_irrefl _ h
  positivity

/-- **Lemma 7, Property 1** of [royer2020newton]. Let $\bar H$ be an operator on $E$ and
$g \in E$. Then for every $i \in \mathbb{N}$ the iterate of Algorithm 4 satisfies
$$y_i \in \operatorname{span}\{p_0, \dots, p_{i-1}\}.$$

**Generalization.** The source states this for $1 \le i \le j$ after $j$ iterations; it holds for
every $i$ and every operator, and for $i = 0$ it says $y_0 = 0$.

The span is
`Submodule.span ℝ ((fun l => (algorithm_4 H g l).p) '' Set.Iio i)`. -/
theorem lemma_7_property_1 (i : ℕ) :
    (algorithm_4 H g i).x ∈ Submodule.span ℝ ((fun l => (algorithm_4 H g l).p) '' Set.Iio i) := by
  have h := CG.iterate_x_sub_iterate_x_eq_sum (A := (H : E →ₗ[ℝ] E)) (-g) 0 (Nat.zero_le i)
  simp only [CG.iterate_zero, CG.init_x, sub_zero] at h
  rw [algorithm_4_x, h]
  refine Submodule.sum_mem _ fun k hk => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  exact ⟨k, by simpa using (Finset.mem_Ico.1 hk).2, rfl⟩

/-- **Lemma 7, Property 2** of [royer2020newton]. Let $\bar H$ be a symmetric operator on a
finite-dimensional space $E$, $g \in E$ and $j \in \mathbb{N}$, and suppose that
$p_i^\top \bar H p_i > 0$ for all $i < j$. Then for Algorithm 4:

* for $1 \le i \le j$, $r_i \in \operatorname{span}\{p_0, \dots, p_i\}$ and
  $r_i^\top v = 0$ for all $v \in \operatorname{span}\{p_0, \dots, p_{i-1}\}$;
* in particular $r_i^\top r_l = 0$ for $0 \le l < i \le j$;
* if $j = n = \operatorname{finrank} E$, then $r_n = 0$.

The spans are `Submodule.span ℝ` of the images of `Set.Iic i` and `Set.Iio i` under
$l \mapsto p_l$. -/
theorem lemma_7_property_2 [FiniteDimensional ℝ E] (hH : (H : E →ₗ[ℝ] E).IsSymmetric) {j : ℕ}
    (hpos : ∀ i < j, 0 < ⟪(algorithm_4 H g i).p, H (algorithm_4 H g i).p⟫) :
    (∀ i, 1 ≤ i → i ≤ j →
      (algorithm_4 H g i).r ∈ Submodule.span ℝ ((fun l => (algorithm_4 H g l).p) '' Set.Iic i) ∧
      ∀ v ∈ Submodule.span ℝ ((fun l => (algorithm_4 H g l).p) '' Set.Iio i),
        ⟪(algorithm_4 H g i).r, v⟫ = 0) ∧
    (∀ l i, l < i → i ≤ j → ⟪(algorithm_4 H g i).r, (algorithm_4 H g l).r⟫ = 0) ∧
    (j = Module.finrank ℝ E → (algorithm_4 H g j).r = 0) := by
  have hpos' := re_pos_of_pos H g hpos
  refine ⟨fun i _ hij => ⟨?_, ?_⟩, fun l i hli hij => ?_, fun hj => ?_⟩
  · have hspan := CG.span_direction_eq_of_pos_prefix (A := (H : E →ₗ[ℝ] E)) (-g) 0 (k := i)
      fun l hl => hpos' l (by omega)
    have hr := CG.residual_mem_subspace (H : E →ₗ[ℝ] E) (-g) 0 i
    rw [← hspan] at hr
    rw [algorithm_4_r]
    refine Submodule.neg_mem _ (Submodule.span_mono ?_ hr)
    rintro _ ⟨l, rfl⟩
    exact ⟨l, Set.mem_Iic.2 (Nat.lt_succ_iff.1 l.2), rfl⟩
  · intro v hv
    have hgal := (CG.isGalerkinIterate_of_pos_prefix (A := (H : E →ₗ[ℝ] E)) (-g) 0 hH (k := i)
      fun l hl => hpos' l (by omega)).orth
    rw [← CG.residual_eq] at hgal
    have hle : Submodule.span ℝ ((fun l => (algorithm_4 H g l).p) '' Set.Iio i) ≤
        Krylov.subspace (H : E →ₗ[ℝ] E) (-g - (H : E →ₗ[ℝ] E) 0) i := by
      rw [Submodule.span_le]
      rintro _ ⟨l, hl, rfl⟩
      exact Krylov.subspace_mono _ _ (Nat.succ_le_of_lt hl)
        (CG.direction_mem_subspace (H : E →ₗ[ℝ] E) (-g) 0 l)
    have := (Submodule.mem_orthogonal _ _).1 hgal v (hle hv)
    rw [algorithm_4_r, inner_neg_left, real_inner_comm, this, neg_zero]
  · rw [algorithm_4_r, algorithm_4_r, inner_neg_neg]
    exact CG.inner_residual_eq_zero_of_pos_prefix (-g) 0 hH hpos' hij (by omega) (by omega)
  · rw [algorithm_4_r, CG.residual_eq_zero_of_finrank_le_of_pos_prefix (-g) 0 hH hpos' hj.ge,
      neg_zero]

/-- **Lemma 7, Property 3** of [royer2020newton]. Let $\bar H$ be a symmetric operator on $E$,
$g \in E$ and $j \in \mathbb{N}$, and suppose that $p_i^\top \bar H p_i > 0$ for all $i < j$.
Then for Algorithm 4,
$$\|r_i\| \le \|p_i\| \qquad (i = 0, 1, \dots, j).$$
-/
theorem lemma_7_property_3 (hH : (H : E →ₗ[ℝ] E).IsSymmetric) {j : ℕ}
    (hpos : ∀ i < j, 0 < ⟪(algorithm_4 H g i).p, H (algorithm_4 H g i).p⟫) {i : ℕ} (hi : i ≤ j) :
    ‖(algorithm_4 H g i).r‖ ≤ ‖(algorithm_4 H g i).p‖ := by
  rw [algorithm_4_r, norm_neg]
  exact CG.norm_residual_le_norm_direction_of_pos_prefix (-g) 0 hH (re_pos_of_pos H g hpos) hi

/-- **Lemma 7, Property 4** of [royer2020newton]. Let $\bar H$ be a symmetric operator on $E$,
$g \in E$ and $j \in \mathbb{N}$, and suppose that $p_i^\top \bar H p_i > 0$ for all $i < j$.
Then for Algorithm 4,
$$r_i^\top p_i = -\|r_i\|^2 \qquad (i = 0, 1, \dots, j).$$
-/
theorem lemma_7_property_4 (hH : (H : E →ₗ[ℝ] E).IsSymmetric) {j : ℕ}
    (hpos : ∀ i < j, 0 < ⟪(algorithm_4 H g i).p, H (algorithm_4 H g i).p⟫) {i : ℕ} (hi : i ≤ j) :
    ⟪(algorithm_4 H g i).r, (algorithm_4 H g i).p⟫ = -‖(algorithm_4 H g i).r‖ ^ 2 := by
  rw [algorithm_4_r, inner_neg_left, norm_neg, algorithm_4_p,
    CG.inner_residual_direction_self_of_pos_prefix (-g) 0 hH
      (fun l hl => re_pos_of_pos H g hpos l (by omega)), real_inner_self_eq_norm_sq]

/-- **Lemma 7, Property 5** of [royer2020newton]. Let $\bar H$ be a symmetric operator on $E$,
$g \in E$ and $j \in \mathbb{N}$, and suppose that $p_i^\top \bar H p_i > 0$ for all $i < j$.
Then the directions of Algorithm 4 are conjugate:
$$p_i^\top \bar H p_k = 0 \qquad (i, k = 0, 1, \dots, j, \ k \ne i).$$
-/
theorem lemma_7_property_5 (hH : (H : E →ₗ[ℝ] E).IsSymmetric) {j : ℕ}
    (hpos : ∀ i < j, 0 < ⟪(algorithm_4 H g i).p, H (algorithm_4 H g i).p⟫) {i k : ℕ}
    (hi : i ≤ j) (hk : k ≤ j) (hki : k ≠ i) :
    ⟪(algorithm_4 H g i).p, H (algorithm_4 H g k).p⟫ = 0 := by
  have := CG.inner_apply_direction_eq_zero_of_pos_prefix (-g) 0 hH (re_pos_of_pos H g hpos) hk hi
    hki
  rw [real_inner_comm]
  simpa using this

/-- **Lemma 7, Property 6** of [royer2020newton]. Let $\bar H$ be an operator on $E$, $g \in E$
and $j \in \mathbb{N}$, and suppose that $p_i^\top \bar H p_i > 0$ for all $i < j$. Then for
Algorithm 4,
$$p_i = -\sum_{k=0}^{i} \frac{\|r_i\|^2}{\|r_k\|^2} r_k \qquad (i = 0, 1, \dots, j).$$

**Generalization.** Symmetry of $\bar H$ is not needed.

The term $k = i$ is $r_i$ also when $r_i = 0$, by Lean's convention $0 / 0 = 0$. -/
theorem lemma_7_property_6 {j : ℕ}
    (hpos : ∀ i < j, 0 < ⟪(algorithm_4 H g i).p, H (algorithm_4 H g i).p⟫) {i : ℕ} (hi : i ≤ j) :
    (algorithm_4 H g i).p = -∑ k ∈ Finset.range (i + 1),
      (‖(algorithm_4 H g i).r‖ ^ 2 / ‖(algorithm_4 H g k).r‖ ^ 2) • (algorithm_4 H g k).r := by
  have := CG.direction_eq_sum_residual_of_pos_prefix (A := (H : E →ₗ[ℝ] E)) (-g) 0 (i := i)
    fun l hl => re_pos_of_pos H g hpos l (by omega)
  simp only [algorithm_4_p, algorithm_4_r, norm_neg, smul_neg, Finset.sum_neg_distrib, neg_neg]
  simpa using this

/-- **Lemma 7, Property 7** of [royer2020newton]. Let $\bar H$ be a symmetric operator on $E$,
$g \in E$ and $j \in \mathbb{N}$, and suppose that $p_i^\top \bar H p_i > 0$ for all $i < j$.
Then Algorithm 4 decreases the quadratic $q$ of (38) by
$$q(y_{i+1}) = q(y_i) - \frac{\|r_i\|^4}{2 p_i^\top \bar H p_i} \qquad
  (i = 0, 1, \dots, j - 1).$$
-/
theorem lemma_7_property_7 (hH : (H : E →ₗ[ℝ] E).IsSymmetric) {j : ℕ}
    (hpos : ∀ i < j, 0 < ⟪(algorithm_4 H g i).p, H (algorithm_4 H g i).p⟫) {i : ℕ} (hi : i < j) :
    equation_38 H g (algorithm_4 H g (i + 1)).x = equation_38 H g (algorithm_4 H g i).x -
      ‖(algorithm_4 H g i).r‖ ^ 4 / (2 * ⟪(algorithm_4 H g i).p, H (algorithm_4 H g i).p⟫) := by
  have := CG.energyFunctional_iterate_succ_of_pos_prefix (A := (H : E →ₗ[ℝ] E)) (-g) 0 hH (i := i)
    fun l hl => re_pos_of_pos H g hpos l (by omega)
  rw [re_inner_eq] at this
  simpa [equation_38] using this

/-- **Lemma 7, Property 8** of [royer2020newton]. Let $\bar H$ be a symmetric operator on $E$,
$g \in E$ and $j \in \mathbb{N}$, and suppose that $p_i^\top \bar H p_i > 0$ for all $i < j$.
Then for Algorithm 4,
$$r_i^\top \bar H r_i \ge p_i^\top \bar H p_i \qquad (i = 0, 1, \dots, j).$$
-/
theorem lemma_7_property_8 (hH : (H : E →ₗ[ℝ] E).IsSymmetric) {j : ℕ}
    (hpos : ∀ i < j, 0 < ⟪(algorithm_4 H g i).p, H (algorithm_4 H g i).p⟫) {i : ℕ} (hi : i ≤ j) :
    ⟪(algorithm_4 H g i).p, H (algorithm_4 H g i).p⟫ ≤
      ⟪(algorithm_4 H g i).r, H (algorithm_4 H g i).r⟫ := by
  have := CG.inner_apply_residual_ge_of_pos_prefix (A := (H : E →ₗ[ℝ] E)) (-g) 0 hH (i := i)
    fun l hl => re_pos_of_pos H g hpos l (by omega)
  rw [re_inner_eq] at this
  simpa [real_inner_comm] using this

/-- **Lemma 7** of [royer2020newton]. Let $\bar H$ be a symmetric operator on a
finite-dimensional real inner product space $E$ of dimension $n$, let $g \in E$ and
$j \in \mathbb{N}$, and suppose that $j$ iterations of the loop of Algorithm 4 are performed: the
loop condition $p_i^\top \bar H p_i > 0$, $r_i \ne 0$ holds for $i = 0, 1, \dots, j - 1$. Then
(39) holds, $p_i^\top \bar H p_i / \|p_i\|^2 > 0$ for $i < j$, and moreover:

1. $y_i \in \operatorname{span}\{p_0, \dots, p_{i-1}\}$ for $i = 1, \dots, j$.
2. $r_i \in \operatorname{span}\{p_0, \dots, p_i\}$ and $r_i^\top v = 0$ for all
   $v \in \operatorname{span}\{p_0, \dots, p_{i-1}\}$, for $i = 1, \dots, j$. In particular
   $r_i^\top r_l = 0$ if $0 \le l < i \le j$, and $r_n = 0$ if $j = n$.
3. $\|r_i\| \le \|p_i\|$ for $i = 0, \dots, j$.
4. $r_i^\top p_i = -\|r_i\|^2$ for $i = 0, \dots, j$.
5. $p_i^\top \bar H p_k = 0$ for $i, k = 0, \dots, j$ with $k \ne i$.
6. $p_i = -\sum_{k=0}^{i} (\|r_i\|^2 / \|r_k\|^2) r_k$ for $i = 0, \dots, j$.
7. $q(y_{i+1}) = q(y_i) - \|r_i\|^4 / (2 p_i^\top \bar H p_i)$ for $i = 0, \dots, j - 1$.
8. $r_i^\top \bar H r_i \ge p_i^\top \bar H p_i$ for $i = 0, \dots, j$.

The loop condition is `RoyerONeillWright.Algorithm4Loop`, and $q$ is
`RoyerONeillWright.equation_38`. The parts are `RoyerONeillWright.equation_39` and
`RoyerONeillWright.lemma_7_property_1` to `RoyerONeillWright.lemma_7_property_8`, which assume
only $p_i^\top \bar H p_i > 0$ for $i < j$; this implies the loop condition
(`RoyerONeillWright.algorithm4Loop_iff`). They specialize the results of
`Numlib.NumericalLinearAlgebra.Krylov.CG.PositivePrefix`. -/
theorem lemma_7 [FiniteDimensional ℝ E] (hH : (H : E →ₗ[ℝ] E).IsSymmetric) {j : ℕ}
    (hj : ∀ i < j, Algorithm4Loop H g i) :
    (∀ i < j,
      0 < ⟪(algorithm_4 H g i).p, H (algorithm_4 H g i).p⟫ / ‖(algorithm_4 H g i).p‖ ^ 2) ∧
    (∀ i, 1 ≤ i → i ≤ j →
      (algorithm_4 H g i).x ∈ Submodule.span ℝ ((fun l => (algorithm_4 H g l).p) '' Set.Iio i)) ∧
    ((∀ i, 1 ≤ i → i ≤ j →
      (algorithm_4 H g i).r ∈ Submodule.span ℝ ((fun l => (algorithm_4 H g l).p) '' Set.Iic i) ∧
      ∀ v ∈ Submodule.span ℝ ((fun l => (algorithm_4 H g l).p) '' Set.Iio i),
        ⟪(algorithm_4 H g i).r, v⟫ = 0) ∧
      (∀ l i, l < i → i ≤ j → ⟪(algorithm_4 H g i).r, (algorithm_4 H g l).r⟫ = 0) ∧
      (j = Module.finrank ℝ E → (algorithm_4 H g j).r = 0)) ∧
    (∀ i ≤ j, ‖(algorithm_4 H g i).r‖ ≤ ‖(algorithm_4 H g i).p‖) ∧
    (∀ i ≤ j, ⟪(algorithm_4 H g i).r, (algorithm_4 H g i).p⟫ = -‖(algorithm_4 H g i).r‖ ^ 2) ∧
    (∀ i ≤ j, ∀ k ≤ j, k ≠ i → ⟪(algorithm_4 H g i).p, H (algorithm_4 H g k).p⟫ = 0) ∧
    (∀ i ≤ j, (algorithm_4 H g i).p = -∑ k ∈ Finset.range (i + 1),
      (‖(algorithm_4 H g i).r‖ ^ 2 / ‖(algorithm_4 H g k).r‖ ^ 2) • (algorithm_4 H g k).r) ∧
    (∀ i < j, equation_38 H g (algorithm_4 H g (i + 1)).x = equation_38 H g (algorithm_4 H g i).x -
      ‖(algorithm_4 H g i).r‖ ^ 4 / (2 * ⟪(algorithm_4 H g i).p, H (algorithm_4 H g i).p⟫)) ∧
    (∀ i ≤ j, ⟪(algorithm_4 H g i).p, H (algorithm_4 H g i).p⟫ ≤
      ⟪(algorithm_4 H g i).r, H (algorithm_4 H g i).r⟫) := by
  have hpos : ∀ i < j, 0 < ⟪(algorithm_4 H g i).p, H (algorithm_4 H g i).p⟫ :=
    fun i hi => (hj i hi).1
  obtain ⟨h2a, h2b, h2c⟩ := lemma_7_property_2 hH hpos
  exact ⟨equation_39 hj, fun i _ _ => lemma_7_property_1 i, ⟨h2a, h2b, h2c⟩,
    fun i hi => lemma_7_property_3 hH hpos hi, fun i hi => lemma_7_property_4 hH hpos hi,
    fun i hi k hk hki => lemma_7_property_5 hH hpos hi hk hki,
    fun i hi => lemma_7_property_6 hpos hi, fun i hi => lemma_7_property_7 hH hpos hi,
    fun i hi => lemma_7_property_8 hH hpos hi⟩

/-! ### Lemma 8 -/

/-- **Display (40)** of [royer2020newton]. Let $\bar H$ be a symmetric operator on $E$, $g \in E$
and $j \in \mathbb{N}$, and suppose that $p_k^\top \bar H p_k > 0$ for $k = 0, 1, \dots, j$, so
that Algorithm 4 computes the iterates up to $y_{j+1}$. Then for every $i \in \{0, \dots, j\}$,
$$(y_{j+1} - y_i)^\top \bar H (y_{j+1} - y_i) = \sum_{k=i}^{j} \alpha_k \|r_k\|^2,$$
where $\alpha_k = \|r_k\|^2 / p_k^\top \bar H p_k$ is `RoyerONeillWright.algorithm_4_alpha`.

The sum over $k = i, \dots, j$ is a sum over `Finset.Ico i (j + 1)`. The proof specializes
`CG.inner_apply_iterate_sub_eq_sum`. -/
theorem equation_40 (hH : (H : E →ₗ[ℝ] E).IsSymmetric) {j : ℕ}
    (hpos : ∀ k ≤ j, 0 < ⟪(algorithm_4 H g k).p, H (algorithm_4 H g k).p⟫) {i : ℕ}
    (hi : i ≤ j) :
    ⟪(algorithm_4 H g (j + 1)).x - (algorithm_4 H g i).x,
        H ((algorithm_4 H g (j + 1)).x - (algorithm_4 H g i).x)⟫ =
      ∑ k ∈ Finset.Ico i (j + 1), algorithm_4_alpha H g k * ‖(algorithm_4 H g k).r‖ ^ 2 := by
  have := CG.inner_apply_iterate_sub_eq_sum (A := (H : E →ₗ[ℝ] E)) (-g) 0 hH (j := j) (i := i)
    (fun l hl => by rw [re_inner_eq]; exact hpos l hl) (by omega)
  simp only [RCLike.re_to_real, alpha_eq] at this
  rw [real_inner_comm]
  simpa using this

/-- **Lemma 8** of [royer2020newton]. Let $\bar H$ be a symmetric operator on $E$, $g \in E$ and
$j \in \mathbb{N}$, and suppose that $p_k^\top \bar H p_k > 0$ for $k = 0, 1, \dots, j$, so that
Algorithm 4 computes the iterates up to $y_{j+1}$. Then for every $i \in \{0, \dots, j\}$, the
curvature ratio (6) is
$$\frac{(y_{j+1} - y_i)^\top \bar H (y_{j+1} - y_i)}{\|y_{j+1} - y_i\|^2} =
  \frac{\sum_{k=i}^{j} \alpha_k \|r_k\|^2}{\sum_{\ell=0}^{j}
    \big[\sum_{k=\max\{\ell, i\}}^{j} \alpha_k \|r_k\|^2\big]^2 / \|r_\ell\|^2},$$
where $\alpha_k = \|r_k\|^2 / p_k^\top \bar H p_k$ is `RoyerONeillWright.algorithm_4_alpha`.

**Generalization.** The source states the lemma for Algorithm 1 when it computes $y_{j+1}$. The
iterates of Algorithm 1 are those of Algorithm 4 for the damped operator, whose directions
$p_0, \dots, p_j$ then have curvature at least $\varepsilon\|p_k\|^2 > 0$; here every symmetric
$\bar H$ with positive curvature along $p_0, \dots, p_j$ is allowed.

Both sides use Lean's convention $t / 0 = 0$. The numerator is (40)
(`RoyerONeillWright.equation_40`), and the denominator is `CG.norm_iterate_sub_sq_eq_sum`. -/
theorem lemma_8 (hH : (H : E →ₗ[ℝ] E).IsSymmetric) {j : ℕ}
    (hpos : ∀ k ≤ j, 0 < ⟪(algorithm_4 H g k).p, H (algorithm_4 H g k).p⟫) {i : ℕ}
    (hi : i ≤ j) :
    ⟪(algorithm_4 H g (j + 1)).x - (algorithm_4 H g i).x,
        H ((algorithm_4 H g (j + 1)).x - (algorithm_4 H g i).x)⟫ /
        ‖(algorithm_4 H g (j + 1)).x - (algorithm_4 H g i).x‖ ^ 2 =
      (∑ k ∈ Finset.Ico i (j + 1), algorithm_4_alpha H g k * ‖(algorithm_4 H g k).r‖ ^ 2) /
        ∑ l ∈ Finset.range (j + 1),
          (∑ k ∈ Finset.Ico (max l i) (j + 1),
            algorithm_4_alpha H g k * ‖(algorithm_4 H g k).r‖ ^ 2) ^ 2 /
              ‖(algorithm_4 H g l).r‖ ^ 2 := by
  have hden := CG.norm_iterate_sub_sq_eq_sum (A := (H : E →ₗ[ℝ] E)) (-g) 0 hH (j := j) (i := i)
    (fun l hl => by rw [re_inner_eq]; exact hpos l hl) (by omega)
  simp only [RCLike.re_to_real, alpha_eq] at hden
  rw [equation_40 hH hpos hi]
  simpa using congrArg (fun t => (∑ k ∈ Finset.Ico i (j + 1),
    algorithm_4_alpha H g k * ‖(algorithm_4 H g k).r‖ ^ 2) / t) hden

end RoyerONeillWright
