/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.InnerProductSpace.LeastSquares
import Numlib.LinearAlgebra.GeneralizedInverse.Matrix

/-!
# Liu, Milzarek and Roosta, Section 3: Pseudoinverse solutions in preconditioned MINRES

This module formalizes the introduction of Section 3 of [liu2025obtaining], before §3.1.
Example 3.0.1 shows that on an incompatible system a positive definite split preconditioner
changes the pseudoinverse solution: with $A = \operatorname{diag}(a, 0)$, $\mathbf{b} = (1, 1)$
and $M^{1/2} = \begin{bmatrix} b & 1 \\ 1 & 1 \end{bmatrix}$, the vector
$x = M^{1/2} (M^{1/2} A M^{1/2})^\dagger M^{1/2} \mathbf{b}$ differs from $x^+ = A^\dagger
\mathbf{b}$. The section then writes a preconditioner as $M = S S^*$ for a subpreconditioner
$S \in \mathbb{C}^{d \times m}$ and lists identities between $S$, $M$ and their pseudoinverses
(Fact 3.0.1), in terms of an economy SVD $S = P \Sigma K^*$ (3.2). The proofs use the
pseudoinverse identities of `Numlib.LinearAlgebra.GeneralizedInverse.Matrix` and the
characterization `Matrix.pinv_unique`.

## Main definitions

* Example 3.0.1, `LiuMilzarekRoosta.example_3_0_1_A`, `LiuMilzarekRoosta.example_3_0_1_sqrtM`,
  `LiuMilzarekRoosta.example_3_0_1_rhs`, `LiuMilzarekRoosta.example_3_0_1_x`: the data of the
  example and the vector $x$.

## Main results

* Example 3.0.1, `LiuMilzarekRoosta.example_3_0_1`: $\mathbf{b} \notin \operatorname{Range}(A)$,
  the formulas for $x - x^+$ and $r - r^+$, $M^{1/2} \succ 0$ if and only if $b > 1$, and both
  differences tend to $0$ as $b \to \infty$.
* Fact 3.0.1, `LiuMilzarekRoosta.fact_3_0_1`: (3.3a)–(3.3c).
* (3.2) and (3.3d), `LiuMilzarekRoosta.fact_3_0_1_d`: the formulas in terms of an economy SVD.

## Conventions

* The scalar parameter $b$ of Example 3.0.1 is `b : ℝ`, and the right-hand side $\mathbf{b}$ is
  `LiuMilzarekRoosta.example_3_0_1_rhs`.
* A diagonal matrix $\Sigma$ with real diagonal $\sigma$ is `Matrix.diagonal (fun i ↦ (σ i : ℂ))`.

## Deviations from the source

* **Example 3.0.1** (reading). The formulas hold for every real $b$; $M^{1/2}$ is positive
  definite if and only if $b > 1$.
* **Fact 3.0.1** (reading). (3.3a)–(3.3c) are stated for every $S$, without the factors of (3.2);
  (3.3d) is stated for every factorization of the form (3.2).
-/

open Matrix Filter Topology
open scoped ComplexOrder

namespace LiuMilzarekRoosta

/-! ### Example 3.0.1 -/

/-- **Example 3.0.1** of [liu2025obtaining], the matrix
$A = \begin{bmatrix} a & 0 \\ 0 & 0 \end{bmatrix} \in \mathbb{C}^{2 \times 2}$ for $a \in
\mathbb{R}$. -/
def example_3_0_1_A (a : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := !![(a : ℂ), 0; 0, 0]

/-- **Example 3.0.1** of [liu2025obtaining], the square root of the preconditioner,
$M^{1/2} = \begin{bmatrix} b & 1 \\ 1 & 1 \end{bmatrix} \in \mathbb{C}^{2 \times 2}$ for
$b \in \mathbb{R}$. -/
def example_3_0_1_sqrtM (b : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := !![(b : ℂ), 1; 1, 1]

/-- **Example 3.0.1** of [liu2025obtaining], the right-hand side
$\mathbf{b} = (1, 1)^\top \in \mathbb{C}^2$. -/
def example_3_0_1_rhs : EuclideanSpace ℂ (Fin 2) := !₂[1, 1]

/-- **Example 3.0.1** of [liu2025obtaining], the preconditioned pseudoinverse solution. With
$A$, $M^{1/2}$ and $\mathbf{b}$ as in the example, $y = (M^{1/2} A M^{1/2})^\dagger M^{1/2}
\mathbf{b}$ is the pseudoinverse solution of the split-preconditioned problem (3.1), and
$$x = M^{1/2} y.$$
-/
noncomputable def example_3_0_1_x (a b : ℝ) : EuclideanSpace ℂ (Fin 2) :=
  toEuclideanLin (example_3_0_1_sqrtM b)
    (toEuclideanLin (example_3_0_1_sqrtM b * example_3_0_1_A a * example_3_0_1_sqrtM b).pinv
      (toEuclideanLin (example_3_0_1_sqrtM b) example_3_0_1_rhs))

/-- **Example 3.0.1** of [liu2025obtaining], the pseudoinverse solution
$x^+ = A^\dagger \mathbf{b}$ of the unpreconditioned problem. -/
noncomputable def example_3_0_1_xPlus (a : ℝ) : EuclideanSpace ℂ (Fin 2) :=
  toEuclideanLin (example_3_0_1_A a).pinv example_3_0_1_rhs

private theorem ofReal_sq_add_one_ne_zero (b : ℝ) : (b : ℂ) ^ 2 + 1 ≠ 0 := by
  have : (0 : ℝ) < b ^ 2 + 1 := by positivity
  exact_mod_cast this.ne'

/-- The pseudoinverse of $A = \operatorname{diag}(a, 0)$ is $\operatorname{diag}(1/a, 0)$. -/
private theorem example_3_0_1_A_pinv {a : ℝ} (ha : a ≠ 0) :
    (example_3_0_1_A a).pinv = !![1 / (a : ℂ), 0; 0, 0] := by
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha
  symm
  apply Matrix.pinv_unique <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [example_3_0_1_A, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, ha']

/-- The pseudoinverse of $M^{1/2} A M^{1/2} = a\,(b, 1)^\top (b, 1)$ is
$(b, 1)^\top (b, 1) / (a (b^2 + 1)^2)$. -/
private theorem example_3_0_1_pinv {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    (example_3_0_1_sqrtM b * example_3_0_1_A a * example_3_0_1_sqrtM b).pinv =
      (1 / ((a : ℂ) * ((b : ℂ) ^ 2 + 1) ^ 2)) • !![(b : ℂ) ^ 2, b; b, 1] := by
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha
  have hs := ofReal_sq_add_one_ne_zero b
  symm
  apply Matrix.pinv_unique <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [example_3_0_1_sqrtM, example_3_0_1_A, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.conjTranspose_apply] <;> field_simp

/-- The vector $x$ of Example 3.0.1 is
$$x = \frac{b^2 + b + 2}{a (b^2 + 1)^2} \begin{bmatrix} b^2 + 1 \\ b + 1 \end{bmatrix}.$$
-/
private theorem example_3_0_1_x_eq {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    example_3_0_1_x a b = !₂[((b : ℂ) ^ 2 + b + 2) / (a * ((b : ℂ) ^ 2 + 1)),
      ((b : ℂ) ^ 2 + b + 2) * (b + 1) / (a * ((b : ℂ) ^ 2 + 1) ^ 2)] := by
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha
  have hs := ofReal_sq_add_one_ne_zero b
  rw [example_3_0_1_x, example_3_0_1_pinv ha]
  ext i; fin_cases i <;>
    simp [example_3_0_1_sqrtM, example_3_0_1_rhs, Matrix.toEuclideanLin_apply, dotProduct,
      Fin.sum_univ_two] <;> field_simp <;> ring

/-- The difference $x - x^+$ of Example 3.0.1 as a vector with real entries. -/
private theorem example_3_0_1_x_sub {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    example_3_0_1_x a b - example_3_0_1_xPlus a =
      (((b + 1) / (a * (b ^ 2 + 1) ^ 2) : ℝ) : ℂ) •
        !₂[(b : ℂ) ^ 2 + 1, (b : ℂ) ^ 2 + b + 2] := by
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha
  have hs := ofReal_sq_add_one_ne_zero b
  rw [example_3_0_1_x_eq ha, example_3_0_1_xPlus, example_3_0_1_A_pinv ha]
  ext i; fin_cases i
  · simp [example_3_0_1_rhs]
    field_simp
    ring
  · simp [example_3_0_1_rhs]
    field_simp

/-- $M^{1/2} = \begin{bmatrix} b & 1 \\ 1 & 1 \end{bmatrix}$ is positive definite if and only if
$b > 1$. -/
private theorem example_3_0_1_sqrtM_posDef_iff (b : ℝ) :
    (example_3_0_1_sqrtM b).PosDef ↔ 1 < b := by
  have hq : ∀ x : Fin 2 → ℂ, star x ⬝ᵥ (example_3_0_1_sqrtM b *ᵥ x) =
      (((b - 1) * Complex.normSq (x 0) + Complex.normSq (x 0 + x 1) : ℝ) : ℂ) := by
    intro x
    apply Complex.ext <;>
      simp [example_3_0_1_sqrtM, dotProduct, Matrix.mulVec, Fin.sum_univ_two,
        Complex.normSq_apply] <;> ring
  have hH : (example_3_0_1_sqrtM b).IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [example_3_0_1_sqrtM, Matrix.conjTranspose_apply]
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  constructor
  · rintro ⟨-, h⟩
    have h1 := h (x := ![1, -1]) (by simp [funext_iff, Fin.forall_fin_two])
    rw [hq] at h1
    have h2 := Complex.zero_lt_real.1 h1
    simp at h2
    linarith
  · intro hb
    refine ⟨hH, fun x hx => ?_⟩
    rw [hq, Complex.zero_lt_real]
    rcases eq_or_ne (x 0) 0 with h0 | h0
    · have h1 : x 1 ≠ 0 := fun h1 => hx (by ext i; fin_cases i <;> simp [h0, h1])
      simpa [h0] using h1
    · have := Complex.normSq_pos.2 h0
      nlinarith [Complex.normSq_nonneg (x 0 + x 1)]

/-- Let $h$ be continuous with $h(0) = 0$. If $g(b) = h(1/b)$ for $b > 0$, then
$g(b) \to 0$ as $b \to \infty$. -/
private theorem tendsto_zero_of_eq_comp_inv {g h : ℝ → ℝ} (hh : Continuous h) (h0 : h 0 = 0)
    (hg : ∀ b, 0 < b → g b = h b⁻¹) : Tendsto g atTop (𝓝 0) := by
  have h1 : Tendsto (fun b : ℝ => h b⁻¹) atTop (𝓝 0) := by
    have h := (hh.tendsto 0).comp tendsto_inv_atTop_zero
    rw [h0] at h
    exact h
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with b hb
  exact (hg b hb).symm

/-- The difference $x - x^+$ of Example 3.0.1 tends to $0$ as $b \to \infty$. -/
private theorem tendsto_example_3_0_1 {a : ℝ} (ha : 0 < a) :
    Tendsto (fun b : ℝ => example_3_0_1_x a b -
      example_3_0_1_xPlus a) atTop (𝓝 0) := by
  have hpos : ∀ t : ℝ, 0 < a * (1 + t ^ 2) := fun t => by positivity
  have hpos2 : ∀ t : ℝ, 0 < a * (1 + t ^ 2) ^ 2 := fun t => by positivity
  have g0 : Tendsto (fun b : ℝ => (b + 1) / (a * (b ^ 2 + 1))) atTop (𝓝 0) := by
    refine tendsto_zero_of_eq_comp_inv (h := fun t => (t + t ^ 2) / (a * (1 + t ^ 2)))
      (Continuous.div (by fun_prop) (by fun_prop) fun t => (hpos t).ne') (by simp) ?_
    intro b hb
    have hb' : b ≠ 0 := hb.ne'
    field_simp
  have g1 : Tendsto (fun b : ℝ => (b + 1) * (b ^ 2 + b + 2) / (a * (b ^ 2 + 1) ^ 2)) atTop
      (𝓝 0) := by
    refine tendsto_zero_of_eq_comp_inv
      (h := fun t => (t + t ^ 2) * (1 + t + 2 * t ^ 2) / (a * (1 + t ^ 2) ^ 2))
      (Continuous.div (by fun_prop) (by fun_prop) fun t => (hpos2 t).ne') (by simp) ?_
    intro b hb
    have hb' : b ≠ 0 := hb.ne'
    field_simp
  have heq : ∀ b : ℝ, example_3_0_1_x a b -
      example_3_0_1_xPlus a =
      WithLp.toLp 2 (fun i : Fin 2 => ((![(b + 1) / (a * (b ^ 2 + 1)),
        (b + 1) * (b ^ 2 + b + 2) / (a * (b ^ 2 + 1) ^ 2)] i : ℝ) : ℂ)) := by
    intro b
    have hs := ofReal_sq_add_one_ne_zero b
    have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
    rw [example_3_0_1_x_sub ha.ne']
    ext i; fin_cases i <;> simp <;> field_simp
  simp_rw [heq]
  have hlim : Tendsto (fun b : ℝ => fun i : Fin 2 => ((![(b + 1) / (a * (b ^ 2 + 1)),
      (b + 1) * (b ^ 2 + b + 2) / (a * (b ^ 2 + 1) ^ 2)] i : ℝ) : ℂ)) atTop (𝓝 0) := by
    rw [tendsto_pi_nhds]
    intro i
    fin_cases i
    · simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto 0).comp g0
    · simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto 0).comp g1
  have h := ((PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℂ)).tendsto 0).comp hlim
  rw [WithLp.toLp_zero] at h
  exact h

/-- The difference $r - r^+$ of the residuals of Example 3.0.1 is $-A(x - x^+)$. -/
private theorem example_3_0_1_res_sub (a b : ℝ) :
    (example_3_0_1_rhs - toEuclideanLin (example_3_0_1_A a) (example_3_0_1_x a b)) -
      (example_3_0_1_rhs - toEuclideanLin (example_3_0_1_A a) (example_3_0_1_xPlus a)) =
      -toEuclideanLin (example_3_0_1_A a) (example_3_0_1_x a b - example_3_0_1_xPlus a) := by
  rw [map_sub]
  abel

/-- **Example 3.0.1** of [liu2025obtaining]. Let $a > 0$, let
$$A = \begin{bmatrix} a & 0 \\ 0 & 0 \end{bmatrix}, \qquad
\mathbf{b} = \begin{bmatrix} 1 \\ 1 \end{bmatrix}, \qquad
M^{1/2} = \begin{bmatrix} b & 1 \\ 1 & 1 \end{bmatrix} \quad (b \in \mathbb{R}),$$
let $y = (M^{1/2} A M^{1/2})^\dagger M^{1/2} \mathbf{b}$ be the pseudoinverse solution of the
preconditioned problem (3.1), $x = M^{1/2} y$, $x^+ = A^\dagger \mathbf{b}$,
$r = \mathbf{b} - Ax$ and $r^+ = \mathbf{b} - Ax^+$. Then

* $\mathbf{b} \notin \operatorname{Range}(A)$;
* for every real $b$,
  $$x - x^+ = \frac{b + 1}{a (b^2 + 1)^2} \begin{bmatrix} b^2 + 1 \\ b^2 + b + 2 \end{bmatrix},
  \qquad r - r^+ = -\frac{b + 1}{b^2 + 1} \begin{bmatrix} 1 \\ 0 \end{bmatrix};$$
* $M^{1/2}$ is positive definite if and only if $b > 1$;
* $x - x^+ \to 0$ and $r - r^+ \to 0$ as $b \to \infty$.

**Reading.** The source takes $M^{1/2}$ positive definite and leaves the range of $b$ implicit.
The formulas hold for every real $b$, and $M^{1/2} \succ 0$ exactly for $b > 1$. Both differences
vanish for $b = -1$, where $M^{1/2}$ is indefinite.

The data are `LiuMilzarekRoosta.example_3_0_1_A`, `LiuMilzarekRoosta.example_3_0_1_sqrtM` and
`LiuMilzarekRoosta.example_3_0_1_rhs`; $x$ is `LiuMilzarekRoosta.example_3_0_1_x` and $x^+$ is
`LiuMilzarekRoosta.example_3_0_1_xPlus`. The pseudoinverses are computed by
`Matrix.pinv_unique`. -/
theorem example_3_0_1 {a : ℝ} (ha : 0 < a) :
    example_3_0_1_rhs ∉ LinearMap.range (toEuclideanLin (example_3_0_1_A a)) ∧
    (∀ b : ℝ, example_3_0_1_x a b - example_3_0_1_xPlus a =
        (((b + 1) / (a * (b ^ 2 + 1) ^ 2) : ℝ) : ℂ) •
          !₂[(b : ℂ) ^ 2 + 1, (b : ℂ) ^ 2 + b + 2] ∧
      (example_3_0_1_rhs - toEuclideanLin (example_3_0_1_A a) (example_3_0_1_x a b)) -
          (example_3_0_1_rhs - toEuclideanLin (example_3_0_1_A a) (example_3_0_1_xPlus a)) =
        ((-(b + 1) / (b ^ 2 + 1) : ℝ) : ℂ) • !₂[1, 0]) ∧
    (∀ b : ℝ, (example_3_0_1_sqrtM b).PosDef ↔ 1 < b) ∧
    Tendsto (fun b => example_3_0_1_x a b - example_3_0_1_xPlus a) atTop (𝓝 0) ∧
    Tendsto (fun b =>
      (example_3_0_1_rhs - toEuclideanLin (example_3_0_1_A a) (example_3_0_1_x a b)) -
      (example_3_0_1_rhs - toEuclideanLin (example_3_0_1_A a) (example_3_0_1_xPlus a)))
      atTop (𝓝 0) := by
  refine ⟨?_, fun b => ⟨example_3_0_1_x_sub ha.ne' b, ?_⟩, example_3_0_1_sqrtM_posDef_iff,
    tendsto_example_3_0_1 ha, ?_⟩
  · rintro ⟨y, hy⟩
    have h := congrArg (fun v : EuclideanSpace ℂ (Fin 2) => v 1) hy
    simp [example_3_0_1_A, example_3_0_1_rhs, Matrix.toEuclideanLin_apply, dotProduct,
      Fin.sum_univ_two] at h
  · have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
    have hs := ofReal_sq_add_one_ne_zero b
    rw [example_3_0_1_res_sub, example_3_0_1_x_sub ha.ne']
    ext i; fin_cases i
    · simp [example_3_0_1_A]
      field_simp
      ring
    · simp [example_3_0_1_A]
  · simp_rw [example_3_0_1_res_sub]
    have hc := (LinearMap.continuous_of_finiteDimensional
      (toEuclideanLin (example_3_0_1_A a))).tendsto 0
    have h := (hc.comp (tendsto_example_3_0_1 ha)).neg
    simpa [Function.comp_def] using h

/-! ### Fact 3.0.1 -/

/-- **Fact 3.0.1** of [liu2025obtaining], (3.3a)–(3.3c). Let $S \in \mathbb{C}^{d \times m}$ and
$M = S S^*$. Then
$$M^\dagger = (S^\dagger)^* S^\dagger, \tag{3.3a}$$
$$M M^\dagger = M^\dagger M = S S^\dagger = (S^\dagger)^* S^*, \tag{3.3b}$$
$$S^\dagger S = S^* (S^\dagger)^*, \tag{3.3c}$$
the matrix $S S^\dagger$ is the orthogonal projection onto $\operatorname{Range}(S)$, and
$\operatorname{Range}(M) = \operatorname{Range}(S)$.

**Reading.** The source states these identities together with the expressions through the factors
$P$, $\Sigma$, $K$ of the economy SVD (3.2); here they are stated for every $S$, without the
factors, and the expressions through the factors are `LiuMilzarekRoosta.fact_3_0_1_d`. The
source's "$= PP^*$" in (3.3b) is read as the orthogonal projection onto
$\operatorname{Range}(S) = \operatorname{Range}(P)$.

The orthogonal projection is `Submodule.starProjection` of the range of `Matrix.toEuclideanLin S`.
The proof specializes `Matrix.pinv_self_mul_conjTranspose` and its companions in
`Numlib.LinearAlgebra.GeneralizedInverse.Matrix`, and `Matrix.mul_pinv_eq_starProjection`. -/
theorem fact_3_0_1 {d m : ℕ} (S : Matrix (Fin d) (Fin m) ℂ) :
    (S * Sᴴ).pinv = S.pinvᴴ * S.pinv ∧
    (S * Sᴴ * (S * Sᴴ).pinv = S * S.pinv ∧ (S * Sᴴ).pinv * (S * Sᴴ) = S * S.pinv ∧
      S * S.pinv = S.pinvᴴ * Sᴴ) ∧
    S.pinv * S = Sᴴ * S.pinvᴴ ∧
    toEuclideanLin (S * S.pinv) =
      ((LinearMap.range (toEuclideanLin S)).starProjection :
        EuclideanSpace ℂ (Fin d) →ₗ[ℂ] EuclideanSpace ℂ (Fin d)) ∧
    LinearMap.range (toEuclideanLin (S * Sᴴ)) = LinearMap.range (toEuclideanLin S) := by
  refine ⟨pinv_self_mul_conjTranspose S, ⟨self_mul_conjTranspose_mul_pinv S,
    pinv_self_mul_conjTranspose_mul S, mul_pinv_eq_pinv_conjTranspose_mul S⟩,
    pinv_mul_eq_conjTranspose_mul_pinv_conjTranspose S, mul_pinv_eq_starProjection S, ?_⟩
  have hS : S = S * Sᴴ * S.pinvᴴ := by
    rw [Matrix.mul_assoc, ← pinv_mul_eq_conjTranspose_mul_pinv_conjTranspose S,
      ← Matrix.mul_assoc, S.mul_pinv_mul_self]
  refine le_antisymm ?_ ?_
  · rw [Matrix.toEuclideanLin_mul]
    exact LinearMap.range_comp_le_range _ _
  · conv_lhs => rw [hS]
    rw [Matrix.toEuclideanLin_mul (S * Sᴴ)]
    exact LinearMap.range_comp_le_range _ _

/-- **(3.2) and (3.3d)** of [liu2025obtaining]. Let $S \in \mathbb{C}^{d \times m}$ have a
factorization
$$S = P \Sigma K^*, \tag{3.2}$$
where $P \in \mathbb{C}^{d \times r}$ and $K \in \mathbb{C}^{m \times r}$ have orthonormal columns
($P^* P = K^* K = I_r$) and $\Sigma = \operatorname{diag}(\sigma_1, \dots, \sigma_r)$ is real
with $\sigma_i \ne 0$. Then $M = S S^*$ satisfies
$$M = P \Sigma^2 P^*, \qquad M^\dagger = P \Sigma^{-2} P^*, \qquad S^\dagger = K \Sigma^{-1} P^*,
\tag{3.3d}$$
and $S S^\dagger = P P^*$, $S^\dagger S = K K^*$.

**Reading.** The source takes (3.2) to be an economy SVD; the statement holds for every such
factorization, with no sign or ordering condition on the $\sigma_i$.

$\Sigma$ is `Matrix.diagonal (fun i ↦ (σ i : ℂ))`. The formula for $S^\dagger$ follows from
`Matrix.pinv_unique`, and the formula for $M^\dagger$ from `Matrix.pinv_self_mul_conjTranspose`. -/
theorem fact_3_0_1_d {d m r : ℕ} {S : Matrix (Fin d) (Fin m) ℂ} {P : Matrix (Fin d) (Fin r) ℂ}
    {K : Matrix (Fin m) (Fin r) ℂ} {σ : Fin r → ℝ} (hP : Pᴴ * P = 1) (hK : Kᴴ * K = 1)
    (hσ : ∀ i, σ i ≠ 0) (hS : S = P * diagonal (fun i => (σ i : ℂ)) * Kᴴ) :
    S * Sᴴ = P * diagonal (fun i => (σ i : ℂ) ^ 2) * Pᴴ ∧
    (S * Sᴴ).pinv = P * diagonal (fun i => ((σ i : ℂ) ^ 2)⁻¹) * Pᴴ ∧
    S.pinv = K * diagonal (fun i => (σ i : ℂ)⁻¹) * Pᴴ ∧
    S * S.pinv = P * Pᴴ ∧ S.pinv * S = K * Kᴴ := by
  set D : Matrix (Fin r) (Fin r) ℂ := diagonal (fun i => (σ i : ℂ)) with hD
  set Di : Matrix (Fin r) (Fin r) ℂ := diagonal (fun i => (σ i : ℂ)⁻¹) with hDi
  have hσ' : ∀ i, (σ i : ℂ) ≠ 0 := fun i => by exact_mod_cast hσ i
  have hDDi : D * Di = 1 := by
    rw [hD, hDi, diagonal_mul_diagonal, ← diagonal_one]
    congr 1; funext i; exact mul_inv_cancel₀ (hσ' i)
  have hDiD : Di * D = 1 := by
    rw [hD, hDi, diagonal_mul_diagonal, ← diagonal_one]
    congr 1; funext i; exact inv_mul_cancel₀ (hσ' i)
  have hDH : Dᴴ = D := by rw [hD, diagonal_conjTranspose]; congr 1; funext i; simp
  have hDiH : Diᴴ = Di := by rw [hDi, diagonal_conjTranspose]; congr 1; funext i; simp
  have hK' : ∀ X : Matrix (Fin r) (Fin d) ℂ, Kᴴ * (K * X) = X := fun X => by
    rw [← Matrix.mul_assoc, hK, Matrix.one_mul]
  have hP'' : ∀ X : Matrix (Fin r) (Fin m) ℂ, Pᴴ * (P * X) = X := fun X => by
    rw [← Matrix.mul_assoc, hP, Matrix.one_mul]
  have hDDi' : ∀ X : Matrix (Fin r) (Fin d) ℂ, D * (Di * X) = X := fun X => by
    rw [← Matrix.mul_assoc, hDDi, Matrix.one_mul]
  have hDiD' : ∀ X : Matrix (Fin r) (Fin m) ℂ, Di * (D * X) = X := fun X => by
    rw [← Matrix.mul_assoc, hDiD, Matrix.one_mul]
  have hSB : S * (K * Di * Pᴴ) = P * Pᴴ := by
    simp only [hS, Matrix.mul_assoc, hK', hDDi']
  have hBS : K * Di * Pᴴ * S = K * Kᴴ := by
    simp only [hS, Matrix.mul_assoc, hP'', hDiD']
  have hpinv : S.pinv = K * Di * Pᴴ := by
    symm
    refine S.pinv_unique ?_ ?_ ?_ ?_
    · rw [hSB, hS]; simp only [Matrix.mul_assoc, hP'']
    · rw [hBS]; simp only [Matrix.mul_assoc, hK']
    · rw [hSB, IsHermitian, conjTranspose_mul, conjTranspose_conjTranspose]
    · rw [hBS, IsHermitian, conjTranspose_mul, conjTranspose_conjTranspose]
  have hD2 : D * D = diagonal (fun i => (σ i : ℂ) ^ 2) := by
    rw [hD, diagonal_mul_diagonal]; congr 1; funext i; ring
  have hDi2 : Di * Di = diagonal (fun i => ((σ i : ℂ) ^ 2)⁻¹) := by
    rw [hDi, diagonal_mul_diagonal]; congr 1; funext i; ring
  refine ⟨?_, ?_, hpinv, by rw [hpinv]; exact hSB, by rw [hpinv]; exact hBS⟩
  · rw [hS, ← hD2]
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, hDH, Matrix.mul_assoc, hK']
  · rw [pinv_self_mul_conjTranspose, hpinv, ← hDi2]
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, hDiH, Matrix.mul_assoc, hK']

end LiuMilzarekRoosta
