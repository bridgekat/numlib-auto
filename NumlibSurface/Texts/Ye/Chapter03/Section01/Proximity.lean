/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.Order.Star.Real
import Numlib.LinearAlgebra.Matrix.LeastSquares
import Numlib.LinearAlgebra.Matrix.NonsingularInverse
import NumlibSurface.Texts.Ye.Chapter03.Section02.Newton
import NumlibSurface.Texts.Ye.Chapter03.Section01.RelativeErrors

/-!
# Ye, Section 3.1: Comparing primal and dual proximity

Each weighted least-squares fit gives a one-sided proximity no larger than
the residual norm of any feasible pair. Normalizing the primal objective to
the number of inequalities gives a proximity bound and controls the analytic
potential excess over the center.
This is §3.1 of [ye1997interior].

## Main results

* `Ye.theorem_3_2_i` compares the two fitted residuals with the paired residual.
* `Ye.theorem_3_2_ii` normalizes the primal vector and controls its residual.
* `Ye.theorem_3_2_iii` bounds the normalized primal and dual potential gaps.

## Deviations from the source

* **Theorem 3.2(i)** (reading). The rows of $A$ are assumed linearly independent, for the inverses
  of the weighted Gram matrices. See `Ye.theorem_3_2_i`.
-/

open Matrix Set
open scoped BigOperators Matrix

namespace Ye

section LeastSquares

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- **Equation (3.6)** of [ye1997interior]. At a positive primal point, the
multiplier produces the least-squares fitted slack. -/
noncomputable def primalCenterDualFit (A : Matrix m n ℝ) (c x : n → ℝ) : m → ℝ :=
  let X₂ : Matrix n n ℝ := diagonal (fun i => x i ^ 2)
  (A * X₂ * Aᵀ)⁻¹ *ᵥ ((A * X₂) *ᵥ c)

/-- The fitted primal-side slack is in the affine slack space. -/
theorem primalSlackProjection_eq_polytopeSlack (A : Matrix m n ℝ) (c x : n → ℝ) :
    primalSlackProjection A c x = polytopeSlack A c (primalCenterDualFit A c x) := rfl

/-- The primal-side fitted slack gives the smallest paired proximity over
all slacks satisfying the dual affine equations. -/
theorem primalCenterProximity_le_primalDualCenterProximity (A : Matrix m n ℝ)
    (hA : LinearIndependent ℝ A) {c x : n → ℝ} (hx : x ∈ primalAnalyticCone A)
    (y : m → ℝ) :
    primalCenterProximity A c x ≤ primalDualCenterProximity x (polytopeSlack A c y) := by
  let X := diagonal x
  let X₂ : Matrix n n ℝ := diagonal (fun i => x i ^ 2)
  let B := X * Aᵀ
  let G := A * X₂ * Aᵀ
  let e : n → ℝ := fun _ => 1
  let d := X *ᵥ c - e
  let ybar := primalCenterDualFit A c x
  have hX : X * X = X₂ := by simp [X, X₂, diagonal_mul_diagonal, pow_two]
  have hB : Bᴴ = A * X := by simp [B, X, conjTranspose_eq_transpose_of_trivial, transpose_mul]
  have hGram : Bᴴ * B = G := by
    rw [hB]
    change (A * X) * (X * Aᵀ) = A * X₂ * Aᵀ
    rw [← Matrix.mul_assoc, Matrix.mul_assoc A X X, hX]
  have hiA : Function.Injective (fun u : m → ℝ => Aᵀ *ᵥ u) :=
    Matrix.mulVec_injective_iff.mpr hA
  have hiB : Function.Injective B.mulVec := by
    intro v w hvw
    apply hiA
    change (X * Aᵀ) *ᵥ v = (X * Aᵀ) *ᵥ w at hvw
    simp only [← mulVec_mulVec, X] at hvw
    ext i
    have hi := congrFun hvw i
    simp only [mulVec_diagonal] at hi
    exact mul_left_cancel₀ (hx.2 i).ne' hi
  have hG : IsUnit G := hGram ▸ (Matrix.PosDef.conjTranspose_mul_self B hiB).isUnit
  have hXe : X *ᵥ e = x := by
    ext i
    simp [X, e, mulVec_diagonal]
  have hd : Bᴴ *ᵥ d = (A * X₂) *ᵥ c := by
    rw [hB]
    change (A * X) *ᵥ (X *ᵥ c - e) = _
    rw [← mulVec_mulVec, mulVec_sub, mulVec_mulVec, hX, hXe, mulVec_sub, hx.1,
      sub_zero, mulVec_mulVec]
  have hy : G *ᵥ ybar = (A * X₂) *ᵥ c := by
    change G *ᵥ (G⁻¹ *ᵥ ((A * X₂) *ᵥ c)) = _
    rw [mulVec_nonsing_inv_mulVec hG]
  have hLS : Matrix.IsLeastSquaresSolution B (WithLp.toLp 2 d) (WithLp.toLp 2 ybar) := by
    rw [Matrix.isLeastSquaresSolution_iff_normalEquations, toEuclideanLin_toLp,
      toEuclideanLin_toLp, hGram, hd, hy]
  have hres (u : m → ℝ) :
      B *ᵥ u - d = -(fun i => x i * polytopeSlack A c u i - 1) := by
    ext i
    simp only [B, d, X, e, polytopeSlack, ← mulVec_mulVec, mulVec_diagonal,
      Pi.sub_apply, Pi.neg_apply]
    ring
  have h := hLS (WithLp.toLp 2 y)
  simp only [toEuclideanLin_toLp, ← WithLp.toLp_sub, hres, WithLp.toLp_neg, norm_neg] at h
  simpa only [ybar, primalCenterProximity, primalSlackProjection_eq_polytopeSlack,
    primalDualCenterProximity] using h

/-- A primal proximity below one gives a fitted multiplier with strictly positive slacks. -/
theorem primalCenterDualFit_mem_strictAnalyticPolytope (A : Matrix m n ℝ) {c x : n → ℝ}
    (hx : ∀ i, 0 < x i) (hη : primalCenterProximity A c x < 1) :
    primalCenterDualFit A c x ∈ strictAnalyticPolytope A c := by
  intro i
  let s := primalSlackProjection A c x
  let r : n → ℝ := fun j => x j * s j - 1
  have hi : |r i| < 1 := (PiLp.norm_apply_le (WithLp.toLp 2 r) i).trans_lt hη
  have hp : 0 < x i * s i := by
    have hh := (abs_lt.mp hi).1
    dsimp only [r] at hh
    linarith only [hh]
  have hs : 0 < s i := pos_of_mul_pos_right hp (hx i).le
  simpa only [s, primalSlackProjection_eq_polytopeSlack] using hs

/-- **Theorem 3.2(i)** of [ye1997interior]. The two least-squares proximities
are bounded by the paired proximity. When either fitted residual has norm
below one, its complementary fitted vector is strictly feasible and attains
that one-sided proximity.

**Reading.** The source writes the two fits with the ordinary inverses of $AX^2A^T$ and
$AS^{-2}A^T$. The statement assumes that the rows of $A$ are linearly independent, which makes
both matrices nonsingular at positive vectors. -/
theorem theorem_3_2_i (A : Matrix m n ℝ) (hA : LinearIndependent ℝ A)
    {c x : n → ℝ} {y : m → ℝ} (hx : x ∈ primalAnalyticCone A)
    (hy : y ∈ strictAnalyticPolytope A c) :
    let s := polytopeSlack A c y
    (dualCenterProximity A s ≤ primalDualCenterProximity x s) ∧
    (primalCenterProximity A c x ≤ primalDualCenterProximity x s) ∧
    (dualCenterProximity A s < 1 →
      ∃ u ∈ primalAnalyticCone A, primalDualCenterProximity u s = dualCenterProximity A s) ∧
    (primalCenterProximity A c x < 1 →
      ∃ w ∈ strictAnalyticPolytope A c,
        primalDualCenterProximity x (polytopeSlack A c w) = primalCenterProximity A c x) := by
  let s := polytopeSlack A c y
  have hs : ∀ i, 0 < s i := hy
  refine ⟨dualCenterProximity_le_primalDualCenterProximity A hA hs hx.1,
    primalCenterProximity_le_primalDualCenterProximity A hA hx y, ?_, ?_⟩
  · intro h
    exact ⟨dualCenterPrimalFit A s, ⟨dualCenterPrimalFit_mulVec_eq_zero A hA hs,
      dualCenterPrimalFit_pos A hs h⟩, rfl⟩
  · intro h
    refine ⟨primalCenterDualFit A c x, primalCenterDualFit_mem_strictAnalyticPolytope A hx.2 h, ?_⟩
    rw [primalCenterProximity, primalSlackProjection_eq_polytopeSlack]

end LeastSquares

variable {m n : Type*} [Fintype m] [Fintype n]

/-- **Theorem 3.2(ii)** of [ye1997interior]. A paired proximity below one
allows normalization of the primal vector to objective value $n$ with
proximity at most the stated mean-normalization bound. -/
theorem theorem_3_2_ii [Nonempty n] {A : Matrix m n ℝ} {c x : n → ℝ} {y : m → ℝ}
    (hx : x ∈ primalAnalyticCone A) (hy : y ∈ strictAnalyticPolytope A c)
    (hη : primalDualCenterProximity x (polytopeSlack A c y) < 1) :
    let s := polytopeSlack A c y
    let η := primalDualCenterProximity x s
    let N : ℝ := Fintype.card n
    ∃ xhat : n → ℝ, 0 ≤ xhat ∧ A *ᵥ xhat = 0 ∧
      c ⬝ᵥ xhat = N ∧ s ⬝ᵥ xhat = N ∧
      primalDualCenterProximity xhat s ≤ η / Real.sqrt (1 - η ^ 2 / N) := by
  let s := polytopeSlack A c y
  let N : ℝ := Fintype.card n
  let η := primalDualCenterProximity x s
  let μ := (x ⬝ᵥ s) / N
  let u := μ⁻¹ • x
  let r : n → ℝ := fun i => x i * s i - 1
  let d : n → ℝ := fun i => u i * s i - 1
  let E := primalDualCenterProximity u s
  have hN₁ : 1 ≤ N := by
    change (1 : ℝ) ≤ (Fintype.card n : ℝ)
    exact_mod_cast Fintype.card_pos (α := n)
  have hN : 0 < N := zero_lt_one.trans_le hN₁
  have hg : 0 < x ⬝ᵥ s :=
    Finset.sum_pos (fun i _ => mul_pos (hx.2 i) (hy i)) Finset.univ_nonempty
  have hμ : 0 < μ := div_pos hg hN
  have hu : A *ᵥ u = 0 := by
    change A *ᵥ (μ⁻¹ • x) = 0
    rw [mulVec_smul, hx.1, smul_zero]
  have hs : u ⬝ᵥ s = N := by
    change (μ⁻¹ • x) ⬝ᵥ s = N
    rw [smul_dotProduct, smul_eq_mul]
    change ((x ⬝ᵥ s) / N)⁻¹ * (x ⬝ᵥ s) = N
    field_simp [hg.ne', hN.ne']
  have hc : c ⬝ᵥ u = u ⬝ᵥ s := by
    rw [dotProduct_comm c]
    change u ⬝ᵥ c = u ⬝ᵥ (c - Aᵀ *ᵥ y)
    rw [dotProduct_sub, dotProduct_transpose_mulVec, hu, dotProduct_zero, sub_zero]
  have hsum : (∑ i, d i) = 0 := by
    simp only [d, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one]
    change (u ⬝ᵥ s) - N = 0
    rw [hs, sub_self]
  have hr (i : n) : r i = μ * d i + (μ - 1) := by
    have hui : μ * u i = x i := by
      change μ * (μ⁻¹ * x i) = _
      rw [← mul_assoc, mul_inv_cancel₀ hμ.ne', one_mul]
    dsimp only [r, d]
    rw [mul_sub, mul_one, ← mul_assoc, hui]
    ring
  have hsq (v : n → ℝ) : ‖(WithLp.toLp 2 v : EuclideanSpace ℝ n)‖ ^ 2 = ∑ i, v i ^ 2 := by
    simp only [PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs]
  have hdecomp : η ^ 2 = μ ^ 2 * E ^ 2 + N * (μ - 1) ^ 2 := by
    change ‖(WithLp.toLp 2 r : EuclideanSpace ℝ n)‖ ^ 2 =
      μ ^ 2 * ‖(WithLp.toLp 2 d : EuclideanSpace ℝ n)‖ ^ 2 + N * (μ - 1) ^ 2
    rw [hsq r, hsq d]
    calc
      _ = ∑ i, (μ ^ 2 * d i ^ 2 + (2 * μ * (μ - 1)) * d i + (μ - 1) ^ 2) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hr]
        ring
      _ = _ := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hsum, mul_zero, add_zero,
          Finset.sum_const, Finset.card_univ, nsmul_eq_mul, N]
  have hidentity : (N + E ^ 2) * η ^ 2 - N * E ^ 2 = ((N + E ^ 2) * μ - N) ^ 2 := by
    rw [hdecomp]
    ring
  have hη₀ : 0 ≤ η := norm_nonneg _
  have hη₂ : η ^ 2 < N := by
    exact ((sq_lt_sq₀ hη₀ zero_le_one).mpr hη).trans_le (by simpa using hN₁)
  have hden : 0 < 1 - η ^ 2 / N := sub_pos.mpr ((div_lt_one hN).mpr hη₂)
  have hE₂ : E ^ 2 ≤ (η / Real.sqrt (1 - η ^ 2 / N)) ^ 2 := by
    rw [div_pow, Real.sq_sqrt hden.le]
    apply (le_div_iff₀ hden).mpr
    have he : E ^ 2 * (1 - η ^ 2 / N) = ((N - η ^ 2) * E ^ 2) / N := by
      field_simp [hN.ne']
    rw [he, div_le_iff₀ hN]
    linarith only [hidentity, sq_nonneg ((N + E ^ 2) * μ - N)]
  refine ⟨u, smul_nonneg (inv_nonneg.mpr hμ.le) (fun i => (hx.2 i).le),
    hu, hc.trans hs, (dotProduct_comm _ _).trans hs, ?_⟩
  exact (sq_le_sq₀ (norm_nonneg _) (div_nonneg hη₀ (Real.sqrt_nonneg _))).mp hE₂

/-- On a feasible primal-dual pair the analytic gap potential is the
primal potential minus the dual log-slack potential. -/
theorem analyticPrimalDualPotential_eq_primal_sub_dual {A : Matrix m n ℝ}
    {c x : n → ℝ} {y : m → ℝ} (hx : x ∈ primalAnalyticCone A)
    (hy : y ∈ strictAnalyticPolytope A c) :
    let s := polytopeSlack A c y
    analyticPrimalDualPotential x s = primalAnalyticPotential c x - dualAnalyticPotential s := by
  let s := polytopeSlack A c y
  have hgap : c ⬝ᵥ x = x ⬝ᵥ s := by
    rw [dotProduct_comm c]
    change x ⬝ᵥ c = x ⬝ᵥ (c - Aᵀ *ᵥ y)
    rw [dotProduct_sub, dotProduct_transpose_mulVec, hx.1, dotProduct_zero, sub_zero]
  have hlog (i : n) : Real.log (x i * s i) = Real.log (x i) + Real.log (s i) :=
    Real.log_mul (hx.2 i).ne' (hy i).ne'
  change analyticPrimalDualPotential x s = primalAnalyticPotential c x - dualAnalyticPotential s
  simp only [analyticPrimalDualPotential, primalAnalyticPotential, hgap, dualAnalyticPotential,
    hlog, Finset.sum_add_distrib]
  ring

/-- **Theorem 3.2(iii)** of [ye1997interior]. At a normalized feasible pair
with proximity below one, the squared proximity bounds the primal-dual
potential excess and each of the primal and dual potential gaps. -/
theorem theorem_3_2_iii [Nonempty n] {A : Matrix m n ℝ}
    {c x xa : n → ℝ} {y ya : m → ℝ} (hx : x ∈ primalAnalyticCone A)
    (hy : y ∈ strictAnalyticPolytope A c) (hya : IsDualAnalyticCenter A c ya)
    (hxa : xa ∈ primalAnalyticCone A) (hnorma : c ⬝ᵥ xa = Fintype.card n)
    (hmin : IsMinOn (primalAnalyticPotential c)
      (primalAnalyticCone A ∩ {u | c ⬝ᵥ u = Fintype.card n}) xa)
    (hnorm : c ⬝ᵥ x = Fintype.card n)
    (hη : primalDualCenterProximity x (polytopeSlack A c y) < 1) :
    let s := polytopeSlack A c y
    let sa := polytopeSlack A c ya
    let η := primalDualCenterProximity x s
    let R := η ^ 2 / (2 * (1 - η))
    analyticPrimalDualPotential x s - analyticPrimalDualPotential xa sa ≤ R ∧
      primalAnalyticPotential c x - primalAnalyticPotential c xa ≤ R ∧
      dualAnalyticPotential sa - dualAnalyticPotential s ≤ R := by
  let s := polytopeSlack A c y
  let sa := polytopeSlack A c ya
  let N : ℝ := Fintype.card n
  let η := primalDualCenterProximity x s
  let R := η ^ 2 / (2 * (1 - η))
  let d : n → ℝ := fun i => x i * s i - 1
  have hgap (u : n → ℝ) (hAu : A *ᵥ u = 0) (w : m → ℝ) :
      u ⬝ᵥ polytopeSlack A c w = c ⬝ᵥ u := by
    change u ⬝ᵥ (c - Aᵀ *ᵥ w) = _
    rw [dotProduct_sub, dotProduct_transpose_mulVec, hAu, dotProduct_zero, sub_zero,
      dotProduct_comm]
  have hn : x ⬝ᵥ s = N := (hgap x hx.1 y).trans hnorm
  have hna : xa ⬝ᵥ sa = N := (hgap xa hxa.1 ya).trans hnorma
  have he := normalizedPrimalAnalyticMinimizer_eq_invSlack hya hxa hnorma hmin
  have hcomp (i : n) : xa i * sa i = 1 := by
    rw [congrFun he i]
    exact inv_mul_cancel₀ (hya.positive_slack i).ne'
  have hη₀ : 0 ≤ η := norm_nonneg _
  have hsup : ‖d‖ ≤ η := (pi_norm_le_iff_of_nonneg hη₀).mpr
    (fun i => PiLp.norm_apply_le (WithLp.toLp 2 d) i)
  have hsum : (∑ i, d i) = 0 := by
    simp only [d, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one]
    change (x ⬝ᵥ s) - N = 0
    rw [hn, sub_self]
  have hlog := (lemma_3_1 d (hsup.trans_lt hη)).1
  have hd (i : n) : 1 + d i = x i * s i := by dsimp [d]; ring
  simp_rw [hsum, zero_sub, hd] at hlog
  change -(η ^ 2 / (2 * (1 - ‖d‖))) ≤ ∑ i, Real.log (x i * s i) at hlog
  have hrem : η ^ 2 / (2 * (1 - ‖d‖)) ≤ R :=
    div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos (by norm_num) (sub_pos.mpr hη))
      (by linarith only [hsup])
  have hpaired : analyticPrimalDualPotential x s - analyticPrimalDualPotential xa sa ≤ R := by
    simp only [analyticPrimalDualPotential, dualAnalyticPotential, hn, hna, hcomp, Real.log_one,
      Finset.sum_const_zero, sub_zero]
    linarith only [hlog, hrem]
  have hrel :
      analyticPrimalDualPotential x s - analyticPrimalDualPotential xa sa =
        (primalAnalyticPotential c x - primalAnalyticPotential c xa) +
        (dualAnalyticPotential sa - dualAnalyticPotential s) := by
    rw [analyticPrimalDualPotential_eq_primal_sub_dual hx hy,
      analyticPrimalDualPotential_eq_primal_sub_dual hxa hya.1]
    ring
  have hp : primalAnalyticPotential c xa ≤ primalAnalyticPotential c x :=
    (isMinOn_iff.mp hmin) x ⟨hx, hnorm⟩
  have hb : dualAnalyticPotential s ≤ dualAnalyticPotential sa := hya.potential_le hy
  refine ⟨hpaired, ?_, ?_⟩
  · linarith only [hpaired, hrel, hb]
  · linarith only [hpaired, hrel, hp]

end Ye
