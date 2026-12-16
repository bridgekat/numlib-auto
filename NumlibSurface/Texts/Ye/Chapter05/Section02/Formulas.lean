/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter05.Section02.Termination

/-!
# Ye, Section 5.2.2: Closed formulas for the optimal-face projection

Section 5.2.2 of [ye1997interior] gives the solutions of (PP) and (DP) as
$d_x^* = X_PA_P^T(A_PX_P^2A_P^T)^{-1}A_Zx_Z$ and $d_s^* = S_Z^{-1}A_Z^T(A_PA_P^T)^{-1}A_Ps_P$. This
module proves these formulas when $A_P$ has full row rank, and the minimum-norm form in general. It
also splits the logarithm in the iteration count of Theorem 5.4 into the condition term
$\log(R\zeta/\xi^2)$ and a dimension term, and substitutes the binary bounds.

## Main results

* §5.2.2, `Ye.IsLPOptimalFaceProjection.primal_eq_fullRowRank`: the formula for $d_x^*$.
* §5.2.2, `Ye.IsLPOptimalFaceProjection.slack_eq_fullRowRank`: the formula for $d_s^*$.
* Theorem 5.4, `Ye.lpProjectionTolerance_predictor_log`: the logarithm of the count splits into the
  condition term, $\frac32\log n$ and a constant.
* Theorem 5.4, `Ye.theorem_5_4_predictorCorrector_of_pow_bounds`: the iteration bound in terms of
  $n$ and $L$ under binary bounds on $R$, $\zeta$ and $\xi$.
-/

open Matrix
open scoped Matrix

namespace Ye

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- **§5.2.2** of [ye1997interior]. The PP displacement is the minimum-norm
solution of the scaled primal block equation. -/
theorem IsLPOptimalFaceProjection.primal_eq_pinv {P : LinearProgram m n}
    {q : PrimalDualPotentialState P} {I : Finset n} {d : LPOptimalFaceDisplacement (m := m) I}
    (h : IsLPOptimalFaceProjection q I d) :
    let B := lpColumnBlock P.A I
    let C := lpColumnBlock P.A Iᶜ
    let X := diagonal (fun j : I ↦ q.x j)
    d.primal = (B * X).pinv *ᵥ (C *ᵥ (fun j : ↥(Iᶜ) ↦ q.x j)) := by
  classical
  intro B C X
  let Q := B * X
  let v : EuclideanSpace ℝ m := WithLp.toLp 2 (C *ᵥ (fun j : ↥(Iᶜ) ↦ q.x j))
  let u : EuclideanSpace ℝ I := WithLp.toLp 2 d.primal
  have hp : IsLSESolution (1 : Matrix I I ℝ) 0 Q v u := h.1
  have hres : ‖toEuclideanLin Q u - v‖ = 0 := by rw [hp.feasible, sub_self, norm_zero]
  have hmin : IsMinNormLeastSquaresSolution Q v u := by
    refine ⟨fun y ↦ by rw [hres]; exact norm_nonneg _, fun y hy ↦ ?_⟩
    have hzero := hy u
    rw [hres, norm_le_zero_iff, sub_eq_zero] at hzero
    simpa only [toEuclideanLin_one_apply, sub_zero] using hp.le y hzero
  exact congrArg WithLp.ofLp hmin.eq_pinv

/-- **§5.2.2** of [ye1997interior]. When the primal block has independent rows,
the PP displacement has the stated Gram inverse formula. -/
theorem IsLPOptimalFaceProjection.primal_eq_fullRowRank [DecidableEq m] {P : LinearProgram m n}
    {q : PrimalDualPotentialState P} {I : Finset n} {d : LPOptimalFaceDisplacement (m := m) I}
    (h : IsLPOptimalFaceProjection q I d) (hI : LinearIndependent ℝ (lpColumnBlock P.A I)) :
    let B := lpColumnBlock P.A I
    let C := lpColumnBlock P.A Iᶜ
    let X := diagonal (fun j : I ↦ q.x j)
    d.primal = (X * Bᵀ * (B * (X * X) * Bᵀ)⁻¹) *ᵥ
      (C *ᵥ (fun j : ↥(Iᶜ) ↦ q.x j)) := by
  intro B C X
  let Xi := diagonal (fun j : I ↦ (q.x j)⁻¹)
  have hXXi : X * Xi = 1 := by
    simp only [X, Xi, diagonal_mul_diagonal]
    exact congrArg Matrix.diagonal (funext fun j ↦ mul_inv_cancel₀ (q.primalInterior.2 j).ne')
  have hXinj : Function.Injective X.vecMulLinear := by
    intro u v he
    change u ᵥ* X = v ᵥ* X at he
    simpa only [vecMul_vecMul, hXXi, vecMul_one] using congrArg (fun w ↦ w ᵥ* Xi) he
  have hBX : LinearIndependent ℝ (B * X) := by
    have he : (B * X) = X.vecMulLinear ∘ B := funext (mul_apply_eq_vecMul B X)
    rw [he]
    exact hI.map' X.vecMulLinear (LinearMap.ker_eq_bot.mpr hXinj)
  have hXt : Xᵀ = X := diagonal_transpose _
  rw [h.primal_eq_pinv, pinv_eq_conjTranspose_mul_inv_self_mul_conjTranspose hBX,
    conjTranspose_eq_transpose_of_trivial, transpose_mul, hXt]
  simp only [Matrix.mul_assoc, C]

/-- **§5.2.2** of [ye1997interior]. When the primal block has independent rows,
its transpose determines the dual multiplier displacement uniquely. Applying
the relative slack scaling gives the book's DP formula. -/
theorem IsLPOptimalFaceProjection.slack_eq_fullRowRank [DecidableEq m] {P : LinearProgram m n}
    {q : PrimalDualPotentialState P} {I : Finset n} {d : LPOptimalFaceDisplacement (m := m) I}
    (h : IsLPOptimalFaceProjection q I d) (hI : LinearIndependent ℝ (lpColumnBlock P.A I)) :
    let B := lpColumnBlock P.A I
    let C := lpColumnBlock P.A Iᶜ
    let W := diagonal (fun j : ↥(Iᶜ) ↦ (q.ys.2 j)⁻¹)
    W *ᵥ (Cᵀ *ᵥ d.multiplier) =
      (W * Cᵀ * (B * Bᵀ)⁻¹ * B) *ᵥ (fun j : I ↦ q.ys.2 j) := by
  intro B C W
  let w : I → ℝ := fun j ↦ q.ys.2 j
  have hfeas : Bᵀ *ᵥ d.multiplier = w := by
    let : DecidableEq m := Classical.decEq m
    have hf := congrArg (fun z : EuclideanSpace ℝ I ↦ z.ofLp) h.2.feasible
    exact hf
  have hinj : Function.Injective Bᵀ.mulVec := by
    change Function.Injective (fun y : m → ℝ ↦ Bᵀ *ᵥ y)
    simpa only [mulVec_transpose] using Matrix.vecMul_injective_of_linearIndependent hI
  have hsolve : d.multiplier = Bᵀ.pinv *ᵥ w := by
    apply hinj
    rw [hfeas, ← hfeas, mulVec_mulVec, mulVec_mulVec, mul_pinv_mul_self]
  have hp : Bᵀ.pinv = (B * Bᵀ)⁻¹ * B := by
    rw [pinv_eq_inv_conjTranspose_mul_self_mul_conjTranspose (by simpa only [transpose_transpose]
      using hI : LinearIndependent ℝ (Bᵀ)ᵀ)]
    simp only [conjTranspose_eq_transpose_of_trivial, transpose_transpose]
  rw [hsolve, hp]
  simp only [mulVec_mulVec, Matrix.mul_assoc, w]


/-- **Theorem 5.4** of [ye1997interior]. The logarithm in the exact
predictor–corrector count splits into the condition-based term, a dimension
term whose coefficient is $3/2$, and a constant. -/
theorem lpProjectionTolerance_predictor_log [Nonempty n] {P : LinearProgram m n}
    (q : PrimalDualPotentialState P) (hA : Function.Injective P.Aᵀ.mulVec)
    {x : n → ℝ} {ys : (m → ℝ) × (n → ℝ)} (h : P.strictlyComplementary x ys)
    (I : Finset n) :
    Real.log (q.gap / lpProjectionTolerance P I (3 / (4 * (Fintype.card n : ℝ)))) =
      Real.log (q.gap * projectionConditionBound P.A I / strictComplementaritySize P ^ 2) +
        (3 / 2) * Real.log (Fintype.card n : ℝ) + Real.log (8 / 3) := by
  let N : ℝ := Fintype.card n
  let ξ := strictComplementaritySize P
  let ζ := projectionConditionBound P.A I
  let F := q.gap * ζ / ξ ^ 2
  have hN : 0 < N := by
    change (0 : ℝ) < (Fintype.card n : ℝ)
    exact_mod_cast Fintype.card_pos (α := n)
  have hξ : 0 < ξ := (strictComplementaritySize_spec q hA h).1
  have hζ : 0 < ζ := zero_lt_one.trans_le (one_le_projectionConditionBound P.A I)
  have hF : 0 < F := div_pos (mul_pos q.gap_pos hζ) (sq_pos_of_pos hξ)
  have hr := Real.sqrt_pos.2 hN
  have he : q.gap / lpProjectionTolerance P I (3 / (4 * N)) =
      F * (N * Real.sqrt N) * (8 / 3) := by
    change q.gap / ((3 / (4 * N)) * ξ ^ 2 / (2 * ζ * Real.sqrt N)) = _
    unfold F
    field_simp [hN.ne', hξ.ne', hζ.ne', hr.ne']
    ring
  change Real.log (q.gap / lpProjectionTolerance P I (3 / (4 * N))) =
    Real.log F + (3 / 2) * Real.log N + Real.log (8 / 3)
  rw [he, Real.log_mul (by positivity : F * (N * Real.sqrt N) ≠ 0) (by norm_num),
    Real.log_mul hF.ne' (mul_ne_zero hN.ne' hr.ne'),
    Real.log_mul hN.ne' hr.ne', Real.log_sqrt hN.le]
  ring


/-- **Theorem 5.4** of [ye1997interior], substitution of the binary size
estimates into the condition-based logarithm. The four estimates are separate
hypotheses, including the bound on the starting objective gap. -/
theorem lpProjectionTolerance_predictor_log_le_of_pow_bounds [Nonempty n] {P : LinearProgram m n}
    (q : PrimalDualPotentialState P) (hA : Function.Injective P.Aᵀ.mulVec)
    {x : n → ℝ} {ys : (m → ℝ) × (n → ℝ)} (h : P.strictlyComplementary x ys)
    (I : Finset n) (L : ℕ) (hg : q.gap ≤ (2 : ℝ) ^ L)
    (hζ : projectionConditionBound P.A I ≤ (2 : ℝ) ^ L)
    (hξ : ((2 : ℝ) ^ L)⁻¹ ≤ strictComplementaritySize P)
    (hN : (Fintype.card n : ℝ) ≤ (2 : ℝ) ^ L) :
    Real.log (q.gap / lpProjectionTolerance P I (3 / (4 * (Fintype.card n : ℝ)))) ≤
      (11 / 2) * (L : ℝ) * Real.log 2 + Real.log (8 / 3) := by
  let R : ℝ := 2 ^ L
  have hR : 0 < R := by dsimp only [R]; positivity
  have hξ' : 0 < strictComplementaritySize P := (inv_pos.mpr hR).trans_le hξ
  have hζ' : 0 < projectionConditionBound P.A I :=
    zero_lt_one.trans_le (one_le_projectionConditionBound P.A I)
  have hlogGap := Real.log_le_log q.gap_pos hg
  have hlogCondition := Real.log_le_log hζ' hζ
  have hlogSize := Real.log_le_log (inv_pos.mpr hR) hξ
  have hN' : 0 < (Fintype.card n : ℝ) := by exact_mod_cast Fintype.card_pos (α := n)
  have hlogDim := Real.log_le_log hN' hN
  rw [lpProjectionTolerance_predictor_log q hA h I,
    Real.log_div (mul_pos q.gap_pos hζ').ne' (sq_pos_of_pos hξ').ne',
    Real.log_mul q.gap_pos.ne' hζ'.ne', Real.log_pow]
  rw [Real.log_inv] at hlogSize
  dsimp only [R] at hlogSize
  rw [Real.log_pow] at hlogGap hlogCondition hlogSize hlogDim
  linarith only [hlogGap, hlogCondition, hlogSize, hlogDim]


/-- **Theorem 5.4** of [ye1997interior], the resulting iteration bound given
the binary size estimates. Its bound is explicit in $n$ and $L$. -/
theorem theorem_5_4_predictorCorrector_of_pow_bounds [Nonempty n] [DecidableEq m]
    (P : LinearProgram m n) (hA : LinearIndependent ℝ P.A) (q₀ : PrimalDualPotentialState P)
    (hq₀ : q₀ ∈ centralNeighborhoodTwo P (1 / 4))
    {x : n → ℝ} {ys : (m → ℝ) × (n → ℝ)} (h : P.strictlyComplementary x ys)
    (I : Finset n) (hI : (↑I : Set n) = {j | 0 < x j}) (L : ℕ) (hg : q₀.gap ≤ (2 : ℝ) ^ L)
    (hζ : projectionConditionBound P.A I ≤ (2 : ℝ) ^ L)
    (hξ : ((2 : ℝ) ^ L)⁻¹ ≤ strictComplementaritySize P)
    (hN : (Fintype.card n : ℝ) ≤ (2 : ℝ) ^ L) :
    let ε := lpProjectionTolerance P I (3 / (4 * (Fintype.card n : ℝ)))
    ∃ hε : 0 < ε,
      ∃ k ≤ ⌈2 * Real.sqrt (Fintype.card n : ℝ) *
        ((11 / 2) * (L : ℝ) * Real.log 2 + Real.log (8 / 3))⌉₊,
        ∃ p, lpTryExactTermination (predictorCorrectorRun P hA hε q₀ hq₀ k) = some p ∧
          P.strictlyComplementary p.1 p.2 ∧ (↑I : Set n) = {j | 0 < p.1 j} := by
  have hinj : Function.Injective P.Aᵀ.mulVec := by
    change Function.Injective (fun y : m → ℝ ↦ P.Aᵀ *ᵥ y)
    simpa only [mulVec_transpose] using Matrix.vecMul_injective_of_linearIndependent hA
  have hlog := lpProjectionTolerance_predictor_log_le_of_pow_bounds q₀ hinj h I L hg hζ hξ hN
  obtain ⟨hε, k, hk, p, hp⟩ := theorem_5_4_predictorCorrector P hA q₀ hq₀ h I hI
  exact ⟨hε, k, hk.trans (Nat.ceil_le_ceil (mul_le_mul_of_nonneg_left hlog (by positivity))),
    p, hp⟩

end Ye
