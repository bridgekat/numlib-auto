/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Matrix.OperatorNorm
import Numlib.LinearAlgebra.Matrix.Decomposition.SVD
import NumlibSurface.Texts.Ye.Chapter07.Section02.WeightedMinima

/-!
# Ye, Section 7.2: Uniform affine predictor direction bounds

The weighted minima of Lemma 7.4 admit comparison points obtained from the
Moore–Penrose pseudoinverses of fixed column-block matrices. Uniform primal
and slack support bounds control the ratios of their positive weights
[ye1997interior].

## Main results

* Theorem 7.5, `Ye.theorem_7_5`. Both remaining direction blocks are bounded by
  a constant times the current mean complementarity.
-/

open Matrix Set
open scoped BigOperators Matrix Matrix.Norms.L2Operator

namespace Ye

private theorem lpWeightedSquaredNorm_controls_norm {ι : Type*} [Fintype ι]
    {w u v : ι → ℝ} {l h : ℝ} (hl : 0 < l) (hh : 0 ≤ h)
    (hw : ∀ i, l ≤ w i ∧ w i ≤ h)
    (hmin : lpWeightedSquaredNorm w u ≤ lpWeightedSquaredNorm w v) :
    ‖(WithLp.toLp 2 u : EuclideanSpace ℝ ι)‖ ≤
      Real.sqrt (h / l) * ‖(WithLp.toLp 2 v : EuclideanSpace ℝ ι)‖ := by
  let U := ‖(WithLp.toLp 2 u : EuclideanSpace ℝ ι)‖
  let V := ‖(WithLp.toLp 2 v : EuclideanSpace ℝ ι)‖
  have hlo : l * U ^ 2 ≤ ∑ i, w i * u i ^ 2 := by
    simp only [U, PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hw i).1 (sq_nonneg _)
  have hhi : (∑ i, w i * v i ^ 2) ≤ h * V ^ 2 := by
    simp only [V, PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hw i).2 (sq_nonneg _)
  have hbound : l * U ^ 2 ≤ h * V ^ 2 := by
    unfold lpWeightedSquaredNorm at hmin
    linarith only [hmin, hlo, hhi]
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
  rw [mul_pow, Real.sq_sqrt (div_nonneg hh hl.le), div_mul_eq_mul_div]
  exact (le_div_iff₀ hl).2 (by linarith only [hbound])

private theorem lp_predictor_weight_bounds {a b μ η ξ B : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hξ : 0 < ξ) (hB : 0 < B) (hlo : ξ ≤ a) (hhi : a ≤ B)
    (hp : (1 - η) * μ ≤ a * b ∧ a * b ≤ (1 + η) * μ) :
    μ * ((1 - η) / B ^ 2) ≤ b / a ∧ b / a ≤ μ * ((1 + η) / ξ ^ 2) := by
  constructor
  · rw [← mul_div_assoc]
    apply (div_le_div_iff₀ (sq_pos_of_pos hB) ha).2
    have h := mul_le_mul_of_nonneg_right hp.1 ha.le
    have hsq := pow_le_pow_left₀ ha.le hhi 2
    have h' := mul_le_mul_of_nonneg_left hsq hb.le
    nlinarith only [h, h']
  · rw [← mul_div_assoc]
    apply (div_le_div_iff₀ ha (sq_pos_of_pos hξ)).2
    have h := mul_le_mul_of_nonneg_right hp.2 ha.le
    have hsq := pow_le_pow_left₀ hξ.le hlo 2
    have h' := mul_le_mul_of_nonneg_left hsq hb.le
    nlinarith only [h, h']

private theorem lpMatrix_mulVec_norm_le {i j : Type*} [Fintype i] [Fintype j]
    [DecidableEq j] (A : Matrix i j ℝ) (v : j → ℝ) :
    ‖(WithLp.toLp 2 (A *ᵥ v) : EuclideanSpace ℝ i)‖ ≤
      ‖A‖ * ‖(WithLp.toLp 2 v : EuclideanSpace ℝ j)‖ := by
  classical
  simpa only [Matrix.toEuclideanLin_apply, WithLp.ofLp_toLp] using
    Matrix.norm_toEuclideanLin_apply_le A (WithLp.toLp 2 v)

private theorem matrix_mulVec_pinv_eq_of_exists {i j : Type*} [Fintype i] [Fintype j]
    [DecidableEq j] (A : Matrix i j ℝ) {b : i → ℝ}
    (h : ∃ u, A *ᵥ u = b) : A *ᵥ (A.pinv *ᵥ b) = b := by
  classical
  obtain ⟨u, rfl⟩ := h
  rw [mulVec_mulVec, mulVec_mulVec, Matrix.mul_pinv_mul_self]

variable {m n : Type*} [Fintype m] [Fintype n] [Nonempty n] [DecidableEq n]

/-- **Theorem 7.5** of [ye1997interior]. With uniform lower and upper coordinate
bounds on the complementary supports, the two weighted least-squares direction
blocks have norms at most a fixed data-dependent constant times the current mean. -/
theorem theorem_7_5 (P : LinearProgram m n) (I : Finset n)
    {xStar : n → ℝ} {ysStar : (m → ℝ) × (n → ℝ)}
    (hxStar : xStar ∈ P.primalFeasible) (hyStar : ysStar ∈ P.dualFeasible)
    (hP : ∀ i ∈ I, ysStar.2 i = 0) (hZ : ∀ i ∈ Iᶜ, xStar i = 0)
    {η ξ B : ℝ} (hη₀ : 0 ≤ η) (hη₁ : η < 1) (hξ : 0 < ξ) (hB : 0 < B) :
    ∃ C ≥ 0, ∀ (q : PrimalDualPotentialState P), q ∈ centralNeighborhoodTwo P η →
      (∀ i ∈ I, ξ ≤ q.x i ∧ q.x i ≤ B) →
      (∀ i ∈ Iᶜ, ξ ≤ q.ys.2 i ∧ q.ys.2 i ≤ B) →
      ∀ (d : PrimalDualAnalyticNewtonDirections m n),
        IsSymmetricNewtonDirection P.A q.x q.ys.2 0 d →
        let μ := pathFollowingMean q.x q.ys.2
        ‖(WithLp.toLp 2 (fun i : ↥I ↦ d.primal i) : EuclideanSpace ℝ I)‖ ≤ C * μ ∧
          ‖(WithLp.toLp 2 (fun i : ↥(Iᶜ) ↦ d.slack i) :
            EuclideanSpace ℝ ↥(Iᶜ))‖ ≤ C * μ := by
  classical
  let AP := lpColumnBlock P.A I
  let AZ := lpColumnBlock P.A (Iᶜ)
  let KP := ‖AP.pinv * AZ‖
  let KZ := ‖AZᵀ * (APᵀ).pinv‖
  let H := KP + KZ
  let l := (1 - η) / B ^ 2
  let h := (1 + η) / ξ ^ 2
  let a := Real.sqrt (h / l)
  let L := (Fintype.card n : ℝ) * (1 + η) / ξ ^ 2
  let k := Real.sqrt L
  let C := a * H * k
  have hl : 0 < l := div_pos (sub_pos.mpr hη₁) (sq_pos_of_pos hB)
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have hk : 0 ≤ k := Real.sqrt_nonneg _
  have hKP : 0 ≤ KP := norm_nonneg _
  have hKZ : 0 ≤ KZ := norm_nonneg _
  refine ⟨C, mul_nonneg (mul_nonneg ha (add_nonneg hKP hKZ)) hk, ?_⟩
  intro q hq hxI hsJ d hd μ
  let dxP : I → ℝ := fun j ↦ d.primal j
  let dxZ : ↥(Iᶜ) → ℝ := fun j ↦ d.primal j
  let dsP : I → ℝ := fun j ↦ d.slack j
  let dsZ : ↥(Iᶜ) → ℝ := fun j ↦ d.slack j
  have hx := (P.mem_primalInterior.mp q.primalInterior).2
  have hs := (P.mem_dualInterior.mp q.dualInterior).2
  have hμ : 0 < μ := q.pathFollowingMean_pos
  have hprod := centralNeighborhoodTwo_product_bounds hq
  have hdir : ∀ i, q.x i * d.slack i + q.ys.2 i * d.primal i = -(q.x i * q.ys.2 i) := by
    intro i
    simpa only [add_comm, zero_sub] using hd.complementarity i
  have ⟨hDX₂, hDS₂⟩ := lemma_7_3 I hx hs hη₀ hξ (fun i ↦ (hprod i).2)
    (fun i hi ↦ (hxI i hi).1) (fun i hi ↦ (hsJ i hi).1) hdir
    (le_of_eq hd.dotProduct_eq_zero.symm)
  have hbnd (w : ℝ) (hw : 0 ≤ w) (hsq : w ^ 2 ≤ L * μ ^ 2) : w ≤ k * μ := by
    apply (sq_le_sq₀ hw (mul_nonneg hk hμ.le)).mp
    rw [mul_pow, Real.sq_sqrt hL]
    exact hsq
  have hDX : ‖WithLp.toLp 2 dxZ‖ ≤ k * μ := hbnd _ (norm_nonneg _) hDX₂
  have hDS : ‖WithLp.toLp 2 dsP‖ ≤ k * μ := hbnd _ (norm_nonneg _) hDS₂
  obtain ⟨⟨hPX, hPmin⟩, hZeq, hZY, hZmin⟩ := lemma_7_4 q hd I hxStar hyStar hP hZ
  let u := AP.pinv *ᵥ (-(AZ *ᵥ dxZ))
  let y := (APᵀ).pinv *ᵥ (-dsP)
  have hu : AP *ᵥ u = -(AZ *ᵥ dxZ) := matrix_mulVec_pinv_eq_of_exists AP ⟨dxP, hPX⟩
  have hy : APᵀ *ᵥ y = -dsP := matrix_mulVec_pinv_eq_of_exists APᵀ ⟨d.multiplier, hZY⟩
  let wP : I → ℝ := fun i ↦ q.ys.2 i / q.x i
  let wZ : ↥(Iᶜ) → ℝ := fun i ↦ q.x i / q.ys.2 i
  have hwP (i : I) : μ * l ≤ wP i ∧ wP i ≤ μ * h :=
    lp_predictor_weight_bounds (hx i) (hs i) hξ hB
      (hxI i i.property).1 (hxI i i.property).2 (hprod i)
  have hwZ (i : ↥(Iᶜ)) : μ * l ≤ wZ i ∧ wZ i ≤ μ * h :=
    lp_predictor_weight_bounds (hs i) (hx i) hξ hB (hsJ i i.property).1 (hsJ i i.property).2
      (by simpa only [mul_comm] using hprod i)
  have hh : 0 ≤ μ * h := by dsimp only [h]; positivity
  have hPnorm := lpWeightedSquaredNorm_controls_norm (mul_pos hμ hl) hh hwP
    ((isMinOn_iff.mp hPmin) u hu)
  have hZnorm := lpWeightedSquaredNorm_controls_norm (mul_pos hμ hl) hh hwZ
    ((isMinOn_iff.mp hZmin) y hy)
  rw [mul_div_mul_left _ _ hμ.ne'] at hPnorm hZnorm
  have hpu : ‖WithLp.toLp 2 u‖ ≤ KP * ‖WithLp.toLp 2 dxZ‖ := by
    change ‖WithLp.toLp 2 (AP.pinv *ᵥ -(AZ *ᵥ dxZ))‖ ≤ _
    rw [mulVec_neg, mulVec_mulVec, WithLp.toLp_neg, norm_neg]
    exact lpMatrix_mulVec_norm_le _ _
  have hzy : ‖WithLp.toLp 2 (AZᵀ *ᵥ y)‖ ≤ KZ * ‖WithLp.toLp 2 dsP‖ := by
    change ‖WithLp.toLp 2 (AZᵀ *ᵥ ((APᵀ).pinv *ᵥ -dsP))‖ ≤ _
    rw [mulVec_mulVec, mulVec_neg, WithLp.toLp_neg, norm_neg]
    exact lpMatrix_mulVec_norm_le _ _
  have hfinish {v v' K : ℝ} (hKH : K ≤ H)
      (hv : v ≤ a * v') (hv' : v' ≤ K * (k * μ)) : v ≤ C * μ := by
    calc
      v ≤ a * v' := hv
      _ ≤ a * (K * (k * μ)) := mul_le_mul_of_nonneg_left hv' ha
      _ ≤ a * (H * (k * μ)) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hKH (mul_nonneg hk hμ.le)) ha
      _ = C * μ := by dsimp only [C]; ring
  have heZ : ‖WithLp.toLp 2 dsZ‖ = ‖WithLp.toLp 2 (AZᵀ *ᵥ d.multiplier)‖ := by
    change dsZ = _ at hZeq
    rw [hZeq, WithLp.toLp_neg, norm_neg]
  exact ⟨hfinish (le_add_of_nonneg_right hKZ) hPnorm
      (hpu.trans (mul_le_mul_of_nonneg_left hDX hKP)),
    heZ.trans_le (hfinish (le_add_of_nonneg_left hKP) hZnorm
      (hzy.trans (mul_le_mul_of_nonneg_left hDS hKZ)))⟩

end Ye
