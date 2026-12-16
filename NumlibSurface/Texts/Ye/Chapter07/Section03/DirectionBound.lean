/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Matrix.OperatorNorm
import NumlibSurface.Texts.Ye.Chapter02.Section05
import NumlibSurface.Texts.Ye.Chapter07.Section03.WeightedMinima

/-!
# Ye, Section 7.3.3: Direction bounds for the monotone LCP

Under Assumption 7.1 of [ye1997interior], the coordinates on the strictly complementary
supports stay bounded away from zero on a bounded gap sublevel of a central neighborhood.
Together with Lemmas 7.8–7.11 this bounds both predictor directions linearly in the mean.

## Main results

* `Ye.lcpPathFollowing_bounded_gap_coordinates`: on a bounded gap sublevel all coordinates are
  bounded.
* Theorem 7.12, `Ye.theorem_7_12`: both predictor directions are $O(\mu)$, uniformly on the
  sublevel.
-/

open Matrix Set
open scoped BigOperators Matrix Matrix.Norms.L2Operator

namespace Ye

variable {n : Type*} [Fintype n]

/-- Cross-gap monotonicity with a fixed strictly feasible state bounds all primal
and slack coordinates on a feasible gap sublevel. -/
theorem lcpPathFollowing_bounded_gap_coordinates {M : Matrix n n ℝ} {q : n → ℝ}
    (hM : ∀ w, 0 ≤ w ⬝ᵥ M *ᵥ w) (seed : LCPPathFollowingState M q)
    {G : ℝ} (hG : 0 ≤ G) :
    ∃ B > 0, ∀ a : LCPPathFollowingState M q, a.gap ≤ G →
      (∀ j, a.x j ≤ B) ∧ ∀ j, a.s j ≤ B := by
  let D := G + seed.gap
  have hD : 0 ≤ D := add_nonneg hG (dotProduct_nonneg_of_nonneg seed.feasible.2.1 seed.feasible.2.2)
  let X := ∑ j, D / seed.s j
  let S := ∑ j, D / seed.x j
  let B := 1 + max X S
  have hX : 0 ≤ X := Finset.sum_nonneg fun j _ ↦ div_nonneg hD (seed.slack_pos j).le
  have hB : 0 < B := add_pos_of_pos_of_nonneg zero_lt_one (hX.trans (le_max_left _ _))
  refine ⟨B, hB, fun a ha ↦ ?_⟩
  have hgapSum : a.gap + seed.gap ≤ D := add_le_add ha le_rfl
  have hcross := (lcp_cross_dotProduct_le hM a.feasible seed.feasible).trans hgapSum
  have hcrossx : a.x ⬝ᵥ seed.s ≤ D :=
    (le_add_of_nonneg_right
      (dotProduct_nonneg_of_nonneg seed.feasible.2.1 a.feasible.2.2)).trans hcross
  have hcrosss : a.s ⬝ᵥ seed.x ≤ D := by
    rw [dotProduct_comm]
    exact (le_add_of_nonneg_left
      (dotProduct_nonneg_of_nonneg a.feasible.2.1 seed.feasible.2.2)).trans hcross
  have hx : ‖a.x‖ ≤ X := norm_le_sum_div_of_dotProduct_le hD a.feasible.2.1 seed.slack_pos hcrossx
  have hs : ‖a.s‖ ≤ S := norm_le_sum_div_of_dotProduct_le hD a.feasible.2.2 seed.primal_pos hcrosss
  have hXB : X ≤ B := (le_max_left _ _).trans (le_add_of_nonneg_left zero_le_one)
  have hSB : S ≤ B := (le_max_right _ _).trans (le_add_of_nonneg_left zero_le_one)
  exact ⟨fun j ↦ (le_abs_self _).trans ((norm_le_pi_norm a.x j).trans (hx.trans hXB)),
    fun j ↦ (le_abs_self _).trans ((norm_le_pi_norm a.s j).trans (hs.trans hSB))⟩

private theorem ratio_weights {x s μ η ξ B : ℝ} (hx : 0 < x) (hs : 0 < s)
    (hξ : 0 < ξ) (hB : 0 < B) (hlo : ξ ≤ x) (hhi : x ≤ B)
    (hp : (1 - η) * μ ≤ x * s ∧ x * s ≤ (1 + η) * μ) :
    μ * ((1 - η) / B ^ 2) ≤ s / x ∧ s / x ≤ μ * ((1 + η) / ξ ^ 2) := by
  constructor
  · rw [← mul_div_assoc]
    apply (div_le_div_iff₀ (sq_pos_of_pos hB) hx).mpr
    have h := mul_le_mul_of_nonneg_right hp.1 hx.le
    have hc := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.le hhi 2) hs.le
    nlinarith only [h, hc]
  · rw [← mul_div_assoc]
    apply (div_le_div_iff₀ hx (sq_pos_of_pos hξ)).mpr
    have h := mul_le_mul_of_nonneg_right hp.2 hx.le
    have hc := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hξ.le hlo 2) hs.le
    nlinarith only [h, hc]

private theorem weighted_min_norm_le {i : Type*} [Fintype i] {w u v : i → ℝ}
    {μ l h : ℝ} (hμ : 0 < μ) (hl : 0 < l) (hh : 0 ≤ h)
    (hw : ∀ j, μ * l ≤ w j ∧ w j ≤ μ * h)
    (hmin : lpWeightedSquaredNorm w u ≤ lpWeightedSquaredNorm w v) :
    ‖(WithLp.toLp 2 u : EuclideanSpace ℝ i)‖ ≤
      Real.sqrt (h / l) * ‖(WithLp.toLp 2 v : EuclideanSpace ℝ i)‖ := by
  let U := ‖(WithLp.toLp 2 u : EuclideanSpace ℝ i)‖
  let V := ‖(WithLp.toLp 2 v : EuclideanSpace ℝ i)‖
  have hU : (μ * l) * U ^ 2 ≤ ∑ i, w i * u i ^ 2 := by
    simp only [U, PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hw i).1 (sq_nonneg _)
  have hV : (∑ i, w i * v i ^ 2) ≤ (μ * h) * V ^ 2 := by
    simp only [V, PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hw i).2 (sq_nonneg _)
  have hc : l * U ^ 2 ≤ h * V ^ 2 := by
    apply le_of_mul_le_mul_left _ hμ
    unfold lpWeightedSquaredNorm at hmin
    linarith only [hU, hV, hmin]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (div_nonneg hh hl.le), div_mul_eq_mul_div]
  exact (le_div_iff₀ hl).mpr (by nlinarith only [hc])

private theorem norm_sumElim_le {i j : Type*} [Fintype i] [Fintype j] (u : i → ℝ) (v : j → ℝ) :
    ‖WithLp.toLp 2 (Sum.elim u v)‖ ≤ ‖WithLp.toLp 2 u‖ + ‖WithLp.toLp 2 v‖ := by
  apply le_of_sq_le_sq _ (add_nonneg (norm_nonneg _) (norm_nonneg _))
  rw [EuclideanSpace.norm_toLp_sumElim_sq]
  nlinarith only [mul_nonneg (norm_nonneg (WithLp.toLp 2 u)) (norm_nonneg (WithLp.toLp 2 v))]

variable [DecidableEq n]

private theorem lcp_norm_le_block_sum (I : Finset n) (v : n → ℝ) :
    ‖WithLp.toLp 2 v‖ ≤ ‖WithLp.toLp 2 (fun i : I ↦ v i)‖ +
      ‖WithLp.toLp 2 (fun i : ↥(Iᶜ) ↦ v i)‖ := by
  let e := lcpSupportEquiv I
  have h := PiLp.norm_toLp_comp_le 2 e.symm.injective (v ∘ e)
  rw [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id] at h
  refine h.trans ?_
  have he : v ∘ e = Sum.elim (fun i : I ↦ v i) (fun i : ↥(Iᶜ) ↦ v i) := by
    funext j
    cases j <;> rfl
  rw [he]
  exact norm_sumElim_le _ _

variable [Nonempty n]

omit [DecidableEq n] in
/-- **Theorem 7.12** of [ye1997interior]. For fixed strictly feasible data with
strict complementarity, both predictor directions are $O(\mu)$ uniformly on
a bounded gap sublevel of a fixed neighborhood. The constants may depend on
the complementarity data, the initial gap bound, and the neighborhood. -/
theorem theorem_7_12 {M : Matrix n n ℝ} {q xs ss : n → ℝ}
    (hM : ∀ w, 0 ≤ w ⬝ᵥ M *ᵥ w) (seed : LCPPathFollowingState M q)
    (hstar : IsStrictlyComplementaryLCP M q xs ss) {η G : ℝ}
    (hη : 0 ≤ η) (hη₁ : η < 1) (hG : 0 ≤ G)
    (I : Finset n) (hI : (↑I : Set n) = {i | 0 < xs i}) :
    ∃ K > 0, ∀ a : LCPPathFollowingState M q, a ∈ lcpCentralNeighborhoodTwo η →
      a.gap ≤ G → ∀ d : PrimalDualAnalyticNewtonDirections PEmpty n,
        IsLCPNewtonDirection M a.x a.s 0 d →
        ‖WithLp.toLp 2 d.primal‖ ≤ K * a.mean ∧ ‖WithLp.toLp 2 d.slack‖ ≤ K * a.mean := by
  classical
  obtain ⟨K₀, hK₀, hsmall⟩ := lemma_7_8 hstar hM hη hη₁ I hI
  obtain ⟨ξ, hξ, hlower⟩ := hstar.exists_neighborhood_support_lower_bound hM hη₁
  obtain ⟨B, hB, hupper⟩ := lcpPathFollowing_bounded_gap_coordinates hM seed hG
  let T := lcpSupportBlockMatrix M I
  let A := lcpPredictorBlockMatrix M I
  let F := fromRows T.toBlocks₁₂ T.toBlocks₂₂
  let l := (1 - η) / B ^ 2
  let h := (1 + η) / ξ ^ 2
  let K₁ := Real.sqrt (h / l) * ‖A.pinv‖ * (1 + ‖F‖) * K₀
  let K := K₁ + K₀
  have hl : 0 < l := div_pos (sub_pos.mpr hη₁) (sq_pos_of_pos hB)
  have hh : 0 ≤ h := by dsimp only [h]; positivity
  have hK₁ : 0 ≤ K₁ := by dsimp only [K₁]; positivity
  refine ⟨K, add_pos_of_nonneg_of_pos hK₁ hK₀, fun a ha hgap d hd ↦ ?_⟩
  obtain ⟨hDX, hDS⟩ := hsmall a ha d hd
  obtain ⟨hux, hus⟩ := hupper a hgap
  obtain ⟨hlx, hls⟩ := hlower a ha
  have hP (i : n) (hi : i ∈ I) : 0 < xs i := by
    change i ∈ (↑I : Set n) at hi
    rwa [hI] at hi
  have hZ (i : n) (hi : i ∈ Iᶜ) : ¬ 0 < xs i := by
    intro hp
    apply Finset.mem_compl.mp hi
    change i ∈ (↑I : Set n)
    rw [hI]
    exact hp
  have hPzero (i : n) (hi : i ∈ I) : ss i = 0 :=
    (mul_eq_zero.mp (hstar.1.2 i)).resolve_left (hP i hi).ne'
  have hZzero (i : n) (hi : i ∈ Iᶜ) : xs i = 0 :=
    le_antisymm (le_of_not_gt (hZ i hi)) (hstar.1.1.2.1 i)
  let b := lcpPredictorBlockRhs M I d
  let u := lcpPredictorLargeBlock I d
  let w := lcpPredictorWeights a I
  obtain ⟨hfeas, hmin⟩ := lemma_7_11 a hM hstar.1 I hPzero hZzero hd
  let v := A.pinv *ᵥ b
  have hv : A *ᵥ v = b := by
    have hu : A *ᵥ u = b := hfeas
    change A *ᵥ (A.pinv *ᵥ b) = b
    rw [← hu]
    rw [mulVec_mulVec, mulVec_mulVec, mul_pinv_mul_self]
  have hw (i : ↥I ⊕ ↥(Iᶜ)) : a.mean * l ≤ w i ∧ w i ≤ a.mean * h := by
    cases i with
    | inl j =>
      exact ratio_weights (a.primal_pos j) (a.slack_pos j) hξ hB
        (hlx j (hP j j.2)) (hux j) (lcpCentralNeighborhoodTwo_product_bounds ha j)
    | inr j =>
      have hj : 0 < ss j := by linarith only [hZzero j j.2, hstar.2 j]
      exact ratio_weights (a.slack_pos j) (a.primal_pos j) hξ hB (hls j hj) (hus j)
        (by simpa only [mul_comm (a.s j)] using lcpCentralNeighborhoodTwo_product_bounds ha j)
  have hminv : lpWeightedSquaredNorm w u ≤ lpWeightedSquaredNorm w v := hmin hv
  have hbound : ‖WithLp.toLp 2 u‖ ≤ Real.sqrt (h / l) * ‖WithLp.toLp 2 v‖ :=
    weighted_min_norm_le a.mean_pos hl hh hw hminv
  let dxZ : ↥(Iᶜ) → ℝ := fun i ↦ d.primal i
  let dsP : I → ℝ := fun i ↦ d.slack i
  have hb : b = Sum.elim dsP (0 : ↥(Iᶜ) → ℝ) - F *ᵥ dxZ := by
    dsimp only [b, lcpPredictorBlockRhs, F]
    rw [fromRows_mulVec]
    funext i
    cases i with
    | inl j => rfl
    | inr j =>
      simp only [Pi.sub_apply, Sum.elim_inr, Pi.zero_apply, Pi.neg_apply, zero_sub, T, dxZ]
  have hbn : ‖WithLp.toLp 2 b‖ ≤ (1 + ‖F‖) * (K₀ * a.mean) := by
    rw [hb, WithLp.toLp_sub]
    refine (norm_sub_le _ _).trans ?_
    have hds := norm_sumElim_le dsP (0 : ↥(Iᶜ) → ℝ)
    rw [WithLp.toLp_zero, norm_zero, add_zero] at hds
    have hf := (norm_toEuclideanLin_apply_le F (WithLp.toLp 2 dxZ)).trans
      (mul_le_mul_of_nonneg_left hDX (norm_nonneg _))
    exact ((add_le_add (hds.trans hDS) hf)).trans_eq (by ring)
  have hvn : ‖WithLp.toLp 2 v‖ ≤ ‖A.pinv‖ * ((1 + ‖F‖) * (K₀ * a.mean)) :=
    (norm_toEuclideanLin_apply_le A.pinv (WithLp.toLp 2 b)).trans
      (mul_le_mul_of_nonneg_left hbn (norm_nonneg _))
  have hun : ‖WithLp.toLp 2 u‖ ≤ K₁ * a.mean :=
    (hbound.trans (mul_le_mul_of_nonneg_left hvn (Real.sqrt_nonneg _))).trans_eq (by
      dsimp only [K₁]
      ring)
  have hPnorm : ‖WithLp.toLp 2 (fun i : I ↦ d.primal i)‖ ≤ K₁ * a.mean :=
    (PiLp.norm_toLp_comp_le 2 Sum.inl_injective u).trans hun
  have hZnorm : ‖WithLp.toLp 2 (fun i : ↥(Iᶜ) ↦ d.slack i)‖ ≤ K₁ * a.mean :=
    (PiLp.norm_toLp_comp_le 2 Sum.inr_injective u).trans hun
  refine ⟨(lcp_norm_le_block_sum I d.primal).trans ?_, (lcp_norm_le_block_sum I d.slack).trans ?_⟩
  · exact (add_le_add hPnorm hDX).trans_eq (by dsimp only [K]; ring)
  · exact (add_le_add hDS hZnorm).trans_eq (by dsimp only [K]; ring)

end Ye
