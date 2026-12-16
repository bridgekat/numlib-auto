/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter07.Section02.DirectionBound
import NumlibSurface.Texts.Ye.Chapter07.Section02.PredictorStep

/-!
# Ye, Section 7.2: Quadratic gap bounds for the LP predictor–corrector

The strict complementarity supports give uniform coordinate bounds on the
bounded-gap central neighborhood. The affine direction estimates then make
the direction product quadratic in the duality gap [ye1997interior].

## Main results

* Equation (7.6), `Ye.lp_predictorSupport_exists_bounds`.
* `Ye.predictorCorrectorDirectionProduct_le_sq` gives the uniform quadratic
  direction-product bound.
* Theorem 7.6, `Ye.theorem_7_6`. The run has the global complexity of Theorem 4.18
  and the local predictor-deficit and gap bounds.

## Deviations from the source

* **Theorem 7.6** (reading). At a fixed positive tolerance the run is finite; parts (ii) and
  (iii) are read as the local estimates with the tolerance cap, and as quadratic convergence
  of the uncapped run. See `Ye.theorem_7_6` and
  `Ye.uncappedPredictorCorrectorRun_convergesQuadratically`.
-/

open Matrix Set
open scoped BigOperators Matrix

namespace Ye

variable {m n : Type*} [Fintype m] [Fintype n] [Nonempty n] [DecidableEq m] [DecidableEq n]

omit [DecidableEq m] in
/-- **Equation (7.6)** of [ye1997interior]. On a Euclidean central neighborhood with
bounded gap, the positive primal and dual supports of a strictly complementary optimum
have uniform positive lower and finite upper bounds. -/
theorem lp_predictorSupport_exists_bounds {P : LinearProgram m n}
    (hA : LinearIndependent ℝ P.A) (q₀ : PrimalDualPotentialState P)
    {xStar : n → ℝ} {ysStar : (m → ℝ) × (n → ℝ)}
    (hStar : P.strictlyComplementary xStar ysStar) {η G : ℝ}
    (hη : η ∈ Ioo 0 1) :
    let I := Finset.univ.filter (fun i ↦ 0 < xStar i)
    ∃ ξ B : ℝ, 0 < ξ ∧ 0 < B ∧ ∀ q : PrimalDualPotentialState P,
      q ∈ centralNeighborhoodTwo P η → q.gap ≤ G →
       (∀ i ∈ I, ξ ≤ q.x i ∧ q.x i ≤ B) ∧
       (∀ i ∈ Iᶜ, ξ ≤ q.ys.2 i ∧ q.ys.2 i ≤ B) := by
  classical
  intro I
  let δ := Finset.univ.inf' Finset.univ_nonempty (fun j ↦ xStar j + ysStar.2 j)
  let N : ℝ := Fintype.card n
  let ξ := (1 - η) * δ / N
  have hN : 0 < N := by positivity
  have hδ : 0 < δ := by
    obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun j ↦ xStar j + ysStar.2 j)
    change δ = _ at hi
    rw [hi]
    exact hStar.2.2.2 i
  have hξ : 0 < ξ := div_pos (mul_pos (sub_pos.mpr hη.2) hδ) hN
  have hgap : P.primalObjective xStar = P.dualObjective ysStar := by
    apply sub_eq_zero.mp
    change P.dualityGap xStar ysStar = 0
    rw [P.dualityGap_eq_dotProduct hStar.1 hStar.2.1]
    simp only [dotProduct, hStar.2.2.1, Finset.sum_const_zero]
  have hxopt : xStar ∈ P.primalOptimal :=
    (P.strong_duality_theorem_1_12 xStar).2 ⟨hStar.1, ysStar, hStar.2.1, hgap⟩
  have hyopt : ysStar ∈ P.dualOptimal :=
    ⟨hStar.2.1, isMaxOn_iff.mpr fun _ hy ↦ hgap ▸ P.weak_duality_theorem_1_11 hStar.1 hy⟩
  have hinj : Function.Injective P.Aᵀ.mulVec := by
    change Function.Injective (fun y : m → ℝ ↦ P.Aᵀ *ᵥ y)
    simpa only [mulVec_transpose] using Matrix.vecMul_injective_of_linearIndependent hA
  have hb := isBounded_lpGapSublevel q₀.primalInterior q₀.dualInterior hinj G
  obtain ⟨B₀, hball⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hb
  let B := max 1 B₀
  have hB : 0 < B := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨ξ, B, hξ, hB, fun q hq hg ↦ ?_⟩
  let ν := fun v : n → ℝ ↦ ‖(WithLp.toLp 2 v : EuclideanSpace ℝ n)‖
  have hν (v : n → ℝ) (i : n) : -v i ≤ ν v :=
    (neg_le_abs _).trans (PiLp.norm_apply_le (WithLp.toLp 2 v) i)
  have hpath : (q.x, q.ys) ∈ lpCentralPathNeighborhood P η ν :=
    ⟨q.primalInterior, q.dualInterior, hq⟩
  have hmin (i : n) : δ ≤ xStar i + ysStar.2 i := Finset.inf'_le _ (Finset.mem_univ i)
  have hnorm : ‖(q.x, q.ys)‖ ≤ B₀ := by
    have h := hball (show (q.x, q.ys) ∈ _ from
      ⟨q.primalInterior.1, q.dualInterior.1, q.gap_eq_dotProduct ▸ hg⟩)
    simpa only [Metric.mem_closedBall, dist_zero_right] using h
  have hxnorm : ‖q.x‖ ≤ B :=
    ((le_max_left ‖q.x‖ ‖q.ys‖).trans hnorm).trans (le_max_right _ _)
  have hsnorm : ‖q.ys.2‖ ≤ B :=
    ((le_max_right ‖q.ys.1‖ ‖q.ys.2‖).trans (le_max_right ‖q.x‖ ‖q.ys‖)).trans
      (hnorm.trans (le_max_right _ _))
  constructor
  · intro i hi
    have hpos : 0 < xStar i := (Finset.mem_filter.mp hi).2
    have hzero : ysStar.2 i = 0 :=
      (mul_eq_zero.mp (hStar.2.2.1 i)).resolve_left hpos.ne'
    have hi' : δ ≤ xStar i := by simpa only [hzero, add_zero] using hmin i
    have hl := (theorem_2_18_ii_coordinates hη hν hpath hxopt hyopt i).1
    exact ⟨(div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hi'
      (sub_nonneg.mpr hη.2.le)) hN.le).trans hl,
      ((le_abs_self _).trans (norm_le_pi_norm q.x i)).trans hxnorm⟩
  · intro i hi
    have hi' : i ∉ I := Finset.mem_compl.mp hi
    have hzero : xStar i = 0 := le_antisymm
      (le_of_not_gt fun h ↦ hi' (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)) (hStar.1.2 i)
    have hm : δ ≤ ysStar.2 i := by simpa only [hzero, zero_add] using hmin i
    have hl := (theorem_2_18_ii_coordinates hη hν hpath hxopt hyopt i).2
    exact ⟨(div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hm
      (sub_nonneg.mpr hη.2.le)) hN.le).trans hl,
      ((le_abs_self _).trans (norm_le_pi_norm q.ys.2 i)).trans hsnorm⟩

private theorem predictor_norm_le_of_coordinate_bound {α : Type*} [Fintype α]
    {v : α → ℝ} {b : ℝ} (hb : 0 ≤ b) (hv : ∀ i, |v i| ≤ b) :
    ‖(WithLp.toLp 2 v : EuclideanSpace ℝ α)‖ ≤ Real.sqrt (Fintype.card α : ℝ) * b := by
  rw [PiLp.norm_eq_of_L2]
  apply Real.sqrt_le_iff.mpr
  refine ⟨mul_nonneg (Real.sqrt_nonneg _) hb, ?_⟩
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.norm_eq_abs] using
    (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
      pow_le_pow_left₀ (abs_nonneg (v i)) (hv i) 2)

/-- The affine predictor product is uniformly quadratic in the gap on a bounded-gap
central neighborhood. The constant is independent of the iterate. -/
theorem predictorCorrectorDirectionProduct_le_sq (P : LinearProgram m n)
    (hA : LinearIndependent ℝ P.A) (q₀ : PrimalDualPotentialState P) :
    ∃ C ≥ 0, ∀ q : PrimalDualPotentialState P,
      q ∈ centralNeighborhoodTwo P (1 / 4) → q.gap ≤ q₀.gap →
        predictorCorrectorDirectionProduct q ≤ C * q.gap ^ 2 := by
  classical
  obtain ⟨⟨xStar, ysStar, hStar⟩, _⟩ := P.strict_complementarity_theorem_1_14
    ⟨q₀.x, q₀.primalInterior.1⟩ ⟨q₀.ys, q₀.dualInterior.1⟩
  let I := Finset.univ.filter (fun i ↦ 0 < xStar i)
  have hP : ∀ i ∈ I, ysStar.2 i = 0 := fun i hi ↦
    (mul_eq_zero.mp (hStar.2.2.1 i)).resolve_left ((Finset.mem_filter.mp hi).2.ne')
  have hZ : ∀ i ∈ Iᶜ, xStar i = 0 := by
    intro i hi
    have h := Finset.mem_compl.mp hi
    exact le_antisymm
      (le_of_not_gt fun hp ↦ h (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hp⟩))
      (hStar.1.2 i)
  obtain ⟨ξ, B, hξ, hB, hbnd⟩ := lp_predictorSupport_exists_bounds
    hA q₀ hStar (G := q₀.gap) (show (1 / 4 : ℝ) ∈ Ioo 0 1 from by norm_num)
  obtain ⟨K, hK, hlarge⟩ := theorem_7_5 P I hStar.1 hStar.2.1 hP hZ
    (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num) hξ hB
  let N : ℝ := Fintype.card n
  let L := N * (1 + 1 / 4) / ξ ^ 2
  let A := Real.sqrt L
  let W := K + A
  let C := Real.sqrt N * (W / N) ^ 2
  have hN : 0 < N := by positivity
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  have hA₀ : 0 ≤ A := Real.sqrt_nonneg _
  have hW : 0 ≤ W := add_nonneg hK hA₀
  refine ⟨C, mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _), fun q hq hqgap ↦ ?_⟩
  let d := predictorCorrectorPredictor q
  let μ := pathFollowingMean q.x q.ys.2
  have hμ : 0 < μ := q.pathFollowingMean_pos
  have hd : IsSymmetricNewtonDirection P.A q.x q.ys.2 0 d :=
    symmetricNewtonDirection_spec P.A hA q.primalInterior.2 q.dualInterior.2 0
  have ⟨hI, hJ⟩ := hbnd q hq hqgap
  have ⟨hdxp, hdsz⟩ := hlarge q hq hI hJ d hd
  have hprod := centralNeighborhoodTwo_product_bounds hq
  have hdir (i : n) : q.x i * d.slack i + q.ys.2 i * d.primal i = -(q.x i * q.ys.2 i) := by
    simpa only [add_comm, zero_sub] using hd.complementarity i
  have ⟨hdxz₂, hdsp₂⟩ := lemma_7_3 I q.primalInterior.2 q.dualInterior.2
    (by norm_num : (0 : ℝ) ≤ 1 / 4) hξ (fun i ↦ (hprod i).2)
    (fun i hi ↦ (hI i hi).1) (fun i hi ↦ (hJ i hi).1) hdir (le_of_eq hd.dotProduct_eq_zero.symm)
  have hsmall {t : ℝ} (ht : 0 ≤ t) (ht₂ : t ^ 2 ≤ L * μ ^ 2) : t ≤ A * μ := by
    apply (sq_le_sq₀ ht (mul_nonneg hA₀ hμ.le)).mp
    rw [mul_pow, Real.sq_sqrt hL]
    exact ht₂
  have hdxz := hsmall (norm_nonneg _) hdxz₂
  have hdsp := hsmall (norm_nonneg _) hdsp₂
  have hKW : K * μ ≤ W * μ :=
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hA₀) hμ.le
  have hAW : A * μ ≤ W * μ :=
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hK) hμ.le
  have hpoint (i : n) : |d.primal i * d.slack i| ≤ (W * μ) ^ 2 := by
    have hi (v : n → ℝ) (J : Finset n) (hJ : i ∈ J) :
        |v i| ≤ ‖(WithLp.toLp 2 (fun j : ↥J ↦ v j) : EuclideanSpace ℝ ↥J)‖ :=
      PiLp.norm_apply_le
        (WithLp.toLp 2 (fun j : ↥J ↦ v j) : EuclideanSpace ℝ ↥J) ⟨i, hJ⟩
    rw [abs_mul, pow_two]
    by_cases hIP : i ∈ I
    · exact mul_le_mul ((hi d.primal I hIP).trans (hdxp.trans hKW))
        ((hi d.slack I hIP).trans (hdsp.trans hAW)) (abs_nonneg _) (mul_nonneg hW hμ.le)
    · have hIZ : i ∈ Iᶜ := Finset.mem_compl.mpr hIP
      exact mul_le_mul ((hi d.primal Iᶜ hIZ).trans (hdxz.trans hAW))
        ((hi d.slack Iᶜ hIZ).trans (hdsz.trans hKW)) (abs_nonneg _) (mul_nonneg hW hμ.le)
  have hnorm := predictor_norm_le_of_coordinate_bound (sq_nonneg (W * μ)) hpoint
  have hgap : q.gap = N * μ := q.gap_eq_card_mul_pathFollowingMean
  have he : Real.sqrt N * (W * μ) ^ 2 = C * q.gap ^ 2 := by
    rw [hgap]
    dsimp only [C]
    field_simp [hN.ne']
  exact hnorm.trans_eq he

/-- The tolerance-guarded predictor–corrector gap is nonincreasing. -/
theorem IsPredictorCorrectorIteration.gap_le {P : LinearProgram m n}
    (hA : LinearIndependent ℝ P.A) {ε : ℝ} (hε : 0 < ε)
    {q next : PrimalDualPotentialState P} (hq : q ∈ centralNeighborhoodTwo P (1 / 4))
    (h : IsPredictorCorrectorIteration P ε q next) : next.gap ≤ q.gap := by
  by_cases hn : ε < next.gap
  · have hp := h.gap_contracts hA hε hq hn
    have hθ : 0 ≤ predictorCorrectorUniformStep (Fintype.card n) := by
      unfold predictorCorrectorUniformStep
      positivity
    exact hp.trans (mul_le_of_le_one_left q.gap_pos.le (sub_le_self _ hθ))
  · rcases h with ⟨_, rfl⟩ | ⟨hbefore, _⟩
    · exact le_rfl
    · exact (le_of_not_gt hn).trans hbefore.le

/-- **Theorem 7.6** of [ye1997interior] for the tolerance-guarded run.
The global complexity is the bound from Theorem 4.18. The deficit of a
maximal predictor parameter and the next gap obey the local linear and
quadratic estimates respectively, with the tolerance caps retained.

**Reading.** The source states (ii) $1-\theta^k=O((x^k)^Ts^k)$ and (iii) quadratic convergence
of the gap for the run of Algorithm 4.5. With a positive tolerance the run stops after
finitely many iterations, so these parts are read as estimates for the iterations above
tolerance; the asymptotic statement is
`Ye.uncappedPredictorCorrectorRun_convergesQuadratically`. -/
theorem theorem_7_6 (P : LinearProgram m n) (hA : LinearIndependent ℝ P.A) {ε : ℝ}
    (hε : 0 < ε) (q₀ : PrimalDualPotentialState P)
    (hq₀ : q₀ ∈ centralNeighborhoodTwo P (1 / 4)) :
    let q := predictorCorrectorRun P hA hε q₀ hq₀
    (∃ k ≤ ⌈2 * Real.sqrt (Fintype.card n : ℝ) * Real.log (q₀.gap / ε)⌉₊,
      (q k).gap ≤ ε) ∧
    ∃ C ≥ 0, (∀ (k : ℕ) {θ : ℝ}, ε < (q k).gap →
      IsGreatest (predictorCorrectorDomain (q k) ε) θ →
      1 - θ ≤ max (ε / (q k).gap) (C * (q k).gap)) ∧
      ∀ k, (q (k + 1)).gap ≤ max ε (C * (q k).gap ^ 2) := by
  intro q
  refine ⟨theorem_4_18 P hA hε q₀ hq₀, ?_⟩
  obtain ⟨A, hA₀, hprod⟩ := predictorCorrectorDirectionProduct_le_sq P hA q₀
  let N : ℝ := Fintype.card n
  let C := (4 * N) * A
  have hq (k : ℕ) : q k ∈ centralNeighborhoodTwo P (1 / 4) :=
    lemma_4_16 P hA hε q₀ hq₀ k
  have hgb (k : ℕ) : (q k).gap ≤ q₀.gap := by
    induction k with
    | zero => simp [q]
    | succ k ih =>
      have h := predictorCorrectorRun_succ_iteration P hA hε q₀ hq₀ k
      exact (h.gap_le hA hε (hq k)).trans ih
  have hdir (k : ℕ) : predictorCorrectorDirectionProduct (q k) ≤ A * (q k).gap ^ 2 :=
    hprod (q k) (hq k) (hgb k)
  refine ⟨C, mul_nonneg (by positivity) hA₀, ?_, ?_⟩
  · intro k θ hεg hθ
    have h := predictorCorrectorParameter_deficit_le hA (q k) (hq k) hε hεg hθ
    let μ := pathFollowingMean (q k).x (q k).ys.2
    have hμ : 0 < μ := (q k).pathFollowingMean_pos
    have hb : predictorCorrectorDirectionProduct (q k) / ((1 / 4) * μ) ≤ C * (q k).gap := by
      apply (div_le_iff₀ (mul_pos (by norm_num) hμ)).2
      have he : (q k).gap = N * μ := (q k).gap_eq_card_mul_pathFollowingMean
      have hd : A * (q k).gap ^ 2 = C * (q k).gap * ((1 / 4) * μ) := by
        rw [he]
        dsimp only [C]
        ring
      rw [← hd]
      exact hdir k
    exact h.trans (max_le_max le_rfl hb)
  · intro k
    exact predictorCorrectorRun_gap_le_max_sq hA hε q₀ hq₀ k (hdir k)

end Ye
