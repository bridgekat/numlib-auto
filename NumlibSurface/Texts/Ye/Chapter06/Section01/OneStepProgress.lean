import Mathlib.Analysis.Complex.ExponentialBounds
import NumlibSurface.Texts.Ye.Chapter04.Section05.PredictorCorrector
import NumlibSurface.Texts.Ye.Chapter04.Section05.WideNeighborhood

/-!
# Ye, §6.1. One-step progress under coordinate product bounds

The adaptive algorithms take longer steps when the product of the primal
and slack directions is small. Corollary 6.2(i) uses the predictor radius
$1/4$. Inserting this radius in Lemma 4.17 gives the coefficient $16$.
The printed coefficient $8$ follows if the product bound is halved.
-/

namespace Ye

open Matrix Set

variable {m n : Type*} [Fintype m] [Fintype n] [Nonempty n] [DecidableEq m] [DecidableEq n]

/-- A bound on the predictor product at an actual iteration gives a gap
contraction depending on the product bound rather than its worst case. -/
theorem predictorCorrector_gap_contracts_of_product_bound {P : LinearProgram m n}
    (hA : LinearIndependent ℝ P.A) {ε σ : ℝ} (hε : 0 < ε)
    {q next : PrimalDualPotentialState P} (hq : q ∈ centralNeighborhoodTwo P (1 / 4))
    (h : IsPredictorCorrectorIteration P ε q next) (hnext : ε < next.gap)
    (hprod : let d := predictorCorrectorPredictor q
      ‖WithLp.toLp 2 (fun i ↦ d.primal i * d.slack i)‖ ≤
        σ * pathFollowingMean q.x q.ys.2) :
    next.gap ≤ (1 - 2 / (1 + Real.sqrt (1 + 16 * σ))) * q.gap := by
  rcases h with ⟨hstop, rfl⟩ | ⟨hbefore, θ, hθ, p, hp, hpx, hpy, hnx, hny⟩
  · exact (hnext.not_ge hstop).elim
  let μ := pathFollowingMean q.x q.ys.2
  let d := predictorCorrectorPredictor q
  let R := ‖WithLp.toLp 2 (fun i ↦ d.primal i * d.slack i)‖
  let β := predictorCorrectorStepBound (1 / 4) μ R
  have hμ : 0 < μ := q.pathFollowingMean_pos
  have hpred : p.gap = (1 - θ) * q.gap := by
    rw [p.gap_eq_dotProduct, hpx, hpy]
    exact (predictorCorrectorPredictor_spec hA q hε hθ.1).2.2.1
  have hcorr : next.gap = p.gap := by
    rw [next.gap_eq_dotProduct, hnx, hny]
    exact (predictorCorrectorCorrection_spec hA p hp).2.2.1
  have hgap := hcorr.trans hpred
  have hcap : θ < 1 - ε / q.gap := by
    rw [hgap, ← div_lt_iff₀ q.gap_pos] at hnext
    linarith only [hnext]
  have hb : β ≤ θ := by
    have hh := lemma_4_17 hA q hq hε hbefore hθ
    change min (1 - ε / q.gap) β ≤ θ at hh
    exact (min_le_iff.mp hh).resolve_left hcap.not_ge
  have hsqrt : Real.sqrt (1 + 4 * R / ((1 / 4) * μ)) ≤ Real.sqrt (1 + 16 * σ) := by
    apply Real.sqrt_le_sqrt
    have hh : 4 * R / ((1 / 4) * μ) ≤ 16 * σ := by
      apply (div_le_iff₀ (by positivity : 0 < (1 / 4) * μ)).mpr
      have hp' := mul_le_mul_of_nonneg_left hprod (by norm_num : (0 : ℝ) ≤ 4)
      change 4 * R ≤ 4 * (σ * μ) at hp'
      nlinarith only [hp']
    linarith only [hh]
  have hroot : 2 / (1 + Real.sqrt (1 + 16 * σ)) ≤ β :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (add_le_add_right hsqrt _)
  rw [hgap]
  exact mul_le_mul_of_nonneg_right (sub_le_sub_left (hroot.trans hb) _) q.gap_pos.le

/-- **Corollary 6.2(i)** of [ye1997interior], with the coefficient from
Lemma 4.17 for the radius $1/4$. -/
theorem corollary_6_2_i {P : LinearProgram m n}
    (hA : LinearIndependent ℝ P.A) {ε : ℝ} (hε : 0 < ε)
    {q next : PrimalDualPotentialState P} (hq : q ∈ centralNeighborhoodTwo P (1 / 4))
    (h : IsPredictorCorrectorIteration P ε q next) (hnext : ε < next.gap)
    (hprod : let d := predictorCorrectorPredictor q
      ‖WithLp.toLp 2 (fun i ↦ d.primal i * d.slack i)‖ ≤
        Real.sqrt (Fintype.card n) * pathFollowingMean q.x q.ys.2) :
    next.gap ≤ (1 - 2 / (1 + Real.sqrt (1 + 16 * Real.sqrt (Fintype.card n)))) * q.gap :=
  predictorCorrector_gap_contracts_of_product_bound hA hε hq h hnext hprod

/-- The printed rate with coefficient $8$ holds with half the product bound. -/
theorem corollary_6_2_i_printed_of_half_bound {P : LinearProgram m n}
    (hA : LinearIndependent ℝ P.A) {ε : ℝ} (hε : 0 < ε)
    {q next : PrimalDualPotentialState P} (hq : q ∈ centralNeighborhoodTwo P (1 / 4))
    (h : IsPredictorCorrectorIteration P ε q next) (hnext : ε < next.gap)
    (hprod : let d := predictorCorrectorPredictor q
      ‖WithLp.toLp 2 (fun i ↦ d.primal i * d.slack i)‖ ≤
        (Real.sqrt (Fintype.card n) / 2) * pathFollowingMean q.x q.ys.2) :
    next.gap ≤ (1 - 2 / (1 + Real.sqrt (1 + 8 * Real.sqrt (Fintype.card n)))) * q.gap := by
  have hp := predictorCorrector_gap_contracts_of_product_bound hA hε hq h hnext hprod
  have he : 16 * (Real.sqrt (Fintype.card n : ℝ) / 2) = 8 * Real.sqrt (Fintype.card n : ℝ) := by
    ring
  rwa [he] at hp

/-- A continuing wide-neighborhood iteration contracts with the capped
step obtained from the given bound on the neighborhood product measure. -/
theorem wideNeighborhood_gap_contracts_of_product_bound {P : LinearProgram m n}
    (hA : LinearIndependent ℝ P.A) {kind : WideNeighborhoodVariant} {η γ ε σ : ℝ}
    (hη : 0 < η) (hη₁ : η < 1) (hγ : 0 < γ) (hγ₁ : γ < 1) (hε : 0 < ε) (hσ : 0 < σ)
    {q next : PrimalDualPotentialState P} (hq : q ∈ wideNeighborhood P kind η)
    (h : IsWideNeighborhoodIteration P kind η γ ε q next) (hnext : ε < next.gap)
    (hprod : let d := wideNeighborhoodDirection q γ
      wideNeighborhoodMeasure kind (fun i ↦ d.primal i * d.slack i) ≤
        pathFollowingMean q.x q.ys.2 * σ) :
    next.gap ≤ (1 - min 1 (η * γ / σ) * (1 - γ)) * q.gap := by
  rcases h with ⟨hstop, rfl⟩ | ⟨hbefore, θ, hθ, hnx, hny⟩
  · exact (hnext.not_ge hstop).elim
  let d := wideNeighborhoodDirection q γ
  let μ := pathFollowingMean q.x q.ys.2
  let R := wideNeighborhoodMeasure kind (fun i ↦ d.primal i * d.slack i)
  let β := wideNeighborhoodStepBound (η * γ * μ) R
  have hgap : next.gap = (1 - θ * (1 - γ)) * q.gap := by
    rw [next.gap_eq_dotProduct, hnx, hny]
    exact (wideNeighborhoodDomain_spec hA q kind hη hη₁ hγ₁ hε hθ.1).2.2.1
  have hcap : θ < wideNeighborhoodGapCap q γ ε := by
    apply (lt_div_iff₀ (sub_pos.mpr hγ₁)).mpr
    rw [hgap, ← div_lt_iff₀ q.gap_pos] at hnext
    linarith only [hnext]
  have hb : β ≤ θ := by
    have hh := lemma_4_19 hA q kind hη hγ hγ₁ hbefore hq hθ
    change min (wideNeighborhoodGapCap q γ ε) β ≤ θ at hh
    exact (min_le_iff.mp hh).resolve_left hcap.not_ge
  have hβ : min 1 (η * γ / σ) ≤ β := by
    change min 1 (η * γ / σ) ≤ wideNeighborhoodStepBound (η * γ * μ) R
    unfold wideNeighborhoodStepBound
    by_cases hR : R = 0
    · rw [ite_eq_left hR]
      exact min_le_left _ _
    · rw [ite_eq_right hR]
      apply min_le_min le_rfl
      have hr : 0 < R := lt_of_le_of_ne (wideNeighborhoodMeasure_nonneg kind _) (Ne.symm hR)
      apply (le_div_iff₀ hr).mpr
      have hh := mul_le_mul_of_nonneg_left hprod (div_nonneg (mul_nonneg hη.le hγ.le) hσ.le)
      change (η * γ / σ) * R ≤ (η * γ / σ) * (μ * σ) at hh
      calc
        _ ≤ _ := hh
        _ = _ := by field_simp [hσ.ne']
  rw [hgap]
  apply mul_le_mul_of_nonneg_right _ q.gap_pos.le
  exact sub_le_sub_left (mul_le_mul_of_nonneg_right (hβ.trans hb) (sub_nonneg.mpr hγ₁.le)) _

/-- **Corollary 6.2(ii)** of [ye1997interior]. For at least two variables,
the Theorem 4.20 parameter restriction makes the unit cap inactive in the
stated logarithmic bound. -/
theorem corollary_6_2_ii {P : LinearProgram m n}
    (hA : LinearIndependent ℝ P.A) (hn : 2 ≤ Fintype.card n) {kind : WideNeighborhoodVariant}
    {η γ ε : ℝ} (hη : 0 < η) (hη₁ : η < 1) (hγ : 0 < γ) (hγ₁ : γ < 1)
    (hγ₂ : γ ≤ 2 * (1 - η)) (hε : 0 < ε)
    {q next : PrimalDualPotentialState P} (hq : q ∈ wideNeighborhood P kind η)
    (h : IsWideNeighborhoodIteration P kind η γ ε q next) (hnext : ε < next.gap)
    (hprod : let d := wideNeighborhoodDirection q γ
      wideNeighborhoodMeasure kind (fun i ↦ d.primal i * d.slack i) ≤
        pathFollowingMean q.x q.ys.2 * Real.log (Fintype.card n)) :
    next.gap ≤ (1 - η * γ * (1 - γ) / Real.log (Fintype.card n)) * q.gap := by
  have hn' : (2 : ℝ) ≤ Fintype.card n := by exact_mod_cast hn
  have hlog : 1 / 2 < Real.log (Fintype.card n : ℝ) :=
    (by norm_num : (1 / 2 : ℝ) < 0.6931471803).trans
      (Real.log_two_gt_d9.trans_le (Real.log_le_log (by norm_num) hn'))
  have hηγ : η * γ ≤ 1 / 2 := by
    have hh := mul_le_mul_of_nonneg_left hγ₂ hη.le
    nlinarith only [hh, sq_nonneg (η - 1 / 2)]
  have hpos : 0 < Real.log (Fintype.card n : ℝ) := (by norm_num : (0 : ℝ) < 1 / 2).trans hlog
  have hh :=
    wideNeighborhood_gap_contracts_of_product_bound hA hη hη₁ hγ hγ₁ hε hpos hq h hnext hprod
  rw [min_eq_right ((div_le_one hpos).mpr (hηγ.trans hlog.le))] at hh
  simpa only [div_mul_eq_mul_div] using hh

end Ye
