/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter07.Section04.GeometricQuadratic
import NumlibSurface.Texts.Ye.Chapter07.Section04.ScheduledPredictor

/-!
# Ye, Section 7.4.2: Variant 2

Variant 2 of [ye1997interior] uses only predictor steps, with the geometrically shrinking
radius increments $\tau_t=\eta/2^t$. Once the initial gap is small enough, the gap converges
with order at least two and the iterates form a Cauchy sequence.

## Main definitions

* `Ye.shrinkingPredictorIncrement`: the increments $\eta/2^{k+1}$.
* `Ye.shrinkingNeighborhoodPredictorRun`: the run of Variant 2.

## Main results

* Theorem 7.15, `Ye.theorem_7_15`: from a uniform gap threshold, the gap converges with order at
  least two and the primal and slack sequences are Cauchy.
-/

open Filter Matrix Set
open scoped Matrix Topology

namespace Ye

variable {n : Type*} [Fintype n] [Nonempty n] {M : Matrix n n ℝ} {q : n → ℝ}

/-- The geometric sequence of positive radius increments in Variant 2.
The zeroth increment is the source's first increment, $\eta/2$. -/
noncomputable def shrinkingPredictorIncrement (η : ℝ) (k : ℕ) : ℝ :=
  η / (2 : ℝ) ^ (k + 1)

private theorem shrinkingPredictorIncrement_pos {η : ℝ} (hη : 0 < η) (k : ℕ) :
    0 < shrinkingPredictorIncrement η k := div_pos hη (by positivity)

/-- The scheduled radius grows from $\eta$ towards $2\eta$. -/
theorem shrinkingPredictorRadius_eq (η : ℝ) (k : ℕ) :
    lcpPredictorRadius η (shrinkingPredictorIncrement η) k =
      2 * η - η / (2 : ℝ) ^ k := by
  induction k with
  | zero =>
    simp only [lcpPredictorRadius, pow_zero, div_one]
    ring
  | succ k ih =>
    rw [lcpPredictorRadius, ih, shrinkingPredictorIncrement, pow_succ]
    have hp : (2 : ℝ) ^ k ≠ 0 := by positivity
    field_simp [hp]
    ring

private theorem shrinkingPredictorRadius_nonneg {η : ℝ} (hη : 0 < η) (k : ℕ) :
    0 ≤ lcpPredictorRadius η (shrinkingPredictorIncrement η) k := by
  induction k with
  | zero => exact hη.le
  | succ k ih => exact add_nonneg ih (shrinkingPredictorIncrement_pos hη k).le

private theorem shrinkingPredictorRadius_le {η : ℝ} (hη : 0 < η) (k : ℕ) :
    lcpPredictorRadius η (shrinkingPredictorIncrement η) k ≤ 2 * η := by
  rw [shrinkingPredictorRadius_eq]
  exact sub_le_self _ (div_nonneg hη.le (by positivity))

private theorem shrinkingPredictorRadius_lt_one {η : ℝ} (hη : 0 < η) (hη₂ : η ≤ 1 / 4) (k : ℕ) :
    lcpPredictorRadius η (shrinkingPredictorIncrement η) (k + 1) < 1 :=
  (shrinkingPredictorRadius_le hη _).trans_lt (by linarith only [hη₂])

/-- **Variant 2** of [ye1997interior]. The predictor-only recursion with
geometrically shrinking radius increments. -/
noncomputable def shrinkingNeighborhoodPredictorRun (hM : ∀ w, 0 ≤ w ⬝ᵥ M *ᵥ w)
    {η : ℝ} (hη : 0 < η) (hη₂ : η ≤ 1 / 4) (a : LCPPredictorCorrectorState M q η) :
    (k : ℕ) → LCPPredictorCorrectorState M q
      (lcpPredictorRadius η (shrinkingPredictorIncrement η) k) :=
  lcpScheduledPredictorRun hM (shrinkingPredictorIncrement η) (shrinkingPredictorIncrement_pos hη)
    (shrinkingPredictorRadius_lt_one hη hη₂) a

omit [Nonempty n] in
private theorem pi_norm_le_euclidean_norm (v : n → ℝ) :
    ‖v‖ ≤ ‖WithLp.toLp 2 v‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    (fun i => PiLp.norm_apply_le (WithLp.toLp 2 v) i)

/-- **Theorem 7.15** of [ye1997interior]. A uniform positive threshold
works for every feasible initial point in the prescribed neighborhood.
At that threshold the gaps tend to zero with order at least two and
the primal–slack sequence is Cauchy. -/
theorem theorem_7_15 (hM : ∀ w, 0 ≤ w ⬝ᵥ M *ᵥ w) (hs : assumption_7_1 M q)
    (seed : LCPPathFollowingState M q) {η : ℝ} (hη : 0 < η) (hη₂ : η ≤ 1 / 4) :
    ∃ δ > 0, ∀ (a : LCPPathFollowingState M q) (ha : a ∈ lcpCentralNeighborhoodTwo η),
      a.gap ≤ δ →
      let run := shrinkingNeighborhoodPredictorRun hM hη hη₂ (.interior a ha)
      Tendsto (fun k => (run k).gap) atTop (𝓝 0) ∧
        (2 : EReal) ≤ convergenceOrder (fun k => (run k).gap) ∧
        CauchySeq (fun k => (run k).pair) := by
  let τ := shrinkingPredictorIncrement η
  have hmax : 2 * η < 1 := by linarith only [hη₂]
  obtain ⟨K, hK, hbound⟩ := lcpScheduledPredictorRun_bounds hM hs τ
    (shrinkingPredictorIncrement_pos hη) (shrinkingPredictorRadius_nonneg hη)
    (shrinkingPredictorRadius_le hη) hmax seed seed.gap_pos.le
  let N : ℝ := Fintype.card n
  let C := (2 * N / η + 1) * K ^ 2
  have hC : 0 < C := by dsimp only [C, N]; positivity
  let δ := min seed.gap (1 / (4 * C))
  refine ⟨δ, lt_min seed.gap_pos (by dsimp only [C, N]; positivity), fun a ha hδ => ?_⟩
  let run := shrinkingNeighborhoodPredictorRun hM hη hη₂ (.interior a ha)
  let g (k : ℕ) := (run k).gap
  have hG : a.gap ≤ seed.gap := hδ.trans (min_le_left _ _)
  have hcoef (k : ℕ) : (N / τ k + 1) * K ^ 2 ≤ C * (2 : ℝ) ^ k := by
    have he : N / τ k = (2 * N / η) * (2 : ℝ) ^ k := by
      dsimp only [τ, shrinkingPredictorIncrement]
      rw [pow_succ]
      field_simp [hη.ne']
    rw [he]
    have hp : 1 ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    have hh := mul_le_mul_of_nonneg_right hp (sq_nonneg K)
    dsimp only [C]
    linarith only [hh]
  have hg (k : ℕ) : 0 ≤ g k := (run k).gap_nonneg
  have hstep (k : ℕ) : g (k + 1) ≤ C * (2 : ℝ) ^ k * g k ^ 2 :=
    (hbound a ha hG k).1.trans (mul_le_mul_of_nonneg_right (hcoef k) (sq_nonneg _))
  have hstart : 2 * C * g 0 ≤ 1 / 2 := by
    change 2 * C * a.gap ≤ 1 / 2
    have he := (le_div_iff₀ (by positivity : 0 < 4 * C)).mp (hδ.trans (min_le_right _ _))
    linarith only [he]
  obtain ⟨_, hgeom, hgap, horder⟩ := exponentially_weighted_quadratic_order hC hg hstep hstart
  refine ⟨hgap, horder, ?_⟩
  let A := (2 * C)⁻¹
  change CauchySeq (fun k => (run k).pair)
  apply cauchySeq_of_le_geometric (1 / 2) (K * A) (by norm_num)
  intro k
  obtain ⟨_, hx, hs⟩ := hbound a ha hG k
  change ‖WithLp.toLp 2 ((run (k + 1)).pair.1 - (run k).pair.1)‖ ≤ K * g k at hx
  change ‖WithLp.toLp 2 ((run (k + 1)).pair.2 - (run k).pair.2)‖ ≤ K * g k at hs
  rw [dist_comm, Prod.dist_eq, dist_eq_norm, dist_eq_norm]
  apply (max_le (pi_norm_le_euclidean_norm _ |>.trans hx)
    (pi_norm_le_euclidean_norm _ |>.trans hs)).trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hgeom k) hK.le

end Ye
