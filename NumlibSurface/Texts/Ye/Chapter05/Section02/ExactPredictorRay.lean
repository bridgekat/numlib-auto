/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter04.Section05.PredictorCorrector

/-!
# Ye, Section 5.2.2: Exact scalar search of the predictor segment

The predictor step of Algorithm 4.5 of [ye1997interior] is the largest step in $[0, 1]$, capped
below one, that keeps the iterate in the neighborhood of radius $1/2$. After division by the
positive factor $1 - t$, the neighborhood condition is a quadratic inequality, so the step is
computed from three scalar products and two quadratic roots.

## Main results

* `Ye.lpExactPredictorParameter_isGreatest`: the closed formula gives the greatest admissible
  predictor step.
-/

open Matrix Set WithLp
open scoped Matrix RealInnerProductSpace

namespace Ye

private noncomputable def predictorPositiveRoot (a b c : ℝ) : ℝ :=
  (Real.sqrt (b ^ 2 - 4 * a * c) - b) / (2 * a)

private theorem predictorPositiveRoot_spec {a b c : ℝ} (ha : 0 < a) (hc : c < 0) :
    let r := predictorPositiveRoot a b c
    0 < r ∧ ∀ x ≥ 0, a * x ^ 2 + b * x + c ≤ 0 ↔ x ≤ r := by
  intro r
  let D := b ^ 2 - 4 * a * c
  let s := Real.sqrt D
  have hd : b ^ 2 < D := by dsimp [D]; nlinarith only [mul_neg_of_pos_of_neg ha hc]
  have hD : 0 ≤ D := (sq_nonneg b).trans hd.le
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hs₂ : s ^ 2 = D := Real.sq_sqrt hD
  have hb : |b| < s := by
    apply (sq_lt_sq₀ (abs_nonneg b) hs).mp
    rwa [sq_abs, hs₂]
  rw [abs_lt] at hb
  have hden : 0 < 2 * a := by positivity
  refine ⟨div_pos (sub_pos.mpr hb.2) hden, fun x hx ↦ ?_⟩
  have he : (2 * a * x + b) ^ 2 - D = 4 * a * (a * x ^ 2 + b * x + c) := by
    dsimp only [D]
    ring
  have h₄ : 0 < 4 * a := by positivity
  calc
    _ ↔ (2 * a * x + b) ^ 2 ≤ D := by
      constructor
      · intro hp
        exact sub_nonpos.mp (he.symm ▸ mul_nonpos_of_nonneg_of_nonpos h₄.le hp)
      · intro hs'
        exact nonpos_of_mul_nonpos_right (he ▸ sub_nonpos.mpr hs') h₄
    _ ↔ 2 * a * x + b ≤ s := by
      rw [← hs₂, sq_le_sq, abs_of_nonneg hs, abs_le]
      have hlo : -s ≤ 2 * a * x + b := by
        linarith only [hb.1, mul_nonneg hden.le hx]
      exact and_iff_right hlo
    _ ↔ x ≤ r := by
      change _ ↔ x ≤ (s - b) / (2 * a)
      rw [le_div_iff₀ hden]
      constructor <;> intro hh <;> linarith only [hh]

variable {m n : Type*} [Fintype m] [Fintype n]

/-- The exact capped predictor parameter, computed from three scalar products
and two positive quadratic roots. A zero quadratic direction takes the cap. -/
noncomputable def lpExactPredictorParameter (x s : n → ℝ)
    (d : PrimalDualAnalyticNewtonDirections m n) (cap : ℝ) : ℝ :=
  let r := pathFollowingResidual x s
  let v := fun i ↦ d.primal i * d.slack i
  let a := v ⬝ᵥ v
  if 0 < a then
    let b := 2 * (r ⬝ᵥ v)
    let c := (r ⬝ᵥ r) - (pathFollowingMean x s / 2) ^ 2
    let u := predictorPositiveRoot a b c
    min cap (predictorPositiveRoot 1 u (-u))
  else cap

/-- The closed scalar formula gives the greatest admissible predictor parameter in
Algorithm 4.5, including a cap attained before the neighborhood boundary. -/
theorem lpExactPredictorParameter_isGreatest [Nonempty n] [DecidableEq m] [DecidableEq n]
    {P : LinearProgram m n} (q : PrimalDualPotentialState P) (hA : LinearIndependent ℝ P.A)
    (hq : q ∈ centralNeighborhoodTwo P (1 / 4)) {ε : ℝ} (hε : 0 < ε) (hbefore : ε < q.gap) :
    IsGreatest (predictorCorrectorDomain q ε)
      (lpExactPredictorParameter q.x q.ys.2 (predictorCorrectorPredictor q) (1 - ε / q.gap)) := by
  let d := predictorCorrectorPredictor q
  let cap := 1 - ε / q.gap
  let t₀ := lpExactPredictorParameter q.x q.ys.2 d cap
  let μ := pathFollowingMean q.x q.ys.2
  let r := pathFollowingResidual q.x q.ys.2
  let v := fun i ↦ d.primal i * d.slack i
  let R : EuclideanSpace ℝ n := toLp 2 r
  let V : EuclideanSpace ℝ n := toLp 2 v
  let a := v ⬝ᵥ v
  let b := 2 * (r ⬝ᵥ v)
  let c := (r ⬝ᵥ r) - (μ / 2) ^ 2
  have hcap : 0 ≤ cap := (sub_pos.mpr ((div_lt_one q.gap_pos).2 hbefore)).le
  have hcap₁ : cap < 1 := sub_lt_self _ (div_pos hε q.gap_pos)
  have hμ : 0 < μ := q.pathFollowingMean_pos
  have hR : ‖R‖ < μ / 2 := by
    change ‖R‖ ≤ (1 / 4 : ℝ) * μ at hq
    linarith only [hq, hμ]
  have ha : a = ‖V‖ ^ 2 := Matrix.dotProduct_self_eq_norm_sq _
  have hb : b = 2 * ⟪R, V⟫ := by
    simp only [b, R, V, EuclideanSpace.inner_toLp_toLp, star_trivial, dotProduct_comm]
  have hc : c = ‖R‖ ^ 2 - (μ / 2) ^ 2 := by
    change (r ⬝ᵥ r) - (μ / 2) ^ 2 = _
    rw [Matrix.dotProduct_self_eq_norm_sq]
  have hc₀ : c < 0 := by
    rw [hc, sub_neg]
    exact (sq_lt_sq₀ (norm_nonneg _) (by positivity)).2 hR
  have hd : IsSymmetricNewtonDirection P.A q.x q.ys.2 0 d :=
    symmetricNewtonDirection_spec P.A hA q.primalInterior.2 q.dualInterior.2 0
  have hd₀ : IsSymmetricNewtonDirection P.A q.x q.ys.2 (0 * μ) d := by
    simpa only [zero_mul] using hd
  let good (t : ℝ) : Prop :=
    let u := pathFollowingRay q d t
    ‖toLp 2 (pathFollowingResidual u.1 u.2.2)‖ ≤ (1 / 2) * pathFollowingMean u.1 u.2.2
  have hg (t : ℝ) (ht : t < 1) : good t ↔ ‖R + (t ^ 2 / (1 - t)) • V‖ ≤ μ / 2 := by
    have ht' : 0 < 1 - t := sub_pos.mpr ht
    have ⟨hm, hr⟩ := complementarity_step hd₀ t
    simp only [zero_mul, mul_zero, add_zero] at hm
    change ‖toLp 2 (pathFollowingResidual (q.x + t • d.primal) (q.ys.2 + t • d.slack))‖ ≤
      (1 / 2) * pathFollowingMean (q.x + t • d.primal) (q.ys.2 + t • d.slack) ↔ _
    rw [hr, hm, WithLp.toLp_add, WithLp.toLp_smul, WithLp.toLp_smul]
    change ‖(1 - t) • R + t ^ 2 • V‖ ≤ (1 / 2) * ((1 - t) * μ) ↔ _
    have he : (1 - t) • (R + (t ^ 2 / (1 - t)) • V) = (1 - t) • R + t ^ 2 • V := by
      rw [smul_add, smul_smul, mul_div_cancel₀ _ ht'.ne']
    rw [← he, norm_smul, Real.norm_of_nonneg ht'.le,
      show (1 / 2 : ℝ) * ((1 - t) * μ) = (1 - t) * (μ / 2) by ring]
    exact mul_le_mul_iff_right₀ ht'
  have hchar : t₀ ∈ Icc 0 cap ∧ ∀ t ∈ Icc 0 cap, good t ↔ t ≤ t₀ := by
    by_cases h : 0 < a
    · let uMax := predictorPositiveRoot a b c
      let θ := predictorPositiveRoot 1 uMax (-uMax)
      have huMax := predictorPositiveRoot_spec (b := b) h hc₀
      have hθ := predictorPositiveRoot_spec (b := uMax) one_pos (neg_neg_of_pos huMax.1)
      have ht₀ : t₀ = min cap θ := by
        unfold t₀ lpExactPredictorParameter
        exact ite_eq_left h
      rw [ht₀]
      refine ⟨⟨le_min hcap hθ.1.le, min_le_left _ _⟩, fun t ht ↦ ?_⟩
      have ht₁ := ht.2.trans_lt hcap₁
      have ht' := sub_pos.mpr ht₁
      let u := t ^ 2 / (1 - t)
      have hu : 0 ≤ u := div_nonneg (sq_nonneg t) ht'.le
      have hpoly : ‖R + u • V‖ ≤ μ / 2 ↔ a * u ^ 2 + b * u + c ≤ 0 := by
        rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), norm_add_sq_real, real_inner_smul_right,
          norm_smul, Real.norm_of_nonneg hu, ha, hb, hc]
        constructor <;> intro hh <;> nlinarith only [hh]
      rw [hg t ht₁, hpoly, huMax.2 u hu, le_min_iff]
      refine ⟨fun hk ↦ ⟨ht.2, (hθ.2 t ht.1).1 ?_⟩,
        fun hk ↦ (div_le_iff₀ ht').2 ?_⟩
      · have hh := (div_le_iff₀ ht').1 hk
        nlinarith only [hh]
      · have hh := (hθ.2 t ht.1).2 hk.2
        nlinarith only [hh]
    · have hV : V = 0 := by
        rw [ha, not_lt] at h
        exact norm_eq_zero.mp (by nlinarith only [h, norm_nonneg V])
      have ht₀ : t₀ = cap := by
        unfold t₀ lpExactPredictorParameter
        exact ite_eq_right h
      rw [ht₀]
      refine ⟨⟨hcap, le_rfl⟩, fun t ht ↦ ?_⟩
      rw [hg t (ht.2.trans_lt hcap₁), hV, smul_zero, add_zero]
      exact iff_of_true hR.le ht.2
  change IsGreatest (predictorCorrectorDomain q ε) t₀
  refine ⟨⟨hchar.1, fun t ht ↦ ?_⟩, fun t ht ↦ ?_⟩
  · exact (hchar.2 t ⟨ht.1, ht.2.trans hchar.1.2⟩).2 ht.2
  · exact (hchar.2 t ht.1).1 (ht.2 t ⟨ht.1.1, le_rfl⟩)

end Ye
