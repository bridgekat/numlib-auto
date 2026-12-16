/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter04.Section05.PredictorCorrector
import NumlibSurface.Texts.Ye.Chapter05.Section03.NewtonDirections

/-!
# Ye, Section 5.3.2: Homogeneous Newton rays and neighborhood bounds

The predictor–corrector algorithm of Section 5.3.2 of [ye1997interior] moves all variables of (HSDP)
along a Newton direction with a common step. This module proves that the step keeps the affine
equations, that the mean complementarity is affine and the central residual quadratic in the step,
that a predictor step of at most a uniform fraction stays in $\mathcal{N}(1/2)$, and that the full
corrector returns to $\mathcal{N}(1/4)$.

## Main results

* `Ye.homogeneousSelfDualPredictor_mem`: a damped predictor step stays in $\mathcal{N}(1/2)$.
* `Ye.homogeneousSelfDualCorrector_mem`: the full corrector returns to $\mathcal{N}(1/4)$ and keeps
  the mean.
-/

open Filter Matrix Set WithLp
open scoped Matrix Topology

namespace Ye

variable {m n : Type*} [Fintype m] [Fintype n]

/-- The homogeneous ray moves each variable by the same Newton parameter. -/
def homogeneousSelfDualRay (q d : HomogeneousSelfDualPoint m n) (t : ℝ) :
    HomogeneousSelfDualPoint m n :=
  ⟨q.y + t • d.y, q.x + t • d.x, q.tau + t * d.tau, q.theta + t * d.theta,
    q.s + t • d.s, q.kappa + t * d.kappa⟩

/-- The common Newton parameter preserves all four normalized affine equations. -/
theorem homogeneousSelfDualRay_affine {P : LinearProgram m n}
    {o : HomogeneousSelfDualOffsets m n} {q d : HomogeneousSelfDualPoint m n} {r : ℝ}
    (hq : homogeneousSelfDualAffine P o q r) (hd : homogeneousSelfDualAffine P o d 0) (t : ℝ) :
    homogeneousSelfDualAffine P o (homogeneousSelfDualRay q d t) r := by
  obtain ⟨hq₁, hq₂, hq₃, hq₄⟩ := hq
  obtain ⟨hd₁, hd₂, hd₃, hd₄⟩ := hd
  unfold homogeneousSelfDualAffine
  simp only [homogeneousSelfDualRay]
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc
      _ = (P.A *ᵥ q.x - q.tau • P.b + q.theta • o.b) +
          t • (P.A *ᵥ d.x - d.tau • P.b + d.theta • o.b) := by
        simp only [mulVec_add, mulVec_smul, add_smul, smul_sub, smul_add, mul_smul]
        abel
      _ = _ := by rw [hq₁, hd₁, smul_zero, add_zero]
  · calc
      _ = (-(P.Aᵀ *ᵥ q.y) + q.tau • P.c - q.theta • o.c) +
          t • (-(P.Aᵀ *ᵥ d.y) + d.tau • P.c - d.theta • o.c) := by
        simp only [mulVec_add, mulVec_smul, add_smul, smul_sub, smul_add, mul_smul, smul_neg]
        abel
      _ = _ := by rw [hq₂, hd₂]
  · simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]
    linear_combination hq₃ + t * hd₃
  · simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]
    linear_combination hq₄ + t * hd₄

omit [Fintype m] in
/-- The augmented variables have the same mean as the homogeneous point. -/
theorem pathFollowingMean_hsd (q : HomogeneousSelfDualPoint m n) :
    pathFollowingMean (hsdAugmentedPrimal q) (homogeneousSelfDualSkewSlack q) =
      homogeneousSelfDualMean q := by
  simp [pathFollowingMean, homogeneousSelfDualMean, hsdAugmentedPrimal,
    homogeneousSelfDualSkewSlack, dotProduct, Fintype.sum_sum_type, Fintype.card_sum]

omit [Fintype m] in
/-- The squared residual in the homogeneous neighborhood is the squared
Euclidean norm of the augmented central residual. -/
theorem hsd_residual_norm_sq (q : HomogeneousSelfDualPoint m n) :
    ‖toLp 2 (pathFollowingResidual (hsdAugmentedPrimal q) (homogeneousSelfDualSkewSlack q))‖ ^ 2 =
      (∑ i, (q.x i * q.s i - homogeneousSelfDualMean q) ^ 2) +
        (q.tau * q.kappa - homogeneousSelfDualMean q) ^ 2 := by
  simp only [PiLp.norm_sq_eq_of_L2, pathFollowingResidual, pathFollowingMean_hsd]
  simp [hsdAugmentedPrimal,
    homogeneousSelfDualSkewSlack, Fintype.sum_sum_type, Real.norm_eq_abs, sq_abs]

private theorem hsd_mean_pos {P : LinearProgram m n} {o : HomogeneousSelfDualOffsets m n}
    {q : HomogeneousSelfDualPoint m n} (hq : q ∈ homogeneousSelfDualInterior P o) :
    0 < homogeneousSelfDualMean q := by
  unfold homogeneousSelfDualMean
  exact div_pos (add_pos_of_nonneg_of_pos
    (dotProduct_nonneg_of_nonneg (fun i ↦ (hq.2.1 i).le) (fun i ↦ (hq.2.2.2.1 i).le))
    (mul_pos hq.2.2.1 hq.2.2.2.2)) (by positivity)


/-- The positive mean and Euclidean radius characterize the homogeneous neighborhood. -/
theorem homogeneousCentralNeighborhood_iff_norm {P : LinearProgram m n}
    {o : HomogeneousSelfDualOffsets m n} {q : HomogeneousSelfDualPoint m n} {η : ℝ} (hη : 0 ≤ η) :
    q ∈ homogeneousCentralNeighborhood P o η ↔
      q ∈ homogeneousSelfDualInterior P o ∧
        ‖toLp 2 (pathFollowingResidual (hsdAugmentedPrimal q) (homogeneousSelfDualSkewSlack q))‖ ≤
          η * homogeneousSelfDualMean q := by
  constructor <;> intro h
  · refine ⟨h.1, ?_⟩
    apply le_of_sq_le_sq _ (mul_nonneg hη (hsd_mean_pos h.1).le)
    rw [hsd_residual_norm_sq]
    exact h.2
  · refine ⟨h.1, ?_⟩
    rw [← hsd_residual_norm_sq]
    exact pow_le_pow_left₀ (norm_nonneg _) h.2 2

private def auxNewtonDirection (d : HomogeneousSelfDualPoint m n) :
    PrimalDualAnalyticNewtonDirections Unit (n ⊕ Unit) :=
  ⟨hsdAugmentedPrimal d, -1, homogeneousSelfDualSkewSlack d⟩

private theorem auxNewtonDirection_spec {P : LinearProgram m n}
    {o : HomogeneousSelfDualOffsets m n} {q d : HomogeneousSelfDualPoint m n} {γ : ℝ}
    (hd : homogeneousSelfDualNewtonSystem P o q γ (homogeneousSelfDualMean q) d) :
    IsSymmetricNewtonDirection (fun (_ : Unit) i ↦ homogeneousSelfDualSkewSlack d i)
      (hsdAugmentedPrimal q) (homogeneousSelfDualSkewSlack q)
      (γ * pathFollowingMean (hsdAugmentedPrimal q) (homogeneousSelfDualSkewSlack q))
      (auxNewtonDirection d) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    rw [pathFollowingMean_hsd]
    cases i with
    | inl i => simpa only [auxNewtonDirection, hsdAugmentedPrimal,
        homogeneousSelfDualSkewSlack, Sum.elim_inl, add_comm] using hd.2.1 i
    | inr i => simpa only [auxNewtonDirection, hsdAugmentedPrimal,
        homogeneousSelfDualSkewSlack, Sum.elim_inr, add_comm] using hd.2.2
  · have h := homogeneousSelfDualDirection_orthogonal hd.1
    funext i
    change homogeneousSelfDualSkewSlack d ⬝ᵥ hsdAugmentedPrimal d = 0
    rw [dotProduct_comm]
    simpa [hsdAugmentedPrimal, homogeneousSelfDualSkewSlack, dotProduct, Fintype.sum_sum_type]
      using h
  · funext i
    change homogeneousSelfDualSkewSlack d i =
      - ∑ _j : Unit, homogeneousSelfDualSkewSlack d i * (-1 : ℝ)
    simp

omit [Fintype m] [Fintype n] in
private theorem hsdAugmentedPrimal_ray (q d : HomogeneousSelfDualPoint m n) (t : ℝ) :
    hsdAugmentedPrimal (homogeneousSelfDualRay q d t) =
      hsdAugmentedPrimal q + t • hsdAugmentedPrimal d := by
  funext i
  cases i <;> rfl

omit [Fintype m] [Fintype n] in
private theorem hsdAugmentedSlack_ray (q d : HomogeneousSelfDualPoint m n) (t : ℝ) :
    homogeneousSelfDualSkewSlack (homogeneousSelfDualRay q d t) =
      homogeneousSelfDualSkewSlack q + t • homogeneousSelfDualSkewSlack d := by
  funext i
  cases i <;> rfl

/-- The homogeneous Newton ray has an affine mean and a quadratic residual. -/
theorem homogeneousSelfDualRay_mean_residual {P : LinearProgram m n}
    {o : HomogeneousSelfDualOffsets m n} {q d : HomogeneousSelfDualPoint m n} {γ : ℝ}
    (hd : homogeneousSelfDualNewtonSystem P o q γ (homogeneousSelfDualMean q) d) (t : ℝ) :
    let a := homogeneousSelfDualRay q d t
    homogeneousSelfDualMean a = (1 - t) * homogeneousSelfDualMean q +
        t * (γ * homogeneousSelfDualMean q) ∧
      pathFollowingResidual (hsdAugmentedPrimal a) (homogeneousSelfDualSkewSlack a) =
        (1 - t) • pathFollowingResidual (hsdAugmentedPrimal q) (homogeneousSelfDualSkewSlack q) +
          t ^ 2 • (fun i ↦ hsdAugmentedPrimal d i * homogeneousSelfDualSkewSlack d i) := by
  simpa only [hsdAugmentedPrimal_ray, hsdAugmentedSlack_ray, ← pathFollowingMean_hsd
    (homogeneousSelfDualRay q d t), pathFollowingMean_hsd (q := q), auxNewtonDirection] using
    complementarity_step (auxNewtonDirection_spec hd) t

private def auxPotentialProgram (q : HomogeneousSelfDualPoint m n) :
    LinearProgram Unit (n ⊕ Unit) :=
  ⟨0, 0, homogeneousSelfDualSkewSlack q⟩

private def auxPotentialState {P : LinearProgram m n} {o : HomogeneousSelfDualOffsets m n}
    {q : HomogeneousSelfDualPoint m n} (hq : q ∈ homogeneousSelfDualInterior P o) :
    PrimalDualPotentialState (auxPotentialProgram q) := by
  let Q := auxPotentialProgram q
  refine ⟨hsdAugmentedPrimal q, (0, homogeneousSelfDualSkewSlack q), ?_, ?_⟩
  · apply Q.mem_primalInterior.mpr
    exact ⟨zero_mulVec _, hsdAugmentedPrimal_pos hq⟩
  · apply Q.mem_dualInterior.mpr
    refine ⟨?_, hsdAugmentedSlack_pos hq⟩
    change (0 : Matrix (n ⊕ Unit) Unit ℝ) *ᵥ 0 + homogeneousSelfDualSkewSlack q = _
    simp [Q, auxPotentialProgram]

private theorem homogeneousSelfDualRay_interior_of_segment {P : LinearProgram m n}
    {o : HomogeneousSelfDualOffsets m n} {q d : HomogeneousSelfDualPoint m n} {η θ : ℝ}
    (hq : q ∈ homogeneousSelfDualInterior P o) (hd : homogeneousSelfDualAffine P o d 0)
    (hη : η < 1) (hθ : 0 ≤ θ) (hseg : ∀ t ∈ Icc 0 θ,
      let a := homogeneousSelfDualRay q d t
      0 < homogeneousSelfDualMean a ∧
        ‖toLp 2 (pathFollowingResidual (hsdAugmentedPrimal a) (homogeneousSelfDualSkewSlack a))‖ ≤
          η * homogeneousSelfDualMean a) :
    homogeneousSelfDualRay q d θ ∈ homogeneousSelfDualInterior P o := by
  let q' := auxPotentialState hq
  let d' := auxNewtonDirection d
  have hseg' (t : ℝ) (ht : t ∈ Icc 0 θ) :
      let v := pathFollowingRay q' d' t
      0 < pathFollowingMean v.1 v.2.2 ∧
        ‖toLp 2 (pathFollowingResidual v.1 v.2.2)‖ ≤ η * pathFollowingMean v.1 v.2.2 := by
    change 0 < pathFollowingMean (hsdAugmentedPrimal q + t • hsdAugmentedPrimal d)
      (homogeneousSelfDualSkewSlack q + t • homogeneousSelfDualSkewSlack d) ∧
      ‖toLp 2 (pathFollowingResidual (hsdAugmentedPrimal q + t • hsdAugmentedPrimal d)
        (homogeneousSelfDualSkewSlack q + t • homogeneousSelfDualSkewSlack d))‖ ≤
          η * pathFollowingMean (hsdAugmentedPrimal q + t • hsdAugmentedPrimal d)
            (homogeneousSelfDualSkewSlack q + t • homogeneousSelfDualSkewSlack d)
    simpa only [← pathFollowingMean_hsd (homogeneousSelfDualRay q d t), hsdAugmentedPrimal_ray,
      hsdAugmentedSlack_ray] using hseg t ht
  obtain ⟨hx, hs⟩ := pathFollowingRay_pos_of_segment_bound q' d' hθ hη hseg'
  have hx' (i : n ⊕ Unit) : 0 < hsdAugmentedPrimal (homogeneousSelfDualRay q d θ) i := by
    rw [hsdAugmentedPrimal_ray]
    exact hx i
  have hs' (i : n ⊕ Unit) : 0 < homogeneousSelfDualSkewSlack (homogeneousSelfDualRay q d θ) i := by
    rw [hsdAugmentedSlack_ray]
    exact hs i
  exact ⟨homogeneousSelfDualRay_affine hq.1 hd θ, fun i ↦ hx' (.inl i), hx' (.inr ()),
    fun i ↦ hs' (.inl i), hs' (.inr ())⟩

private theorem hsd_residual_ray_bound {P : LinearProgram m n}
    {o : HomogeneousSelfDualOffsets m n} {q d : HomogeneousSelfDualPoint m n} {γ θ : ℝ}
    (hd : homogeneousSelfDualNewtonSystem P o q γ (homogeneousSelfDualMean q) d) (hθ : θ ≤ 1) :
    let R (p : HomogeneousSelfDualPoint m n) :=
      ‖toLp 2 (pathFollowingResidual (hsdAugmentedPrimal p) (homogeneousSelfDualSkewSlack p))‖
    R (homogeneousSelfDualRay q d θ) ≤ (1 - θ) * R q +
      θ ^ 2 * ‖toLp 2 (fun i ↦ hsdAugmentedPrimal d i * homogeneousSelfDualSkewSlack d i)‖ := by
  simpa only [hsdAugmentedPrimal_ray, hsdAugmentedSlack_ray, auxNewtonDirection] using
    pathFollowingResidual_step_norm_le (auxNewtonDirection_spec hd) hθ

private theorem hsdScaledProduct_bound {P : LinearProgram m n}
    {o : HomogeneousSelfDualOffsets m n} {q d : HomogeneousSelfDualPoint m n} {γ : ℝ}
    (hq : q ∈ homogeneousSelfDualInterior P o)
    (hd : homogeneousSelfDualNewtonSystem P o q γ (homogeneousSelfDualMean q) d) :
    ‖toLp 2 (fun i ↦ hsdAugmentedPrimal d i * homogeneousSelfDualSkewSlack d i)‖ ≤
      Real.sqrt 2 / 4 * ‖toLp 2 (scaledDirectionResidual γ (homogeneousSelfDualMean q)
        (hsdAugmentedPrimal q) (homogeneousSelfDualSkewSlack q))‖ ^ 2 := by
  simpa only [pathFollowingMean_hsd, auxNewtonDirection] using
    (auxNewtonDirection_spec hd).product_norm_le (hsdAugmentedPrimal_pos hq)
      (hsdAugmentedSlack_pos hq)

omit [Fintype m] in
private theorem hsd_sum_product_mean (q : HomogeneousSelfDualPoint m n) :
    ∑ i, hsdAugmentedPrimal q i * homogeneousSelfDualSkewSlack q i =
      (Fintype.card (n ⊕ Unit) : ℝ) * homogeneousSelfDualMean q := by
  rw [← pathFollowingMean_hsd]
  change _ = (Fintype.card (n ⊕ Unit) : ℝ) * ((_ : ℝ) / (Fintype.card (n ⊕ Unit) : ℝ))
  rw [mul_div_cancel₀ _ (by positivity)]
  rfl

/-- The full homogeneous corrector returns from the half neighborhood to
the quarter neighborhood and preserves the mean complementarity. -/
theorem homogeneousSelfDualCorrector_mem {P : LinearProgram m n}
    {o : HomogeneousSelfDualOffsets m n} {q d : HomogeneousSelfDualPoint m n}
    (hq : q ∈ homogeneousCentralNeighborhood P o (1 / 2))
    (hd : homogeneousSelfDualNewtonSystem P o q 1 (homogeneousSelfDualMean q) d) :
    homogeneousSelfDualRay q d 1 ∈ homogeneousCentralNeighborhood P o (1 / 4) ∧
      homogeneousSelfDualMean (homogeneousSelfDualRay q d 1) = homogeneousSelfDualMean q := by
  let μ := homogeneousSelfDualMean q
  let R := ‖toLp 2 (fun i ↦ hsdAugmentedPrimal d i * homogeneousSelfDualSkewSlack d i)‖
  let r := fun p : HomogeneousSelfDualPoint m n ↦
    ‖toLp 2 (pathFollowingResidual (hsdAugmentedPrimal p) (homogeneousSelfDualSkewSlack p))‖
  have hμ := hsd_mean_pos hq.1
  have hr : r q ≤ (1 / 2) * μ := (homogeneousCentralNeighborhood_iff_norm (by norm_num)).mp hq |>.2
  have hscaled := (lemma_4_15 (hsdAugmentedPrimal q) (homogeneousSelfDualSkewSlack q) (η := 1 / 2)
      (hsdAugmentedPrimal_pos hq.1) (hsdAugmentedSlack_pos hq.1) hμ (hsd_sum_product_mean q)).2.1
      (by norm_num) (by norm_num) (by
        change ‖toLp 2 (pathFollowingResidual (hsdAugmentedPrimal q)
          (homogeneousSelfDualSkewSlack q))‖ ≤ (1 / 2) * homogeneousSelfDualMean q at hr
        have he : pathFollowingResidual (hsdAugmentedPrimal q) (homogeneousSelfDualSkewSlack q) =
            fun i ↦ hsdAugmentedPrimal q i * homogeneousSelfDualSkewSlack q i -
              homogeneousSelfDualMean q := by
          funext i
          change _ - pathFollowingMean _ _ = _
          rw [pathFollowingMean_hsd]
        exact he ▸ hr)
  have hR : R ≤ μ / 4 := by
    have hrad := (hsdScaledProduct_bound hq.1 hd).trans
      (mul_le_mul_of_nonneg_left hscaled (by positivity))
    have hsqrt : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have hmul := mul_le_mul_of_nonneg_right hsqrt hμ.le
    change R ≤ _ at hrad
    norm_num at hrad
    linarith only [hrad, hmul]
  have hm (t : ℝ) : homogeneousSelfDualMean (homogeneousSelfDualRay q d t) = μ := by
    rw [(homogeneousSelfDualRay_mean_residual hd t).1]
    dsimp [μ]
    ring
  have hseg (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      0 < homogeneousSelfDualMean (homogeneousSelfDualRay q d t) ∧
        r (homogeneousSelfDualRay q d t) ≤ (1 / 2) * homogeneousSelfDualMean
          (homogeneousSelfDualRay q d t) := by
    rw [hm]
    refine ⟨hμ, ?_⟩
    have hbound : r (homogeneousSelfDualRay q d t) ≤ (1 - t) * r q + t ^ 2 * R :=
      hsd_residual_ray_bound hd ht.2
    have h₁ := mul_le_mul_of_nonneg_left hr (sub_nonneg.mpr ht.2)
    have h₂ := mul_le_mul_of_nonneg_left hR (sq_nonneg t)
    have ht₂ : t ^ 2 ≤ t := by nlinarith only [mul_nonneg ht.1 (sub_nonneg.mpr ht.2)]
    have ht₃ := mul_le_mul_of_nonneg_right ht₂ (show 0 ≤ μ from hμ.le)
    nlinarith only [hbound, h₁, h₂, ht₃, mul_nonneg ht.1 hμ.le]
  refine ⟨(homogeneousCentralNeighborhood_iff_norm (by norm_num)).mpr ⟨?_, ?_⟩, hm 1⟩
  · exact homogeneousSelfDualRay_interior_of_segment hq.1 hd.1 (by norm_num) zero_le_one hseg
  · have hh : r (homogeneousSelfDualRay q d 1) ≤ (1 - (1 : ℝ)) * r q + (1 : ℝ) ^ 2 * R :=
      hsd_residual_ray_bound hd le_rfl
    change r (homogeneousSelfDualRay q d 1) ≤ _
    rw [hm]
    simp only [sub_self, zero_mul, one_pow, one_mul, zero_add] at hh
    exact hh.trans (by simpa [div_eq_mul_inv, mul_comm] using hR)

/-- The uniform predictor fraction is positive and strictly less than one
for the augmented homogeneous system. -/
theorem homogeneousPredictorUniformStep_mem (n : Type*) [Fintype n] :
    predictorCorrectorUniformStep (Fintype.card (n ⊕ Unit)) ∈ Ioo (0 : ℝ) 1 := by
  let N : ℝ := Fintype.card (n ⊕ Unit)
  have hN : 0 < N := by positivity
  have hs : 1 < Real.sqrt (1 + 4 * Real.sqrt 2 * N) := by
    apply (Real.lt_sqrt (by norm_num)).2
    have hpos := mul_pos (mul_pos (by norm_num : (0 : ℝ) < 4)
      (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))) hN
    nlinarith only [hpos]
  have hden : 0 < 1 + Real.sqrt (1 + 4 * Real.sqrt 2 * N) := by linarith only [hs]
  exact ⟨div_pos (by norm_num) hden, (div_lt_one hden).2 (by linarith only [hs])⟩

private theorem homogeneousPredictorUniformStep_le_bound {P : LinearProgram m n}
    {o : HomogeneousSelfDualOffsets m n} {q d : HomogeneousSelfDualPoint m n}
    (hq : q ∈ homogeneousSelfDualInterior P o)
    (hd : homogeneousSelfDualNewtonSystem P o q 0 (homogeneousSelfDualMean q) d) :
    predictorCorrectorUniformStep (Fintype.card (n ⊕ Unit)) ≤
      predictorCorrectorStepBound (1 / 4) (homogeneousSelfDualMean q)
        ‖toLp 2 (fun i ↦ hsdAugmentedPrimal d i * homogeneousSelfDualSkewSlack d i)‖ := by
  let N : ℝ := Fintype.card (n ⊕ Unit)
  let μ := homogeneousSelfDualMean q
  let R := ‖toLp 2 (fun i ↦ hsdAugmentedPrimal d i * homogeneousSelfDualSkewSlack d i)‖
  have hμ := hsd_mean_pos hq
  have hr := (lemma_4_15 (hsdAugmentedPrimal q) (homogeneousSelfDualSkewSlack q) (η := 1 / 4)
    (hsdAugmentedPrimal_pos hq) (hsdAugmentedSlack_pos hq) hμ (hsd_sum_product_mean q)).1
  have hR := hsdScaledProduct_bound hq hd
  rw [hr] at hR
  change R ≤ Real.sqrt 2 / 4 * (N * μ) at hR
  have hrat : 4 * R / ((1 / 4) * μ) ≤ 4 * Real.sqrt 2 * N :=
    (div_le_iff₀ (by positivity : (0 : ℝ) < (1 / 4) * μ)).2 (by nlinarith only [hR])
  have hz := Real.sqrt_le_sqrt (add_le_add_right hrat 1)
  change 2 / (1 + Real.sqrt (1 + 4 * Real.sqrt 2 * N)) ≤
    2 / (1 + Real.sqrt (1 + 4 * R / ((1 / 4) * μ)))
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (add_le_add_right hz 1)

/-- A damped homogeneous predictor step of at most the uniform fraction
lies in the half neighborhood and reduces the mean by its affine factor. -/
theorem homogeneousSelfDualPredictor_mem {P : LinearProgram m n}
    {o : HomogeneousSelfDualOffsets m n} {q d : HomogeneousSelfDualPoint m n} {θ : ℝ}
    (hq : q ∈ homogeneousCentralNeighborhood P o (1 / 4))
    (hd : homogeneousSelfDualNewtonSystem P o q 0 (homogeneousSelfDualMean q) d)
    (hθ : θ ∈ Icc 0 (predictorCorrectorUniformStep (Fintype.card (n ⊕ Unit)))) :
    homogeneousSelfDualRay q d θ ∈ homogeneousCentralNeighborhood P o (1 / 2) ∧
      homogeneousSelfDualMean (homogeneousSelfDualRay q d θ) =
        (1 - θ) * homogeneousSelfDualMean q := by
  let μ := homogeneousSelfDualMean q
  let R := ‖toLp 2 (fun i ↦ hsdAugmentedPrimal d i * homogeneousSelfDualSkewSlack d i)‖
  let r := fun p : HomogeneousSelfDualPoint m n ↦
    ‖toLp 2 (pathFollowingResidual (hsdAugmentedPrimal p) (homogeneousSelfDualSkewSlack p))‖
  have hμ := hsd_mean_pos hq.1
  have hr : r q ≤ (1 / 4) * μ := (homogeneousCentralNeighborhood_iff_norm (by norm_num)).mp hq |>.2
  have hθroot := hθ.2.trans (homogeneousPredictorUniformStep_le_bound hq.1 hd)
  have hθ₁ := hθ.2.trans_lt (homogeneousPredictorUniformStep_mem n).2
  have hm (t : ℝ) : homogeneousSelfDualMean (homogeneousSelfDualRay q d t) = (1 - t) * μ := by
    simpa only [zero_mul, mul_zero, add_zero] using (homogeneousSelfDualRay_mean_residual hd t).1
  have hseg (t : ℝ) (ht : t ∈ Icc 0 θ) :
      0 < homogeneousSelfDualMean (homogeneousSelfDualRay q d t) ∧
        r (homogeneousSelfDualRay q d t) ≤ (1 / 2) * homogeneousSelfDualMean
          (homogeneousSelfDualRay q d t) := by
    rw [hm]
    have ht₁ := ht.2.trans_lt hθ₁
    refine ⟨mul_pos (sub_pos.mpr ht₁) hμ, ?_⟩
    have hbound : r (homogeneousSelfDualRay q d t) ≤ (1 - t) * r q + t ^ 2 * R :=
      hsd_residual_ray_bound hd ht₁.le
    have hlin := mul_le_mul_of_nonneg_left hr (sub_nonneg.mpr ht₁.le)
    have hquad : t ^ 2 * R ≤ (1 - t) * (1 / 4) * μ :=
      (predictorCorrectorStepBound_spec (by norm_num) hμ (norm_nonneg _)).2.2
        t ⟨ht.1, ht.2.trans hθroot⟩
    linarith only [hbound, hlin, hquad]
  exact ⟨(homogeneousCentralNeighborhood_iff_norm (by norm_num)).mpr
    ⟨homogeneousSelfDualRay_interior_of_segment hq.1 hd.1 (by norm_num) hθ.1 hseg,
      (hseg θ ⟨hθ.1, le_rfl⟩).2⟩, hm θ⟩

end Ye
