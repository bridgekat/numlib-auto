/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter05.Section03.RationalHomogeneousPredictor

/-!
# Ye, Section 5.3.2: Affine rounding in the homogeneous neighborhood

A bit-complexity version of the homogeneous algorithm of Section 5.3.2 of [ye1997interior] rounds
each iterate. This module shows that a relative perturbation of the positive blocks that keeps the
affine equations of (HSDP) keeps the iterate in $\mathcal{N}(1/4)$, after a corrector that lands in
$\mathcal{N}(3/16)$.

## Main results

* `Ye.homogeneousRoundedPredictorCorrectorStep`: a predictor–corrector step followed by an affine
  rounding stays in $\mathcal{N}(1/4)$ and keeps half of the decrease of $\theta$.
-/

open Matrix Set WithLp

namespace Ye

variable {m n : Type*} [Fintype m] [Fintype n]

omit [Fintype m] [Fintype n] in
/-- Relative perturbation of the two augmented positive blocks of a homogeneous point. -/
def HomogeneousRelativePerturbation (ε : ℝ) (q v : HomogeneousSelfDualPoint m n) : Prop :=
  (∀ i, |hsdAugmentedPrimal v i - hsdAugmentedPrimal q i| ≤ ε * hsdAugmentedPrimal q i) ∧
  (∀ i, |homogeneousSelfDualSkewSlack v i - homogeneousSelfDualSkewSlack q i| ≤
    ε * homogeneousSelfDualSkewSlack q i)

private theorem relative_product_bound {a b a' b' ε : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hε : 0 ≤ ε) (hε' : ε < 1)
    (ha' : |a' - a| ≤ ε * a) (hb' : |b' - b| ≤ ε * b) :
    |a' * b' - a * b| ≤ 3 * ε * (a * b) := by
  have ha₀ : 0 < a' := lt_of_lt_of_le (mul_pos (sub_pos.mpr hε') ha)
    (by linarith only [(abs_le.mp ha').1])
  have ht : |a'| ≤ (1 + ε) * a := by
    rw [abs_of_pos ha₀]
    linarith only [(abs_le.mp ha').2]
  calc
    _ = |a' * (b' - b) + (a' - a) * b| := by congr 1; ring
    _ ≤ |a' * (b' - b)| + |(a' - a) * b| := abs_add_le ..
    _ ≤ ((1 + ε) * a) * (ε * b) + (ε * a) * b := by
      rw [abs_mul, abs_mul, abs_of_pos hb]
      exact add_le_add (mul_le_mul ht hb' (abs_nonneg _) (by positivity))
        (mul_le_mul_of_nonneg_right ha' hb.le)
    _ ≤ _ := by
      have h := mul_nonneg (mul_nonneg (mul_nonneg hε ha.le) hb.le) (sub_nonneg.mpr hε'.le)
      nlinarith only [h]

private theorem norm_toLp_two_le_card_mul {ι : Type*} [Fintype ι] [Nonempty ι]
    (u : ι → ℝ) {B : ℝ} (hB : 0 ≤ B) (hu : ∀ i, |u i| ≤ B) :
    ‖toLp 2 u‖ ≤ (Fintype.card ι : ℝ) * B := by
  have hN : 1 ≤ (Fintype.card ι : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := ι)
  rw [PiLp.norm_eq_of_L2]
  apply (Real.sqrt_le_left (by positivity)).2
  calc
    _ ≤ ∑ _i : ι, B ^ 2 := Finset.sum_le_sum fun i _ ↦ by
      simpa only [Real.norm_eq_abs, PiLp.toLp_apply] using
        pow_le_pow_left₀ (abs_nonneg (u i)) (hu i) 2
    _ = (Fintype.card ι : ℝ) * B ^ 2 := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ ((Fintype.card ι : ℝ) * B) ^ 2 := by
      nlinarith only [mul_nonneg
        (mul_nonneg (sub_nonneg.mpr hN) (Nat.cast_nonneg (α := ℝ) (Fintype.card ι))) (sq_nonneg B)]

omit [Fintype m] in
private theorem homogeneousSelfDualMean_eq_augmentedSum (q : HomogeneousSelfDualPoint m n) :
    homogeneousSelfDualMean q =
      (∑ i, hsdAugmentedPrimal q i * homogeneousSelfDualSkewSlack q i) /
        (Fintype.card (n ⊕ Unit) : ℝ) := by
  rw [← pathFollowingMean_hsd]
  rfl

private theorem homogeneousRoundingMean_pos {P : LinearProgram m n}
    {o : HomogeneousSelfDualOffsets m n} {q : HomogeneousSelfDualPoint m n}
    (hq : q ∈ homogeneousSelfDualInterior P o) : 0 < homogeneousSelfDualMean q := by
  rw [homogeneousSelfDualMean_eq_augmentedSum]
  exact div_pos (Finset.sum_pos (fun i _ ↦
    mul_pos (hsdAugmentedPrimal_pos hq i) (hsdAugmentedSlack_pos hq i)) Finset.univ_nonempty)
    (by positivity)

private theorem homogeneousMean_eq_theta_of_interior {P : LinearProgram m n}
    {q : HomogeneousSelfDualPoint m n}
    (hq : q ∈ homogeneousSelfDualInterior P (homogeneousSelfDualOffsets P 1 0 1)) :
    homogeneousSelfDualMean q = q.theta :=
  homogeneousSelfDualMean_eq_theta_of_unitStart
    ⟨hq.1, fun i ↦ (hq.2.1 i).le, hq.2.2.1.le, fun i ↦ (hq.2.2.2.1 i).le, hq.2.2.2.2.le⟩

/-- Exact affine feasibility and relative perturbation of the positive blocks retain the
quarter neighborhood after a corrector with radius three sixteenths. The artificial
coordinate changes by at most three times the coordinate tolerance. -/
theorem homogeneousCentralNeighborhood_of_relativePerturbation {P : LinearProgram m n}
    {q v : HomogeneousSelfDualPoint m n} {ε : ℝ}
    (hq : q ∈ homogeneousCentralNeighborhood P (homogeneousSelfDualOffsets P 1 0 1) (3 / 16))
    (hv : homogeneousSelfDualAffine P (homogeneousSelfDualOffsets P 1 0 1) v
      (-(homogeneousSelfDualOffsets P 1 0 1).gap))
    (hε : 0 ≤ ε) (hεN : ε * (Fintype.card (n ⊕ Unit) : ℝ) ≤ 1 / 256)
    (hrel : HomogeneousRelativePerturbation ε q v) :
    v ∈ homogeneousCentralNeighborhood P (homogeneousSelfDualOffsets P 1 0 1) (1 / 4) ∧
      |v.theta - q.theta| ≤ 3 * ε * q.theta := by
  let N : ℝ := Fintype.card (n ⊕ Unit)
  have hN : 1 ≤ N := by
    change (1 : ℝ) ≤ (Fintype.card (n ⊕ Unit) : ℝ)
    exact_mod_cast Nat.succ_le_of_lt (Fintype.card_pos (α := n ⊕ Unit))
  have hN₀ : 0 < N := zero_lt_one.trans_le hN
  have hε' : ε ≤ 1 / 256 := by
    have hh := mul_le_mul_of_nonneg_left hN hε
    change ε * N ≤ 1 / 256 at hεN
    linarith only [hh, hεN]
  have hε₁ : ε < 1 := by linarith only [hε']
  have hvx (i : n ⊕ Unit) : 0 < hsdAugmentedPrimal v i :=
    (mul_pos (sub_pos.mpr hε₁) (hsdAugmentedPrimal_pos hq.1 i)).trans_le
      (by linarith only [(abs_le.mp (hrel.1 i)).1])
  have hvs (i : n ⊕ Unit) : 0 < homogeneousSelfDualSkewSlack v i :=
    (mul_pos (sub_pos.mpr hε₁) (hsdAugmentedSlack_pos hq.1 i)).trans_le
      (by linarith only [(abs_le.mp (hrel.2 i)).1])
  have hvInt : v ∈ homogeneousSelfDualInterior P (homogeneousSelfDualOffsets P 1 0 1) :=
    ⟨hv, fun i ↦ hvx (.inl i), hvx (.inr ()), fun i ↦ hvs (.inl i), hvs (.inr ())⟩
  let w (p : HomogeneousSelfDualPoint m n) (i : n ⊕ Unit) :=
    hsdAugmentedPrimal p i * homogeneousSelfDualSkewSlack p i
  let μ := homogeneousSelfDualMean q
  have hμSum (p : HomogeneousSelfDualPoint m n) :
      homogeneousSelfDualMean p = (∑ i, w p i) / N :=
    homogeneousSelfDualMean_eq_augmentedSum p
  have hμ : 0 < μ := homogeneousRoundingMean_pos hq.1
  have hdiff (i : n ⊕ Unit) : |w v i - w q i| ≤ 3 * ε * w q i :=
    relative_product_bound (hsdAugmentedPrimal_pos hq.1 i) (hsdAugmentedSlack_pos hq.1 i)
      hε hε₁ (hrel.1 i) (hrel.2 i)
  have hmean : |homogeneousSelfDualMean v - μ| ≤ 3 * ε * μ := by
    change |homogeneousSelfDualMean v - homogeneousSelfDualMean q| ≤
      3 * ε * homogeneousSelfDualMean q
    rw [hμSum, hμSum, ← sub_div, ← Finset.sum_sub_distrib, abs_div, abs_of_pos hN₀,
      ← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hN₀.le
    rw [Finset.mul_sum]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ hdiff i)
  let R (p : HomogeneousSelfDualPoint m n) :=
    pathFollowingResidual (hsdAugmentedPrimal p) (homogeneousSelfDualSkewSlack p)
  have hR (p : HomogeneousSelfDualPoint m n) (i : n ⊕ Unit) :
      R p i = w p i - homogeneousSelfDualMean p := by
    simp only [R, w, pathFollowingResidual, pathFollowingMean_hsd]
  have hRq : ‖toLp 2 (R q)‖ ≤ (3 / 16) * μ :=
    ((homogeneousCentralNeighborhood_iff_norm (by norm_num)).1 hq).2
  have hwq (i : n ⊕ Unit) : w q i ≤ (19 / 16) * μ := by
    have hri : |R q i| ≤ ‖toLp 2 (R q)‖ := by
      simpa only [Real.norm_eq_abs, PiLp.toLp_apply] using PiLp.norm_apply_le (toLp 2 (R q)) i
    have hu := (abs_le.mp (hri.trans hRq)).2
    change R q i ≤ _ at hu
    rw [hR] at hu
    change w q i - μ ≤ _ at hu
    linarith only [hu]
  have hRdiff (i : n ⊕ Unit) : |(R v - R q) i| ≤ 7 * ε * μ := by
    rw [Pi.sub_apply, hR, hR]
    change |(w v i - homogeneousSelfDualMean v) - (w q i - μ)| ≤ _
    rw [show (w v i - homogeneousSelfDualMean v) - (w q i - μ) =
      (w v i - w q i) - (homogeneousSelfDualMean v - μ) by ring]
    have hh := add_le_add
      ((hdiff i).trans (mul_le_mul_of_nonneg_left (hwq i) (by positivity))) hmean
    have htriangle : |(w v i - w q i) - (homogeneousSelfDualMean v - μ)| ≤
        |w v i - w q i| + |homogeneousSelfDualMean v - μ| := by
      simpa only [sub_eq_add_neg, abs_neg] using abs_add_le
        (w v i - w q i) (-(homogeneousSelfDualMean v - μ))
    linarith only [htriangle, hh, mul_nonneg hε hμ.le]
  have hnorm : ‖toLp 2 (R v)‖ ≤ (3 / 16) * μ + N * (7 * ε * μ) := by
    have he : toLp 2 (R v) = toLp 2 (R q) + toLp 2 (R v - R q) := by
      rw [← WithLp.toLp_add, add_sub_cancel]
    rw [he]
    exact (norm_add_le _ _).trans
      (add_le_add hRq (norm_toLp_two_le_card_mul _ (by positivity) hRdiff))
  have hθ := (abs_le.mp hmean).1
  have hϱ := mul_le_mul_of_nonneg_right hε' hμ.le
  have hδ := mul_le_mul_of_nonneg_right hεN hμ.le
  refine ⟨(homogeneousCentralNeighborhood_iff_norm (by norm_num)).2 ⟨hvInt, ?_⟩, ?_⟩
  · change ‖toLp 2 (R v)‖ ≤ _
    change ε * N * μ ≤ _ at hδ
    nlinarith only [hnorm, hθ, hϱ, hδ, hμ.le]
  · rwa [homogeneousMean_eq_theta_of_interior hvInt,
      show μ = q.theta from homogeneousMean_eq_theta_of_interior hq.1] at hmean

/-- Retaining the sharp coefficient in the quadratic Newton bound puts the full
corrector inside the three-sixteenths neighborhood, with the same complementarity mean. -/
theorem homogeneousSelfDualCorrector_mem_buffer {P : LinearProgram m n}
    {o : HomogeneousSelfDualOffsets m n} {q d : HomogeneousSelfDualPoint m n}
    (hq : q ∈ homogeneousCentralNeighborhood P o (1 / 2))
    (hd : homogeneousSelfDualNewtonSystem P o q 1 (homogeneousSelfDualMean q) d) :
    homogeneousSelfDualRay q d 1 ∈ homogeneousCentralNeighborhood P o (3 / 16) ∧
      homogeneousSelfDualMean (homogeneousSelfDualRay q d 1) = homogeneousSelfDualMean q := by
  let x := hsdAugmentedPrimal q
  let s := homogeneousSelfDualSkewSlack q
  let dx := hsdAugmentedPrimal d
  let ds := homogeneousSelfDualSkewSlack d
  let μ := homogeneousSelfDualMean q
  let B : Matrix Unit (n ⊕ Unit) ℝ := fun _ i ↦ ds i
  let v : PrimalDualAnalyticNewtonDirections Unit (n ⊕ Unit) := ⟨dx, -1, ds⟩
  have hv : IsSymmetricNewtonDirection B x s (1 * pathFollowingMean x s) v := by
    refine ⟨?_, ?_, ?_⟩
    · intro i
      change s i * dx i + x i * ds i = 1 * pathFollowingMean x s - x i * s i
      change s i * dx i + x i * ds i =
        1 * pathFollowingMean (hsdAugmentedPrimal q) (homogeneousSelfDualSkewSlack q) - _
      rw [pathFollowingMean_hsd, add_comm]
      cases i with
      | inl i => exact hd.2.1 i
      | inr _ => exact hd.2.2
    · funext i
      change ds ⬝ᵥ dx = 0
      rw [dotProduct_comm]
      simpa [dx, ds, hsdAugmentedPrimal, homogeneousSelfDualSkewSlack, dotProduct,
        Fintype.sum_sum_type] using homogeneousSelfDualDirection_orthogonal hd.1
    · funext i
      change ds i = -∑ _j : Unit, ds i * (-1 : ℝ)
      simp
  have hx : ∀ i, 0 < x i := hsdAugmentedPrimal_pos hq.1
  have hs : ∀ i, 0 < s i := hsdAugmentedSlack_pos hq.1
  have hμ := homogeneousRoundingMean_pos hq.1
  have hsum : ∑ i, x i * s i = (Fintype.card (n ⊕ Unit) : ℝ) * μ := by
    dsimp only [μ]
    rw [homogeneousSelfDualMean_eq_augmentedSum, mul_div_cancel₀ _ (by positivity)]
  have hr : ‖toLp 2 (fun i ↦ x i * s i - μ)‖ ≤ (1 / 2) * μ := by
    have he : (fun i ↦ x i * s i - μ) = pathFollowingResidual
        (hsdAugmentedPrimal q) (homogeneousSelfDualSkewSlack q) := by
      funext i
      simp only [pathFollowingResidual, pathFollowingMean_hsd, x, s, μ]
    rw [he]
    exact ((homogeneousCentralNeighborhood_iff_norm (by norm_num)).1 hq).2
  have hscaled := (lemma_4_15 x s (η := 1 / 2) hx hs hμ hsum).2.1
    (by norm_num) (by norm_num) hr
  have hprod : ‖toLp 2 (fun i ↦ dx i * ds i)‖ ≤
      Real.sqrt 2 / 4 * ‖toLp 2 (scaledDirectionResidual 1 μ x s)‖ ^ 2 := by
    simpa only [v, x, s, pathFollowingMean_hsd] using hv.product_norm_le hx hs
  have hprod' : ‖toLp 2 (fun i ↦ dx i * ds i)‖ ≤ (3 / 16) * μ := by
    have h := hprod.trans (mul_le_mul_of_nonneg_left hscaled (by positivity))
    have hsqrt : Real.sqrt 2 ≤ 3 / 2 := (Real.sqrt_le_left (by norm_num)).2 (by norm_num)
    have hu := mul_le_mul_of_nonneg_right hsqrt hμ.le
    norm_num at h
    nlinarith only [h, hu]
  have hbase := homogeneousSelfDualCorrector_mem hq hd
  refine ⟨(homogeneousCentralNeighborhood_iff_norm (by norm_num)).2 ⟨hbase.1.1, ?_⟩, hbase.2⟩
  rw [(homogeneousSelfDualRay_mean_residual hd 1).2, hbase.2, sub_self, zero_smul, one_pow,
    one_smul, zero_add]
  exact hprod'

/-- The rational perturbation tolerance at the safe rational predictor fraction. -/
def homogeneousRoundingTolerance (N : ℕ) : ℚ :=
  homogeneousRationalPredictorFraction N / (256 * (N : ℚ))

/-- A safe rational predictor and full corrector can be followed by an exact affine
rounding within the prescribed relative tolerance. The rounded point is again in the
quarter neighborhood and retains at least half the predictor's artificial-scale decrease. -/
theorem homogeneousRoundedPredictorCorrectorStep {P : LinearProgram m n}
    {q u v : HomogeneousSelfDualPoint m n}
    (hq : q ∈ homogeneousCentralNeighborhood P (homogeneousSelfDualOffsets P 1 0 1) (1 / 4))
    (hstep : IsHomogeneousFractionPredictorCorrectorStep P (homogeneousSelfDualOffsets P 1 0 1)
      (homogeneousRationalPredictorFraction (Fintype.card (n ⊕ Unit))) q u)
    (hv : homogeneousSelfDualAffine P (homogeneousSelfDualOffsets P 1 0 1) v
      (-(homogeneousSelfDualOffsets P 1 0 1).gap))
    (hr : HomogeneousRelativePerturbation (homogeneousRoundingTolerance
      (Fintype.card (n ⊕ Unit))) u v) :
    v ∈ homogeneousCentralNeighborhood P (homogeneousSelfDualOffsets P 1 0 1) (1 / 4) ∧
      v.theta ≤ (1 - (homogeneousRationalPredictorFraction (Fintype.card (n ⊕ Unit)) : ℝ) / 2) *
        q.theta := by
  let N := Fintype.card (n ⊕ Unit)
  let a : ℝ := homogeneousRationalPredictorFraction N
  let ε : ℝ := homogeneousRoundingTolerance N
  have hN : 1 ≤ N := Fintype.card_pos
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN₀ : 0 < (N : ℝ) := zero_lt_one.trans_le hN'
  have hspec := homogeneousRationalPredictorFraction_spec hN
  have ha : a ∈ Icc 0 (predictorCorrectorUniformStep N) := ⟨hspec.1.le, hspec.2.1⟩
  have ha₁ : a ≤ 1 := ha.2.trans (homogeneousPredictorUniformStep_mem n).2.le
  have hε : ε = a / (256 * (N : ℝ)) := by
    simp only [ε, a, homogeneousRoundingTolerance, Rat.cast_div, Rat.cast_mul, Rat.cast_ofNat,
      Rat.cast_natCast]
  have hε₀ : 0 ≤ ε := hε ▸ div_nonneg ha.1 (by positivity)
  have hεN : ε * (N : ℝ) = a / 256 := by
    rw [hε]
    field_simp [hN₀.ne']
  have hεN' : ε * (N : ℝ) ≤ 1 / 256 := by linarith only [hεN, ha₁]
  have hsmall : 3 * ε ≤ a / 2 := by
    have h := mul_le_mul_of_nonneg_left hN' hε₀
    linarith only [h, hεN, ha.1]
  have hu : u ∈ homogeneousCentralNeighborhood P (homogeneousSelfDualOffsets P 1 0 1)
      (3 / 16) := by
    obtain ⟨_, _, hp, _, he, rfl⟩ := hstep
    exact (homogeneousSelfDualCorrector_mem_buffer hp he).1
  have hθ := hstep.mean_eq hq ha
  rw [homogeneousMean_eq_theta_of_interior hu.1, homogeneousMean_eq_theta_of_interior hq.1] at hθ
  have hqθ : 0 ≤ q.theta := by
    rw [← homogeneousMean_eq_theta_of_interior hq.1]
    exact (homogeneousRoundingMean_pos hq.1).le
  have huθ : u.theta ≤ q.theta := by
    rw [hθ]
    nlinarith only [mul_nonneg ha.1 hqθ]
  obtain ⟨hv', hδ⟩ :=
    homogeneousCentralNeighborhood_of_relativePerturbation hu hv hε₀ hεN' hr
  refine ⟨hv', ?_⟩
  have hcost := (mul_le_mul_of_nonneg_left huθ (by positivity : 0 ≤ 3 * ε)).trans
    (mul_le_mul_of_nonneg_right hsmall hqθ)
  change v.theta ≤ (1 - a / 2) * q.theta
  linarith only [(abs_le.mp hδ).2, hθ, hcost]

end Ye
