/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter05.Section03.HomogeneousAffineRounding

/-!
# Ye, Section 5.3.2: Absolute precision for homogeneous rounding

Above a target value of $\theta$, the positive coordinates of an iterate of the homogeneous
algorithm of Section 5.3.2 of [ye1997interior] have a common upper bound and a lower bound
proportional to $\theta$, so a uniform absolute rounding precision suffices.

## Main results

* `Ye.homogeneousRoundedPredictorCorrectorStep_of_absoluteError`: an absolute coordinate tolerance
  keeps the iterate in the neighborhood.
-/

open Matrix Set WithLp

namespace Ye

variable {m n : Type*} [Fintype m] [Fintype n]

private theorem hsdFeasible_of_interior {P : LinearProgram m n} {o : HomogeneousSelfDualOffsets m n}
    {q : HomogeneousSelfDualPoint m n} (hq : q ∈ homogeneousSelfDualInterior P o) :
    q ∈ homogeneousSelfDualLP P o :=
  ⟨hq.1, fun i ↦ (hq.2.1 i).le, hq.2.2.1.le, fun i ↦ (hq.2.2.2.1 i).le, hq.2.2.2.2.le⟩

private theorem normalization_sum_augmented {P : LinearProgram m n}
    {q : HomogeneousSelfDualPoint m n}
    (hq : q ∈ homogeneousSelfDualLP P (homogeneousSelfDualOffsets P 1 0 1)) :
    (∑ i, (hsdAugmentedPrimal q i + homogeneousSelfDualSkewSlack q i)) =
      (Fintype.card (n ⊕ Unit) : ℝ) * (1 + q.theta) := by
  have h := homogeneousSelfDual_normalization hq
  rw [homogeneousSelfDualOffsets_unitStart] at h
  simp only [hsdAugmentedPrimal, homogeneousSelfDualSkewSlack, Fintype.sum_sum_type,
    Sum.elim_inl, Sum.elim_inr, Fintype.sum_unique, Finset.sum_add_distrib,
    Fintype.card_sum, Fintype.card_unit, Nat.cast_add, Nat.cast_one]
  simp only [dotProduct, Pi.one_apply, one_mul] at h
  linarith only [h]

/-- Above the unit-start normalization, each augmented positive coordinate has a common
upper bound and a lower bound proportional to the artificial coordinate. -/
theorem homogeneousCentralNeighborhood_augmentedCoordinateBounds {P : LinearProgram m n}
    {q : HomogeneousSelfDualPoint m n} {η : ℝ} (hη : 0 ≤ η) (hη₁ : η ≤ 1 / 2)
    (hq : q ∈ homogeneousCentralNeighborhood P (homogeneousSelfDualOffsets P 1 0 1) η)
    (hθ : q.theta ≤ 1) (i : n ⊕ Unit) :
    let N : ℝ := Fintype.card (n ⊕ Unit)
    (q.theta / (4 * N) ≤ hsdAugmentedPrimal q i ∧ hsdAugmentedPrimal q i ≤ 2 * N) ∧
    (q.theta / (4 * N) ≤ homogeneousSelfDualSkewSlack q i ∧
      homogeneousSelfDualSkewSlack q i ≤ 2 * N) := by
  intro N
  have hN : 0 < N := by dsimp only [N]; positivity
  have hq' := hsdFeasible_of_interior hq.1
  have hmean := homogeneousSelfDualMean_eq_theta_of_unitStart hq'
  have hx (j : n ⊕ Unit) := hsdAugmentedPrimal_pos hq.1 j
  have hs (j : n ⊕ Unit) := hsdAugmentedSlack_pos hq.1 j
  have hprod : 0 < q.theta := by
    rw [← hmean, ← pathFollowingMean_hsd]
    exact div_pos (Finset.sum_pos (fun j _ ↦ mul_pos (hx j) (hs j)) Finset.univ_nonempty) hN
  have hsum := normalization_sum_augmented hq'
  have hu : hsdAugmentedPrimal q i + homogeneousSelfDualSkewSlack q i ≤ 2 * N := by
    calc
      _ ≤ ∑ j, (hsdAugmentedPrimal q j + homogeneousSelfDualSkewSlack q j) :=
        Finset.single_le_sum (fun j _ ↦ add_nonneg (hx j).le (hs j).le) (Finset.mem_univ i)
      _ = N * (1 + q.theta) := hsum
      _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left hθ hN.le]
  have hxHi : hsdAugmentedPrimal q i ≤ 2 * N := by linarith only [hu, (hs i).le]
  have hsHi : homogeneousSelfDualSkewSlack q i ≤ 2 * N := by linarith only [hu, (hx i).le]
  have hr := ((homogeneousCentralNeighborhood_iff_norm hη).1 hq).2
  have hari := PiLp.norm_apply_le
    (toLp 2 (pathFollowingResidual (hsdAugmentedPrimal q) (homogeneousSelfDualSkewSlack q))) i
  have habs : |hsdAugmentedPrimal q i * homogeneousSelfDualSkewSlack q i - q.theta| ≤
      η * q.theta := by
    rw [← hmean, ← pathFollowingMean_hsd]
    simpa only [pathFollowingResidual, PiLp.toLp_apply, Real.norm_eq_abs,
      pathFollowingMean_hsd] using hari.trans hr
  have hprodLo : q.theta / 2 ≤ hsdAugmentedPrimal q i * homogeneousSelfDualSkewSlack q i := by
    linarith only [(abs_le.mp habs).1, mul_le_mul_of_nonneg_right hη₁ hprod.le]
  have hmul : 0 < 4 * N := by positivity
  refine ⟨⟨(div_le_iff₀ hmul).2 ?_, hxHi⟩, (div_le_iff₀ hmul).2 ?_, hsHi⟩
  · have hh := mul_le_mul_of_nonneg_left hsHi (hx i).le
    nlinarith only [hh, hprodLo]
  · have hh := mul_le_mul_of_nonneg_right hxHi (hs i).le
    nlinarith only [hh, hprodLo]

/-- Until the artificial scale reaches the target, a uniform absolute coordinate
tolerance suffices to preserve the central neighborhood and the rounded decrease. -/
theorem homogeneousRoundedPredictorCorrectorStep_of_absoluteError {P : LinearProgram m n}
    {q u v : HomogeneousSelfDualPoint m n} {τ : ℝ}
    (hq : q ∈ homogeneousCentralNeighborhood P (homogeneousSelfDualOffsets P 1 0 1) (1 / 4))
    (hτ : 0 < τ) (hτq : τ ≤ q.theta) (hqθ : q.theta ≤ 1)
    (hstep : IsHomogeneousFractionPredictorCorrectorStep P (homogeneousSelfDualOffsets P 1 0 1)
      (homogeneousRationalPredictorFraction (Fintype.card (n ⊕ Unit))) q u)
    (hv : homogeneousSelfDualAffine P (homogeneousSelfDualOffsets P 1 0 1) v
      (-(homogeneousSelfDualOffsets P 1 0 1).gap))
    (herr : let N := Fintype.card (n ⊕ Unit)
      let E := (homogeneousRoundingTolerance N : ℝ) * (τ / (8 * (N : ℝ)))
      (∀ i, |hsdAugmentedPrimal v i - hsdAugmentedPrimal u i| ≤ E) ∧
      (∀ i, |homogeneousSelfDualSkewSlack v i - homogeneousSelfDualSkewSlack u i| ≤ E)) :
    v ∈ homogeneousCentralNeighborhood P (homogeneousSelfDualOffsets P 1 0 1) (1 / 4) ∧
      v.theta ≤ (1 - (homogeneousRationalPredictorFraction (Fintype.card (n ⊕ Unit)) : ℝ) / 2) *
        q.theta := by
  let N := Fintype.card (n ⊕ Unit)
  let a : ℝ := homogeneousRationalPredictorFraction N
  let ε : ℝ := homogeneousRoundingTolerance N
  have hN : 1 ≤ N := Fintype.card_pos
  have hN' : 0 < (N : ℝ) := by exact_mod_cast (zero_lt_one.trans_le hN)
  have hspec := homogeneousRationalPredictorFraction_spec hN
  have ha : a ∈ Icc 0 (predictorCorrectorUniformStep N) := ⟨hspec.1.le, hspec.2.1⟩
  have haHalf : a ≤ 1 / 2 := by
    change (homogeneousRationalPredictorFraction N : ℝ) ≤ 1 / 2
    simp only [homogeneousRationalPredictorFraction, Rat.cast_div, Rat.cast_one, Rat.cast_mul,
      Rat.cast_add, Rat.cast_ofNat, Rat.cast_natCast]
    apply div_le_div_of_nonneg_left zero_le_one (by norm_num)
    nlinarith only [Nat.cast_nonneg (α := ℝ) (Nat.sqrt N)]
  have hε : 0 ≤ ε := by
    change (0 : ℝ) ≤ (homogeneousRoundingTolerance N : ℝ)
    simp only [homogeneousRoundingTolerance, Rat.cast_div, Rat.cast_mul, Rat.cast_ofNat,
      Rat.cast_natCast]
    exact div_nonneg hspec.1.le (by positivity)
  have hu : u ∈ homogeneousCentralNeighborhood P (homogeneousSelfDualOffsets P 1 0 1)
      (3 / 16) := by
    obtain ⟨_, _, hp, _, he, rfl⟩ := hstep
    exact (homogeneousSelfDualCorrector_mem_buffer hp he).1
  have hθu := hstep.mean_eq hq ha
  rw [homogeneousSelfDualMean_eq_theta_of_unitStart (hsdFeasible_of_interior hu.1),
    homogeneousSelfDualMean_eq_theta_of_unitStart (hsdFeasible_of_interior hq.1)] at hθu
  have hqPos := le_of_lt (hτ.trans_le hτq)
  have huθHi : u.theta ≤ 1 := by
    rw [hθu]
    nlinarith only [mul_nonneg ha.1 hqPos, hqθ]
  have huθLo : τ / 2 ≤ u.theta := by
    rw [hθu]
    nlinarith only [mul_le_mul_of_nonneg_right haHalf hqPos, hτq]
  have hscale : τ / (8 * (N : ℝ)) ≤ u.theta / (4 * (N : ℝ)) := by
    rw [show τ / (8 * (N : ℝ)) = (τ / 2) / (4 * (N : ℝ)) by ring]
    exact div_le_div_of_nonneg_right huθLo (by positivity)
  apply homogeneousRoundedPredictorCorrectorStep hq hstep hv
  constructor
  · intro i
    exact (herr.1 i).trans (mul_le_mul_of_nonneg_left
      (hscale.trans (homogeneousCentralNeighborhood_augmentedCoordinateBounds
        (by norm_num) (by norm_num) hu huθHi i).1.1) hε)
  · intro i
    exact (herr.2 i).trans (mul_le_mul_of_nonneg_left
      (hscale.trans (homogeneousCentralNeighborhood_augmentedCoordinateBounds
        (by norm_num) (by norm_num) hu huθHi i).2.1) hε)

end Ye
