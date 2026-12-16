/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter05.Section03.HomogeneousDyadicStep

/-!
# Ye, Section 5.3.2: A bounded-width dyadic homogeneous run

The rounded homogeneous algorithm of Section 5.3.2 of [ye1997interior] starts at the all-ones point,
keeps its iterates in $\mathcal{N}(1/4)$ with a fixed encoding width, and reaches the dyadic target
for $\theta$ within an explicit number of iterations.

## Main results

* `Ye.exists_homogeneousDyadicRun`: the bounded-width run reaches the target.
-/

open Set

namespace Ye

variable {m n : Type*} [Fintype m] [Fintype n]

private abbrev Col (m n : Type*) := HomogeneousSupportColumn m n

/-- A stopping budget for dyadic target (2^{-T}) in the half-progress rounded run. -/
def homogeneousDyadicIterationBound (N T : ℕ) : ℕ :=
  4 * (Nat.sqrt N + 1) * T

/-- A rounded transition retains an accepted point or takes the prescribed
predictor, exact corrector, and dyadic affine round before the target is reached. -/
def IsHomogeneousDyadicTransitionWithWidth (I : IntegerLinearProgram m n)
    (C : IntegerAffineChart (homogeneousIntegerAffineMatrix I) homogeneousIntegerAffineRhs)
    (L T : ℕ) (z w : Col m n → BinaryRational) : Prop :=
  let τ := ((2 : ℝ) ^ T)⁻¹
  let a : ℝ := homogeneousRationalPredictorFraction (Fintype.card (n ⊕ Unit))
  let q := homogeneousDecodeBinaryPoint z
  let r := homogeneousDecodeBinaryPoint w
  let P := I.toLinearProgram
  (q.theta ≤ τ ∧ w = z) ∨
    (τ < q.theta ∧ r.theta ≤ (1 - a / 2) * q.theta ∧
      ∃ u, IsHomogeneousFractionPredictorCorrectorStep P (homogeneousSelfDualOffsets P 1 0 1)
        a q u ∧ w = homogeneousAffineDyadicRound I C
          (homogeneousDyadicPrecisionWithWidth m n L T) u)

/-- The rounded transition with the default chart width. -/
def IsHomogeneousDyadicTransition (I : IntegerLinearProgram m n)
    (C : IntegerAffineChart (homogeneousIntegerAffineMatrix I) homogeneousIntegerAffineRhs)
    (T : ℕ) (z w : Col m n → BinaryRational) : Prop :=
  IsHomogeneousDyadicTransitionWithWidth I C (homogeneousIntegerAffineChartWidth I) T z w

omit [Fintype m] [Fintype n] in
private def homogeneousBinaryUnitStart : Col m n → BinaryRational :=
  Sum.elim (Sum.elim (Sum.elim (fun _ ↦ ⟨0, 1, by decide⟩) (fun _ ↦ ⟨1, 1, by decide⟩))
    (fun _ ↦ ⟨1, 1, by decide⟩)) (fun _ ↦ ⟨1, 1, by decide⟩)

omit [Fintype m] [Fintype n] in
private theorem homogeneousBinaryUnitStart_spec :
    homogeneousDecodeBinaryPoint (homogeneousBinaryUnitStart : Col m n → BinaryRational) =
      homogeneousSelfDualUnitStart m n ∧
      ∀ i : Col m n, (homogeneousBinaryUnitStart i).bitSize = 3 := by
  constructor
  · simp only [homogeneousDecodeBinaryPoint, homogeneousBinaryUnitStart,
      homogeneousSelfDualUnitStart, homogeneousSelfDualOfSkewCoordinates, BinaryRational.value,
      Sum.elim_inl, Sum.elim_inr, Int.cast_zero, Int.cast_one, Nat.cast_one, div_one]
    rfl
  · rintro (((i | i) | i) | i) <;> rfl

private theorem homogeneousDyadicContraction_le {N : ℕ} (hN : 1 ≤ N) (T : ℕ) :
    let a : ℝ := homogeneousRationalPredictorFraction N
    (1 - a / 2) ^ (homogeneousDyadicIterationBound N T) ≤ ((2 : ℝ) ^ T)⁻¹ := by
  intro a
  let K := homogeneousDyadicIterationBound N T
  have ha := homogeneousRationalPredictorFraction_spec hN
  have ha₁ : a ≤ 1 := by
    change (homogeneousRationalPredictorFraction N : ℝ) ≤ 1
    simp only [homogeneousRationalPredictorFraction, Rat.cast_div, Rat.cast_one, Rat.cast_mul,
      Rat.cast_add, Rat.cast_ofNat, Rat.cast_natCast]
    exact (div_le_one (by positivity)).2 (by
      nlinarith only [Nat.cast_nonneg (α := ℝ) (Nat.sqrt N)])
  have hb : 0 < 1 - a / 2 := by linarith only [ha₁]
  have hK : (K : ℝ) * (a / 2) = T := by
    simp only [K, homogeneousDyadicIterationBound, a, homogeneousRationalPredictorFraction,
      Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, Rat.cast_div, Rat.cast_one,
      Rat.cast_mul, Rat.cast_add, Rat.cast_ofNat, Rat.cast_natCast]
    field_simp
    ring
  have hlog := Real.log_le_sub_one_of_pos hb
  have h₂ := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  change (1 - a / 2) ^ K ≤ _
  apply (Real.log_le_log_iff (pow_pos hb _) (inv_pos.mpr (by positivity))).1
  rw [Real.log_pow, Real.log_inv, Real.log_pow]
  have h₁ := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α := ℝ) K)
  have h₂' := mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α := ℝ) T)
  nlinarith only [hK, h₁, h₂']

/-- The dyadic rounded homogeneous run starts at the unit point, preserves
the quarter neighborhood and the fixed encoding width, and reaches the dyadic target. -/
theorem exists_homogeneousDyadicRun_withWidth (I : IntegerLinearProgram m n)
    (hA : LinearIndependent ℝ I.toLinearProgram.A)
    (C : IntegerAffineChart (homogeneousIntegerAffineMatrix I) homogeneousIntegerAffineRhs)
    (L : ℕ) (hC : (C.denominator : ℝ) ≤ 2 ^ L ∧ (∀ i, |(C.origin i : ℝ)| ≤ 2 ^ L) ∧
        ∀ i j, |(C.directions i j : ℝ)| ≤ 2 ^ L)
    (T : ℕ) :
    let P := I.toLinearProgram
    let τ := ((2 : ℝ) ^ T)⁻¹
    let K := homogeneousDyadicIterationBound (Fintype.card (n ⊕ Unit)) T
    ∃ run : ℕ → Col m n → BinaryRational,
      homogeneousDecodeBinaryPoint (run 0) = homogeneousSelfDualUnitStart m n ∧
      (∀ k, homogeneousDecodeBinaryPoint (run k) ∈
        homogeneousCentralNeighborhood P (homogeneousSelfDualOffsets P 1 0 1) (1 / 4)) ∧
      (∀ k i, (run k i).bitSize ≤ homogeneousDyadicWidthWithWidth I L T) ∧
      (∀ k, IsHomogeneousDyadicTransitionWithWidth I C L T (run k) (run (k + 1))) ∧
      (homogeneousDecodeBinaryPoint (run K)).theta ≤ τ := by
  classical
  intro P τ K
  let a : ℝ := homogeneousRationalPredictorFraction (Fintype.card (n ⊕ Unit))
  let b := 1 - a / 2
  have hspec := homogeneousRationalPredictorFraction_spec (Fintype.card_pos (α := n ⊕ Unit))
  have hb₀ : 0 ≤ b := by
    have ha₁ := hspec.2.1.trans (homogeneousPredictorUniformStep_mem n).2.le
    change a ≤ 1 at ha₁
    dsimp only [b]
    linarith only [ha₁]
  have hb₁ : b ≤ 1 := by
    dsimp only [b]
    have ha : 0 ≤ a := hspec.1.le
    linarith only [ha]
  let S := {z : Col m n → BinaryRational //
    homogeneousDecodeBinaryPoint z ∈
      homogeneousCentralNeighborhood P (homogeneousSelfDualOffsets P 1 0 1) (1 / 4) ∧
    (homogeneousDecodeBinaryPoint z).theta ≤ 1 ∧
    ∀ i, (z i).bitSize ≤ homogeneousDyadicWidthWithWidth I L T}
  let s₀ : S := ⟨homogeneousBinaryUnitStart, by
    refine ⟨?_, ?_, ?_⟩
    · rw [homogeneousBinaryUnitStart_spec.1]
      exact homogeneousSelfDualUnitStart_mem P (1 / 4)
    · rw [homogeneousBinaryUnitStart_spec.1]
      exact le_rfl
    · intro i
      rw [homogeneousBinaryUnitStart_spec.2 i]
      unfold homogeneousDyadicWidthWithWidth
      omega⟩
  have hnext (s : S) : ∃ t : S, IsHomogeneousDyadicTransitionWithWidth I C L T s.1 t.1 := by
    let q := homogeneousDecodeBinaryPoint s.1
    by_cases h : q.theta ≤ τ
    · exact ⟨s, Or.inl ⟨h, rfl⟩⟩
    have ht := lt_of_not_ge h
    obtain ⟨u, hstep, hw, hmem, hθ⟩ :=
      exists_homogeneousDyadicRoundedStep_withWidth I hA C L hC T s.2.1 ht.le s.2.2.1
    have hqθ₀ : 0 ≤ q.theta := (show 0 ≤ τ by dsimp only [τ]; positivity).trans ht.le
    have hθ' := hθ.trans
      ((mul_le_mul_of_nonneg_right hb₁ hqθ₀).trans (one_mul q.theta ▸ s.2.2.1))
    exact ⟨⟨_, hmem, hθ', hw⟩, Or.inr ⟨ht, hθ, u, hstep, rfl⟩⟩
  let next (s : S) := Classical.choose (hnext s)
  let f : ℕ → S := Nat.rec s₀ (fun _ s ↦ next s)
  have hf (k : ℕ) : IsHomogeneousDyadicTransitionWithWidth I C L T (f k).1 (f (k + 1)).1 :=
    Classical.choose_spec (hnext (f k))
  have hscale (k : ℕ) : (homogeneousDecodeBinaryPoint (f k).1).theta ≤ max τ (b ^ k) := by
    induction k with
    | zero =>
      rw [pow_zero]
      exact (f 0).2.2.1.trans (le_max_right _ _)
    | succ k ih =>
      rcases hf k with (⟨hθ, he⟩ | ⟨hθ, hp, _⟩)
      · rw [he]
        exact hθ.trans (le_max_left _ _)
      · have hqk : (homogeneousDecodeBinaryPoint (f k).1).theta ≤ b ^ k :=
          (le_max_iff.mp ih).resolve_left (not_le.mpr hθ)
        have he : b * b ^ k = b ^ (k + 1) := (pow_succ' b k).symm
        exact hp.trans
          ((mul_le_mul_of_nonneg_left hqk hb₀).trans (he ▸ le_max_right τ (b ^ (k + 1))))
  have hterminal : (homogeneousDecodeBinaryPoint (f K).1).theta ≤ τ :=
    (hscale K).trans (max_le le_rfl (homogeneousDyadicContraction_le Fintype.card_pos T))
  exact ⟨fun k ↦ (f k).1, homogeneousBinaryUnitStart_spec.1, fun k ↦ (f k).2.1,
    fun k ↦ (f k).2.2.2, hf, hterminal⟩

/-- The dyadic rounded homogeneous run starts at the unit point, preserves
the quarter neighborhood and the fixed encoding width, and reaches the dyadic target. -/
theorem exists_homogeneousDyadicRun (I : IntegerLinearProgram m n)
    (hA : LinearIndependent ℝ I.toLinearProgram.A)
    (C : IntegerAffineChart (homogeneousIntegerAffineMatrix I) homogeneousIntegerAffineRhs)
    (hC : let L := homogeneousIntegerAffineChartWidth I
      (C.denominator : ℝ) ≤ 2 ^ L ∧ (∀ i, |(C.origin i : ℝ)| ≤ 2 ^ L) ∧
        ∀ i j, |(C.directions i j : ℝ)| ≤ 2 ^ L)
    (T : ℕ) :
    let P := I.toLinearProgram
    let τ := ((2 : ℝ) ^ T)⁻¹
    let K := homogeneousDyadicIterationBound (Fintype.card (n ⊕ Unit)) T
    ∃ run : ℕ → Col m n → BinaryRational,
      homogeneousDecodeBinaryPoint (run 0) = homogeneousSelfDualUnitStart m n ∧
      (∀ k, homogeneousDecodeBinaryPoint (run k) ∈
        homogeneousCentralNeighborhood P (homogeneousSelfDualOffsets P 1 0 1) (1 / 4)) ∧
      (∀ k i, (run k i).bitSize ≤ homogeneousDyadicWidth I T) ∧
      (∀ k, IsHomogeneousDyadicTransition I C T (run k) (run (k + 1))) ∧
      (homogeneousDecodeBinaryPoint (run K)).theta ≤ τ :=
  exists_homogeneousDyadicRun_withWidth I hA C (homogeneousIntegerAffineChartWidth I) hC T


end Ye
