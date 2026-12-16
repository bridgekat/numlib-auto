/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.LinearAlgebra.Matrix.NonsingularInverse
import NumlibSurface.Texts.Ye.Chapter05.Section03.RationalHomogeneousPredictor
import NumlibSurface.Texts.Ye.Chapter05.Section04.IntegerRadius

/-!
# Ye, Section 5.3.2: Exact rational homogeneous iterations

For integer data, the homogeneous Newton directions of Section 5.3.2 of [ye1997interior] at a
rational point are rational, so every iterate of the run at the rational predictor fraction is
rational.

## Main results

* `Ye.homogeneousRationalPredictorCorrectorRun_isRational`: every iterate is rational.
-/

open Matrix Set

namespace Ye

variable {m n : Type*} [Fintype m] [Fintype n]

private abbrev Free (m : Type*) := m ⊕ Unit
private abbrev Positive (n : Type*) := n ⊕ Unit
private abbrev Full (m n : Type*) := Free m ⊕ Positive n

omit [Fintype m] [Fintype n] in
/-- A homogeneous point has rational skew coordinates and rational augmented slack. -/
def IsRationalHomogeneousPoint (q : HomogeneousSelfDualPoint m n) : Prop :=
  ∃ (z : Full m n → ℚ) (s : Positive n → ℚ),
    q = homogeneousSelfDualOfSkewCoordinates (fun i ↦ (z i : ℝ)) (fun i ↦ (s i : ℝ))

omit [Fintype m] [Fintype n] in
private theorem rationalHomogeneousUnitStart :
    IsRationalHomogeneousPoint (homogeneousSelfDualUnitStart m n) := by
  let z : Full m n → ℚ := Sum.elim (Sum.elim 0 1) 1
  exact ⟨z, 1, by
    simp only [homogeneousSelfDualUnitStart, homogeneousSelfDualOfSkewCoordinates, z, Sum.elim_inl,
      Sum.elim_inr, Pi.zero_apply, Pi.one_apply, Rat.cast_zero, Rat.cast_one]
    rfl⟩

omit [Fintype m] [Fintype n] in
private theorem IsRationalHomogeneousPoint.ray {q d : HomogeneousSelfDualPoint m n}
    (hq : IsRationalHomogeneousPoint q) (hd : IsRationalHomogeneousPoint d) (a : ℚ) :
    IsRationalHomogeneousPoint (homogeneousSelfDualRay q d a) := by
  obtain ⟨z, s, rfl⟩ := hq
  obtain ⟨w, t, rfl⟩ := hd
  refine ⟨z + a • w, s + a • t, ?_⟩
  simp only [homogeneousSelfDualRay, homogeneousSelfDualOfSkewCoordinates, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, Rat.cast_add, Rat.cast_mul]
  rfl

omit [Fintype m] in
private def unitSkewMatrixRat (I : IntegerLinearProgram m n) :
    Matrix (Full m n) (Full m n) ℚ :=
  let b₀ (i : m) : ℤ := I.b i - ∑ j, I.A i j
  let c₀ (j : n) : ℤ := I.c j - 1
  let z₀ : ℤ := (∑ j, I.c j) + 1
  fun i j ↦ match i, j with
    | .inl (.inl i), .inl (.inr _) => b₀ i
    | .inl (.inr _), .inl (.inl i) => -(b₀ i : ℚ)
    | .inl (.inl i), .inr (.inl j) => I.A i j
    | .inl (.inl i), .inr (.inr _) => -(I.b i : ℚ)
    | .inl (.inr _), .inr (.inl j) => c₀ j
    | .inl (.inr _), .inr (.inr _) => -(z₀ : ℚ)
    | .inr (.inl j), .inl (.inl i) => -(I.A i j : ℚ)
    | .inr (.inl j), .inl (.inr _) => -(c₀ j : ℚ)
    | .inr (.inr _), .inl (.inl i) => I.b i
    | .inr (.inr _), .inl (.inr _) => z₀
    | .inr (.inl j), .inr (.inr _) => I.c j
    | .inr (.inr _), .inr (.inl j) => -(I.c j : ℚ)
    | _, _ => 0

private theorem unitSkewMatrixRat_map (I : IntegerLinearProgram m n) :
    (unitSkewMatrixRat I).map (Rat.castHom ℝ) =
      homogeneousSelfDualSkewMatrix I.toLinearProgram
        (homogeneousSelfDualOffsets I.toLinearProgram 1 0 1) := by
  rw [homogeneousSelfDualOffsets_unitStart]
  ext i j
  change ((unitSkewMatrixRat I i j : ℚ) : ℝ) = _
  rcases i with ((i | i) | (i | i)) <;> rcases j with ((j | j) | (j | j)) <;>
    simp [unitSkewMatrixRat, homogeneousSelfDualSkewMatrix, IntegerLinearProgram.toLinearProgram,
      mulVec, dotProduct, Matrix.map_apply, Int.cast_sum]

private theorem exists_rat_mulVec_eq {ι : Type*} [Fintype ι]
    (A : Matrix ι ι ℚ) (b : ι → ℚ) (hA : Function.Injective (A.map (Rat.castHom ℝ)).mulVec) :
    ∃ z : ι → ℚ, A.map (Rat.castHom ℝ) *ᵥ (fun i ↦ (z i : ℝ)) = (fun i ↦ (b i : ℝ)) := by
  classical
  have hU := Matrix.mulVec_injective_iff_isUnit.1 hA
  have hD : (A.map (Rat.castHom ℝ)).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).1 hU).ne_zero
  have hD' : A.det ≠ 0 := by
    intro h
    apply hD
    change ((Rat.castHom ℝ).mapMatrix A).det = 0
    rw [← (Rat.castHom ℝ).map_det, h, map_zero]
  let z := A⁻¹ *ᵥ b
  have hz : A *ᵥ z = b := mulVec_nonsing_inv_mulVec
    ((Matrix.isUnit_iff_isUnit_det A).2 (isUnit_iff_ne_zero.2 hD')) b
  refine ⟨z, funext fun i ↦ ?_⟩
  have he := (Rat.castHom ℝ).map_mulVec A z i
  rw [hz] at he
  exact he.symm

/-- For integer data at a rational unit-start interior point, the homogeneous Newton
direction for every rational centering parameter is rational. -/
theorem exists_rationalHomogeneousNewtonDirection (I : IntegerLinearProgram m n)
    (hA : LinearIndependent ℝ I.toLinearProgram.A) {q : HomogeneousSelfDualPoint m n}
    (hq : q ∈ homogeneousSelfDualInterior I.toLinearProgram
      (homogeneousSelfDualOffsets I.toLinearProgram 1 0 1))
    (hqRat : IsRationalHomogeneousPoint q) (γ : ℚ) :
    ∃ d, IsRationalHomogeneousPoint d ∧ homogeneousSelfDualNewtonSystem I.toLinearProgram
      (homogeneousSelfDualOffsets I.toLinearProgram 1 0 1) q γ (homogeneousSelfDualMean q) d := by
  classical
  obtain ⟨z₀, s, rfl⟩ := hqRat
  let P := I.toLinearProgram
  let o := homogeneousSelfDualOffsets P 1 0 1
  let q : HomogeneousSelfDualPoint m n :=
    homogeneousSelfDualOfSkewCoordinates (fun i ↦ (z₀ i : ℝ)) (fun i ↦ (s i : ℝ))
  change q ∈ homogeneousSelfDualInterior P o at hq
  have hg : o.gap ≠ 0 := by
    rw [show o = homogeneousSelfDualOffsets P 1 0 1 by rfl, homogeneousSelfDualOffsets_unitStart]
    change (Fintype.card n : ℝ) + 1 ≠ 0
    positivity
  have hμ : homogeneousSelfDualMean q = (z₀ (.inl (.inr ())) : ℝ) :=
    homogeneousSelfDualMean_eq_theta_of_unitStart
      ⟨hq.1, fun i ↦ (hq.2.1 i).le, hq.2.2.1.le, fun i ↦ (hq.2.2.2.1 i).le, hq.2.2.2.2.le⟩
  let x (i : Positive n) := z₀ (.inr i)
  have hx (i : Positive n) : hsdAugmentedPrimal q i = (x i : ℝ) := by
    cases i <;> rfl
  have hs (i : Positive n) : homogeneousSelfDualSkewSlack q i = (s i : ℝ) :=
    congrFun (homogeneousSelfDualSkewSlack_ofSkewCoordinates _ _) i
  let r (i : Positive n) := γ * z₀ (.inl (.inr ())) - x i * s i
  let r₁ (i : Positive n) := (γ : ℝ) * homogeneousSelfDualMean q -
    hsdAugmentedPrimal q i * homogeneousSelfDualSkewSlack q i
  have hr (i : Positive n) : r₁ i = (r i : ℝ) := by
    simp only [r₁, r, hμ, hx, hs, Rat.cast_sub, Rat.cast_mul]
  let B : Matrix (Full m n) (Full m n) ℚ :=
    unitSkewMatrixRat I + diagonal (Sum.elim (0 : Free m → ℚ) (fun i ↦ s i / x i))
  have hB : B.map (Rat.castHom ℝ) = homogeneousSelfDualNewtonMatrix P o q := by
    ext i j
    have hk := congrArg (fun K : Matrix (Full m n) (Full m n) ℝ ↦ K i j)
      (unitSkewMatrixRat_map I)
    change ((unitSkewMatrixRat I i j : ℚ) : ℝ) = homogeneousSelfDualSkewMatrix P o i j at hk
    simp only [B, homogeneousSelfDualNewtonMatrix, Matrix.map_apply, Matrix.add_apply,
      Rat.coe_castHom, Rat.cast_add]
    rw [hk]
    by_cases he : i = j
    · subst j
      cases i <;> simp [hx, hs]
    · simp [he]
  let b : Full m n → ℚ := Sum.elim 0 (fun i ↦ r i / x i)
  have hb : (fun i ↦ (b i : ℝ)) =
      Sum.elim (0 : Free m → ℝ) (fun i ↦ r₁ i / hsdAugmentedPrimal q i) := by
    funext i
    cases i <;> simp [b, hr, hx]
  have hB' : Function.Injective (B.map (Rat.castHom ℝ)).mulVec := by
    rw [hB, ← Matrix.coe_mulVecLin]
    exact homogeneousSelfDualNewtonMatrix_injective hA hg hq
  obtain ⟨z, hz⟩ := exists_rat_mulVec_eq B b hB'
  rw [hB, hb] at hz
  let d := homogeneousSelfDualDirectionFromSolution q r₁ (fun i ↦ (z i : ℝ))
  have hdRat : IsRationalHomogeneousPoint d := by
    refine ⟨z, fun i ↦ (r i - s i * z (.inr i)) / x i, ?_⟩
    have ht (i : Positive n) :
        (r₁ i - homogeneousSelfDualSkewSlack q i * (z (.inr i) : ℝ)) /
            hsdAugmentedPrimal q i = ((r i - s i * z (.inr i)) / x i : ℚ) := by
      simp only [hr, hs, hx, Rat.cast_sub, Rat.cast_mul, Rat.cast_div]
    exact congrArg (homogeneousSelfDualOfSkewCoordinates (fun i ↦ (z i : ℝ))) (funext ht)
  obtain ⟨hdA, hdC⟩ := homogeneousSelfDualDirectionFromSolution_spec hq r₁ _ hz
  exact ⟨d, hdRat, hdA, fun i ↦ hdC (.inl i), hdC (.inr ())⟩

/-- Every iterate of the safe fractional homogeneous run on integer data is exact over
the rationals. -/
theorem homogeneousRationalPredictorCorrectorRun_isRational (I : IntegerLinearProgram m n)
    (hA : LinearIndependent ℝ I.toLinearProgram.A) (k : ℕ) :
    IsRationalHomogeneousPoint
      (homogeneousRationalPredictorCorrectorRun I.toLinearProgram hA k).1 := by
  let P := I.toLinearProgram
  let o := homogeneousSelfDualOffsets P 1 0 1
  let a := homogeneousRationalPredictorFraction (Fintype.card (n ⊕ Unit))
  let q (k : ℕ) := (homogeneousRationalPredictorCorrectorRun P hA k).1
  have hq (k : ℕ) : q k ∈ homogeneousSelfDualInterior P o :=
    (homogeneousRationalPredictorCorrectorRun P hA k).property.1
  have hg : o.gap ≠ 0 := by
    rw [show o = homogeneousSelfDualOffsets P 1 0 1 by rfl, homogeneousSelfDualOffsets_unitStart]
    change (Fintype.card n : ℝ) + 1 ≠ 0
    positivity
  change IsRationalHomogeneousPoint (q k)
  induction k with
  | zero => exact rationalHomogeneousUnitStart
  | succ k ih =>
    have hstep : IsHomogeneousFractionPredictorCorrectorStep P o a (q k) (q (k + 1)) :=
      homogeneousFractionPredictorCorrectorRun_step P hA a _ k
    obtain ⟨d, hd, hp, e, he, hnext⟩ := hstep
    obtain ⟨d', hd', hd'Sys⟩ := exists_rationalHomogeneousNewtonDirection I hA (hq k) ih 0
    have hdd : d = d' := homogeneousSelfDualNewtonSystem_unique hA hg (hq k) hd
      (by simpa only [Rat.cast_zero] using hd'Sys)
    have hpRat : IsRationalHomogeneousPoint (homogeneousSelfDualRay (q k) d a) :=
      ih.ray (hdd.symm ▸ hd') a
    obtain ⟨e', he', he'Sys⟩ := exists_rationalHomogeneousNewtonDirection I hA hp.1 hpRat 1
    have hee : e = e' := homogeneousSelfDualNewtonSystem_unique hA hg hp.1 he
      (by simpa only [Rat.cast_one] using he'Sys)
    rw [hnext]
    simpa only [Rat.cast_one] using hpRat.ray (hee.symm ▸ he') 1

end Ye
