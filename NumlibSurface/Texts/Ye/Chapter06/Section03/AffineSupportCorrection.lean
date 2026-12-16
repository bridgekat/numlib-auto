/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.NumericalLinearAlgebra.Direct.DenseCompatibleSolve
import Numlib.Analysis.Matrix.PseudoinverseBounds
import NumlibSurface.Texts.Ye.Chapter05.Section03.NewtonRun
import NumlibSurface.Texts.Ye.Chapter06.Section03.Threshold

/-!
# Ye, Section 5.3.2: An exact correction on the homogeneous complementary face

This module supports the termination analysis of the homogeneous self-dual algorithm of Section 5.3
of [ye1997interior]. Given a proposed support from the termination test of Section 6.3.1, the
normalized affine equations and the complementary zeros are corrected simultaneously by a
minimum-norm solve. The size of the correction is bounded by the operator norm of a right inverse of
the affine equations on their range, which yields a gap tolerance below which the corrected point is
a strictly self-complementary solution, and an exact optimal pair or an infeasibility certificate.

## Main results

* `Ye.homogeneousSupportCorrection_strict`: below the tolerance, the correction preserves positivity
  on the selected supports.
* `Ye.homogeneousFixedPredictorCorrectorRun_certificate`: the fixed-fraction homogeneous run
  followed by the correction returns an optimal pair or an infeasibility certificate.
-/

open Matrix Set
open scoped Matrix

namespace Ye

variable {m n : Type*} [Fintype m] [Fintype n]

private abbrev HFree (m : Type*) := m ⊕ Unit
private abbrev HPositive (n : Type*) := n ⊕ Unit
private abbrev HPrimal (m n : Type*) := HFree m ⊕ HPositive n
/-- Columns of the homogeneous support correction, including the original
embedding coordinates and the augmented slack variables. -/
abbrev HomogeneousSupportColumn (m n : Type*) := ((m ⊕ Unit) ⊕ (n ⊕ Unit)) ⊕ (n ⊕ Unit)

/-- Rows of the homogeneous support correction, consisting of the affine
equations, the zero artificial variable, and the selected coordinate zeros. -/
abbrev HomogeneousSupportRow (m n : Type*) :=
  ((m ⊕ Unit) ⊕ (n ⊕ Unit)) ⊕ Unit ⊕ (n ⊕ Unit) ⊕ (n ⊕ Unit)

private abbrev HCoords := HomogeneousSupportColumn
private abbrev HConstraints := HomogeneousSupportRow

private def encodePoint (q : HomogeneousSelfDualPoint m n) : HCoords m n → ℝ :=
  Sum.elim (homogeneousSelfDualSkewPrimal q) (homogeneousSelfDualSkewSlack q)

private def decodePoint (q : HCoords m n → ℝ) : HomogeneousSelfDualPoint m n :=
  homogeneousSelfDualOfSkewCoordinates (q ∘ Sum.inl) (q ∘ Sum.inr)

omit [Fintype m] [Fintype n] in
private theorem encode_decode (q : HCoords m n → ℝ) : encodePoint (decodePoint q) = q := by
  funext i
  cases i with
  | inl i =>
    change homogeneousSelfDualSkewPrimal (decodePoint q) i = q (Sum.inl i)
    simp [decodePoint]
  | inr i =>
    change homogeneousSelfDualSkewSlack (decodePoint q) i = q (Sum.inr i)
    simp [decodePoint]

omit [Fintype m] [Fintype n] in
private theorem decode_encode (q : HomogeneousSelfDualPoint m n) :
    decodePoint (encodePoint q) = q := by
  cases q
  rfl

private noncomputable def supportConstraintMap (P : LinearProgram m n)
    (o : HomogeneousSelfDualOffsets m n) (B : Set (HPositive n)) :
    (HCoords m n → ℝ) →ₗ[ℝ] (HConstraints m n → ℝ) := by
  classical
  let h (q : HCoords m n → ℝ) (j : HConstraints m n) : ℝ :=
    match j with
    | .inl i => (homogeneousSelfDualSkewMatrix P o *ᵥ (q ∘ Sum.inl)) i -
        Sum.elim (0 : HFree m → ℝ) (q ∘ Sum.inr) i
    | .inr (.inl _) => q (.inl (.inl (.inr ())))
    | .inr (.inr (.inl i)) => if i ∈ B then 0 else q (.inl (.inr i))
    | .inr (.inr (.inr i)) => if i ∈ B then q (.inr i) else 0
  refine ⟨⟨h, ?_⟩, ?_⟩
  · intro a b
    funext j
    rcases j with (i | j)
    · change (homogeneousSelfDualSkewMatrix P o *ᵥ ((a ∘ Sum.inl) + (b ∘ Sum.inl))) i -
          Sum.elim (0 : HFree m → ℝ) (fun j ↦ a (.inr j) + b (.inr j)) i =
            h a (.inl i) + h b (.inl i)
      rw [mulVec_add, Pi.add_apply]
      cases i <;> simp [h, Function.comp_def]; ring
    · rcases j with (_ | i | i)
      · rfl
      · by_cases hi : i ∈ B <;> simp [h, hi]
      · by_cases hi : i ∈ B <;> simp [h, hi]
  · intro t a
    funext j
    rcases j with (i | j)
    · change (homogeneousSelfDualSkewMatrix P o *ᵥ (t • (a ∘ Sum.inl))) i -
          Sum.elim (0 : HFree m → ℝ) (fun j ↦ t * a (.inr j)) i = t * h a (.inl i)
      rw [mulVec_smul, Pi.smul_apply, smul_eq_mul]
      cases i <;> simp [h, Function.comp_def]; ring
    · rcases j with (_ | i | i)
      · rfl
      · by_cases hi : i ∈ B <;> simp [h, hi, smul_eq_mul]
      · by_cases hi : i ∈ B <;> simp [h, hi, smul_eq_mul]

private def supportConstraintRhs (o : HomogeneousSelfDualOffsets m n) : HConstraints m n → ℝ :=
  Sum.elim (homogeneousSelfDualSkewRhs o) 0

private theorem supportConstraintMap_eq_rhs_iff (P : LinearProgram m n)
    (o : HomogeneousSelfDualOffsets m n) (B : Set (HPositive n))
    (q : HomogeneousSelfDualPoint m n) :
    supportConstraintMap P o B (encodePoint q) = supportConstraintRhs o ↔
      homogeneousSelfDualAffine P o q (-o.gap) ∧ q.theta = 0 ∧
        (∀ i, i ∉ B → homogeneousTerminationPrimal q i = 0) ∧
        (∀ i, i ∈ B → homogeneousSelfDualSkewSlack q i = 0) := by
  classical
  have he (i : HPrimal m n) : supportConstraintMap P o B (encodePoint q) (.inl i) =
      (homogeneousSelfDualSkewMatrix P o *ᵥ homogeneousSelfDualSkewPrimal q) i -
        Sum.elim (0 : HFree m → ℝ) (homogeneousSelfDualSkewSlack q) i := rfl
  have hleft (i : HPositive n) : supportConstraintMap P o B (encodePoint q) (.inr (.inr (.inl i))) =
      if i ∈ B then 0 else homogeneousTerminationPrimal q i := by
    cases i <;> rfl
  have hright (i : HPositive n) :
      supportConstraintMap P o B (encodePoint q) (.inr (.inr (.inr i))) =
        if i ∈ B then homogeneousSelfDualSkewSlack q i else 0 := rfl
  constructor
  · intro h
    refine ⟨(homogeneousSelfDualSkewMatrix_feasible P o q).mp ?_,
      congrFun h (.inr (.inl ())), ?_, ?_⟩
    · funext i
      have hi := congrFun h (.inl i)
      rw [he] at hi
      exact sub_eq_iff_eq_add.mp hi
    · intro i hi
      have hu := congrFun h (.inr (.inr (.inl i)))
      rwa [hleft, ite_eq_right hi] at hu
    · intro i hi
      have hu := congrFun h (.inr (.inr (.inr i)))
      rwa [hright, ite_eq_left hi] at hu
  · rintro ⟨ha, ht, hx, hs⟩
    funext j
    rcases j with (i | j)
    · rw [he, (homogeneousSelfDualSkewMatrix_feasible P o q).mpr ha,
        Pi.add_apply, add_sub_cancel_right]
      rfl
    · rcases j with (_ | i | i)
      · exact ht
      · rw [hleft]
        by_cases hi : i ∈ B
        · rw [ite_eq_left hi]
          rfl
        · rw [ite_eq_right hi, hx i hi]
          rfl
      · rw [hright]
        by_cases hi : i ∈ B
        · rw [ite_eq_left hi, hs i hi]
          rfl
        · rw [ite_eq_right hi]
          rfl

/-- The matrix of the affine homogeneous equations and selected complementary zeros. -/
noncomputable def homogeneousSupportConstraintMatrix (P : LinearProgram m n)
    (o : HomogeneousSelfDualOffsets m n) (B : Set (HPositive n)) :
    Matrix (HConstraints m n) (HCoords m n) ℝ := by
  classical
  exact (supportConstraintMap P o B).toMatrix'

/-- The affine correction matrix consists of the homogeneous skew block
and unit coordinate columns or rows. -/
noncomputable def homogeneousSupportMatrixEntry (P : LinearProgram m n)
    (o : HomogeneousSelfDualOffsets m n) (B : Set (HPositive n)) :
    HomogeneousSupportRow m n → HomogeneousSupportColumn m n → ℝ := by
  classical
  exact fun
    | .inl r, .inl c => homogeneousSelfDualSkewMatrix P o r c
    | .inl (.inl _), .inr _ => 0
    | .inl (.inr r), .inr c => if r = c then -1 else 0
    | .inr (.inl _), .inl (.inl (.inr _)) => 1
    | .inr (.inl _), _ => 0
    | .inr (.inr (.inl r)), .inl (.inr c) => if r ∉ B ∧ r = c then 1 else 0
    | .inr (.inr (.inr r)), .inr c => if r ∈ B ∧ r = c then 1 else 0
    | .inr (.inr _), _ => 0

set_option linter.flexible false in
/-- The coordinate formula for the support correction matrix. -/
theorem homogeneousSupportConstraintMatrix_apply (P : LinearProgram m n)
    (o : HomogeneousSelfDualOffsets m n) (B : Set (HPositive n))
    (i : HomogeneousSupportRow m n) (j : HomogeneousSupportColumn m n) :
    homogeneousSupportConstraintMatrix P o B i j = homogeneousSupportMatrixEntry P o B i j := by
  classical
  rw [homogeneousSupportConstraintMatrix, LinearMap.toMatrix'_apply]
  rcases i with ((i | i) | (_ | i | i)) <;>
    rcases j with (((j | j) | j) | j) <;>
    simp [supportConstraintMap, homogeneousSupportMatrixEntry, Function.comp_def, Pi.single_apply,
      mulVec, dotProduct, mul_ite, eq_comm, and_comm]
  case inl.inl.inl.inr => cases j <;> simp [eq_comm]
  case inl.inr.inl.inr => cases j <;> simp [eq_comm]
  case inl.inr.inr => split <;> simp_all
  case inr.inr.inl.inl.inr => by_cases h : i ∈ B <;> simp [h]
  case inr.inr.inr.inr => by_cases h : i ∈ B <;> simp [h]

private theorem homogeneousSupportConstraintMatrix_mulVec (P : LinearProgram m n)
    (o : HomogeneousSelfDualOffsets m n) (B : Set (HPositive n)) (x : HCoords m n → ℝ) :
    homogeneousSupportConstraintMatrix P o B *ᵥ x = supportConstraintMap P o B x := by
  classical
  exact (supportConstraintMap P o B).toMatrix'_mulVec x

/-- Encode an HSD point as skew variables followed by augmented slack. -/
def homogeneousSupportEncode (q : HomogeneousSelfDualPoint m n) :
    HomogeneousSupportColumn m n → ℝ := encodePoint q

/-- Decode the skew variables and augmented slack of an HSD point. -/
def homogeneousSupportDecode (x : HomogeneousSupportColumn m n → ℝ) :
    HomogeneousSelfDualPoint m n := decodePoint x

omit [Fintype m] [Fintype n] in
/-- Encoding the decoded support vector recovers that vector. -/
theorem homogeneousSupportEncode_decode (x : HomogeneousSupportColumn m n → ℝ) :
    homogeneousSupportEncode (homogeneousSupportDecode x) = x := encode_decode x

omit [Fintype m] [Fintype n] in
/-- Decoding recovers the original HSD point. -/
theorem homogeneousSupportDecode_encode (q : HomogeneousSelfDualPoint m n) :
    homogeneousSupportDecode (homogeneousSupportEncode q) = q := decode_encode q

/-- The right-hand side of the affine equations and selected zeros. -/
def homogeneousSupportConstraintRhs (o : HomogeneousSelfDualOffsets m n) :
    HomogeneousSupportRow m n → ℝ := supportConstraintRhs o

/-- The matrix equation imposes the homogeneous affine equations, zero
artificial coordinate, and inactive components of the chosen face. -/
theorem homogeneousSupportConstraintMatrix_mulVec_iff (P : LinearProgram m n)
    (o : HomogeneousSelfDualOffsets m n) (B : Set (n ⊕ Unit))
    (q : HomogeneousSelfDualPoint m n) :
    homogeneousSupportConstraintMatrix P o B *ᵥ homogeneousSupportEncode q =
        homogeneousSupportConstraintRhs o ↔
      homogeneousSelfDualAffine P o q (-o.gap) ∧ q.theta = 0 ∧
        (∀ j, j ∉ B → homogeneousTerminationPrimal q j = 0) ∧
        (∀ j, j ∈ B → homogeneousSelfDualSkewSlack q j = 0) := by
  classical
  unfold homogeneousSupportConstraintMatrix
  rw [LinearMap.toMatrix'_mulVec]
  exact supportConstraintMap_eq_rhs_iff P o B q

private noncomputable def supportConstraintInverse (P : LinearProgram m n)
    (o : HomogeneousSelfDualOffsets m n) (B : Set (HPositive n)) :
    (supportConstraintMap P o B).range →L[ℝ] (HCoords m n → ℝ) := by
  classical
  exact ((homogeneousSupportConstraintMatrix P o B).pinv.mulVecLin.comp
    (supportConstraintMap P o B).range.subtype).toContinuousLinearMap

private theorem supportConstraintInverse_spec (P : LinearProgram m n)
    (o : HomogeneousSelfDualOffsets m n) (B : Set (HPositive n))
    (w : (supportConstraintMap P o B).range) :
    supportConstraintMap P o B (supportConstraintInverse P o B w) = w := by
  classical
  let A := homogeneousSupportConstraintMatrix P o B
  have he (x) : A *ᵥ x = supportConstraintMap P o B x :=
    homogeneousSupportConstraintMatrix_mulVec P o B x
  obtain ⟨x, hx⟩ := w.property
  change supportConstraintMap P o B (A.pinv *ᵥ w.val) = w.val
  rw [← he, ← hx, ← he, mulVec_mulVec, mulVec_mulVec, A.mul_pinv_mul_self]

/-- Correct the normalized affine equations and the complementary zeros
in a single finite-dimensional linear projection on the selected face. -/
noncomputable def homogeneousSupportCorrection (P : LinearProgram m n)
    (o : HomogeneousSelfDualOffsets m n) (B : Set (HPositive n))
    (q : HomogeneousSelfDualPoint m n) : Option (HomogeneousSelfDualPoint m n) := by
  classical
  let L := supportConstraintMap P o B
  let w := L (encodePoint q) - supportConstraintRhs o
  exact if hw : w ∈ L.range then
    some (decodePoint (encodePoint q - supportConstraintInverse P o B ⟨w, hw⟩)) else none

/-- The data-dependent bound for simultaneous homogeneous face correction. -/
noncomputable def homogeneousSupportCorrectionNorm (P : LinearProgram m n)
    (B : Set (HPositive n)) : ℝ :=
  ‖supportConstraintInverse P (homogeneousSelfDualOffsets P 1 0 1) B‖

/-- The size of the homogeneous face correction is nonnegative. -/
theorem homogeneousSupportCorrectionNorm_nonneg (P : LinearProgram m n)
    (B : Set (HPositive n)) : 0 ≤ homogeneousSupportCorrectionNorm P B :=
  norm_nonneg (supportConstraintInverse P (homogeneousSelfDualOffsets P 1 0 1) B)

/-- Euclidean operator norm of the pseudoinverse on the selected support. -/
noncomputable def homogeneousSupportPseudoinverseNorm (P : LinearProgram m n)
    (B : Set (HPositive n)) : ℝ := by
  classical
  let A := homogeneousSupportConstraintMatrix P (homogeneousSelfDualOffsets P 1 0 1) B
  exact lpOpNorm 2 A.pinv

/-- The sup-norm correction size is bounded by the Euclidean pseudoinverse
norm times the square root of the number of residual coordinates. -/
theorem homogeneousSupportCorrectionNorm_le_pinv (P : LinearProgram m n)
    (B : Set (HPositive n)) :
    homogeneousSupportCorrectionNorm P B ≤
      homogeneousSupportPseudoinverseNorm P B *
        Real.sqrt (Fintype.card (HConstraints m n)) := by
  classical
  let o := homogeneousSelfDualOffsets P 1 0 1
  let A := homogeneousSupportConstraintMatrix P o B
  have h := A.norm_pinv_comp_submodule_le (supportConstraintMap P o B).range
  rw [← lpOpNorm_two] at h
  exact h

/-- Dense elimination realizes the minimum-norm homogeneous face
correction, including rejection of inconsistent proposed supports. -/
noncomputable def homogeneousDenseSupportCorrection (P : LinearProgram m n)
    (o : HomogeneousSelfDualOffsets m n) (B : Set (HPositive n))
    (q : HomogeneousSelfDualPoint m n) : Option (HomogeneousSelfDualPoint m n) × ℕ :=
  let A := homogeneousSupportConstraintMatrix P o B
  let D := max (Fintype.card (HConstraints m n)) (Fintype.card (HCoords m n))
  let w := supportConstraintMap P o B (encodePoint q) - supportConstraintRhs o
  let out := denseCompatibleMinNormSolve A w
  (out.1.map (fun v ↦ decodePoint (encodePoint q - v)), out.2 + 8 * D ^ 3)

/-- The dense and mathematical face corrections agree for every proposed
complementary partition, even when the constraint matrix is singular. -/
theorem homogeneousDenseSupportCorrection_eq (P : LinearProgram m n)
    (o : HomogeneousSelfDualOffsets m n) (B : Set (HPositive n))
    (q : HomogeneousSelfDualPoint m n) :
    (homogeneousDenseSupportCorrection P o B q).1 = homogeneousSupportCorrection P o B q := by
  classical
  let A := homogeneousSupportConstraintMatrix P o B
  let L := supportConstraintMap P o B
  let w := L (encodePoint q) - supportConstraintRhs o
  have he (x) : A *ᵥ x = L x := homogeneousSupportConstraintMatrix_mulVec P o B x
  have hiff : (∃ x, A *ᵥ x = w) ↔ w ∈ L.range := by
    simp only [he, LinearMap.mem_range]
  change (denseCompatibleMinNormSolve A w).1.map _ = if hw : w ∈ L.range then
    some (decodePoint (encodePoint q - supportConstraintInverse P o B ⟨w, hw⟩)) else none
  by_cases hw : w ∈ L.range
  · rw [denseCompatibleMinNormSolve_eq A w (hiff.mpr hw), dite_eq_left hw]
    rfl
  · rw [dite_eq_right hw]
    have hn : (denseCompatibleMinNormSolve A w).1 = none := Option.not_isSome_iff_eq_none.mp
      (fun hp ↦ hw (hiff.mp ((denseCompatibleMinNormSolve_isSome_iff A w).mp hp)))
    rw [hn]
    rfl

/-- The correction cost includes forming the affine matrix and right-hand
side as well as verifying and recovering the point in its original coordinates. -/
theorem homogeneousDenseSupportCorrection_operations_le (P : LinearProgram m n)
    (o : HomogeneousSelfDualOffsets m n) (B : Set (HPositive n))
    (q : HomogeneousSelfDualPoint m n) :
    (homogeneousDenseSupportCorrection P o B q).2 ≤
      36 * (max (Fintype.card (HConstraints m n)) (Fintype.card (HCoords m n))) ^ 3 := by
  let A := homogeneousSupportConstraintMatrix P o B
  let w := supportConstraintMap P o B (encodePoint q) - supportConstraintRhs o
  let D := max (Fintype.card (HConstraints m n)) (Fintype.card (HCoords m n))
  have hD : 1 ≤ D := (Nat.one_le_of_lt (Fintype.card_pos (α := HConstraints m n))).trans
    (le_max_left _ _)
  have h := denseCompatibleMinNormSolve_operations_le A w (le_max_left _ _) (le_max_right _ _) hD
  change (denseCompatibleMinNormSolve A w).2 ≤ 28 * D ^ 3 at h
  change (denseCompatibleMinNormSolve A w).2 + 8 * D ^ 3 ≤ 36 * D ^ 3
  linarith only [h]

private theorem supportConstraintMap_exact (P : LinearProgram m n)
    {z : HomogeneousSelfDualPoint m n} (hz : IsHomogeneousTerminationSolution P z) :
    supportConstraintMap P (homogeneousSelfDualOffsets P 1 0 1)
      {j | 0 < homogeneousTerminationPrimal z j} (encodePoint z) =
        supportConstraintRhs (homogeneousSelfDualOffsets P 1 0 1) := by
  apply (supportConstraintMap_eq_rhs_iff _ _ _ _).mpr
  refine ⟨hz.1.1, hz.2.1, ?_, ?_⟩
  · rintro (i | i) hi
    · exact le_antisymm (le_of_not_gt hi) (hz.1.2.1 i)
    · exact le_antisymm (le_of_not_gt hi) hz.1.2.2.1
  · intro i hi
    exact (mul_eq_zero.mp (hz.augmented_properties.2 i)).resolve_left (ne_of_gt hi)

private theorem supportConstraintMap_residual_le [Nonempty n] {P : LinearProgram m n}
    {a z : HomogeneousSelfDualPoint m n} {η : ℝ} (hη : 0 ≤ η) (hη' : η < 1)
    (ha : a ∈ homogeneousCentralNeighborhood P (homogeneousSelfDualOffsets P 1 0 1) η)
    (hz : IsHomogeneousTerminationSolution P z) :
    let o := homogeneousSelfDualOffsets P 1 0 1
    let B := {j | 0 < homogeneousTerminationPrimal z j}
    ‖supportConstraintMap P o B (encodePoint a) - supportConstraintRhs o‖ ≤
      ((Fintype.card n : ℝ) + 1) * a.theta / homogeneousTerminationSize z := by
  classical
  intro o B
  let ξ := homogeneousTerminationSize z
  let N := (Fintype.card n : ℝ) + 1
  let t := N * a.theta / ξ
  have hξ : 0 < ξ := hz.size_bounds.1
  have hθ : 0 < a.theta := (homogeneousTermination_augmented_product_bounds hη ha).1
  have hN : 0 < N := by positivity
  have htθ : a.theta ≤ t := by
    have hP : 1 ≤ N := by dsimp [N]; linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card n)]
    have hξ₁ : ξ ≤ 1 := hz.size_bounds.2.1
    exact (le_div_iff₀ hξ).mpr (by nlinarith only [mul_le_mul_of_nonneg_left (hξ₁.trans hP) hθ.le])
  have ht : 0 ≤ t := hθ.le.trans htθ
  have hnonneg (i : HPositive n) : 0 ≤ homogeneousTerminationPrimal a i ∧
      0 ≤ homogeneousSelfDualSkewSlack a i := by
    cases i with
    | inl i => exact ⟨(ha.1.2.1 i).le, (ha.1.2.2.2.1 i).le⟩
    | inr _ => exact ⟨ha.1.2.2.1.le, ha.1.2.2.2.2.le⟩
  have hN₀ := (homogeneousSelfDualSkewMatrix_feasible P o a).mpr ha.1.1
  apply (pi_norm_le_iff_of_nonneg ht).mpr
  rintro (i | j)
  · have h := congrFun hN₀ i
    change ‖(homogeneousSelfDualSkewMatrix P o *ᵥ homogeneousSelfDualSkewPrimal a) i -
      Sum.elim (0 : HFree m → ℝ) (homogeneousSelfDualSkewSlack a) i -
      homogeneousSelfDualSkewRhs o i‖ ≤ t
    rw [h, Pi.add_apply, add_sub_cancel_right, sub_self, norm_zero]
    exact ht
  · rcases j with (_ | i | i)
    · change ‖a.theta - 0‖ ≤ t
      simpa only [sub_zero, Real.norm_of_nonneg hθ.le] using htθ
    · have hv (j : HPositive n) : (supportConstraintMap P o B (encodePoint a) -
          supportConstraintRhs o) (.inr (.inr (.inl j))) =
        if j ∈ B then 0 else homogeneousTerminationPrimal a j := by
        change (if j ∈ B then 0 else encodePoint a (.inl (.inr j))) - 0 = _
        rw [sub_zero]
        cases j <;> rfl
      rw [hv]
      by_cases hi : i ∈ B
      · simp [hi, ht]
      · have hzpos : 0 < homogeneousSelfDualSkewSlack z i := by
          have h := hz.2.2 i
          change ¬ 0 < homogeneousTerminationPrimal z i at hi
          linarith only [h, le_of_not_gt hi]
        rw [ite_eq_right hi, Real.norm_of_nonneg (hnonneg i).1]
        exact ((homogeneousTermination_coordinate_bounds hη hη' ha hz i).2 hzpos).1.le
    · have hv : (supportConstraintMap P o B (encodePoint a) - supportConstraintRhs o)
          (.inr (.inr (.inr i))) = (if i ∈ B then homogeneousSelfDualSkewSlack a i else 0) := by
        change (if i ∈ B then homogeneousSelfDualSkewSlack a i else 0) - 0 = _
        exact sub_zero _
      rw [hv]
      by_cases hi : i ∈ B
      · rw [ite_eq_left hi, Real.norm_of_nonneg (hnonneg i).2]
        exact ((homogeneousTermination_coordinate_bounds hη hη' ha hz i).1 hi).1.le
      · simp [hi, ht]

/-- The simultaneous affine support correction preserves positivity and
bounds the absolute error of each augmented primal and slack component. -/
theorem homogeneousSupportCorrection_strict_with_error [Nonempty n] {P : LinearProgram m n}
    {a z : HomogeneousSelfDualPoint m n} {η : ℝ} (hη : 0 ≤ η) (hη' : η < 1)
    (ha : a ∈ homogeneousCentralNeighborhood P (homogeneousSelfDualOffsets P 1 0 1) η)
    (hz : IsHomogeneousTerminationSolution P z)
    (hpart : a.theta ≤ (1 - η) * homogeneousTerminationSize z ^ 2 /
      ((Fintype.card n : ℝ) + 1) ^ 2)
    (hcor : homogeneousSupportCorrectionNorm P {j | 0 < homogeneousTerminationPrimal z j} *
        (((Fintype.card n : ℝ) + 1) * a.theta / homogeneousTerminationSize z) <
      homogeneousTerminationThreshold η z) :
    ∃ q, homogeneousSupportCorrection P (homogeneousSelfDualOffsets P 1 0 1)
          (homogeneousTerminationPartition a) a = some q ∧
      IsHomogeneousTerminationSolution P q ∧
      (∀ i, i ∉ homogeneousTerminationPartition a → homogeneousTerminationPrimal q i = 0) ∧
      (∀ i, i ∈ homogeneousTerminationPartition a → homogeneousSelfDualSkewSlack q i = 0) ∧
      ∀ i,
        let E := homogeneousSupportCorrectionNorm P {j | 0 < homogeneousTerminationPrimal z j} *
          (((Fintype.card n : ℝ) + 1) * a.theta / homogeneousTerminationSize z)
        |homogeneousTerminationPrimal a i - homogeneousTerminationPrimal q i| ≤ E ∧
        |homogeneousSelfDualSkewSlack a i - homogeneousSelfDualSkewSlack q i| ≤ E := by
  classical
  let o := homogeneousSelfDualOffsets P 1 0 1
  let B := {j | 0 < homogeneousTerminationPrimal z j}
  let L := supportConstraintMap P o B
  let T := supportConstraintInverse P o B
  let w := L (encodePoint a) - supportConstraintRhs o
  have hB : homogeneousTerminationPartition a = B := (lemma_6_18 hη hη' ha hz hpart).2.2
  have hw : w ∈ L.range := by
    refine ⟨encodePoint a - encodePoint z, ?_⟩
    rw [map_sub, supportConstraintMap_exact P hz]
  let q := decodePoint (encodePoint a - T ⟨w, hw⟩)
  have hq : L (encodePoint q) = supportConstraintRhs o := by
    change L (encodePoint (decodePoint (encodePoint a - T ⟨w, hw⟩))) = _
    rw [encode_decode, map_sub]
    have hTR : L (T ⟨w, hw⟩) = w := supportConstraintInverse_spec P o B ⟨w, hw⟩
    rw [hTR]
    dsimp [w]
    ring
  obtain ⟨hqa, hqt, hx, hs⟩ := (supportConstraintMap_eq_rhs_iff P o B q).mp hq
  have hsize := supportConstraintMap_residual_le hη hη' ha hz
  let E := homogeneousSupportCorrectionNorm P B *
    (((Fintype.card n : ℝ) + 1) * a.theta / homogeneousTerminationSize z)
  have hdiff : ‖T ⟨w, hw⟩‖ ≤ E :=
    (T.le_opNorm ⟨w, hw⟩).trans (mul_le_mul_of_nonneg_left hsize (norm_nonneg T))
  have hpc (i : HPositive n) :
      |homogeneousTerminationPrimal a i - homogeneousTerminationPrimal q i| ≤ E := by
    have he (p : HomogeneousSelfDualPoint m n) :
        encodePoint p (.inl (.inr i)) = homogeneousTerminationPrimal p i := by cases i <;> rfl
    have hf : encodePoint q = encodePoint a - T ⟨w, hw⟩ := encode_decode _
    have h := congrFun hf (.inl (.inr i))
    simp only [Pi.sub_apply, he] at h
    rw [h]
    rw [sub_sub_cancel]
    exact (norm_le_pi_norm (T ⟨w, hw⟩) (.inl (.inr i))).trans hdiff
  have hsc (i : HPositive n) :
      |homogeneousSelfDualSkewSlack a i - homogeneousSelfDualSkewSlack q i| ≤ E := by
    have hf : encodePoint q = encodePoint a - T ⟨w, hw⟩ := encode_decode _
    have h := congrFun hf (.inr i)
    change homogeneousSelfDualSkewSlack q i =
      homogeneousSelfDualSkewSlack a i - T ⟨w, hw⟩ (.inr i) at h
    rw [h, sub_sub_cancel]
    exact (norm_le_pi_norm (T ⟨w, hw⟩) (.inr i)).trans hdiff
  obtain ⟨hU, hV, _⟩ := lemma_6_18 hη hη' ha hz hpart
  have hpos (i : HPositive n) :
      (0 ≤ homogeneousTerminationPrimal q i ∧ 0 ≤ homogeneousSelfDualSkewSlack q i) ∧
        0 < homogeneousTerminationPrimal q i + homogeneousSelfDualSkewSlack q i := by
    by_cases hi : i ∈ B
    · have hp : 0 < homogeneousTerminationPrimal q i := by
        have h := (abs_lt.mp ((hpc i).trans_lt hcor)).2
        have hu := (hU i hi).2
        linarith only [h, hu]
      rw [hs i hi, add_zero]
      exact ⟨⟨hp.le, le_rfl⟩, hp⟩
    · have hp : 0 < homogeneousSelfDualSkewSlack q i := by
        have h := (abs_lt.mp ((hsc i).trans_lt hcor)).2
        have hu := (hV i hi).2
        linarith only [h, hu]
      rw [hx i hi, zero_add]
      exact ⟨⟨le_rfl, hp.le⟩, hp⟩
  refine ⟨q, ?_, ⟨⟨hqa, fun i ↦ (hpos (.inl i)).1.1, (hpos (.inr ())).1.1,
    fun i ↦ (hpos (.inl i)).1.2, (hpos (.inr ())).1.2⟩, hqt, fun i ↦ (hpos i).2⟩, ?_,
    ?_, fun i ↦ ⟨hpc i, hsc i⟩⟩
  · rw [hB]
    unfold homogeneousSupportCorrection
    exact dite_eq_left hw
  · rw [hB]
    exact hx
  · rw [hB]
    exact hs

/-- A sufficiently accurate homogeneous iterate admits an exact affine
support correction that preserves positivity on the selected supports. -/
theorem homogeneousSupportCorrection_strict [Nonempty n] {P : LinearProgram m n}
    {a z : HomogeneousSelfDualPoint m n} {η : ℝ} (hη : 0 ≤ η) (hη' : η < 1)
    (ha : a ∈ homogeneousCentralNeighborhood P (homogeneousSelfDualOffsets P 1 0 1) η)
    (hz : IsHomogeneousTerminationSolution P z)
    (hpart : a.theta ≤ (1 - η) * homogeneousTerminationSize z ^ 2 /
      ((Fintype.card n : ℝ) + 1) ^ 2)
    (hcor : homogeneousSupportCorrectionNorm P {j | 0 < homogeneousTerminationPrimal z j} *
        (((Fintype.card n : ℝ) + 1) * a.theta / homogeneousTerminationSize z) <
      homogeneousTerminationThreshold η z) :
    ∃ q, homogeneousSupportCorrection P (homogeneousSelfDualOffsets P 1 0 1)
          (homogeneousTerminationPartition a) a = some q ∧
      IsHomogeneousTerminationSolution P q := by
  obtain ⟨q, hq, hstrict, _, _, _⟩ :=
    homogeneousSupportCorrection_strict_with_error hη hη' ha hz hpart hcor
  exact ⟨q, hq, hstrict⟩

/-- This strictly positive artificial-coordinate tolerance suffices to
identify the complementary face and correct the remaining affine residual. -/
noncomputable def homogeneousSupportCorrectionTolerance (P : LinearProgram m n)
    (z : HomogeneousSelfDualPoint m n) (η : ℝ) : ℝ :=
  let N := (Fintype.card n : ℝ) + 1
  let C := homogeneousSupportCorrectionNorm P {j | 0 < homogeneousTerminationPrimal z j}
  (1 - η) * homogeneousTerminationSize z ^ 2 / (N ^ 2 * (2 * (1 + C)))

private theorem homogeneousSupportCorrectionTolerance_pos {P : LinearProgram m n}
    {z : HomogeneousSelfDualPoint m n} {η : ℝ} (hη : η < 1)
    (hz : IsHomogeneousTerminationSolution P z) :
    0 < homogeneousSupportCorrectionTolerance P z η := by
  have hξ := hz.size_bounds.1
  unfold homogeneousSupportCorrectionTolerance homogeneousSupportCorrectionNorm
  exact div_pos (mul_pos (sub_pos.mpr hη) (sq_pos_of_pos hξ)) (by positivity)

/-- The data-dependent tolerance yields an exact strictly self-complementary
point from the current support and the simultaneous affine correction. -/
theorem homogeneousSupportCorrection_of_tolerance [Nonempty n] {P : LinearProgram m n}
    {a z : HomogeneousSelfDualPoint m n} {η : ℝ} (hη : 0 ≤ η) (hη' : η < 1)
    (ha : a ∈ homogeneousCentralNeighborhood P (homogeneousSelfDualOffsets P 1 0 1) η)
    (hz : IsHomogeneousTerminationSolution P z)
    (hθ : a.theta ≤ homogeneousSupportCorrectionTolerance P z η) :
    ∃ q, homogeneousSupportCorrection P (homogeneousSelfDualOffsets P 1 0 1)
          (homogeneousTerminationPartition a) a = some q ∧
      IsHomogeneousTerminationSolution P q := by
  let ξ := homogeneousTerminationSize z
  let N := (Fintype.card n : ℝ) + 1
  let C := homogeneousSupportCorrectionNorm P {j | 0 < homogeneousTerminationPrimal z j}
  let ε := homogeneousSupportCorrectionTolerance P z η
  let ζ := homogeneousTerminationThreshold η z
  have hξ : 0 < ξ := hz.size_bounds.1
  have hN : 0 < N := by positivity
  have hC : 0 ≤ C := by
    change 0 ≤ ‖supportConstraintInverse P (homogeneousSelfDualOffsets P 1 0 1)
      {j | 0 < homogeneousTerminationPrimal z j}‖
    exact norm_nonneg (supportConstraintInverse P (homogeneousSelfDualOffsets P 1 0 1)
      {j | 0 < homogeneousTerminationPrimal z j})
  have hC' : 0 < 1 + C := by linarith
  have hζ : 0 < ζ := div_pos (mul_pos (sub_pos.mpr hη') hξ) hN
  have hpart : a.theta ≤ (1 - η) * ξ ^ 2 / N ^ 2 := by
    refine hθ.trans ?_
    change (1 - η) * ξ ^ 2 / (N ^ 2 * (2 * (1 + C))) ≤ (1 - η) * ξ ^ 2 / N ^ 2
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    have hc : 1 ≤ 2 * (1 + C) := by linarith
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hc (sq_nonneg N)
  have hcor : C * (N * a.theta / ξ) < ζ := by
    have hCratio : C / (1 + C) ≤ 1 := (div_le_one hC').2 (by linarith)
    calc
      _ ≤ C * (N * ε / ξ) := by
        apply mul_le_mul_of_nonneg_left _ hC
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hθ hN.le) hξ.le
      _ = C / (1 + C) * (ζ / 2) := by
        change C * (N * ((1 - η) * ξ ^ 2 / (N ^ 2 * (2 * (1 + C)))) / ξ) =
          C / (1 + C) * (((1 - η) * ξ / N) / 2)
        field_simp [hξ.ne', hN.ne', hC'.ne']
      _ ≤ ζ / 2 := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hCratio (by positivity : 0 ≤ ζ / 2)
      _ < ζ := by linarith
  exact homogeneousSupportCorrection_strict hη hη' ha hz hpart hcor

/-- The actual homogeneous run reaches an exact strictly self-complementary
point by the stated ceiling using the simultaneous affine support correction. -/
theorem homogeneousFixedPredictorCorrectorRun_exact [Nonempty n] (P : LinearProgram m n)
    (hA : LinearIndependent ℝ P.A) {z : HomogeneousSelfDualPoint m n}
    (hz : IsHomogeneousTerminationSolution P z) :
    let ε := homogeneousSupportCorrectionTolerance P z (1 / 4)
    let ρ := predictorCorrectorUniformStep (Fintype.card (n ⊕ Unit))
    ∃ k ≤ ⌈Real.log (1 / ε) / ρ⌉₊,
      let a := (homogeneousFixedPredictorCorrectorRun P hA k).1
      ∃ q, homogeneousSupportCorrection P (homogeneousSelfDualOffsets P 1 0 1)
          (homogeneousTerminationPartition a) a = some q ∧
        IsHomogeneousTerminationSolution P q := by
  intro ε ρ
  have hε : 0 < ε := homogeneousSupportCorrectionTolerance_pos (by norm_num) hz
  have hρ : ρ ∈ Ioo (0 : ℝ) 1 := homogeneousPredictorUniformStep_mem n
  let K := ⌈Real.log (1 / ε) / ρ⌉₊
  let a := (homogeneousFixedPredictorCorrectorRun P hA K).1
  have hk : Real.log (1 / ε) ≤ (K : ℝ) * ρ := (div_le_iff₀ hρ.1).mp (Nat.le_ceil _)
  have hrate : 1 - ρ ≤ Real.exp (-ρ) := by
    have h := Real.add_one_le_exp (-ρ)
    linarith
  have ha : a.theta ≤ ε := calc
    _ = (1 - ρ) ^ K := homogeneousFixedPredictorCorrectorRun_theta P hA K
    _ ≤ Real.exp (-ρ) ^ K := pow_le_pow_left₀ (sub_nonneg.mpr hρ.2.le) hrate _
    _ = Real.exp (-(K : ℝ) * ρ) := by rw [← Real.exp_natCast_mul]; ring_nf
    _ ≤ ε := by
      rw [← Real.exp_log hε]
      apply Real.exp_le_exp.mpr
      rw [one_div, Real.log_inv] at hk
      linarith
  exact ⟨K, le_rfl, homogeneousSupportCorrection_of_tolerance (by norm_num) (by norm_num)
    (homogeneousFixedPredictorCorrectorRun P hA K).property hz ha⟩

/-- Exact support correction and homogenization return either an original
optimal pair or an explicit primal or dual infeasibility certificate. -/
theorem homogeneousFixedPredictorCorrectorRun_certificate [Nonempty n] (P : LinearProgram m n)
    (hA : LinearIndependent ℝ P.A) {z : HomogeneousSelfDualPoint m n}
    (hz : IsHomogeneousTerminationSolution P z) :
    let ε := homogeneousSupportCorrectionTolerance P z (1 / 4)
    let ρ := predictorCorrectorUniformStep (Fintype.card (n ⊕ Unit))
    ∃ k ≤ ⌈Real.log (1 / ε) / ρ⌉₊,
      let a := (homogeneousFixedPredictorCorrectorRun P hA k).1
      ∃ q, homogeneousSupportCorrection P (homogeneousSelfDualOffsets P 1 0 1)
          (homogeneousTerminationPartition a) a = some q ∧
        ((0 < q.tau ∧ q.tau⁻¹ • q.x ∈ P.primalOptimal ∧
          (q.tau⁻¹ • q.y, q.tau⁻¹ • q.s) ∈ P.dualOptimal) ∨
          (P.Aᵀ *ᵥ q.y ≤ 0 ∧ 0 < P.b ⬝ᵥ q.y) ∨
          (P.A *ᵥ q.x = 0 ∧ 0 ≤ q.x ∧ P.c ⬝ᵥ q.x < 0)) := by
  obtain ⟨k, hk, q, hc, hq⟩ := homogeneousFixedPredictorCorrectorRun_exact P hA hz
  refine ⟨k, hk, q, hc, ?_⟩
  by_cases ht : 0 < q.tau
  · exact Or.inl ⟨ht, homogeneousSelfDual_recover hq.1 hq.2.1 ht⟩
  · have hκ : 0 < q.kappa := by
      have hp := hq.2.2 (Sum.inr ())
      change 0 < q.tau + q.kappa at hp
      linarith only [hp, le_of_not_gt ht]
    exact Or.inr (homogeneousSelfDual_certificate hq.1 hq.2.1 hκ)

end Ye
