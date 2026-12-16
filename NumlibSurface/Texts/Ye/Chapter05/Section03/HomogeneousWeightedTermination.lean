/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter06.Section03.AffineSupportCorrection
import NumlibSurface.Texts.Ye.Chapter05.Section02.DenseCompatibleLSE

/-!
# Ye, Section 5.3.2: The weighted termination projection

The termination step of Section 5.3.2 of [ye1997interior] guesses $P = \{j : x_j \ge s_j\}$ and
solves a weighted least-squares problem on the predicted face: in Case 1 ($\tau \ge \kappa$) with
$\tau$ fixed, and in Case 2 ($\tau < \kappa$) with $\tau = 0$. This module defines the two cases,
normalizes the solution to restore the last equation of (HSDP), and proves that the projection
returns a strictly self-complementary solution once $\theta$ is below an explicit tolerance, at
cubic cost.

## Main definitions

* `Ye.homogeneousWeightedPartition`: the guessed partition, with ties in the primal block.
* `Ye.homogeneousWeightedTermination`: the weighted projection of the two cases.

## Main results

* `Ye.homogeneousWeightedTermination_of_tolerance`: the projection succeeds once $\theta$ is below
  the tolerance.
* `Ye.homogeneousWeightedTermination_operations_le`: the projection has cubic cost.
-/

open Matrix Set WithLp
open scoped Matrix

namespace Ye

variable {m n : Type*} [Fintype m] [Fintype n]

local notation "K" => n ⊕ Unit
local notation "R" => HomogeneousSupportRow m n
local notation "V" => HomogeneousSupportColumn m n

/-- The printed support test places ties in the primal block, including
the comparison of the two homogenizing coordinates. -/
def homogeneousWeightedPartition (a : HomogeneousSelfDualPoint m n) : Set K :=
  {j | homogeneousSelfDualSkewSlack a j ≤ homogeneousTerminationPrimal a j}

private def normalizationRow : R := .inl (.inl (.inr ()))

private noncomputable def weightedSelectedColumn (B : Set K) (j : K) : V := by
  classical
  exact if j ∈ B then .inl (.inr j) else .inr j

private noncomputable def weightedSelectedValue (B : Set K)
    (q : HomogeneousSelfDualPoint m n) (j : K) : ℝ := by
  classical
  exact if j ∈ B then homogeneousTerminationPrimal q j else homogeneousSelfDualSkewSlack q j

omit [Fintype m] [Fintype n] in
private theorem encode_weightedSelectedColumn (B : Set K)
    (q : HomogeneousSelfDualPoint m n) (j : K) :
    homogeneousSupportEncode q (weightedSelectedColumn (m := m) B j) =
      weightedSelectedValue B q j := by
  classical
  by_cases h : j ∈ B <;>
    simp only [weightedSelectedColumn, weightedSelectedValue, h, ite_true, ite_false] <;>
    cases j <;> rfl

/-- The first printed case keeps the current tau; the second fixes it at zero. -/
noncomputable def homogeneousWeightedFixedTau
    (B : Set K) (a : HomogeneousSelfDualPoint m n) : ℝ := by
  classical
  exact if (.inr () : K) ∈ B then a.tau else 0

private def unnormalizedRhs (o : HomogeneousSelfDualOffsets m n)
    (q : HomogeneousSelfDualPoint m n) : ℝ :=
  -(o.b ⬝ᵥ q.y) + o.c ⬝ᵥ q.x - o.z * q.tau

/-- The equality constraints of both printed cases, after extending the
point by explicit inactive zeros and writing the surviving slack variables. -/
def IsHomogeneousWeightedFace (P : LinearProgram m n) (B : Set K)
    (a q : HomogeneousSelfDualPoint m n) : Prop :=
  let o := homogeneousSelfDualOffsets P 1 0 1
  homogeneousSelfDualAffine P o q (unnormalizedRhs o q) ∧ q.theta = 0 ∧
    (∀ j, j ∉ B → homogeneousTerminationPrimal q j = 0) ∧
    (∀ j, j ∈ B → homogeneousSelfDualSkewSlack q j = 0) ∧
    weightedSelectedValue B q (.inr ()) = weightedSelectedValue B a (.inr ())

/-- The support matrix with the normalization row replaced by the single
prescribed homogenizing coordinate from Case 1 or Case 2. -/
noncomputable def homogeneousWeightedTerminationConstraints
    (P : LinearProgram m n) (B : Set K) (a : HomogeneousSelfDualPoint m n) :
    Matrix R V ℝ × (R → ℝ) := by
  classical
  let o := homogeneousSelfDualOffsets P 1 0 1
  let j := weightedSelectedColumn (m := m) B (.inr ())
  exact ((homogeneousSupportConstraintMatrix P o B).updateRow normalizationRow (Pi.single j 1),
    Function.update (homogeneousSupportConstraintRhs o) normalizationRow
      (weightedSelectedValue B a (.inr ())))

private theorem supportMatrix_gap_irrelevant (P : LinearProgram m n)
    (o : HomogeneousSelfDualOffsets m n) (B : Set K) (t : ℝ) :
    homogeneousSupportConstraintMatrix P { o with gap := t } B =
      homogeneousSupportConstraintMatrix P o B := by
  ext i j
  simp only [homogeneousSupportConstraintMatrix_apply]
  rcases i with (((i | i) | (i | i)) | (_ | i | i)) <;>
    rcases j with (((j | j) | (j | j)) | j) <;>
    rfl

private theorem supportNormalizationRow_apply (P : LinearProgram m n)
    (o : HomogeneousSelfDualOffsets m n) (B : Set K) (q : HomogeneousSelfDualPoint m n) :
    (homogeneousSupportConstraintMatrix P o B *ᵥ homogeneousSupportEncode q)
      normalizationRow = unnormalizedRhs o q := by
  classical
  simp only [normalizationRow, mulVec, dotProduct, homogeneousSupportConstraintMatrix_apply,
    homogeneousSupportMatrixEntry, homogeneousSelfDualSkewMatrix,
    Fintype.sum_sum_type, Fintype.sum_unique, unnormalizedRhs, neg_mul, Finset.sum_neg_distrib,
    zero_mul, add_zero, Finset.sum_const_zero]
  change -(∑ i, o.b i * q.y i) + ((∑ i, o.c i * q.x i) + -(o.z * q.tau)) = _
  ring

omit [Fintype m] [Fintype n] in
private theorem supportRhs_gap_irrelevant (o : HomogeneousSelfDualOffsets m n)
    (t : ℝ) (i : R) (hi : i ≠ normalizationRow) :
    homogeneousSupportConstraintRhs { o with gap := t } i =
      homogeneousSupportConstraintRhs o i := by
  rcases i with (((i | ⟨⟩) | j) | j)
  · rfl
  · exact (hi rfl).elim
  · rfl
  · rfl

/-- The weighted constraint matrix fixes the dominant homogenizing
coordinate and imposes the affine equations and selected zeros. -/
theorem homogeneousWeightedTermination_constraints_iff (P : LinearProgram m n)
    (B : Set K) (a q : HomogeneousSelfDualPoint m n) :
    let C := homogeneousWeightedTerminationConstraints P B a
    C.1 *ᵥ homogeneousSupportEncode q = C.2 ↔ IsHomogeneousWeightedFace P B a q := by
  classical
  intro C
  let o := homogeneousSelfDualOffsets P 1 0 1
  let o' := { o with gap := -unnormalizedRhs o q }
  let A := homogeneousSupportConstraintMatrix P o B
  let v := homogeneousSupportEncode q
  let r : R := normalizationRow
  let j := weightedSelectedColumn (m := m) B (.inr ())
  let d := weightedSelectedValue B a (.inr ())
  change A.updateRow r (Pi.single j 1) *ᵥ v =
    Function.update (homogeneousSupportConstraintRhs o) r d ↔ _
  rw [updateRow_mulVec, single_dotProduct, one_mul]
  rw [show v j = weightedSelectedValue B q (.inr ()) from encode_weightedSelectedColumn B q _]
  have hAffine :
      homogeneousSupportConstraintMatrix P o' B *ᵥ v = homogeneousSupportConstraintRhs o' ↔
        homogeneousSelfDualAffine P o q (unnormalizedRhs o q) ∧ q.theta = 0 ∧
          (∀ i, i ∉ B → homogeneousTerminationPrimal q i = 0) ∧
          (∀ i, i ∈ B → homogeneousSelfDualSkewSlack q i = 0) := by
    rw [homogeneousSupportConstraintMatrix_mulVec_iff]
    simp only [o', neg_neg]
    rfl
  rw [supportMatrix_gap_irrelevant] at hAffine
  constructor
  · intro h
    have he : A *ᵥ v = homogeneousSupportConstraintRhs o' := by
      funext i
      by_cases hi : i = r
      · subst i
        change (A *ᵥ v) r = - -unnormalizedRhs o q
        rw [neg_neg]
        exact supportNormalizationRow_apply P o B q
      · rw [supportRhs_gap_irrelevant o _ i hi]
        simpa only [Function.update_of_ne hi] using congrFun h i
    obtain ⟨hA, hθ, hp, hs⟩ := hAffine.mp he
    exact ⟨hA, hθ, hp, hs, by simpa only [Function.update_self] using congrFun h r⟩
  · rintro ⟨hA, hθ, hp, hs, hfix⟩
    have he := hAffine.mpr ⟨hA, hθ, hp, hs⟩
    funext i
    by_cases hi : i = r
    · subst i
      simpa only [Function.update_self] using hfix
    · rw [Function.update_of_ne hi, Function.update_of_ne hi]
      rw [← supportRhs_gap_irrelevant o _ i hi]
      exact congrFun he i

/-- In Case 1 the fixed primal homogenizer gives the two printed block
equations. In Case 2 the fixed slack homogenizer gives the extra gap row. -/
theorem IsHomogeneousWeightedFace.case_equations
    {P : LinearProgram m n} {B : Set K} {a q : HomogeneousSelfDualPoint m n}
    (h : IsHomogeneousWeightedFace P B a q) :
    ((.inr () : K) ∈ B →
      q.tau = a.tau ∧ q.kappa = 0 ∧ P.A *ᵥ q.x = a.tau • P.b ∧
        ∀ j, (.inl j : K) ∈ B → (P.Aᵀ *ᵥ q.y) j = a.tau * P.c j) ∧
    ((.inr () : K) ∉ B →
      q.tau = 0 ∧ q.kappa = a.kappa ∧ P.A *ᵥ q.x = 0 ∧
        (∀ j, (.inl j : K) ∈ B → (P.Aᵀ *ᵥ q.y) j = 0) ∧
        P.b ⬝ᵥ q.y - P.c ⬝ᵥ q.x = a.kappa) := by
  classical
  obtain ⟨⟨hA, hs, hk, _⟩, hθ, hX, hS, hfix⟩ := h
  rw [hθ, zero_smul, add_zero] at hA
  rw [hθ, zero_smul, sub_zero] at hs
  rw [hθ, mul_zero, add_zero] at hk
  constructor
  · intro hi
    have hτ : q.tau = a.tau := by simpa [weightedSelectedValue, hi, homogeneousTerminationPrimal]
      using hfix
    refine ⟨hτ, hS (.inr ()) hi, hτ ▸ sub_eq_zero.mp hA, fun j hj ↦ ?_⟩
    have he := congrFun hs j
    change -(P.Aᵀ *ᵥ q.y) j + q.tau * P.c j = q.s j at he
    have hz : q.s j = 0 := hS (.inl j) hj
    rw [hz, hτ] at he
    linarith only [he]
  · intro hi
    have hκ : q.kappa = a.kappa := by
      simpa [weightedSelectedValue, hi, homogeneousSelfDualSkewSlack] using hfix
    have hτ : q.tau = 0 := hX (.inr ()) hi
    rw [hτ, zero_smul, sub_zero] at hA
    rw [hτ, zero_smul, add_zero] at hs
    refine ⟨hτ, hκ, hA, fun j hj ↦ ?_, hk.trans hκ⟩
    have he := congrFun hs j
    change -(P.Aᵀ *ᵥ q.y) j = q.s j at he
    have hz : q.s j = 0 := hS (.inl j) hj
    linarith only [he, hz]

/-- The objective consists of weighted original primal and slack rows.
The target on a slack row uses the multiplier of the current iterate and
the branch's fixed value of tau, as in the printed squared objective. -/
noncomputable def homogeneousWeightedTerminationObjective (P : LinearProgram m n)
    (B : Set K) (a : HomogeneousSelfDualPoint m n) : Matrix n V ℝ × (n → ℝ) := by
  classical
  exact (fun i ↦ Pi.single (weightedSelectedColumn B (.inl i))
            ((weightedSelectedValue B a (.inl i))⁻¹),
    fun i ↦ if (.inl i : K) ∈ B then 1 else
      (-(P.Aᵀ *ᵥ a.y) i + homogeneousWeightedFixedTau B a * P.c i) / a.s i)

/-- The constrained least-squares calculation on the predicted support.
The result records the compatible dense elimination charge. -/
noncomputable def homogeneousWeightedTermination (P : LinearProgram m n)
    (a : HomogeneousSelfDualPoint m n) : Option (V → ℝ) × ℕ :=
  let B := homogeneousWeightedPartition a
  let A := homogeneousWeightedTerminationObjective P B a
  let C := homogeneousWeightedTerminationConstraints P B a
  denseCompatibleLeastSquares A.1 C.1 A.2 C.2

private theorem weightedObjective_apply (P : LinearProgram m n)
    (B : Set K) (a q : HomogeneousSelfDualPoint m n) (i : n) :
    let A := homogeneousWeightedTerminationObjective P B a
    (A.1 *ᵥ homogeneousSupportEncode q) i =
      weightedSelectedValue B q (.inl i) / weightedSelectedValue B a (.inl i) := by
  classical
  intro A
  change Pi.single (weightedSelectedColumn B (.inl i))
    ((weightedSelectedValue B a (.inl i))⁻¹) ⬝ᵥ homogeneousSupportEncode q = _
  rw [single_dotProduct, encode_weightedSelectedColumn, div_eq_mul_inv, mul_comm]

open scoped Classical in
/-- The squared norm minimized by the matrix solver is exactly the printed
sum of squared primal and multiplier residuals. -/
theorem homogeneousWeightedTermination_objective_eq
    {P : LinearProgram m n} {B : Set K} {a q : HomogeneousSelfDualPoint m n}
    (ha : a ∈ homogeneousSelfDualInterior P (homogeneousSelfDualOffsets P 1 0 1))
    (h : IsHomogeneousWeightedFace P B a q) :
    let A := homogeneousWeightedTerminationObjective P B a
    ‖toLp 2 (A.1 *ᵥ homogeneousSupportEncode q - A.2)‖ ^ 2 =
      (∑ i, if (.inl i : K) ∈ B then ((a.x i - q.x i) / a.x i) ^ 2 else
        (((P.Aᵀ *ᵥ (a.y - q.y)) i) / a.s i) ^ 2) := by
  classical
  intro A
  have ht : q.tau = homogeneousWeightedFixedTau B a := by
    by_cases hi : (.inr () : K) ∈ B
    · rw [homogeneousWeightedFixedTau, ite_eq_left hi]
      exact (h.case_equations.1 hi).1
    · rw [homogeneousWeightedFixedTau, ite_eq_right hi]
      exact (h.case_equations.2 hi).1
  have hs := h.1.2.1
  rw [h.2.1, zero_smul, sub_zero] at hs
  rw [EuclideanSpace.norm_sq_eq]
  apply Finset.sum_congr rfl
  intro i _
  rw [PiLp.toLp_apply, Real.norm_eq_abs, sq_abs, Pi.sub_apply, weightedObjective_apply]
  by_cases hi : (.inl i : K) ∈ B
  · simp only [A, homogeneousWeightedTerminationObjective, hi, ite_true, weightedSelectedValue,
      homogeneousTerminationPrimal, Sum.elim_inl]
    rw [← div_self (ha.2.1 i).ne', ← sub_div, ← neg_sub, neg_div, neg_sq]
  · have he := congrFun hs i
    change -(P.Aᵀ *ᵥ q.y) i + q.tau * P.c i = q.s i at he
    simp only [A, homogeneousWeightedTerminationObjective, hi, ite_false, weightedSelectedValue,
      homogeneousSelfDualSkewSlack, Sum.elim_inl]
    rw [← he, ht, ← sub_div, mulVec_sub, Pi.sub_apply]
    congr 2
    ring

private def scaleWeightedPoint (σ : ℝ) (q : HomogeneousSelfDualPoint m n) :
    HomogeneousSelfDualPoint m n :=
  ⟨σ • q.y, σ • q.x, σ * q.tau, σ * q.theta, σ • q.s, σ * q.kappa⟩

omit [Fintype m] [Fintype n] in
private theorem selectedValue_scaleWeightedPoint (B : Set K) (q : HomogeneousSelfDualPoint m n)
    (σ : ℝ) (i : K) :
    weightedSelectedValue B (scaleWeightedPoint σ q) i = σ * weightedSelectedValue B q i := by
  classical
  by_cases hi : i ∈ B <;> simp only [weightedSelectedValue, hi, ite_true, ite_false] <;>
    cases i <;> rfl

private theorem scaleWeightedPoint_face {P : LinearProgram m n} {B : Set K}
    {a v : HomogeneousSelfDualPoint m n}
    (hv : IsHomogeneousTerminationSolution P v)
    (hx : ∀ i, i ∉ B → homogeneousTerminationPrimal v i = 0)
    (hs : ∀ i, i ∈ B → homogeneousSelfDualSkewSlack v i = 0)
    (hpos : 0 < weightedSelectedValue B v (.inr ())) :
    let σ := weightedSelectedValue B a (.inr ()) / weightedSelectedValue B v (.inr ())
    IsHomogeneousWeightedFace P B a (scaleWeightedPoint σ v) := by
  intro σ
  have haff := homogeneousSelfDualAffine_smul hv.1.1 σ
  refine ⟨⟨haff.1, haff.2.1, haff.2.2.1, rfl⟩, ?_, ?_, ?_, ?_⟩
  · change σ * v.theta = 0
    rw [hv.2.1, mul_zero]
  · intro i hi
    rcases i with (i | ⟨⟩)
    · change σ * v.x i = 0
      rw [show v.x i = 0 from hx (.inl i) hi, mul_zero]
    · change σ * v.tau = 0
      rw [show v.tau = 0 from hx (.inr ()) hi, mul_zero]
  · intro i hi
    rcases i with (i | ⟨⟩)
    · change σ * v.s i = 0
      rw [show v.s i = 0 from hs (.inl i) hi, mul_zero]
    · change σ * v.kappa = 0
      rw [show v.kappa = 0 from hs (.inr ()) hi, mul_zero]
  · rw [selectedValue_scaleWeightedPoint, mul_comm]
    exact mul_div_cancel₀ _ hpos.ne'

private noncomputable def weightedTarget (P : LinearProgram m n) (B : Set K)
    (a : HomogeneousSelfDualPoint m n) (i : n) : ℝ := by
  classical
  exact if (.inl i : K) ∈ B then a.x i else
    -(P.Aᵀ *ᵥ a.y) i + homogeneousWeightedFixedTau B a * P.c i

private theorem weightedResidual_eq_relative (P : LinearProgram m n)
    (B : Set K) {a : HomogeneousSelfDualPoint m n} (q : HomogeneousSelfDualPoint m n)
    (ha : a ∈ homogeneousSelfDualInterior P (homogeneousSelfDualOffsets P 1 0 1)) (i : n) :
    let A := homogeneousWeightedTerminationObjective P B a
    (A.1 *ᵥ homogeneousSupportEncode q - A.2) i =
      (weightedSelectedValue B q (.inl i) - weightedTarget P B a i) /
        weightedSelectedValue B a (.inl i) := by
  classical
  intro A
  rw [Pi.sub_apply, weightedObjective_apply]
  by_cases hi : (.inl i : K) ∈ B
  · simp only [A, homogeneousWeightedTerminationObjective, weightedTarget, hi, ite_true,
      weightedSelectedValue, homogeneousTerminationPrimal, Sum.elim_inl]
    nth_rw 1 [← div_self (ha.2.1 i).ne']
    rw [← sub_div]
  · simp only [A, homogeneousWeightedTerminationObjective, weightedTarget, hi, ite_false,
      weightedSelectedValue, homogeneousSelfDualSkewSlack, Sum.elim_inl, sub_div]

/-- The fixed-branch weighted minimizer is normalized after computing it. -/
noncomputable def homogeneousWeightedNormalize (P : LinearProgram m n)
    (q : HomogeneousSelfDualPoint m n) : HomogeneousSelfDualPoint m n :=
  let o := homogeneousSelfDualOffsets P 1 0 1
  scaleWeightedPoint (-o.gap / unnormalizedRhs o q) q

private theorem homogeneousWeightedNormalize_strict
    {P : LinearProgram m n} {B : Set K} {a q : HomogeneousSelfDualPoint m n}
    (h : IsHomogeneousWeightedFace P B a q)
    (hpos : ∀ i, 0 < weightedSelectedValue B q i) :
    IsHomogeneousTerminationSolution P (homogeneousWeightedNormalize P q) := by
  classical
  let o := homogeneousSelfDualOffsets P 1 0 1
  let r := unnormalizedRhs o q
  obtain ⟨haff, hθ, hx, hs, _⟩ := h
  have hcoord (i : K) : 0 ≤ homogeneousTerminationPrimal q i ∧
      0 ≤ homogeneousSelfDualSkewSlack q i ∧
      0 < homogeneousTerminationPrimal q i + homogeneousSelfDualSkewSlack q i := by
    have hi := hpos i
    by_cases hB : i ∈ B
    · rw [weightedSelectedValue, ite_eq_left hB] at hi
      rw [hs i hB, add_zero]
      exact ⟨hi.le, le_rfl, hi⟩
    · rw [weightedSelectedValue, ite_eq_right hB] at hi
      rw [hx i hB, zero_add]
      exact ⟨le_rfl, hi.le, hi⟩
  have hX : 0 ≤ q.x := fun i ↦ (hcoord (.inl i)).1
  have hS : 0 ≤ q.s := fun i ↦ (hcoord (.inl i)).2.1
  have hp : 0 < q.tau + q.kappa := (hcoord (.inr ())).2.2
  have hpair := homogeneousSelfDualAffine_pairing (homogeneousSelfDualStart_affine P 1 0 1) haff
  change (1 : n → ℝ) ⬝ᵥ q.s + q.x ⬝ᵥ (1 : n → ℝ) + 1 * q.kappa + q.tau * 1 +
    1 * r + q.theta * -o.gap = 0 at hpair
  rw [hθ, zero_mul, add_zero, one_mul, one_mul, mul_one] at hpair
  have hr : r < 0 := by
    have he := dotProduct_nonneg_of_nonneg (show (0 : n → ℝ) ≤ 1 by simp) hS
    have hf := dotProduct_nonneg_of_nonneg hX (show (0 : n → ℝ) ≤ 1 by simp)
    linarith only [he, hf, hp, hpair]
  have hgap : 0 < o.gap := by
    dsimp only [o]
    rw [homogeneousSelfDualOffsets_unitStart]
    positivity
  let σ := -o.gap / r
  have hσ : 0 < σ := div_pos_of_neg_of_neg (neg_neg_of_pos hgap) hr
  have hnorm := homogeneousSelfDualAffine_smul haff σ
  have he : σ * r = -o.gap := div_mul_cancel₀ _ hr.ne
  change homogeneousSelfDualAffine P o (scaleWeightedPoint σ q) (σ * r) at hnorm
  rw [he] at hnorm
  refine ⟨⟨hnorm, smul_nonneg hσ.le hX, mul_nonneg hσ.le (hcoord (.inr ())).1,
    smul_nonneg hσ.le hS, mul_nonneg hσ.le (hcoord (.inr ())).2.1⟩, ?_, fun i ↦ ?_⟩
  · change σ * q.theta = 0
    rw [hθ, mul_zero]
  · have hpos := mul_pos hσ (hcoord i).2.2
    rw [mul_add] at hpos
    cases i <;> exact hpos

private theorem weightedTermination_of_small_candidate
    {P : LinearProgram m n} {a v : HomogeneousSelfDualPoint m n}
    (ha : a ∈ homogeneousSelfDualInterior P (homogeneousSelfDualOffsets P 1 0 1))
    (hv : IsHomogeneousWeightedFace P (homogeneousWeightedPartition a) a v)
    (hfit : let B := homogeneousWeightedPartition a
      let A := homogeneousWeightedTerminationObjective P B a
      ‖toLp 2 (A.1 *ᵥ homogeneousSupportEncode v - A.2)‖ ≤ 1 / 4)
    (htarget : ∀ i, let B := homogeneousWeightedPartition a
      |weightedTarget P B a i - weightedSelectedValue B a (.inl i)| ≤
        weightedSelectedValue B a (.inl i) / 4) :
    ∃ w, (homogeneousWeightedTermination P a).1 = some w ∧
      IsHomogeneousTerminationSolution P
        (homogeneousWeightedNormalize P (homogeneousSupportDecode w)) := by
  classical
  let B := homogeneousWeightedPartition a
  let A := homogeneousWeightedTerminationObjective P B a
  let C := homogeneousWeightedTerminationConstraints P B a
  have hcv : C.1 *ᵥ homogeneousSupportEncode v = C.2 :=
    (homogeneousWeightedTermination_constraints_iff P B a v).mpr hv
  obtain ⟨w, hw, hmin⟩ := denseCompatibleLeastSquares_exists A.1 C.1 A.2
    ⟨homogeneousSupportEncode v, hcv⟩
  let q := homogeneousSupportDecode w
  have he : homogeneousSupportEncode q = w := homogeneousSupportEncode_decode w
  have hf : C.1 *ᵥ homogeneousSupportEncode q = C.2 := by
    rw [he]
    have hh := hmin.feasible
    rw [toEuclideanLin_toLp] at hh
    exact congrArg ofLp hh
  have hql : IsHomogeneousWeightedFace P B a q :=
    (homogeneousWeightedTermination_constraints_iff P B a q).mp hf
  have hmin' := hmin.le (toLp 2 (homogeneousSupportEncode v))
    (by rw [toEuclideanLin_toLp, hcv])
  have hnorm : ‖toLp 2 (A.1 *ᵥ homogeneousSupportEncode q - A.2)‖ ≤ 1 / 4 := by
    rw [he]
    simpa only [toEuclideanLin_toLp, WithLp.toLp_sub] using hmin'.trans hfit
  have haPos (i : K) : 0 < weightedSelectedValue B a i := by
    by_cases hi : i ∈ B
    · rw [weightedSelectedValue, ite_eq_left hi]
      rcases i with (i | ⟨⟩)
      · exact ha.2.1 i
      · exact ha.2.2.1
    · rw [weightedSelectedValue, ite_eq_right hi]
      rcases i with (i | ⟨⟩)
      · exact ha.2.2.2.1 i
      · exact ha.2.2.2.2
  refine ⟨w, hw, homogeneousWeightedNormalize_strict hql ?_⟩
  rintro (i | ⟨⟩)
  · let t := weightedTarget P B a i
    let d := weightedSelectedValue B a (.inl i)
    let x := weightedSelectedValue B q (.inl i)
    have hn := (PiLp.norm_apply_le
      (toLp 2 (A.1 *ᵥ homogeneousSupportEncode q - A.2)) i).trans hnorm
    have hcoord : |(x - t) / d| ≤ 1 / 4 := by
      rw [← weightedResidual_eq_relative P B q ha i]
      exact hn
    have hd : 0 < d := haPos _
    rw [abs_div, abs_of_pos hd, div_le_iff₀ hd] at hcoord
    have h₁ := (abs_le.mp hcoord).1
    have h₂ := (abs_le.mp (htarget i)).1
    change - (d / 4) ≤ t - d at h₂
    change 0 < x
    linarith only [h₁, h₂, hd]
  · rw [hql.2.2.2.2]
    exact haPos _

/-- At the support-identification threshold, both tie conventions select
the same face. The projected iterate has no comparison at equality. -/
theorem homogeneousWeightedPartition_eq [Nonempty n] {P : LinearProgram m n}
    {a z : HomogeneousSelfDualPoint m n} {η : ℝ} (hη : 0 ≤ η) (hη' : η < 1)
    (ha : a ∈ homogeneousCentralNeighborhood P (homogeneousSelfDualOffsets P 1 0 1) η)
    (hz : IsHomogeneousTerminationSolution P z)
    (hpart : a.theta ≤ (1 - η) * homogeneousTerminationSize z ^ 2 /
      ((Fintype.card n : ℝ) + 1) ^ 2) :
    homogeneousWeightedPartition a = homogeneousTerminationPartition a := by
  obtain ⟨hU, hV, hB⟩ := lemma_6_18 hη hη' ha hz hpart
  rw [hB]
  refine Set.ext fun i ↦ ⟨fun hi ↦ ?_, fun hi ↦ ?_⟩
  · change homogeneousSelfDualSkewSlack a i ≤ homogeneousTerminationPrimal a i at hi
    by_contra h
    exact hi.not_gt ((hV i h).1.trans_le (hV i h).2)
  · exact ((hU i hi).1.trans_le (hU i hi).2).le

private theorem weightedSelectedValue_le_card
    {P : LinearProgram m n} {v : HomogeneousSelfDualPoint m n}
    (hv : IsHomogeneousTerminationSolution P v) (B : Set K) (i : K) :
    weightedSelectedValue B v i ≤ (Fintype.card n : ℝ) + 1 := by
  classical
  have hU (j : K) : 0 ≤ homogeneousTerminationPrimal v j := by
    rcases j with (j | ⟨⟩)
    · exact hv.1.2.1 j
    · exact hv.1.2.2.1
  have hV (j : K) : 0 ≤ homogeneousSelfDualSkewSlack v j := by
    rcases j with (j | ⟨⟩)
    · exact hv.1.2.2.2.1 j
    · exact hv.1.2.2.2.2
  have he : weightedSelectedValue B v i ≤
      homogeneousTerminationPrimal v i + homogeneousSelfDualSkewSlack v i := by
    by_cases hi : i ∈ B
    · rw [weightedSelectedValue, ite_eq_left hi]
      exact le_add_of_nonneg_right (hV i)
    · rw [weightedSelectedValue, ite_eq_right hi]
      exact le_add_of_nonneg_left (hU i)
  rw [← hv.augmented_properties.1]
  exact he.trans (Finset.single_le_sum
    (f := fun j ↦ homogeneousTerminationPrimal v j + homogeneousSelfDualSkewSlack v j)
    (fun j _ ↦ add_nonneg (hU j) (hV j)) (Finset.mem_univ i))

private theorem weightedTarget_shift [Nonempty n] {P : LinearProgram m n}
    {a z : HomogeneousSelfDualPoint m n}
    {η : ℝ} (hη : 0 ≤ η) (hη' : η < 1)
    (ha : a ∈ homogeneousCentralNeighborhood P (homogeneousSelfDualOffsets P 1 0 1) η)
    (hz : IsHomogeneousTerminationSolution P z)
    (hpart : a.theta ≤ (1 - η) * homogeneousTerminationSize z ^ 2 /
      ((Fintype.card n : ℝ) + 1) ^ 2) (i : n) :
    let o := homogeneousSelfDualOffsets P 1 0 1
    let B := homogeneousWeightedPartition a
    |weightedTarget P B a i - weightedSelectedValue B a (.inl i)| ≤
      a.theta * ‖o.c‖ +
        (((Fintype.card n : ℝ) + 1) * a.theta / homogeneousTerminationSize z) * ‖P.c‖ := by
  classical
  intro o B
  let T := ((Fintype.card n : ℝ) + 1) * a.theta / homogeneousTerminationSize z
  have hθ : 0 < a.theta := (homogeneousTermination_augmented_product_bounds hη ha).1
  have hT : 0 ≤ T := div_nonneg (mul_nonneg (by positivity) hθ.le) hz.size_bounds.1.le
  have hB : B = {j | 0 < homogeneousTerminationPrimal z j} :=
    (homogeneousWeightedPartition_eq hη hη' ha hz hpart).trans
      (lemma_6_18 hη hη' ha hz hpart).2.2
  by_cases hi : (.inl i : K) ∈ B
  · simp only [weightedTarget, weightedSelectedValue, hi, ite_true,
      homogeneousTerminationPrimal, Sum.elim_inl, sub_self, abs_zero]
    exact add_nonneg (mul_nonneg hθ.le (norm_nonneg _)) (mul_nonneg hT (norm_nonneg _))
  simp only [weightedTarget, weightedSelectedValue, hi, ite_false, homogeneousSelfDualSkewSlack,
    Sum.elim_inl]
  have hS := congrFun ha.1.1.2.1 i
  change -(P.Aᵀ *ᵥ a.y) i + a.tau * P.c i - a.theta * o.c i = a.s i at hS
  have he : -(P.Aᵀ *ᵥ a.y) i + homogeneousWeightedFixedTau B a * P.c i - a.s i =
      a.theta * o.c i + (homogeneousWeightedFixedTau B a - a.tau) * P.c i := by
    rw [← hS]
    ring
  have hk : |homogeneousWeightedFixedTau B a - a.tau| ≤ T := by
    by_cases hj : (.inr () : K) ∈ B
    · rw [homogeneousWeightedFixedTau, ite_eq_left hj, sub_self, abs_zero]
      exact hT
    · have hzτ : ¬ 0 < z.tau := by
        intro h
        apply hj
        rw [hB]
        exact h
      have hzκ : 0 < z.kappa := by
        have hh := hz.2.2 (.inr ())
        change 0 < z.tau + z.kappa at hh
        linarith only [hh, le_of_not_gt hzτ]
      have hh := (homogeneousTermination_coordinate_bounds hη hη' ha hz
        (.inr ())).2 hzκ
      rw [homogeneousWeightedFixedTau, ite_eq_right hj, zero_sub, abs_neg, abs_of_pos ha.1.2.2.1]
      exact hh.1.le
  rw [he]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos hθ]
  apply add_le_add
  · exact mul_le_mul_of_nonneg_left (norm_le_pi_norm o.c i) hθ.le
  · exact mul_le_mul hk (norm_le_pi_norm P.c i) (abs_nonneg _) hT

/-- A nearby homogeneous iterate admits both the printed weighted solve and
a strictly self-complementary normalized output. The error budget contains
the cost of fixing the dominant homogenizing coordinate and the shift of
the printed slack objective's target from the current slack. -/
theorem homogeneousWeightedTermination_strict [Nonempty n] {P : LinearProgram m n}
    {a z : HomogeneousSelfDualPoint m n} {η : ℝ} (hη : 0 ≤ η) (hη' : η < 1)
    (ha : a ∈ homogeneousCentralNeighborhood P (homogeneousSelfDualOffsets P 1 0 1) η)
    (hz : IsHomogeneousTerminationSolution P z)
    (hpart : a.theta ≤ (1 - η) * homogeneousTerminationSize z ^ 2 /
      ((Fintype.card n : ℝ) + 1) ^ 2)
    (hclose :
      let N := (Fintype.card n : ℝ) + 1
      let ζ := homogeneousTerminationThreshold η z
      let T := N * a.theta / homogeneousTerminationSize z
      let E := homogeneousSupportCorrectionNorm P {j | 0 < homogeneousTerminationPrimal z j} * T
      let o := homogeneousSelfDualOffsets P 1 0 1
      E * (1 + 2 * N / ζ) + (a.theta * ‖o.c‖ + T * ‖P.c‖) ≤ ζ / (4 * N)) :
    ∃ w, (homogeneousWeightedTermination P a).1 = some w ∧
      IsHomogeneousTerminationSolution P
        (homogeneousWeightedNormalize P (homogeneousSupportDecode w)) := by
  classical
  let B := homogeneousWeightedPartition a
  let A := homogeneousWeightedTerminationObjective P B a
  let N := (Fintype.card n : ℝ) + 1
  let ζ := homogeneousTerminationThreshold η z
  let T := N * a.theta / homogeneousTerminationSize z
  let E := homogeneousSupportCorrectionNorm P {j | 0 < homogeneousTerminationPrimal z j} * T
  let o := homogeneousSelfDualOffsets P 1 0 1
  let D := a.theta * ‖o.c‖ + T * ‖P.c‖
  let W := E * (1 + 2 * N / ζ)
  change W + D ≤ ζ / (4 * N) at hclose
  have hξ : 0 < homogeneousTerminationSize z := hz.size_bounds.1
  have hN₁ : 1 ≤ N := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hN : 0 < N := zero_lt_one.trans_le hN₁
  have hζ : 0 < ζ := div_pos (mul_pos (sub_pos.mpr hη') hξ) hN
  have hθ : 0 < a.theta := (homogeneousTermination_augmented_product_bounds hη ha).1
  have hT : 0 ≤ T := div_nonneg (mul_nonneg hN.le hθ.le) hξ.le
  have hE : 0 ≤ E := mul_nonneg (homogeneousSupportCorrectionNorm_nonneg _ _) hT
  have hD : 0 ≤ D := add_nonneg (mul_nonneg hθ.le (norm_nonneg _))
    (mul_nonneg hT (norm_nonneg _))
  have hEW : E ≤ W := le_mul_of_one_le_right hE
    (le_add_of_nonneg_right (by positivity : 0 ≤ 2 * N / ζ))
  have hW : 0 ≤ W := hE.trans hEW
  have hζ₄ : ζ / (4 * N) ≤ ζ / 4 := by
    exact div_le_div_of_nonneg_left hζ.le (by norm_num) (by linarith only [hN₁])
  have hE₄ : E ≤ ζ / 4 := (hEW.trans ((le_add_of_nonneg_right hD).trans hclose)).trans hζ₄
  have hD₄ : D ≤ ζ / 4 := ((le_add_of_nonneg_left hW).trans hclose).trans hζ₄
  have hE' : E < ζ := by linarith only [hE₄, hζ]
  obtain ⟨v, _, hv, hzeroU, hzeroV, herr⟩ :=
    homogeneousSupportCorrection_strict_with_error hη hη' ha hz hpart hE'
  have hBa : B = homogeneousTerminationPartition a :=
    homogeneousWeightedPartition_eq hη hη' ha hz hpart
  have hBz : B = {j | 0 < homogeneousTerminationPrimal z j} :=
    hBa.trans (lemma_6_18 hη hη' ha hz hpart).2.2
  have haζ (i : K) : ζ ≤ weightedSelectedValue B a i := by
    obtain ⟨hU, hV, _⟩ := lemma_6_18 hη hη' ha hz hpart
    by_cases hi : i ∈ B
    · rw [weightedSelectedValue, ite_eq_left hi]
      rw [hBz] at hi
      exact (hU i hi).2
    · rw [weightedSelectedValue, ite_eq_right hi]
      rw [hBz] at hi
      exact (hV i hi).2
  have he (i : K) : |weightedSelectedValue B a i - weightedSelectedValue B v i| ≤ E := by
    by_cases hi : i ∈ B
    · simpa only [weightedSelectedValue, hi, ite_true] using (herr i).1
    · simpa only [weightedSelectedValue, hi, ite_false] using (herr i).2
  let i₀ : K := .inr ()
  let s := weightedSelectedValue B v i₀
  let σ := weightedSelectedValue B a i₀ / s
  have hs : ζ / 2 ≤ s := by
    have he₀ := (abs_le.mp (he i₀)).2
    linarith only [haζ i₀, he₀, hE₄, hζ]
  have hs₀ : 0 < s := (half_pos hζ).trans_le hs
  have hσ : |σ - 1| ≤ 2 * E / ζ := by
    have h := he i₀
    change |weightedSelectedValue B a i₀ - s| ≤ E at h
    change |weightedSelectedValue B a i₀ / s - 1| ≤ _
    rw [← div_self hs₀.ne', ← sub_div, abs_div, abs_of_pos hs₀]
    calc
      _ ≤ E / s := div_le_div_of_nonneg_right h hs₀.le
      _ ≤ E / (ζ / 2) := div_le_div_of_nonneg_left hE (half_pos hζ) hs
      _ = _ := by ring
  let q := scaleWeightedPoint σ v
  have hq : IsHomogeneousWeightedFace P B a q :=
    scaleWeightedPoint_face hv (by rwa [hBa]) (by rwa [hBa]) hs₀
  have hqW (i : K) : |weightedSelectedValue B q i - weightedSelectedValue B a i| ≤ W := by
    have hv₀ : 0 ≤ weightedSelectedValue B v i := by
      have hei := (abs_le.mp (he i)).2
      linarith only [hei, haζ i, hζ, hE₄]
    change |weightedSelectedValue B (scaleWeightedPoint σ v) i - _| ≤ W
    rw [selectedValue_scaleWeightedPoint]
    let x := weightedSelectedValue B v i
    let y := weightedSelectedValue B a i
    change |σ * x - y| ≤ W
    rw [show σ * x - y = (σ - 1) * x + (x - y) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg hv₀, abs_sub_comm x y]
    have hb := mul_le_mul hσ (weightedSelectedValue_le_card hv B i) hv₀
      (by positivity : 0 ≤ 2 * E / ζ)
    exact (add_le_add hb (he i)).trans_eq (by dsimp only [W]; ring)
  have hshift (i : n) : |weightedTarget P B a i - weightedSelectedValue B a (.inl i)| ≤ D :=
    weightedTarget_shift hη hη' ha hz hpart i
  have htarget (i : n) :
      |weightedTarget P B a i - weightedSelectedValue B a (.inl i)| ≤
        weightedSelectedValue B a (.inl i) / 4 :=
    (hshift i).trans (hD₄.trans (div_le_div_of_nonneg_right (haζ _) (by norm_num)))
  let r := A.1 *ᵥ homogeneousSupportEncode q - A.2
  have hpt (i : n) : |r i| ≤ 1 / (4 * N) := by
    let x := weightedSelectedValue B q (.inl i)
    let d := weightedSelectedValue B a (.inl i)
    let t := weightedTarget P B a i
    have hd : 0 < d := hζ.trans_le (haζ _)
    rw [show r i = (x - t) / d from weightedResidual_eq_relative P B q ha.1 i,
      abs_div, abs_of_pos hd]
    have hdiff : |x - t| ≤ W + D := by
      rw [show x - t = (x - d) + -(t - d) by ring]
      exact (abs_add_le _ _).trans (by rw [abs_neg]; exact add_le_add (hqW _) (hshift i))
    calc
      _ ≤ (W + D) / d := div_le_div_of_nonneg_right hdiff hd.le
      _ ≤ (W + D) / ζ := div_le_div_of_nonneg_left (add_nonneg hW hD) hζ (haζ _)
      _ ≤ (ζ / (4 * N)) / ζ := div_le_div_of_nonneg_right hclose hζ.le
      _ = _ := by field_simp [hζ.ne', hN.ne']
  have htop : ‖toLp ⊤ r‖ ≤ 1 / (4 * N) := by
    rw [PiLp.norm_eq_ciSup]
    exact Real.iSup_le (fun i ↦ hpt i) (by positivity)
  have hsqrt : Real.sqrt (Fintype.card n : ℝ) ≤ N := by
    apply (Real.sqrt_le_iff).2
    exact ⟨hN.le, by
      dsimp only [N]
      nlinarith only [sq_nonneg (Fintype.card n : ℝ), Nat.cast_nonneg (α := ℝ) (Fintype.card n)]⟩
  have hfit : ‖toLp 2 r‖ ≤ 1 / 4 := by
    refine (PiLp.norm_toLp_two_le_sqrt_card_mul_norm_toLp_top r).trans ?_
    refine (mul_le_mul hsqrt htop (norm_nonneg _) hN.le).trans_eq ?_
    field_simp [hN.ne']
  exact weightedTermination_of_small_candidate ha.1 hq hfit htarget

/-- Lift the printed primal and multiplier variables to the full slack
form before renormalization, assuming the two or three printed equations. -/
theorem exists_homogeneousWeightedFace_of_case_equations
    {P : LinearProgram m n} {B : Set K} {a : HomogeneousSelfDualPoint m n}
    (ha : 0 < a.tau) (x : n → ℝ) (y : m → ℝ)
    (hx : ∀ i, (.inl i : K) ∉ B → x i = 0)
    (hA : P.A *ᵥ x = homogeneousWeightedFixedTau B a • P.b)
    (hS : ∀ i, (.inl i : K) ∈ B → (P.Aᵀ *ᵥ y) i = homogeneousWeightedFixedTau B a * P.c i)
    (hκ : (.inr () : K) ∉ B → P.b ⬝ᵥ y - P.c ⬝ᵥ x = a.kappa) :
    ∃ q, IsHomogeneousWeightedFace P B a q ∧ q.x = x ∧ q.y = y := by
  classical
  let t := homogeneousWeightedFixedTau B a
  let s := -(P.Aᵀ *ᵥ y) + t • P.c
  let k := if (.inr () : K) ∈ B then 0 else a.kappa
  let q : HomogeneousSelfDualPoint m n := ⟨y, x, t, 0, s, k⟩
  have hs (i : n) (hi : (.inl i : K) ∈ B) : s i = 0 := by
    change -(P.Aᵀ *ᵥ y) i + t * P.c i = 0
    rw [hS i hi]
    exact neg_add_cancel _
  have hk : P.b ⬝ᵥ y - P.c ⬝ᵥ x = k := by
    by_cases hi : (.inr () : K) ∈ B
    · have ht : 0 < t := by simpa [t, homogeneousWeightedFixedTau, hi] using ha
      have hxs : x ⬝ᵥ s = 0 := by
        unfold dotProduct
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        by_cases hie : (.inl i : K) ∈ B
        · rw [hs i hie, mul_zero]
        · rw [hx i hie, zero_mul]
      have hxy : x ⬝ᵥ (P.Aᵀ *ᵥ y) = y ⬝ᵥ (P.A *ᵥ x) := by
        rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
      dsimp only [s] at hxs
      rw [dotProduct_add, dotProduct_neg, hxy, hA, dotProduct_smul, dotProduct_smul] at hxs
      change -(t * (y ⬝ᵥ P.b)) + t * (x ⬝ᵥ P.c) = 0 at hxs
      have hh : t * (P.b ⬝ᵥ y - P.c ⬝ᵥ x) = 0 := by
        rw [dotProduct_comm P.b y, dotProduct_comm P.c x]
        linear_combination -hxs
      dsimp only [k]
      rw [ite_eq_left hi]
      exact (mul_eq_zero.mp hh).resolve_left ht.ne'
    · dsimp only [k]
      rw [ite_eq_right hi]
      exact hκ hi
  refine ⟨q, ⟨⟨?_, ?_, ?_, rfl⟩, rfl, ?_, ?_, ?_⟩, rfl, rfl⟩
  · change P.A *ᵥ x - t • P.b + (0 : ℝ) • _ = 0
    rw [zero_smul, add_zero, hA, sub_self]
  · change s - (0 : ℝ) • _ = s
    rw [zero_smul, sub_zero]
  · change P.b ⬝ᵥ y - P.c ⬝ᵥ x + _ * 0 = k
    simpa only [mul_zero, add_zero] using hk
  · rintro (i | ⟨⟩) hi
    · exact hx i hi
    · change t = 0
      dsimp only [t]
      rw [homogeneousWeightedFixedTau, ite_eq_right hi]
  · rintro (i | ⟨⟩) hi
    · exact hs i hi
    · change k = 0
      dsimp only [k]
      rw [ite_eq_left hi]
  · by_cases hi : (.inr () : K) ∈ B
    · simp only [weightedSelectedValue, hi, ite_true, homogeneousTerminationPrimal, Sum.elim_inr]
      exact ite_eq_left hi
    · simp only [weightedSelectedValue, hi, ite_false, homogeneousSelfDualSkewSlack, Sum.elim_inr]
      exact ite_eq_right hi

/-- The dense compatible weighted face solve has a cubic arithmetic charge.
Independent original rows ensure the stated dimension premise. -/
theorem homogeneousWeightedTermination_operations_le (P : LinearProgram m n)
    (a : HomogeneousSelfDualPoint m n) (hm : Fintype.card m ≤ Fintype.card n) :
    (homogeneousWeightedTermination P a).2 ≤ 24 * (8 * (Fintype.card n + 1)) ^ 3 := by
  classical
  unfold homogeneousWeightedTermination
  apply denseCompatibleLeastSquares_operations_le
  · simp only [HomogeneousSupportColumn, HomogeneousSupportRow, Fintype.card_sum,
      Fintype.card_unit]
    omega
  · omega

private noncomputable def weightedTerminationErrorCoefficient
    (P : LinearProgram m n) (z : HomogeneousSelfDualPoint m n) (η : ℝ) : ℝ :=
  let N := (Fintype.card n : ℝ) + 1
  let ξ := homogeneousTerminationSize z
  let ζ := homogeneousTerminationThreshold η z
  let C := homogeneousSupportCorrectionNorm P {j | 0 < homogeneousTerminationPrimal z j}
  let o := homogeneousSelfDualOffsets P 1 0 1
  C * (N / ξ) * (1 + 2 * N / ζ) + ‖o.c‖ + (N / ξ) * ‖P.c‖

private theorem weightedTerminationErrorCoefficient_nonneg
    {P : LinearProgram m n} {z : HomogeneousSelfDualPoint m n} {η : ℝ}
    (hη : η < 1) (hz : IsHomogeneousTerminationSolution P z) :
    0 ≤ weightedTerminationErrorCoefficient P z η := by
  have hξ := hz.size_bounds.1
  have hζ : 0 < homogeneousTerminationThreshold η z :=
    div_pos (mul_pos (sub_pos.mpr hη) hξ) (by positivity)
  have hC := homogeneousSupportCorrectionNorm_nonneg P {j | 0 < homogeneousTerminationPrimal z j}
  unfold weightedTerminationErrorCoefficient
  positivity

/-- An explicit artificial-coordinate tolerance for both weighted
termination cases, in terms of the normalized strict-face margin and
the affine support correction norm. -/
noncomputable def homogeneousWeightedTerminationTolerance
    (P : LinearProgram m n) (z : HomogeneousSelfDualPoint m n) (η : ℝ) : ℝ :=
  let N := (Fintype.card n : ℝ) + 1
  let ξ := homogeneousTerminationSize z
  let ζ := homogeneousTerminationThreshold η z
  let C := weightedTerminationErrorCoefficient P z η
  min ((1 - η) * ξ ^ 2 / N ^ 2) (ζ / (4 * N * (1 + C)))

/-- The weighted termination threshold is positive at a strict optimum. -/
theorem homogeneousWeightedTerminationTolerance_pos
    {P : LinearProgram m n} {z : HomogeneousSelfDualPoint m n} {η : ℝ}
    (hη : η < 1) (hz : IsHomogeneousTerminationSolution P z) :
    0 < homogeneousWeightedTerminationTolerance P z η := by
  have hξ := hz.size_bounds.1
  have hη' := sub_pos.mpr hη
  have hζ : 0 < homogeneousTerminationThreshold η z :=
    div_pos (mul_pos hη' hξ) (by positivity)
  have hC := weightedTerminationErrorCoefficient_nonneg hη hz
  unfold homogeneousWeightedTerminationTolerance
  exact lt_min (by positivity) (by positivity)

/-- The printed projection succeeds once the artificial coordinate reaches
the weighted termination tolerance. -/
theorem homogeneousWeightedTermination_of_tolerance [Nonempty n] {P : LinearProgram m n}
    {a z : HomogeneousSelfDualPoint m n} {η : ℝ} (hη : 0 ≤ η) (hη' : η < 1)
    (ha : a ∈ homogeneousCentralNeighborhood P (homogeneousSelfDualOffsets P 1 0 1) η)
    (hz : IsHomogeneousTerminationSolution P z)
    (hθ : a.theta ≤ homogeneousWeightedTerminationTolerance P z η) :
    ∃ w, (homogeneousWeightedTermination P a).1 = some w ∧
      IsHomogeneousTerminationSolution P
        (homogeneousWeightedNormalize P (homogeneousSupportDecode w)) := by
  let N := (Fintype.card n : ℝ) + 1
  let ξ := homogeneousTerminationSize z
  let ζ := homogeneousTerminationThreshold η z
  let C := weightedTerminationErrorCoefficient P z η
  have hC : 0 ≤ C := weightedTerminationErrorCoefficient_nonneg hη' hz
  have hC' : 0 < 1 + C := by linarith
  have hN : 0 < N := by dsimp only [N]; positivity
  have hζ : 0 < ζ := div_pos (mul_pos (sub_pos.mpr hη') hz.size_bounds.1) hN
  change a.theta ≤ min ((1 - η) * ξ ^ 2 / N ^ 2) (ζ / (4 * N * (1 + C))) at hθ
  refine homogeneousWeightedTermination_strict hη hη' ha hz (hθ.trans (min_le_left _ _)) ?_
  dsimp only
  have he :
      homogeneousSupportCorrectionNorm P {j | 0 < homogeneousTerminationPrimal z j} *
          (N * a.theta / ξ) * (1 + 2 * N / ζ) +
        (a.theta * ‖(homogeneousSelfDualOffsets P 1 0 1).c‖ + (N * a.theta / ξ) * ‖P.c‖) =
      a.theta * C := by
    change _ = a.theta *
      (homogeneousSupportCorrectionNorm P {j | 0 < homogeneousTerminationPrimal z j} *
        (N / ξ) * (1 + 2 * N / ζ) + ‖(homogeneousSelfDualOffsets P 1 0 1).c‖ +
        (N / ξ) * ‖P.c‖)
    ring
  rw [he]
  calc
    _ ≤ ζ / (4 * N * (1 + C)) * C :=
      mul_le_mul_of_nonneg_right (hθ.trans (min_le_right _ _)) hC
    _ = (ζ / (4 * N)) * (C / (1 + C)) := by
      field_simp [hN.ne', hC'.ne']
    _ ≤ ζ / (4 * N) := mul_le_of_le_one_right (by positivity) ((div_le_one hC').mpr (by linarith))

end Ye
