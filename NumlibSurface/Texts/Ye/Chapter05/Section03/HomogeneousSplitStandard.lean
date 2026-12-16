/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter06.Section03.Threshold
import NumlibSurface.Texts.Ye.Chapter05.Section03.OneRowCentralCap

/-!
# Ye, Section 5.3.2: Split standard form of (HSDP)

(HSDP) of [ye1997interior] at the all-ones start, written as a standard-form linear program with two
nonnegative columns for each free variable and an explicit slack. Feasible points, objectives and
optimal solutions correspond, and independent rows of $A$ give independent rows of the split
program.

## Main definitions

* `Ye.homogeneousSplitStandard`: the split standard form.
* `Ye.homogeneousSplitPoint`, `Ye.homogeneousSplitLift`: the two maps between the forms.
-/

open Matrix Set
open scoped Matrix BigOperators

namespace Ye

variable {m n : Type*} [Fintype m] [Fintype n]

local notation "F" => m ⊕ Unit
local notation "K" => n ⊕ Unit
local notation "R" => (m ⊕ Unit) ⊕ (n ⊕ Unit)
local notation "V" => (m ⊕ Unit) ⊕ ((m ⊕ Unit) ⊕ ((n ⊕ Unit) ⊕ (n ⊕ Unit)))

/-- The all-ones-start HSD standard form, with two columns for each
free multiplier and artificial coordinate, and explicit nonnegative slack. -/
noncomputable def homogeneousSplitStandard (P : LinearProgram m n) : LinearProgram R V := by
  classical
  let o := homogeneousSelfDualOffsets P 1 0 1
  let H := homogeneousSelfDualSkewMatrix P o
  exact ⟨(fun
    | i, .inl j => H i (.inl j)
    | i, .inr (.inl j) => -H i (.inl j)
    | i, .inr (.inr (.inl j)) => H i (.inr j)
    | .inl _, .inr (.inr (.inr _)) => 0
    | .inr i, .inr (.inr (.inr j)) => if i = j then -1 else 0),
    homogeneousSelfDualSkewRhs o,
    (fun
    | .inl (.inr _) => o.gap
    | .inr (.inl (.inr _)) => -o.gap
    | _ => 0)⟩

/-- Subtract the negative free block from the positive free block and
retain the two nonnegative augmented coordinate blocks. -/
def homogeneousSplitPoint (u : V → ℝ) : HomogeneousSelfDualPoint m n :=
  homogeneousSelfDualOfSkewCoordinates
    (Sum.elim (fun i : F ↦ u (.inl i) - u (.inr (.inl i)))
      (fun j : K ↦ u (.inr (.inr (.inl j)))))
    (fun j : K ↦ u (.inr (.inr (.inr j))))

private theorem homogeneousSplitStandard_mulVec (P : LinearProgram m n) (u : V → ℝ) :
    let o := homogeneousSelfDualOffsets P 1 0 1
    let q := homogeneousSplitPoint u
    (homogeneousSplitStandard P).A *ᵥ u =
      homogeneousSelfDualSkewMatrix P o *ᵥ homogeneousSelfDualSkewPrimal q -
        Sum.elim (0 : F → ℝ) (homogeneousSelfDualSkewSlack q) := by
  classical
  intro o q
  simp only [q, homogeneousSplitPoint, homogeneousSelfDualSkewPrimal_ofSkewCoordinates,
    homogeneousSelfDualSkewSlack_ofSkewCoordinates]
  funext i
  rcases i with (i | i) <;>
    simp [homogeneousSplitStandard, o, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      mul_sub, neg_mul, Finset.sum_sub_distrib, Finset.sum_neg_distrib] <;> abel

/-- The affine equations of the split program are precisely the HSD
equations on the decoded point. -/
theorem homogeneousSplitStandard_affine_iff (P : LinearProgram m n) (u : V → ℝ) :
    let Q := homogeneousSplitStandard P
    let o := homogeneousSelfDualOffsets P 1 0 1
    Q.A *ᵥ u = Q.b ↔ homogeneousSelfDualAffine P o (homogeneousSplitPoint u) (-o.gap) := by
  intro Q o
  rw [homogeneousSplitStandard_mulVec, ← homogeneousSelfDualSkewMatrix_feasible P o]
  exact sub_eq_iff_eq_add

/-- The split LP's objective equals the homogeneous artificial objective. -/
theorem homogeneousSplitStandard_primalObjective (P : LinearProgram m n) (u : V → ℝ) :
    (homogeneousSplitStandard P).primalObjective u =
      homogeneousSelfDualObjective (homogeneousSelfDualOffsets P 1 0 1)
        (homogeneousSplitPoint u) := by
  classical
  simp [homogeneousSplitStandard, homogeneousSplitPoint, homogeneousSelfDualObjective,
    homogeneousSelfDualOfSkewCoordinates, LinearProgram.primalObjective, dotProduct,
    Fintype.sum_sum_type]
  ring

/-- A feasible split vector decodes to a feasible HSD point. -/
theorem homogeneousSplitPoint_mem_LP (P : LinearProgram m n) {u : V → ℝ}
    (hu : u ∈ (homogeneousSplitStandard P).primalFeasible) :
    homogeneousSplitPoint u ∈ homogeneousSelfDualLP P (homogeneousSelfDualOffsets P 1 0 1) := by
  exact ⟨(homogeneousSplitStandard_affine_iff P u).mp hu.1,
    fun _ ↦ hu.2 _, hu.2 _, fun _ ↦ hu.2 _, hu.2 _⟩

/-- Form a nonnegative lift by splitting each free value into its positive
and negative parts. This preserves the point and the objective. -/
noncomputable def homogeneousSplitLift (q : HomogeneousSelfDualPoint m n) : V → ℝ :=
  let z := homogeneousSelfDualSkewPrimal q
  Sum.elim (fun i : F ↦ max (z (.inl i)) 0)
    (Sum.elim (fun i : F ↦ max (-z (.inl i)) 0)
      (Sum.elim (fun j : K ↦ z (.inr j)) (homogeneousSelfDualSkewSlack q)))

omit [Fintype m] [Fintype n] in
/-- The nonnegative split lift decodes back to its original point. -/
theorem homogeneousSplitPoint_lift (q : HomogeneousSelfDualPoint m n) :
    homogeneousSplitPoint (homogeneousSplitLift q) = q := by
  have he (z : ℝ) : max z 0 - max (-z) 0 = z := by
    rcases le_total 0 z with hp | hn
    · rw [max_eq_left hp, max_eq_right (neg_nonpos.mpr hp), sub_zero]
    · rw [max_eq_right hn, max_eq_left (neg_nonneg.mpr hn), zero_sub, neg_neg]
  cases q
  simp [homogeneousSplitPoint, homogeneousSplitLift, homogeneousSelfDualSkewPrimal,
    homogeneousSelfDualSkewSlack, homogeneousSelfDualOfSkewCoordinates, he]

/-- At zero artificial coordinate the nonnegative lift is primal optimal. -/
theorem homogeneousSplitLift_optimal (P : LinearProgram m n) {q : HomogeneousSelfDualPoint m n}
    (hq : q ∈ homogeneousSelfDualLP P (homogeneousSelfDualOffsets P 1 0 1)) (hθ : q.theta = 0) :
    homogeneousSplitLift q ∈ (homogeneousSplitStandard P).primalOptimal := by
  let Q := homogeneousSplitStandard P
  have hfeas : homogeneousSplitLift q ∈ Q.primalFeasible := by
    refine ⟨(homogeneousSplitStandard_affine_iff P _).mpr
      (by rw [homogeneousSplitPoint_lift]; exact hq.1), ?_⟩
    rintro (i | i | ((j | ⟨⟩) | (j | ⟨⟩)))
    · exact le_max_right _ _
    · exact le_max_right _ _
    · exact hq.2.1 j
    · exact hq.2.2.1
    · exact hq.2.2.2.1 j
    · exact hq.2.2.2.2
  refine ⟨hfeas, ?_⟩
  intro v hv
  change Q.primalObjective (homogeneousSplitLift q) ≤ Q.primalObjective v
  rw [homogeneousSplitStandard_primalObjective, homogeneousSplitStandard_primalObjective,
    homogeneousSplitPoint_lift]
  exact (by simp [homogeneousSelfDualObjective, hθ] :
    homogeneousSelfDualObjective (homogeneousSelfDualOffsets P 1 0 1) q = 0).le.trans
      (homogeneousSelfDualObjective_nonneg (homogeneousSplitPoint_mem_LP P hv))

/-- Prescribed positive split start, with artificial variables 2 and 1
and identical positive free-multiplier components of size R. -/
def homogeneousSplitStart (r : ℝ) : V → ℝ :=
  Sum.elim (Sum.elim (fun _ : m ↦ r) (fun _ : Unit ↦ 2))
    (Sum.elim (Sum.elim (fun _ : m ↦ r) (fun _ : Unit ↦ 1)) (fun _ ↦ 1))

omit [Fintype m] [Fintype n] in
/-- Decoding the split start gives the original all-ones homogeneous start. -/
theorem homogeneousSplitPoint_start (r : ℝ) :
    homogeneousSplitPoint (homogeneousSplitStart (m := m) (n := n) r) =
      (⟨0, 1, 1, 1, 1, 1⟩ : HomogeneousSelfDualPoint m n) := by
  norm_num [homogeneousSplitPoint, homogeneousSplitStart, homogeneousSelfDualOfSkewCoordinates,
    Pi.zero_def, Pi.one_def]
  exact ⟨rfl, rfl⟩

/-- The positive split start satisfies every original HSD equality. -/
theorem homogeneousSplitStart_mem_primalInterior (P : LinearProgram m n) {r : ℝ} (hr : 0 < r) :
    homogeneousSplitStart r ∈ (homogeneousSplitStandard P).primalInterior := by
  rw [LinearProgram.mem_primalInterior]
  refine ⟨(homogeneousSplitStandard_affine_iff P _).mpr ?_, ?_⟩
  · rw [homogeneousSplitPoint_start]
    exact homogeneousSelfDualStart_affine P 1 0 1
  · rintro ((i | ⟨⟩) | (i | ⟨⟩) | (i | i))
    · exact hr
    · norm_num [homogeneousSplitStart]
    · exact hr
    · exact one_pos
    · exact one_pos
    · exact one_pos


/-- Original independent rows and the nonzero HSD normalization imply
independent rows in split standard form. -/
theorem homogeneousSplitStandard_linearIndependent (P : LinearProgram m n)
    (hA : LinearIndependent ℝ P.A) : LinearIndependent ℝ (homogeneousSplitStandard P).A := by
  classical
  let Q := homogeneousSplitStandard P
  let o := homogeneousSelfDualOffsets P 1 0 1
  have hN : 0 < o.gap := by
    dsimp only [o]
    rw [homogeneousSelfDualOffsets_unitStart]
    change (0 : ℝ) < (Fintype.card n : ℝ) + 1
    positivity
  have hker (v : R → ℝ) (hv : Q.Aᵀ *ᵥ v = 0) : v = 0 := by
    let u := homogeneousSplitStart (m := m) (n := n) 1
    have hu : Q.A *ᵥ u = Q.b := (homogeneousSplitStart_mem_primalInterior P one_pos).1.1
    have hp : v ⬝ᵥ Q.b = 0 := by
      rw [← hu, ← dotProduct_transpose_mulVec, hv, dotProduct_zero]
    have hθ : v (.inl (.inr ())) = 0 := by
      have he : v (.inl (.inr ())) * -o.gap = 0 := by
        simpa [Q, o, homogeneousSplitStandard, homogeneousSelfDualSkewRhs,
          dotProduct, Fintype.sum_sum_type] using hp
      exact (mul_eq_zero.mp he).resolve_right (neg_ne_zero.mpr hN.ne')
    have hP (i : K) : v (.inr i) = 0 := by
      have he := congrFun hv (.inr (.inr (.inr i)))
      change (∑ j : R, Q.A j (.inr (.inr (.inr i))) * v j) = 0 at he
      simpa [Q, homogeneousSplitStandard, Fintype.sum_sum_type, apply_ite, eq_comm] using he
    have hY : P.Aᵀ *ᵥ (fun i ↦ v (.inl (.inl i))) = 0 := by
      funext j
      have he := congrFun hv (.inr (.inr (.inl (.inl j))))
      change (∑ i : R, Q.A i (.inr (.inr (.inl (.inl j)))) * v i) = 0 at he
      simpa [Q, homogeneousSplitStandard, Fintype.sum_sum_type, homogeneousSelfDualSkewMatrix,
        hθ, hP, Matrix.mulVec, dotProduct, transpose_apply] using he
    have hinj : Function.Injective (fun w : m → ℝ ↦ P.Aᵀ *ᵥ w) := by
      simpa only [mulVec_transpose] using vecMul_injective_of_linearIndependent hA
    have hy : (fun i ↦ v (.inl (.inl i))) = 0 := hinj (hY.trans (mulVec_zero _).symm)
    funext i
    rcases i with ((i | ⟨⟩) | i)
    · exact congrFun hy i
    · exact hθ
    · exact hP i
  have hinj : Function.Injective Q.Aᵀ.mulVec := by
    intro v w he
    apply sub_eq_zero.mp
    apply hker
    rw [mulVec_sub, he, sub_self]
  exact mulVec_injective_iff.mp hinj

end Ye
