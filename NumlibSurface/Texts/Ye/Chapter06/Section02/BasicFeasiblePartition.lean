/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter06.Section02
import NumlibSurface.Texts.Ye.Chapter07.Section02.DirectionBlocks
import NumlibSurface.Texts.Ye.Chapter10.Section05.PrimalPivots

/-!
# Ye, Section 6.2.2: Basic feasible partitions of a homogeneous system

This module proves Lemma 6.14 of [ye1997interior]: for $A$ with $m$ linearly independent rows, the
homogeneous system (6.5) is feasible if and only if there is a set $B$ of $m$ columns such that
$$A_B x_B + (A_N e)\,x_{m+1} = 0, \quad x \ne 0, \quad x \ge 0 \qquad (6.12)$$
is feasible, where $N$ is the complement of $B$. Such a $B$ is a **basic feasible partition**.
Starting from a feasible Phase I basis without the artificial coordinate, all nonbasic original
coordinates are increased at the same rate; the first basic coordinate to meet them joins the
nonbasic block.

## Main definitions

* `Ye.basicFeasiblePartition`: (6.5) has a solution that is constant outside $B$.

## Main results

* Lemma 6.14, `Ye.lemma_6_14`: feasibility is equivalent to the existence of a basic feasible
  partition with $m$ basic columns.

## Deviations from the source

* **Lemma 6.14** (reading). The rows of $A$ are linearly independent, so that a basic set has $m$
  columns. See `Ye.lemma_6_14`.
-/

open Matrix Set
open scoped Matrix

namespace Ye

variable {m n : Type*} [Fintype m] [Fintype n]

/-- A partition is basic feasible when all coordinates outside its basic set
can take one common value in a nonnegative nonzero kernel vector. -/
def basicFeasiblePartition (A : Matrix m n ℝ) (B : Finset n) : Prop :=
  ∃ x : n → ℝ, A *ᵥ x = 0 ∧ 0 ≤ x ∧ x ≠ 0 ∧ ∃ t, 0 ≤ t ∧ ∀ i ∉ B, x i = t

private theorem exists_equal_nonbasic_step [Nonempty n] [DecidableEq n]
    (B : Finset n) (x d : n → ℝ) (hx : 0 ≤ x)
    (hz : ∀ i ∉ B, x i = 0) (hd : ∀ i ∉ B, d i = 1) (hsum : ∑ i, d i = 0) :
    ∃ i ∈ B, ∃ t, 0 ≤ t ∧ (∀ j, t ≤ x j + t * d j) ∧
      ∀ j ∉ B.erase i, x j + t * d j = t := by
  let I := B.filter (fun i ↦ d i < 1)
  have hn : I.Nonempty := by
    by_contra! hempty
    have hall (i : n) : 1 ≤ d i := by
      by_cases hi : i ∈ B
      · by_contra! hlt
        have hiI : i ∈ I := Finset.mem_filter.mpr ⟨hi, hlt⟩
        simp [hempty] at hiI
      · rw [hd i hi]
    have hle := Finset.sum_le_sum (s := (Finset.univ : Finset n)) (fun i _ ↦ hall i)
    rw [hsum, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ] at hle
    exact (not_le_of_gt (by exact_mod_cast Fintype.card_pos)) hle
  obtain ⟨i, hiI, hmin⟩ := Finset.exists_min_image I (fun i ↦ x i / (1 - d i)) hn
  have hi := Finset.mem_filter.mp hiI
  let t := x i / (1 - d i)
  have ht : 0 ≤ t := div_nonneg (hx i) (sub_pos.mpr hi.2).le
  have hti : t * (1 - d i) = x i := div_mul_cancel₀ _ (sub_pos.mpr hi.2).ne'
  refine ⟨i, hi.1, t, ht, ?_, ?_⟩
  · intro j
    by_cases hj : j ∈ B
    · by_cases hj' : d j < 1
      · have hh := (le_div_iff₀ (sub_pos.mpr hj')).mp (hmin j (Finset.mem_filter.mpr ⟨hj, hj'⟩))
        change t * (1 - d j) ≤ x j at hh
        nlinarith only [hh]
      · have hh := mul_le_mul_of_nonneg_left (le_of_not_gt hj') ht
        rw [mul_one] at hh
        exact hh.trans (le_add_of_nonneg_left (hx j))
    · rw [hz j hj, hd j hj, mul_one, zero_add]
  · intro j hj
    by_cases hjB : j ∈ B
    · have hji : j = i := by
        by_contra hne
        exact hj (Finset.mem_erase.mpr ⟨hne, hjB⟩)
      subst j
      nlinarith only [hti]
    · rw [hz j hjB, hd j hjB, mul_one, zero_add]

private theorem card_original_columns_of_basis
    {P : LinearProgram (Option m) (Option n)} {B : Set (Option n)}
    [DecidablePred (fun j : Option n ↦ j ∈ B)] (hB : P.IsColumnBasis B) :
    let J := Finset.univ.filter (fun j : n ↦ some j ∈ B)
    J.card = Fintype.card m + if none ∈ B then 0 else 1 := by
  classical
  let J := Finset.univ.filter (fun j : n ↦ some j ∈ B)
  have hspan : Submodule.span ℝ (Set.range (fun j : B ↦ P.Aᵀ j.val)) = ⊤ := by
    rw [← hB.2]
    congr 1
    ext v
    exact ⟨fun ⟨j, hj⟩ ↦ ⟨j.val, j.property, hj⟩, fun ⟨j, hj, hj'⟩ ↦ ⟨⟨j, hj⟩, hj'⟩⟩
  have hb := finrank_span_eq_card (R := ℝ) hB.1
  rw [hspan, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_option] at hb
  have hb' : B.toFinset.card = Fintype.card m + 1 := by rw [Set.toFinset_card, ← hb]
  have he : J.image some = B.toFinset.erase none := by
    ext i
    cases i <;> simp [J]
  have hC : J.card = (B.toFinset.erase none).card := by
    rw [← he, Finset.card_image_of_injective _ (Option.some_injective n)]
  change J.card = _
  rw [hC]
  by_cases h : none ∈ B
  · rw [ite_eq_left h, Finset.card_erase_of_mem (by simpa using h), hb']
    omega
  · rw [ite_eq_right h, Finset.erase_eq_of_notMem (by simpa using h), hb']

omit [Fintype m] in
private theorem exists_uniform_nonbasic_direction
    {P : LinearProgram (Option m) (Option n)} {B : Set (Option n)}
    (hB : P.IsColumnBasis B) (hnone : none ∉ B) :
    ∃ d : Option n → ℝ, P.A *ᵥ d = 0 ∧ d none = 0 ∧ ∀ i, some i ∉ B → d (some i) = 1 := by
  classical
  let J : Finset n := Finset.univ.filter (fun j : n ↦ some j ∉ B)
  have h (j : J) : ∃ d, primalBasisDirection P B (some j.val) d := by
    obtain ⟨d, hd, _⟩ := exists_primalBasisDirection_exchange hB
      (show some j.val ∉ B from (Finset.mem_filter.mp j.property).2)
    exact ⟨d, hd⟩
  choose v hv using h
  let d : Option n → ℝ := -∑ j : J, v j
  have hzero : P.A *ᵥ d = 0 := by
    rw [show d = -∑ j : J, v j from rfl, mulVec_neg, mulVec_sum]
    simp_rw [fun j ↦ (hv j).1, Finset.sum_const_zero, neg_zero]
  refine ⟨d, hzero, ?_, ?_⟩
  · have ht (j : J) : v j none = 0 := (hv j).2.2 none (by simp [hnone])
    simp [d, Finset.sum_apply, ht]
  · intro i hi
    let j : J := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    have he (k : J) (hk : k ≠ j) : v k (some i) = 0 := by
      apply (hv k).2.2
      intro hm
      rcases Set.mem_insert_iff.mp hm with hij | hin
      · exact hk (Subtype.ext (Option.some.inj hij.symm))
      · exact hi hin
    have hh : v j (some i) = -1 := (hv j).2.1
    simp only [d, Pi.neg_apply, Finset.sum_apply]
    rw [Finset.sum_eq_single j (fun k _ hk ↦ he k hk) (by simp), hh, neg_neg]

/-- **Lemma 6.14** of [ye1997interior]. Let $A \in \mathbb{R}^{m \times n}$ have linearly
independent rows, with $n \ge 1$. The system $Ax = 0$, $x \ge 0$, $x \ne 0$ (6.5) is feasible if and
only if there is a set $B$ of $m$ columns that is a basic feasible partition: (6.5) has a solution
whose coordinates outside $B$ are all equal.

**Reading.** The source requires $A_B$ to be $m \times m$ without stating a rank condition. The
lemma is stated for $A$ of full row rank, the standing assumption on constraint matrices in the
book. -/
theorem lemma_6_14 (A : Matrix m n ℝ) [Nonempty n]
    (hA : LinearIndependent ℝ A) :
    homogeneousLinearFeasibility A ↔ ∃ B : Finset n, B.card = Fintype.card m ∧
      basicFeasiblePartition A B := by
  classical
  constructor
  · intro h
    let P := homogeneousFeasibilityLP A
    obtain ⟨w, hw, hw₀⟩ := (homogeneousLinearFeasibility_iff_phaseOne_zero A).1 h
    have hwo : w ∈ P.primalOptimal := by
      refine ⟨hw, ?_⟩
      intro z hz
      change P.primalObjective w ≤ P.primalObjective z
      rw [hw₀, homogeneousFeasibilityLP_primalObjective]
      exact (P.mem_primalFeasible.1 hz).2 none
    have hP : Function.Surjective P.A.mulVecLin :=
      (homogeneousFeasibilityLP_linearIndependent A hA).mulVec_surjective
    obtain ⟨B, u, hu⟩ := (P.fundamental_theorem_1_15 hP).2 ⟨w, hwo⟩
    have hu₀ : u none = 0 := by
      have hle := hu.mem_primalOptimal.2 hw
      change P.primalObjective u ≤ P.primalObjective w at hle
      rw [hw₀, homogeneousFeasibilityLP_primalObjective] at hle
      exact le_antisymm hle ((P.mem_primalFeasible.1 hu.1.2.1).2 none)
    obtain ⟨huA, hsum, hnn⟩ := (homogeneousFeasibilityLP_primalFeasible_iff A).1 hu.1.2.1
    rw [hu₀, zero_smul] at huA
    let J := Finset.univ.filter (fun j : n ↦ some j ∈ B)
    let x : n → ℝ := fun i ↦ u (some i)
    have hx : 0 ≤ x := fun i ↦ hnn (some i)
    have hz (i : n) (hi : i ∉ J) : x i = 0 :=
      hu.1.2.2 (some i) (by simpa [J] using hi)
    have hcard : J.card = Fintype.card m + if none ∈ B then 0 else 1 :=
      card_original_columns_of_basis hu.1.1
    by_cases hnone : none ∈ B
    · refine ⟨J, ?_, x, huA, hx, ?_, 0, le_rfl, hz⟩
      · simpa [hnone] using hcard
      · intro hz'
        change (∑ i, x i) = 1 at hsum
        rw [hz'] at hsum
        simp at hsum
    · obtain ⟨δ, hδ, hδ₀, hδ₁⟩ := exists_uniform_nonbasic_direction hu.1.1 hnone
      let d : n → ℝ := fun i ↦ δ (some i)
      have hd (i : n) (hi : i ∉ J) : d i = 1 := hδ₁ i (by simpa [J] using hi)
      have hdA : A *ᵥ d = 0 := by
        funext i
        have ht := congrFun hδ (some i)
        change (∑ j : Option n, P.A (some i) j * δ j) = 0 at ht
        rw [Fintype.sum_option] at ht
        change -(A *ᵥ (fun _ ↦ 1)) i * δ none + (∑ j : n, A i j * d j) = 0 at ht
        change (∑ j : n, A i j * d j) = 0
        simpa only [hδ₀, mul_zero, zero_add] using ht
      have hdsum : ∑ i, d i = 0 := by
        have ht := congrFun hδ none
        change (∑ j : Option n, P.A none j * δ j) = 0 at ht
        rw [Fintype.sum_option] at ht
        change 0 * δ none + (∑ j : n, 1 * d j) = 0 at ht
        simpa only [zero_mul, zero_add, one_mul] using ht
      obtain ⟨i, hi, t, ht, hlower, heq⟩ := exists_equal_nonbasic_step J x d hx hz hd hdsum
      let y := x + t • d
      refine ⟨J.erase i, ?_, y, ?_, fun j ↦ ht.trans (hlower j), ?_, t, ht, heq⟩
      · rw [Finset.card_erase_of_mem hi, hcard, ite_eq_right hnone]
        omega
      · rw [show y = x + t • d from rfl, mulVec_add, mulVec_smul, huA, hdA, smul_zero, add_zero]
      · have hy : ∑ j, y j = 1 := by
          change ∑ j, (x j + t * d j) = 1
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, hdsum, mul_zero, add_zero]
          exact hsum
        intro hy'
        rw [hy'] at hy
        simp at hy
  · rintro ⟨_, _, x, hx, hxnn, hxne, _⟩
    exact ⟨x, hx, hxnn, hxne⟩

omit [Fintype m] [Fintype n] in
private theorem lpColumnBlock_mulVec_const (A : Matrix m n ℝ) (B : Finset n) (t : ℝ) :
    lpColumnBlock A B *ᵥ (fun _ : B ↦ t) = t • (lpColumnBlock A B *ᵥ (fun _ ↦ 1)) := by
  have h : (fun _ : B ↦ t) = t • (fun _ : B ↦ (1 : ℝ)) := by
    funext i
    change t = t * 1
    rw [mul_one]
  conv_lhs => rw [h, mulVec_smul]

omit [Fintype m] in
/-- Equation (6.12). A feasible partition with a nonempty nonbasic block
is exactly a reduced system with one scalar for the common coordinate. -/
theorem basicFeasiblePartition_iff_reduced [DecidableEq n]
    (A : Matrix m n ℝ) (B : Finset n) (hB : Bᶜ.Nonempty) :
    basicFeasiblePartition A B ↔
      ∃ a : B → ℝ, 0 ≤ a ∧ ∃ t : ℝ, 0 ≤ t ∧
        lpColumnBlock A B *ᵥ a + t • (lpColumnBlock A Bᶜ *ᵥ (fun _ ↦ 1)) = 0 ∧
        (a ≠ 0 ∨ t ≠ 0) := by
  constructor
  · rintro ⟨x, hx, hx₀, hxne, t, ht, hxB⟩
    let a : B → ℝ := fun j ↦ x j
    refine ⟨a, fun j ↦ hx₀ j, t, ht, ?_, ?_⟩
    · have hc : (fun j : ↥(Bᶜ) ↦ x j) = fun _ ↦ t :=
        funext fun j ↦ hxB j (Finset.mem_compl.mp j.property)
      have h := lpColumnBlock_mulVec_add_compl A B x
      rw [hc, lpColumnBlock_mulVec_const, hx] at h
      exact h
    · by_contra! h
      apply hxne
      funext j
      by_cases hj : j ∈ B
      · exact congrFun h.1 ⟨j, hj⟩
      · exact (hxB j hj).trans h.2
  · rintro ⟨a, ha, t, ht, hAt, hn⟩
    let x (j : n) : ℝ := if hj : j ∈ B then a ⟨j, hj⟩ else t
    have hinside (j : B) : x j = a j := dite_eq_left j.property
    have houtside (j : n) (hj : j ∉ B) : x j = t := dite_eq_right hj
    refine ⟨x, ?_, ?_, ?_, t, ht, houtside⟩
    · rw [← lpColumnBlock_mulVec_add_compl A B x, funext hinside,
        show (fun j : ↥(Bᶜ) ↦ x j) = fun _ ↦ t from
          funext (fun j ↦ houtside j (Finset.mem_compl.mp j.property)),
        lpColumnBlock_mulVec_const]
      exact hAt
    · intro j
      by_cases hj : j ∈ B
      · rw [hinside ⟨j, hj⟩]
        exact ha _
      · rw [houtside j hj]
        exact ht
    · intro hx
      rcases hn with ha' | ht'
      · apply ha'
        funext j
        exact (hinside j).symm.trans (congrFun hx j)
      · obtain ⟨j, hj⟩ := hB
        apply ht'
        exact (houtside j (Finset.mem_compl.mp hj)).symm.trans (congrFun hx j)

/-- A full-row-rank homogeneous system with positive nullity is feasible
exactly when some reduced system of Equation (6.12) is feasible. -/
theorem lemma_6_14_reduced [DecidableEq n] (A : Matrix m n ℝ)
    (hmn : Fintype.card m < Fintype.card n) (hA : LinearIndependent ℝ A) :
    homogeneousLinearFeasibility A ↔
      ∃ B : Finset n, B.card = Fintype.card m ∧
        ∃ a : B → ℝ, 0 ≤ a ∧ ∃ t : ℝ, 0 ≤ t ∧
          lpColumnBlock A B *ᵥ a + t • (lpColumnBlock A Bᶜ *ᵥ (fun _ ↦ 1)) = 0 ∧
          (a ≠ 0 ∨ t ≠ 0) := by
  let : Nonempty n := Fintype.card_pos_iff.mp (Nat.zero_le _ |>.trans_lt hmn)
  rw [lemma_6_14 A hA]
  apply exists_congr
  intro B
  apply and_congr_right
  intro hc
  apply basicFeasiblePartition_iff_reduced
  by_contra hB
  have he : B = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro i
    by_contra hi
    exact hB ⟨i, Finset.mem_compl.mpr hi⟩
  rw [he, Finset.card_univ] at hc
  exact (Nat.ne_of_lt hmn) hc.symm

end Ye
