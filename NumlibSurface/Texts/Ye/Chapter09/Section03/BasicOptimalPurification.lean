/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.NumericalLinearAlgebra.Direct.DenseCompatibleSolve
import NumlibSurface.Texts.Ye.Chapter09.Section03.EncodedPhaseI
import NumlibSurface.Texts.Ye.Chapter09.Section03.IntegerPhaseIQueries

/-!
# Ye, Section 9.3.3: Counted purification of a primal optimal point

A compatible rectangular solve detects a dependence among active columns.
A minimum-ratio pivot removes one active coefficient. A second greedy
scan completes the independent active columns to a full column basis.
-/

open Matrix Set
open scoped Matrix

namespace Ye

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

private def maskedVector (S : Finset n) (x : n → ℝ) : n → ℝ :=
  fun j ↦ if j ∈ S then x j else 0

private def maskedColumns (A : Matrix m n ℝ) (S : Finset n) : Matrix m n ℝ :=
  Matrix.of fun i j ↦ if j ∈ S then A i j else 0

omit [Fintype m] in
private theorem maskedColumns_mulVec (A : Matrix m n ℝ) (S : Finset n) (x : n → ℝ) :
    maskedColumns A S *ᵥ x = A *ᵥ maskedVector S x := by
  ext i
  unfold Matrix.mulVec dotProduct
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj : j ∈ S <;> simp [maskedColumns, maskedVector, hj]

omit [Fintype m] in
private theorem maskedColumns_mulVec_eq_sum (A : Matrix m n ℝ) (S : Finset n)
    (x : n → ℝ) : maskedColumns A S *ᵥ x = ∑ j ∈ S, x j • Aᵀ j := by
  ext i
  rw [maskedColumns_mulVec, mulVec_apply_eq_sum]
  rw [← Finset.sum_subset (Finset.subset_univ S) (fun j _ hj ↦ by simp [maskedVector, hj])]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, transpose_apply]
  exact Finset.sum_congr rfl fun j hj ↦ by simp [maskedVector, hj, mul_comm]

omit [Fintype m] in
private theorem exists_maskedColumns_mulVec_iff (A : Matrix m n ℝ) (S : Finset n) (b : m → ℝ) :
    (∃ x, maskedColumns A S *ᵥ x = b) ↔ b ∈ Submodule.span ℝ (Aᵀ '' (S : Set n)) := by
  change (∃ x, maskedColumns A S *ᵥ x = b) ↔
    b ∈ Submodule.span ℝ ((fun j ↦ Aᵀ j) '' (S : Set n))
  rw [Submodule.mem_span_image_finset_iff_exists_fun']
  simp_rw [maskedColumns_mulVec_eq_sum]

private noncomputable def probeActiveColumns (A : Matrix m n ℝ) (S : Finset n) :
    List n → Option (n × (n → ℝ)) × ℕ
  | [] => (none, 0)
  | j :: rest =>
    let out := denseCompatibleSolve (maskedColumns A (S.erase j)) (Aᵀ j)
    match out.1 with
    | some w => (some (j, w), out.2)
    | none =>
      let later := probeActiveColumns A S rest
      (later.1, out.2 + later.2)

private theorem probeActiveColumns_chosen {A : Matrix m n ℝ} {S : Finset n} {xs : List n}
    {j : n} {w : n → ℝ} (h : (probeActiveColumns A S xs).1 = some (j, w)) :
    j ∈ xs ∧ maskedColumns A (S.erase j) *ᵥ w = Aᵀ j := by
  induction xs with
  | nil => simp [probeActiveColumns] at h
  | cons i xs ih =>
    unfold probeActiveColumns at h
    cases he : (denseCompatibleSolve (maskedColumns A (S.erase i)) (Aᵀ i)).1 with
    | none =>
      simp only [he] at h
      obtain ⟨hj, hw⟩ := ih h
      exact ⟨List.mem_cons_of_mem _ hj, hw⟩
    | some w₀ =>
      simp only [he, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨List.mem_cons_self, denseCompatibleSolve_correct he⟩

private theorem probeActiveColumns_none {A : Matrix m n ℝ} {S : Finset n} {xs : List n}
    (h : (probeActiveColumns A S xs).1 = none) :
    ∀ j ∈ xs, Aᵀ j ∉ Submodule.span ℝ (Aᵀ '' ((S.erase j : Finset n) : Set n)) := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    unfold probeActiveColumns at h
    cases he : (denseCompatibleSolve (maskedColumns A (S.erase i)) (Aᵀ i)).1 with
    | none =>
      simp only [he] at h
      intro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · intro hs
        have hh :=
          (denseCompatibleSolve_isSome_iff _ _).2 ((exists_maskedColumns_mulVec_iff _ _ _).2 hs)
        rw [he] at hh
        simp at hh
      · exact ih h j hj
    | some w =>
      simp [he] at h

private theorem probeActiveColumns_cost_le (A : Matrix m n ℝ) (S : Finset n) (xs : List n)
    {D : ℕ} (hm : Fintype.card m ≤ D) (hn : Fintype.card n ≤ D) (hD : 1 ≤ D) :
    (probeActiveColumns A S xs).2 ≤ xs.length * (24 * D ^ 3) := by
  induction xs with
  | nil => simp [probeActiveColumns]
  | cons i xs ih =>
    let out := denseCompatibleSolve (maskedColumns A (S.erase i)) (Aᵀ i)
    have hc : out.2 ≤ 24 * D ^ 3 := denseCompatibleSolve_operations_le _ _ hm hn hD
    change (match out.1 with
      | some w => (some (i, w), out.2)
      | none => ((probeActiveColumns A S xs).1, out.2 + (probeActiveColumns A S xs).2)).2 ≤ _
    cases out.1 <;> simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
    · exact (Nat.add_le_add hc ih).trans_eq (Nat.add_comm _ _)
    · exact hc.trans (Nat.le_add_left _ _)

private noncomputable def activeColumns (x : n → ℝ) : Finset n :=
  Finset.univ.filter fun j ↦ x j ≠ 0

omit [DecidableEq n] in
private theorem mem_activeColumns {x : n → ℝ} {j : n} :
    j ∈ activeColumns x ↔ x j ≠ 0 := by
  simp [activeColumns]

private noncomputable def supportPivot (x d : n → ℝ) : n → ℝ := by
  let S := Finset.univ.filter fun j ↦ 0 < d j
  let t := if h : S.Nonempty then S.inf' h (fun j ↦ x j / d j) else 0
  exact fun j ↦ x j - t * d j

omit [Fintype m] [DecidableEq n] in
private theorem supportPivot_spec (A : Matrix m n ℝ) (x d : n → ℝ) (hx : 0 ≤ x)
    (hd : A *ᵥ d = 0) (hS : ∀ i ∉ activeColumns x, d i = 0) {p : n} (hp : 0 < d p) :
    A *ᵥ supportPivot x d = A *ᵥ x ∧ 0 ≤ supportPivot x d ∧
      activeColumns (supportPivot x d) ⊂ activeColumns x := by
  classical
  let S := Finset.univ.filter fun j ↦ 0 < d j
  have hS' : S.Nonempty := ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩⟩
  let f := fun j ↦ x j / d j
  let t := S.inf' hS' f
  have hdef : supportPivot x d = x - t • d := by
    ext i
    simp [supportPivot, S, hS', f, t]
  have hnf : (0 : ℝ) ≤ t := by
    apply Finset.le_inf'
    intro i hi
    exact div_nonneg (hx i) (Finset.mem_filter.mp hi).2.le
  refine ⟨?_, ?_, ?_⟩
  · rw [hdef, mulVec_sub, mulVec_smul, hd, smul_zero, sub_zero]
  · rw [hdef]
    intro i
    change 0 ≤ x i - t * d i
    rw [sub_nonneg]
    by_cases hi : 0 < d i
    · exact (le_div_iff₀ hi).mp
        (Finset.inf'_le f (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩))
    · exact (mul_nonpos_of_nonneg_of_nonpos hnf (le_of_not_gt hi)).trans (hx i)
  · have hin : activeColumns (supportPivot x d) ⊆ activeColumns x := by
      intro i hi
      by_contra hz
      have hzero : x i = 0 := not_ne_iff.mp (fun h ↦ hz (mem_activeColumns.mpr h))
      exact (mem_activeColumns.mp hi) (by simp [hdef, hzero, hS i hz])
    have hne : ¬ activeColumns x ⊆ activeColumns (supportPivot x d) := by
      obtain ⟨i, hi, hmin⟩ := S.exists_min_image f hS'
      have hi' : 0 < d i := (Finset.mem_filter.mp hi).2
      have ht : t = f i := le_antisymm (Finset.inf'_le f hi) (Finset.le_inf' _ _ hmin)
      have hix : i ∈ activeColumns x := by
        by_contra hnot
        exact hi'.ne' (hS i hnot)
      have hix₀ : supportPivot x d i = 0 := by
        rw [hdef, ht]
        change x i - (x i / d i) * d i = 0
        rw [div_mul_cancel₀ _ hi'.ne', sub_self]
      exact fun hh ↦ (mem_activeColumns.mp (hh hix)) hix₀
    exact Finset.ssubset_iff_subset_ne.2 ⟨hin, fun he ↦ hne he.ge⟩

private def dependentDirection (S : Finset n) (j : n) (w : n → ℝ) : n → ℝ :=
  Pi.single j 1 - maskedVector (S.erase j) w

omit [Fintype m] in
private theorem dependentDirection_kernel (A : Matrix m n ℝ) (S : Finset n)
    (j : n) (w : n → ℝ) (hw : maskedColumns A (S.erase j) *ᵥ w = Aᵀ j) :
    A *ᵥ dependentDirection S j w = 0 := by
  rw [dependentDirection, mulVec_sub, mulVec_single_one, ← maskedColumns_mulVec, hw]
  change (fun i ↦ A i j) - (fun i ↦ A i j) = 0
  exact sub_self _

omit [Fintype n] in
private theorem dependentDirection_at_pivot (S : Finset n) (j : n) (w : n → ℝ) :
    dependentDirection S j w j = 1 := by
  simp [dependentDirection, maskedVector]

omit [Fintype n] in
private theorem dependentDirection_eq_zero_outside {S : Finset n} {j : n} (hj : j ∈ S)
    (w : n → ℝ) {i : n} (hi : i ∉ S) : dependentDirection S j w i = 0 := by
  have hij : i ≠ j := fun he ↦ hi (he ▸ hj)
  simp [dependentDirection, maskedVector, hij, hi]

private theorem activeColumns_indepOn_of_probe_none {A : Matrix m n ℝ} {S : Finset n}
    (h : (probeActiveColumns A S S.toList).1 = none) :
    LinearIndepOn ℝ Aᵀ (S : Set n) := by
  apply (linearIndepOn_iff_notMem_span (v := fun j ↦ Aᵀ j)).2
  intro j hj
  have hS : ((S.erase j : Finset n) : Set n) = (S : Set n) \ {j} := by ext i; simp
  rw [← hS]
  exact probeActiveColumns_none h j (Finset.mem_toList.mpr hj)

private noncomputable def materializeVector (x : n → ℝ) : n → ℝ :=
  let e := Fintype.equivFin n
  let table := List.Vector.ofFn (fun i ↦ x (e.symm i))
  fun i ↦ table.get (e i)

omit [DecidableEq n] in
private theorem materializeVector_eq (x : n → ℝ) : materializeVector x = x := by
  funext i
  simp only [materializeVector, List.Vector.get_ofFn, Equiv.symm_apply_apply]

private noncomputable def storedSupportPivot (x : n → ℝ) (S : Finset n) (j : n)
    (w : n → ℝ) : n → ℝ :=
  let d := materializeVector (dependentDirection S j w)
  materializeVector (supportPivot x d)

private theorem storedSupportPivot_eq (x : n → ℝ) (S : Finset n) (j : n) (w : n → ℝ) :
    storedSupportPivot x S j w = supportPivot x (dependentDirection S j w) := by
  simp only [storedSupportPivot, materializeVector_eq]

/-- Remove dependent active columns by counted minimum-ratio pivots. The
budget includes the real comparisons for support and ratio selection and
the arithmetic for the update. -/
noncomputable def densePurifySupport (A : Matrix m n ℝ) : ℕ → (n → ℝ) → (n → ℝ) × ℕ
  | 0, x => (x, 0)
  | k + 1, x =>
    let S := activeColumns x
    let out := probeActiveColumns A S S.toList
    match out.1 with
    | none => (x, out.2 + Fintype.card n)
    | some (j, w) =>
      let later := densePurifySupport A k (storedSupportPivot x S j w)
      (later.1, out.2 + (8 * Fintype.card n + 2) + later.2)

/-- With at least as many pivots available as initial active columns, the
counted purification preserves the vector image and nonnegativity and
ends with independent active columns. -/
theorem densePurifySupport_spec (A : Matrix m n ℝ) (fuel : ℕ) (x : n → ℝ)
    (hx : 0 ≤ x) (hfuel : (activeColumns x).card ≤ fuel) :
    let z := (densePurifySupport A fuel x).1
    A *ᵥ z = A *ᵥ x ∧ 0 ≤ z ∧ activeColumns z ⊆ activeColumns x ∧
      LinearIndepOn ℝ Aᵀ (activeColumns z : Set n) := by
  induction fuel generalizing x with
  | zero =>
    have hs : activeColumns x = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hfuel)
    refine ⟨rfl, hx, Finset.Subset.rfl, ?_⟩
    simpa only [densePurifySupport, hs, Finset.coe_empty] using linearIndepOn_empty ℝ Aᵀ
  | succ fuel ih =>
    let S := activeColumns x
    let out := probeActiveColumns A S S.toList
    have he : (densePurifySupport A (fuel + 1) x) =
        match out.1 with
        | none => (x, out.2 + Fintype.card n)
        | some (j, w) =>
          let later := densePurifySupport A fuel (supportPivot x (dependentDirection S j w))
          (later.1, out.2 + (8 * Fintype.card n + 2) + later.2) := by
      rw [densePurifySupport]
      simp only [storedSupportPivot_eq, S, out]
    dsimp only
    rw [he]
    cases hp : out.1 with
    | none => exact ⟨rfl, hx, Finset.Subset.rfl, activeColumns_indepOn_of_probe_none hp⟩
    | some jw =>
      rcases jw with ⟨j, w⟩
      obtain ⟨hj, hw⟩ := probeActiveColumns_chosen hp
      let d := dependentDirection S j w
      obtain ⟨hyA, hy, hys⟩ := supportPivot_spec A x d hx
        (dependentDirection_kernel A S j w hw)
        (fun i hi ↦ dependentDirection_eq_zero_outside (Finset.mem_toList.mp hj) w hi)
        (show 0 < d j by
          change 0 < dependentDirection S j w j
          rw [dependentDirection_at_pivot]
          norm_num)
      have hcard := Finset.card_lt_card hys
      obtain ⟨hzA, hz, hsub, hind⟩ := ih (supportPivot x d) hy (by omega)
      exact ⟨hzA.trans hyA, hz, hsub.trans hys.subset, hind⟩

/-- The support reduction uses at most one counted column scan and one
coordinate update per available pivot. -/
theorem densePurifySupport_operations_le (A : Matrix m n ℝ) (fuel : ℕ) (x : n → ℝ)
    {D : ℕ} (hm : Fintype.card m ≤ D) (hn : Fintype.card n ≤ D) (hD : 1 ≤ D) :
    (densePurifySupport A fuel x).2 ≤
      fuel * (Fintype.card n * (24 * D ^ 3) + (8 * Fintype.card n + 2)) := by
  induction fuel generalizing x with
  | zero => simp [densePurifySupport]
  | succ fuel ih =>
    let S := activeColumns x
    let out := probeActiveColumns A S S.toList
    have hc : out.2 ≤ Fintype.card n * (24 * D ^ 3) := by
      refine (probeActiveColumns_cost_le A S S.toList hm hn hD).trans ?_
      exact Nat.mul_le_mul_right _ (by simpa using Finset.card_le_univ S)
    rw [densePurifySupport]
    simp only [storedSupportPivot_eq]
    change (match out.1 with
      | none => (x, out.2 + Fintype.card n)
      | some (j, w) =>
        let later := densePurifySupport A fuel (supportPivot x (dependentDirection S j w))
        (later.1, out.2 + (8 * Fintype.card n + 2) + later.2)).2 ≤ _
    cases hp : out.1 with
    | none =>
      change out.2 + Fintype.card n ≤ (fuel + 1) * _
      have hc' : Fintype.card n ≤ 8 * Fintype.card n + 2 := by omega
      rw [Nat.add_mul, Nat.one_mul]
      exact (Nat.add_le_add hc hc').trans (Nat.le_add_left _ _)
    | some jw =>
      rcases jw with ⟨j, w⟩
      change out.2 + (8 * Fintype.card n + 2) +
        (densePurifySupport A fuel (supportPivot x (dependentDirection S j w))).2 ≤ _
      rw [Nat.add_mul, Nat.one_mul, Nat.add_comm (fuel * _)]
      exact Nat.add_le_add (Nat.add_le_add_right hc _) (ih _)

private noncomputable def denseExtendColumns (A : Matrix m n ℝ) :
    List n → Finset n → Finset n × ℕ
  | [], S => (S, 0)
  | j :: js, S =>
    let out := denseCompatibleSolve (maskedColumns A S) (Aᵀ j)
    let T := if out.1.isSome then S else insert j S
    let later := denseExtendColumns A js T
    (later.1, out.2 + later.2)

private theorem denseExtendColumns_spec (A : Matrix m n ℝ) (js : List n) (S : Finset n)
    (hS : LinearIndepOn ℝ Aᵀ (S : Set n)) :
    let T := (denseExtendColumns A js S).1
    S ⊆ T ∧ LinearIndepOn ℝ Aᵀ (T : Set n) ∧
      ∀ j ∈ js, Aᵀ j ∈ Submodule.span ℝ (Aᵀ '' (T : Set n)) := by
  induction js generalizing S with
  | nil =>
    exact ⟨Finset.Subset.rfl, hS, fun j hj ↦ (List.not_mem_nil hj).elim⟩
  | cons j js ih =>
    let out := denseCompatibleSolve (maskedColumns A S) (Aᵀ j)
    let T := if out.1.isSome then S else insert j S
    have hS' : S ⊆ T := by
      dsimp only [T]
      split <;> simp
    have hspan : out.1.isSome ↔ Aᵀ j ∈ Submodule.span ℝ (Aᵀ '' (S : Set n)) :=
      (denseCompatibleSolve_isSome_iff _ _).trans (exists_maskedColumns_mulVec_iff _ _ _)
    have hT : LinearIndepOn ℝ Aᵀ (T : Set n) ∧
        Aᵀ j ∈ Submodule.span ℝ (Aᵀ '' (T : Set n)) := by
      by_cases hp : out.1.isSome
      · exact ⟨by simpa [T, hp] using hS, by simpa [T, hp] using hspan.mp hp⟩
      · have hjSpan : Aᵀ j ∉ Submodule.span ℝ (Aᵀ '' (S : Set n)) := fun h ↦ hp (hspan.mpr h)
        have hj : j ∉ (S : Set n) := fun h ↦ hjSpan (Submodule.subset_span ⟨j, h, rfl⟩)
        have hIndep : LinearIndepOn ℝ (fun i ↦ Aᵀ i) (insert j (S : Set n)) :=
          (linearIndepOn_insert hj).2 ⟨hS, hjSpan⟩
        refine ⟨?_, Submodule.subset_span ⟨j, ?_, rfl⟩⟩
        · simpa only [T, ite_eq_right hp, Finset.coe_insert] using hIndep
        · simp [T, hp]
    obtain ⟨hsub, hind, hjrest⟩ := ih T hT.1
    refine ⟨hS'.trans hsub, hind, fun i hi ↦ ?_⟩
    rcases List.mem_cons.mp hi with rfl | hi
    · exact Submodule.span_mono (Set.image_mono hsub) hT.2
    · exact hjrest i hi

private theorem denseExtendColumns_cost_le (A : Matrix m n ℝ) (js : List n) (S : Finset n)
    {D : ℕ} (hm : Fintype.card m ≤ D) (hn : Fintype.card n ≤ D) (hD : 1 ≤ D) :
    (denseExtendColumns A js S).2 ≤ js.length * (24 * D ^ 3) := by
  induction js generalizing S with
  | nil => simp [denseExtendColumns]
  | cons j js ih =>
    let out := denseCompatibleSolve (maskedColumns A S) (Aᵀ j)
    let T := if out.1.isSome then S else insert j S
    change out.2 + (denseExtendColumns A js T).2 ≤ _
    have hC : out.2 ≤ 24 * D ^ 3 := denseCompatibleSolve_operations_le _ _ hm hn hD
    simpa only [List.length_cons, Nat.add_mul, Nat.one_mul, Nat.add_comm] using
      Nat.add_le_add hC (ih T)

private theorem denseExtendColumns_basis (P : LinearProgram m n) (S : Finset n)
    (hS : LinearIndepOn ℝ P.Aᵀ (S : Set n)) (hA : Function.Surjective P.A.mulVecLin) :
    let B := (denseExtendColumns P.A Finset.univ.toList S).1
    S ⊆ B ∧ P.IsColumnBasis (B : Set n) := by
  obtain ⟨hsub, hind, hspan⟩ := denseExtendColumns_spec P.A Finset.univ.toList S hS
  refine ⟨hsub, hind, top_unique ?_⟩
  intro b _
  obtain ⟨x, rfl⟩ := hA b
  have hsum := maskedColumns_mulVec_eq_sum P.A Finset.univ x
  have hmask : maskedColumns P.A Finset.univ = P.A := by ext i j; simp [maskedColumns]
  rw [hmask] at hsum
  change P.A *ᵥ x ∈ _
  rw [hsum]
  exact Submodule.sum_mem _ (fun j _ ↦ Submodule.smul_mem _ _ (hspan j (by simp)))

/-- Counted extraction of a basic primal point from an exact optimum.
Column completion leaves the purified point unchanged. -/
noncomputable def densePurifyOptimalBasic (P : LinearProgram m n) (x : n → ℝ) :
    (Finset n × (n → ℝ)) × ℕ :=
  let out := densePurifySupport P.A (Fintype.card n) x
  let ext := denseExtendColumns P.A Finset.univ.toList (activeColumns out.1)
  ((ext.1, out.1), out.2 + ext.2)

omit [Fintype m] [DecidableEq n] in
private theorem primalOptimal_of_support_subset [Finite m] (P : LinearProgram m n) {x z : n → ℝ}
    (hx : x ∈ P.primalOptimal) (hz : z ∈ P.primalFeasible)
    (hzx : activeColumns z ⊆ activeColumns x) : z ∈ P.primalOptimal := by
  let := Fintype.ofFinite m
  obtain ⟨hxF, ys, hy, hval⟩ := (P.strong_duality_theorem_1_12 x).1 hx
  have hcomp := (P.objective_eq_iff_complementary hxF hy).1 hval
  refine (P.strong_duality_theorem_1_12 z).2 ⟨hz, ys, hy,
    (P.objective_eq_iff_complementary hz hy).2 ?_⟩
  intro j
  by_cases hj : z j = 0
  · rw [hj, zero_mul]
  · have hxj := mem_activeColumns.1 (hzx (mem_activeColumns.2 hj))
    rw [(mul_eq_zero.mp (hcomp j)).resolve_left hxj, mul_zero]

/-- The counted purification returns a basic feasible point that is still
optimal. Its support is contained in the input optimum's support. -/
theorem densePurifyOptimalBasic_correct (P : LinearProgram m n) (x : n → ℝ)
    (hA : Function.Surjective P.A.mulVecLin) (hx : x ∈ P.primalOptimal) :
    let out := densePurifyOptimalBasic P x
    P.IsBasicFeasible (out.1.1 : Set n) out.1.2 ∧ out.1.2 ∈ P.primalOptimal ∧
      ∀ j, x j = 0 → out.1.2 j = 0 := by
  let z := (densePurifySupport P.A (Fintype.card n) x).1
  obtain ⟨hzA, hnon, hsub, hind⟩ :=
    densePurifySupport_spec P.A _ x hx.1.2 (Finset.card_le_univ _)
  obtain ⟨hB₀, hB⟩ := denseExtendColumns_basis P (activeColumns z) hind hA
  have hz : z ∈ P.primalFeasible := ⟨hzA.trans hx.1.1, hnon⟩
  refine ⟨⟨hB, hz, ?_⟩, primalOptimal_of_support_subset P hx hz hsub, ?_⟩
  · intro j hj
    by_contra h
    exact hj (hB₀ (mem_activeColumns.2 h))
  · intro j hxj
    by_contra h
    exact (mem_activeColumns.1 (hsub (mem_activeColumns.2 h))) hxj

/-- At most one column scan per active-coordinate deletion and one
additional greedy basis scan are charged. -/
theorem densePurifyOptimalBasic_operations_le (P : LinearProgram m n) (x : n → ℝ)
    {D : ℕ} (hm : Fintype.card m ≤ D) (hn : Fintype.card n ≤ D) (hD : 1 ≤ D) :
    (densePurifyOptimalBasic P x).2 ≤
      Fintype.card n * (Fintype.card n * (24 * D ^ 3) + (8 * Fintype.card n + 2)) +
        Fintype.card n * (24 * D ^ 3) := by
  unfold densePurifyOptimalBasic
  refine Nat.add_le_add (densePurifySupport_operations_le _ _ _ hm hn hD) ?_
  simpa only [Finset.length_toList, Finset.card_univ] using denseExtendColumns_cost_le P.A
    (Finset.univ.toList : List n) _ hm hn hD

variable [DecidableEq m]

/-- An exact primal optimum of the integerized query can be purified on the
original rational constraints. The counted result is basic and optimal and
its coordinates admit the original Cramer width bound. -/
theorem densePurifyIntegerizedOptimal_encoded (D : EncodedLinearProgram m n) (x : n → ℝ)
    (hA : Function.Surjective D.toLinearProgram.A.mulVecLin)
    (hx : x ∈ D.toIntegerLinearProgram.toLinearProgram.primalOptimal) :
    let out := densePurifyOptimalBasic D.toLinearProgram x
    D.toLinearProgram.IsBasicFeasible (out.1.1 : Set n) out.1.2 ∧
      out.1.2 ∈ D.toLinearProgram.primalOptimal ∧
      (∀ j, x j = 0 → out.1.2 j = 0) ∧
      ∃ a : n → BinaryRational, ∀ j,
        (a j).value = out.1.2 j ∧
        (a j).bitSize ≤ 2 * (Fintype.card m ^ 2 + D.bitSize) + 3 := by
  rw [D.toIntegerLinearProgram_primalOptimal] at hx
  intro out
  obtain ⟨hb, hopt, hsub⟩ := densePurifyOptimalBasic_correct D.toLinearProgram x hA hx
  have hs : D.toLinearProgram.IsBasicSolution (out.1.1 : Set n) out.1.2 :=
    ⟨hb.1, hb.2.1.1, hb.2.2⟩
  obtain ⟨den, hden, hdenSize, num, hnum⟩ :=
    BinaryRational.exists_positive_commonDenominator (D.basicPrimal_commonDenominator hs)
  refine ⟨hb, hopt, hsub, fun j ↦ ⟨num j, den, hden⟩, fun j ↦ ⟨?_, ?_⟩⟩
  · simp only [BinaryRational.value]
    exact (hnum j).2.symm
  · apply BinaryRational.bitSize_le_of_magnitudes (a := ⟨num j, den, hden⟩) _ hdenSize
    change ((num j).natAbs : ℝ) ≤ _
    rw [show ((num j).natAbs : ℝ) = |(num j : ℝ)| by
      rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]]
    exact (hnum j).1

end Ye
