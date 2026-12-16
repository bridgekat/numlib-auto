/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter09.Section03.DenseRationalGlcpProjection
import NumlibSurface.Texts.Ye.Chapter09.Section03.RationalSquareWidth

/-!
# Ye, Section 9.3.3: Exact rational elimination with explicit index order

A caller supplies ordered row and column enumerations. Each recursive pivot
uses the subsequences that exclude the chosen row and column. For finite
ordinal indices the enumerations are the ordinary increasing lists.
-/

open Matrix
open scoped Matrix

namespace Ye

/-- Keep all indices except the pivot, preserving their order. -/
def eliminationEraseIndex {α : Type*} [DecidableEq α] (xs : List α) (a : α) :
    List {i : α // i ≠ a} := xs.filterMap fun i ↦ if h : i ≠ a then some ⟨i, h⟩ else none

/-- Erasing the pivot preserves coverage of the remaining index type. -/
theorem mem_eliminationEraseIndex {α : Type*} [DecidableEq α] {xs : List α} {a : α}
    (hx : ∀ i : α, i ∈ xs) (i : {j : α // j ≠ a}) : i ∈ eliminationEraseIndex xs a :=
  List.mem_filterMap.mpr ⟨i.val, hx i.val, by simp [i.property]⟩

/-- Select the first nonzero entry in the given row and column orders. -/
def listedRationalPivot {m n : Type*} (A : Matrix m n ℚ)
    (rows : List m) (cols : List n) : Option (m × n) :=
  (rows.flatMap fun i ↦ cols.map fun j ↦ (i, j)).find? fun ij ↦ decide (A ij.1 ij.2 ≠ 0)

/-- The selected rational pivot is nonzero. -/
theorem listedRationalPivot_ne_zero {m n : Type*} {A : Matrix m n ℚ}
    {rows : List m} {cols : List n} {i : m} {j : n}
    (h : listedRationalPivot A rows cols = some (i, j)) : A i j ≠ 0 := by
  unfold listedRationalPivot at h
  have hd := List.find?_some h
  exact of_decide_eq_true hd

/-- If complete lists reveal no pivot, the matrix is zero. -/
theorem listedRationalPivot_eq_none {m n : Type*} {A : Matrix m n ℚ}
    {rows : List m} {cols : List n} (hr : ∀ i : m, i ∈ rows) (hc : ∀ j : n, j ∈ cols)
    (h : listedRationalPivot A rows cols = none) : A = 0 := by
  ext i j
  have hmem : (i, j) ∈ rows.flatMap (fun r ↦ cols.map fun c ↦ (r, c)) :=
    List.mem_flatMap.mpr ⟨i, hr i, List.mem_map.mpr ⟨j, hc j, rfl⟩⟩
  have hh := List.find?_eq_none.mp h (i, j) hmem
  by_contra! hz
  exact hh (decide_eq_true hz)

private def zeroOnRows {m : Type*} (rows : List m) (b : m → ℚ) : Bool :=
  rows.all fun i ↦ decide (b i = 0)

private theorem zeroOnRows_iff {m : Type*} {rows : List m} {b : m → ℚ}
    (hr : ∀ i : m, i ∈ rows) : zeroOnRows rows b = true ↔ b = 0 := by
  rw [zeroOnRows, List.all_eq_true]
  constructor
  · intro h
    exact funext (fun i ↦ of_decide_eq_true (h i (hr i)))
  · intro h i _
    simp [h]

private def listedBackSubstitute {m n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix m n ℚ) (b : m → ℚ) (p : m) (q : n) (z : {j : n // j ≠ q} → ℚ) : n → ℚ :=
  let t := (b p - ∑ j : {j : n // j ≠ q}, A p j * z j) / A p q
  fun j ↦ if h : j = q then t else z ⟨j, h⟩

private theorem listedBackSubstitute_correct {m n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix m n ℚ) (b : m → ℚ) (p : m) (q : n) (hp : A p q ≠ 0)
    (z : {j : n // j ≠ q} → ℚ) (hz : A.pivotComplement p q *ᵥ z = A.pivotRhs b p q) :
    A *ᵥ listedBackSubstitute A b p q z = b := by
  let x := listedBackSubstitute A b p q z
  have hrest (j : {j : n // j ≠ q}) : x j = z j := by simp [x, listedBackSubstitute, j.2]
  apply (A.mulVec_eq_iff_pivotComplement b x p q hp).2
  refine ⟨?_, (funext hrest).symm ▸ hz⟩
  have hx : x q = (b p - ∑ j : {j : n // j ≠ q}, A p j * z j) / A p q := by
    simp [x, listedBackSubstitute]
  have hsum : (∑ j ∈ Finset.univ.erase q, A p j * x j) =
      ∑ j : {j : n // j ≠ q}, A p j * z j := by
    have h' : (∑ j ∈ Finset.univ.erase q, A p j * x j) =
        ∑ j : {j : n // j ≠ q}, A p j * x j :=
      Finset.sum_subtype (p := fun j ↦ j ≠ q) (Finset.univ.erase q) (fun j ↦ by simp)
        (fun j ↦ A p j * x j)
    rw [h']
    simp only [hrest]
  calc
    _ = A p q * x q + ∑ j ∈ Finset.univ.erase q, A p j * x j := by
      rw [mulVec_apply_eq_sum, Finset.add_sum_erase _ (fun j ↦ A p j * x j) (Finset.mem_univ q)]
    _ = b p := by rw [hsum, hx, mul_div_cancel₀ _ hp, sub_add_cancel]

/-- Evaluate listed coordinates before passing the array to another pivot. -/
def materializeListed {ι α : Type*} [DecidableEq ι] (xs : List ι) (v : ι → α) :
    ι → α :=
  let entries := xs.map fun i ↦ (i, v i)
  fun i ↦
    match entries.find? (fun entry ↦ decide (entry.1 = i)) with
    | some entry => entry.2
    | none => v i

/-- Storing the listed entries preserves the function at every index. -/
@[simp]
theorem materializeListed_eq {ι α : Type*} [DecidableEq ι] (xs : List ι) (v : ι → α) :
    materializeListed xs v = v := by
  funext i
  induction xs with
  | nil => rfl
  | cons a tail ih =>
      by_cases h : a = i
      · subst a
        simp [materializeListed]
      · simpa [materializeListed, h] using ih

private def materializeSystem {m n : Type*} [DecidableEq m] [DecidableEq n]
    (rows : List m) (cols : List n) (A : Matrix m n ℚ) : Matrix m n ℚ :=
  materializeListed rows (fun i ↦ materializeListed cols (A i))

@[simp]
private theorem materializeSystem_eq {m n : Type*} [DecidableEq m] [DecidableEq n]
    (rows : List m) (cols : List n) (A : Matrix m n ℚ) :
    materializeSystem rows cols A = A := by
  simp [materializeSystem]
  rfl

private def listedRationalSolveAux (fuel : ℕ) {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] (A : Matrix m n ℚ) (b : m → ℚ)
    (rows : List m) (cols : List n) : Option (n → ℚ) × ℕ :=
  match fuel with
  | 0 => (if zeroOnRows rows b then some 0 else none, rows.length)
  | d + 1 =>
    match listedRationalPivot A rows cols with
    | none => (if zeroOnRows rows b then some 0 else none, rows.length * cols.length + rows.length)
    | some (p, q) =>
      let rs := eliminationEraseIndex rows p
      let cs := eliminationEraseIndex cols q
      let out := listedRationalSolveAux d (materializeSystem rs cs (A.pivotComplement p q))
        (materializeListed rs (A.pivotRhs b p q)) rs cs
      (out.1.map (listedBackSubstitute A b p q),
        out.2 + (4 * rows.length * cols.length + 4 * rows.length + 2 * cols.length + 2))
termination_by fuel

/-- Deterministic exact rational elimination in the given row and column
orders. The caller supplies exhaustive duplicate-free enumerations. -/
def listedRationalCompatibleSolve {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A : Matrix m n ℚ) (b : m → ℚ)
    (rows : List m) (cols : List n) : Option (n → ℚ) × ℕ :=
  listedRationalSolveAux (Fintype.card n) (materializeSystem rows cols A)
    (materializeListed rows b) rows cols

private theorem listedRationalCompatibleSolve_eq_aux {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A : Matrix m n ℚ) (b : m → ℚ)
    (rows : List m) (cols : List n) :
    listedRationalCompatibleSolve A b rows cols =
      listedRationalSolveAux (Fintype.card n) A b rows cols := by
  simp [listedRationalCompatibleSolve]

private theorem listedRationalSolveAux_correct (fuel : ℕ) {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] (A : Matrix m n ℚ) (b : m → ℚ)
    (rows : List m) (cols : List n) (hr : ∀ i : m, i ∈ rows) (hc : ∀ j : n, j ∈ cols)
    (hf : Fintype.card n ≤ fuel) :
    (∀ x, (listedRationalSolveAux fuel A b rows cols).1 = some x → A *ᵥ x = b) ∧
      ((∃ x, A *ᵥ x = b) → (listedRationalSolveAux fuel A b rows cols).1.isSome) := by
  induction fuel generalizing m n with
  | zero =>
    have h0 : Fintype.card n = 0 := Nat.eq_zero_of_le_zero hf
    let : IsEmpty n := Fintype.card_eq_zero_iff.mp h0
    have hA (x : n → ℚ) : A *ᵥ x = 0 := by
      funext i
      simp [mulVec_apply_eq_sum]
    rw [listedRationalSolveAux]
    simp only [Option.ite_none_right_eq_some, Option.some.injEq, and_imp, forall_apply_eq_imp_iff,
      hA, Option.isSome_ite, forall_exists_index, zeroOnRows_iff hr]
    exact ⟨Eq.symm, fun _ h ↦ h.symm⟩
  | succ f ih =>
    rw [listedRationalSolveAux]
    cases hp : listedRationalPivot A rows cols with
    | none =>
      have hA := listedRationalPivot_eq_none hr hc hp
      simp only [hA, zero_mulVec, Option.ite_none_right_eq_some, Option.some.injEq, and_imp,
        forall_apply_eq_imp_iff, Option.isSome_ite, forall_exists_index, zeroOnRows_iff hr]
      exact ⟨Eq.symm, fun _ h ↦ h.symm⟩
    | some pq =>
      obtain ⟨p, q⟩ := pq
      simp only [materializeSystem_eq, materializeListed_eq]
      have hn : Fintype.card {j : n // j ≠ q} ≤ f := by
        have h := Fintype.card_subtype_lt (p := fun j : n ↦ j ≠ q) (not_not_intro rfl)
        omega
      have hp₀ := listedRationalPivot_ne_zero hp
      obtain ⟨hs, he⟩ := ih (A.pivotComplement p q) (A.pivotRhs b p q)
        (eliminationEraseIndex rows p) (eliminationEraseIndex cols q)
        (mem_eliminationEraseIndex hr) (mem_eliminationEraseIndex hc) hn
      let out := listedRationalSolveAux f (A.pivotComplement p q) (A.pivotRhs b p q)
        (eliminationEraseIndex rows p) (eliminationEraseIndex cols q)
      refine ⟨?_, ?_⟩
      · intro x hx
        obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.mp hx
        exact listedBackSubstitute_correct A b p q hp₀ z (hs z hz)
      · rintro ⟨x, hx⟩
        have hz := ((A.mulVec_eq_iff_pivotComplement b x p q hp₀).mp hx).2
        change (out.1.map _).isSome
        simpa only [Option.isSome_map] using he ⟨_, hz⟩

/-- The listed rational implementation returns an exact solution precisely
when the system is compatible, provided the two lists are exhaustive. -/
theorem listedRationalCompatibleSolve_correct {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A : Matrix m n ℚ) (b : m → ℚ)
    (rows : List m) (cols : List n) (hr : ∀ i : m, i ∈ rows) (hc : ∀ j : n, j ∈ cols) :
    (∀ x, (listedRationalCompatibleSolve A b rows cols).1 = some x → A *ᵥ x = b) ∧
      ((listedRationalCompatibleSolve A b rows cols).1.isSome ↔ ∃ x, A *ᵥ x = b) := by
  rw [listedRationalCompatibleSolve_eq_aux]
  obtain ⟨hs, he⟩ := listedRationalSolveAux_correct (Fintype.card n) A b rows cols hr hc le_rfl
  exact ⟨hs, ⟨fun h ↦ let ⟨x, hx⟩ := Option.isSome_iff_exists.1 h; ⟨x, hs x hx⟩, he⟩⟩


private theorem listedRationalSolveAux_basic (fuel : ℕ) {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix m n ℚ) (b : m → ℚ) (rows : List m) (cols : List n)
    {x : n → ℚ} (hx : (listedRationalSolveAux fuel A b rows cols).1 = some x) :
    ∀ y : n → ℚ, (∀ j, x j = 0 → y j = 0) → A *ᵥ y = 0 → y = 0 := by
  induction fuel generalizing m n with
  | zero =>
      rw [listedRationalSolveAux] at hx
      change (if zeroOnRows rows b then some 0 else none) = some x at hx
      have he := Option.some.inj (Option.ite_none_right_eq_some.mp hx).2
      exact fun _ hy _ ↦ funext fun j ↦ hy j (by rw [← he]; rfl)
  | succ f ih =>
      rw [listedRationalSolveAux] at hx
      cases hp : listedRationalPivot A rows cols with
      | none =>
          rw [hp] at hx
          change (if zeroOnRows rows b then some 0 else none) = some x at hx
          have he := Option.some.inj (Option.ite_none_right_eq_some.mp hx).2
          exact fun _ hy _ ↦ funext fun j ↦ hy j (by rw [← he]; rfl)
      | some pq =>
          obtain ⟨p, q⟩ := pq
          rw [hp] at hx
          simp only [materializeSystem_eq, materializeListed_eq] at hx
          obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.mp hx
          intro y hy hAy
          have hp₀ := listedRationalPivot_ne_zero hp
          have hsub : (A.pivotComplement p q) *ᵥ (fun j : {j : n // j ≠ q} ↦ y j) = 0 := by
            funext i
            simp [A.pivotComplement_mulVec y p q hp₀ i, hAy]
          have hyz (j : {j : n // j ≠ q}) (h : z j = 0) : y j = 0 :=
            hy j (by simp [listedBackSubstitute, j.2, h])
          have hy0 := ih (A.pivotComplement p q) (A.pivotRhs b p q)
            (eliminationEraseIndex rows p) (eliminationEraseIndex cols q) hz _ hyz hsub
          have hrest (j : n) (hj : j ≠ q) : y j = 0 := congrFun hy0 ⟨j, hj⟩
          have he : (A *ᵥ y) p = A p q * y q := by
            rw [mulVec_apply_eq_sum, Finset.sum_eq_single q]
            · intro j _ hj
              simp [hrest j hj]
            · simp
          have hq : y q = 0 :=
            (mul_eq_zero.mp (he.symm.trans (congrFun hAy p))).resolve_left hp₀
          exact funext fun j ↦ if h : j = q then h ▸ hq else hrest j h

/-- The nonzero coordinates returned by listed elimination are supported on
linearly independent columns, including for a rank-deficient input. -/
theorem listedRationalCompatibleSolve_basic {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A : Matrix m n ℚ) (b : m → ℚ)
    (rows : List m) (cols : List n)
    {x : n → ℚ} (hx : (listedRationalCompatibleSolve A b rows cols).1 = some x) :
    ∀ y : n → ℚ, (∀ j, x j = 0 → y j = 0) → A *ᵥ y = 0 → y = 0 := by
  rw [listedRationalCompatibleSolve_eq_aux] at hx
  exact listedRationalSolveAux_basic _ A b rows cols hx

section Square

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- In the nonsingular rational case, the actual listed solver succeeds
and every coordinate of its returned solution has polynomial width. -/
theorem listedRationalSquareSolve_ratWidth (A : Matrix m m ℚ) (b : m → ℚ)
    (rows : List m) (hrows : ∀ i : m, i ∈ rows) (L : ℕ)
    (hA : ∀ i j, RatBinaryWidth L (A i j)) (hb : ∀ i, RatBinaryWidth L (b i))
    (hdet : A.det ≠ 0) :
    let N := Fintype.card m
    ∃ x, (listedRationalCompatibleSolve A b rows rows).1 = some x ∧ A *ᵥ x = b ∧
      ∀ j, RatBinaryWidth ((N + 1) ^ 2 * (N * (N + 1) * (2 * L + 3) + 1)) (x j) := by
  intro N
  have hm := listedRationalCompatibleSolve_correct A b rows rows hrows hrows
  have hA' := isUnit_iff_ne_zero.mpr hdet
  have hs : A *ᵥ (A⁻¹ *ᵥ b) = b := by rw [mulVec_mulVec, mul_nonsing_inv A hA', one_mulVec]
  obtain ⟨x, he⟩ := Option.isSome_iff_exists.mp (hm.2.mpr ⟨_, hs⟩)
  exact ⟨x, he, hm.1 x he, rationalSquareSolve_ratWidth A b x L hA hb hdet (hm.1 x he)⟩

end Square

/-- Every value returned by actual listed elimination has polynomial width,
including when pivots stop with a rank-deficient system. -/
theorem listedRationalCompatibleSolve_ratWidth {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A : Matrix m n ℚ) (b : m → ℚ)
    (rows : List m) (cols : List n) (hr : ∀ i : m, i ∈ rows) (hc : ∀ j : n, j ∈ cols)
    (L : ℕ) (hA : ∀ i j, RatBinaryWidth L (A i j)) (hb : ∀ i, RatBinaryWidth L (b i))
    {x : n → ℚ} (hx : (listedRationalCompatibleSolve A b rows cols).1 = some x) :
    let M := Fintype.card m
    let N := Fintype.card n
    let G := (2 * L + 1) * M
    ∀ j, RatBinaryWidth ((N + 1) ^ 2 * (N * (N + 1) * (2 * G + 3) + 1)) (x j) := by
  exact rationalBasicSolve_ratWidth A b x L hA hb
    ((listedRationalCompatibleSolve_correct A b rows cols hr hc).1 x hx)
    (listedRationalCompatibleSolve_basic A b rows cols hx)

universe u

/-- A bound on the scalar widths of all Schur stages with at most `N` pivots. -/
def rationalEliminationStageWidth (M N L : ℕ) : ℕ :=
  let W := M * (N + 1) * (2 * L + 3)
  (N + 1) ^ 2 * (W + 1) + W

/-- A uniform solution width for the independent support returned by elimination. -/
def rationalEliminationSolutionWidth (M N E : ℕ) : ℕ :=
  (N + 1) ^ 2 * (N * (N + 1) * (2 * ((2 * E + 1) * M) + 3) + 1)

/-- A bound on normalized operands and results of the exact pivot updates
and back-substitution, expressed in terms of the input dimensions and width. -/
def rationalEliminationOperationWidth (M N L : ℕ) : ℕ :=
  let E := rationalEliminationStageWidth M N L
  let S := rationalEliminationSolutionWidth M N E
  4 * E + (E + S + 1) * N + S + 2

/-- Width checks for the concrete listed elimination, with the same pivot,
reduced system and back-substitution operands as the implementation. -/
def ListedRationalEliminationWithin (B fuel : ℕ) {m n : Type u}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix m n ℚ) (b : m → ℚ) (rows : List m) (cols : List n) : Prop :=
  (∀ i j, RatBinaryWidth B (A i j)) ∧ (∀ i, RatBinaryWidth B (b i)) ∧
    match fuel with
    | 0 => True
    | f + 1 =>
      match listedRationalPivot A rows cols with
      | none => True
      | some (p, q) =>
        let rs := eliminationEraseIndex rows p
        let cs := eliminationEraseIndex cols q
        let A' := A.pivotComplement p q
        let b' := A.pivotRhs b p q
        (∀ i : {i : m // i ≠ p}, RatBinaryWidth B (A i q / A p q) ∧
          RatBinaryWidth B ((A i q / A p q) * b p) ∧ RatBinaryWidth B (b' i)) ∧
        (∀ (i : {i : m // i ≠ p}) (j : {j : n // j ≠ q}),
          RatBinaryWidth B ((A i q / A p q) * A p j) ∧ RatBinaryWidth B (A' i j)) ∧
        (∀ z, (listedRationalSolveAux f A' b' rs cs).1 = some z →
          (∀ j : {j : n // j ≠ q}, RatBinaryWidth B (z j) ∧ RatBinaryWidth B (A p j * z j)) ∧
          (∀ s : Finset {j : n // j ≠ q}, RatBinaryWidth B (∑ j ∈ s, A p j * z j)) ∧
          RatBinaryWidth B (b p - ∑ j : {j : n // j ≠ q}, A p j * z j) ∧
          RatBinaryWidth B ((b p - ∑ j : {j : n // j ≠ q}, A p j * z j) / A p q)) ∧
        ListedRationalEliminationWithin B f A' b' rs cs
termination_by fuel

private theorem listedRationalEliminationWithin_trace
    {r c : Type u} [Fintype r] [Fintype c]
    (A : Matrix r c ℚ) (b : r → ℚ) (L : ℕ)
    (hA : ∀ i j, RatBinaryWidth L (A i j)) (hb : ∀ i, RatBinaryWidth L (b i))
    (fuel : ℕ) {m n : Type u} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (R : Matrix m n ℚ) (s : m → ℚ) (rows : List m) (cols : List n)
    (hr : ∀ i : m, i ∈ rows) (hc : ∀ j : n, j ∈ cols)
    (hM : Fintype.card m ≤ Fintype.card r) (hf : Fintype.card n ≤ fuel)
    {iMap : m → r} {jMap : n → c} {k : ℕ}
    (trace : EliminationPivotTrace A b iMap jMap R s k) (hk : k + fuel ≤ Fintype.card c) :
    ListedRationalEliminationWithin
      (rationalEliminationOperationWidth (Fintype.card r) (Fintype.card c) L)
      fuel R s rows cols := by
  let M := Fintype.card r
  let N := Fintype.card c
  let E := rationalEliminationStageWidth M N L
  let S := rationalEliminationSolutionWidth M N E
  let B := rationalEliminationOperationWidth M N L
  have hEB : E ≤ B := by
    change E ≤ 4 * E + (E + S + 1) * N + S + 2
    omega
  have hPB : 4 * E + 1 ≤ B := by
    change 4 * E + 1 ≤ 4 * E + (E + S + 1) * N + S + 2
    omega
  have hSB : S ≤ B := by
    change S ≤ 4 * E + (E + S + 1) * N + S + 2
    omega
  have hstage (j : ℕ) (hj : j ≤ N) :
      (j + 1) ^ 2 * (M * (N + 1) * (2 * L + 3) + 1) + M * (N + 1) * (2 * L + 3) ≤ E := by
    dsimp only [E, rationalEliminationStageWidth]
    gcongr
  change ListedRationalEliminationWithin B fuel R s rows cols
  induction fuel generalizing m n k with
  | zero =>
    obtain ⟨hR, hs⟩ := rationalEliminationTrace_ratWidth A b L hA hb trace
    have hE := hstage k (Nat.le_of_add_right_le hk)
    rw [ListedRationalEliminationWithin]
    exact ⟨fun i j ↦ (hR i j).mono (hE.trans hEB), fun i ↦ (hs i).mono (hE.trans hEB), trivial⟩
  | succ f ih =>
    obtain ⟨hR, hs⟩ := rationalEliminationTrace_ratWidth A b L hA hb trace
    have hE := hstage k (Nat.le_of_add_right_le hk)
    have hRE i j : RatBinaryWidth E (R i j) := (hR i j).mono hE
    have hsE i : RatBinaryWidth E (s i) := (hs i).mono hE
    rw [ListedRationalEliminationWithin]
    refine ⟨fun i j ↦ (hRE i j).mono hEB, fun i ↦ (hsE i).mono hEB, ?_⟩
    cases hp : listedRationalPivot R rows cols with
    | none => exact trivial
    | some pair =>
      obtain ⟨p, q⟩ := pair
      let rs := eliminationEraseIndex rows p
      let cs := eliminationEraseIndex cols q
      let A' := R.pivotComplement p q
      let b' := R.pivotRhs s p q
      let M' := Fintype.card {i : m // i ≠ p}
      let N' := Fintype.card {j : n // j ≠ q}
      have hp₀ := listedRationalPivot_ne_zero hp
      have hM' : M' ≤ M := (Fintype.card_le_of_injective Subtype.val Subtype.val_injective).trans hM
      have hcol : N' < Fintype.card n :=
        Fintype.card_subtype_lt (p := fun j : n ↦ j ≠ q) (not_not_intro rfl)
      have hf' : N' ≤ f := Nat.le_of_lt_succ (hcol.trans_le hf)
      have hk' : k + 1 + f ≤ N := by dsimp [N]; omega
      have hN' : N' ≤ N := hf'.trans (Nat.le_of_add_left_le hk')
      have hr' : ∀ i, i ∈ rs := mem_eliminationEraseIndex hr
      have hc' : ∀ j, j ∈ cs := mem_eliminationEraseIndex hc
      have htrace := trace.pivot p q hp₀
      have hnext := ih A' b' rs cs hr' hc' hM' hf' htrace hk'
      refine ⟨?_, ?_, ?_, hnext⟩
      · intro i
        obtain ⟨hd, hm, hu⟩ := ratBinaryWidth_pivotUpdate (hsE i) (hRE i q) (hsE p) (hRE p q) hp₀
        exact ⟨hd.mono (by omega), hm.mono (by omega), hu.mono hPB⟩
      · intro i j
        obtain ⟨_, hm, hu⟩ :=
          ratBinaryWidth_pivotUpdate (hRE i j) (hRE i q) (hRE p j) (hRE p q) hp₀
        exact ⟨hm.mono (by omega), hu.mono hPB⟩
      · intro z hz
        obtain ⟨hA', hb'⟩ := rationalEliminationTrace_ratWidth A b L hA hb htrace
        have hE' := hstage (k + 1) (Nat.le_of_add_right_le hk')
        have hA'E i j : RatBinaryWidth E (A' i j) := (hA' i j).mono hE'
        have hb'E i : RatBinaryWidth E (b' i) := (hb' i).mono hE'
        have hzEq := (listedRationalSolveAux_correct f A' b' rs cs hr' hc' hf').1 z hz
        have hzBasic := listedRationalSolveAux_basic f A' b' rs cs hz
        have hzWidth := rationalBasicSolve_ratWidth A' b' z E hA'E hb'E hzEq hzBasic
        have hSW : rationalEliminationSolutionWidth M' N' E ≤ S := by
          unfold S rationalEliminationSolutionWidth
          gcongr
        have hzS j : RatBinaryWidth S (z j) := (hzWidth j).mono hSW
        obtain ⟨hm, hsum, hsub, hdiv⟩ := ratBinaryWidth_backSubstitution
          (fun j : {j : n // j ≠ q} ↦ R p j) z (fun j ↦ hRE p j) hzS (hRE p q) (hsE p) hp₀
        have hprod : (E + S + 1) * N' ≤ (E + S + 1) * N := Nat.mul_le_mul_left _ hN'
        have hsumB : E + (E + S + 1) * N' + 1 + E ≤ B := by
          change E + (E + S + 1) * N' + 1 + E ≤ 4 * E + (E + S + 1) * N + S + 2
          omega
        have hmB : E + S ≤ B := by
          change E + S ≤ 4 * E + (E + S + 1) * N + S + 2
          omega
        have hsumOnly : (E + S + 1) * N' ≤ B := by omega
        have hsubB : E + (E + S + 1) * N' + 1 ≤ B := by omega
        exact ⟨fun j ↦ ⟨(hzS j).mono hSB, (hm j).mono hmB⟩,
          fun t ↦ (hsum t).mono hsumOnly, hsub.mono hsubB, hdiv.mono hsumB⟩

/-- Every executed pivot and back-substitution of the listed algorithm has a
polynomial bound on its rational operands and results. -/
theorem listedRationalCompatibleSolve_eliminationWidth {m n : Type u}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix m n ℚ) (b : m → ℚ) (rows : List m) (cols : List n)
    (hr : ∀ i : m, i ∈ rows) (hc : ∀ j : n, j ∈ cols)
    (L : ℕ) (hA : ∀ i j, RatBinaryWidth L (A i j)) (hb : ∀ i, RatBinaryWidth L (b i)) :
    ListedRationalEliminationWithin
      (rationalEliminationOperationWidth (Fintype.card m) (Fintype.card n) L)
      (Fintype.card n) A b rows cols :=
  listedRationalEliminationWithin_trace A b L hA hb _ A b rows cols hr hc le_rfl le_rfl
    EliminationPivotTrace.initial (by simp)

private theorem length_eliminationEraseIndex_le {α : Type*} [DecidableEq α] (xs : List α) (a : α) :
    (eliminationEraseIndex xs a).length ≤ xs.length := by
  exact List.length_filterMap_le _ _

private theorem listedRationalSolveAux_operations_le (fuel D : ℕ) {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] (A : Matrix m n ℚ) (b : m → ℚ)
    (rows : List m) (cols : List n) (hr : rows.length ≤ D) (hc : cols.length ≤ D) (hD : 1 ≤ D) :
    (listedRationalSolveAux fuel A b rows cols).2 ≤ 12 * D ^ 2 * (fuel + 1) := by
  have hD₂ : D ≤ D ^ 2 := by nlinarith only [Nat.mul_le_mul_left D hD]
  have hRC : rows.length * cols.length ≤ D ^ 2 := by
    rw [pow_two]
    exact Nat.mul_le_mul hr hc
  induction fuel generalizing m n with
  | zero =>
    rw [listedRationalSolveAux]
    change rows.length ≤ 12 * D ^ 2 * (0 + 1)
    linarith only [hr, hD₂]
  | succ f ih =>
    rw [listedRationalSolveAux]
    cases hp : listedRationalPivot A rows cols with
    | none =>
      have hT : 12 * D ^ 2 ≤ 12 * D ^ 2 * (f + 1 + 1) :=
        Nat.le_mul_of_pos_right _ (by omega)
      change rows.length * cols.length + rows.length ≤ 12 * D ^ 2 * (f + 1 + 1)
      linarith only [hT, hRC, hr, hD₂]
    | some pq =>
      obtain ⟨p, q⟩ := pq
      simp only [materializeSystem_eq, materializeListed_eq]
      have hr' := (length_eliminationEraseIndex_le rows p).trans hr
      have hc' := (length_eliminationEraseIndex_le cols q).trans hc
      have hRC' : (eliminationEraseIndex rows p).length * (eliminationEraseIndex cols q).length ≤
          D ^ 2 :=
        (Nat.mul_le_mul hr' hc').trans_eq (pow_two D).symm
      have h := ih (A.pivotComplement p q) (A.pivotRhs b p q) (eliminationEraseIndex rows p)
        (eliminationEraseIndex cols q) hr' hc' hRC'
      have hsum : 4 * rows.length * cols.length + 4 * rows.length + 2 * cols.length + 2 ≤
          12 * D ^ 2 := by nlinarith only [hRC, hr, hc, hD₂, hD]
      exact (Nat.add_le_add h hsum).trans_eq (by ring)

/-- The listed rational solver uses cubic work in the dimension and the
length of the supplied enumerations. -/
theorem listedRationalCompatibleSolve_operations_le {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A : Matrix m n ℚ) (b : m → ℚ) (rows : List m) (cols : List n)
    {D : ℕ} (hr : rows.length ≤ D) (hc : cols.length ≤ D) (hn : Fintype.card n ≤ D)
    (hD : 1 ≤ D) : (listedRationalCompatibleSolve A b rows cols).2 ≤ 24 * D ^ 3 := by
  rw [listedRationalCompatibleSolve_eq_aux]
  refine (listedRationalSolveAux_operations_le (Fintype.card n) D A b rows cols hr hc hD).trans ?_
  calc
    _ ≤ 12 * D ^ 2 * (2 * D) := by gcongr; omega
    _ = _ := by ring

variable {m i : Type*} [Fintype m] [Fintype i] [DecidableEq m]

/-- A rational Gram projection with the explicit index order required for
native evaluation. It returns a normal multiplier and the exact residual. -/
def listedRationalKernelProjector (F : Matrix m i ℚ) (g : i → ℚ) (rows : List m) :
    Option ((m → ℚ) × (i → ℚ)) × ℕ :=
  let D := max rows.length (Fintype.card i)
  let out := listedRationalCompatibleSolve (F * Fᵀ) (F *ᵥ g) rows rows
  (out.1.map (fun v ↦ (v, g - Fᵀ *ᵥ v)), out.2 + (2 * D ^ 3 + 4 * D ^ 2 + D))

/-- The native rational Gram solver gives the same projected direction as
the real projector, including when the multiplier is nonunique. -/
theorem listedRationalKernelProjector_correct (F : Matrix m i ℚ) (g : i → ℚ) (rows : List m)
    (hrows : ∀ i : m, i ∈ rows) :
    let F' := F.map (Rat.castHom ℝ)
    let g' := fun j ↦ (g j : ℝ)
    ∃ (v : m → ℚ) (r : i → ℚ), (listedRationalKernelProjector F g rows).1 = some (v, r) ∧
      (F * Fᵀ) *ᵥ v = F *ᵥ g ∧
      (fun j ↦ (r j : ℝ)) = g' - F'ᵀ *ᵥ (F'ᵀ.pinv *ᵥ g') := by
  let P := F * Fᵀ
  let b := F *ᵥ g
  obtain ⟨w, z, hz, hw, hreal⟩ := denseRationalKernelProjector_correct F g
  have hsurj := listedRationalCompatibleSolve_correct P b rows rows hrows hrows
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (hsurj.2.2 ⟨w, hw⟩)
  have hvb := hsurj.1 v hv
  have hprod : Fᵀ *ᵥ v = Fᵀ *ᵥ w := by
    let l := Fᵀ *ᵥ (v - w)
    have hFl : F *ᵥ l = 0 := by
      dsimp only [l]
      rw [mulVec_mulVec, mulVec_sub, hvb, hw, sub_self]
    have hll : l ⬝ᵥ l = 0 := by
      change l ⬝ᵥ (Fᵀ *ᵥ (v - w)) = 0
      rw [dotProduct_transpose_mulVec, hFl, dotProduct_zero]
    have hl := dotProduct_self_eq_zero.1 hll
    dsimp only [l] at hl
    exact sub_eq_zero.mp (by rwa [mulVec_sub] at hl)
  have hz' : z = g - Fᵀ *ᵥ w := by
    change ((denseCompatibleSolve P b).1.map _) = some (w, z) at hz
    obtain ⟨u, _, he⟩ := Option.map_eq_some_iff.mp hz
    have hu : u = w := congrArg Prod.fst he
    exact (congrArg Prod.snd he : g - Fᵀ *ᵥ u = z).symm.trans (by rw [hu])
  refine ⟨v, g - Fᵀ *ᵥ v, ?_, hvb, ?_⟩
  · change ((listedRationalCompatibleSolve P b rows rows).1.map _) = _
    rw [hv]
    rfl
  · rw [hprod, ← hz']
    exact hreal


/-- Cubic arithmetic charge for the listed rational normal solve and projection. -/
theorem listedRationalKernelProjector_operations_le (F : Matrix m i ℚ) (g : i → ℚ)
    (rows : List m) (hrows : Fintype.card m ≤ rows.length)
    (hD : 1 ≤ max rows.length (Fintype.card i)) :
    (listedRationalKernelProjector F g rows).2 ≤ 31 * (max rows.length (Fintype.card i)) ^ 3 := by
  let D := max rows.length (Fintype.card i)
  have h := listedRationalCompatibleSolve_operations_le (F * Fᵀ) (F *ᵥ g) rows rows
    (le_max_left _ _) (le_max_left _ _) (hrows.trans (le_max_left _ _)) hD
  change 1 ≤ D at hD
  have hD₁ : D ≤ D ^ 2 := by nlinarith only [Nat.mul_le_mul_left D hD]
  have hD₂ : D ^ 2 ≤ D ^ 3 := by nlinarith only [Nat.mul_le_mul_left (D ^ 2) hD]
  change _ ≤ 24 * D ^ 3 at h
  change (listedRationalCompatibleSolve (F * Fᵀ) (F *ᵥ g) rows rows).2 +
    (2 * D ^ 3 + 4 * D ^ 2 + D) ≤ _
  change _ ≤ 31 * D ^ 3
  linarith only [h, hD₁, hD₂]


variable {n d : Type*} [Fintype n] [Fintype d]

private def listedEncodedRat (a : BinaryRational) : ℚ := a.numerator / (a.denominator : ℚ)

private def listedRatEncoding (q : ℚ) : BinaryRational := ⟨q.num, q.den, q.den_pos⟩

/-- The encoded GLCP constraints scaled by the current diagonal. -/
def glcpListedScaledMatrix (a : m × (n ⊕ n ⊕ d) → BinaryRational)
    (x : n ⊕ n ⊕ d → BinaryRational) : Matrix m (n ⊕ n ⊕ d) ℚ :=
  Matrix.of fun i j ↦ listedEncodedRat (a (i, j)) * listedEncodedRat (x j)

/-- The packed rational gradient before the kernel projection. -/
def glcpListedScaledGradient (x : n ⊕ n ⊕ d → BinaryRational) (ν : BinaryRational) :
    n ⊕ n ⊕ d → ℚ :=
  let Δ := ∑ j, listedEncodedRat (x (Sum.inl j)) * listedEncodedRat (x (Sum.inr (Sum.inl j)))
  let c := listedEncodedRat ν / Δ
  let g := fun j ↦ c * (listedEncodedRat (x (Sum.inl j)) *
    listedEncodedRat (x (Sum.inr (Sum.inl j)))) - 1
  Sum.elim g (Sum.elim g (fun _ ↦ -1))

/-- Native exact rational projection of the encoded gradient and recovery
of a normal multiplier, with an explicit equality-row ordering. -/
def glcpListedEncodedProjection (rows : List m) (a : m × (n ⊕ n ⊕ d) → BinaryRational)
    (x : n ⊕ n ⊕ d → BinaryRational) (ν : BinaryRational) :
    Option ((m → BinaryRational) × (n ⊕ n ⊕ d → BinaryRational)) × ℕ :=
  let out := listedRationalKernelProjector (glcpListedScaledMatrix a x)
    (glcpListedScaledGradient x ν) rows
  let N := max rows.length (Fintype.card (n ⊕ n ⊕ d))
  (out.1.map (fun (v, g) ↦ (listedRatEncoding ∘ v, listedRatEncoding ∘ g)),
    out.2 + (N ^ 2 + 10 * N + 5))

/-- A computable encoded gradient callback for the rounded GLCP chart run. -/
def glcpListedEncodedGradient (rows : List m) (a : m × (n ⊕ n ⊕ d) → BinaryRational)
    (ν : BinaryRational) (x : n ⊕ n ⊕ d → BinaryRational) : n ⊕ n ⊕ d → BinaryRational :=
  ((glcpListedEncodedProjection rows a x ν).1.map Prod.snd).getD (fun _ ↦ ⟨0, 1, Nat.one_pos⟩)

/-- Every complete row ordering gives the same exact encoded direction. -/
theorem glcpListedEncodedGradient_eq (rows : List m) (hrows : ∀ i : m, i ∈ rows)
    (a : m × (n ⊕ n ⊕ d) → BinaryRational) (ν : BinaryRational) (x : n ⊕ n ⊕ d → BinaryRational) :
    glcpListedEncodedGradient rows a ν x = glcpDenseEncodedGradient a ν x := by
  let F := glcpListedScaledMatrix a x
  let g := glcpListedScaledGradient x ν
  obtain ⟨v, r, hret, _, hr⟩ := listedRationalKernelProjector_correct F g rows hrows
  obtain ⟨w, s, hret', _, hs⟩ := denseRationalKernelProjector_correct F g
  have hrS : r = s := by
    funext i
    exact Rat.cast_injective (α := ℝ) (congrFun (hr.trans hs.symm) i)
  unfold glcpListedEncodedGradient glcpDenseEncodedGradient glcpListedEncodedProjection
    glcpDenseEncodedProjection
  dsimp only
  change ((((listedRationalKernelProjector F g rows).1.map _).map Prod.snd).getD _) =
    ((((denseRationalKernelProjector F g).1.map _).map Prod.snd).getD _)
  rw [hret, hret', hrS]
  rfl


@[simp] private theorem listedEncodedRat_cast (q : BinaryRational) :
    (listedEncodedRat q : ℝ) = q.value := by
  simp [listedEncodedRat, BinaryRational.value]

@[simp] private theorem listedRatEncoding_value (q : ℚ) :
    (listedRatEncoding q).value = (q : ℝ) := by
  change (q.num : ℝ) / q.den = (q : ℝ)
  rw [← Rat.cast_intCast, ← Rat.cast_natCast, ← Rat.cast_div, Rat.num_div_den]

/-- The native rational routine computes the exact scaled normal multiplier
and the projected gradient of the GLCP. Its canonical direction encoding
has polynomial width. -/
theorem glcpListedEncodedProjection_correct [Nonempty n] [DecidableEq n]
    [DecidableEq d]
    (rows : List m) (hrows : ∀ i : m, i ∈ rows)
    (A B : Matrix m n ℝ) (C : Matrix m d ℝ) (p : GlcpPotentialPoint n d)
    (ρ : ℝ) (hΔ : 0 < glcpObjective p)
    (a : m × (n ⊕ n ⊕ d) → BinaryRational) (x : n ⊕ n ⊕ d → BinaryRational)
    (ν : BinaryRational)
    (ha : ∀ i j, (a (i, j)).value = glcpPotentialConstraint A B C i j)
    (hx : ∀ j, (x j).value = glcpPotentialCoordinates p j)
    (hν : ν.value = (Fintype.card n : ℝ) + ρ) :
    let F := glcpPotentialScaledConstraint A B C p
    let u := glcpPotentialScaledGradient p ρ
    let E := glcpEncodedProjectionExponent a x ν
    ∃ (v : m → BinaryRational) (g : n ⊕ n ⊕ d → BinaryRational),
      (glcpListedEncodedProjection rows a x ν).1 = some (v, g) ∧
      (F * Fᵀ) *ᵥ (fun i ↦ (v i).value) = F *ᵥ u ∧
      ∀ j, (g j).value = glcpPotentialProjectedGradient A B C p ρ j ∧
        (g j).bitSize ≤ 2 * (2 * E + 3) + 3 := by
  let F := glcpPotentialScaledConstraint A B C p
  let u := glcpPotentialScaledGradient p ρ
  let Fq := glcpListedScaledMatrix a x
  let uq := glcpListedScaledGradient x ν
  let f := Rat.castHom ℝ
  have hF : Fq.map f = F := by
    ext i j
    change ((listedEncodedRat (a (i, j)) * listedEncodedRat (x j) : ℚ) : ℝ) =
      (glcpPotentialConstraint A B C * diagonal (glcpPotentialCoordinates p)) i j
    rw [Rat.cast_mul, listedEncodedRat_cast, listedEncodedRat_cast, ha, hx, mul_diagonal]
  have hObj : ((∑ j, listedEncodedRat (x (Sum.inl j)) *
      listedEncodedRat (x (Sum.inr (Sum.inl j))) : ℚ) : ℝ) = glcpObjective p := by
    simp only [Rat.cast_sum, Rat.cast_mul, listedEncodedRat_cast, hx]
    rfl
  have hu : (fun j ↦ (uq j : ℝ)) = u := by
    funext j
    rcases j with j | (j | j)
    · simp only [uq, u, glcpListedScaledGradient, Sum.elim_inl, Rat.cast_sub, Rat.cast_mul,
        Rat.cast_one, Rat.cast_div, hObj, listedEncodedRat_cast, hν, hx]
      rfl
    · simp only [uq, u, glcpListedScaledGradient, Sum.elim_inl, Sum.elim_inr, Rat.cast_sub,
        Rat.cast_mul, Rat.cast_one, Rat.cast_div, hObj, listedEncodedRat_cast, hν, hx]
      change _ = (((Fintype.card n : ℝ) + ρ) / glcpObjective p) * (p.2.1 j * p.1 j) - 1
      rw [mul_comm (p.2.1 j)]
      rfl
    · change ((-1 : ℚ) : ℝ) = (((Fintype.card n : ℝ) + ρ) / glcpObjective p) *
        (p.2.2 j * 0) - 1
      simp
  obtain ⟨v, g, hret, him, _⟩ := listedRationalKernelProjector_correct Fq uq rows hrows
  have hout : (glcpListedEncodedProjection rows a x ν).1 =
      some (listedRatEncoding ∘ v, listedRatEncoding ∘ g) := by
    change (listedRationalKernelProjector Fq uq rows).1.map _ = _
    rw [hret]
    rfl
  refine ⟨listedRatEncoding ∘ v, listedRatEncoding ∘ g, hout, ?_, ?_⟩
  · have hm : (Fq * Fqᵀ).map f = F * Fᵀ := by
      rw [Matrix.map_mul, ← hF]
      rfl
    have hl := (funext (f.map_mulVec (Fq * Fqᵀ) v)).symm
    have hu' : f ∘ uq = u := hu
    rw [him, funext (f.map_mulVec Fq uq), hm, hF, hu'] at hl
    change (F * Fᵀ) *ᵥ (fun i ↦ (v i : ℝ)) = F *ᵥ u at hl
    simp only [listedRatEncoding_value, Function.comp_apply]
    exact hl
  · have hgrad := glcpDenseEncodedGradient_correct A B C p ρ hΔ a x ν ha hx hν
    rw [← glcpListedEncodedGradient_eq rows hrows] at hgrad
    simpa only [glcpListedEncodedGradient, hout, Option.map_some, Option.getD_some] using hgrad

/-- The listed encoded projection has a cubic arithmetic bound, including
its rational input scaling. -/
theorem glcpListedEncodedProjection_operations_le (rows : List m)
    (hrows : Fintype.card m ≤ rows.length)
    (a : m × (n ⊕ n ⊕ d) → BinaryRational) (x : n ⊕ n ⊕ d → BinaryRational) (ν : BinaryRational)
    (hD : 1 ≤ max rows.length (Fintype.card (n ⊕ n ⊕ d))) :
    (glcpListedEncodedProjection rows a x ν).2 ≤
      47 * (max rows.length (Fintype.card (n ⊕ n ⊕ d))) ^ 3 := by
  let D := max rows.length (Fintype.card (n ⊕ n ⊕ d))
  have h := listedRationalKernelProjector_operations_le (glcpListedScaledMatrix a x)
    (glcpListedScaledGradient x ν) rows hrows hD
  change 1 ≤ D at hD
  have hD₂ : D ≤ D ^ 2 := by nlinarith only [Nat.mul_le_mul_left D hD]
  have hD₃ : D ^ 2 ≤ D ^ 3 := by nlinarith only [Nat.mul_le_mul_left (D ^ 2) hD]
  have hD₁ : 1 ≤ D ^ 3 := hD.trans (hD₂.trans hD₃)
  change _ ≤ 31 * D ^ 3 at h
  change (listedRationalKernelProjector (glcpListedScaledMatrix a x)
    (glcpListedScaledGradient x ν) rows).2 + (D ^ 2 + 10 * D + 5) ≤ 47 * D ^ 3
  linarith only [h, hD₂, hD₃, hD₁]

end Ye
