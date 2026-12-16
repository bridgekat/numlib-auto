/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter09.Section03.IntegerAffineChart

/-!
# Ye, Section 9.3.3: Integral kernel directions and shared-denominator support deletion

A nontrivial real kernel of an integer matrix contains a nonzero integer direction whose
binary width is bounded by the input. Moving along such a direction with a shared denominator
deletes one coordinate of the support of a feasible point. This is the purification step used
for the exact Phase I procedure of §9.3.3 of [ye1997interior].
-/

open Matrix

namespace Ye

variable {m n : Type*} [Fintype m] [Fintype n]

/-- A nontrivial real kernel of an integer matrix has a nonzero integer
kernel direction with width bounded by the input alone. -/
theorem exists_integerKernelDirection (A : Matrix m n ℤ) (W : ℕ)
    (hW : (∑ i, ∑ j, sparseIntegerWidth (A i j)) ≤ W)
    (hker : ∃ x : n → ℝ, x ≠ 0 ∧ A.map (Int.castRingHom ℝ) *ᵥ x = 0) :
    ∃ d : n → ℤ, d ≠ 0 ∧ A *ᵥ d = 0 ∧
      ∀ j, |(d j : ℝ)| ≤ 2 ^ (4 * W + Fintype.card m + 2) := by
  classical
  obtain ⟨x, hx, hAx⟩ := hker
  have hb : (fun i : m ↦ ((0 : m → ℤ) i : ℝ)) = 0 := funext fun _ ↦ Int.cast_zero
  obtain ⟨C, _, _, hC⟩ := exists_integerAffineChart A (0 : m → ℤ) W hW
    (by intro i; simp) ⟨0, by rw [mulVec_zero, hb]⟩
  have hzero := C.represent 0 (by rw [mulVec_zero, hb])
  simp only [mulVec_zero, smul_zero, add_zero] at hzero
  have hx' := C.represent x (hb.symm ▸ hAx)
  rw [hzero, zero_add] at hx'
  have hnonzero : C.directions ≠ 0 := by
    intro h
    have hmap : (0 : Matrix n n ℤ).map (Int.castRingHom ℝ) = 0 := by
      ext i j
      simp
    rw [h, hmap, zero_mulVec, smul_zero] at hx'
    exact hx hx'.symm
  obtain ⟨j, k, hjk⟩ : ∃ j k, C.directions j k ≠ 0 := by
    by_contra! h
    exact hnonzero (by ext j k; exact h j k)
  let d : n → ℤ := fun i ↦ C.directions i k
  have hd : d ≠ 0 := by
    intro h
    exact hjk (congrFun h j)
  refine ⟨d, hd, ?_, fun i ↦ hC i k⟩
  funext i
  have hi := congrFun (congrFun C.directions_eq i) k
  apply Int.cast_injective (α := ℝ)
  simpa only [d, Matrix.mul_apply, Matrix.mulVec_apply, dotProduct, Matrix.map_apply,
    Int.coe_castRingHom, Matrix.row_apply, Int.cast_sum, Int.cast_mul, Matrix.zero_apply,
    Pi.zero_apply, Int.cast_zero] using hi

omit [Fintype m] [Fintype n] in
/-- The common-denominator numerator update for a step that deletes coordinate `j`. -/
def integerPurificationNumerators (a d : n → ℤ) (j : n) : n → ℤ :=
  fun i ↦ a i * d j - a j * d i

omit [Fintype m] [Fintype n] in
/-- The ratio-test inequalities ensure that the update has nonnegative
numerators, sets the leaving coordinate to zero, and preserves earlier zeros. -/
theorem integerPurificationNumerators_support (a d : n → ℤ) (j : n)
    (ha : 0 ≤ a) (hd : ∀ i, a i = 0 → d i = 0) (hj : 0 < d j)
    (hmin : ∀ i, 0 < d i → a j * d i ≤ a i * d j) :
    0 ≤ integerPurificationNumerators a d j ∧
    integerPurificationNumerators a d j j = 0 ∧
    ∀ i, a i = 0 → integerPurificationNumerators a d j i = 0 := by
  refine ⟨fun i ↦ ?_, sub_self _, fun i hi ↦ by simp [integerPurificationNumerators, hi, hd i hi]⟩
  apply sub_nonneg.mpr
  by_cases hi : 0 < d i
  · exact hmin i hi
  · exact (mul_nonpos_of_nonneg_of_nonpos (ha j) (le_of_not_gt hi)).trans
      (mul_nonneg (ha i) hj.le)

omit [Fintype m] [Fintype n] in
/-- With a shared positive denominator, the numerator and denominator
width exponents increase by at most the kernel width plus one. -/
theorem integerPurificationNumerators_width (a d : n → ℤ) (j : n) (D E L : ℕ)
    (hD : (D : ℝ) ≤ 2 ^ E) (ha : ∀ i, |(a i : ℝ)| ≤ 2 ^ E)
    (hd : ∀ i, |(d i : ℝ)| ≤ 2 ^ L) :
    (D * (d j).natAbs : ℕ) ≤ (2 : ℕ) ^ (E + L + 1) ∧
    ∀ i, |(integerPurificationNumerators a d j i : ℝ)| ≤ 2 ^ (E + L + 1) := by
  have hpow : (2 : ℝ) ^ E * 2 ^ L = 2 ^ (E + L) := (pow_add ..).symm
  have hmul (i k : n) : |(a i : ℝ) * d k| ≤ 2 ^ (E + L) := by
    rw [abs_mul, ← hpow]
    exact mul_le_mul (ha i) (hd k) (abs_nonneg _) (by positivity)
  constructor
  · have hj : ((d j).natAbs : ℝ) ≤ 2 ^ L := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
      exact hd j
    have h := mul_le_mul hD hj (Nat.cast_nonneg _) (by positivity : 0 ≤ (2 : ℝ) ^ E)
    rw [hpow] at h
    have h' := h.trans (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.le_succ _))
    exact_mod_cast h'
  · intro i
    push_cast [integerPurificationNumerators]
    refine (abs_sub _ _).trans ?_
    rw [pow_succ]
    linarith only [hmul i j, hmul j i]

omit [Fintype m] in
/-- The numerator update preserves the affine equations after multiplying
the common denominator by the leaving direction entry. -/
theorem integerPurificationNumerators_mulVec (A : Matrix m n ℤ) (a d : n → ℤ)
    (j : n) (hd : A *ᵥ d = 0) :
    A *ᵥ integerPurificationNumerators a d j = d j • (A *ᵥ a) := by
  have hformula : integerPurificationNumerators a d j = d j • a - a j • d := by
    ext i
    simp only [integerPurificationNumerators, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [mul_comm (a i) (d j)]
  rw [hformula, mulVec_sub, mulVec_smul, mulVec_smul, hd, smul_zero, sub_zero]

omit [Fintype m] [Fintype n] in
/-- Find the first minimum ratio among the positive direction entries using
only signed integer comparisons and products. -/
def integerPurificationPivot (a d : n → ℤ) : List n → Option n
  | [] => none
  | i :: rest =>
    let tail := integerPurificationPivot a d rest
    if 0 < d i then
      match tail with
      | none => some i
      | some j => if a i * d j ≤ a j * d i then some i else some j
    else tail

omit [Fintype m] [Fintype n] in
/-- If the integral ratio scan fails, every scanned direction entry is nonpositive. -/
theorem integerPurificationPivot_none (a d : n → ℤ) (xs : List n)
    (h : integerPurificationPivot a d xs = none) : ∀ i ∈ xs, d i ≤ 0 := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    by_cases hi : 0 < d i
    · rw [integerPurificationPivot, ite_eq_left hi] at h
      cases ht : integerPurificationPivot a d xs with
      | none => simp [ht] at h
      | some j =>
        by_cases hc : a i * d j ≤ a j * d i <;> simp [ht, hc] at h
    · rw [integerPurificationPivot, ite_eq_right hi] at h
      intro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · exact le_of_not_gt hi
      · exact ih h _ hj

omit [Fintype m] [Fintype n] in
/-- A selected leaving coordinate has positive direction and satisfies
all minimum-ratio inequalities exactly. -/
theorem integerPurificationPivot_some (a d : n → ℤ) (xs : List n) {j : n}
    (h : integerPurificationPivot a d xs = some j) :
    j ∈ xs ∧ 0 < d j ∧ ∀ i ∈ xs, 0 < d i → a j * d i ≤ a i * d j := by
  have hrat {i k : n} (hi : 0 < d i) (hk : 0 < d k) :
      (a i * d k ≤ a k * d i) ↔ (a i : ℚ) / (d i : ℚ) ≤ (a k : ℚ) / (d k : ℚ) := by
    have hi' : (0 : ℚ) < d i := by exact_mod_cast hi
    have hk' : (0 : ℚ) < d k := by exact_mod_cast hk
    rw [div_le_div_iff₀ hi' hk']
    exact_mod_cast Iff.rfl
  induction xs generalizing j with
  | nil => simp [integerPurificationPivot] at h
  | cons i xs ih =>
    by_cases hi : 0 < d i
    · rw [integerPurificationPivot, ite_eq_left hi] at h
      cases ht : integerPurificationPivot a d xs with
      | none =>
        simp only [ht, Option.some.injEq] at h
        subst j
        refine ⟨List.mem_cons_self, hi, fun k hk hp ↦ ?_⟩
        rcases List.mem_cons.mp hk with rfl | hk
        · exact le_rfl
        · exact (not_lt_of_ge (integerPurificationPivot_none a d xs ht k hk) hp).elim
      | some p =>
        obtain ⟨hp, hdp, hmin⟩ := ih ht
        by_cases hc : a i * d p ≤ a p * d i
        · simp only [ht, ite_eq_left hc, Option.some.injEq] at h
          subst j
          refine ⟨List.mem_cons_self, hi, fun k hk hdk ↦ ?_⟩
          rcases List.mem_cons.mp hk with rfl | hk
          · exact le_rfl
          · exact (hrat hi hdk).2 (((hrat hi hdp).1 hc).trans ((hrat hdp hdk).1 (hmin k hk hdk)))
        · simp only [ht, ite_eq_right hc, Option.some.injEq] at h
          subst j
          refine ⟨List.mem_cons_of_mem _ hp, hdp, fun k hk hdk ↦ ?_⟩
          rcases List.mem_cons.mp hk with rfl | hk
          · exact (le_of_not_ge hc)
          · exact hmin k hk hdk
    · rw [integerPurificationPivot, ite_eq_right hi] at h
      obtain ⟨hj, hdj, hmin⟩ := ih h
      refine ⟨List.mem_cons_of_mem _ hj, hdj, fun k hk hp ↦ ?_⟩
      rcases List.mem_cons.mp hk with rfl | hk
      · exact (hi hp).elim
      · exact hmin k hk hp

omit [Fintype m] [Fintype n] in
/-- Execute one deletion using the listed integer ratio test. -/
def integerPurificationStep (D : ℕ) (a d : n → ℤ) (xs : List n) : Option (ℕ × (n → ℤ)) :=
  (integerPurificationPivot a d xs).map fun j ↦
    (D * (d j).natAbs, integerPurificationNumerators a d j)

omit [Fintype m] in
/-- The integral support step preserves feasibility and objective exactly,
deletes a nonzero entry, and adds at most the direction exponent plus one
to the common-denominator representation. -/
theorem integerPurificationStep_spec (A : Matrix m n ℤ) (b : m → ℤ) (c : n → ℤ)
    (D : ℕ) (a d : n → ℤ) (xs : List n) (hxs : ∀ i : n, i ∈ xs)
    (hD : 0 < D) (ha : 0 ≤ a) (hA : A *ᵥ a = (D : ℤ) • b)
    (hker : A *ᵥ d = 0) (hcost : c ⬝ᵥ d = 0)
    (hsupp : ∀ i, a i = 0 → d i = 0) (hpos : ∃ i, 0 < d i)
    (E L : ℕ) (hDE : (D : ℝ) ≤ 2 ^ E) (haE : ∀ i, |(a i : ℝ)| ≤ 2 ^ E)
    (hdL : ∀ i, |(d i : ℝ)| ≤ 2 ^ L) :
    ∃ D' a', integerPurificationStep D a d xs = some (D', a') ∧
      0 < D' ∧ 0 ≤ a' ∧ A *ᵥ a' = (D' : ℤ) • b ∧
      (D : ℤ) * (c ⬝ᵥ a') = (D' : ℤ) * (c ⬝ᵥ a) ∧
      (∀ i, a i = 0 → a' i = 0) ∧ (∃ j, a j ≠ 0 ∧ a' j = 0) ∧
      D' ≤ (2 : ℕ) ^ (E + L + 1) ∧ ∀ i, |(a' i : ℝ)| ≤ 2 ^ (E + L + 1) := by
  cases hp : integerPurificationPivot a d xs with
  | none =>
    obtain ⟨i, hi⟩ := hpos
    exact (not_lt_of_ge (integerPurificationPivot_none a d xs hp i (hxs i)) hi).elim
  | some j =>
    obtain ⟨_, hdj, hmin⟩ := integerPurificationPivot_some a d xs hp
    obtain ⟨ha', hj, hs⟩ := integerPurificationNumerators_support a d j ha hsupp hdj
      (fun i ↦ hmin i (hxs i))
    let D' := D * (d j).natAbs
    let a' := integerPurificationNumerators a d j
    have hcast : (D' : ℤ) = d j * (D : ℤ) := by
      rw [Nat.cast_mul, Int.natCast_natAbs, abs_of_pos hdj, mul_comm]
    have hDj : 0 < D' := Nat.mul_pos hD (Int.natAbs_pos.mpr hdj.ne')
    refine ⟨D', a', by simp [integerPurificationStep, hp, D', a'], hDj, ha', ?_, ?_,
      hs, ⟨j, fun h ↦ hdj.ne' (hsupp j h), hj⟩,
      integerPurificationNumerators_width a d j D E L hDE haE hdL⟩
    · rw [hcast, ← smul_smul, ← hA]
      exact integerPurificationNumerators_mulVec A a d j hker
    · have hformula : a' = d j • a - a j • d := by
        ext i
        simp only [a', integerPurificationNumerators, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        rw [mul_comm (a i) (d j)]
      rw [hformula, dotProduct_sub, dotProduct_smul, dotProduct_smul, hcost, smul_zero, sub_zero,
        smul_eq_mul, hcast]
      ring

end Ye
