/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter02.Section02

/-!
# Elman, Silvester and Wathen, Chapter 2: Row-sum-preserving incomplete Cholesky

Section 2.2.1 and Computational Exercise 2.4 of [elman2014finite] preserve the row sums of the input
stiffness matrix. The modified pivot compensates for Gram entries at dropped positions. This
realization processes columns, keeps the original off-diagonal pattern, and reports the first failed
positive-pivot test.
-/

namespace ElmanSilvesterWathen.Chapter02

open Matrix

variable {n : ℕ}
local notation "Mat" => Matrix (Fin n) (Fin n) ℝ

/-- The pivot radicand for column $j$ of modified IC(0), given the matrix
of the earlier columns. The discarded Gram fill in row $j$ is charged
to the diagonal so that the completed Gram matrix preserves the row sum. -/
noncomputable def modifiedIC0Radicand (A B : Mat) (j : Fin n) : ℝ := by
  classical
  exact A j j - (B * Bᵀ) j j -
    ∑ k : Fin n with (j, k) ∈ A.zeroPattern, (B * Bᵀ) j k

private noncomputable def modifiedIC0Column (A B : Mat) (j : Fin n) (p : ℝ) (i : Fin n) : ℝ :=
  if i = j then p
  else if j < i ∧ A i j ≠ 0 then (A i j - (B * Bᵀ) i j) / p else 0

private noncomputable def modifiedIC0Step (A B : Mat) (j : Fin n) :
    Except (IC0Breakdown n ℝ) Mat :=
  let d := modifiedIC0Radicand A B j
  if 0 < d then .ok (B + vecMulVec (modifiedIC0Column A B j (Real.sqrt d)) (Pi.single j 1))
  else .error ⟨j, d⟩

/-- Process the first $k$ columns of modified IC(0), stopping at the matrix
dimension or at the first nonpositive pivot. Unprocessed columns are zero. -/
noncomputable def modifiedIC0FactorPrefix (A : Mat) : ℕ → Except (IC0Breakdown n ℝ) Mat
  | 0 => .ok 0
  | k + 1 => do
    let B ← modifiedIC0FactorPrefix A k
    if hk : k < n then modifiedIC0Step A B ⟨k, hk⟩
    else pure B

/-- The row-sum-preserving modified IC(0) recurrence in §2.2.1 of
[elman2014finite]. Columns are processed in order and a nonpositive
modified pivot returns a breakdown report. -/
noncomputable def modifiedIC0Factor (A : Mat) : Except (IC0Breakdown n ℝ) Mat :=
  modifiedIC0FactorPrefix A n

private theorem gram_add_unfilledColumn (B : Mat) (j : Fin n) (g : Fin n → ℝ)
    (hB : ∀ i, B i j = 0) :
    let F := B + vecMulVec g (Pi.single j 1)
    F * Fᵀ = B * Bᵀ + vecMulVec g g := by
  let e : Fin n → ℝ := Pi.single j 1
  have hz : B *ᵥ e = 0 := by
    ext i
    rw [Matrix.mulVec, dotProduct_single_one, hB, Pi.zero_apply]
  have hzt : e ᵥ* Bᵀ = 0 := by rw [vecMul_transpose, hz]
  have he : e ⬝ᵥ e = 1 := by rw [show e = Pi.single j 1 from rfl, dotProduct_single_one]; simp
  change (B + vecMulVec g e) * (B + vecMulVec g e)ᵀ = _
  rw [transpose_add, transpose_vecMulVec, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul,
    mul_vecMulVec B e g, vecMulVec_mul g e Bᵀ, vecMulVec_mul_vecMulVec g e e g, hz, hzt, he]
  simp

open Classical in
private structure ModifiedIC0Prefix (A B : Mat) (k : ℕ) : Prop where
  unfilled : ∀ i j : Fin n, k ≤ j.val → B i j = 0
  lower : ∀ i j : Fin n, i < j → B i j = 0
  pattern : ∀ i j : Fin n, (i, j) ∈ A.zeroPattern → B i j = 0
  diag_pos : ∀ j : Fin n, j.val < k → 0 < B j j
  agree : ∀ i j : Fin n, j.val < k → j < i → (i, j) ∉ A.zeroPattern →
    (B * Bᵀ) i j = A i j
  balance : ∀ j : Fin n, j.val < k →
    (B * Bᵀ) j j + (∑ i : Fin n with (j, i) ∈ A.zeroPattern, (B * Bᵀ) j i) = A j j

private theorem modifiedIC0_step_spec {A B F : Mat} (hA : A.IsSymm) (j : Fin n)
    (hB : ModifiedIC0Prefix A B j.val) (hF : modifiedIC0Step A B j = .ok F) :
    ModifiedIC0Prefix A F (j.val + 1) := by
  classical
  let d := modifiedIC0Radicand A B j
  let g := modifiedIC0Column A B j (Real.sqrt d)
  let C := B + vecMulVec g (Pi.single j 1)
  change (if 0 < d then Except.ok C else Except.error (⟨j, d⟩ : IC0Breakdown n ℝ)) = .ok F at hF
  by_cases hd : 0 < d
  · rw [ite_eq_left hd] at hF
    obtain rfl := Except.ok.inj hF.symm
    have hj : g j = Real.sqrt d := by simp [g, modifiedIC0Column]
    have hlt {i : Fin n} (hi : i < j) : g i = 0 := by
      simp [g, modifiedIC0Column, hi.ne, not_lt_of_ge hi.le]
    have hdrop {i : Fin n} (hi : (i, j) ∈ A.zeroPattern) : g i = 0 := by
      change A i j = 0 ∧ i ≠ j at hi
      simp [g, modifiedIC0Column, hi.1, hi.2]
    have hdropRow {i : Fin n} (hi : (j, i) ∈ A.zeroPattern) : g i = 0 := by
      apply hdrop
      exact ⟨(hA.apply j i).trans hi.1, hi.2.symm⟩
    have hentry (i k : Fin n) : C i k = if k = j then g i else B i k := by
      by_cases hk : k = j
      · subst k
        simp [C, vecMulVec_apply, hB.unfilled i j le_rfl]
      · simp [C, vecMulVec_apply, hk]
    have hGram (i k : Fin n) : (C * Cᵀ) i k = (B * Bᵀ) i k + g i * g k := by
      rw [show C * Cᵀ = B * Bᵀ + vecMulVec g g from
        gram_add_unfilledColumn B j g (fun a => hB.unfilled a j le_rfl)]
      rfl
    have hprev {i : Fin n} (hi : i.val < j.val + 1) (hne : i ≠ j) : i < j := by
      have hv : i.val ≠ j.val := fun he => hne (Fin.ext he)
      exact show i.val < j.val by omega
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i k hk
      rw [hentry, ite_eq_right (fun he => by subst k; omega)]
      exact hB.unfilled i k (by omega)
    · intro i k hik
      by_cases he : k = j
      · subst k
        rw [hentry, ite_eq_left rfl]
        exact hlt hik
      · rw [hentry, ite_eq_right he]
        exact hB.lower i k hik
    · intro i k hk
      by_cases he : k = j
      · subst k
        rw [hentry, ite_eq_left rfl]
        exact hdrop hk
      · rw [hentry, ite_eq_right he]
        exact hB.pattern i k hk
    · intro i hi
      by_cases he : i = j
      · subst i
        rw [hentry, ite_eq_left rfl, hj]
        exact Real.sqrt_pos.mpr hd
      · rw [hentry, ite_eq_right he]
        exact hB.diag_pos i (hprev hi he)
    · intro i k hk hki hp
      by_cases he : k = j
      · subst k
        have hne : A i j ≠ 0 := fun h => hp ⟨h, ne_of_gt hki⟩
        have hg : g i = (A i j - (B * Bᵀ) i j) / Real.sqrt d := by
          simp [g, modifiedIC0Column, hki, hne, ne_of_gt hki]
        rw [hGram, hj, hg, div_mul_cancel₀ _ (Real.sqrt_pos.mpr hd).ne']
        ring
      · rw [hGram, hlt (hprev hk he), mul_zero, add_zero]
        exact hB.agree i k (hprev hk he) hki hp
    · intro i hi
      by_cases he : i = j
      · subst i
        have hs : (∑ k : Fin n with (j, k) ∈ A.zeroPattern, (C * Cᵀ) j k) =
            ∑ k : Fin n with (j, k) ∈ A.zeroPattern, (B * Bᵀ) j k := by
          refine Finset.sum_congr rfl fun k hk => ?_
          rw [hGram, hdropRow (Finset.mem_filter.mp hk).2, mul_zero, add_zero]
        rw [hGram, hj, Real.mul_self_sqrt hd.le, hs]
        simp only [d, modifiedIC0Radicand]
        ring
      · simp only [hGram, hlt (hprev hi he), zero_mul, add_zero]
        exact hB.balance i (hprev hi he)
  · rw [ite_eq_right hd] at hF
    contradiction

private theorem modifiedIC0FactorPrefix_spec {A : Mat} (hA : A.IsSymm) (k : ℕ) {B : Mat}
    (hk : k ≤ n) (hB : modifiedIC0FactorPrefix A k = .ok B) : ModifiedIC0Prefix A B k := by
  induction k generalizing B with
  | zero =>
    obtain rfl := Except.ok.inj hB.symm
    exact ⟨fun i j _ => Matrix.zero_apply i j, fun i j _ => Matrix.zero_apply i j,
      fun i j _ => Matrix.zero_apply i j, fun _ h => (Nat.not_lt_zero _ h).elim,
      fun _ _ h => (Nat.not_lt_zero _ h).elim, fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ k ih =>
    have hkn := Nat.lt_of_succ_le hk
    cases hP : modifiedIC0FactorPrefix A k with
    | error e =>
      rw [modifiedIC0FactorPrefix, hP] at hB
      change Except.error e = Except.ok B at hB
      contradiction
    | ok P =>
      have hstep : modifiedIC0Step A P ⟨k, hkn⟩ = .ok B := by
        rw [modifiedIC0FactorPrefix, hP] at hB
        change (if h : k < n then modifiedIC0Step A P ⟨k, h⟩ else .ok P) = .ok B at hB
        rwa [dite_eq_left hkn] at hB
      exact modifiedIC0_step_spec hA ⟨k, hkn⟩ (ih hkn.le hP) hstep

/-- The modified recurrence preserves row sums and retained off-diagonals
on every successful symmetric run. Every returned diagonal factor is positive. -/
theorem modifiedIncompleteCholesky_recurrence {A G : Mat} (hA : A.IsSymm)
    (hG : modifiedIC0Factor A = .ok G) :
    modifiedIncompleteCholesky A G ∧ (∀ i, 0 < G i i) := by
  classical
  have h := modifiedIC0FactorPrefix_spec hA n le_rfl hG
  have hsym : (G * Gᵀ).IsSymm := by rw [Matrix.IsSymm, transpose_mul, transpose_transpose]
  have hkeep (i j : Fin n) (hne : i ≠ j) (ha : (i, j) ∉ A.zeroPattern) :
      (G * Gᵀ) i j = A i j := by
    rcases lt_or_gt_of_ne hne with hij | hji
    · have ha' : (j, i) ∉ A.zeroPattern := fun h => ha ⟨(hA.apply j i).trans h.1, h.2.symm⟩
      exact (hsym.apply j i).trans ((h.agree j i i.isLt hij ha').trans (hA.apply i j))
    · exact h.agree i j j.isLt hji ha
  refine ⟨⟨?_, h.pattern, hkeep, ?_⟩, fun i => h.diag_pos i i.isLt⟩
  · intro i j hij
    exact h.lower i j hij
  · ext i
    change (∑ j : Fin n, (G * Gᵀ) i j * 1) = ∑ j : Fin n, A i j * 1
    simp only [mul_one]
    apply sub_eq_zero.mp
    rw [← Finset.sum_sub_distrib]
    have he (j : Fin n) : (G * Gᵀ) i j - A i j =
        (if j = i then (G * Gᵀ) i i - A i i else 0) +
          (if (i, j) ∈ A.zeroPattern then (G * Gᵀ) i j else 0) := by
      by_cases hji : j = i
      · subst j
        simp
      · by_cases hd : (i, j) ∈ A.zeroPattern
        · rw [ite_eq_right hji, ite_eq_left hd, hd.1, sub_zero, zero_add]
        · rw [ite_eq_right hji, ite_eq_right hd, add_zero, hkeep i j (Ne.symm hji) hd, sub_self]
    rw [Finset.sum_congr rfl (fun j _ => he j)]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq',
      ← (Finset.sum_filter (s := Finset.univ) (p := fun j : Fin n => (i, j) ∈ A.zeroPattern)
        (f := fun j => (G * Gᵀ) i j))]
    simp only [Finset.mem_univ, ite_true]
    linarith only [h.balance i i.isLt]

/-- The Gram matrix of a successful modified factor is an SPD preconditioner. -/
theorem modifiedIC0_preconditioner_posDef {A G : Mat} (hA : A.IsSymm)
    (hG : modifiedIC0Factor A = .ok G) : (ic0PreconditionerMatrix G).PosDef := by
  obtain ⟨h, hdiag⟩ := modifiedIncompleteCholesky_recurrence hA hG
  have hu : IsUnit G := h.1.isUnit_iff.mpr fun j => (hdiag j).ne'
  have ht := (Matrix.isUnit_transpose G).mpr hu
  simpa only [ic0PreconditionerMatrix, conjTranspose_eq_transpose_of_trivial, transpose_transpose]
    using Matrix.PosDef.conjTranspose_mul_self Gᵀ (Matrix.mulVec_injective_iff_isUnit.mpr ht)

private theorem modifiedIC0FactorPrefix_error {A : Mat} (k : ℕ) (hk : k ≤ n)
    {e : IC0Breakdown n ℝ} (h : modifiedIC0FactorPrefix A k = .error e) :
    e.row.val < k ∧ ∃ B : Mat, modifiedIC0FactorPrefix A e.row.val = .ok B ∧
      e.radicand = modifiedIC0Radicand A B e.row ∧ e.radicand ≤ 0 := by
  induction k generalizing e with
  | zero => cases h
  | succ k ih =>
    have hkn := Nat.lt_of_succ_le hk
    cases hB : modifiedIC0FactorPrefix A k with
    | error e₀ =>
      rw [modifiedIC0FactorPrefix, hB] at h
      change Except.error e₀ = Except.error e at h
      obtain rfl := Except.error.inj h.symm
      obtain ⟨he, hprior⟩ := ih hkn.le hB
      exact ⟨he.trans (Nat.lt_succ_self k), hprior⟩
    | ok B =>
      rw [modifiedIC0FactorPrefix, hB] at h
      change (if ht : k < n then modifiedIC0Step A B ⟨k, ht⟩ else .ok B) = .error e at h
      rw [dite_eq_left hkn] at h
      let j : Fin n := ⟨k, hkn⟩
      let d := modifiedIC0Radicand A B j
      change (if 0 < d then Except.ok
        (B + vecMulVec (modifiedIC0Column A B j (Real.sqrt d)) (Pi.single j 1))
        else Except.error (⟨j, d⟩ : IC0Breakdown n ℝ)) = Except.error e at h
      by_cases hd : 0 < d
      · rw [ite_eq_left hd] at h
        contradiction
      · rw [ite_eq_right hd] at h
        have he := Except.error.inj h
        subst e
        exact ⟨Nat.lt_succ_self k, B, hB, rfl, le_of_not_gt hd⟩

/-- A breakdown identifies a nonpositive modified radicand and the preceding
successfully computed columns. -/
theorem modifiedIC0Factor_breakdown {A : Mat} {e : IC0Breakdown n ℝ}
    (h : modifiedIC0Factor A = .error e) :
    ∃ B : Mat, modifiedIC0FactorPrefix A e.row.val = .ok B ∧
      e.radicand = modifiedIC0Radicand A B e.row ∧ e.radicand ≤ 0 :=
  (modifiedIC0FactorPrefix_error n le_rfl h).2

noncomputable section

private def modifiedIC0Truncate (G : Mat) (k : ℕ) : Mat :=
  Matrix.of fun i j => if j.val < k then G i j else 0

private theorem modifiedIC0Truncate_gram {G : Mat} (hG : G.IsLowerTriangular) (i j : Fin n) :
    (G * Gᵀ) i j =
      (modifiedIC0Truncate G j.val * (modifiedIC0Truncate G j.val)ᵀ) i j + G i j * G j j := by
  classical
  simp only [Matrix.mul_apply, transpose_apply]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin n => k < j)]
  have hpre :
      (∑ k ∈ Finset.univ.filter (fun k : Fin n => k < j), G i k * G j k) =
        ∑ k, modifiedIC0Truncate G j.val i k * modifiedIC0Truncate G j.val j k := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : k < j
    · have hv : k.val < j.val := hk
      simp only [modifiedIC0Truncate, Matrix.of_apply, hk, hv, ite_true]
    · have hv : ¬k.val < j.val := hk
      simp only [modifiedIC0Truncate, Matrix.of_apply, hk, hv, ite_false, mul_zero]
  have htail :
      (∑ k ∈ Finset.univ.filter (fun k : Fin n => ¬k < j), G i k * G j k) =
        G i j * G j j := by
    rw [Finset.sum_eq_single j]
    · intro k hk hkj
      have hle : j ≤ k := le_of_not_gt (Finset.mem_filter.mp hk).2
      have hlt : j < k := lt_of_le_of_ne hle hkj.symm
      have hz : G j k = 0 := hG hlt
      rw [hz, mul_zero]
    · simp
  rw [hpre, htail]

open Classical in
private theorem modifiedIC0_signed_balance {A G : Mat} (hG : modifiedIncompleteCholesky A G)
    (i : Fin n) : (G * Gᵀ) i i + (∑ j : Fin n with (i, j) ∈ A.zeroPattern, (G * Gᵀ) i j) =
      A i i := by
  classical
  have hr := congrFun hG.2.2.2 i
  change (∑ j, (G * Gᵀ) i j * 1) = ∑ j, A i j * 1 at hr
  simp only [mul_one] at hr
  have hd (j : Fin n) : (G * Gᵀ) i j - A i j =
      (if j = i then (G * Gᵀ) i i - A i i else 0) +
        (if (i, j) ∈ A.zeroPattern then (G * Gᵀ) i j else 0) := by
    by_cases hj : j = i
    · subst j
      simp
    · by_cases hz : (i, j) ∈ A.zeroPattern
      · simp [hj, hz, hz.1]
      · have he : (G * Gᵀ) i j = A i j := hG.2.2.1 i j (Ne.symm hj) hz
        simp [hj, hz, he]
  have he : (∑ j, ((G * Gᵀ) i j - A i j)) = 0 := by
    rw [Finset.sum_sub_distrib, hr, sub_self]
  rw [Finset.sum_congr rfl (fun j _ => hd j)] at he
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq', ← Finset.sum_filter] at he
  simp only [Finset.mem_univ, ite_true] at he
  linarith

private theorem modifiedIC0Step_truncate {A G : Mat} (hA : A.IsSymm)
    (hG : modifiedIncompleteCholesky A G) (hdiag : ∀ i, 0 < G i i) (j : Fin n) :
    modifiedIC0Step A (modifiedIC0Truncate G j.val) j =
      .ok (modifiedIC0Truncate G (j.val + 1)) := by
  classical
  let B := modifiedIC0Truncate G j.val
  have hGG : (G * Gᵀ).IsSymm := by rw [Matrix.IsSymm, transpose_mul, transpose_transpose]
  have hBB : (B * Bᵀ).IsSymm := by rw [Matrix.IsSymm, transpose_mul, transpose_transpose]
  have hdrop (i : Fin n) (hi : (j, i) ∈ A.zeroPattern) :
      (G * Gᵀ) j i = (B * Bᵀ) j i := by
    have hz : G i j = 0 := hG.2.1 i j ⟨(hA.apply j i).trans hi.1, hi.2.symm⟩
    rw [hGG.apply i j, hBB.apply i j, modifiedIC0Truncate_gram hG.1 i j, hz,
      zero_mul, add_zero]
  have hsum : (∑ i : Fin n with (j, i) ∈ A.zeroPattern, (G * Gᵀ) j i) =
      ∑ i : Fin n with (j, i) ∈ A.zeroPattern, (B * Bᵀ) j i :=
    Finset.sum_congr rfl fun i hi => hdrop i (Finset.mem_filter.mp hi).2
  have hd : modifiedIC0Radicand A B j = G j j ^ 2 := by
    have he := modifiedIC0_signed_balance hG j
    rw [modifiedIC0Truncate_gram hG.1 j j, hsum] at he
    unfold modifiedIC0Radicand
    linarith
  have hp : 0 < modifiedIC0Radicand A B j := hd.symm ▸ sq_pos_of_pos (hdiag j)
  have hroot : Real.sqrt (modifiedIC0Radicand A B j) = G j j := by
    rw [hd, Real.sqrt_sq (hdiag j).le]
  have hcol : modifiedIC0Column A B j (G j j) = fun i => G i j := by
    funext i
    unfold modifiedIC0Column
    by_cases hij : i = j
    · simp [hij]
    · rcases lt_or_gt_of_ne hij with hi | hi
      · simp [hij, not_lt_of_ge hi.le, hG.1 hi]
      · by_cases hz : A i j = 0
        · simp [hij, hi, hz, hG.2.1 i j ⟨hz, hij⟩]
        · rw [ite_eq_right hij, ite_eq_left ⟨hi, hz⟩]
          have he : (G * Gᵀ) i j = A i j := hG.2.2.1 i j hij (fun h => hz h.1)
          rw [modifiedIC0Truncate_gram hG.1 i j] at he
          apply (div_eq_iff (hdiag j).ne').mpr
          linarith
  rw [modifiedIC0Step, ite_eq_left hp, hroot, hcol]
  congr 1
  ext i k
  by_cases hk : k = j
  · subst k
    simp [modifiedIC0Truncate, vecMulVec_apply]
  · have hne : k.val ≠ j.val := fun he => hk (Fin.ext he)
    have h : k ≤ j ↔ k < j := ⟨fun hle => lt_of_le_of_ne hle hk, LT.lt.le⟩
    simp [modifiedIC0Truncate, vecMulVec_apply, hk, h]

/-- A positive-diagonal factor satisfying the modified IC(0) equations is exactly the
output of the column recurrence for a symmetric input. -/
theorem modifiedIC0Factor_eq_of_spec {A G : Mat} (hA : A.IsSymm)
    (hG : modifiedIncompleteCholesky A G) (hdiag : ∀ i, 0 < G i i) :
    modifiedIC0Factor A = .ok G := by
  have hrun (k : ℕ) (hk : k ≤ n) :
      modifiedIC0FactorPrefix A k = .ok (modifiedIC0Truncate G k) := by
    induction k with
    | zero =>
      change Except.ok 0 = .ok (modifiedIC0Truncate G 0)
      rfl
    | succ k ih =>
      have hk' : k < n := Nat.lt_of_succ_le hk
      rw [modifiedIC0FactorPrefix, ih hk'.le]
      change (if h : k < n then modifiedIC0Step A (modifiedIC0Truncate G k) ⟨k, h⟩
        else .ok (modifiedIC0Truncate G k)) = _
      rw [dite_eq_left hk']
      exact modifiedIC0Step_truncate hA hG hdiag ⟨k, hk'⟩
  have hfull : modifiedIC0Truncate G n = G := by
    ext i j
    simp [modifiedIC0Truncate]
  rw [modifiedIC0Factor, hrun n le_rfl, hfull]

/-- The modified column recurrence and the positive-diagonal row-sum specification agree. -/
theorem modifiedIC0Factor_eq_ok_iff {A G : Mat} (hA : A.IsSymm) :
    modifiedIC0Factor A = .ok G ↔ modifiedIncompleteCholesky A G ∧ ∀ i, 0 < G i i :=
  ⟨modifiedIncompleteCholesky_recurrence hA, fun h => modifiedIC0Factor_eq_of_spec hA h.1 h.2⟩

end

end ElmanSilvesterWathen.Chapter02
