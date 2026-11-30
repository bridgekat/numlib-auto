/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.NumericalAnalysis.FloatingPoint.Program
import NumlibSurface.ElmanSilvesterWathen.Chapter02.Section02

/-!
# Elman, Silvester and Wathen, Chapter 2: Rounded arithmetic for the retained IC(0) entries

A successful row trace records each rounded prefix dot product and subtraction. Retained
off-diagonals then use a rounded division, and a successful diagonal uses a rounded square root of a
positive pivot. The lower-triangular pattern is the one used by Algorithm 2.3. This material
accompanies Chapter 2 of [elman2014finite].
-/

namespace ElmanSilvesterWathen.Chapter02

open FloatingPoint Matrix
open scoped Matrix

noncomputable section

variable {n : ℕ}

local notation "Mat" => Matrix (Fin n) (Fin n) ℝ

/-- Indices before the column currently being computed. -/
abbrev IC0PrefixIndex (j : Fin n) := {k : Fin n // k < j}

/-- The arithmetic decisions of a successful rounded IC(0) row-by-row run.
The model records rounded products, their accumulation, subtraction, and
the final division or square root at every retained entry. -/
structure RoundsIC0 (m : RoundingModel ℝ) (A G : Mat) : Prop where
  upper_zero : ∀ i j, i < j → G i j = 0
  dropped_zero : ∀ i j, j < i → A i j = 0 → G i j = 0
  diagonal : ∀ i, ∃ s r : ℝ,
    RoundsDot m (fun k : IC0PrefixIndex i => G i k.val)
      (fun k : IC0PrefixIndex i => G i k.val) s ∧
    m.Rounds (A i i - s) r ∧ 0 < r ∧ m.Rounds (Real.sqrt r) (G i i)
  lower : ∀ i j, j < i → A i j ≠ 0 → ∃ s r : ℝ,
    RoundsDot m (fun k : IC0PrefixIndex j => G i k.val)
      (fun k : IC0PrefixIndex j => G j k.val) s ∧
    m.Rounds (A i j - s) r ∧ m.Rounds (r / G j j) (G i j)

/-- The count of terms in the dot product defining column j. -/
theorem ic0PrefixIndex_card (j : Fin n) :
    Fintype.card (IC0PrefixIndex j) = j.val := by
  let e : IC0PrefixIndex j ≃ Fin j.val :=
    { toFun := fun k => ⟨k.val.val, k.property⟩
      invFun := fun k => ⟨⟨k.val, k.isLt.trans j.isLt⟩, k.isLt⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact (Fintype.card_congr e).trans (Fintype.card_fin _)

/-- A positive radicand produces a positive stored diagonal in a relative rounding model
with unit roundoff strictly below one. -/
theorem RoundsIC0.diagonal_pos {m : RoundingModel ℝ} {A G : Mat}
    (h : RoundsIC0 m A G) (hu : m.u < 1) (i : Fin n) : 0 < G i i := by
  obtain ⟨s, r, _, _, hr, hroot⟩ := h.diagonal i
  obtain ⟨δ, hδ, hG⟩ := hroot.exists_delta
  have hδ' := (abs_le.mp hδ).1
  rw [hG]
  exact mul_pos (Real.sqrt_pos.2 hr) (by linarith)

/-- The natural ascending order for a prefix of the column indices. -/
private def ic0PrefixOrder (j : Fin n) : List (IC0PrefixIndex j) :=
  (List.finRange j.val).map fun k => ⟨⟨k.val, k.isLt.trans j.isLt⟩, k.isLt⟩

private theorem ic0PrefixOrder_nodup (j : Fin n) : (ic0PrefixOrder j).Nodup := by
  apply (List.nodup_finRange _).map
  intro a b hab
  exact Fin.ext (congrArg (fun k : IC0PrefixIndex j => k.val.val) hab)

private theorem mem_ic0PrefixOrder {j : Fin n} (k : IC0PrefixIndex j) :
    k ∈ ic0PrefixOrder j := by
  let t : Fin j.val := ⟨k.val.val, k.property⟩
  exact List.mem_map.mpr ⟨t, List.mem_finRange _, rfl⟩

/-- The modeled IC(0) numerator, with separate rounding of every product, addition,
and the final subtraction. The dot-product loop starts at zero. -/
noncomputable def ic0RoundedNumerator (m : RoundingModel ℝ) (a : ℝ) (j : Fin n)
    (x y : Fin n → ℝ) : SetM ℝ := do
  let s ← dotAccum m.round (ic0PrefixOrder j) (fun k => x k.val) (fun k => y k.val) 0
  m.round (a - s)

private theorem ic0RoundedNumerator_spec {m : RoundingModel ℝ} (hm : m.IsIdempotent)
    {a r : ℝ} {j : Fin n} {x y : Fin n → ℝ}
    (h : r ∈ (ic0RoundedNumerator m a j x y).run) :
    ∃ s : ℝ, RoundsDot m (fun k : IC0PrefixIndex j => x k.val)
      (fun k : IC0PrefixIndex j => y k.val) s ∧ m.Rounds (a - s) r := by
  rw [ic0RoundedNumerator, SetM.mem_run_bind] at h
  obtain ⟨s, hs, hr⟩ := h
  exact ⟨s, roundsDot_of_mem_run_dotAccum hm (ic0PrefixOrder_nodup j) mem_ic0PrefixOrder hs,
    (RoundingModel.mem_run_round).mp hr⟩

private def ic0RoundedEntry (m : RoundingModel ℝ) (a d : ℝ) (j : Fin n)
    (x y : Fin n → ℝ) : SetM ℝ := do
  let r ← ic0RoundedNumerator m a j x y
  m.round (r / d)

private def ic0RejectedPivot : SetM ℝ := (∅ : Set ℝ)

private def ic0RoundedDiag (m : RoundingModel ℝ) (a : ℝ) (i : Fin n)
    (x : Fin n → ℝ) : SetM ℝ := do
  let r ← ic0RoundedNumerator m a i x x
  if 0 < r then m.round (Real.sqrt r) else ic0RejectedPivot

private def ic0RoundedRowPrefix (m : RoundingModel ℝ) (A B : Mat) (i : Fin n) :
    ℕ → SetM (Fin n → ℝ)
  | 0 => pure 0
  | k + 1 => do
    let x ← ic0RoundedRowPrefix m A B i k
    if hk : k < n then
      let j : Fin n := ⟨k, hk⟩
      if A i j = 0 then pure x
      else do
        let v ← ic0RoundedEntry m (A i j) (B j j) j x (B j)
        pure (Function.update x j v)
    else pure x

private def ic0RoundedCompleteRow (m : RoundingModel ℝ) (A B : Mat) (i : Fin n) : SetM Mat := do
  let x ← ic0RoundedRowPrefix m A B i i.val
  let d ← ic0RoundedDiag m (A i i) i x
  pure (Matrix.of (Function.update (fun j k => B j k) i (Function.update x i d)))

/-- Successful outcomes of Algorithm 2.3 with each scalar operation rounded by the model.
The run stops at a nonpositive rounded pivot. -/
noncomputable def ic0RoundedFactor (m : RoundingModel ℝ) (A : Mat) : SetM Mat :=
  loop n
where
  loop : ℕ → SetM Mat
    | 0 => pure 0
    | k + 1 => do
      let B ← loop k
      if hk : k < n then ic0RoundedCompleteRow m A B ⟨k, hk⟩ else pure B

private def IC0RoundedLower (m : RoundingModel ℝ) (A B : Mat) (i j : Fin n)
    (x : Fin n → ℝ) : Prop :=
  if A i j = 0 then x j = 0 else
    ∃ s r : ℝ, RoundsDot m (fun k : IC0PrefixIndex j => x k.val)
      (fun k : IC0PrefixIndex j => B j k.val) s ∧ m.Rounds (A i j - s) r ∧
      m.Rounds (r / B j j) (x j)

private theorem ic0RoundedLower_congr {m : RoundingModel ℝ} {A B C : Mat} {i j : Fin n}
    {x y : Fin n → ℝ} (hxy : ∀ k : Fin n, k ≤ j → x k = y k) (hBC : B j = C j) :
    IC0RoundedLower m A B i j x ↔ IC0RoundedLower m A C i j y := by
  have hdot : (fun k : IC0PrefixIndex j => x k.val) = fun k => y k.val :=
    funext fun k => hxy k.val k.property.le
  unfold IC0RoundedLower
  rw [hdot, hBC, hxy j le_rfl]

private theorem ic0RoundedRowPrefix_spec {m : RoundingModel ℝ} (hm : m.IsIdempotent)
    {A B : Mat} {i : Fin n} {t : ℕ} (ht : t ≤ i.val) {x : Fin n → ℝ}
    (hx : x ∈ (ic0RoundedRowPrefix m A B i t).run) :
    (∀ j : Fin n, t ≤ j.val → x j = 0) ∧
      ∀ j : Fin n, j.val < t → IC0RoundedLower m A B i j x := by
  induction t generalizing x with
  | zero =>
    rw [ic0RoundedRowPrefix, SetM.mem_run_pure] at hx
    subst x
    simp
  | succ t ih =>
    have htn : t < n := (Nat.lt_of_succ_le ht).trans i.isLt
    let c : Fin n := ⟨t, htn⟩
    rw [ic0RoundedRowPrefix, SetM.mem_run_bind] at hx
    obtain ⟨y, hy, hxy⟩ := hx
    obtain ⟨hzero, hlower⟩ := ih (Nat.le_of_succ_le ht) hy
    rw [dite_eq_left htn] at hxy
    change x ∈ (if A i c = 0 then pure y else do
      let v ← ic0RoundedEntry m (A i c) (B c c) c y (B c)
      pure (Function.update y c v)).run at hxy
    have hw : (∀ j, j ≠ c → y j = x j) ∧ IC0RoundedLower m A B i c x := by
      by_cases hc : A i c = 0
      · rw [ite_eq_left hc, SetM.mem_run_pure] at hxy
        subst x
        refine ⟨fun _ _ => rfl, ?_⟩
        simpa [IC0RoundedLower, hc] using hzero c le_rfl
      · rw [ite_eq_right hc, SetM.mem_run_bind] at hxy
        obtain ⟨v, hv, hvx⟩ := hxy
        rw [SetM.mem_run_pure] at hvx
        subst x
        have hold (j : Fin n) (hj : j ≠ c) : y j = Function.update y c v j :=
          (Function.update_of_ne hj v y).symm
        refine ⟨hold, ?_⟩
        rw [ic0RoundedEntry, SetM.mem_run_bind] at hv
        obtain ⟨r, hr, hv⟩ := hv
        obtain ⟨s, hs, hsub⟩ := ic0RoundedNumerator_spec hm hr
        have he : (fun k : IC0PrefixIndex c => Function.update y c v k.val) = fun k => y k.val :=
          funext fun k => (hold k.val k.property.ne).symm
        unfold IC0RoundedLower
        rw [ite_eq_right hc, he, Function.update_self]
        exact ⟨s, r, hs, hsub, (RoundingModel.mem_run_round).mp hv⟩
    refine ⟨fun j hj => (hw.1 j (fun e => by simp [e, c] at hj)).symm.trans
      (hzero j (by omega)), ?_⟩
    intro j hj
    by_cases hjc : j = c
    · subst j
      exact hw.2
    · have hjt : j.val < t := by
        have hne : j.val ≠ t := fun e => hjc (Fin.ext e)
        omega
      refine (ic0RoundedLower_congr (fun k hk => hw.1 k ?_) rfl).mp (hlower j hjt)
      exact fun e => by
        subst k
        change t ≤ j.val at hk
        omega

private def IC0RoundedDiagonal (m : RoundingModel ℝ) (A G : Mat) (i : Fin n) : Prop :=
  ∃ s r : ℝ, RoundsDot m (fun k : IC0PrefixIndex i => G i k.val)
    (fun k : IC0PrefixIndex i => G i k.val) s ∧
    m.Rounds (A i i - s) r ∧ 0 < r ∧ m.Rounds (Real.sqrt r) (G i i)

private structure IC0RoundedRows (m : RoundingModel ℝ) (A G : Mat) (t : ℕ) : Prop where
  upper : ∀ i j, i.val < t → i < j → G i j = 0
  lower : ∀ i j, i.val < t → j < i → IC0RoundedLower m A G i j (G i)
  diag : ∀ i, i.val < t → IC0RoundedDiagonal m A G i

private theorem ic0RoundedCompleteRow_spec {m : RoundingModel ℝ} (hm : m.IsIdempotent)
    {A B C : Mat} {i : Fin n} (hB : IC0RoundedRows m A B i.val)
    (hC : C ∈ (ic0RoundedCompleteRow m A B i).run) :
    IC0RoundedRows m A C (i.val + 1) := by
  rw [ic0RoundedCompleteRow, SetM.mem_run_bind] at hC
  obtain ⟨x, hx, hC⟩ := hC
  rw [SetM.mem_run_bind] at hC
  obtain ⟨d, hd, hC⟩ := hC
  rw [SetM.mem_run_pure] at hC
  subst C
  let D := Matrix.of (Function.update (fun j k => B j k) i (Function.update x i d))
  obtain ⟨hzero, hlower⟩ := ic0RoundedRowPrefix_spec hm (le_rfl : i.val ≤ i.val) hx
  have hold (j : Fin n) (hj : j ≠ i) : D j = B j := by
    funext k
    simp [D, Function.update_of_ne hj]
  have hnew (j : Fin n) (hj : j ≠ i) : D i j = x j := by
    simp [D, Function.update_of_ne hj]
  have hpre {j : Fin n} (hj : j < i) : D i j = x j := hnew j hj.ne
  have hneq {j : Fin n} (hj : j.val < i.val + 1) (hji : j ≠ i) : j.val < i.val := by
    have hne : j.val ≠ i.val := fun h => hji (Fin.ext h)
    omega
  change IC0RoundedRows m A D (i.val + 1)
  constructor
  · intro j k hj hjk
    by_cases hji : j = i
    · subst j
      rw [hnew k hjk.ne.symm]
      exact hzero k hjk.le
    · rw [hold j hji]
      exact hB.upper j k (hneq hj hji) hjk
  · intro j k hj hkj
    by_cases hji : j = i
    · subst j
      exact (ic0RoundedLower_congr (fun l hl => (hpre (hl.trans_lt hkj)).symm)
        (hold k hkj.ne).symm).mp (hlower k hkj)
    · have hj' := hneq hj hji
      rw [hold j hji]
      exact (ic0RoundedLower_congr (fun _ _ => rfl)
        (hold k (hkj.trans hj').ne).symm).mp (hB.lower j k hj' hkj)
  · intro j hj
    by_cases hji : j = i
    · subst j
      rw [ic0RoundedDiag, SetM.mem_run_bind] at hd
      obtain ⟨r, hr, hd⟩ := hd
      by_cases hp : 0 < r
      · rw [ite_eq_left hp] at hd
        obtain ⟨s, hs, hsub⟩ := ic0RoundedNumerator_spec hm hr
        have he : (fun k : IC0PrefixIndex i => D i k.val) = fun k => x k.val :=
          funext fun k => hpre k.property
        unfold IC0RoundedDiagonal
        rw [he, show D i i = d by simp [D]]
        exact ⟨s, r, hs, hsub, hp, (RoundingModel.mem_run_round).mp hd⟩
      · rw [ite_eq_right hp] at hd
        exact False.elim (show d ∈ (∅ : Set ℝ) from hd)
    · unfold IC0RoundedDiagonal
      rw [hold j hji]
      exact hB.diag j (hneq hj hji)

private theorem ic0RoundedRows_spec {m : RoundingModel ℝ} (hm : m.IsIdempotent)
    {A G : Mat} {t : ℕ} (ht : t ≤ n) (hG : G ∈ (ic0RoundedFactor.loop m A t).run) :
    IC0RoundedRows m A G t := by
  induction t generalizing G with
  | zero =>
    exact ⟨fun _ _ h => (Nat.not_lt_zero _ h).elim, fun _ _ h => (Nat.not_lt_zero _ h).elim,
      fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ t ih =>
    rw [ic0RoundedFactor.loop, SetM.mem_run_bind] at hG
    obtain ⟨B, hB, hG⟩ := hG
    rw [dite_eq_left (Nat.lt_of_succ_le ht)] at hG
    exact ic0RoundedCompleteRow_spec hm (ih (Nat.le_of_succ_le ht) hB) hG

/-- Every successful run under idempotent rounding satisfies the retained-entry relation. -/
theorem roundsIC0_of_mem_run {m : RoundingModel ℝ} (hm : m.IsIdempotent) {A G : Mat}
    (hG : G ∈ (ic0RoundedFactor m A).run) : RoundsIC0 m A G := by
  have h := ic0RoundedRows_spec hm le_rfl hG
  refine ⟨fun i j => h.upper i j i.isLt, ?_, fun i => h.diag i i.isLt, ?_⟩
  · intro i j hj hA
    simpa [IC0RoundedLower, hA] using h.lower i j i.isLt hj
  · intro i j hj hA
    simpa [IC0RoundedLower, hA] using h.lower i j i.isLt hj

private theorem ic0Rounded_division_product_error {m : RoundingModel ℝ} {r d g : ℝ}
    (hd : 0 < d) (hg : m.Rounds (r / d) g) :
    |g * d - r| ≤ m.u * |r| := by
  have hg' := m.abs_sub_le hg
  have hrd : |r / d| * d = |r| := by
    calc
      |r / d| * d = |(r / d) * d| := by rw [abs_mul, abs_of_pos hd]
      _ = |r| := by rw [div_mul_cancel₀ _ hd.ne']
  calc
    |g * d - r| = |g - r / d| * d := by
      rw [← show |(g - r / d) * d| = |g - r / d| * d by rw [abs_mul, abs_of_pos hd],
        sub_mul, div_mul_cancel₀ _ hd.ne']
    _ ≤ (m.u * |r / d|) * d := mul_le_mul_of_nonneg_right hg' hd.le
    _ = m.u * |r| := by rw [mul_assoc, hrd]

private theorem ic0Rounded_square_error {m : RoundingModel ℝ} {r g : ℝ}
    (hr : 0 ≤ r) (hg : m.Rounds (Real.sqrt r) g) :
    |g ^ 2 - r| ≤ (2 * m.u + m.u ^ 2) * |r| := by
  obtain ⟨δ, hδ, hG⟩ := hg.exists_delta
  have hcoef : |(1 + δ) ^ 2 - 1| ≤ 2 * m.u + m.u ^ 2 := by
    rw [show (1 + δ) ^ 2 - 1 = 2 * δ + δ ^ 2 by ring]
    calc
      _ ≤ |2 * δ| + |δ ^ 2| := abs_add_le _ _
      _ = 2 * |δ| + |δ| ^ 2 := by rw [abs_mul, abs_of_nonneg (by norm_num), abs_pow]
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hδ (by norm_num))
        (pow_le_pow_left₀ (abs_nonneg _) hδ 2)
  rw [hG, mul_pow, Real.sq_sqrt hr, show r * (1 + δ) ^ 2 - r = r * ((1 + δ) ^ 2 - 1) by ring,
    abs_mul, mul_comm |r|]
  exact mul_le_mul_of_nonneg_right hcoef (abs_nonneg _)

private theorem ic0RoundedRetention_bound {u γ a s S r q Z : ℝ}
    (hu : 0 ≤ u) (hs : |s - S| ≤ γ * Z) (hS : |S| ≤ Z)
    (hr : |r - (a - s)| ≤ u * |a - s|) (hq : |q - r| ≤ (2 * u + u ^ 2) * |r|) :
    let b := u + (2 * u + u ^ 2) * (1 + u)
    |q + S - a| ≤ b * |a| + (γ + b * (1 + γ)) * Z := by
  let b := u + (2 * u + u ^ 2) * (1 + u)
  let d := |a| + (1 + γ) * Z
  have hb : 0 ≤ 2 * u + u ^ 2 := by positivity
  have hds : |a - s| ≤ d := by
    have h := abs_sub_le a 0 s
    simp only [sub_zero, zero_sub, abs_neg] at h
    have h' : |s| ≤ |s - S| + |S| := by
      simpa only [show s - S + S = s by ring] using abs_add_le (s - S) S
    dsimp [d]
    linarith only [h, h', hs, hS]
  have hr' : |r| ≤ (1 + u) * d := by
    have h' : |r| ≤ |r - (a - s)| + |a - s| := by
      simpa only [show r - (a - s) + (a - s) = r by ring] using
        abs_add_le (r - (a - s)) (a - s)
    calc
      _ ≤ u * |a - s| + |a - s| := h'.trans (add_le_add_left hr _)
      _ = (1 + u) * |a - s| := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hds (by positivity)
  have hdiff : |q + S - a| ≤ |q - r| + |r - (a - s)| + |s - S| := by
    have h := (abs_add_le ((q - r) + (r - (a - s))) (S - s)).trans
      (add_le_add_left (abs_add_le (q - r) (r - (a - s))) _)
    simpa only [show (q - r) + (r - (a - s)) + (S - s) = q + S - a by ring,
      abs_sub_comm S s] using h
  change _ ≤ b * |a| + (γ + b * (1 + γ)) * Z
  calc
    _ ≤ (2 * u + u ^ 2) * |r| + u * |a - s| + γ * Z :=
      hdiff.trans (add_le_add (add_le_add hq hr) hs)
    _ ≤ (2 * u + u ^ 2) * ((1 + u) * d) + u * d + γ * Z :=
      add_le_add_left (add_le_add (mul_le_mul_of_nonneg_left hr' hb)
        (mul_le_mul_of_nonneg_left hds hu)) _
    _ = _ := by dsimp [d, b]; ring

private theorem ic0Rounded_gram_eq_prefix {G : Mat} {i j : Fin n}
    (hzero : ∀ i j, i < j → G i j = 0) :
    (G * Gᵀ) i j = G i j * G j j + ∑ k : IC0PrefixIndex j, G i k.val * G j k.val := by
  classical
  rw [Matrix.mul_apply]
  simp only [transpose_apply]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin n => k < j)]
  have hpre :
      (∑ k ∈ Finset.univ.filter (fun k : Fin n => k < j), G i k * G j k) =
        ∑ k : IC0PrefixIndex j, G i k.val * G j k.val :=
    Finset.sum_subtype _ (by simp) _
  have hrest :
      (∑ k ∈ Finset.univ.filter (fun k : Fin n => ¬ k < j), G i k * G j k) = G i j * G j j := by
    rw [Finset.sum_eq_single j]
    · intro k hk hkj
      have hjk : j < k := lt_of_le_of_ne (le_of_not_gt (Finset.mem_filter.mp hk).2) hkj.symm
      rw [hzero j k hjk, mul_zero]
    · simp
  rw [hpre, hrest, add_comm]

set_option maxHeartbeats 1700000 in
-- The dot, subtraction, and final-operation errors telescope at a retained entry.
/-- **Algorithm 2.3 rounding bound.** On every retained lower-triangular
entry of a successful rounded factorization, the computed Gram matrix
satisfies the IC(0) equation with a componentwise error bounded by the
input entry and the absolute computed prefix products. -/
theorem RoundsIC0.retained_error {m : RoundingModel ℝ} {A G : Mat} (h : RoundsIC0 m A G)
    (hu : m.u < 1) (i j : Fin n) (hij : j ≤ i) (hret : i = j ∨ A i j ≠ 0)
    (hsmall : (j.val : ℝ) * m.u < 1) :
    let γ := gamma m.u j.val
    let b := m.u + (2 * m.u + m.u ^ 2) * (1 + m.u)
    |(G * Gᵀ) i j - A i j| ≤ b * |A i j| + (γ + b * (1 + γ)) *
      ∑ k : IC0PrefixIndex j, |G i k.val| * |G j k.val| := by
  let u (k : IC0PrefixIndex j) := G i k.val
  let v (k : IC0PrefixIndex j) := G j k.val
  have he : ∃ s r : ℝ, RoundsDot m u v s ∧ m.Rounds (A i j - s) r ∧
      |G i j * G j j - r| ≤ (2 * m.u + m.u ^ 2) * |r| := by
    rcases eq_or_lt_of_le hij with rfl | hlt
    · obtain ⟨s, r, hdot, hsub, hr, hroot⟩ := h.diagonal j
      exact ⟨s, r, hdot, hsub, by
        rw [← pow_two]; exact ic0Rounded_square_error hr.le hroot⟩
    · have hA : A i j ≠ 0 := hret.resolve_left hlt.ne.symm
      obtain ⟨s, r, hdot, hsub, hdiv⟩ := h.lower i j hlt hA
      refine ⟨s, r, hdot, hsub,
        (ic0Rounded_division_product_error (h.diagonal_pos hu j) hdiv).trans ?_⟩
      exact mul_le_mul_of_nonneg_right (by linarith [m.u_nonneg, sq_nonneg m.u]) (abs_nonneg _)
  obtain ⟨s, r, hdot, hsub, hlast⟩ := he
  let S := ∑ k : IC0PrefixIndex j, u k * v k
  let Z := ∑ k : IC0PrefixIndex j, |u k| * |v k|
  have hcard : (Fintype.card (IC0PrefixIndex j) : ℝ) * m.u < 1 := by
    rwa [ic0PrefixIndex_card]
  have hs : |s - S| ≤ gamma m.u j.val * Z := by
    have hnorm : |u| ⬝ᵥ |v| = Z := rfl
    have hdot' := abs_sub_le_of_roundsDot hu hcard hdot
    rwa [ic0PrefixIndex_card, hnorm] at hdot'
  have hS : |S| ≤ Z := by
    dsimp [S, Z]
    simpa only [abs_mul] using Finset.abs_sum_le_sum_abs (s := Finset.univ) (fun k => u k * v k)
  rw [ic0Rounded_gram_eq_prefix h.upper_zero]
  exact ic0RoundedRetention_bound m.u_nonneg hs hS (m.abs_sub_le hsub) hlast


/-- A successful Algorithm 2.3 run under an idempotent relative rounding model satisfies the
componentwise backward error bound at every retained entry up to every column with $j u < 1$. -/
theorem ic0_float_error {m : RoundingModel ℝ} (hm : m.IsIdempotent) {A G : Mat}
    (hG : G ∈ (ic0RoundedFactor m A).run) (hu : m.u < 1) (i j : Fin n) (hij : j ≤ i)
    (hret : i = j ∨ A i j ≠ 0) (hsmall : (j.val : ℝ) * m.u < 1) :
    let γ := gamma m.u j.val
    let b := m.u + (2 * m.u + m.u ^ 2) * (1 + m.u)
    |(G * Gᵀ) i j - A i j| ≤ b * |A i j| + (γ + b * (1 + γ)) *
      ∑ k : IC0PrefixIndex j, |G i k.val| * |G j k.val| :=
  (roundsIC0_of_mem_run hm hG).retained_error hu i j hij hret hsmall

end

end ElmanSilvesterWathen.Chapter02
