/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.InnerProductSpace.MonotoneRelation.Minty

/-!
# Douglas–Rachford splitting for maximal monotone relations

The auxiliary relation encodes the update built from the two resolvents.
Its monotonicity follows by adding the two graph pairings. Surjectivity
at unit step gives maximality without a maximality assumption on the sum.
-/

open Set
open scoped InnerProductSpace

namespace ConvexAnalysis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {A B T : SetRel E E} {c : ℝ}

/-- The pointwise sum of two relations with a common input. -/
def pointwiseSumRel (A B : SetRel E E) : SetRel E E :=
  {p | ∃ a b, (p.1, a) ∈ A ∧ (p.1, b) ∈ B ∧ p.2 = a + b}

omit [InnerProductSpace ℝ E] in
/-- A zero of the sum has opposite values in the two graphs. -/
theorem zero_mem_pointwiseSumRel_iff (x : E) :
    (x, 0) ∈ pointwiseSumRel A B ↔ ∃ b, (x, -b) ∈ A ∧ (x, b) ∈ B := by
  constructor
  · rintro ⟨a, b, ha, hb, he⟩
    change 0 = a + b at he
    have hneg : a = -b := by
      calc
        a = (a + b) - b := (add_sub_cancel_right a b).symm
        _ = -b := by rw [← he, zero_sub]
    exact ⟨b, hneg ▸ ha, hb⟩
  · rintro ⟨b, ha, hb⟩
    exact ⟨-b, b, ha, hb, by simp⟩

/-- The exact Douglas–Rachford update, evaluated with the resolvents of
the first and second operator in that order of arguments. -/
def douglasRachfordStep (JA JB : E → E) (x : E) : E :=
  JA ((2 : ℝ) • JB x - x) + x - JB x

/-- The Douglas–Rachford auxiliary graph obtained from the two input graphs. -/
def douglasRachfordRel (A B : SetRel E E) (c : ℝ) : SetRel E E :=
  {p | ∃ u v a b : E, (u, b) ∈ B ∧ (v, a) ∈ A ∧
    v + c • a = u - c • b ∧ p = (v + c • b, u - v)}

private theorem douglasRachford_pairing (u v a b : E) (he : v + c • a = u - c • b) :
    ⟪v + c • b, u - v⟫_ℝ = c * ⟪v, a⟫_ℝ + c * ⟪u, b⟫_ℝ := by
  have hs : v + c • (a + b) = u := by
    rw [smul_add, ← add_assoc, he, sub_add_cancel]
  have hd : u - v = c • (a + b) := by
    rw [← hs, add_sub_cancel_left]
  calc
    ⟪v + c • b, u - v⟫_ℝ = ⟪v + c • b, c • (a + b)⟫_ℝ := by rw [hd]
    _ = c * ⟪v, a⟫_ℝ + c * ⟪v + c • (a + b), b⟫_ℝ := by
      simp only [real_inner_smul_right, real_inner_smul_left, inner_add_right, inner_add_left]
      rw [real_inner_comm a b]
      ring
    _ = _ := by rw [hs]

/-- The Douglas–Rachford auxiliary graph of two monotone relations is monotone. -/
theorem isMonotoneRel_douglasRachfordRel
    (hA : IsMonotoneRel (innerₗ E) A) (hB : IsMonotoneRel (innerₗ E) B) (hc : 0 ≤ c) :
    IsMonotoneRel (innerₗ E) (douglasRachfordRel A B c) := by
  intro p hp q hq
  obtain ⟨u, v, a, b, hB₁, hA₁, h₁, hp⟩ := hp
  obtain ⟨u', v', a', b', hB₂, hA₂, h₂, hq⟩ := hq
  rw [hp, hq]
  change 0 ≤ ⟪v + c • b - (v' + c • b'), u - v - (u' - v')⟫_ℝ
  rw [show v + c • b - (v' + c • b') = v - v' + c • (b - b') by rw [smul_sub]; abel,
    show u - v - (u' - v') = (u - u') - (v - v') by abel,
    douglasRachford_pairing (u - u') (v - v') (a - a') (b - b') (by
      simp only [smul_sub]
      calc
        v - v' + (c • a - c • a') = (v + c • a) - (v' + c • a') := by abel
        _ = (u - u') - (c • b - c • b') := by rw [h₁, h₂]; abel)]
  exact add_nonneg (mul_nonneg hc (hA _ hA₁ _ hA₂)) (mul_nonneg hc (hB _ hB₁ _ hB₂))

/-- A maximal monotone resolvent is nonexpansive as a total map. -/
theorem IsMaximalMonotoneRel.lipschitzWith_resolvent [FiniteDimensional ℝ E]
    (h : IsMaximalMonotoneRel (innerₗ E) T) (hc : 0 < c) :
    LipschitzWith 1 (h.resolvent hc) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  simp only [NNReal.coe_one, one_mul, dist_eq_norm]
  have hne := isMonotoneRel_iff_forall_isNonexpansiveRel_resolventRel.mp h.1 c hc
  exact hne (x, h.resolvent hc x) ((h.mem_resolventRel_iff hc _ _).mpr rfl)
    (y, h.resolvent hc y) ((h.mem_resolventRel_iff hc _ _).mpr rfl)

/-- The unit-step resolvent of the auxiliary graph equals the exact splitting update. -/
theorem mem_resolventRel_douglasRachfordRel_iff [FiniteDimensional ℝ E]
    (hA : IsMaximalMonotoneRel (innerₗ E) A) (hB : IsMaximalMonotoneRel (innerₗ E) B)
    (hc : 0 < c) (x z : E) :
    (x, z) ∈ resolventRel (douglasRachfordRel A B c) 1 ↔
      z = douglasRachfordStep (hA.resolvent hc) (hB.resolvent hc) x := by
  constructor
  · rintro ⟨d, ⟨u, v, a, b, hu, hv, hd, hp⟩, hx⟩
    have hz : z = v + c • b := congrArg Prod.fst hp
    have hdd : d = u - v := congrArg Prod.snd hp
    change x = z + (1 : ℝ) • d at hx
    have hxu : x = u + c • b := by rw [hx, one_smul, hz, hdd]; abel
    have heB : hB.resolvent hc x = u :=
      (hB.mem_resolventRel_iff hc x u).mp ⟨b, hu, hxu⟩
    have heA : hA.resolvent hc ((2 : ℝ) • u - x) = v := by
      apply (hA.mem_resolventRel_iff hc _ _).mp
      refine ⟨a, hv, ?_⟩
      change (2 : ℝ) • u - x = v + c • a
      rw [hd, hxu, two_smul]
      abel
    rw [douglasRachfordStep, heB, heA, hz, hxu]
    abel
  · intro hz
    let u := hB.resolvent hc x
    let v := hA.resolvent hc ((2 : ℝ) • u - x)
    obtain ⟨b, hu, hxu⟩ := (hB.mem_resolventRel_iff hc x u).mpr rfl
    obtain ⟨a, hv, hxv⟩ := (hA.mem_resolventRel_iff hc ((2 : ℝ) • u - x) v).mpr rfl
    change x = u + c • b at hxu
    change (2 : ℝ) • u - x = v + c • a at hxv
    change z = v + x - u at hz
    refine ⟨u - v, ⟨u, v, a, b, hu, hv, ?_, ?_⟩, ?_⟩
    · rw [← hxv, hxu, two_smul]
      abel
    · change (z, u - v) = (v + c • b, u - v)
      congr 1
      rw [hz, hxu]
      abel
    · change x = z + (1 : ℝ) • (u - v)
      rw [hz, one_smul]
      abel

/-- With maximal monotone inputs the Douglas–Rachford auxiliary graph
is maximal monotone. -/
theorem isMaximalMonotoneRel_douglasRachfordRel [FiniteDimensional ℝ E]
    (hA : IsMaximalMonotoneRel (innerₗ E) A) (hB : IsMaximalMonotoneRel (innerₗ E) B)
    (hc : 0 < c) : IsMaximalMonotoneRel (innerₗ E) (douglasRachfordRel A B c) := by
  have hm := isMonotoneRel_douglasRachfordRel hA.1 hB.1 hc.le
  apply hm.isMaximalMonotoneRel_of_surjOn zero_lt_one
  intro x _
  obtain ⟨d, hd, he⟩ := (mem_resolventRel_douglasRachfordRel_iff hA hB hc x _).mpr rfl
  exact ⟨(_, d), hd, he.symm⟩

/-- Auxiliary zeros are exactly affine shifts of two compatible sum graph values. -/
theorem zero_mem_douglasRachfordRel_iff (hc : 0 < c) (x : E) :
    (x, 0) ∈ douglasRachfordRel A B c ↔
      ∃ u b : E, (u, b) ∈ B ∧ (u, -b) ∈ A ∧ x = u + c • b := by
  constructor
  · rintro ⟨u, v, a, b, hu, hv, he, hp⟩
    have h₁ : x = v + c • b := congrArg Prod.fst hp
    have h₂ : 0 = u - v := congrArg Prod.snd hp
    have huv : u = v := sub_eq_zero.mp h₂.symm
    subst v
    have h₃ : c • a = c • (-b) := by
      apply add_left_cancel (a := u)
      simpa only [smul_neg, ← sub_eq_add_neg] using he
    have hab : a = -b := smul_right_injective E hc.ne' h₃
    exact ⟨u, b, hu, hab ▸ hv, h₁⟩
  · rintro ⟨u, b, hu, hv, rfl⟩
    exact ⟨u, u, -b, b, hu, hv, by simp [sub_eq_add_neg], by simp⟩

/-- Applying the second resolvent to an auxiliary zero gives a zero of the original sum. -/
theorem IsMaximalMonotoneRel.zero_mem_sum_of_zero_mem_douglasRachfordRel [FiniteDimensional ℝ E]
    (hB : IsMaximalMonotoneRel (innerₗ E) B) (hc : 0 < c) {x : E}
    (hx : (x, 0) ∈ douglasRachfordRel A B c) :
    (hB.resolvent hc x, 0) ∈ pointwiseSumRel A B := by
  obtain ⟨u, b, hu, hv, he⟩ := (zero_mem_douglasRachfordRel_iff hc x).mp hx
  have hr : hB.resolvent hc x = u := (hB.mem_resolventRel_iff hc _ _).mp ⟨b, hu, he⟩
  rw [hr]
  exact (zero_mem_pointwiseSumRel_iff u).mpr ⟨b, hv, hu⟩

end ConvexAnalysis
