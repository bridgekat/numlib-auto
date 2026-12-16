/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter09.Section01

/-!
# Ye, Section 9.1: Feasible growth-factor increases

The equations for the normalized growth section and its dual use the two
slack blocks in (9.5) and (9.6) of [ye1997interior]. Lemma 9.4 controls
their changes by selecting the growth-factor increment from the two
Euclidean norms of the scaled input terms.
-/

open Matrix Set
open scoped Matrix

namespace Ye

variable {m n : Type*} [Fintype m] [Fintype n]

/-- **Equation (9.5)** of [ye1997interior]. A feasible normalized growth
intensity with its output-minus-input slack. -/
def GrowthPrimalFeasible (A B : Matrix m n ℝ) (γ : ℝ) (s : m → ℝ) (y : n → ℝ) : Prop :=
  s = (B - γ • A) *ᵥ y ∧ (∑ j, y j) = 1 ∧ 0 ≤ s ∧ 0 ≤ y

/-- **Equation (9.6)** of [ye1997interior]. Feasible dual prices and slacks
for the growth section, normalized by the number of inequalities. -/
def GrowthDualFeasible (A B : Matrix m n ℝ) (γ : ℝ) (x : m → ℝ) (z : n → ℝ) : Prop :=
  (B - γ • A)ᵀ *ᵥ x + z = (fun _ => (Fintype.card m : ℝ) + Fintype.card n) ∧ 0 ≤ x ∧ 0 ≤ z

/-- **Equation (9.4)** of [ye1997interior]. Both feasible blocks and the
unit coordinate products at the center of the growth section. -/
def IsGrowthCentralPoint (A B : Matrix m n ℝ) (γ : ℝ)
    (s x : m → ℝ) (y z : n → ℝ) : Prop :=
  GrowthPrimalFeasible A B γ s y ∧ GrowthDualFeasible A B γ x z ∧
    (∀ i, x i * s i = 1) ∧ ∀ j, z j * y j = 1

/-- The two blocks of logarithmic complementarity residual at a growth
section, equipped with their joint Euclidean norm. -/
noncomputable def growthCenterProximity (s x : m → ℝ) (y z : n → ℝ) : ℝ :=
  ‖(WithLp.toLp 2 (Sum.elim (fun i => x i * s i - 1) (fun j => z j * y j - 1)) :
    EuclideanSpace ℝ (m ⊕ n))‖

/-- **Lemma 9.4** of [ye1997interior]. The growth-factor increment uses
the smaller reciprocal of the two scaled input norms. -/
noncomputable def growthFactorIncrease (A : Matrix m n ℝ) (x : m → ℝ) (y : n → ℝ)
    (β : ℝ) : ℝ :=
  β * min
    ‖(WithLp.toLp 2 (fun i => x i * (A *ᵥ y) i) : EuclideanSpace ℝ m)‖⁻¹
    ‖(WithLp.toLp 2 (fun j => y j * (Aᵀ *ᵥ x) j) : EuclideanSpace ℝ n)‖⁻¹

omit [Fintype m] in
private theorem growthStep_mulVec_pos {A : Matrix m n ℝ}
    (hA : ∀ i j, 0 ≤ A i j) {y : n → ℝ} (hy : ∀ j, 0 < y j)
    {i : m} {j : n} (hij : A i j ≠ 0) : 0 < (A *ᵥ y) i :=
  (mul_pos (lt_of_le_of_ne (hA i j) hij.symm) (hy j)).trans_le
    (Finset.single_le_sum (fun k _ => mul_nonneg (hA i k) (hy k).le) (Finset.mem_univ j))

/-- The prescribed increment is positive and each scaled input block
moves by at most the step fraction. -/
theorem growthFactorIncrease_bounds [Nonempty n] {A : Matrix m n ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hcol : growthNoZeroInputColumn A)
    {x : m → ℝ} {y : n → ℝ} (hx : ∀ i, 0 < x i) (hy : ∀ j, 0 < y j)
    {β : ℝ} (hβ : 0 < β) :
    let Δ := growthFactorIncrease A x y β
    0 < Δ ∧
      Δ * ‖(WithLp.toLp 2 (fun i => x i * (A *ᵥ y) i) : EuclideanSpace ℝ m)‖ ≤ β ∧
      Δ * ‖(WithLp.toLp 2 (fun j => y j * (Aᵀ *ᵥ x) j) : EuclideanSpace ℝ n)‖ ≤ β := by
  let u : EuclideanSpace ℝ m := WithLp.toLp 2 (fun i => x i * (A *ᵥ y) i)
  let v : EuclideanSpace ℝ n := WithLp.toLp 2 (fun j => y j * (Aᵀ *ᵥ x) j)
  let j : n := Classical.arbitrary n
  obtain ⟨i, hi⟩ := hcol j
  have hu : 0 < ‖u‖ := norm_pos_iff.mpr fun he =>
    (mul_pos (hx i) (growthStep_mulVec_pos hA hy hi)).ne'
      (congrArg (fun r : EuclideanSpace ℝ m => r i) he)
  have hv : 0 < ‖v‖ := norm_pos_iff.mpr fun he =>
    (mul_pos (hy j) (growthStep_mulVec_pos (fun j i => hA i j) hx
      (show Aᵀ j i ≠ 0 from hi))).ne' (congrArg (fun r : EuclideanSpace ℝ n => r j) he)
  let Δ := β * min ‖u‖⁻¹ ‖v‖⁻¹
  change 0 < Δ ∧ Δ * ‖u‖ ≤ β ∧ Δ * ‖v‖ ≤ β
  refine ⟨mul_pos hβ (lt_min (inv_pos.mpr hu) (inv_pos.mpr hv)), ?_, ?_⟩
  · calc
      Δ * ‖u‖ ≤ (β * ‖u‖⁻¹) * ‖u‖ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (min_le_left _ _) hβ.le) hu.le
      _ = β := by rw [mul_assoc, inv_mul_cancel₀ hu.ne', mul_one]
  · calc
      Δ * ‖v‖ ≤ (β * ‖v‖⁻¹) * ‖v‖ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (min_le_right _ _) hβ.le) hv.le
      _ = β := by rw [mul_assoc, inv_mul_cancel₀ hv.ne', mul_one]

private theorem growthStep_join_norm_sq (u : m → ℝ) (v : n → ℝ) :
    ‖(WithLp.toLp 2 (Sum.elim u v) : EuclideanSpace ℝ (m ⊕ n))‖ ^ 2 =
      ‖(WithLp.toLp 2 u : EuclideanSpace ℝ m)‖ ^ 2 +
      ‖(WithLp.toLp 2 v : EuclideanSpace ℝ n)‖ ^ 2 := by
  simp only [PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs,
    Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]

/-- A growth-factor update changes each scaled residual block by norm
at most beta. An initial proximity below one minus beta preserves
strict feasibility after this update. -/
theorem growthFactorIncrease_update [Nonempty n] {A B : Matrix m n ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hcol : growthNoZeroInputColumn A)
    {γ β : ℝ} (hβ : 0 < β) {s x : m → ℝ} {y z : n → ℝ}
    (hp : GrowthPrimalFeasible A B γ s y) (hd : GrowthDualFeasible A B γ x z)
    (hnear : growthCenterProximity s x y z + β < 1) :
    let Δ := growthFactorIncrease A x y β
    let s' := s - Δ • (A *ᵥ y)
    let z' := z + Δ • (Aᵀ *ᵥ x)
    0 < Δ ∧ GrowthPrimalFeasible A B (γ + Δ) s' y ∧
      GrowthDualFeasible A B (γ + Δ) x z' ∧
      (∀ i, 0 < s' i) ∧ (∀ j, 0 < y j) ∧ (∀ i, 0 < x i) ∧ (∀ j, 0 < z' j) ∧
      growthCenterProximity s' x y z' ≤ growthCenterProximity s x y z + Real.sqrt 2 * β := by
  let Δ := growthFactorIncrease A x y β
  let s' := s - Δ • (A *ᵥ y)
  let z' := z + Δ • (Aᵀ *ᵥ x)
  let r₁ (i : m) := x i * s i - 1
  let r₂ (j : n) := z j * y j - 1
  let d₁ (i : m) := -Δ * (x i * (A *ᵥ y) i)
  let d₂ (j : n) := Δ * (y j * (Aᵀ *ᵥ x) j)
  let η := growthCenterProximity s x y z
  have hr₁ (i : m) : |r₁ i| ≤ η :=
    PiLp.norm_apply_le (WithLp.toLp 2 (Sum.elim r₁ r₂)) (Sum.inl i)
  have hr₂ (j : n) : |r₂ j| ≤ η :=
    PiLp.norm_apply_le (WithLp.toLp 2 (Sum.elim r₁ r₂)) (Sum.inr j)
  have hx (i : m) : 0 < x i := by
    have hl := (abs_le.mp (hr₁ i)).1
    dsimp only [r₁] at hl
    exact pos_of_mul_pos_left (by linarith only [hl, hnear, hβ]) (hp.2.2.1 i)
  have hy (j : n) : 0 < y j := by
    have hl := (abs_le.mp (hr₂ j)).1
    dsimp only [r₂] at hl
    exact pos_of_mul_pos_right (by linarith only [hl, hnear, hβ]) (hd.2.2 j)
  obtain ⟨hΔ, hu, hv⟩ := growthFactorIncrease_bounds hA hcol hx hy hβ
  have hsaff : s' = (B - (γ + Δ) • A) *ᵥ y := by
    dsimp only [s']
    simp only [hp.1, add_smul, sub_add_eq_sub_sub, sub_mulVec, smul_mulVec]
  have hzaff : (B - (γ + Δ) • A)ᵀ *ᵥ x + z' =
      fun _ => (Fintype.card m : ℝ) + Fintype.card n := by
    dsimp only [z']
    rw [add_smul, sub_add_eq_sub_sub, transpose_sub, transpose_smul, sub_mulVec, smul_mulVec]
    rw [sub_add_add_cancel, hd.1]
  have hres₁ (i : m) : x i * s' i - 1 = r₁ i + d₁ i := by
    change x i * (s i - Δ * (A *ᵥ y) i) - 1 = _
    dsimp only [r₁, d₁]
    ring
  have hres₂ (j : n) : z' j * y j - 1 = r₂ j + d₂ j := by
    change (z j + Δ * (Aᵀ *ᵥ x) j) * y j - 1 = _
    dsimp only [r₂, d₂]
    ring
  have hnorm₁ : ‖(WithLp.toLp 2 d₁ : EuclideanSpace ℝ m)‖ ≤ β := by
    rw [show d₁ = (-Δ) • (fun i => x i * (A *ᵥ y) i) from rfl,
      WithLp.toLp_smul, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hΔ]
    exact hu
  have hnorm₂ : ‖(WithLp.toLp 2 d₂ : EuclideanSpace ℝ n)‖ ≤ β := by
    rw [show d₂ = Δ • (fun j => y j * (Aᵀ *ᵥ x) j) from rfl,
      WithLp.toLp_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hΔ]
    exact hv
  have hs' (i : m) : 0 < s' i := by
    have habs : |d₁ i| ≤ β := (PiLp.norm_apply_le (WithLp.toLp 2 d₁) i).trans hnorm₁
    exact pos_of_mul_pos_right
      (by linarith only [(abs_le.mp (hr₁ i)).1, (abs_le.mp habs).1, hres₁ i, hnear])
      (hx i).le
  have hz' (j : n) : 0 < z' j := by
    have habs : |d₂ j| ≤ β := (PiLp.norm_apply_le (WithLp.toLp 2 d₂) j).trans hnorm₂
    exact pos_of_mul_pos_left
      (by linarith only [(abs_le.mp (hr₂ j)).1, (abs_le.mp habs).1, hres₂ j, hnear])
      (hy j).le
  let d : EuclideanSpace ℝ (m ⊕ n) := WithLp.toLp 2 (Sum.elim d₁ d₂)
  have hnorm : ‖d‖ ≤ Real.sqrt 2 * β := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hβ.le)).mp
    change ‖(WithLp.toLp 2 (Sum.elim d₁ d₂) : EuclideanSpace ℝ (m ⊕ n))‖ ^ 2 ≤ _
    rw [growthStep_join_norm_sq, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have hsq₁ := (sq_le_sq₀ (norm_nonneg _) hβ.le).mpr hnorm₁
    have hsq₂ := (sq_le_sq₀ (norm_nonneg _) hβ.le).mpr hnorm₂
    linarith only [hsq₁, hsq₂]
  refine ⟨hΔ, ⟨hsaff, hp.2.1, fun i => (hs' i).le, fun j => (hy j).le⟩,
    ⟨hzaff, fun i => (hx i).le, fun j => (hz' j).le⟩, hs', hy, hx, hz', ?_⟩
  have he : Sum.elim (fun i => x i * s' i - 1) (fun j => z' j * y j - 1) =
      Sum.elim r₁ r₂ + Sum.elim d₁ d₂ := by
    funext i
    cases i with
    | inl i => exact hres₁ i
    | inr j => exact hres₂ j
  change growthCenterProximity s' x y z' ≤ η + _
  unfold growthCenterProximity
  rw [he, WithLp.toLp_add]
  exact (norm_add_le _ _).trans (add_le_add le_rfl hnorm)

/-- **Lemma 9.4** of [ye1997interior]. At a central pair, the prescribed
positive increase preserves strict feasibility and gives joint proximity
at most square root of two times beta. -/
theorem lemma_9_4 [Nonempty n] {A B : Matrix m n ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hcol : growthNoZeroInputColumn A)
    {γ β : ℝ} (hβ : β ∈ Ioo 0 1) {s x : m → ℝ} {y z : n → ℝ}
    (h : IsGrowthCentralPoint A B γ s x y z) :
    let Δ := growthFactorIncrease A x y β
    let s' := s - Δ • (A *ᵥ y)
    let z' := z + Δ • (Aᵀ *ᵥ x)
    0 < Δ ∧ GrowthPrimalFeasible A B (γ + Δ) s' y ∧
      GrowthDualFeasible A B (γ + Δ) x z' ∧
      (∀ i, 0 < s' i) ∧ (∀ j, 0 < y j) ∧ (∀ i, 0 < x i) ∧ (∀ j, 0 < z' j) ∧
      growthCenterProximity s' x y z' ≤ Real.sqrt 2 * β := by
  have he : growthCenterProximity s x y z = 0 := by
    have hv : Sum.elim (fun i => x i * s i - 1) (fun j => z j * y j - 1) = 0 := by
      funext i
      cases i with
      | inl i => simp only [Sum.elim_inl, h.2.2.1 i, sub_self, Pi.zero_apply]
      | inr j => simp only [Sum.elim_inr, h.2.2.2 j, sub_self, Pi.zero_apply]
    unfold growthCenterProximity
    rw [hv, WithLp.toLp_zero, norm_zero]
  have hnear : growthCenterProximity s x y z + β < 1 := by simpa only [he, zero_add] using hβ.2
  simpa only [he, zero_add] using growthFactorIncrease_update hA hcol hβ.1 h.1 h.2.1 hnear

/-- **Lemma 9.6** of [ye1997interior]. Under the stated proximity budget,
the factor update preserves strict feasibility and gives a new proximity
at most delta plus square root of two times beta. -/
theorem lemma_9_6 [Nonempty n] {A B : Matrix m n ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hcol : growthNoZeroInputColumn A)
    {γ β δ : ℝ} (hβ : 0 < β) {s x : m → ℝ} {y z : n → ℝ}
    (hp : GrowthPrimalFeasible A B γ s y) (hd : GrowthDualFeasible A B γ x z)
    (hη : growthCenterProximity s x y z ≤ δ) (hsmall : δ + Real.sqrt 2 * β < 1) :
    let Δ := growthFactorIncrease A x y β
    let s' := s - Δ • (A *ᵥ y)
    let z' := z + Δ • (Aᵀ *ᵥ x)
    0 < Δ ∧ GrowthPrimalFeasible A B (γ + Δ) s' y ∧
      GrowthDualFeasible A B (γ + Δ) x z' ∧
      (∀ i, 0 < s' i) ∧ (∀ j, 0 < y j) ∧ (∀ i, 0 < x i) ∧ (∀ j, 0 < z' j) ∧
      growthCenterProximity s' x y z' ≤ δ + Real.sqrt 2 * β := by
  have hroot : 1 ≤ Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg (2 : ℝ)]
  have hnear : growthCenterProximity s x y z + β < 1 := by
    have hbeta := mul_le_mul_of_nonneg_right hroot hβ.le
    linarith only [hη, hsmall, hbeta]
  obtain ⟨hΔ, hp', hd', hs', hy, hx, hz', hbound⟩ :=
    growthFactorIncrease_update hA hcol hβ hp hd hnear
  exact ⟨hΔ, hp', hd', hs', hy, hx, hz', hbound.trans (add_le_add hη le_rfl)⟩

end Ye
