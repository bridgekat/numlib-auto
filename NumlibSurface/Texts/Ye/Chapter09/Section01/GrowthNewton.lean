/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter03.Section04.Newton
import NumlibSurface.Texts.Ye.Chapter09.Section01.GrowthFactorStep

/-!
# Ye, Section 9.1: Newton recentering for the growth level

Equation (9.7) of [ye1997interior] is the symmetric Newton system for
the homogeneous growth-section matrix with blocks minus identity and
the net-output matrix. Its feasible equations imply that the intensity
direction sums to zero.
-/

open Matrix
open scoped Matrix

namespace Ye

variable {m n : Type*} [Fintype m] [Fintype n]

/-- The matrix of the homogeneous primal constraints in (9.5). -/
def growthNewtonMatrix [DecidableEq m] (F : Matrix m n ℝ) : Matrix m (m ⊕ n) ℝ :=
  Matrix.of fun i => Sum.elim (-(1 : Matrix m m ℝ) i) (F i)

private theorem growthNewtonMatrix_mulVec [DecidableEq m]
    (F : Matrix m n ℝ) (s : m → ℝ) (y : n → ℝ) :
    growthNewtonMatrix F *ᵥ Sum.elim s y = -s + F *ᵥ y := by
  have h (i : m) : -(∑ k, (1 : Matrix m m ℝ) i k * s k) = -s i := by
    change -((1 : Matrix m m ℝ) *ᵥ s) i = -s i
    rw [one_mulVec]
  ext i
  simp only [growthNewtonMatrix, mulVec, dotProduct, Matrix.of_apply, Fintype.sum_sum_type,
    Sum.elim_inl, Pi.neg_apply, Sum.elim_inr, neg_mul, Finset.sum_neg_distrib,
    Pi.add_apply, h]

omit [Fintype n] in
private theorem growthNewtonMatrix_transpose_mulVec [DecidableEq m]
    (F : Matrix m n ℝ) (x : m → ℝ) :
    (growthNewtonMatrix F)ᵀ *ᵥ x = Sum.elim (-x) (Fᵀ *ᵥ x) := by
  have h (i : m) : -(∑ k, (1 : Matrix m m ℝ) k i * x k) = -x i := by
    change -((1 : Matrix m m ℝ)ᵀ *ᵥ x) i = -x i
    rw [transpose_one, one_mulVec]
  ext i
  cases i <;> simp only [growthNewtonMatrix, mulVec, dotProduct, transpose_apply, Matrix.of_apply,
    Sum.elim_inl, Pi.neg_apply, Sum.elim_inr, neg_mul, Finset.sum_neg_distrib, h]

omit [Fintype m] [Fintype n] in
private theorem growthNewtonMatrix_linearIndependent [Finite m] [DecidableEq m]
    (F : Matrix m n ℝ) : LinearIndependent ℝ (growthNewtonMatrix F) := by
  let _ := Fintype.ofFinite m
  apply Matrix.mulVec_injective_iff.mp
  intro x y h
  change (growthNewtonMatrix F)ᵀ *ᵥ x = (growthNewtonMatrix F)ᵀ *ᵥ y at h
  rw [growthNewtonMatrix_transpose_mulVec, growthNewtonMatrix_transpose_mulVec] at h
  ext i
  have hi := congrFun h (Sum.inl i)
  exact neg_injective hi

private theorem growthCenterProximity_eq (s x : m → ℝ) (y z : n → ℝ) :
    growthCenterProximity s x y z =
      primalDualCenterProximity (Sum.elim s y) (Sum.elim x z) := by
  unfold growthCenterProximity primalDualCenterProximity
  congr 2
  funext k
  cases k <;> simp only [Sum.elim_inl, Sum.elim_inr, mul_comm]

/-- **Equation (9.7)** of [ye1997interior]. The four blocks of the symmetric
Newton direction satisfy the two linearized products and the homogeneous
versions of the growth-section equations. -/
structure IsGrowthNewtonDirection (F : Matrix m n ℝ)
    (s x : m → ℝ) (y z : n → ℝ) (ds dx : m → ℝ) (dy dz : n → ℝ) : Prop where
  /-- Derivative of the first block of unit products. -/
  slack_product : ∀ i, s i * dx i + x i * ds i = 1 - x i * s i
  /-- Derivative of the second block of unit products. -/
  intensity_product : ∀ j, y j * dz j + z j * dy j = 1 - z j * y j
  /-- Primal homogeneous feasibility of the direction. -/
  output : ds = F *ᵥ dy
  /-- Dual homogeneous feasibility of the direction. -/
  price : dz = -(Fᵀ *ᵥ dx)

/-- The four blocks updated in the Newton procedure (9.7). -/
structure GrowthNewtonDirections (m n : Type*) where
  /-- Direction in normalized output slacks. -/
  slack : m → ℝ
  /-- Direction in prices. -/
  price : m → ℝ
  /-- Direction in intensities. -/
  intensity : n → ℝ
  /-- Direction in the dual slacks. -/
  dualSlack : n → ℝ

/-- Compute the Newton direction of (9.7) by solving the symmetric
Newton system for the homogeneous growth-section matrix. -/
noncomputable def growthNewtonDirection [DecidableEq m] [DecidableEq n]
    (F : Matrix m n ℝ) (s x : m → ℝ) (y z : n → ℝ) : GrowthNewtonDirections m n :=
  let d := primalDualAnalyticNewtonDirection (growthNewtonMatrix F)
    (Sum.elim s y) (Sum.elim x z)
  ⟨d.primal ∘ Sum.inl, d.multiplier, d.primal ∘ Sum.inr, d.slack ∘ Sum.inr⟩

private theorem growthNewtonDirection_to_symmetric [DecidableEq m]
    {F : Matrix m n ℝ} {s x : m → ℝ} {y z : n → ℝ} {ds dx : m → ℝ} {dy dz : n → ℝ}
    (h : IsGrowthNewtonDirection F s x y z ds dx dy dz) :
    IsPrimalDualAnalyticNewtonDirection (growthNewtonMatrix F)
      (Sum.elim s y) (Sum.elim x z) (Sum.elim ds dy) dx (Sum.elim dx dz) := by
  refine ⟨?_, ?_, ?_⟩
  · intro k
    cases k with
    | inl i =>
        simpa only [Sum.elim_inl, add_comm, mul_comm (s i) (x i)] using h.slack_product i
    | inr j =>
        simpa only [Sum.elim_inr, add_comm, mul_comm (y j) (z j)] using h.intensity_product j
  · rw [growthNewtonMatrix_mulVec, h.output, neg_add_cancel]
  · rw [growthNewtonMatrix_transpose_mulVec]
    funext k
    cases k with
    | inl i => simp only [Sum.elim_inl, Pi.neg_apply, neg_neg]
    | inr j => exact congrFun h.price j

/-- The symmetric Newton solution satisfies the growth Newton equations. -/
theorem growthNewtonDirection_spec [DecidableEq m] [DecidableEq n]
    {F : Matrix m n ℝ} {s x : m → ℝ} {y z : n → ℝ}
    (hF : s = F *ᵥ y) (hs : ∀ i, 0 < s i) (hx : ∀ i, 0 < x i)
    (hy : ∀ j, 0 < y j) (hz : ∀ j, 0 < z j) :
    let d := growthNewtonDirection F s x y z
    IsGrowthNewtonDirection F s x y z d.slack d.price d.intensity d.dualSlack := by
  let G := growthNewtonMatrix F
  let p := Sum.elim s y
  let q := Sum.elim x z
  let d := primalDualAnalyticNewtonDirection G p q
  have hp : p ∈ primalAnalyticCone G := by
    refine ⟨?_, fun k => Sum.rec hs hy k⟩
    change growthNewtonMatrix F *ᵥ Sum.elim s y = 0
    rw [growthNewtonMatrix_mulVec, hF, neg_add_cancel]
  have hq (k : m ⊕ n) : 0 < q k := Sum.rec hx hz k
  have h : IsPrimalDualAnalyticNewtonDirection G p q d.primal d.multiplier d.slack :=
    primalDualAnalyticNewtonDirection_spec G (growthNewtonMatrix_linearIndependent F) hp hq
  have hd₁ : Sum.elim (d.primal ∘ Sum.inl) (d.primal ∘ Sum.inr) = d.primal := by
    funext k
    cases k <;> rfl
  have hd₂ : d.slack = Sum.elim d.multiplier (-(Fᵀ *ᵥ d.multiplier)) := by
    rw [h.dual, show G = growthNewtonMatrix F from rfl, growthNewtonMatrix_transpose_mulVec]
    funext k
    cases k with
    | inl i => simp only [Pi.neg_apply, Sum.elim_inl, neg_neg]
    | inr j => rfl
  have hpr : -(d.primal ∘ Sum.inl) + F *ᵥ (d.primal ∘ Sum.inr) = 0 := by
    rw [← growthNewtonMatrix_mulVec, hd₁]
    exact h.primal
  change IsGrowthNewtonDirection F s x y z (d.primal ∘ Sum.inl) d.multiplier
    (d.primal ∘ Sum.inr) (d.slack ∘ Sum.inr)
  refine ⟨fun i => ?_, fun j => ?_, ?_, ?_⟩
  · have hi := h.complementarity (Sum.inl i)
    rw [hd₂] at hi
    change x i * d.primal (Sum.inl i) + s i * d.multiplier i = 1 - s i * x i at hi
    dsimp
    linear_combination hi
  · have hj := h.complementarity (Sum.inr j)
    change z j * d.primal (Sum.inr j) + y j * d.slack (Sum.inr j) = 1 - y j * z j at hj
    dsimp
    linear_combination hj
  · simpa only [neg_neg] using (add_eq_zero_iff_neg_eq.mp hpr)
  · rw [hd₂]
    rfl

/-- The combined products of a primal intensity and a dual price
at two growth factors differ from the normalization by the factor
difference times the cost of the inputs. -/
theorem growth_sum_products
    {A B : Matrix m n ℝ} {γ₀ γ₁ : ℝ} {s x : m → ℝ} {y z : n → ℝ}
    (hp : GrowthPrimalFeasible A B γ₁ s y) (hd : GrowthDualFeasible A B γ₀ x z) :
    (∑ i, x i * s i) + ∑ j, z j * y j =
      (Fintype.card m : ℝ) + Fintype.card n - (γ₁ - γ₀) * (x ⬝ᵥ (A *ᵥ y)) := by
  have he : s = (B - γ₀ • A) *ᵥ y - (γ₁ - γ₀) • (A *ᵥ y) := by
    rw [hp.1, sub_smul, sub_mulVec, sub_mulVec, smul_mulVec, smul_mulVec]
    abel
  change x ⬝ᵥ s + z ⬝ᵥ y = _
  have hsum :
      x ⬝ᵥ ((B - γ₀ • A) *ᵥ y) + z ⬝ᵥ y = (Fintype.card m : ℝ) + Fintype.card n := by
    rw [dotProduct_mulVec, ← mulVec_transpose, ← add_dotProduct, hd.1]
    unfold dotProduct
    simp only [← Finset.mul_sum, hp.2.1, mul_one]
  rw [he, dotProduct_sub, dotProduct_smul]
  change x ⬝ᵥ ((B - γ₀ • A) *ᵥ y) - (γ₁ - γ₀) * (x ⬝ᵥ (A *ᵥ y)) + z ⬝ᵥ y = _
  linarith only [hsum]

/-- For a feasible pair, (9.7) implies that the intensity direction sums
to zero. Thus it preserves the normalization in (9.5). -/
theorem IsGrowthNewtonDirection.sum_intensity_eq_zero [Nonempty n]
    {A B : Matrix m n ℝ} {γ : ℝ} {s x : m → ℝ} {y z : n → ℝ}
    {ds dx : m → ℝ} {dy dz : n → ℝ}
    (h : IsGrowthNewtonDirection (B - γ • A) s x y z ds dx dy dz)
    (hp : GrowthPrimalFeasible A B γ s y) (hd : GrowthDualFeasible A B γ x z) :
    ∑ j, dy j = 0 := by
  let F := B - γ • A
  have he₁ : s ⬝ᵥ dx + y ⬝ᵥ dz = 0 := by
    rw [hp.1, h.price, dotProduct_neg, dotProduct_comm _ dx, dotProduct_mulVec,
      ← mulVec_transpose, dotProduct_comm, add_neg_cancel]
  have he₂ : x ⬝ᵥ ds + z ⬝ᵥ dy =
      ((Fintype.card m : ℝ) + Fintype.card n) * ∑ j, dy j := by
    rw [h.output, dotProduct_mulVec, ← mulVec_transpose, ← add_dotProduct, hd.1]
    exact (Finset.mul_sum ..).symm
  have hsum₁ := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => h.slack_product i)
  have hsum₂ := Finset.sum_congr (s₁ := Finset.univ) rfl (fun j _ => h.intensity_product j)
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one] at hsum₁ hsum₂
  change s ⬝ᵥ dx + x ⬝ᵥ ds = _ at hsum₁
  change y ⬝ᵥ dz + z ⬝ᵥ dy = _ at hsum₂
  have hprod := growth_sum_products hp hd
  simp only [sub_self, zero_mul, sub_zero] at hprod
  change x ⬝ᵥ s + z ⬝ᵥ y = _ at hprod
  change s ⬝ᵥ dx + x ⬝ᵥ ds = (Fintype.card m : ℝ) - x ⬝ᵥ s at hsum₁
  change y ⬝ᵥ dz + z ⬝ᵥ dy = (Fintype.card n : ℝ) - z ⬝ᵥ y at hsum₂
  have hN : 0 < (Fintype.card m : ℝ) + Fintype.card n := by
    exact add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) (Nat.cast_pos.mpr Fintype.card_pos)
  exact (mul_eq_zero.mp (by linarith only [he₁, he₂, hprod, hsum₁, hsum₂])).resolve_left hN.ne'


private theorem analyticNewton_primal_relative_norm_le {A : Matrix m n ℝ}
    {u v du dv : n → ℝ} {dw : m → ℝ} (h : IsPrimalDualAnalyticNewtonDirection A u v du dw dv)
    (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i) (hη : primalDualCenterProximity u v < 1) :
    let η := primalDualCenterProximity u v
    ‖(WithLp.toLp 2 (fun i => du i / u i) : EuclideanSpace ℝ n)‖ ≤ η / (1 - η) := by
  let η := primalDualCenterProximity u v
  let a (i : n) := du i / u i
  let b (i : n) := dv i / v i
  let p (i : n) := u i * v i
  let r := primalDualAnalyticScaledResidual u v
  have hp (i : n) : 0 < p i := mul_pos (hu i) (hv i)
  have hlo (i : n) : 1 - η ≤ p i := by
    have hi : |p i - 1| ≤ η := PiLp.norm_apply_le
      (WithLp.toLp 2 (fun i => p i - 1)) i
    linarith only [(abs_le.mp hi).1]
  have hcoord (i : n) :
      p i * (a i ^ 2 + b i ^ 2) + 2 * (du i * dv i) = (1 - p i) ^ 2 / p i := by
    have he := congrArg (fun t : ℝ => t ^ 2) (h.complementarity i)
    dsimp only [p, a, b]
    field_simp [(hu i).ne', (hv i).ne']
    linear_combination he
  have hr₂ : ‖WithLp.toLp 2 r‖ ^ 2 = ∑ i, (1 - p i) ^ 2 / p i :=
    InteriorPoint.scaledResidual_norm_sq 1 p fun i => (hp i).le
  have henergy : ∑ i, p i * (a i ^ 2 + b i ^ 2) = ‖WithLp.toLp 2 r‖ ^ 2 := by
    have he := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => hcoord i)
    have horth : ∑ i, du i * dv i = 0 := h.dotProduct_eq_zero
    simpa only [Finset.sum_add_distrib, ← Finset.mul_sum, horth, mul_zero, add_zero, ← hr₂]
      using he
  have hweight :
      (1 - η) * ‖(WithLp.toLp 2 a : EuclideanSpace ℝ n)‖ ^ 2 ≤ ‖WithLp.toLp 2 r‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Finset.mul_sum, ← henergy]
    simp only [Real.norm_eq_abs, sq_abs]
    refine Finset.sum_le_sum fun i _ => ?_
    calc
      (1 - η) * a i ^ 2 ≤ p i * a i ^ 2 := mul_le_mul_of_nonneg_right (hlo i) (sq_nonneg _)
      _ ≤ p i * (a i ^ 2 + b i ^ 2) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) (hp i).le
  have hden := sub_pos.mpr hη
  change ‖(WithLp.toLp 2 a : EuclideanSpace ℝ n)‖ ≤ η / (1 - η)
  apply (sq_le_sq₀ (norm_nonneg _) (div_nonneg (norm_nonneg _) hden.le)).mp
  rw [div_pow, le_div_iff₀ (sq_pos_of_pos hden)]
  have hbound := hweight.trans (primalDualAnalyticScaledResidual_norm_sq_le hu hv hη)
  have hmul := mul_le_mul_of_nonneg_right hbound hden.le
  rw [div_mul_cancel₀ _ hden.ne'] at hmul
  change (1 - η) * ‖WithLp.toLp 2 a‖ ^ 2 * (1 - η) ≤ η ^ 2 at hmul
  change ‖WithLp.toLp 2 a‖ ^ 2 * (1 - η) ^ 2 ≤ η ^ 2
  linarith only [hmul]

/-- The full Newton step preserves normalization and strict feasibility
at growth proximity at most $1/3$. It obeys the quadratic proximity
bound (9.9) and the relative intensity bound (9.10) of [ye1997interior],
using the actual starting proximity. -/
theorem IsGrowthNewtonDirection.step_of_proximity_le_one_third [Nonempty n]
    {A B : Matrix m n ℝ} {γ : ℝ} {s x : m → ℝ} {y z : n → ℝ}
    {ds dx : m → ℝ} {dy dz : n → ℝ}
    (h : IsGrowthNewtonDirection (B - γ • A) s x y z ds dx dy dz)
    (hp : GrowthPrimalFeasible A B γ s y) (hd : GrowthDualFeasible A B γ x z)
    (hs : ∀ i, 0 < s i) (hx : ∀ i, 0 < x i) (hy : ∀ j, 0 < y j) (hz : ∀ j, 0 < z j)
    (hη : growthCenterProximity s x y z ≤ 1 / 3) :
    let η := growthCenterProximity s x y z
    GrowthPrimalFeasible A B γ (s + ds) (y + dy) ∧
      GrowthDualFeasible A B γ (x + dx) (z + dz) ∧
      (∀ i, 0 < s i + ds i) ∧ (∀ i, 0 < x i + dx i) ∧
      (∀ j, 0 < y j + dy j) ∧ (∀ j, 0 < z j + dz j) ∧
      growthCenterProximity (s + ds) (x + dx) (y + dy) (z + dz) ≤
        Real.sqrt 2 * η ^ 2 / (4 * (1 - η)) ∧
      ‖(WithLp.toLp 2 (fun j => dy j / y j) : EuclideanSpace ℝ n)‖ ≤ η / (1 - η) := by
  classical
  let F := B - γ • A
  let u := Sum.elim s y
  let v := Sum.elim x z
  let du := Sum.elim ds dy
  let dv := Sum.elim dx dz
  let η := growthCenterProximity s x y z
  have hg : η = primalDualCenterProximity u v := growthCenterProximity_eq s x y z
  have hu (k) : 0 < u k := Sum.rec hs hy k
  have hv (k) : 0 < v k := Sum.rec hx hz k
  have hη' : primalDualCenterProximity u v < 1 := by rw [← hg]; linarith only [hη]
  have hη'' : primalDualCenterProximity u v ≤ 2 / 3 := by rw [← hg]; linarith only [hη]
  have hηpos := primalDualAnalyticNewton_positivityCondition_of_proximity_le_two_thirds hη''
  have hr : ‖WithLp.toLp 2 (primalDualAnalyticScaledResidual u v)‖ ^ 2 < 4 :=
    (primalDualAnalyticScaledResidual_norm_sq_le hu hv hη').trans_lt
      ((div_lt_iff₀ (sub_pos.mpr hη')).2 hηpos)
  have hnewt : IsPrimalDualAnalyticNewtonDirection (growthNewtonMatrix F) u v du dx dv :=
    growthNewtonDirection_to_symmetric h
  have hpos := hnewt.update_pos hu hv hr
  have hs' (i : m) : 0 < s i + ds i := (hpos (Sum.inl i)).1
  have hx' (i : m) : 0 < x i + dx i := (hpos (Sum.inl i)).2
  have hy' (j : n) : 0 < y j + dy j := (hpos (Sum.inr j)).1
  have hz' (j : n) : 0 < z j + dz j := (hpos (Sum.inr j)).2
  have hp' : GrowthPrimalFeasible A B γ (s + ds) (y + dy) := by
    refine ⟨?_, ?_, fun i => (hs' i).le, fun j => (hy' j).le⟩
    · rw [mulVec_add, hp.1, h.output]
    · simp only [Pi.add_apply, Finset.sum_add_distrib, hp.2.1,
        h.sum_intensity_eq_zero hp hd, add_zero]
  have hd' : GrowthDualFeasible A B γ (x + dx) (z + dz) := by
    refine ⟨?_, fun i => (hx' i).le, fun j => (hz' j).le⟩
    rw [mulVec_add, h.price, ← add_assoc, add_right_comm _ (Fᵀ *ᵥ dx) z, add_assoc,
      add_neg_cancel, add_zero, hd.1]
  refine ⟨hp', hd', hs', hx', hy', hz', ?_, ?_⟩
  · have he₁ : Sum.elim (s + ds) (y + dy) = u + du := by
      funext k
      cases k <;> rfl
    have he₂ : Sum.elim (x + dx) (z + dz) = v + dv := by
      funext k
      cases k <;> rfl
    have hb := theorem_3_11_residual hu hv hnewt hη'
    change growthCenterProximity (s + ds) (x + dx) (y + dy) (z + dz) ≤ _ / (4 * (1 - η))
    rw [growthCenterProximity_eq, he₁, he₂]
    change primalDualCenterProximity (u + du) (v + dv) ≤ Real.sqrt 2 * η ^ 2 / (4 * (1 - η))
    rwa [hg]
  · have hb := analyticNewton_primal_relative_norm_le hnewt hu hv hη'
    rw [← hg] at hb
    apply le_trans ?_ hb
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp only [PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs, Fintype.sum_sum_type]
    exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => sq_nonneg _)

end Ye
