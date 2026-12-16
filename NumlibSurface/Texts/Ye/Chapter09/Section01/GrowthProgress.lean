/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter09.Section01.GrowthNewton
import NumlibSurface.Texts.Ye.Chapter09.Section01.GrowthPotential

/-!
# Ye, Section 9.1: One-step progress of the von Neumann growth algorithm

Theorem 9.7 of [ye1997interior] uses one growth-factor increase and one
full symmetric Newton step. The decrease is for the barrier evaluated
at the iterated intensity.
-/

open Matrix Set
open scoped Matrix

namespace Ye

variable {m n : Type*} [Fintype m] [Fintype n]

/-- The distance budget of the growth iterates in Equation (9.11). -/
noncomputable def growthAlgorithmProximity : ℝ := 1 / 12

/-- The factor increase fraction in Equation (9.11). -/
noncomputable def growthAlgorithmFraction : ℝ := 1 / (4 * Real.sqrt 2)

/-- The guaranteed decrease of the evaluated barrier in Theorem 9.7. -/
noncomputable def growthAlgorithmDecrease : ℝ := 1 / (8 * Real.sqrt 2) - 1 / 264

/-- The numerical amount of potential decrease in Theorem 9.7 is positive. -/
theorem growthAlgorithmDecrease_pos : 0 < growthAlgorithmDecrease := by
  have hroot : 0 < Real.sqrt (2 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have hroot₂ := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hb : Real.sqrt (2 : ℝ) < 2 := by nlinarith only [hroot, hroot₂]
  unfold growthAlgorithmDecrease
  apply sub_pos.mpr
  apply (lt_div_iff₀ (by positivity)).2
  nlinarith only [hb]

omit [Fintype m] in
/-- A strictly feasible normalized level lies strictly below every largest
feasible growth factor. Strict feasibility persists under a sufficiently
small increase because each row constraint is continuous in the factor. -/
theorem lt_growthFactor_of_strictLevel [Finite m] {A B : Matrix m n ℝ} {γ γstar : ℝ}
    (hstar : IsGreatest (growthFactors A B) γstar) {y : n → ℝ}
    (hy : y ∈ strictGrowthLevelSet A B γ) : γ < γstar := by
  let U : Set ℝ := {g | ∀ i, 0 < ((B - g • A) *ᵥ y) i}
  have ho : IsOpen U := by
    unfold U
    rw [Set.ofPred_forall]
    refine isOpen_iInter_of_finite fun i => isOpen_lt continuous_const ?_
    unfold mulVec dotProduct
    fun_prop
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp ho γ hy.2.2
  have hmem : γ + r / 2 ∈ Metric.ball γ r := by
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hr)]
    linarith only [hr]
  have hne : y ≠ 0 := by
    intro he
    simpa only [he, Pi.zero_apply, Finset.sum_const_zero, zero_ne_one] using hy.1
  have hf : γ + r / 2 ∈ growthFactors A B :=
    ⟨y, hne, fun j => (hy.2.1 j).le, fun i => (hsub hmem i).le⟩
  exact (lt_add_of_pos_right _ (half_pos hr)).trans_le (hstar.2 hf)

private theorem growthFactorIncrease_cost_lower [Nonempty n] {A : Matrix m n ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hcol : growthNoZeroInputColumn A)
    {x : m → ℝ} {y : n → ℝ} (hx : ∀ i, 0 < x i) (hy : ∀ j, 0 < y j)
    {β : ℝ} (hβ : 0 < β) :
    β ≤ growthFactorIncrease A x y β * (x ⬝ᵥ (A *ᵥ y)) := by
  let H : Matrix m n ℝ := Matrix.of fun i j => x i * A i j * y j
  have hH (i j) : 0 ≤ H i j := mul_nonneg (mul_nonneg (hx i).le (hA i j)) (hy j).le
  have h₁ : H *ᵥ (fun _ => 1) = fun i => x i * (A *ᵥ y) i := by
    ext i
    simp only [mulVec, dotProduct, H, Matrix.of_apply, mul_one, Finset.mul_sum, mul_assoc]
  have h₂ : Hᵀ *ᵥ (fun _ => 1) = fun j => y j * (Aᵀ *ᵥ x) j := by
    ext j
    simp only [mulVec, dotProduct, transpose_apply, H, Matrix.of_apply, mul_one, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  let u : EuclideanSpace ℝ m := WithLp.toLp 2 (fun i => x i * (A *ᵥ y) i)
  let v : EuclideanSpace ℝ n := WithLp.toLp 2 (fun j => y j * (Aᵀ *ᵥ x) j)
  let t : ℝ := x ⬝ᵥ (A *ᵥ y)
  obtain ⟨hu, hv, he⟩ := proposition_9_5 H hH
  rw [h₁] at hu
  rw [h₂] at hv
  rw [h₁, h₂] at he
  have hu' : ‖u‖ ≤ t := hu
  have hv' : ‖v‖ ≤ t := hv.trans_eq he
  have hΔ := (growthFactorIncrease_bounds hA hcol hx hy hβ).1
  have ht : 0 < t := by
    let j : n := Classical.arbitrary n
    obtain ⟨i, hi⟩ := hcol j
    have hpos : 0 < H i j := mul_pos (mul_pos (hx i) (lt_of_le_of_ne (hA i j) hi.symm)) (hy j)
    have hr : 0 < (H *ᵥ (fun _ => 1)) i := by
      unfold mulVec dotProduct
      simp only [mul_one]
      exact hpos.trans_le (Finset.single_le_sum (fun k _ => hH i k) (Finset.mem_univ j))
    have hs : 0 < ∑ k, (H *ᵥ (fun _ => 1)) k := by
      apply hr.trans_le
      apply Finset.single_le_sum _ (Finset.mem_univ i)
      intro k _
      exact Finset.sum_nonneg fun l _ => mul_nonneg (hH k l) zero_le_one
    rw [h₁] at hs
    exact hs
  change 0 < β * min ‖u‖⁻¹ ‖v‖⁻¹ at hΔ
  obtain ⟨hup, hvp⟩ := lt_min_iff.mp (pos_of_mul_pos_right hΔ hβ.le)
  have huinv : t⁻¹ ≤ ‖u‖⁻¹ := inv_anti₀ (inv_pos.mp hup) hu'
  have hvinv : t⁻¹ ≤ ‖v‖⁻¹ := inv_anti₀ (inv_pos.mp hvp) hv'
  calc
    β = (β * t⁻¹) * t := by rw [mul_assoc, inv_mul_cancel₀ ht.ne', mul_one]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_min huinv hvinv) hβ.le) ht.le

private noncomputable def growthProductLog (s x : m → ℝ) (y z : n → ℝ) : ℝ :=
  (∑ i, Real.log (x i * s i)) + ∑ j, Real.log (z j * y j)

private theorem growthProductLog_eq_barrier
    {A B : Matrix m n ℝ} {γ : ℝ} {s x : m → ℝ} {y z : n → ℝ}
    (hp : GrowthPrimalFeasible A B γ s y)
    (hs : ∀ i, 0 < s i) (hx : ∀ i, 0 < x i) (hy : ∀ j, 0 < y j) (hz : ∀ j, 0 < z j) :
    growthProductLog s x y z =
      growthBarrier A B γ y + ((∑ i, Real.log (x i)) + ∑ j, Real.log (z j)) := by
  have he₁ (i) := Real.log_mul (hx i).ne' (hs i).ne'
  have he₂ (j) := Real.log_mul (hz j).ne' (hy j).ne'
  rw [growthProductLog, growthBarrier, ← hp.1]
  simp only [he₁, he₂, Finset.sum_add_distrib]
  ring

private theorem growthProductLog_lower
    {A B : Matrix m n ℝ} {γ δ : ℝ} {s x : m → ℝ} {y z : n → ℝ}
    (hp : GrowthPrimalFeasible A B γ s y) (hd : GrowthDualFeasible A B γ x z)
    (hη : growthCenterProximity s x y z ≤ δ) (hδ : δ < 1) :
    -(δ ^ 2 / (2 * (1 - δ))) ≤ growthProductLog s x y z := by
  let d : m ⊕ n → ℝ := Sum.elim (fun i => x i * s i - 1) (fun j => z j * y j - 1)
  let η := growthCenterProximity s x y z
  have hη₀ : 0 ≤ η := norm_nonneg _
  have hsup : ‖d‖ ≤ η := (pi_norm_le_iff_of_nonneg hη₀).2
    (fun k => PiLp.norm_apply_le (WithLp.toLp 2 d) k)
  have hsum : ∑ k, d k = 0 := by
    have he := growth_sum_products hp hd
    simp only [sub_self, zero_mul, sub_zero] at he
    simp only [d, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    linarith only [he]
  have hlog : (∑ k, Real.log (1 + d k)) = growthProductLog s x y z := by
    simp only [d, growthProductLog, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      ← add_sub_assoc, add_sub_cancel_left]
  have hb := (lemma_3_1 d (hsup.trans_lt (hη.trans_lt hδ))).1
  rw [hsum, zero_sub, hlog] at hb
  change -(η ^ 2 / (2 * (1 - ‖d‖))) ≤ _ at hb
  apply le_trans _ hb
  apply neg_le_neg
  refine (div_le_div_of_nonneg_left (sq_nonneg η) (by positivity)
    (show 2 * (1 - δ) ≤ 2 * (1 - ‖d‖) by linarith only [hsup, hη])).trans ?_
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hη₀ hη 2) (by positivity)

private theorem growthProductLog_upper
    {A B : Matrix m n ℝ} {γ₀ γ₁ : ℝ} {s x : m → ℝ} {y z : n → ℝ}
    (hp : GrowthPrimalFeasible A B γ₁ s y) (hd : GrowthDualFeasible A B γ₀ x z)
    (hs : ∀ i, 0 < s i) (hx : ∀ i, 0 < x i) (hy : ∀ j, 0 < y j) (hz : ∀ j, 0 < z j) :
    growthProductLog s x y z ≤ -((γ₁ - γ₀) * (x ⬝ᵥ (A *ᵥ y))) := by
  have h₁ := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => Real.log_le_sub_one_of_pos (mul_pos (hx i) (hs i)))
  have h₂ := Finset.sum_le_sum (s := Finset.univ)
    (fun j _ => Real.log_le_sub_one_of_pos (mul_pos (hz j) (hy j)))
  have he := growth_sum_products hp hd
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one] at h₁ h₂
  unfold growthProductLog
  linarith only [h₁, h₂, he]


/-- The evaluated barrier of a feasible approximate pair is within the
quadratic error of Theorem 3.2(iii) from the max-potential. -/
theorem growthBarrier_gap_le
    {A B : Matrix m n ℝ} {γ δ : ℝ} {s x : m → ℝ} {y z : n → ℝ}
    (hp : GrowthPrimalFeasible A B γ s y) (hd : GrowthDualFeasible A B γ x z)
    (hs : ∀ i, 0 < s i) (hx : ∀ i, 0 < x i) (hy : ∀ j, 0 < y j) (hz : ∀ j, 0 < z j)
    (hη : growthCenterProximity s x y z ≤ δ) (hδ : δ < 1) :
    growthMaxPotential A B γ - growthBarrier A B γ y ≤ δ ^ 2 / (2 * (1 - δ)) := by
  have hstrict : y ∈ strictGrowthLevelSet A B γ := ⟨hp.2.1, hy, hp.1 ▸ hs⟩
  obtain ⟨ya, hya, ha⟩ := growthMaxPotential_attained ⟨y, hstrict⟩
  let sa := (B - γ • A) *ᵥ ya
  have hpa : GrowthPrimalFeasible A B γ sa ya :=
    ⟨rfl, hya.1, fun i => (hya.2.2 i).le, fun j => (hya.2.1 j).le⟩
  have hlu := growthProductLog_upper hpa hd hya.2.2 hx hya.2.1 hz
  have hll := growthProductLog_lower hp hd hη hδ
  rw [growthMaxPotential, ha.csSup_eq]
  rw [growthProductLog_eq_barrier hpa hya.2.2 hx hya.2.1 hz] at hlu
  rw [growthProductLog_eq_barrier hp hs hx hy hz] at hll
  simp only [sub_self, zero_mul, neg_zero] at hlu
  linarith only [hlu, hll]

private theorem growthAlgorithm_step_budget :
    growthAlgorithmProximity + Real.sqrt 2 * growthAlgorithmFraction = 1 / 3 := by
  unfold growthAlgorithmProximity growthAlgorithmFraction
  field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']
  ring

private theorem growthAlgorithm_proximity_step_le {η : ℝ} (hη₀ : 0 ≤ η) (hη : η ≤ 1 / 3) :
    Real.sqrt 2 * η ^ 2 / (4 * (1 - η)) ≤ growthAlgorithmProximity ∧
      η / (1 - η) ≤ 1 / 2 := by
  have hden : 0 < 1 - η := by linarith only [hη]
  have hroot : Real.sqrt (2 : ℝ) < 2 := by
    nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg (2 : ℝ)]
  have hsq : η ^ 2 ≤ (1 / 3 : ℝ) ^ 2 := pow_le_pow_left₀ hη₀ hη 2
  constructor
  · unfold growthAlgorithmProximity
    apply (div_le_iff₀ (mul_pos (by norm_num) hden)).2
    have he := mul_le_mul_of_nonneg_left hsq (Real.sqrt_nonneg 2)
    linarith only [he, hroot, hη]
  · exact (div_le_iff₀ hden).2 (by linarith only [hη])

open scoped Classical in
/-- **Theorem 9.7** of [ye1997interior]. The positive factor increase
followed by one Newton recentering step preserves strict feasibility
and the proximity budget, stays below the largest feasible factor, and
decreases the evaluated logarithmic barrier by the printed constant. -/
theorem theorem_9_7 [Nonempty n]
    {A B : Matrix m n ℝ} (hA : ∀ i j, 0 ≤ A i j) (hcol : growthNoZeroInputColumn A)
    {γ γstar : ℝ} (hstar : IsGreatest (growthFactors A B) γstar)
    {s x : m → ℝ} {y z : n → ℝ}
    (hp : GrowthPrimalFeasible A B γ s y) (hd : GrowthDualFeasible A B γ x z)
    (hη : growthCenterProximity s x y z ≤ growthAlgorithmProximity) :
    let Δ := growthFactorIncrease A x y growthAlgorithmFraction
    let g := γ + Δ
    let sbar := s - Δ • (A *ᵥ y)
    let zbar := z + Δ • (Aᵀ *ᵥ x)
    let d := growthNewtonDirection (B - g • A) sbar x y zbar
    let s' := sbar + d.slack
    let x' := x + d.price
    let y' := y + d.intensity
    let z' := zbar + d.dualSlack
    γ < g ∧ g < γstar ∧
      GrowthPrimalFeasible A B g s' y' ∧ GrowthDualFeasible A B g x' z' ∧
      (∀ i, 0 < s' i) ∧ (∀ i, 0 < x' i) ∧ (∀ j, 0 < y' j) ∧ (∀ j, 0 < z' j) ∧
      growthCenterProximity s' x' y' z' ≤ growthAlgorithmProximity ∧
      growthBarrier A B g y' ≤ growthBarrier A B γ y - growthAlgorithmDecrease := by
  let β := growthAlgorithmFraction
  let Δ := growthFactorIncrease A x y β
  let g := γ + Δ
  let sbar := s - Δ • (A *ᵥ y)
  let zbar := z + Δ • (Aᵀ *ᵥ x)
  let d := growthNewtonDirection (B - g • A) sbar x y zbar
  let s' := sbar + d.slack
  let x' := x + d.price
  let y' := y + d.intensity
  let z' := zbar + d.dualSlack
  have hβ : 0 < β := by unfold β growthAlgorithmFraction; positivity
  have hsmall : growthAlgorithmProximity + Real.sqrt 2 * β < 1 := by
    rw [show β = growthAlgorithmFraction from rfl, growthAlgorithm_step_budget]
    norm_num
  obtain ⟨hΔ, hpb, hdb, hsb, hy, hx, hzb, hprox⟩ := lemma_9_6 hA hcol hβ hp hd hη hsmall
  change GrowthPrimalFeasible A B g sbar y at hpb
  change GrowthDualFeasible A B g x zbar at hdb
  have hpre : growthCenterProximity sbar x y zbar ≤ 1 / 3 :=
    hprox.trans_eq growthAlgorithm_step_budget
  have hN : IsGrowthNewtonDirection (B - g • A) sbar x y zbar d.slack d.price
      d.intensity d.dualSlack := growthNewtonDirection_spec hpb.1 hsb hx hy hzb
  obtain ⟨hp', hd', hs', hx', hy', hz', hprox', hrel⟩ :=
    hN.step_of_proximity_le_one_third hpb hdb hsb hx hy hzb hpre
  have hηbar : 0 ≤ growthCenterProximity sbar x y zbar := norm_nonneg _
  obtain ⟨hproxb, hrelb⟩ := growthAlgorithm_proximity_step_le hηbar hpre
  have hstrict : y' ∈ strictGrowthLevelSet A B g := ⟨hp'.2.1, hy', hp'.1 ▸ hs'⟩
  refine ⟨lt_add_of_pos_right γ hΔ, lt_growthFactor_of_strictLevel hstar hstrict,
    hp', hd', hs', hx', hy', hz', hprox'.trans hproxb, ?_⟩
  have hyhalf (j : n) : y j / 2 ≤ y' j := by
    have hc : |d.intensity j / y j| ≤ (1 : ℝ) / 2 :=
      (PiLp.norm_apply_le (WithLp.toLp 2 (fun j => d.intensity j / y j)) j).trans (hrel.trans hrelb)
    have hl := (le_div_iff₀ (hy j)).mp (abs_le.mp hc).1
    change y j / 2 ≤ y j + d.intensity j
    linarith only [hl]
  have hcost : (x ⬝ᵥ (A *ᵥ y)) / 2 ≤ x ⬝ᵥ (A *ᵥ y') := by
    rw [div_eq_mul_inv, mul_comm _ ((2 : ℝ)⁻¹)]
    change (2 : ℝ)⁻¹ • (x ⬝ᵥ (A *ᵥ y)) ≤ _
    rw [← dotProduct_smul, ← mulVec_smul]
    unfold dotProduct mulVec
    refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hx i).le
    refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (hA i j)
    simpa only [Pi.smul_apply, smul_eq_mul, div_eq_mul_inv, mul_comm] using hyhalf j
  have hcost' : β / 2 ≤ Δ * (x ⬝ᵥ (A *ᵥ y')) := by
    calc
      β / 2 ≤ (Δ * (x ⬝ᵥ (A *ᵥ y))) / 2 :=
        div_le_div_of_nonneg_right (growthFactorIncrease_cost_lower hA hcol hx hy hβ) (by norm_num)
      _ = Δ * ((x ⬝ᵥ (A *ᵥ y)) / 2) := by rw [mul_div_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_left hcost hΔ.le
  have hs (i : m) : 0 < s i := by
    have hnon : 0 ≤ (A *ᵥ y) i := Finset.sum_nonneg fun j _ => mul_nonneg (hA i j) (hy j).le
    have hbi : 0 < s i - Δ * (A *ᵥ y) i := hsb i
    exact hbi.trans_le (sub_le_self _ (mul_nonneg hΔ.le hnon))
  have hz (j : n) : 0 < z j := by
    have hcoord : |z j * y j - 1| ≤ growthCenterProximity s x y z :=
      PiLp.norm_apply_le (WithLp.toLp 2 (Sum.elim (fun i => x i * s i - 1)
        (fun j => z j * y j - 1))) (Sum.inr j)
    have hlow := (abs_le.mp hcoord).1
    have happ : 0 < z j * y j := by
      unfold growthAlgorithmProximity at hη
      linarith only [hlow, hη]
    exact pos_of_mul_pos_left happ (hy j).le
  have hlow := growthProductLog_lower hp hd hη (by norm_num [growthAlgorithmProximity])
  have hupp := growthProductLog_upper hp' hd hs' hx hy' hz
  rw [growthProductLog_eq_barrier hp hs hx hy hz] at hlow
  rw [growthProductLog_eq_barrier hp' hs' hx hy' hz] at hupp
  have hγ : g - γ = Δ := add_sub_cancel_left _ _
  rw [hγ] at hupp
  have hconst : growthAlgorithmDecrease =
      β / 2 - growthAlgorithmProximity ^ 2 / (2 * (1 - growthAlgorithmProximity)) := by
    unfold β growthAlgorithmDecrease growthAlgorithmFraction growthAlgorithmProximity
    ring
  rw [hconst]
  linarith only [hlow, hupp, hcost']

end Ye
