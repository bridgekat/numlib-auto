/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Gap.DGapResidual

/-!
# Small and large weight limits of the normalized D-gap
-/

open Bornology Filter Set Topology

namespace DGap

variable {E β : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {K : Set E} {F : E → E} {x : E} {a b : β → ℝ} {l : Filter β}

local notation "V" => fun c : ℝ => RegularizedGap.value K (c • LinearMap.id) F x
local notation "θ" => value K LinearMap.id F

private theorem regularizedValue_eq_projected (hne : K.Nonempty) (hcl : IsClosed K)
    (hconv : Convex ℝ K) {c : ℝ} (hc : 0 < c) :
    RegularizedGap.value K (c • LinearMap.id) F x =
      inner ℝ (F x) (x - bestApprox K (x - c⁻¹ • F x)) -
      c / 2 * ‖x - bestApprox K (x - c⁻¹ • F x)‖ ^ 2 := by
  let hI := isSymmetricCoercive_id (E := E)
  change RegularizedGap.value K (c • LinearMap.id) F x = _
  rw [RegularizedGap.value_eq_objective_maximizer hne hcl hconv
    (RegularizedGap.isCoercive_smul hI.isCoercive hc)
    (RegularizedGap.isSymmetric_smul hI.isSymmetric c)]
  change RegularizedGap.objective (c • LinearMap.id) F x
    (point hne hcl hconv hI.isCoercive hc F x) = _
  rw [point_eq_bestApprox hne hcl hconv hc]
  simp only [RegularizedGap.objective, LinearMap.smul_apply, LinearMap.id_apply,
    real_inner_smul_left, real_inner_self_eq_norm_sq]
  ring

/-- As the lower weight tends to zero and the upper weight diverges, the normalized
D-gap along convergent trial points tends to half the squared distance of the limit point
to the feasible set. -/
theorem tendsto_normalized_value_of_tendsto_point
    (hne : K.Nonempty) (hcl : IsClosed K) (hconv : Convex ℝ K) (hbd : IsBounded K)
    {y : β → E} (hy : Tendsto y l (𝓝 x)) (hFl : Tendsto (F ∘ y) l (𝓝 (F x)))
    (ha : Tendsto a l (𝓝 0)) (hb : Tendsto b l atTop) (ha' : ∀ᶠ k in l, 0 < a k) :
    Tendsto (fun k => θ (a k) (b k) (y k) / (b k - a k)) l (𝓝 (‖x - bestApprox K x‖ ^ 2 / 2)) := by
  let R (c : ℝ) (k : β) := y k - bestApprox K (y k - c⁻¹ • F (y k))
  let reg (c : ℝ) (k : β) := RegularizedGap.value K (c • LinearMap.id) F (y k)
  have hbpos : ∀ᶠ k in l, 0 < b k := hb.eventually_gt_atTop 0
  have hbInv : Tendsto (fun k => (b k)⁻¹) l (𝓝 0) := hb.inv_tendsto_atTop
  obtain ⟨C, hC, hCbl⟩ := hbd.exists_pos_norm_le
  let B := ‖x‖ + 1 + C
  have hB : 0 < B := by dsimp only [B]; positivity
  have hR : ∀ᶠ k in l, ∀ c, ‖R c k‖ ≤ B := by
    filter_upwards [hy.norm.eventually_lt_const (lt_add_one ‖x‖)] with k hk c
    exact (norm_sub_le _ _).trans (add_le_add hk.le (hCbl _ (bestApprox_mem hne hcl hconv _)))
  have hVa : Tendsto (fun k => reg (a k) k / b k) l (𝓝 0) := by
    let M := (‖F x‖ + 1) * B + B ^ 2
    have hM : 0 ≤ M := by dsimp only [M]; positivity
    refine squeeze_zero_norm' (a := fun k => M * (b k)⁻¹) ?_ (by simpa using hbInv.const_mul M)
    filter_upwards [ha', ha.eventually_lt_const zero_lt_one, hbpos, hR,
      hFl.norm.eventually_lt_const (lt_add_one ‖F x‖)] with k hak ha1 hbk hr hfk
    rw [div_eq_mul_inv, norm_mul, Real.norm_eq_abs ((b k)⁻¹), abs_of_pos (inv_pos.mpr hbk)]
    refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr hbk.le)
    change ‖RegularizedGap.value K (a k • LinearMap.id) F (y k)‖ ≤ M
    rw [regularizedValue_eq_projected hne hcl hconv hak]
    change ‖inner ℝ (F (y k)) (R (a k) k) - a k / 2 * ‖R (a k) k‖ ^ 2‖ ≤ M
    have hp := (abs_real_inner_le_norm (F (y k)) (R (a k) k)).trans
      (mul_le_mul hfk.le (hr _) (norm_nonneg _) (by positivity))
    have hq : ‖a k / 2 * ‖R (a k) k‖ ^ 2‖ ≤ B ^ 2 := by
      rw [Real.norm_of_nonneg (by positivity)]
      exact (mul_le_of_le_one_left (sq_nonneg _) (by linarith only [ha1])).trans
        (pow_le_pow_left₀ (norm_nonneg _) (hr _) 2)
    exact (norm_sub_le _ _).trans (add_le_add (by simpa only [Real.norm_eq_abs] using hp) hq)
  have hRb : Tendsto (fun k => R (b k) k) l (𝓝 (x - bestApprox K x)) := by
    have ht : Tendsto (fun k => y k - (b k)⁻¹ • F (y k)) l (𝓝 x) := by
      simpa only [Function.comp_apply, zero_smul, sub_zero] using hy.sub (hbInv.smul hFl)
    exact hy.sub ((lipschitzWith_bestApprox hne hcl hconv).continuous.continuousAt.tendsto.comp ht)
  have hVb : Tendsto (fun k => reg (b k) k / b k) l (𝓝 (-(‖x - bestApprox K x‖ ^ 2 / 2))) := by
    have him : Tendsto (fun k => inner ℝ (F (y k)) (R (b k) k) * (b k)⁻¹) l (𝓝 0) := by
      simpa only [Function.comp_apply, mul_zero] using (hFl.inner hRb).mul hbInv
    have ht := him.sub (hRb.norm.pow 2 |>.div_const 2)
    rw [zero_sub] at ht
    refine ht.congr' (hbpos.mono fun k hbk => ?_)
    change _ = RegularizedGap.value K (b k • LinearMap.id) F (y k) / b k
    rw [regularizedValue_eq_projected hne hcl hconv hbk]
    change inner ℝ (F (y k)) (R (b k) k) * (b k)⁻¹ - ‖R (b k) k‖ ^ 2 / 2 =
      (inner ℝ (F (y k)) (R (b k) k) - b k / 2 * ‖R (b k) k‖ ^ 2) / b k
    field_simp
  have hden : Tendsto (fun k => 1 - a k / b k) l (𝓝 1) := by
    simpa only [div_eq_mul_inv, mul_zero, sub_zero] using (tendsto_const_nhds (x := 1)).sub
      (ha.mul hbInv)
  have hfin := (hVa.sub hVb).div hden one_ne_zero
  simp only [zero_sub, neg_neg, div_one] at hfin
  refine hfin.congr' (hbpos.mono fun k hbk => ?_)
  change (reg (a k) k / b k - reg (b k) k / b k) / (1 - a k / b k) =
    (reg (a k) k - reg (b k) k) / (b k - a k)
  rw [← sub_div, show 1 - a k / b k = (b k - a k) / b k by field_simp,
    div_div_div_cancel_right₀ hbk.ne']

/-- As the lower weight tends to zero and the upper weight diverges, the
normalized D-gap tends to half the squared distance to the feasible set. -/
theorem tendsto_normalized_value_small_large_weights
    (hne : K.Nonempty) (hcl : IsClosed K) (hconv : Convex ℝ K) (hbd : IsBounded K)
    (ha : Tendsto a l (𝓝 0)) (hb : Tendsto b l atTop) (ha' : ∀ᶠ k in l, 0 < a k) :
    Tendsto (fun k => θ (a k) (b k) x / (b k - a k)) l (𝓝 (‖x - bestApprox K x‖ ^ 2 / 2)) :=
  tendsto_normalized_value_of_tendsto_point hne hcl hconv hbd
    (y := fun _ => x) tendsto_const_nhds
    tendsto_const_nhds ha hb ha'

/-- The normalized D-gap can be made no greater than its old value plus any
positive error while halving the lower weight and at least doubling the upper weight. -/
theorem exists_small_large_weights_normalized_value_le
    (hne : K.Nonempty) (hcl : IsClosed K) (hconv : Convex ℝ K) (hbd : IsBounded K)
    {a₀ b₀ η : ℝ} (ha₀ : 0 < a₀) (hab : a₀ < b₀) (hη : 0 < η) :
    ∃ a b, 0 < a ∧ a ≤ a₀ / 2 ∧ 2 * b₀ ≤ b ∧
      θ a b x / (b - a) ≤ θ a₀ b₀ x / (b₀ - a₀) + η := by
  have hb₀ := ha₀.trans hab
  let a (k : ℕ) := a₀ / 2 * (1 / 2 : ℝ) ^ k
  let b (k : ℕ) := 2 * b₀ + k
  have ha : Tendsto a atTop (𝓝 0) := by
    have hp := tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)
    simpa only [a, mul_zero] using hp.const_mul (a₀ / 2)
  have hb : Tendsto b atTop atTop := tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
  have ha' (k : ℕ) : 0 < a k := by dsimp only [a]; positivity
  have hlim := tendsto_normalized_value_small_large_weights (F := F) (x := x)
    hne hcl hconv hbd ha hb (Eventually.of_forall ha')
  have hl := (value_residualNorm_bounds hne hcl hconv ha₀ hab F x).2.2
  have hl' : ‖x - bestApprox K x‖ ^ 2 / 2 ≤ θ a₀ b₀ x / (b₀ - a₀) := by
    apply (le_div_iff₀ (sub_pos.mpr hab)).mpr
    convert hl using 1
    ring
  have ht := hlim.eventually_lt_const (hl'.trans_lt (lt_add_of_pos_right _ hη))
  obtain ⟨k, hk⟩ := ht.exists
  refine ⟨a k, b k, ha' k, ?_, ?_, hk.le⟩
  · exact mul_le_of_le_one_right (div_nonneg ha₀.le (by norm_num))
      (pow_le_one₀ (by norm_num) (by norm_num))
  · exact le_add_of_nonneg_right (Nat.cast_nonneg k)

end DGap
