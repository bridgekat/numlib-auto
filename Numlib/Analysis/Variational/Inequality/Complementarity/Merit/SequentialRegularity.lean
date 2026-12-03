/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Complementarity.Merit.Differential
import Numlib.Analysis.Variational.Inequality.Complementarity.Merit.Regularity
import Mathlib.Order.Filter.Cofinite
import Mathlib.Topology.MetricSpace.Sequences

/-!
# Sequential Fischer–Burmeister regularity
-/

open Bornology Filter InnerProductSpace Numlib.Optimization Set Topology

namespace Complementarity

variable {ι : Type*} [Fintype ι]

local notation "E" => EuclideanSpace ℝ ι

/-- A test vector has the strict opposite sign of the residual on its
support and vanishes on complementary coordinates. -/
def HasFischerBurmeisterSequentialSigns (r z : E) : Prop :=
  (∀ i, r i = 0 → z i = 0) ∧
    (∀ i, r i < 0 → 0 < z i) ∧ (∀ i, 0 < r i → z i < 0)

/-- The sequential regularity test (9.1.22)–(9.1.24). The limsup and
positive liminf conditions are stated by eventual bounds. In finite
dimension the positive coordinate limsup conclusion means that the
vector in the conclusion does not tend to zero. -/
def IsFischerBurmeisterSequentiallyRegular (F : E → E) (x : ℕ → E) : Prop :=
  ∀ (z v : ℕ → E) (zlim vlim : E),
    Tendsto z atTop (𝓝 zlim) → Tendsto v atTop (𝓝 vlim) →
    (∀ k, HasFischerBurmeisterSequentialSigns (fischerBurmeisterResidual F (x k)) (z k) ∧
      HasFischerBurmeisterSequentialSigns (fischerBurmeisterResidual F (x k)) (v k)) →
    (∀ (i : ι) (ε : ℝ), 0 < ε → ∀ᶠ k in atTop,
      z k i * ((fderiv ℝ F (x k)).adjoint (z k)) i ≤ ε) →
    (∃ δ > (0 : ℝ), ∀ᶠ k in atTop, δ ≤ ‖v k‖ + ‖z k‖) →
    ¬ Tendsto (fun k ↦ v k + (fderiv ℝ F (x k)).adjoint (z k)) atTop (𝓝 0)

private noncomputable def fbSignPattern (r : E) (i : ι) : Fin 3 :=
  if r i = 0 then 0 else if r i < 0 then 1 else 2

/-- Every nonsolution sequence in the set with fixed residual index
classes satisfies the sequential Fischer–Burmeister regularity test. -/
def IsFischerBurmeisterAsymptoticallyRegularOn (F : E → E) (W : Set E) : Prop :=
  ∀ x : ℕ → E, (∀ k, x k ∈ W) → (∀ k, ¬ IsNonlinearSolution F (x k)) →
    (∀ k, fbSignPattern (fischerBurmeisterResidual F (x k)) =
      fbSignPattern (fischerBurmeisterResidual F (x 0))) →
    IsFischerBurmeisterSequentiallyRegular F x

private noncomputable def firstFBWeightedResidual (F : E → E) (x : E) : E :=
  WithLp.toLp 2 fun i ↦ (fischerBurmeisterWeights (x i, F x i)).1 * fischerBurmeisterResidual F x i

private noncomputable def secondFBWeightedResidual (F : E → E) (x : E) : E :=
  WithLp.toLp 2 fun i ↦ (fischerBurmeisterWeights (x i, F x i)).2 * fischerBurmeisterResidual F x i

private theorem gradient_eq_weightedResiduals {F : E → E} {x : E}
    (hF : DifferentiableAt ℝ F x) :
    gradient (fischerBurmeisterMerit F) x =
      firstFBWeightedResidual F x + (fderiv ℝ F x).adjoint (secondFBWeightedResidual F x) := by
  apply (ext_iff_inner_right (𝕜 := ℝ)).mpr
  intro d
  rw [inner_gradient_left, inner_add_left, (fderiv ℝ F x).adjoint_inner_left,
    fischerBurmeisterMerit_fderiv_apply hF
      (fun i ↦ isFischerBurmeisterWeights_weights (x i, F x i)),
    PiLp.inner_apply, PiLp.inner_apply, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Real.inner_apply, firstFBWeightedResidual, secondFBWeightedResidual,
    fischerBurmeisterResidual_apply, WithLp.ofLp_toLp]
  ring

omit [Fintype ι] in
private theorem scaled_rows_same_sign {F : E → E} {x : E} {s : ℝ} (hs : 0 < s) :
    HasFischerBurmeisterSequentialSigns (fischerBurmeisterResidual F x)
        (s • firstFBWeightedResidual F x) ∧
      HasFischerBurmeisterSequentialSigns (fischerBurmeisterResidual F x)
        (s • secondFBWeightedResidual F x) := by
  let r := fischerBurmeisterResidual F x
  have h (i : ι) := isFischerBurmeisterWeights_weights (x i, F x i)
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · intro i hi
    change s * ((fischerBurmeisterWeights (x i, F x i)).1 * r i) = 0
    rw [hi, mul_zero, mul_zero]
  · exact fun i hi ↦ mul_pos hs (((h i).weighted_sign (Or.inl rfl)).1.mpr hi)
  · exact fun i hi ↦ mul_neg_of_pos_of_neg hs (((h i).weighted_sign (Or.inl rfl)).2.2.mpr hi)
  · intro i hi
    change s * ((fischerBurmeisterWeights (x i, F x i)).2 * r i) = 0
    rw [hi, mul_zero, mul_zero]
  · exact fun i hi ↦ mul_pos hs (((h i).weighted_sign (Or.inr rfl)).1.mpr hi)
  · exact fun i hi ↦ mul_neg_of_pos_of_neg hs (((h i).weighted_sign (Or.inr rfl)).2.2.mpr hi)

private theorem weightedRow_norm_bound (a : ι → ℝ) (r : E) (h : ∀ i, |a i| ≤ 2) :
    ‖WithLp.toLp 2 (fun i ↦ a i * r i)‖ ≤ 2 * ‖r‖ := by
  calc
    _ ≤ ‖(2 : ℝ) • r‖ := by
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
        EuclideanSpace.real_norm_sq_eq]
      apply Finset.sum_le_sum
      intro i _
      change (a i * r i) ^ 2 ≤ ((2 : ℝ) * r i) ^ 2
      apply sq_le_sq.mpr
      rw [abs_mul, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)]
      exact mul_le_mul_of_nonneg_right (h i) (abs_nonneg _)
    _ = _ := by simp [norm_smul]

private theorem scaled_rows_upper_bound (F : E → E) (x : E) (s : ℝ) :
    ‖s • firstFBWeightedResidual F x‖ ≤ 2 * ‖s • fischerBurmeisterResidual F x‖ ∧
      ‖s • secondFBWeightedResidual F x‖ ≤ 2 * ‖s • fischerBurmeisterResidual F x‖ := by
  let r := s • fischerBurmeisterResidual F x
  have h (i : ι) := (isFischerBurmeisterWeights_weights (x i, F x i)).bounds.2.2.1
  constructor
  · convert weightedRow_norm_bound (fun i ↦ (fischerBurmeisterWeights (x i, F x i)).1)
      r (fun i ↦ (le_max_left _ _).trans (h i)) using 2
    ext i
    simp only [firstFBWeightedResidual, PiLp.smul_apply, smul_eq_mul, r]
    ring
  · convert weightedRow_norm_bound (fun i ↦ (fischerBurmeisterWeights (x i, F x i)).2)
      r (fun i ↦ (le_max_right _ _).trans (h i)) using 2
    ext i
    simp only [secondFBWeightedResidual, PiLp.smul_apply, smul_eq_mul, r]
    ring

private theorem scaled_rows_lower_bound (F : E → E) (x : E) (s : ℝ) :
    (3 - 2 * √(2 : ℝ)) * ‖s • fischerBurmeisterResidual F x‖ ^ 2 ≤
      ‖s • firstFBWeightedResidual F x‖ ^ 2 + ‖s • secondFBWeightedResidual F x‖ ^ 2 := by
  simp only [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  let c := fischerBurmeisterWeights (x i, F x i)
  let r := fischerBurmeisterResidual F x i
  change (3 - 2 * √(2 : ℝ)) * (s * r) ^ 2 ≤ (s * (c.1 * r)) ^ 2 + (s * (c.2 * r)) ^ 2
  have h := mul_le_mul_of_nonneg_right
    (isFischerBurmeisterWeights_weights (x i, F x i)).bounds.2.2.2 (sq_nonneg (s * r))
  convert h using 1
  ring

/-- A scaled merit gradient cannot tend to zero along an asymptotically
regular sequence if the scaled residuals are bounded and bounded away
from zero. This is the compactness argument for the merit convergence
and residual error bound results. -/
theorem not_tendsto_scaledGradient_zero_of_asymptoticallyRegularOn
    {F : E → E} {W : Set E} (hR : IsFischerBurmeisterAsymptoticallyRegularOn F W)
    (hF : Differentiable ℝ F) {x : ℕ → E} {s : ℕ → ℝ} (hx : ∀ k, x k ∈ W)
    (hs : ∀ k, 0 < s k) {δ C : ℝ} (hδ : 0 < δ)
    (hlo : ∀ k, δ ≤ ‖s k • fischerBurmeisterResidual F (x k)‖)
    (hhi : ∀ k, ‖s k • fischerBurmeisterResidual F (x k)‖ ≤ C) :
    ¬ Tendsto (fun k ↦ s k • gradient (fischerBurmeisterMerit F) (x k)) atTop (𝓝 0) := by
  intro hg
  let R := fischerBurmeisterResidual F
  let v k := s k • firstFBWeightedResidual F (x k)
  let z k := s k • secondFBWeightedResidual F (x k)
  let pat k := fbSignPattern (R (x k))
  have hfreq : ∃ᶠ k in atTop, ∃ p : ι → Fin 3, pat k = p :=
    (Eventually.of_forall fun k ↦ ⟨pat k, rfl⟩).frequently
  obtain ⟨p, hp⟩ := frequently_exists.mp hfreq
  let S := {q : E × E | ‖q‖ ≤ 2 * C}
  have hB : IsBounded S := isBounded_iff_forall_norm_le.mpr ⟨2 * C, fun _ h ↦ h⟩
  have hEvt : ∃ᶠ k in atTop, (v k, z k) ∈ S ∧ pat k = p := hp.mono fun k hk ↦ by
    have h := scaled_rows_upper_bound F (x k) (s k)
    have hk' := mul_le_mul_of_nonneg_left (hhi k) (by norm_num : (0 : ℝ) ≤ 2)
    exact ⟨max_le (h.1.trans hk') (h.2.trans hk'), hk⟩
  obtain ⟨κ, hκ, hκP⟩ := exists_seq_forall_of_frequently hEvt
  obtain ⟨q, _, φ, hφ, hq⟩ := tendsto_subseq_of_bounded hB
    (fun k ↦ (hκP k).1)
  let τ := κ ∘ φ
  have hτ := hκ.comp hφ.tendsto_atTop
  let D k := fderiv ℝ F (x (τ k))
  have hv : Tendsto (v ∘ τ) atTop (𝓝 q.1) := continuous_fst.continuousAt.tendsto.comp hq
  have hz : Tendsto (z ∘ τ) atTop (𝓝 q.2) := continuous_snd.continuousAt.tendsto.comp hq
  have hSign k : pat (τ k) = p := (hκP (φ k)).2
  have hSub := hR (x ∘ τ) (fun k ↦ hx (τ k)) (fun k hk ↦ ?_) (fun k ↦ ?_)
  · have hsum : Tendsto (fun k ↦ v (τ k) + (D k).adjoint (z (τ k))) atTop (𝓝 0) := by
      apply (hg.comp hτ).congr
      intro k
      change s (τ k) • gradient (fischerBurmeisterMerit F) (x (τ k)) = _
      rw [gradient_eq_weightedResiduals (hF _), smul_add, map_smul]
    refine hSub (z ∘ τ) (v ∘ τ) q.2 q.1 hz hv
      (fun k ↦ (scaled_rows_same_sign (hs (τ k))).symm) ?_ ?_ hsum
    · intro j ε hε
      have hlim := ((PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) j).continuousAt.tendsto.comp hz).mul
        ((PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) j).continuousAt.tendsto.comp hsum)
      have hlim₀ : Tendsto
          (fun k ↦ z (τ k) j * (v (τ k) + (D k).adjoint (z (τ k))) j) atTop (𝓝 0) := by
        simpa only [Function.comp_apply, PiLp.zero_apply, mul_zero] using hlim
      have hh := hlim₀.eventually (gt_mem_nhds hε)
      filter_upwards [hh] with k hk
      obtain ⟨hz', hv'⟩ := (scaled_rows_same_sign (hs (τ k))).symm
      have hnonneg : 0 ≤ z (τ k) j * v (τ k) j := by
        rcases lt_trichotomy (R (x (τ k)) j) 0 with lt | eq | gt
        · exact mul_nonneg (hz'.2.1 j lt).le (hv'.2.1 j lt).le
        · rw [hz'.1 j eq, zero_mul]
        · exact mul_nonneg_of_nonpos_of_nonpos (hz'.2.2 j gt).le (hv'.2.2 j gt).le
      simp only [PiLp.add_apply, mul_add] at hk
      change z (τ k) j * ((D k).adjoint (z (τ k))) j ≤ ε
      linarith only [hnonneg, hk]
    · let a := 3 - 2 * √(2 : ℝ)
      have ha : 0 < a := by
        have h := (Real.sqrt_lt (by norm_num) (by norm_num : 0 ≤ (3 / 2 : ℝ))).mpr
          (by norm_num : (2 : ℝ) < (3 / 2) ^ 2)
        dsimp [a]
        linarith
      refine ⟨√a * δ, mul_pos (Real.sqrt_pos.mpr ha) hδ, Eventually.of_forall fun k ↦ ?_⟩
      change √a * δ ≤ ‖v (τ k)‖ + ‖z (τ k)‖
      apply (sq_le_sq₀ (by positivity) (add_nonneg (norm_nonneg _) (norm_nonneg _))).mp
      rw [mul_pow, Real.sq_sqrt ha.le]
      calc
        _ ≤ a * ‖s (τ k) • R (x (τ k))‖ ^ 2 := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ hδ.le (hlo (τ k)) 2) ha.le
        _ ≤ ‖v (τ k)‖ ^ 2 + ‖z (τ k)‖ ^ 2 := scaled_rows_lower_bound F _ _
        _ ≤ _ := by
          have h := mul_nonneg (norm_nonneg (v (τ k))) (norm_nonneg (z (τ k)))
          nlinarith only [h]
  · change IsNonlinearSolution F (x (τ k)) at hk
    have hh := (isNonlinearSolution_iff_fischerBurmeisterResidual_eq_zero F _).mp hk
    have hk' := hlo (τ k)
    rw [hh, smul_zero, norm_zero] at hk'
    exact hδ.not_ge hk'
  · exact (hSign k).trans (hSign 0).symm

/-- Asymptotic regularity bounds the gradient of the Fischer–Burmeister
merit below by a positive multiple of its residual on the set. -/
theorem exists_pos_normGradient_lowerBound_of_asymptoticallyRegularOn
    {F : E → E} {W : Set E} (hR : IsFischerBurmeisterAsymptoticallyRegularOn F W)
    (hF : Differentiable ℝ F) :
    ∃ δ > (0 : ℝ), ∀ x ∈ W,
      δ * ‖fischerBurmeisterResidual F x‖ ≤ ‖gradient (fischerBurmeisterMerit F) x‖ := by
  by_contra! h
  let t (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)
  have ht (k : ℕ) : 0 < t k := by dsimp [t]; positivity
  choose x hx hlt using fun k ↦ h (t k) (ht k)
  let r (k : ℕ) := fischerBurmeisterResidual F (x k)
  have hr (k : ℕ) : 0 < ‖r k‖ := by
    by_contra! hn
    have he := le_antisymm hn (norm_nonneg _)
    have hk := hlt k
    change ‖gradient (fischerBurmeisterMerit F) (x k)‖ < t k * ‖r k‖ at hk
    rw [he, mul_zero] at hk
    exact (norm_nonneg _).not_gt hk
  let s (k : ℕ) : ℝ := ‖r k‖⁻¹
  have hs (k : ℕ) : 0 < s k := inv_pos.mpr (hr k)
  have hnorm (k : ℕ) : ‖s k • r k‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (hs k).le]
    exact inv_mul_cancel₀ (hr k).ne'
  have hg : Tendsto (fun k ↦ s k • gradient (fischerBurmeisterMerit F) (x k)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have ht' : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht'
      (Eventually.of_forall fun _ ↦ norm_nonneg _) (Eventually.of_forall fun k ↦ ?_)
    rw [norm_smul, Real.norm_of_nonneg (hs k).le]
    have he := mul_le_mul_of_nonneg_left (hlt k).le (hs k).le
    change s k * ‖gradient (fischerBurmeisterMerit F) (x k)‖ ≤ s k * (t k * ‖r k‖) at he
    rwa [mul_left_comm, show s k * ‖r k‖ = 1 from inv_mul_cancel₀ (hr k).ne', mul_one] at he
  exact not_tendsto_scaledGradient_zero_of_asymptoticallyRegularOn hR hF hx hs zero_lt_one
    (fun k ↦ le_of_eq (hnorm k).symm) (fun k ↦ (hnorm k).le) hg

end Complementarity
