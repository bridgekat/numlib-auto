/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.Calculus
import NumlibSurface.Texts.FacchineiPang.Chapter11.Section07.SmoothedMixed

/-!
# Homotopy backtracking for the smoothed implicit mixed problem
-/

open Set Filter
open scoped Topology InnerProductSpace

namespace FacchineiPang.Chapter11

variable {ι Z : Type*} [Fintype ι] [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]

local notation "V" => EuclideanSpace ℝ ι
local notation "W" => WithLp 2 (V × Z)
local notation "P" => V × V × Z

/-- Parameters in Algorithm 11.7.2 of [facchinei2003finite]. -/
structure HomotopyParameters where
  μ₀ : ℝ
  η : ℝ
  γ : ℝ
  γ' : ℝ
  ρ : ℝ
  ρ' : ℝ
  μ₀_pos : 0 < μ₀
  η_pos : 0 < η
  γ_range : γ ∈ Ioo 0 1
  γ'_range : γ' ∈ Ioo 0 1
  ρ_range : ρ ∈ Ioo 0 1
  ρ'_range : ρ' ∈ Ioo 0 1

/-- The run's ambient sublevel neighborhood in §11.7 of [facchinei2003finite]. -/
def homotopyNeighborhood (s : HomotopyParameters) (H : P → W) (p₀ : P) : Set P :=
  {p | ∃ μ ∈ Ioc (0 : ℝ) s.μ₀, ‖smoothedMixedResidual H μ p‖ ^ 2 ≤ ‖H p₀‖ ^ 2 + s.η * μ}

/-- The complementarity-only initialization condition in Algorithm 11.7.2. -/
def homotopyInitialData (s : HomotopyParameters) (p : P) : Prop :=
  ‖smoothedComplementarityResidual s.μ₀ p‖ ^ 2 ≤ s.η * s.μ₀

/-- The stopping test in Step 2 checks the unperturbed residual. -/
def homotopyTermination (H : P → W) (p : P) : Prop :=
  H p = 0 ∧ smoothedComplementarityResidual 0 p = 0

/-- Step 4 accepts a Newton trial by squared-residual sufficient decrease. -/
def homotopyNewtonAccepts (s : HomotopyParameters) (H : P → W) (p d : P) (μ : ℝ) (j : ℕ) : Prop :=
  ‖smoothedMixedResidual H μ (p + s.ρ ^ j • d)‖ ^ 2 ≤
    (1 - s.γ * s.ρ ^ j) * ‖smoothedMixedResidual H μ p‖ ^ 2

/-- Step 5 tests the residual at the proposed smaller smoothing parameter. -/
def homotopyParameterAccepts (s : HomotopyParameters) (H : P → W) (p₀ q : P) (μ : ℝ)
    (j : ℕ) : Prop :=
  ‖smoothedMixedResidual H ((1 - s.γ' * s.ρ' ^ j) * μ) q‖ ^ 2 ≤
    ‖H p₀‖ ^ 2 + (1 - s.γ' * s.ρ' ^ j) * s.η * μ

/-- One outer iteration, including the zero Newton residual branch
and both first-acceptable geometric searches. -/
def homotopyStep (s : HomotopyParameters) (H : P → W) (p₀ p q : P) (μ ν τ : ℝ) : Prop :=
  ¬ homotopyTermination H p ∧
    (∃ d : P, smoothedMixedResidual H μ p + fderiv ℝ (smoothedMixedResidual H μ) p d = 0 ∧
      ((smoothedMixedResidual H μ p = 0 ∧ τ = 0) ∨
        (smoothedMixedResidual H μ p ≠ 0 ∧
          ∃ j : ℕ, IsLeast {j | homotopyNewtonAccepts s H p d μ j} j ∧ τ = s.ρ ^ j)) ∧
      q = p + τ • d) ∧
    ∃ j : ℕ, IsLeast {j | homotopyParameterAccepts s H p₀ q μ j} j ∧
      ν = (1 - s.γ' * s.ρ' ^ j) * μ

/-- Algorithm 11.7.2 of [facchinei2003finite]. A stopping index
specifies a finite completed run, and `none` specifies an infinite run. -/
def algorithm_11_7_2 (s : HomotopyParameters) (H : P → W) (p : ℕ → P) (μ τ : ℕ → ℝ)
    (stop : Option ℕ) : Prop :=
  homotopyInitialData s (p 0) ∧ μ 0 = s.μ₀ ∧
    match stop with
    | none => ∀ k, homotopyStep s H (p 0) (p k) (p (k + 1)) (μ k) (μ (k + 1)) (τ k)
    | some n => homotopyTermination H (p n) ∧
        ∀ k < n, homotopyStep s H (p 0) (p k) (p (k + 1)) (μ k) (μ (k + 1)) (τ k)

private theorem homotopy_pow_mem {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1) (j : ℕ) :
    ρ ^ j ∈ Ioc (0 : ℝ) 1 :=
  ⟨pow_pos hρ.1 _, pow_le_one₀ hρ.1.le hρ.2.le⟩

private theorem homotopy_factor_mem (s : HomotopyParameters) (j : ℕ) :
    1 - s.γ' * s.ρ' ^ j ∈ Ioo (0 : ℝ) 1 := by
  have hj := homotopy_pow_mem s.ρ'_range j
  exact ⟨sub_pos.mpr ((mul_le_of_le_one_right s.γ'_range.1.le hj.2).trans_lt s.γ'_range.2),
    sub_lt_self _ (mul_pos s.γ'_range.1 hj.1)⟩

/-- A homotopy step supplies a Newton decrease and the next merit cap.
The effective step fraction is one in the zero-residual branch. -/
theorem homotopyStep_residual {s : HomotopyParameters} {H : P → W} {p₀ p q : P} {μ ν τ : ℝ}
    (hμ : 0 < μ) (h : homotopyStep s H p₀ p q μ ν τ) :
    let σ := if τ = 0 then 1 else τ
    σ ∈ Ioc (0 : ℝ) 1 ∧
      ‖smoothedMixedResidual H μ q‖ ^ 2 ≤
        (1 - s.γ * σ) * ‖smoothedMixedResidual H μ p‖ ^ 2 ∧
      ν ∈ Ioo (0 : ℝ) μ ∧ ‖smoothedMixedResidual H ν q‖ ^ 2 ≤ ‖H p₀‖ ^ 2 + s.η * ν := by
  obtain ⟨_, ⟨d, _, hτ, rfl⟩, j, hj, rfl⟩ := h
  have hf := homotopy_factor_mem s j
  have hn : (1 - s.γ' * s.ρ' ^ j) * μ ∈ Ioo (0 : ℝ) μ :=
    ⟨mul_pos hf.1 hμ, mul_lt_of_lt_one_left hμ hf.2⟩
  have ht : homotopyParameterAccepts s H p₀ (p + τ • d) μ j := hj.1
  unfold homotopyParameterAccepts at ht
  have hcap :
      ‖smoothedMixedResidual H ((1 - s.γ' * s.ρ' ^ j) * μ) (p + τ • d)‖ ^ 2 ≤
        ‖H p₀‖ ^ 2 + s.η * ((1 - s.γ' * s.ρ' ^ j) * μ) := by
    convert ht using 1
    ring
  rcases hτ with ⟨hz, rfl⟩ | ⟨_, k, hk, rfl⟩
  · simp only
    refine ⟨⟨zero_lt_one, le_rfl⟩, ?_, hn, hcap⟩
    simp [hz]
  · have hk' := homotopy_pow_mem s.ρ_range k
    have hdt : homotopyNewtonAccepts s H p d μ k := hk.1
    simpa only [ite_eq_right hk'.1.ne'] using ⟨hk', hdt, hn, hcap⟩

set_option maxHeartbeats 500000 in
-- The derivative calculation specializes both components of the smoothed residual.
/-- A nonzero residual with a Newton direction has an accepted
geometric sufficient-decrease trial. -/
theorem exists_homotopyNewtonIndex {s : HomotopyParameters} {H : P → W} {p d : P} {μ : ℝ}
    (hD : DifferentiableAt ℝ (smoothedMixedResidual H μ) p)
    (hr : smoothedMixedResidual H μ p ≠ 0)
    (hd : smoothedMixedResidual H μ p + fderiv ℝ (smoothedMixedResidual H μ) p d = 0) :
    ∃ j, IsLeast {j | homotopyNewtonAccepts s H p d μ j} j := by
  classical
  let F := smoothedMixedResidual H μ
  let M := ‖F p‖ ^ 2
  let f (t : ℝ) := ‖F (p + t • d)‖ ^ 2 - (1 - s.γ * t) * M
  have hM : 0 < M := sq_pos_of_pos (norm_pos_iff.mpr hr)
  have hh : fderiv ℝ F p d = -F p := eq_neg_of_add_eq_zero_right hd
  have ht : HasDerivAt (fun t : ℝ => p + t • d) d 0 := by
    simpa only [id_eq, one_smul] using (((hasDerivAt_id (0 : ℝ)).smul_const d).const_add p)
  have hF : HasDerivAt (fun t : ℝ => F (p + t • d)) (-F p) 0 := by
    have hg : HasFDerivAt F (fderiv ℝ F p) (p + (0 : ℝ) • d) := by
      simpa only [zero_smul, add_zero] using hD.hasFDerivAt
    simpa only [hh, Function.comp_def] using hg.comp_hasDerivAt 0 ht
  have hsq : HasDerivAt (fun t : ℝ => ‖F (p + t • d)‖ ^ 2) (-2 * M) 0 := by
    simpa only [zero_smul, add_zero, inner_neg_right, real_inner_self_eq_norm_sq,
      mul_neg, neg_mul, M] using hF.norm_sq
  have hlin : HasDerivAt (fun t : ℝ => (1 - s.γ * t) * M) (-s.γ * M) 0 := by
    simpa only [id_eq, mul_one] using
      ((((hasDerivAt_id (0 : ℝ)).const_mul s.γ).const_sub (1 : ℝ)).mul_const M)
  have hf : HasDerivAt f ((s.γ - 2) * M) 0 := by
    convert hsq.sub hlin using 1
    ring
  have hneg : (s.γ - 2) * M < 0 :=
    mul_neg_of_neg_of_pos (sub_neg.mpr (s.γ_range.2.trans (by norm_num))) hM
  have hf₀ : f 0 = 0 := by simp [f, M]
  have hpow : Tendsto (fun j : ℕ => s.ρ ^ j) atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨tendsto_pow_atTop_nhds_zero_of_lt_one s.ρ_range.1.le s.ρ_range.2,
        Eventually.of_forall (fun j => pow_pos s.ρ_range.1 j)⟩
  have hslope := (hf.tendsto_slope_zero_right.comp hpow).eventually (gt_mem_nhds hneg)
  obtain ⟨j, hj⟩ := hslope.exists
  have hj' : (s.ρ ^ j)⁻¹ * f (s.ρ ^ j) < 0 := by
    change (s.ρ ^ j)⁻¹ * (f (0 + s.ρ ^ j) - f 0) < 0 at hj
    rwa [zero_add, hf₀, sub_zero] at hj
  have hneg' : f (s.ρ ^ j) < 0 := neg_of_mul_neg_right hj' (inv_nonneg.mpr (pow_nonneg
    s.ρ_range.1.le _))
  have ha : homotopyNewtonAccepts s H p d μ j := le_of_lt (sub_neg.mp hneg')
  exact ⟨Nat.find ⟨j, ha⟩, Nat.find_spec ⟨j, ha⟩, fun _ hx => Nat.find_min' ⟨j, ha⟩ hx⟩

private noncomputable def homotopyThreshold (s : HomotopyParameters) (ι : Type*) [Fintype ι]
    (σ : ℝ) : ℝ :=
  (s.γ / s.γ') * (s.η * σ / ((2 + 2 * Real.sqrt 2) * Fintype.card ι + s.η))

private theorem homotopyThreshold_pos (s : HomotopyParameters) {σ : ℝ} (hσ : 0 < σ) :
    0 < homotopyThreshold s ι σ := by
  have hγ := s.γ_range.1
  have hγ' := s.γ'_range.1
  have hη := s.η_pos
  unfold homotopyThreshold
  positivity

omit [InnerProductSpace ℝ Z] in
/-- The corrected sufficient threshold for the parameter decrease test. -/
theorem homotopyParameterAccepts_of_le {s : HomotopyParameters} {H : P → W}
    {p₀ p q : P} {μ σ : ℝ} (hμ : 0 < μ) (hσ : σ ∈ Ioc (0 : ℝ) 1)
    (hcap : ‖smoothedMixedResidual H μ p‖ ^ 2 ≤ ‖H p₀‖ ^ 2 + s.η * μ)
    (hdec : ‖smoothedMixedResidual H μ q‖ ^ 2 ≤
      (1 - s.γ * σ) * ‖smoothedMixedResidual H μ p‖ ^ 2)
    {j : ℕ} (hj : s.ρ' ^ j ≤ homotopyThreshold s ι σ) :
    homotopyParameterAccepts s H p₀ q μ j := by
  let C : ℝ := (2 + 2 * Real.sqrt 2) * Fintype.card ι
  let θ := s.γ' * s.ρ' ^ j
  have hθ : 0 < θ := mul_pos s.γ'_range.1 (pow_pos s.ρ'_range.1 _)
  have hf : 0 < 1 - θ := (homotopy_factor_mem s j).1
  have hC : 0 ≤ C := by positivity
  have hCη : 0 < C + s.η := add_pos_of_nonneg_of_pos hC s.η_pos
  have hcoef : θ * (C + s.η) ≤ s.γ * σ * s.η := by
    apply (le_div_iff₀ hCη).mp
    have hj' := mul_le_mul_of_nonneg_left hj s.γ'_range.1.le
    convert hj' using 1
    change s.γ * σ * s.η / (C + s.η) = s.γ' * ((s.γ / s.γ') * (s.η * σ / (C + s.η)))
    field_simp [s.γ'_range.1.ne', hCη.ne']
  have hσγ : 0 ≤ 1 - s.γ * σ :=
    sub_nonneg.2 ((mul_le_of_le_one_right s.γ_range.1.le hσ.2).trans s.γ_range.2.le)
  have hB : 0 ≤ ‖H p₀‖ ^ 2 := sq_nonneg _
  have hbase :
      (1 - s.γ * σ) * ‖H p₀‖ ^ 2 ≤ ‖H p₀‖ ^ 2 :=
    mul_le_of_le_one_left hB (sub_le_self _ (mul_nonneg s.γ_range.1.le hσ.1.le))
  have hvar := (le_abs_self _).trans
    (abs_smoothedMixedResidual_sq_sub_le H (mul_nonneg hf.le hμ.le) hμ.le q)
  have hdiff : (1 - θ) * μ - μ = -(θ * μ) := by ring
  change ‖smoothedMixedResidual H ((1 - θ) * μ) q‖ ^ 2 - _ ≤ C * |(1 - θ) * μ - μ| at hvar
  rw [hdiff, abs_neg, abs_of_pos (mul_pos hθ hμ)] at hvar
  have hcap' := hdec.trans (mul_le_mul_of_nonneg_left hcap hσγ)
  have hcoef' := mul_le_mul_of_nonneg_right hcoef hμ.le
  change ‖smoothedMixedResidual H ((1 - θ) * μ) q‖ ^ 2 ≤
    ‖H p₀‖ ^ 2 + (1 - θ) * s.η * μ
  linarith only [hvar, hcap', hbase, hcoef']

omit [InnerProductSpace ℝ Z] in
/-- Corrected Lemma 11.7.5 of [facchinei2003finite]. The first accepted
parameter trial has a positive lower bound. The preceding rejected
trial provides the estimate whenever the first trial was insufficient. -/
theorem lemma_11_7_5_corrected {s : HomotopyParameters} {H : P → W}
    {p₀ p q : P} {μ σ : ℝ} (hμ : 0 < μ) (hσ : σ ∈ Ioc (0 : ℝ) 1)
    (hcap : ‖smoothedMixedResidual H μ p‖ ^ 2 ≤ ‖H p₀‖ ^ 2 + s.η * μ)
    (hdec : ‖smoothedMixedResidual H μ q‖ ^ 2 ≤
      (1 - s.γ * σ) * ‖smoothedMixedResidual H μ p‖ ^ 2)
    {j : ℕ} (hj : IsLeast {j | homotopyParameterAccepts s H p₀ q μ j} j) :
    s.ρ' * min 1 ((s.γ / s.γ') * (s.η * σ / ((2 + 2 * Real.sqrt 2) * Fintype.card ι + s.η))) ≤
      s.ρ' ^ j := by
  change s.ρ' * min 1 (homotopyThreshold s ι σ) ≤ s.ρ' ^ j
  cases j with
  | zero =>
    rw [pow_zero]
    exact (mul_le_mul_of_nonneg_left (min_le_left _ _) s.ρ'_range.1.le).trans
      (by simpa only [mul_one] using s.ρ'_range.2.le)
  | succ j =>
    have hp : ¬ homotopyParameterAccepts s H p₀ q μ j :=
      fun he => (Nat.not_succ_le_self j) (hj.2 he)
    have ht : homotopyThreshold s ι σ < s.ρ' ^ j :=
      lt_of_not_ge (fun he => hp (homotopyParameterAccepts_of_le hμ hσ hcap hdec he))
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_left ((min_le_right _ _).trans ht.le) s.ρ'_range.1.le

/-- An invertible derivative at a nonterminal feasible homotopy state
gives a defined iteration of Algorithm 11.7.2. -/
theorem exists_homotopyStep {s : HomotopyParameters} {H : P → W} {p₀ p : P} {μ : ℝ}
    (hμ : 0 < μ) (hterm : ¬ homotopyTermination H p)
    (hcap : ‖smoothedMixedResidual H μ p‖ ^ 2 ≤ ‖H p₀‖ ^ 2 + s.η * μ)
    (A : P ≃L[ℝ] WithLp 2 (V × W))
    (hA : HasFDerivAt (smoothedMixedResidual H μ) A.toContinuousLinearMap p) :
    ∃ q ν τ, homotopyStep s H p₀ p q μ ν τ := by
  classical
  let d := A.symm (-smoothedMixedResidual H μ p)
  have hd : smoothedMixedResidual H μ p + fderiv ℝ (smoothedMixedResidual H μ) p d = 0 := by
    rw [hA.fderiv]
    change smoothedMixedResidual H μ p + A (A.symm (-smoothedMixedResidual H μ p)) = 0
    rw [A.apply_symm_apply, add_neg_cancel]
  have finish {τ σ : ℝ} (hσ : σ ∈ Ioc (0 : ℝ) 1)
      (ht : (smoothedMixedResidual H μ p = 0 ∧ τ = 0) ∨
        (smoothedMixedResidual H μ p ≠ 0 ∧
          ∃ j : ℕ, IsLeast {j | homotopyNewtonAccepts s H p d μ j} j ∧ τ = s.ρ ^ j))
      (hdec : ‖smoothedMixedResidual H μ (p + τ • d)‖ ^ 2 ≤
        (1 - s.γ * σ) * ‖smoothedMixedResidual H μ p‖ ^ 2) :
      ∃ ν, homotopyStep s H p₀ p (p + τ • d) μ ν τ := by
    have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one s.ρ'_range.1.le s.ρ'_range.2
    obtain ⟨k, hk⟩ := (hpow.eventually (ge_mem_nhds (homotopyThreshold_pos (ι := ι) s hσ.1))).exists
    have he : ∃ j, homotopyParameterAccepts s H p₀ (p + τ • d) μ j :=
      ⟨k, homotopyParameterAccepts_of_le hμ hσ hcap hdec hk⟩
    exact ⟨_, hterm, ⟨d, hd, ht, rfl⟩,
      Nat.find he, ⟨Nat.find_spec he, fun _ hx => Nat.find_min' he hx⟩, rfl⟩
  by_cases hz : smoothedMixedResidual H μ p = 0
  · obtain ⟨ν, hν⟩ := finish (τ := 0) (σ := 1) ⟨zero_lt_one, le_rfl⟩ (Or.inl ⟨hz, rfl⟩)
      (by simp [hz])
    exact ⟨_, ν, 0, hν⟩
  · obtain ⟨j, hj⟩ := exists_homotopyNewtonIndex hA.differentiableAt hz hd
    obtain ⟨ν, hν⟩ := finish (homotopy_pow_mem s.ρ_range j) (Or.inr ⟨hz, j, hj, rfl⟩) hj.1
    exact ⟨_, ν, _, hν⟩

/-- Theorem 11.7.6(b) of [facchinei2003finite]. Boundedness of the
initial homotopy neighborhood bounds every iterate of an infinite run. -/
theorem theorem_11_7_6_b {s : HomotopyParameters} {H : P → W} {p : ℕ → P} {μ τ : ℕ → ℝ}
    (h : algorithm_11_7_2 s H p μ τ none)
    (hB : Bornology.IsBounded (homotopyNeighborhood s H (p 0))) :
    Bornology.IsBounded (range p) := by
  obtain ⟨hinit, hμ, hstep⟩ := h
  have hm (k : ℕ) : μ k ∈ Ioc (0 : ℝ) s.μ₀ ∧
      ‖smoothedMixedResidual H (μ k) (p k)‖ ^ 2 ≤ ‖H (p 0)‖ ^ 2 + s.η * μ k := by
    induction k with
    | zero =>
      rw [hμ]
      refine ⟨⟨s.μ₀_pos, le_rfl⟩, ?_⟩
      unfold homotopyInitialData at hinit
      unfold smoothedMixedResidual
      rw [WithLp.prod_norm_sq_eq_of_L2]
      change ‖smoothedComplementarityResidual s.μ₀ (p 0)‖ ^ 2 + ‖H (p 0)‖ ^ 2 ≤ _
      linarith only [hinit]
    | succ k ih =>
      have he := homotopyStep_residual ih.1.1 (hstep k)
      exact ⟨⟨he.2.2.1.1, he.2.2.1.2.le.trans ih.1.2⟩, he.2.2.2⟩
  apply hB.subset
  rintro _ ⟨k, rfl⟩
  exact ⟨μ k, (hm k).1, (hm k).2⟩

end FacchineiPang.Chapter11
