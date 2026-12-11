/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import NumlibSurface.Texts.FacchineiPang.Chapter11.Section06.CentralSteps
import NumlibSurface.Texts.FacchineiPang.Chapter11.Section06.SafeStep

/-!
# The Ralph–Wright interior-point algorithm
-/

open Set Filter Complementarity Complementarity.InteriorPoint
open scoped Topology

namespace FacchineiPang.Chapter11

/-- The data of Algorithm 11.6.3 of [facchinei2003finite]. -/
structure RalphWrightParameters where
  δmin : ℝ
  δmax : ℝ
  σsafe : ℝ
  relax : ℝ
  γfast : ℝ
  γsafe : ℝ
  ρ : ℝ
  ηmin : ℝ
  δmin_pos : 0 < δmin
  δmin_lt_δmax : δmin < δmax
  δmax_lt_half : δmax < 1 / 2
  σsafe_range : σsafe ∈ Ioo (0 : ℝ) (1 / 2)
  relax_range : relax ∈ Ioo (0 : ℝ) (1 / 2)
  γfast_range : γfast ∈ Ioo (0 : ℝ) 1
  γsafe_range : γsafe ∈ Ioo (0 : ℝ) 1
  ρ_range : ρ ∈ Ioo (0 : ℝ) 1
  ηmin_pos : 0 < ηmin

namespace RalphWrightParameters

/-- Centrality after `t` successful fast steps. -/
noncomputable def centrality (s : RalphWrightParameters) (t : ℕ) : ℝ :=
  s.δmin + s.relax ^ t * (s.δmax - s.δmin)

/-- The upper residual factor after `t` successful fast steps.
The multiplier is applied to the current factor, in agreement with
the product formula following the printed algorithm. -/
noncomputable def residualFactor (s : RalphWrightParameters) (t : ℕ) : ℝ :=
  s.ηmin * ∏ j ∈ Finset.range t, (1 + s.relax ^ (j + 1))

/-- The uniform upper residual factor used in the source. -/
noncomputable def residualMaximum (s : RalphWrightParameters) : ℝ :=
  s.ηmin * Real.exp (3 / 2)

/-- The centrality parameter remains between its prescribed bounds. -/
theorem centrality_bounds (s : RalphWrightParameters) (t : ℕ) :
    s.δmin ≤ s.centrality t ∧ s.centrality t ≤ s.δmax := by
  have hd : 0 < s.δmax - s.δmin := sub_pos.mpr s.δmin_lt_δmax
  have hr := pow_le_one₀ s.relax_range.1.le (s.relax_range.2.le.trans (by norm_num : (1/2 : ℝ) ≤ 1))
    (n := t)
  unfold centrality
  constructor
  · exact le_add_of_nonneg_right
      (mul_nonneg (pow_nonneg s.relax_range.1.le _) hd.le)
  · have h := mul_le_mul_of_nonneg_right hr hd.le
    linarith only [h]

/-- A fast step strictly relaxes the centrality lower bound. -/
theorem centrality_succ_lt (s : RalphWrightParameters) (t : ℕ) :
    s.centrality (t + 1) < s.centrality t := by
  have h := mul_lt_mul_of_pos_left
    (s.relax_range.2.trans (by norm_num : (1/2 : ℝ) < 1))
    (pow_pos s.relax_range.1 _ : 0 < s.relax ^ t)
  unfold centrality
  rw [pow_succ]
  exact add_lt_add_right (mul_lt_mul_of_pos_right (by simpa only [mul_one] using h)
    (sub_pos.mpr s.δmin_lt_δmax)) _

/-- The residual factor is at least its initial value and at most the
uniform exponential bound. -/
theorem residualFactor_bounds (s : RalphWrightParameters) (t : ℕ) :
    s.ηmin ≤ s.residualFactor t ∧ s.residualFactor t ≤ s.residualMaximum := by
  have hr (j : ℕ) : 0 ≤ s.relax ^ (j + 1) := pow_nonneg s.relax_range.1.le _
  have hsum : ∑ j ∈ Finset.range t, s.relax ^ (j + 1) ≤ 1 := by
    have h₂ : ∑ j ∈ Finset.range t, (1 / 2 : ℝ) ^ (j + 1) = 1 - (1 / 2 : ℝ) ^ t := by
      induction t with
      | zero => norm_num
      | succ t ht => rw [Finset.sum_range_succ, ht, pow_succ]; ring
    have h₁ : ∑ j ∈ Finset.range t, s.relax ^ (j + 1) ≤
        ∑ j ∈ Finset.range t, (1 / 2 : ℝ) ^ (j + 1) :=
      Finset.sum_le_sum (fun j _ => pow_le_pow_left₀ s.relax_range.1.le s.relax_range.2.le _)
    rw [h₂] at h₁
    exact h₁.trans (sub_le_self _ (pow_nonneg (by norm_num) _))
  constructor
  · have h := Finset.one_le_prod₀ (s := Finset.range t) (fun j _ => le_add_of_nonneg_right (hr j))
    unfold residualFactor
    exact (mul_one s.ηmin).symm.le.trans (mul_le_mul_of_nonneg_left h s.ηmin_pos.le)
  · unfold residualFactor residualMaximum
    apply mul_le_mul_of_nonneg_left _ s.ηmin_pos.le
    exact (Real.prod_one_add_le_exp_sum _ hr).trans
      (Real.exp_le_exp.mpr (hsum.trans (by norm_num)))

/-- A successful fast step strictly increases the allowed residual factor. -/
theorem residualFactor_lt_succ (s : RalphWrightParameters) (t : ℕ) :
    s.residualFactor t < s.residualFactor (t + 1) := by
  have hpos : 0 < s.residualFactor t := s.ηmin_pos.trans_le (s.residualFactor_bounds t).1
  have he : s.residualFactor (t + 1) =
      s.residualFactor t * (1 + s.relax ^ (t + 1)) := by
    unfold residualFactor
    rw [Finset.prod_range_succ, mul_assoc]
  rw [he]
  exact lt_mul_of_one_lt_right hpos (lt_add_of_pos_right _ (pow_pos s.relax_range.1 _))

end RalphWrightParameters

variable {ι Z : Type*} [Fintype ι] [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]

local notation "V" => EuclideanSpace ℝ ι
local notation "W" => WithLp 2 (V × Z)
local notation "P" => V × V × Z
local notation "I" => interior (domain ι Z)

/-- The initial fast trial size in Algorithm 11.6.3. -/
noncomputable def ralphWrightFastInitialStep (s : RalphWrightParameters) (p : P) (t : ℕ) : ℝ :=
  1 - Real.sqrt (averageComplementarity p) / s.relax ^ t

/-- The fast backtracking test uses the parameters after one relaxation. -/
def ralphWrightFastAccepts (s : RalphWrightParameters) (H : P → W)
    (p d : P) (t i : ℕ) : Prop :=
  InCentralNeighborhood H (s.centrality (t + 1)) (s.residualFactor (t + 1))
    (p + (ralphWrightFastInitialStep s p t * s.ρ ^ i) • d)

/-- The safe backtracking test preserves the current central neighborhood
and demands sufficient decrease of average complementarity. -/
def ralphWrightSafeAccepts (s : RalphWrightParameters) (H : P → W)
    (p d : P) (t i : ℕ) : Prop :=
  let τ := s.ρ ^ i
  InCentralNeighborhood H (s.centrality t) (s.residualFactor t) (p + τ • d) ∧
    averageComplementarity (p + τ • d) ≤
      (1 - τ * s.γsafe * (1 - s.σsafe)) * averageComplementarity p

/-- One transition of Algorithm 11.6.3. The fast search is skipped when
its initial trial size is nonpositive. An unsuccessful fast decrease
triggers the safe backtracking step. -/
def ralphWrightStep (s : RalphWrightParameters) (H : P → W)
    (p q : P) (t u : ℕ) : Prop :=
  ∃ d τ, equation_11_5_2 H p d 0 ∧
    ((ralphWrightFastInitialStep s p t ≤ 0 ∧ τ = 0) ∨
      (0 < ralphWrightFastInitialStep s p t ∧ ∃ i,
        IsLeast {j | ralphWrightFastAccepts s H p d t j} i ∧
        τ = ralphWrightFastInitialStep s p t * s.ρ ^ i)) ∧
    ((averageComplementarity (p + τ • d) ≤ s.γfast * averageComplementarity p ∧
        q = p + τ • d ∧ u = t + 1 ∧
        InCentralNeighborhood H (s.centrality u) (s.residualFactor u) q) ∨
      (s.γfast * averageComplementarity p < averageComplementarity (p + τ • d) ∧
        u = t ∧ ∃ d' i', equation_11_5_2 H p d' s.σsafe ∧
          IsLeast {j | ralphWrightSafeAccepts s H p d' t j} i' ∧ q = p + (s.ρ ^ i') • d'))

/-- Algorithm 11.6.3 of [facchinei2003finite], for an infinite run and
with the multiplicative residual relaxation used in the subsequent proof. -/
def algorithm_11_6_3 (s : RalphWrightParameters) (H : P → W) (p : ℕ → P) : Prop :=
  InCentralNeighborhood H s.δmax s.ηmin (p 0) ∧
    ∃ t : ℕ → ℕ, t 0 = 0 ∧ ∀ k, ralphWrightStep s H (p k) (p (k + 1)) (t k) (t (k + 1))

private theorem ralphWrightStep.central {s : RalphWrightParameters} {H : P → W}
    {p q : P} {t u : ℕ} (h : ralphWrightStep s H p q t u) :
    InCentralNeighborhood H (s.centrality u) (s.residualFactor u) q := by
  obtain ⟨d, τ, _, _, h | h⟩ := h
  · exact h.2.2.2
  · obtain ⟨_, rfl, d, i, _, hi, rfl⟩ := h
    exact hi.1.1

/-- Each iterate meets the current central neighborhood, using the
fast-step count associated with the run. -/
theorem algorithm_11_6_3_inCentralNeighborhood {s : RalphWrightParameters} {H : P → W}
    {p : ℕ → P} (h : algorithm_11_6_3 s H p) :
    ∃ t : ℕ → ℕ, t 0 = 0 ∧ (∀ k, ralphWrightStep s H (p k) (p (k + 1)) (t k) (t (k + 1))) ∧
      ∀ k, InCentralNeighborhood H (s.centrality (t k)) (s.residualFactor (t k)) (p k) := by
  obtain ⟨h₀, t, ht, hstep⟩ := h
  refine ⟨t, ht, hstep, ?_⟩
  intro k
  cases k with
  | zero =>
    simpa [ht, RalphWrightParameters.centrality, RalphWrightParameters.residualFactor] using h₀
  | succ k => exact (hstep k).central

/-- At a positive point, the mixed P₀ derivative makes the centered
augmented derivative an invertible operator. -/
theorem exists_equiv_fderiv_interiorMap_of_mixedPZero [FiniteDimensional ℝ Z] {H : P → W} {p : P}
    (hp : p ∈ I) (hH : DifferentiableAt ℝ H p)
    (hP : IsMixedPZero (firstBlock (fderiv ℝ H p).toLinearMap)
      (secondBlock (fderiv ℝ H p).toLinearMap) (freeBlock (fderiv ℝ H p).toLinearMap)) :
    ∃ A : P ≃L[ℝ] V × W, fderiv ℝ (interiorMap H) p = A.toContinuousLinearMap := by
  let J := (productDerivative p).prod (fderiv ℝ H p)
  have hinj : Function.Injective J := injective_productDerivative_prod_of_isMixedPZero hp hP
  let e : P ≃ₗ[ℝ] V × W := (LinearEquiv.refl ℝ V).prodCongr
    (WithLp.linearEquiv 2 ℝ (V × Z)).symm
  let A := ((LinearEquiv.ofInjectiveEndo (e.symm.toLinearMap.comp J.toLinearMap)
    (e.symm.injective.comp hinj)).trans e).toContinuousLinearEquiv
  refine ⟨A, (hasFDerivAt_interiorMap hH.hasFDerivAt).fderiv.trans ?_⟩
  apply ContinuousLinearMap.ext
  intro d
  change J d = e (e.symm (J d))
  exact (e.apply_symm_apply _).symm

private theorem exists_centeredDirection {H : P → W} {p : P}
    (hH : DifferentiableAt ℝ H p) (A : P ≃L[ℝ] V × W)
    (hA : fderiv ℝ (interiorMap H) p = A.toContinuousLinearMap) (σ : ℝ) :
    ∃ d, equation_11_5_2 H p d σ := by
  let b : V × W := (WithLp.toLp 2 (fun _ => σ * averageComplementarity p), 0) - interiorMap H p
  let d := A.symm b
  have hD := (hasFDerivAt_interiorMap hH.hasFDerivAt).fderiv
  have hF : ((productDerivative p).prod (fderiv ℝ H p)) d = b := by
    rw [← hD, hA]
    exact A.apply_symm_apply b
  refine ⟨d, ?_, ?_⟩
  · intro j
    have he := congrArg (fun v : V × W => v.1 j) hF
    change productDerivative p d j = σ * averageComplementarity p - p.1 j * p.2.1 j at he
    rw [productDerivative_apply] at he
    linarith only [he]
  · have he := congrArg Prod.snd hF
    change fderiv ℝ H p d = 0 - H p at he
    rw [he, zero_sub, add_neg_cancel]

private theorem exists_geometricStep_le {ρ a b : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1)
    (ha : 0 < a) (hb : 0 < b) : ∃ j : ℕ, a * ρ ^ j ∈ Ioc (0 : ℝ) b := by
  have hlim : Tendsto (fun j : ℕ => a * ρ ^ j) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_norm_lt_one
        (by simpa only [Real.norm_eq_abs, abs_of_pos hρ.1] using hρ.2)).const_mul a
  obtain ⟨j, hj⟩ := (hlim.eventually (ge_mem_nhds hb)).exists
  exact ⟨j, mul_pos ha (pow_pos hρ.1 _), hj⟩

set_option maxHeartbeats 750000 in
-- Each branch combines a centered linear solve with a least accepted index.
/-- At every central iterate with invertible derivative, the corrected
fast search and the safe fallback are well-defined. -/
theorem exists_ralphWrightStep [Nonempty ι] {s : RalphWrightParameters} {H : P → W}
    (hH : ContDiffOn ℝ 1 H I) {p : P} {t : ℕ}
    (hp : InCentralNeighborhood H (s.centrality t) (s.residualFactor t) p)
    (A : P ≃L[ℝ] V × W) (hA : fderiv ℝ (interiorMap H) p = A.toContinuousLinearMap) :
    ∃ q u, ralphWrightStep s H p q t u := by
  classical
  have hHd := (hH.contDiffAt (isOpen_interior.mem_nhds hp.1)).differentiableAt_one
  have hμ := averageComplementarity_pos hp.1
  obtain ⟨d, hd⟩ := exists_centeredDirection hHd A hA 0
  have hfast : ∃ τ, ((ralphWrightFastInitialStep s p t ≤ 0 ∧ τ = 0) ∨
      (0 < ralphWrightFastInitialStep s p t ∧ ∃ i,
        IsLeast {j | ralphWrightFastAccepts s H p d t j} i ∧
        τ = ralphWrightFastInitialStep s p t * s.ρ ^ i)) := by
    by_cases hξ : 0 < ralphWrightFastInitialStep s p t
    · obtain ⟨b, hb, hq⟩ := lemma_11_6_2 d hHd.continuousAt hp
        (s.centrality_succ_lt t) (s.residualFactor_lt_succ t)
      obtain ⟨j, hj⟩ := exists_geometricStep_le s.ρ_range hξ hb.1
      have hex : ∃ j, ralphWrightFastAccepts s H p d t j := ⟨j, hq _ ⟨hj.1.le, hj.2⟩⟩
      exact ⟨_, Or.inr ⟨hξ, Nat.find hex,
        ⟨Nat.find_spec hex, fun _ h => Nat.find_min' hex h⟩, rfl⟩⟩
    · exact ⟨0, Or.inl ⟨le_of_not_gt hξ, rfl⟩⟩
  obtain ⟨τ, hτ⟩ := hfast
  by_cases hdec : averageComplementarity (p + τ • d) ≤ s.γfast * averageComplementarity p
  · have hcenter : InCentralNeighborhood H (s.centrality (t + 1)) (s.residualFactor (t + 1))
        (p + τ • d) := by
      rcases hτ with ⟨_, rfl⟩ | ⟨_, i, hi, rfl⟩
      · simp only [zero_smul, add_zero] at hdec
        exact ((mul_lt_of_lt_one_left hμ s.γfast_range.2).not_ge hdec).elim
      · exact hi.1
    exact ⟨p + τ • d, t + 1, d, τ, hd, hτ, Or.inl ⟨hdec, rfl, rfl, hcenter⟩⟩
  · obtain ⟨d', hd'⟩ := exists_centeredDirection hHd A hA s.σsafe
    have hσ : s.σsafe ∈ Ioo (0 : ℝ) 1 :=
      ⟨s.σsafe_range.1, s.σsafe_range.2.trans (by norm_num)⟩
    obtain ⟨N, _, hpN, b, hb, hstep⟩ := lemma_11_6_1_of_uniform_margins
      hH hp.1 A hA hσ s.γsafe_range (s.δmax_lt_half.trans (by norm_num)) s.ηmin_pos
    have htest := hstep p hpN (s.δmin_pos.le.trans (s.centrality_bounds t).1)
      (s.centrality_bounds t).2 (s.residualFactor_bounds t).1 hp d' hd'
    obtain ⟨j, hj⟩ := exists_geometricStep_le s.ρ_range one_pos hb.1
    rw [one_mul] at hj
    have hex : ∃ j, ralphWrightSafeAccepts s H p d' t j := ⟨j, htest _ ⟨hj.1.le, hj.2⟩⟩
    exact ⟨p + (s.ρ ^ Nat.find hex) • d', t, d, τ, hd, hτ,
      Or.inr ⟨lt_of_not_ge hdec, rfl, d', Nat.find hex, hd',
        ⟨Nat.find_spec hex, fun _ h => Nat.find_min' hex h⟩, rfl⟩⟩

/-- A run can be continued indefinitely when the mixed P₀ condition
holds throughout the prescribed central region. -/
theorem exists_algorithm_11_6_3 [Nonempty ι] [FiniteDimensional ℝ Z]
    {s : RalphWrightParameters} {H : P → W} (hH : ContDiffOn ℝ 1 H I)
    (hP : ∀ p, InCentralNeighborhood H s.δmin s.residualMaximum p →
      IsMixedPZero (firstBlock (fderiv ℝ H p).toLinearMap)
        (secondBlock (fderiv ℝ H p).toLinearMap) (freeBlock (fderiv ℝ H p).toLinearMap))
    {p₀ : P} (hp₀ : InCentralNeighborhood H s.δmax s.ηmin p₀) :
    ∃ p : ℕ → P, p 0 = p₀ ∧ algorithm_11_6_3 s H p := by
  classical
  let Q := {u : P × ℕ // InCentralNeighborhood H (s.centrality u.2) (s.residualFactor u.2) u.1}
  have hex (u : Q) : ∃ v : Q, ralphWrightStep s H u.1.1 v.1.1 u.1.2 v.1.2 := by
    have hΩ : InCentralNeighborhood H s.δmin s.residualMaximum u.1.1 := by
      have hm := (averageComplementarity_pos u.2.1).le
      exact ⟨u.2.1, fun j => (mul_le_mul_of_nonneg_right
        (s.centrality_bounds _).1 hm).trans (u.2.2.1 j),
        u.2.2.2.trans (mul_le_mul_of_nonneg_right (s.residualFactor_bounds _).2 hm)⟩
    obtain ⟨A, hA⟩ := exists_equiv_fderiv_interiorMap_of_mixedPZero u.2.1
      (hH.contDiffAt (isOpen_interior.mem_nhds u.2.1)).differentiableAt_one (hP _ hΩ)
    obtain ⟨p, t, h⟩ := exists_ralphWrightStep hH u.2 A hA
    exact ⟨⟨(p, t), h.central⟩, h⟩
  let next (u : Q) : Q := (hex u).choose
  have hnext (u : Q) := (hex u).choose_spec
  let q₀ : Q := ⟨(p₀, 0), by
    simpa [RalphWrightParameters.centrality, RalphWrightParameters.residualFactor] using hp₀⟩
  let q : ℕ → Q := Nat.rec q₀ (fun _ u => next u)
  let p (k : ℕ) := (q k).1.1
  let t (k : ℕ) := (q k).1.2
  exact ⟨p, rfl, hp₀, t, rfl, fun k => hnext (q k)⟩

end FacchineiPang.Chapter11
