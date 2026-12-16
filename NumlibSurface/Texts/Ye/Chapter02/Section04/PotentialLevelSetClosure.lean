/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter02.Section04
import NumlibSurface.Texts.Ye.Chapter02.Section05

/-!
# Ye, Section 2.4: Potential level sets meet the solution set in their closure

The level sets of Theorem 2.13(iii) and Corollary 2.14(iii) of
[ye1997interior] are bounded by the complementarity-gap estimate.
Their closures contain solutions because central pairs achieve
arbitrarily small positive gaps within each level set.

## Deviations from the source

* **Theorem 2.13(iii)** (reading). The statement assumes $\rho > 0$ and that $A$ has full row
  rank. See `Ye.theorem_2_13_iii`.
-/

open Matrix Set
open scoped Matrix

namespace Ye

variable {m n : Type*} [Fintype m] [Fintype n]

omit [Fintype m] in
private theorem lpPotential_of_const_product [Nonempty n] (ρ : ℝ) {μ : ℝ} (hμ : 0 < μ)
    {x s : n → ℝ} (hc : ∀ j, x j * s j = μ) :
    lpPrimalDualPotential ρ x s =
      (Fintype.card n : ℝ) * Real.log (Fintype.card n) +
        ρ * Real.log ((Fintype.card n : ℝ) * μ) := by
  let N : ℝ := Fintype.card n
  have hN : 0 < N := by positivity
  have hgap : x ⬝ᵥ s = N * μ := by simp [dotProduct, hc, N, nsmul_eq_mul]
  rw [lpPrimalDualPotential, dualAnalyticPotential, hgap]
  simp only [hc, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [Real.log_mul hN.ne' hμ.ne']
  dsimp only [N]
  ring

omit [Fintype m] in
/-- A positive central parameter can make the gap arbitrarily small within any potential level. -/
theorem exists_small_central_product [Nonempty n] {ρ δ ε : ℝ}
    (hρ : 0 < ρ) (hε : 0 < ε) :
    ∃ μ > 0, (Fintype.card n : ℝ) * μ < ε ∧
      (Fintype.card n : ℝ) * Real.log (Fintype.card n) +
        ρ * Real.log ((Fintype.card n : ℝ) * μ) ≤ δ := by
  let N : ℝ := Fintype.card n
  let D := Real.exp ((δ - N * Real.log N) / ρ)
  let t := min (ε / 2) D
  have hN : 0 < N := by positivity
  have hD : 0 < D := Real.exp_pos _
  have ht : 0 < t := lt_min (by positivity) hD
  let μ := t / N
  have hμ : 0 < μ := div_pos ht hN
  have hmul : N * μ = t := by rw [show μ = t / N from rfl, mul_div_cancel₀ _ hN.ne']
  refine ⟨μ, hμ, ?_, ?_⟩
  · change N * μ < ε
    rw [hmul]
    exact (min_le_left _ _).trans_lt (by linarith only [hε])
  · change N * Real.log N + ρ * Real.log (N * μ) ≤ δ
    rw [hmul]
    have h := Real.log_le_log ht (min_le_right _ _ : t ≤ D)
    change Real.log t ≤ Real.log (Real.exp ((δ - N * Real.log N) / ρ)) at h
    rw [Real.log_exp, le_div_iff₀ hρ] at h
    linarith only [h]

/-- A nonnegative continuous gap with arbitrarily small values on a bounded
set attains zero on its closure in a proper metric space. -/
theorem exists_zero_gap_in_closure {E : Type*} [MetricSpace E] [ProperSpace E]
    {S : Set E} (hbounded : Bornology.IsBounded S) {g : E → ℝ} (hg : Continuous g)
    (hnn : ∀ p ∈ closure S, 0 ≤ g p)
    (hsmall : ∀ ε > 0, ∃ p ∈ S, g p < ε) :
    ∃ p ∈ closure S, g p = 0 := by
  obtain ⟨p, hp, _⟩ := hsmall 1 zero_lt_one
  have hc := Metric.isCompact_of_isClosed_isBounded isClosed_closure hbounded.closure
  obtain ⟨z, hz, hmin⟩ := hc.exists_isMinOn ⟨p, subset_closure hp⟩ hg.continuousOn
  refine ⟨z, hz, le_antisymm ?_ (hnn z hz)⟩
  by_contra! hpos
  obtain ⟨w, hw, hlt⟩ := hsmall (g z) hpos
  exact (not_lt_of_ge (isMinOn_iff.mp hmin w (subset_closure hw))) hlt

/-- **Theorem 2.13(iii)** of [ye1997interior]. Under strict primal and dual
feasibility, full row rank, and positive potential weight, each potential
level set is bounded and its closure contains a primal-dual optimal triple.

**Reading.** The source states the claim for every $\delta$ without further hypotheses. The
statement assumes strict primal and dual feasibility, $\rho > 0$, and that $A$ has full row rank,
the standing assumption of the source's LP theory, which makes the $y$-component bounded. -/
theorem theorem_2_13_iii [Nonempty n] {P : LinearProgram m n}
    (hA : Function.Injective P.Aᵀ.mulVec)
    (hp : P.primalInterior.Nonempty) (hd : P.dualInterior.Nonempty)
    {ρ : ℝ} (hρ : 0 < ρ) (δ : ℝ) :
    Bornology.IsBounded (lpPotentialLevelSet P ρ δ) ∧
      (closure (lpPotentialLevelSet P ρ δ) ∩ (P.primalOptimal ×ˢ P.dualOptimal)).Nonempty := by
  let S := lpPotentialLevelSet P ρ δ
  let D := Real.exp ((δ - Fintype.card n * Real.log (Fintype.card n)) / ρ)
  let g : ((n → ℝ) × ((m → ℝ) × (n → ℝ))) → ℝ := fun p ↦ p.1 ⬝ᵥ p.2.2
  have hbound : Bornology.IsBounded S := by
    obtain ⟨x₀, hx₀⟩ := hp
    obtain ⟨ys₀, hys₀⟩ := hd
    refine (isBounded_lpGapSublevel hx₀ hys₀ hA D).subset ?_
    rintro p ⟨hx, hys, hpot⟩
    refine ⟨hx.1, hys.1, ?_⟩
    refine (gap_le_exp_lpPrimalDualPotential hρ hx.2 hys.2).trans (Real.exp_le_exp.mpr ?_)
    exact div_le_div_of_nonneg_right (sub_le_sub_right hpot _) hρ.le
  have hfeas : closure S ⊆ P.primalFeasible ×ˢ P.dualFeasible := by
    apply (primalFeasible_isClosed P).prod (dualFeasible_isClosed P) |>.closure_subset_iff.mpr
    exact fun _ h ↦ ⟨h.1.1, h.2.1.1⟩
  have hg : Continuous g := by unfold g dotProduct; fun_prop
  have hnn (p) (h : p ∈ closure S) : 0 ≤ g p :=
    dotProduct_nonneg_of_nonneg (hfeas h).1.2 (hfeas h).2.2
  have hsmall (ε : ℝ) (hε : 0 < ε) : ∃ p ∈ S, g p < ε := by
    obtain ⟨μ, hμ, hgap, hpot⟩ := exists_small_central_product (n := n) (δ := δ) hρ hε
    obtain ⟨x, ys, hc⟩ := exists_isLPCentralPoint hμ hp hd
    have hlevel : lpPrimalDualPotential ρ x ys.2 ≤ δ := by
      rw [lpPotential_of_const_product ρ hμ hc.2.2.2]
      exact hpot
    refine ⟨(x, ys), ⟨hc.1, hc.2.1, hlevel⟩, ?_⟩
    change x ⬝ᵥ ys.2 < ε
    rwa [hc.dotProduct_eq]
  obtain ⟨⟨x, ys⟩, hxy, hzero⟩ := exists_zero_gap_in_closure hbound hg hnn hsmall
  obtain ⟨hx, hy⟩ := hfeas hxy
  have heq : P.primalObjective x = P.dualObjective ys := sub_eq_zero.mp
    ((LinearProgram.dualityGap_eq_dotProduct hx hy).trans hzero)
  refine ⟨hbound, ⟨(x, ys), hxy, ?_⟩⟩
  exact ⟨(LinearProgram.strong_duality_theorem_1_12 x).mpr ⟨hx, ys, hy, heq⟩,
    ⟨hy, isMaxOn_iff.mpr fun z hz ↦ heq ▸ LinearProgram.weak_duality_theorem_1_11 hx hz⟩⟩

omit [Fintype m] in
private theorem isClosed_lcpFeasiblePair (M : Matrix n n ℝ) (q : n → ℝ) :
    IsClosed {p : (n → ℝ) × (n → ℝ) | LinearComplementarityFeasible M q p.1 p.2} := by
  have hM : Continuous (fun x : n → ℝ ↦ M *ᵥ x + q) := by
    apply continuous_pi
    intro i
    change Continuous (fun x : n → ℝ ↦ (∑ j, M i j * x j) + q i)
    fun_prop
  exact (isClosed_eq continuous_snd (hM.comp continuous_fst)).inter
    ((isClosed_le continuous_const continuous_fst).inter
      (isClosed_le continuous_const continuous_snd))

omit [Fintype m] in
/-- **Corollary 2.14(iii)** of [ye1997interior]. For a strictly feasible
monotone linear complementarity problem with positive potential weight,
each potential level set is bounded and its closure contains a solution. -/
theorem corollary_2_14_iii [Nonempty n] {M : Matrix n n ℝ} {q : n → ℝ}
    (hM : ∀ d, 0 ≤ d ⬝ᵥ M *ᵥ d)
    (hfeas : ∃ x₀ s₀, LinearComplementarityFeasible M q x₀ s₀ ∧
      (∀ j, 0 < x₀ j) ∧ ∀ j, 0 < s₀ j) {ρ : ℝ} (hρ : 0 < ρ) (δ : ℝ) :
    Bornology.IsBounded (lcpPotentialLevelSet M q ρ δ) ∧
      (closure (lcpPotentialLevelSet M q ρ δ) ∩ lcpSolutionSet M q).Nonempty := by
  let S := lcpPotentialLevelSet M q ρ δ
  let D := Real.exp ((δ - Fintype.card n * Real.log (Fintype.card n)) / ρ)
  let g : ((n → ℝ) × (n → ℝ)) → ℝ := fun p ↦ p.1 ⬝ᵥ p.2
  obtain ⟨x₀, s₀, hp₀, hx₀, hs₀⟩ := hfeas
  let C := D + x₀ ⬝ᵥ s₀
  have hC : 0 ≤ C :=
    add_nonneg (Real.exp_nonneg _) (dotProduct_nonneg_of_nonneg hp₀.2.1 hp₀.2.2)
  have hbound : Bornology.IsBounded S := by
    refine (Metric.isBounded_iff_subset_closedBall 0).mpr
      ⟨max (∑ j, C / s₀ j) (∑ j, C / x₀ j), ?_⟩
    rintro ⟨x, s⟩ ⟨hf, hx, hs, hp⟩
    have hgap : x ⬝ᵥ s ≤ D := (gap_le_exp_lpPrimalDualPotential hρ hx hs).trans
      (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (sub_le_sub_right hp _) hρ.le))
    have hcross := (lcp_cross_dotProduct_le hM hf hp₀).trans (add_le_add_left hgap _)
    have hxgap : x ⬝ᵥ s₀ ≤ C := (le_add_of_nonneg_right
      (dotProduct_nonneg_of_nonneg hp₀.2.1 hf.2.2)).trans hcross
    have hsgap : s ⬝ᵥ x₀ ≤ C := by
      rw [dotProduct_comm]
      exact (le_add_of_nonneg_left
        (dotProduct_nonneg_of_nonneg hf.2.1 hp₀.2.2)).trans hcross
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
    exact max_le_max (norm_le_sum_div_of_dotProduct_le hC hf.2.1 hs₀ hxgap)
      (norm_le_sum_div_of_dotProduct_le hC hf.2.2 hx₀ hsgap)
  have hfeas' : closure S ⊆ {p | LinearComplementarityFeasible M q p.1 p.2} :=
    (isClosed_lcpFeasiblePair M q).closure_subset_iff.mpr fun _ hp ↦ hp.1
  have hg : Continuous g := by unfold g dotProduct; fun_prop
  have hnn (p) (hp : p ∈ closure S) : 0 ≤ g p :=
    dotProduct_nonneg_of_nonneg (hfeas' hp).2.1 (hfeas' hp).2.2
  have hsmall (ε : ℝ) (hε : 0 < ε) : ∃ p ∈ S, g p < ε := by
    obtain ⟨μ, hμ, hgap, hpot⟩ := exists_small_central_product (n := n) (δ := δ) hρ hε
    obtain ⟨⟨x, s⟩, hc⟩ :=
      (corollary_2_19_existsUnique hM ⟨x₀, s₀, hp₀, hx₀, hs₀⟩ hμ).exists
    have hlevel : lpPrimalDualPotential ρ x s ≤ δ := by
      rw [lpPotential_of_const_product ρ hμ hc.2.2.2.2]
      exact hpot
    have he : x ⬝ᵥ s = (Fintype.card n : ℝ) * μ := by
      simp [dotProduct, hc.2.2.2.2, nsmul_eq_mul]
    refine ⟨(x, s), ⟨hc.1, hc.2.1, hc.2.2.1, hlevel⟩, ?_⟩
    change x ⬝ᵥ s < ε
    rwa [he]
  obtain ⟨⟨x, s⟩, hxs, hzero⟩ := exists_zero_gap_in_closure hbound hg hnn hsmall
  have hf := hfeas' hxs
  refine ⟨hbound, ⟨(x, s), hxs, hf, fun j ↦ ?_⟩⟩
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun i (_ : i ∈ Finset.univ) ↦
    mul_nonneg (hf.2.1 i) (hf.2.2 i))).mp hzero j (Finset.mem_univ j)

end Ye
