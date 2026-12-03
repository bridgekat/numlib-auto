/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Gap.DGapCoercivity
import Numlib.Topology.Order.SummableDescent

/-!
# The D-gap algorithm for a bounded feasible set
-/

open Bornology Filter Set Topology

namespace DGap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] {K : Set E} {F : E → E} {a b c : ℝ} {x : ℕ → E}

local notation "V" => value K LinearMap.id F

/-- The infinite terminal inner run keeps the weights fixed and passes the
strict gradient-to-merit continuation test at every iteration. -/
structure BoundedGapTerminalRun (K : Set E) (F : E → E) (a b c : ℝ) (x : ℕ → E) : Prop where
  descent : ∀ k, value K LinearMap.id F a b (x (k + 1)) ≤ value K LinearMap.id F a b (x k)
  continues : ∀ k, let θ := value K LinearMap.id F a b
    c * θ (x k) < (b - a) * ‖gradient θ (x k)‖

/-- An infinite outer run of the bounded-set D-gap algorithm. Each inner phase
descends until the first weight-update test succeeds, then the next weights satisfy
the bounds and the normalized merit comparison. -/
structure BoundedGapOuterRun (K : Set E) (F : E → E) (c : ℝ)
    (a b η : ℕ → ℝ) (x : ℕ → E) (inner : ℕ → ℕ → E) (stop : ℕ → ℕ) : Prop where
  initialWeights : 0 < a 0 ∧ a 0 < b 0
  initialPoint : ∀ k, inner k 0 = x k
  nextPoint : ∀ k, inner k (stop k) = x (k + 1)
  unsolved : ∀ k, ¬ IsVariationalInequalitySolution F 0 0 K (x k)
  descent : ∀ k r, r < stop k →
    value K LinearMap.id F (a k) (b k) (inner k (r + 1)) ≤
      value K LinearMap.id F (a k) (b k) (inner k r)
  updateTest : ∀ k, let θ := value K LinearMap.id F (a k) (b k)
    IsLeast {r | (b k - a k) * ‖gradient θ (inner k r)‖ ≤ c * θ (inner k r)} (stop k)
  weightUpdate : ∀ k, 0 < a (k + 1) ∧ a (k + 1) ≤ a k / 2 ∧ 2 * b k ≤ b (k + 1)
  normalizedUpdate : ∀ k,
    value K LinearMap.id F (a (k + 1)) (b (k + 1)) (x (k + 1)) / (b (k + 1) - a (k + 1)) ≤
      value K LinearMap.id F (a k) (b k) (x k) / (b k - a k) + η k

/-- A bounded feasible set gives bounded terminal iterates. Any stationary
accumulation point passes the merit limit test and solves the original VI. -/
theorem BoundedGapTerminalRun.bounded_and_isSolution_of_subseq
    (h : BoundedGapTerminalRun K F a b c x)
    (hne : K.Nonempty) (hcl : IsClosed K) (hconv : Convex ℝ K) (hbd : IsBounded K)
    (hF : ContDiff ℝ 1 F) (ha : 0 < a) (hab : a < b) (hc : 0 < c)
    (hstat : ∀ (η : ℕ → ℕ), StrictMono η → ∀ y, Tendsto (x ∘ η) atTop (𝓝 y) →
      gradient (V a b) y = 0) :
    IsBounded (range x) ∧
      ∀ (η : ℕ → ℕ), StrictMono η → ∀ y, Tendsto (x ∘ η) atTop (𝓝 y) →
        IsVariationalInequalitySolution F 0 0 K y := by
  have hI := isSymmetricCoercive_id (E := E)
  have hcoer := tendsto_value_atTop_of_residualNorm hne hcl hconv ha hab
    (tendsto_residualNorm_atTop_of_isBounded (F := F) hne hcl hconv (ha.trans hab) hbd)
  have hbound : IsBounded {z | V a b z ≤ V a b (x 0)} := by
    rw [isBounded_def]
    filter_upwards [tendsto_atTop.mp hcoer (V a b (x 0) + 1)] with z hz
    exact not_le.mpr ((lt_add_one _).trans_le hz)
  have hanti : Antitone (fun k => V a b (x k)) := antitone_nat_of_succ_le h.descent
  refine ⟨hbound.subset (range_subset_iff.mpr fun k => hanti (Nat.zero_le k)), ?_⟩
  intro η hη y hy
  have hs := hstat η hη y hy
  have hf : ContDiff ℝ 1 (V a b) := contDiffOn_univ.mp
    (contDiffOn_value hne hcl hconv hI.isCoercive hI.isSymmetric ha (ha.trans hab) hF.contDiffOn)
  have hG : Continuous (gradient (V a b)) :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp (hf.continuous_fderiv one_ne_zero)
  have hl := ((hG.continuousAt.tendsto.comp hy).norm.const_mul (b - a))
  have hr := (hf.continuous.continuousAt.tendsto.comp hy).const_mul c
  have he := le_of_tendsto_of_tendsto' hr hl (fun k => (h.continues (η k)).le)
  rw [hs, norm_zero, mul_zero] at he
  have hnonneg := value_nonneg hne hcl hconv hI.isCoercive hI.isSymmetric ha hab F y
  have hzero : V a b y = 0 := le_antisymm (nonpos_of_mul_nonpos_right he hc) hnonneg
  exact (value_eq_zero_iff hne hcl hconv hI.isCoercive hI.isSymmetric ha hab F y).mp hzero

/-- Every infinite outer run is bounded if the feasible set is bounded and
the tolerated increases of the normalized merit are summable. -/
theorem BoundedGapOuterRun.isBounded_range
    {a b η : ℕ → ℝ} {inner : ℕ → ℕ → E} {stop : ℕ → ℕ}
    (h : BoundedGapOuterRun K F c a b η x inner stop)
    (hne : K.Nonempty) (hcl : IsClosed K) (hconv : Convex ℝ K)
    (hbd : IsBounded K) (hη : Summable η) :
    IsBounded (range x) := by
  have hI := isSymmetricCoercive_id (E := E)
  have hweights (k : ℕ) : 0 < a k ∧ a k < b k := by
    induction k with
    | zero => exact h.initialWeights
    | succ k ih =>
      obtain ⟨ha, haa, hbb⟩ := h.weightUpdate k
      have hb := ih.1.trans ih.2
      exact ⟨ha, haa.trans_lt ((half_lt_self ih.1).trans (ih.2.trans (by linarith only [hb, hbb])))⟩
  let δ (k : ℕ) := V (a k) (b k) (x k) / (b k - a k)
  have hδ (k : ℕ) : 0 ≤ δ k :=
    div_nonneg (value_nonneg hne hcl hconv hI.isCoercive hI.isSymmetric
      (hweights k).1 (hweights k).2 F (x k)) (sub_nonneg.mpr (hweights k).2.le)
  obtain ⟨lim, hlim⟩ := exists_tendsto_of_nonneg_of_le_add_summable hδ h.normalizedUpdate hη
  obtain ⟨B, hB, hBr⟩ := (Metric.isBounded_range_of_tendsto _ hlim).exists_pos_norm_le
  obtain ⟨M, hM, hMr⟩ := hbd.exists_pos_norm_le
  apply isBounded_iff_forall_norm_le.mpr
  refine ⟨Real.sqrt (2 * B) + M, ?_⟩
  rintro _ ⟨k, rfl⟩
  have hδk : δ k ≤ B := (le_abs_self _).trans (hBr _ (mem_range_self k))
  have he := (value_residualNorm_bounds hne hcl hconv (hweights k).1 (hweights k).2 F (x k)).2.2
  have hdist : ‖x k - bestApprox K (x k)‖ ^ 2 / 2 ≤ δ k := by
    apply (le_div_iff₀ (sub_pos.mpr (hweights k).2)).mpr
    convert he using 1
    ring
  have hnk : ‖x k - bestApprox K (x k)‖ ≤ Real.sqrt (2 * B) := by
    exact (Real.le_sqrt (norm_nonneg _) (by positivity)).mpr (by linarith only [hdist, hδk])
  have hpk := hMr _ (bestApprox_mem hne hcl hconv (x k))
  have htri := norm_sub_le (x k - bestApprox K (x k)) (-bestApprox K (x k))
  rw [sub_neg_eq_add, sub_add_cancel, norm_neg] at htri
  exact htri.trans (add_le_add hnk hpk)

end DGap
