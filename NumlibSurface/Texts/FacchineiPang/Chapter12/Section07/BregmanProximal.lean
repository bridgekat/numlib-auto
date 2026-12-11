/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Topology.Order.SummableDescent
import Numlib.Analysis.Variational.Inequality.Monotonicity
import NumlibSurface.Texts.FacchineiPang.Chapter12.Section07.Bregman
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# The Bregman proximal point method

The three-point identity gives a summable descent estimate. The weak
minimum principle identifies subsequential limits with VI solutions.
-/

open ConvexAnalysis Filter Set Metric
open scoped Topology

namespace FacchineiPang.Chapter12

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {K : Set E} {F : E → E} {f : E → ℝ} {c ε : ℕ → ℝ} {x : ℕ → E} {a : E}

local notation "Sol(" K ", " F ")" => Set.ofPred (IsVariationalInequalitySolution F 0 0 K)

/-- The equation residual at step $k+1$ of Algorithm 12.7.8
of [facchinei2003finite]. -/
noncomputable def bregmanProximalError (F : E → E) (f : E → ℝ) (c : ℕ → ℝ)
    (x : ℕ → E) (k : ℕ) : E :=
  c k • F (x (k + 1)) + gradient f (x (k + 1)) - gradient f (x k)

local notation "err" => bregmanProximalError F f c x

/-- Algorithm 12.7.8 of [facchinei2003finite]. A stopped trajectory is
represented by its constant continuation. -/
def algorithm_12_7_8 (K : Set E) (F : E → E) (f : E → ℝ) (c ε : ℕ → ℝ)
    (x : ℕ → E) : Prop :=
  IsBregmanFunction f K ∧ (∀ k, x k ∈ interior K) ∧
    (∀ k, 0 < c k ∧ 0 ≤ ε k ∧ ‖bregmanProximalError F f c x k‖ ≤ ε k) ∧
    ∀ k, IsVariationalInequalitySolution F 0 0 K (x k) → x (k + 1) = x k

omit [CompleteSpace E] in
private theorem nonneg_solution_pairing (hm : IsMonotoneOperatorOn F K)
    (ha : a ∈ Sol(K, F)) {y : E} (hy : y ∈ K) : 0 ≤ inner ℝ (F y) (y - a) := by
  obtain ⟨haK, hs⟩ := isVariationalInequalitySolution_zero_zero_iff.mp ha
  have hp := isMonotoneOperatorOn_iff.mp hm hy haK
  rw [inner_sub_left] at hp
  exact (hs y hy).trans (sub_nonneg.mp hp)

private theorem proximal_balance (k : ℕ) :
    c k * inner ℝ (F (x (k + 1))) (x (k + 1) - a) =
      bregmanDivergence f a (x k) - bregmanDivergence f a (x (k + 1)) -
        bregmanDivergence f (x (k + 1)) (x k) + inner ℝ (err k) (x (k + 1) - a) := by
  have he := bregmanDivergence_threePoint f a (x k) (x (k + 1))
  rw [inner_sub_left] at he
  simp only [bregmanProximalError, inner_sub_left, inner_add_left, real_inner_smul_left]
  linarith only [he]

/-- Lemma 12.7.11 of [facchinei2003finite]. The three-point identity
and monotonicity give descent up to the inexact equation residual. -/
theorem lemma_12_7_11 (hm : IsMonotoneOperatorOn F K)
    (h : algorithm_12_7_8 K F f c ε x) (ha : a ∈ Sol(K, F)) (k : ℕ) :
    bregmanDivergence f a (x (k + 1)) =
      bregmanDivergence f a (x k) - bregmanDivergence f (x (k + 1)) (x k) -
        inner ℝ (gradient f (x k) - gradient f (x (k + 1))) (x (k + 1) - a) ∧
    bregmanDivergence f a (x (k + 1)) ≤
      bregmanDivergence f a (x k) - bregmanDivergence f (x (k + 1)) (x k) +
        inner ℝ (x (k + 1) - a) (err k) := by
  constructor
  · linarith only [bregmanDivergence_threePoint f a (x k) (x (k + 1))]
  · have hpos := mul_nonneg (h.2.2.1 k).1.le
      (nonneg_solution_pairing hm ha (interior_subset (h.2.1 (k + 1))))
    rw [show inner ℝ (x (k + 1) - a) (err k) = inner ℝ (err k) (x (k + 1) - a) from
      real_inner_comm _ _]
    linarith only [proximal_balance (F := F) (f := f) (c := c) (x := x) (a := a) k, hpos]

/-- Lemma 12.7.12 of [facchinei2003finite]. A summable signed pairing
with the equation residual bounds the iterates and forces the divergence
between successive iterates to vanish. -/
theorem lemma_12_7_12 (hm : IsMonotoneOperatorOn F K)
    (h : algorithm_12_7_8 K F f c ε x) (ha : a ∈ Sol(K, F))
    (he : Summable (fun k => inner ℝ (x (k + 1) - a) (err k))) :
    Bornology.IsBounded (range x) ∧
      Tendsto (fun k => bregmanDivergence f (x (k + 1)) (x k)) atTop (𝓝 0) := by
  let D (k : ℕ) := bregmanDivergence f a (x k)
  let B (k : ℕ) := bregmanDivergence f (x (k + 1)) (x k)
  let η (k : ℕ) := inner ℝ (x (k + 1) - a) (err k)
  have haK := (isVariationalInequalitySolution_zero_zero_iff.mp ha).1
  have hD (k : ℕ) : 0 ≤ D k := h.1.nonneg haK (h.2.1 k)
  have hB (k : ℕ) : 0 ≤ B k := h.1.nonneg (interior_subset (h.2.1 _)) (h.2.1 k)
  have hpart (n : ℕ) : D n + (∑ k ∈ Finset.range n, B k) ≤
      D 0 + ∑ k ∈ Finset.range n, η k := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      exact (by linarith only [ih, (lemma_12_7_11 hm h ha n).2] :
        D (n + 1) + ((∑ k ∈ Finset.range n, B k) + B n) ≤
          D 0 + ((∑ k ∈ Finset.range n, η k) + η n))
  obtain ⟨L, hL⟩ := (isBounded_range_of_tendsto _ he.hasSum.tendsto_sum_nat).bddAbove
  have hbound (n : ℕ) : D n + (∑ k ∈ Finset.range n, B k) ≤ D 0 + L :=
    (hpart n).trans (add_le_add le_rfl (hL (mem_range_self n)))
  constructor
  · apply (h.1.isBounded_sublevel a haK (D 0 + L)).subset
    rintro _ ⟨k, rfl⟩
    refine ⟨h.2.1 k, ?_⟩
    exact le_trans (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => hB i)) (hbound k)
  · have hs : Summable B := summable_of_sum_range_le hB
      (fun n => (le_add_of_nonneg_left (hD n)).trans (hbound n))
    exact hs.tendsto_atTop_zero

/-- Definition 12.7.13(a) of [facchinei2003finite]. A reference solution
exposes the solution set by its linearized objective. -/
def definition_12_7_13_a (K : Set E) (F : E → E) : Prop :=
  ∃ a ∈ Sol(K, F), Sol(K, F) = {z ∈ K | inner ℝ (F a) (a - z) = 0}

/-- Definition 12.7.13(b) of [facchinei2003finite]. A reference solution
tests membership in the solution set by a single diagonal inequality. -/
def definition_12_7_13_b (K : Set E) (F : E → E) : Prop :=
  ∃ a ∈ Sol(K, F), Sol(K, F) = {z ∈ K | 0 ≤ inner ℝ (F z) (a - z)}

set_option maxHeartbeats 2000000 in
-- Extract a cluster point and transfer the signed descent limit to its divergence.
/-- Theorem 12.7.14 of [facchinei2003finite]. A Bregman proximal
trajectory for a continuous monotone VI converges under weak minimum
principle sufficiency and the two summable error criteria. -/
theorem theorem_12_7_14 [FiniteDimensional ℝ E] (hF : ContinuousOn F K)
    (hm : IsMonotoneOperatorOn F K) (h : algorithm_12_7_8 K F f c ε x)
    {cmin : ℝ} (hcmin : 0 < cmin) (hc : ∀ k, cmin ≤ c k)
    (hen : Summable (fun k => ‖err k‖))
    (hex : Summable (fun k => inner ℝ (err k) (x (k + 1))))
    (hWMPS : definition_12_7_13_b K F) :
    ∃ z ∈ Sol(K, F), Tendsto x atTop (𝓝 z) := by
  have he (b : E) : Summable (fun k => inner ℝ (x (k + 1) - b) (err k)) := by
    have hs : Summable (fun k => inner ℝ (err k) b) :=
      (hen.mul_right ‖b‖).of_norm_bounded
        (fun k => by simpa only [Real.norm_eq_abs] using abs_real_inner_le_norm (err k) b)
    simpa only [real_inner_comm _ (err _), inner_sub_left, inner_sub_right] using hex.sub hs
  obtain ⟨a, ha, hEq⟩ := hWMPS
  obtain ⟨hbdd, hdist⟩ := lemma_12_7_12 hm h ha (he a)
  have hDlim (b : E) (hb : b ∈ Sol(K, F)) :
      ∃ l, Tendsto (fun k => bregmanDivergence f b (x k)) atTop (𝓝 l) := by
    have hbK := (isVariationalInequalitySolution_zero_zero_iff.mp hb).1
    refine exists_tendsto_of_nonneg_of_le_add_summable
      (fun k => h.1.nonneg hbK (h.2.1 k)) (fun k => ?_) (he b)
    have hstep := (lemma_12_7_11 hm h hb k).2
    have hn := h.1.nonneg (interior_subset (h.2.1 (k + 1))) (h.2.1 k)
    linarith only [hstep, hn]
  obtain ⟨l, hl⟩ := hDlim a ha
  have hl' : Tendsto (fun k => bregmanDivergence f a (x (k + 1))) atTop (𝓝 l) :=
    hl.comp (tendsto_add_atTop_nat 1)
  have hp : Tendsto (fun k => c k * inner ℝ (F (x (k + 1))) (x (k + 1) - a))
      atTop (𝓝 0) := by
    have ht := ((hl.sub hl').sub hdist).add (he a).tendsto_atTop_zero
    rw [sub_self, sub_zero, zero_add] at ht
    refine ht.congr fun k => ?_
    rw [show inner ℝ (x (k + 1) - a) (err k) = inner ℝ (err k) (x (k + 1) - a) from
      real_inner_comm _ _]
    exact (proximal_balance (F := F) (f := f) (c := c) (x := x) (a := a) k).symm
  have hnonneg (k : ℕ) : 0 ≤ inner ℝ (F (x (k + 1))) (x (k + 1) - a) :=
    nonneg_solution_pairing hm ha (interior_subset (h.2.1 (k + 1)))
  have hz : Tendsto (fun k => inner ℝ (F (x (k + 1))) (x (k + 1) - a)) atTop (𝓝 0) := by
    refine squeeze_zero (g := fun k => c k * inner ℝ (F (x (k + 1))) (x (k + 1) - a) / cmin)
      hnonneg (fun k => ?_) ?_
    · exact (le_div_iff₀ hcmin).mpr
        (by simpa only [mul_comm] using mul_le_mul_of_nonneg_right (hc k) (hnonneg k))
    · simpa only [zero_div] using hp.div_const cmin
  obtain ⟨b, _, φ, hφ, hb⟩ := tendsto_subseq_of_bounded hbdd (mem_range_self (f := x))
  have hbK : b ∈ K := h.1.isClosed.mem_of_tendsto hb
    (Eventually.of_forall fun k => interior_subset (h.2.1 (φ k)))
  have hnext : Tendsto (fun k => x (φ k + 1)) atTop (𝓝 b) := by
    exact (proposition_12_7_6_b h.1 (fun k => interior_subset (h.2.1 (φ k + 1)))
      (fun k => h.2.1 (φ k)) (hdist.comp hφ.tendsto_atTop) b).mpr hb
  have hFnext : Tendsto (fun k => F (x (φ k + 1))) atTop (𝓝 (F b)) :=
    (hF b hbK).tendsto.comp (tendsto_nhdsWithin_iff.mpr
      ⟨hnext, Eventually.of_forall fun k => interior_subset (h.2.1 (φ k + 1))⟩)
  have heq : inner ℝ (F b) (b - a) = 0 :=
    tendsto_nhds_unique (hFnext.inner (hnext.sub_const a)) (hz.comp hφ.tendsto_atTop)
  have hbSol : b ∈ Sol(K, F) := by
    rw [hEq]
    refine ⟨hbK, ?_⟩
    rw [← neg_sub b a, inner_neg_right, heq, neg_zero]
  obtain ⟨L, hL⟩ := hDlim b hbSol
  have hzero : L = 0 := tendsto_nhds_unique (hL.comp hφ.tendsto_atTop)
    (h.1.tendsto_divergence_zero (fun k => h.2.1 (φ k)) hb)
  exact ⟨b, hbSol, (corollary_12_7_7 h.1 hbK h.2.1).mpr (hzero ▸ hL)⟩

end FacchineiPang.Chapter12
