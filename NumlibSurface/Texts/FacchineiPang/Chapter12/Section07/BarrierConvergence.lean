/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.FacchineiPang.Chapter12.Section07.BarrierGeometry

/-!
# Convergence of the interior/exterior barrier algorithm

Arbitrarily large affine supporting slopes force subsequential limits
to satisfy the constraints. Small slopes leave the Minty inequality.
-/

open Filter Set ConvexAnalysis InnerProductSpace
open scoped Topology

namespace FacchineiPang.Chapter12

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [Fintype ι]
  {g : ι → E → ℝ} {r : ℝ → EReal} {η : EReal} {F : E → E}

set_option maxHeartbeats 2500000 in
-- Take the limit of the Minty inequality after substituting fixed affine minorants.
private theorem isSolution_of_barrier_minty_limit
    (h : HasEquationReductionBarrierSetting g r η F)
    {x e : ℕ → E} {ε : ℕ → ℝ} {M : ℝ} (hM : ∀ k, 0 < ε k ∧ ε k ≤ M)
    (hx : ∀ k, x k ∈ equationReductionBarrierDomain r g (ε k))
    {p : E} (hlim : Tendsto x atTop (𝓝 p))
    (he : Tendsto e atTop (𝓝 0)) (hε : Tendsto ε atTop (𝓝 0))
    (hm : ∀ y ∈ barrierTestSet g η, ∀ᶠ k in atTop,
      inner ℝ (F y - e k) (x k - y) + ε k * equationReductionBarrierPenalty r g (ε k) (x k) ≤
        ε k * equationReductionBarrierPenalty r g (ε k) y) :
    IsVariationalInequalitySolution F 0 0 (equationReductionRegion g) p := by
  classical
  let K := equationReductionRegion g
  let S := barrierTestSet g η
  have htest (y : E) (hy : y ∈ S) (α β : ι → ℝ)
      (hminor : ∀ i t, t ∈ convexDom r → α i * t - β i ≤ (r t).toReal) :
      (∑ i, α i * g i p) ≤ -inner ℝ (F y) (p - y) := by
    let C := equationReductionBarrierPenalty r g M y
    have hA : Tendsto (fun k => ∑ i, α i * g i (x k)) atTop (𝓝 (∑ i, α i * g i p)) := by
      apply tendsto_finsetSum
      intro i _
      have hi := ((h.constraints_smooth i).continuous.tendsto p).comp hlim
      exact hi.const_mul (α i)
    have hB : Tendsto (fun k => ε k * ((∑ i, β i) + C) - inner ℝ (F y - e k) (x k - y))
        atTop (𝓝 (-inner ℝ (F y) (p - y))) := by
      have hinner : Tendsto (fun k => inner ℝ (F y - e k) (x k - y)) atTop
          (𝓝 (inner ℝ (F y - 0) (p - y))) :=
        ((tendsto_const_nhds (x := F y)).sub he).inner (hlim.sub tendsto_const_nhds)
      simpa only [zero_mul, sub_zero, zero_sub] using
        (hε.mul_const ((∑ i, β i) + C)).sub hinner
    apply le_of_tendsto_of_tendsto hA hB
    filter_upwards [hm y hy] with k hk
    have hmn := barrierPenalty_lower_of_affineMinorants (hM k).1 (hx k) hminor
    have hP := mul_le_mul_of_nonneg_left
      (h.penalty_le_of_parameter_le (hM k).1 (hM k).2 hy) (hM k).1.le
    change ε k * equationReductionBarrierPenalty r g (ε k) y ≤ ε k * C at hP
    nlinarith only [hk, hmn, hP]
  have hp : p ∈ K := by
    by_contra hn
    have hb : ∃ i, 0 < g i p := by simpa only [K, equationReductionRegion, mem_ofPred_eq,
      not_forall, not_le] using hn
    obtain ⟨i, hi⟩ := hb
    obtain ⟨y, hy⟩ := h.barrierTestSet_nonempty
    obtain ⟨a, b, ha, ha₁, hmin⟩ := h.barrier.exists_affineMinorant_smallSlope zero_lt_one
    let T := ∑ j, |g j p|
    let Q := -inner ℝ (F y) (p - y)
    let R := (|Q| + T + 1) / g i p
    have hR : 0 ≤ R := by dsimp only [R, T]; positivity
    obtain ⟨A, B, hA, hlarge⟩ := h.barrier.exists_affineMinorant_largeSlope R
    let α (j : ι) := if j = i then A else a
    let β (j : ι) := if j = i then B else b
    have hminor (j : ι) (t : ℝ) (ht : t ∈ convexDom r) :
        α j * t - β j ≤ (r t).toReal := by
      by_cases hj : j = i
      · simpa only [α, β, ite_eq_left hj] using hlarge t ht
      · simpa only [α, β, ite_eq_right hj] using hmin t ht
    have hnonneg (j : ι) : 0 ≤ α j * g j p + |g j p| := by
      by_cases hj : j = i
      · rw [show α j = A by simp [α, hj], hj]
        exact add_nonneg (mul_nonneg (hR.trans hA.le) hi.le) (abs_nonneg _)
      · rw [show α j = a by simp [α, hj]]
        have hn := mul_le_mul_of_nonneg_left (neg_abs_le (g j p)) ha
        have h₀ := mul_le_mul_of_nonneg_right ha₁ (abs_nonneg (g j p))
        nlinarith only [hn, h₀]
    have hn := Finset.single_le_sum (s := Finset.univ) (fun j _ => hnonneg j) (Finset.mem_univ i)
    rw [Finset.sum_add_distrib, show α i = A by simp [α]] at hn
    have hh := htest y hy α β hminor
    change _ ≤ Q at hh
    have hr := (div_lt_iff₀ hi).mp hA
    dsimp only [T] at hr
    linarith only [hn, hh, hr, le_abs_self Q, abs_nonneg (g i p)]
  have hlimMinty (y : E) (hy : y ∈ S) : 0 ≤ inner ℝ (F y) (y - p) := by
    by_contra! hn
    let A := inner ℝ (F y) (p - y)
    let B := ∑ i, g i p
    have hA : 0 < A := by
      dsimp only [A]
      rwa [← neg_sub y p, inner_neg_right, neg_pos]
    let δ := A / (|B| + 1)
    have hd : 0 < |B| + 1 := by positivity
    obtain ⟨a, b, ha, haδ, hminor⟩ := h.barrier.exists_affineMinorant_smallSlope (div_pos hA hd)
    have hh := htest y hy (fun _ => a) (fun _ => b) (fun _ => hminor)
    change (∑ i, a * g i p) ≤ -A at hh
    rw [← Finset.mul_sum] at hh
    change a * B ≤ -A at hh
    have hcmp := mul_le_mul_of_nonneg_left (neg_abs_le B) ha
    have hδ := (le_div_iff₀ hd).mp haδ
    have ha' : 0 < a := by
      by_contra! hna
      have hzero := le_antisymm hna ha
      rw [hzero, zero_mul] at hh
      linarith only [hA, hh]
    nlinarith only [hh, hcmp, hδ, ha']
  obtain ⟨hcl, hcv⟩ := equationReductionRegion_closed_convex h.constraints_convex
    (fun i => (h.constraints_smooth i).continuous)
  apply (isVariationalInequalitySolution_iff_minty_of_pseudoMonotone hcv h.continuousOn
    h.monotoneOn.isPseudoMonotoneOn).mpr
  refine ⟨hp, ?_⟩
  let C := K ∩ (fun y => inner ℝ (F y) (y - p)) ⁻¹' Ici (0 : ℝ)
  have hc : IsClosed C :=
    (h.continuousOn.inner (continuousOn_id.sub continuousOn_const)).preimage_isClosed_of_isClosed
      hcl isClosed_Ici
  have hh : S ⊆ C := fun y hy => ⟨hy.1, hlimMinty y hy⟩
  have hk := closure_minimal hh hc
  change closure (barrierTestSet g η) ⊆ C at hk
  rw [h.closure_barrierTestSet] at hk
  exact fun y hy => (hk hy).2

set_option maxHeartbeats 2500000 in
-- Use successor iterates, which are all in their scaled domains, and transfer cluster points back.
/-- **Theorem 12.7.21** of [facchinei2003finite]. An infinite run of the
interior/exterior barrier method with vanishing parameters and error
tolerances is bounded, and every subsequential limit solves the VI. -/
theorem theorem_12_7_21 (h : HasEquationReductionBarrierSetting g r η F)
    {ε ρ : ℕ → ℝ} {x : ℕ → E} (hx : algorithm_12_7_20 r g F ε ρ x)
    (hε : Tendsto ε atTop (𝓝 0)) (hρ : Tendsto ρ atTop (𝓝 0)) :
    Bornology.IsBounded (range x) ∧ ∀ p, MapClusterPt p atTop x →
      IsVariationalInequalitySolution F 0 0 (equationReductionRegion g) p := by
  let z (k : ℕ) := x (k + 1)
  let e (k : ℕ) := equationReductionBarrierError r g F (ε k) (z k)
  let M := ε 0
  let S := barrierTestSet g η
  have hεk (k : ℕ) : 0 < ε k ∧ ε k ≤ M :=
    ⟨(hx.2.2 k).1, hx.1.antitone (Nat.zero_le k)⟩
  have hz (k : ℕ) : z k ∈ equationReductionBarrierDomain r g (ε k) := (hx.2.2 k).2.2.2.1
  have hE (k : ℕ) : ‖e k‖ ≤ ρ k := (hx.2.2 k).2.2.2.2
  have he : Tendsto e atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) hE hρ)
  have hm (y : E) (hy : y ∈ S) (k : ℕ) :
      inner ℝ (F y - e k) (z k - y) + ε k * equationReductionBarrierPenalty r g (ε k) (z k) ≤
        ε k * equationReductionBarrierPenalty r g (ε k) y := by
    let D := equationReductionBarrierDomain r g (ε k)
    have hp : IsVariationalInequalitySolution
        (fun v => equationReductionBarrierError r g F (ε k) v - e k) 0 0 D (z k) := by
      refine isVariationalInequalitySolution_zero_zero_iff.mpr ⟨hz k, fun y _ => ?_⟩
      simp only [e, sub_self, inner_zero_left, le_refl]
    exact barrier_minty_of_variationalInequality h.barrier h.constraints_convex h.constraints_smooth
      (hεk k).1 Subset.rfl (h.field_on_domain (hεk k).1).2 hp
      (h.barrierTestSet_subset_domain (hεk k).1 hy)
  have hb : Bornology.IsBounded (range z) := by
    apply barrier_minty_bounded h.barrier h.constraints_convex
      (fun i => (h.constraints_smooth i).differentiable (by norm_num))
      h.barrierTestSet_nonempty (fun d hd => h.recession_eq_zero hd) hεk hz he
    intro y hy
    let C := max 0 (equationReductionBarrierPenalty r g M y)
    refine ⟨M * C, Eventually.of_forall fun k => (hm y hy k).trans ?_⟩
    have hP := h.penalty_le_of_parameter_le (hεk k).1 (hεk k).2 hy
    have hPC : equationReductionBarrierPenalty r g (ε k) y ≤ C := hP.trans (le_max_right _ _)
    exact (mul_le_mul_of_nonneg_left hPC (hεk k).1.le).trans
      (mul_le_mul_of_nonneg_right (hεk k).2 (le_max_left _ _))
  have h0 : Bornology.IsBounded ({x 0} : Set E) := Bornology.isBounded_singleton
  refine ⟨(h0.union hb).subset ?_, fun p hcluster => ?_⟩
  · rintro _ ⟨k, rfl⟩
    cases k with
    | zero => exact Or.inl rfl
    | succ k => exact Or.inr ⟨k, rfl⟩
  · obtain ⟨ψ, hψ, hlim⟩ := hcluster.exists_seq_tendsto
    let φ (n : ℕ) := ψ n - 1
    have hφ : Tendsto φ atTop atTop := (tendsto_sub_atTop_nat 1).comp hlim
    have hsucc : ∀ᶠ n in atTop, 1 ≤ ψ n := hlim.eventually_ge_atTop 1
    have heq : x ∘ ψ =ᶠ[atTop] z ∘ φ := by
      filter_upwards [hsucc] with n hn
      simp only [Function.comp_apply, z, φ, Nat.sub_add_cancel hn]
    exact isSolution_of_barrier_minty_limit h (fun n => hεk (φ n))
      (fun n => hz (φ n)) (hψ.congr' heq) (he.comp hφ) (hε.comp hφ)
      (fun y hy => Eventually.of_forall fun n => hm y hy (φ n))

end FacchineiPang.Chapter12
