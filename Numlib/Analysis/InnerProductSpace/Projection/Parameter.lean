/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.InnerProductSpace.Projection.Convex
import Numlib.Topology.Semicontinuity.SetLimits

/-!
# Continuity of projections onto moving convex sets

In finite dimensions, simultaneous convergence of the inner and outer set limits
is equivalent to pointwise joint continuity of all projections at a reference
parameter. Nearby nonempty values are required to interpret the projection.
-/

open Filter Metric Set
open scoped Topology

variable {X V : Type*} [PseudoMetricSpace X] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {K : X → Set V} {x : X}

private theorem bestApprox_dist_le {C : Set V} (hne : C.Nonempty) (hcl : IsClosed C)
    (hconv : Convex ℝ C) {y v : V} (hv : v ∈ C) :
    dist y (bestApprox C y) ≤ dist y v := by
  let _ := FiniteDimensional.completeSpace ℝ V
  simpa only [dist_eq_norm] using (isBestApprox_bestApprox_of_isClosed hne hcl hconv y).2 v hv

/-- In finite dimensions, continuity of the projection in the set's parameter and
the point being projected is equivalent to inner and outer convergence of the sets.
The nonempty-value premise on the continuity side specifies where projection is defined. -/
theorem eventually_nonempty_and_continuousAt_bestApprox_iff_setLimits
    (hcl : ∀ t, IsClosed (K t)) (hconv : ∀ t, Convex ℝ (K t)) (hx : (K x).Nonempty) :
    ((∀ᶠ t in 𝓝 x, (K t).Nonempty) ∧
      ∀ y : V, ContinuousAt (fun p : X × V => bestApprox (K p.1) p.2) (x, y)) ↔
      Multifunction.innerLimit K x = K x ∧ Multifunction.outerLimit K x = K x := by
  let _ := FiniteDimensional.completeSpace ℝ V
  constructor
  · rintro ⟨hne, hP⟩
    have hfix (y : V) : Tendsto (fun t => bestApprox (K t) y) (𝓝 x) (𝓝 (bestApprox (K x) y)) :=
      (hP y).tendsto.comp (tendsto_id.prodMk_nhds tendsto_const_nhds)
    constructor
    · refine (Multifunction.lowerHemicontinuousAt_iff_innerLimit_eq (hcl x)).mp
        (Multifunction.lowerHemicontinuousAt_iff_subset_innerLimit.mpr fun v hv ε hε => ?_)
      have hv' : bestApprox (K x) v = v := bestApprox_eq_self_of_mem (hconv x) hv
      filter_upwards [hne, (hv' ▸ hfix v).eventually (ball_mem_nhds _ hε)] with t ht hP'
      exact ⟨bestApprox (K t) v, bestApprox_mem ht (hcl t) (hconv t) v, hP'⟩
    · refine Multifunction.isClosedAt_iff_outerLimit_eq.mp ?_
      intro u hu v hv z hz
      have hlim := (hfix z).comp hu
      have hd : dist z (bestApprox (K x) z) ≤ dist z z :=
        le_of_tendsto_of_tendsto (tendsto_const_nhds.dist hlim) (tendsto_const_nhds.dist hz) (by
          filter_upwards [hu.eventually hne] with i hi
          exact bestApprox_dist_le hi (hcl (u i)) (hconv (u i)) (hv i))
      rw [dist_self] at hd
      have he := dist_eq_zero.mp (le_antisymm hd dist_nonneg)
      exact he.symm ▸ bestApprox_mem hx (hcl x) (hconv x) z
  · rintro ⟨hin, hout⟩
    have hinner : K x ⊆ Multifunction.innerLimit K x := hin.symm.subset
    have hne : ∀ᶠ t in 𝓝 x, (K t).Nonempty := by
      obtain ⟨v, hv⟩ := hx
      exact (hinner hv 1 zero_lt_one).mono fun _ h => h.mono inter_subset_left
    refine ⟨hne, fun y => ?_⟩
    rw [ContinuousAt, tendsto_nhds_iff_seq_tendsto]
    intro w hw
    let P (k : ℕ) := bestApprox (K (w k).1) (w k).2
    have hw₁ := continuous_fst.continuousAt.tendsto.comp hw
    have hw₂ := continuous_snd.continuousAt.tendsto.comp hw
    have hwm : ∀ᶠ k in atTop, P k ∈ K (w k).1 :=
      (hw₁.eventually hne).mono fun k hk => bestApprox_mem hk (hcl _) (hconv _) _
    have hcompare (v : V) (hv : v ∈ K x) (ε : ℝ) (hε : 0 < ε) :
        ∀ᶠ k in atTop, dist (w k).2 (P k) ≤ dist (w k).2 v + ε := by
      filter_upwards [hw₁.eventually (hinner hv ε hε), hw₁.eventually hne] with k hk hkne
      obtain ⟨a, ha, hdist⟩ := hk
      have hda : dist v a ≤ ε := by
        rw [dist_comm v a]
        exact (mem_ball.mp hdist).le
      calc
        dist (w k).2 (P k) ≤ dist (w k).2 a :=
          bestApprox_dist_le hkne (hcl _) (hconv _) ha
        _ ≤ dist (w k).2 v + dist v a := dist_triangle _ _ _
        _ ≤ dist (w k).2 v + ε := add_le_add le_rfl hda
    obtain ⟨v, hv⟩ := hx
    have hb : ∀ᶠ k in atTop, P k ∈ closedBall y (dist y v + 3) := by
      filter_upwards [hcompare v hv 1 zero_lt_one, hw₂.eventually (ball_mem_nhds y zero_lt_one)]
        with k hcomp hy
      change dist (P k) y ≤ dist y v + 3
      have hd := mem_ball.mp hy
      change dist (w k).2 y < 1 at hd
      calc
        dist (P k) y ≤ dist (P k) (w k).2 + dist (w k).2 y := dist_triangle _ _ _
        _ ≤ dist y v + 3 := by
          rw [dist_comm (P k)]
          linarith [dist_triangle (w k).2 y v]
    change Tendsto P atTop (𝓝 (bestApprox (K x) y))
    refine tendsto_of_subseq_tendsto fun ns hns => ?_
    obtain ⟨z, -, σ, hσ, hz⟩ :=
      (isCompact_closedBall y (dist y v + 3)).tendsto_subseq' (hns.eventually hb).frequently
    have hnsσ := hns.comp hσ.tendsto_atTop
    have h₁ := hw₁.comp hnsσ
    have h₂ := hw₂.comp hnsσ
    have hzK : z ∈ K x := by
      rw [← hout]
      exact isClosed_closure.mem_of_tendsto (h₁.prodMk_nhds hz)
        ((hnsσ.eventually hwm).mono fun _ hk => subset_closure hk)
    have hzbest : IsBestApprox (K x) y z := by
      refine ⟨hzK, fun a ha => ?_⟩
      rw [← dist_eq_norm, ← dist_eq_norm]
      refine le_of_forall_pos_le_add fun ε hε => ?_
      exact le_of_tendsto_of_tendsto (h₂.dist hz) ((h₂.dist tendsto_const_nhds).add_const ε)
        (hnsσ.eventually (hcompare a ha ε hε))
    exact ⟨σ, (hzbest.bestApprox_eq (hconv x)).symm ▸ hz⟩
