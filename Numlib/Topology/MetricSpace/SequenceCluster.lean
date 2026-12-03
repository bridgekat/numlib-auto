/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Cluster sets of sequences with vanishing steps
-/

open Bornology Filter Metric Set Topology

variable {X : Type*} [MetricSpace X] [ProperSpace X] {u : ℕ → X}

/-- If a bounded sequence has all its cluster points in an open set, then
all sufficiently late terms of the sequence belong to that set. -/
theorem eventually_mem_of_mapClusterPt_subset (hb : IsBounded (range u))
    {V : Set X} (hV : IsOpen V) (hsub : ∀ x, MapClusterPt x atTop u → x ∈ V) :
    ∀ᶠ n in atTop, u n ∈ V := by
  obtain ⟨r, har⟩ := (isBounded_iff_subset_closedBall (u 0)).mp hb
  by_contra! h
  have hfreq : ∃ᶠ n in atTop, u n ∈ closedBall (u 0) r ∩ Vᶜ :=
    h.mono fun k hk ↦ ⟨har (mem_range_self k), hk⟩
  obtain ⟨x, hx, φ, hφ, hlim⟩ :=
    ((isCompact_closedBall (u 0) r).inter_right hV.isClosed_compl).tendsto_subseq' hfreq
  exact hx.2 (hsub x (MapClusterPt.of_comp hφ.tendsto_atTop hlim.mapClusterPt))

/-- The cluster set of a bounded sequence with vanishing successive
distances is nonempty, closed, and connected. -/
theorem isConnected_setOf_mapClusterPt_of_step_tendsto_zero (hb : IsBounded (range u))
    (hstep : Tendsto (fun k ↦ dist (u (k + 1)) (u k)) atTop (𝓝 0)) :
    IsClosed {x | MapClusterPt x atTop u} ∧ IsConnected {x | MapClusterPt x atTop u} := by
  let K : Set X := {x | MapClusterPt x atTop u}
  have hKc : IsClosed K := isClosed_setOfPred_clusterPt
  obtain ⟨R, hBR⟩ := (isBounded_iff_subset_closedBall (u 0)).mp hb
  have hKcompact : IsCompact K := (isCompact_closedBall (u 0) R).of_isClosed_subset hKc
    (fun x h ↦ isClosed_closedBall.mem_of_mapClusterPt h
      (Eventually.of_forall fun k ↦ hBR (mem_range_self k)))
  obtain ⟨x, _, φ, hφ, hx⟩ :=
    (isCompact_closedBall (u 0) R).tendsto_subseq (fun k ↦ hBR (mem_range_self k))
  refine ⟨hKc, ⟨⟨x, MapClusterPt.of_comp hφ.tendsto_atTop hx.mapClusterPt⟩, ?_⟩⟩
  apply isPreconnected_closed_iff.mpr
  intro S T hS hT hcover hKS hKT
  by_contra hnone
  let A := K ∩ S
  let B := K ∩ T
  have hAB : Disjoint A B := disjoint_left.mpr fun z hzA hzB ↦
    hnone ⟨z, hzA.1, hzA.2, hzB.2⟩
  obtain ⟨δ, hδ, hdis⟩ := hAB.exists_thickenings
    (hKcompact.inter_right hS) (hKc.inter hT)
  let U := thickening (δ / 2) A
  let V := thickening (δ / 2) B
  have hhalf : 0 < δ / 2 := half_pos hδ
  have hUV : Disjoint (thickening δ A) V :=
    hdis.mono_right (thickening_mono (half_le_self hδ.le) B)
  have hUc : U ⊆ thickening δ A := thickening_mono (half_le_self hδ.le) A
  have hcover' : ∀ z, MapClusterPt z atTop u → z ∈ U ∪ V := by
    intro z hz
    exact (hcover hz).elim (fun hzS ↦ Or.inl (self_subset_thickening hhalf A ⟨hz, hzS⟩))
      (fun hzT ↦ Or.inr (self_subset_thickening hhalf B ⟨hz, hzT⟩))
  have hsmall : ∀ᶠ k in atTop, dist (u (k + 1)) (u k) < δ / 2 :=
    hstep.eventually (gt_mem_nhds hhalf)
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((eventually_mem_of_mapClusterPt_subset hb (isOpen_thickening.union isOpen_thickening)
      hcover').and hsmall)
  obtain ⟨y, hy⟩ := hKS
  obtain ⟨z, hz⟩ := hKT
  have hfU : ∃ᶠ k in atTop, u k ∈ U :=
    MapClusterPt.frequently hy.1 (isOpen_thickening.mem_nhds (self_subset_thickening hhalf A hy))
  have hfV : ∃ᶠ k in atTop, u k ∈ V :=
    MapClusterPt.frequently hz.1 (isOpen_thickening.mem_nhds (self_subset_thickening hhalf B hz))
  obtain ⟨k, hkN, hkU⟩ := frequently_atTop.mp hfU N
  have hstay : ∀ j, u (k + j) ∈ U := by
    intro j
    induction j with
    | zero => simpa only [Nat.add_zero] using hkU
    | succ j ih =>
      have hN' := hN (k + j) (hkN.trans (Nat.le_add_right _ _))
      have hN'' := (hN (k + j + 1) (hkN.trans (by omega))).1
      have hnext : u (k + j + 1) ∈ thickening δ A := by
        obtain ⟨w, hw, hwu⟩ := mem_thickening_iff.mp ih
        exact mem_thickening_iff.mpr ⟨w, hw, (dist_triangle _ (u (k + j)) _).trans_lt
          (by linarith only [hwu, hN'.2])⟩
      exact hN''.resolve_right (fun hv ↦ disjoint_left.mp hUV hnext hv)
  obtain ⟨l, hl, hlV⟩ := frequently_atTop.mp hfV k
  exact disjoint_left.mp hUV
    (hUc (by simpa only [Nat.add_sub_of_le hl] using hstay (l - k))) hlV

/-- If the successive distances vanish on every subsequence converging
to an isolated cluster point, the entire sequence converges to it. -/
theorem tendsto_of_isolated_mapClusterPt_of_subseq_steps {y : X}
    (hy : MapClusterPt y atTop u)
    (hIso : ∃ R > 0, ∀ z, dist z y < R → MapClusterPt z atTop u → z = y)
    (hStep : ∀ φ : ℕ → ℕ, StrictMono φ → Tendsto (u ∘ φ) atTop (𝓝 y) →
      Tendsto (fun k ↦ dist (u (φ k + 1)) (u (φ k))) atTop (𝓝 0)) :
    Tendsto u atTop (𝓝 y) := by
  by_contra hn
  rw [Metric.tendsto_nhds] at hn
  push Not at hn
  obtain ⟨ε, hε, hout⟩ := hn
  obtain ⟨R, hR, hiso⟩ := hIso
  let r := min ε (R / 2)
  have hr : 0 < r := lt_min hε (half_pos hR)
  have hrR : r < R := (min_le_right _ _).trans_lt (half_lt_self hR)
  have hLate : ∃ᶠ k in atTop, r ≤ dist (u k) y :=
    hout.mono fun _ hk ↦ (min_le_left _ _).trans hk
  have hNear : ∃ᶠ k in atTop, dist (u k) y < r := hy.frequently (ball_mem_nhds y hr)
  have hExit : ∃ᶠ k in atTop, dist (u k) y < r ∧ r ≤ dist (u (k + 1)) y := by
    rw [frequently_atTop]
    intro N
    obtain ⟨k, hkN, hclose⟩ := frequently_atTop.mp hNear N
    obtain ⟨s, hs, hfar⟩ := frequently_atTop.mp hLate k
    have hfound : ∃ l : ℕ, r ≤ dist (u (k + l)) y := by
      refine ⟨s - k, ?_⟩
      rwa [Nat.add_sub_of_le hs]
    have hpos : Nat.find hfound ≠ 0 := by
      intro he
      have hspec := Nat.find_spec hfound
      rw [he, add_zero] at hspec
      exact (not_le_of_gt hclose) hspec
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos
    have hmi : m < Nat.find hfound := by rw [hm]; exact Nat.lt_succ_self _
    refine ⟨k + m, hkN.trans (Nat.le_add_right _ _), lt_of_not_ge (Nat.find_min hfound hmi), ?_⟩
    simpa only [hm, Nat.succ_eq_add_one, Nat.add_assoc] using Nat.find_spec hfound
  obtain ⟨ψ, hψ, hψP⟩ := extraction_of_frequently_atTop hExit
  obtain ⟨z, hzball, η, hη, hlim⟩ := (isCompact_closedBall y r).tendsto_subseq
    (x := u ∘ ψ) (fun k ↦ mem_closedBall.mpr (hψP k).1.le)
  let φ := ψ ∘ η
  have hφ : StrictMono φ := hψ.comp hη
  have hzlim : Tendsto (u ∘ φ) atTop (𝓝 z) := hlim
  have hz : z = y := hiso z ((mem_closedBall.mp hzball).trans_lt hrR)
    (MapClusterPt.of_comp hφ.tendsto_atTop hzlim.mapClusterPt)
  subst z
  have hdist := (hStep φ hφ hzlim).add (hzlim.dist (tendsto_const_nhds (x := y)))
  have hsum : Tendsto (fun k ↦ dist (u (φ k + 1)) (u (φ k)) + dist (u (φ k)) y)
      atTop (𝓝 0) := by simpa only [Function.comp_apply, dist_self, zero_add] using hdist
  have hv := ge_of_tendsto hsum
    (Eventually.of_forall fun k ↦ (hψP (η k)).2.trans (dist_triangle _ _ _))
  exact hr.not_ge hv
