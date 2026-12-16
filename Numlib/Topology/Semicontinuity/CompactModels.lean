/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Topology.Semicontinuity.Hemicontinuity

/-!
# Continuous operations on compact-valued upper hemicontinuous maps
-/

open Bornology Filter Metric Set Topology

/-- A finite product of compact-valued upper hemicontinuous maps is upper
hemicontinuous when the target spaces are proper metric spaces. -/
theorem upperHemicontinuousAt_pi_of_isCompact {ι X : Type*} [Finite ι]
    [MetricSpace X] {Y : ι → Type*} [∀ i, NormedAddCommGroup (Y i)] [∀ i, ProperSpace (Y i)]
    {T : (i : ι) → X → Set (Y i)} {a : X} (hT : ∀ i, UpperHemicontinuousAt (T i) a)
    (hc : ∀ i, IsCompact (T i a)) :
    UpperHemicontinuousAt (fun x ↦ Set.pi univ (fun i ↦ T i x)) a := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  rw [upperHemicontinuousAt_iff]
  intro S hS
  obtain ⟨O, hO, hSO, hOS⟩ := mem_nhdsSet_iff_exists.mp hS
  suffices he : ∀ᶠ x in 𝓝 a, Set.pi univ (fun i ↦ T i x) ⊆ O by
    exact he.mono fun x hx ↦ mem_of_superset (hO.mem_nhdsSet.mpr hx) hOS
  by_contra hn
  have hbad : ∃ᶠ x in 𝓝 a, ∃ z ∈ Set.pi univ (fun i ↦ T i x), z ∉ O := by
    change ¬ ∀ᶠ x in 𝓝 a, ¬ ∃ z ∈ Set.pi univ (fun i ↦ T i x), z ∉ O
    change ¬ ∀ᶠ x in 𝓝 a, ∀ z ∈ Set.pi univ (fun i ↦ T i x), z ∈ O at hn
    simpa only [not_exists, not_and, not_not] using hn
  have hb (i : ι) : ∃ M : ℝ, ∀ᶠ x in 𝓝 a, T i x ⊆ closedBall 0 M := by
    obtain ⟨C, hC, hc'⟩ := (hc i).isBounded.exists_pos_norm_le
    have hsub : T i a ⊆ ball 0 (C + 1) := fun y hy ↦
      mem_ball_zero_iff.mpr ((hc' y hy).trans_lt (by linarith))
    have h := (upperHemicontinuousAt_iff.mp (hT i)) _ (isOpen_ball.mem_nhdsSet.mpr hsub)
    exact ⟨C + 1, h.mono fun x hx y hy ↦ ball_subset_closedBall
      (mem_of_mem_nhds ((mem_nhdsSet_iff_forall.mp hx) y hy))⟩
  choose C hC using hb
  have hAll : ∀ᶠ x in 𝓝 a, ∀ i, T i x ⊆ closedBall 0 (C i) := Filter.eventually_all.mpr hC
  have hchoice (n : ℕ) : ∃ x : X, (∃ z ∈ Set.pi univ (fun i ↦ T i x), z ∉ O) ∧
      (∀ i, T i x ⊆ closedBall 0 (C i)) ∧ x ∈ ball a (1 / ((n : ℝ) + 1)) :=
    (hbad.and_eventually (hAll.and (ball_mem_nhds _ Nat.one_div_pos_of_nat))).exists
  choose x hx using hchoice
  choose z hz hzO using fun n ↦ (hx n).1
  let K := Set.pi univ (fun i ↦ closedBall (0 : Y i) (C i))
  have hzK (n : ℕ) : z n ∈ K := fun i hi ↦ (hx n).2.1 i (hz n i hi)
  have hK : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_closedBall _ _
  obtain ⟨v, -, k, hk, hzk⟩ := hK.tendsto_subseq hzK
  have hxt : Tendsto x atTop (𝓝 a) := by
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    have hlim := tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hε)
    obtain ⟨N, hN⟩ := eventually_atTop.mp hlim
    exact ⟨N, fun n hn ↦ (hx n).2.2.trans (hN n hn)⟩
  have hv : v ∈ Set.pi univ (fun i ↦ T i a) := by
    intro i hi
    exact (hT i).mem_of_tendsto (hc i).isClosed (hxt.comp hk.tendsto_atTop)
      (Frequently.of_forall fun n ↦ hz (k n) i hi)
      ((continuous_apply i).continuousAt.tendsto.comp hzk)
  obtain ⟨n, hn, hn'⟩ := ((hzk.eventually (hO.mem_nhds (hSO hv))).and
    (Eventually.of_forall fun n ↦ hzO (k n))).exists
  exact hn' hn

/-- A continuously parameterized image preserves upper hemicontinuity
at a compact fiber. -/
theorem UpperHemicontinuousAt.continuous_image {X Y Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {T : X → Set Y} {a : X} (hT : UpperHemicontinuousAt T a) (hc : IsCompact (T a))
    {f : X × Y → Z} (hf : Continuous f) :
    UpperHemicontinuousAt (fun x ↦ (fun y ↦ f (x, y)) '' T x) a := by
  rw [upperHemicontinuousAt_iff]
  intro S hS
  obtain ⟨O, hO, hsub, hOS⟩ := mem_nhdsSet_iff_exists.mp hS
  have hpre : ({a} : Set X) ×ˢ T a ⊆ f ⁻¹' O := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    change x = a at hx
    subst x
    exact hsub ⟨y, hy, rfl⟩
  obtain ⟨U, V, hU, hV, ha, hTV, hUV⟩ :=
    generalized_tube_lemma isCompact_singleton hc (hO.preimage hf) hpre
  have hN := (upperHemicontinuousAt_iff.mp hT) V (hV.mem_nhdsSet.mpr hTV)
  filter_upwards [hU.mem_nhds (ha (mem_singleton a)), hN] with x hx hVx
  apply mem_of_superset (hO.mem_nhdsSet.mpr ?_) hOS
  rintro _ ⟨y, hy, rfl⟩
  exact hUV ⟨hx, mem_of_mem_nhds (mem_nhdsSet_iff_forall.mp hVx y hy)⟩

/-- The product of two upper hemicontinuous maps is upper hemicontinuous
at a point where both fibers are compact. -/
theorem UpperHemicontinuousAt.prod_sets_of_isCompact {X Y Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {F : X → Set Y} {G : X → Set Z} {a : X}
    (hF : UpperHemicontinuousAt F a) (hG : UpperHemicontinuousAt G a)
    (hFc : IsCompact (F a)) (hGc : IsCompact (G a)) :
    UpperHemicontinuousAt (fun x => F x ×ˢ G x) a := by
  rw [upperHemicontinuousAt_iff] at hF hG ⊢
  intro S hS
  obtain ⟨O, hO, hsub, hOS⟩ := mem_nhdsSet_iff_exists.mp hS
  obtain ⟨U, V, hU, hV, hFU, hGV, hUV⟩ := generalized_tube_lemma hFc hGc hO hsub
  filter_upwards [hF U (hU.mem_nhdsSet.mpr hFU), hG V (hV.mem_nhdsSet.mpr hGV)] with x hxF hxG
  have hprod := (prod_mono (subset_of_mem_nhdsSet hxF) (subset_of_mem_nhdsSet hxG)).trans hUV
  exact mem_of_superset (hO.mem_nhdsSet.mpr hprod) hOS
