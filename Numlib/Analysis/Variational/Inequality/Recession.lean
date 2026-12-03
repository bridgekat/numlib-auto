/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.Maps.Proper.Basic
import Numlib.Analysis.Variational.Inequality.Dual

/-!
# Recession directions and compact VI solution sets

The Minty half-spaces have the finite intersection property on a nonempty closed convex
feasible set. If they have no common nonzero recession direction within that set, their
intersection is nonempty and compact.
-/

open Set Bornology Filter ConvexAnalysis
open scoped Topology

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {K : Set V} {F : V → V}

/-- For a pseudomonotone field, each finite family of Minty inequalities has a solution in
the feasible set. Solve the variational inequality on the convex hull of the test points
and a reference feasible point. -/
private theorem nonempty_finset_minty (hK : Convex ℝ K) (hF : ContinuousOn F K)
    (hP : IsPseudoMonotoneOn F K) {a : V} (ha : a ∈ K) (s : Finset K) :
    (⋂ y ∈ s, K ∩ {x : V | inner ℝ (F y) x ≤ inner ℝ (F y) y}).Nonempty := by
  have : CompleteSpace V := FiniteDimensional.complete ℝ V
  let B := insert a (Subtype.val '' (s : Set K))
  have hBK : B ⊆ K := insert_subset ha (fun _ ⟨y, _, hy⟩ => hy ▸ y.property)
  have hcK := convexHull_min hBK hK
  have hcne : (convexHull ℝ B).Nonempty := ⟨a, subset_convexHull ℝ B (mem_insert _ _)⟩
  have hcomp := ((s.finite_toSet.image Subtype.val).insert a).isCompact_convexHull ℝ
  obtain ⟨x, hx⟩ := (compact_nonempty_setOf_isVariationalInequalitySolution hcne hcomp
    (convex_convexHull ℝ B) (hF.mono hcK)).1
  have hxvi := isVariationalInequalitySolution_zero_zero_iff.mp
    (show IsVariationalInequalitySolution F 0 0 (convexHull ℝ B) x from hx)
  refine ⟨x, mem_iInter₂.mpr fun y hy => ⟨hcK hxvi.1, ?_⟩⟩
  have hyB : (y : V) ∈ convexHull ℝ B :=
    subset_convexHull ℝ _ (mem_insert_of_mem _ ⟨y, hy, rfl⟩)
  have ht := hP y.property (hcK hxvi.1) (hxvi.2 y hyB)
  rwa [inner_sub_right, sub_nonneg] at ht

omit [FiniteDimensional ℝ V] in
/-- The recession directions of a feasible Minty half-space satisfy the homogeneous
test inequality and are recession directions of the feasible set. -/
private theorem recessionCone_inter_minty (hcl : IsClosed K) (hK : Convex ℝ K) (y : K) :
    recessionCone (K ∩ {x : V | inner ℝ (F y) x ≤ inner ℝ (F y) y}) =
      recessionCone K ∩ {d : V | inner ℝ (F y) d ≤ 0} := by
  let L := (innerSL ℝ (F y)).toLinearMap
  have hhalf :
      {x : V | L x ≤ L y} =
        {x : V | ∀ _ : Unit, -L y ≤ (-L) x} := by
    ext x
    simp
  have hne : (K ∩ {x : V | L x ≤ L y}).Nonempty :=
    ⟨y, y.property, show L y ≤ L y from le_rfl⟩
  have hLc : IsClosed {x : V | L x ≤ L y} :=
    isClosed_le (continuous_const.inner continuous_id) continuous_const
  change recessionCone (K ∩ {x : V | L x ≤ L y}) = recessionCone K ∩ {d : V | L d ≤ 0}
  rw [recessionCone_inter hK hcl (convex_halfSpace_le L.isLinear _)
    hLc hne, hhalf,
    recessionCone_setOf_forall_le (fun _ : Unit => -L) (fun _ => -L y)
      ⟨y, fun _ => le_rfl⟩]
  simp

omit [FiniteDimensional ℝ V] in
private theorem iInter_recessionCone_minty (hcl : IsClosed K) (hK : Convex ℝ K)
    {a : V} (ha : a ∈ K) :
    (⋂ y : K, recessionCone (K ∩ {x : V | inner ℝ (F y) x ≤ inner ℝ (F y) y})) =
      recessionCone K ∩ {d : V | ∀ y ∈ K, inner ℝ (F y) d ≤ 0} := by
  ext d
  simp only [mem_iInter, recessionCone_inter_minty hcl hK, mem_inter_iff, mem_ofPred_eq]
  exact ⟨fun h => ⟨(h ⟨a, ha⟩).1, fun y hy => (h ⟨y, hy⟩).2⟩, fun h y =>
    ⟨h.1, h.2 y y.property⟩⟩

private theorem exists_bounded_finset_minty (hcl : IsClosed K) (hK : Convex ℝ K)
    (hF : ContinuousOn F K) (hP : IsPseudoMonotoneOn F K) {a : V} (ha : a ∈ K)
    (h : ∀ d ∈ recessionCone K, (∀ y ∈ K, inner ℝ (F y) d ≤ 0) → d = 0) :
    ∃ s : Finset K, IsBounded (⋂ y ∈ s, K ∩ {x : V | inner ℝ (F y) x ≤ inner ℝ (F y) y}) := by
  let C (y : K) := K ∩ {x : V | inner ℝ (F y) x ≤ inner ℝ (F y) y}
  have hconv (y : K) : Convex ℝ (C y) :=
    hK.inter (convex_halfSpace_le (innerSL ℝ (F y)).toLinearMap.isLinear _)
  have hclosed (y : K) : IsClosed (C y) :=
    hcl.inter (isClosed_le (continuous_const.inner continuous_id) continuous_const)
  have hfinite (s : Finset K) : (⋂ y ∈ s, C y).Nonempty := nonempty_finset_minty hK hF hP ha s
  change ∃ s : Finset K, IsBounded (⋂ y ∈ s, C y)
  apply (iInter_recessionCone_eq_zero_iff_exists_isBounded hconv hclosed hfinite).mp
  change (⋂ y : K, recessionCone (K ∩ {x : V | inner ℝ (F y) x ≤ inner ℝ (F y) y})) = {0}
  rw [iInter_recessionCone_minty hcl hK ha]
  exact subset_antisymm (fun _ hd => mem_singleton_iff.mpr (h _ hd.1 hd.2))
    (by simp [singleton_subset_iff])

/-- The solution set of a continuous pseudomonotone variational inequality on a nonempty
closed convex set is nonempty and compact exactly when the only recession direction of
the feasible set making nonpositive pairings with all field values is zero. -/
theorem compact_nonempty_setOf_isVariationalInequalitySolution_iff_recession
    (hne : K.Nonempty) (hcl : IsClosed K) (hK : Convex ℝ K) (hF : ContinuousOn F K)
    (hP : IsPseudoMonotoneOn F K) :
    ({x | IsVariationalInequalitySolution F 0 0 K x}.Nonempty ∧
      IsCompact {x | IsVariationalInequalitySolution F 0 0 K x}) ↔
      ∀ d ∈ recessionCone K, (∀ y ∈ K, inner ℝ (F y) d ≤ 0) → d = 0 := by
  obtain ⟨a, ha⟩ := hne
  let C (y : K) := K ∩ {x : V | inner ℝ (F y) x ≤ inner ℝ (F y) y}
  have hconv (y : K) : Convex ℝ (C y) := hK.inter
    (convex_halfSpace_le (innerSL ℝ (F y)).toLinearMap.isLinear _)
  have hclosed (y : K) : IsClosed (C y) :=
    hcl.inter (isClosed_le (continuous_const.inner continuous_id) continuous_const)
  have hfinite (s : Finset K) : (⋂ y ∈ s, C y).Nonempty :=
    nonempty_finset_minty hK hF hP ha s
  have heq : {x | IsVariationalInequalitySolution F 0 0 K x} = ⋂ y, C y := by
    ext x
    simp only [mem_ofPred_eq, isVariationalInequalitySolution_iff_minty_of_pseudoMonotone hK hF hP,
      inner_sub_right, sub_nonneg, mem_iInter, C, mem_inter_iff]
    exact ⟨fun h y => ⟨h.1, h.2 y y.property⟩, fun h => ⟨(h ⟨a, ha⟩).1, fun y hy => (h ⟨y, hy⟩).2⟩⟩
  rw [heq]
  constructor
  · rintro ⟨hs, hc⟩ d hd hp
    have hr := (isBounded_iff_recessionCone_eq_zero
      (convex_iInter hconv) (isClosed_iInter hclosed) hs).mp hc.isBounded
    rw [recessionCone_iInter hconv hclosed hs, iInter_recessionCone_minty hcl hK ha] at hr
    exact mem_singleton_iff.mp (hr ▸ (show d ∈ _ ∩ _ from ⟨hd, hp⟩))
  · intro h
    obtain ⟨s, hs⟩ := exists_bounded_finset_minty hcl hK hF hP ha h
    let B := ⋂ y ∈ s, C y
    have hB : IsCompact B := Metric.isCompact_of_isClosed_isBounded
      (isClosed_iInter fun y => isClosed_iInter fun _ => hclosed y) hs
    have hsub : (⋂ y, C y) ⊆ B := fun x hx => mem_iInter₂.mpr fun y _ => mem_iInter.mp hx y
    refine ⟨?_, hB.of_isClosed_subset (isClosed_iInter hclosed) hsub⟩
    have hBS (t : Finset K) : (B ∩ ⋂ y ∈ t, C y).Nonempty := by
      classical
      obtain ⟨x, hx⟩ := hfinite (s ∪ t)
      exact ⟨x, mem_iInter₂.mpr fun y hy => mem_iInter₂.mp hx y (Finset.mem_union_left t hy),
        mem_iInter₂.mpr fun y hy => mem_iInter₂.mp hx y (Finset.mem_union_right s hy)⟩
    exact (hB.inter_iInter_nonempty C hclosed hBS).mono inter_subset_right

/-- When a continuous pseudomonotone VI has nonempty bounded solutions, the union
of solution sets along the radial homotopy to a feasible point is bounded. -/
theorem isBounded_radialHomotopy_solutions_of_pseudomonotone
    (hcl : IsClosed K) (hK : Convex ℝ K) (hF : ContinuousOn F K)
    (hP : IsPseudoMonotoneOn F K) {a : V} (ha : a ∈ K)
    (hne : {x | IsVariationalInequalitySolution F 0 0 K x}.Nonempty)
    (hb : IsBounded {x | IsVariationalInequalitySolution F 0 0 K x}) :
    IsBounded {x | ∃ t ∈ Icc (0 : ℝ) 1,
      IsVariationalInequalitySolution (fun y => t • F y + (1 - t) • (y - a)) 0 0 K x} := by
  have hc := Metric.isCompact_of_isClosed_isBounded
    (isClosed_setOf_isVariationalInequalitySolution_zero_zero hcl hF) hb
  have hrec := (compact_nonempty_setOf_isVariationalInequalitySolution_iff_recession
    ⟨a, ha⟩ hcl hK hF hP).mp ⟨hne, hc⟩
  obtain ⟨s, hs⟩ := exists_bounded_finset_minty hcl hK hF hP ha hrec
  let B := ⋂ y ∈ s, K ∩ {x : V | inner ℝ (F y) x ≤ inner ℝ (F y) y}
  have hsBound : IsBounded (Subtype.val '' (s : Set K)) :=
    (s.finite_toSet.image Subtype.val).isBounded
  obtain ⟨R, hR⟩ := hsBound.subset_closedBall a
  refine ((Metric.isBounded_closedBall (x := a) (r := max R 1)).union hs).subset ?_
  rintro x ⟨t, ht, hx⟩
  by_cases hxb : x ∈ Metric.closedBall a (max R 1)
  · exact Or.inl hxb
  refine Or.inr (show x ∈ B from mem_iInter₂.mpr fun y hy => ?_)
  obtain ⟨hxK, htest⟩ := isVariationalInequalitySolution_zero_zero_iff.mp hx
  refine ⟨hxK, ?_⟩
  have hxa : max R 1 < ‖x - a‖ := by
    simpa only [Metric.mem_closedBall, dist_eq_norm, not_le] using hxb
  have hyt : ‖(y : V) - a‖ ≤ R := by
    simpa only [Metric.mem_closedBall, dist_eq_norm] using hR ⟨y, hy, rfl⟩
  have hrad : inner ℝ (x - a) ((y : V) - x) ≤ 0 := by
    rw [show (y : V) - x = ((y : V) - a) - (x - a) by abel, inner_sub_right,
      real_inner_self_eq_norm_sq, sub_nonpos, pow_two]
    exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
      (hyt.trans ((le_max_left R (1 : ℝ)).trans hxa.le)) (norm_nonneg _))
  rcases ht.1.eq_or_lt with rfl | ht0
  · have hn := htest a ha
    rw [show a - x = -(x - a) by abel] at hn
    simp only [zero_smul, sub_zero, one_smul, zero_add, inner_neg_right, neg_nonneg,
      real_inner_self_eq_norm_sq] at hn
    have hpos : 0 < ‖x - a‖ := (zero_lt_one.trans_le (le_max_right R 1)).trans hxa
    exact ((sq_pos_of_pos hpos).not_ge hn).elim
  · have hn := htest y y.property
    simp only [inner_add_left, real_inner_smul_left] at hn
    have hnon : 0 ≤ inner ℝ (F x) ((y : V) - x) :=
      nonneg_of_mul_nonneg_right (by linarith only [hn,
        mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht.2) hrad]) ht0
    have hm := hP y.property hxK hnon
    rwa [inner_sub_right, sub_nonneg] at hm

/-- Strict recession control for a continuous pseudomonotone VI persists as local
solvability under a constant field shift. The perturbations use a compact restriction
whose boundary contains no solution of the original restricted problem. -/
theorem eventually_exists_isVariationalInequalitySolution_sub_of_recession
    (hne : K.Nonempty) (hcl : IsClosed K) (hK : Convex ℝ K) (hF : ContinuousOn F K)
    (hP : IsPseudoMonotoneOn F K)
    (h : ∀ d ∈ recessionCone K, (∀ y ∈ K, inner ℝ (F y) d ≤ 0) → d = 0) :
    ∀ᶠ q : V in 𝓝 0, ∃ x, IsVariationalInequalitySolution (fun z => F z - q) 0 0 K x := by
  have : CompleteSpace V := FiniteDimensional.complete ℝ V
  obtain ⟨a, ha⟩ := hne
  obtain ⟨s, hs⟩ := exists_bounded_finset_minty hcl hK hF hP ha h
  let B := ⋂ y ∈ s, K ∩ {x : V | inner ℝ (F y) x ≤ inner ℝ (F y) y}
  let G := insert a (Subtype.val '' (s : Set K))
  have hG : IsBounded G := ((s.finite_toSet.image Subtype.val).insert a).isBounded
  obtain ⟨R, hR⟩ := (hs.union hG).subset_ball (0 : V)
  let D := K ∩ Metric.closedBall (0 : V) R
  have hD : IsCompact D := (isCompact_closedBall 0 R).of_isClosed_subset
    (hcl.inter Metric.isClosed_closedBall) inter_subset_right
  have hDn : D.Nonempty :=
    ⟨a, ha, Metric.ball_subset_closedBall (hR (Or.inr (mem_insert _ _)))⟩
  have hDv : Convex ℝ D := hK.inter (convex_closedBall 0 R)
  have hFD : Continuous (fun x : D => F x) :=
    continuousOn_iff_continuous_domRestrict.mp (hF.mono inter_subset_left)
  have htests (y : K) (hy : y ∈ s) : (y : V) ∈ D :=
    ⟨y.property, Metric.ball_subset_closedBall
      (hR (Or.inr (mem_insert_of_mem _ ⟨y, hy, rfl⟩)))⟩
  have hball {x : V} (hx : IsVariationalInequalitySolution F 0 0 D x) :
      x ∈ Metric.ball (0 : V) R := by
    obtain ⟨hxD, hvi⟩ := isVariationalInequalitySolution_zero_zero_iff.mp hx
    have hxB : x ∈ B := by
      refine mem_iInter₂.mpr fun y hy => ⟨hxD.1, ?_⟩
      have hp := hP y.property hxD.1 (hvi y (htests y hy))
      rwa [inner_sub_right, sub_nonneg] at hp
    exact hR (Or.inl hxB)
  have : CompactSpace D := isCompact_iff_compactSpace.mp hD
  let bad : Set (V × D) :=
    {p | (p.2 : V) ∈ Metric.sphere 0 R ∧
      ∀ y : D, 0 ≤ inner ℝ (F p.2 - p.1) ((y : V) - (p.2 : V))}
  have hbcl : IsClosed bad := by
    have hcont : Continuous (fun p : V × D => F p.2 - p.1) :=
      (hFD.comp continuous_snd).sub continuous_fst
    change IsClosed
      ((fun p : V × D => (p.2 : V)) ⁻¹' Metric.sphere 0 R ∩
        {p : V × D | ∀ y : D, 0 ≤ inner ℝ (F p.2 - p.1) ((y : V) - (p.2 : V))})
    refine (Metric.isClosed_sphere.preimage (continuous_subtype_val.comp continuous_snd)).inter ?_
    rw [ofPred_forall]
    exact isClosed_iInter fun y => isClosed_le continuous_const
      (hcont.inner (continuous_const.sub (continuous_subtype_val.comp continuous_snd)))
  have hbad := isClosedMap_fst_of_compactSpace _ hbcl
  have h0 : (0 : V) ∉ Prod.fst '' bad := by
    rintro ⟨⟨q, x⟩, hx, rfl⟩
    have hx0 : IsVariationalInequalitySolution F 0 0 D (x : V) :=
      isVariationalInequalitySolution_zero_zero_iff.mpr
        ⟨x.property, fun y hy => by simpa only [sub_zero] using hx.2 ⟨y, hy⟩⟩
    exact (ne_of_lt (Metric.mem_ball.mp (hball hx0))) (Metric.mem_sphere.mp hx.1)
  filter_upwards [hbad.isOpen_compl.mem_nhds h0] with q hq
  have hshift : ContinuousOn (fun z => F z - q) D :=
    (hF.mono inter_subset_left).sub continuousOn_const
  obtain ⟨x, hx⟩ := (compact_nonempty_setOf_isVariationalInequalitySolution hDn hD hDv hshift).1
  change IsVariationalInequalitySolution (fun z => F z - q) 0 0 D x at hx
  obtain ⟨hxD, hxvi⟩ := isVariationalInequalitySolution_zero_zero_iff.mp hx
  have hxR : x ∈ Metric.ball (0 : V) R := by
    refine Metric.mem_ball.mpr (lt_of_le_of_ne (Metric.mem_closedBall.mp hxD.2) ?_)
    intro he
    have hp : (q, ⟨x, hxD⟩) ∈ bad := ⟨Metric.mem_sphere.mpr he, fun y => hxvi y y.property⟩
    exact hq ⟨(q, ⟨x, hxD⟩), hp, rfl⟩
  exact ⟨x, hx.of_inter_of_mem_interior hK (Metric.ball_subset_interior_closedBall hxR)⟩
