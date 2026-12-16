/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Analytic.SubanalyticGraphs

/-!
# Operations on subanalytic graphs and compact domains
-/

open Bornology Metric Set

namespace RealAnalyticGeometry

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]

/-- Restrict an ambient subanalytic graph to a subanalytic subdomain. -/
theorem isSubanalytic_graphOn_restrict {X Y : Set E} {f : E → F}
    (hY : IsSubanalytic Y) (hYX : Y ⊆ X) (hG : IsSubanalytic (X.graphOn f)) :
    IsSubanalytic (Y.graphOn f) := by
  have he : Y.graphOn f = X.graphOn f ∩ Prod.fst ⁻¹' Y := by
    ext q
    simp only [mem_graphOn, mem_inter_iff, mem_preimage]
    exact ⟨fun h ↦ ⟨⟨hYX h.1, h.2⟩, h.1⟩, fun h ↦ ⟨h.2, h.1.2⟩⟩
  rw [he]
  exact hG.inter (hY.preimage analyticOnNhd_fst)

/-- A subanalytic map sends bounded subanalytic subsets of its domain to subanalytic sets.
The graph over such a subset is bounded after restricting the output to a bounded neighborhood. -/
theorem isSubanalytic_image_of_isBounded {S D : Set E} {f : E → F}
    (hSb : IsBounded S) (hS : IsSubanalytic S) (hSD : S ⊆ D)
    (hf : IsSubanalytic (D.graphOn f)) : IsSubanalytic (f '' S) := by
  have hG := isSubanalytic_graphOn_restrict hS hSD hf
  intro y
  obtain ⟨U, hU, hyU, -, hUb, hUs⟩ :=
    exists_bounded_semianalytic_nhds_subset isOpen_univ (mem_univ y)
  let R := S.graphOn f ∩ Prod.snd ⁻¹' U
  have hR : IsSubanalytic R := hG.inter (hUs.isSubanalytic.preimage analyticOnNhd_snd)
  have hRb : IsBounded R := (hSb.prod hUb).subset fun z hz ↦
    ⟨(mem_graphOn.mp hz.1).1, hz.2⟩
  have hImage : IsSubanalytic (f '' S ∩ U) := by
    simpa only [R, image_inter_preimage, image_snd_graphOn]
      using hR.image_snd_of_isCompact_closure hRb.isCompact_closure
  exact (hImage y).congr_on_open hU hyU (by rw [inter_assoc, inter_self])

omit [FiniteDimensional ℝ F] in
/-- An everywhere analytic change of input preserves subanalytic graph structure
on a subanalytic domain. -/
theorem isSubanalytic_graphOn_precomp {X : Set E} {Y : Set F} {f : E → F} {g : F → G}
    (hX : IsSubanalytic X) (hf : AnalyticOnNhd ℝ f univ) (hXY : MapsTo f X Y)
    (hg : IsSubanalytic (Y.graphOn g)) :
    IsSubanalytic (X.graphOn (g ∘ f)) := by
  let p (q : E × G) := (f q.1, q.2)
  have hp : AnalyticOnNhd ℝ p univ :=
    (hf.comp analyticOnNhd_fst (mapsTo_univ _ _)).prod analyticOnNhd_snd
  have he : X.graphOn (g ∘ f) = Prod.fst ⁻¹' X ∩ p ⁻¹' Y.graphOn g := by
    ext q
    simp only [mem_graphOn, mem_inter_iff, mem_preimage, p, Function.comp_apply]
    exact ⟨fun h ↦ ⟨h.1, hXY h.1, h.2⟩, fun h ↦ ⟨h.1, h.2.2⟩⟩
  rw [he]
  exact (hX.preimage analyticOnNhd_fst).inter (hg.preimage hp)

/-- On a compact domain, postcomposition of continuous functions preserves
subanalytic graph structure. -/
theorem isSubanalytic_graphOn_postcomp_of_compact {X : Set E} {f : E → F} {g : F → G}
    (hX : IsCompact X) (hf : ContinuousOn f X) (hg : ContinuousOn g (f '' X))
    (hfs : IsSubanalytic (X.graphOn f)) (hgs : IsSubanalytic (univ.graphOn g)) :
    IsSubanalytic (X.graphOn (g ∘ f)) := by
  let p (z : (E × G) × F) := (z.1.1, z.2)
  let q (z : (E × G) × F) := (z.2, z.1.2)
  let B := p ⁻¹' X.graphOn f ∩ q ⁻¹' univ.graphOn g
  have hp : AnalyticOnNhd ℝ p univ :=
    (analyticOnNhd_fst.comp analyticOnNhd_fst (mapsTo_univ _ _)).prod analyticOnNhd_snd
  have hq : AnalyticOnNhd ℝ q univ := analyticOnNhd_snd.prod
    (analyticOnNhd_snd.comp analyticOnNhd_fst (mapsTo_univ _ _))
  have hBs : IsSubanalytic B := (hfs.preimage hp).inter (hgs.preimage hq)
  have he : B = (fun x ↦ ((x, g (f x)), f x)) '' X := by
    ext ⟨⟨x, z⟩, y⟩
    simp only [B, p, q, mem_inter_iff, mem_preimage, mem_graphOn, mem_univ, true_and]
    constructor
    · rintro ⟨⟨hx, rfl⟩, rfl⟩
      exact ⟨x, hx, rfl⟩
    · rintro ⟨a, ha, he⟩
      cases he
      exact ⟨⟨ha, rfl⟩, rfl⟩
  have hB : IsCompact B := by
    rw [he]
    exact hX.image_of_continuousOn
      ((continuousOn_id.prodMk (hg.comp hf (mapsTo_image f X))).prodMk hf)
  have hP := hBs.image_fst_of_isCompact_closure (by rw [hB.isClosed.closure_eq]; exact hB)
  simpa only [he, image_image, Function.comp_def, graphOn] using hP

omit [FiniteDimensional ℝ E] in
/-- The graph of an everywhere analytic scalar-valued map is semianalytic. -/
theorem isSemianalytic_graph_real_analytic {f : E → ℝ} (hf : AnalyticOnNhd ℝ f univ) :
    IsSemianalytic (univ.graphOn f) := by
  convert isSemianalytic_setOf_eq
    (hf.comp analyticOnNhd_fst (mapsTo_univ _ _)) analyticOnNhd_snd using 1
  ext p
  simp only [mem_graphOn, mem_univ, true_and, mem_ofPred_eq, Function.comp_apply]

/-- The norm graph in a real inner product space is semianalytic. -/
theorem isSemianalytic_graph_norm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    IsSemianalytic (univ.graphOn (norm : H → ℝ)) := by
  let A := {p : H × ℝ | 0 ≤ p.2}
  let B := {p : H × ℝ | ‖p.1‖ ^ 2 = p.2 ^ 2}
  have hA : IsSemianalytic A := isSemianalytic_setOf_le analyticOnNhd_const analyticOnNhd_snd
  have hB : IsSemianalytic B :=
    isSemianalytic_setOf_eq (analyticOnNhd_norm_sq.comp analyticOnNhd_fst (mapsTo_univ _ _))
      (analyticOnNhd_snd.pow 2)
  convert hA.inter hB using 1
  ext p
  simp only [mem_graphOn, mem_univ, true_and, mem_inter_iff, A, B, mem_ofPred_eq]
  exact ⟨fun h ↦ ⟨h ▸ norm_nonneg _, congrArg (· ^ 2) h⟩,
    fun h ↦ (sq_eq_sq₀ (norm_nonneg _) h.1).mp h.2⟩

/-- The graph of the positive part on the line is semianalytic. -/
theorem isSemianalytic_graph_posPart : IsSemianalytic (univ.graphOn (fun x : ℝ ↦ max 0 x)) := by
  let A := {q : ℝ × ℝ | q.1 ≤ 0} ∩ {q : ℝ × ℝ | q.2 = 0}
  let B := {q : ℝ × ℝ | 0 ≤ q.1} ∩ {q : ℝ × ℝ | q.2 = q.1}
  have hA : IsSemianalytic A :=
    (isSemianalytic_setOf_le analyticOnNhd_fst analyticOnNhd_const).inter
      (isSemianalytic_setOf_eq analyticOnNhd_snd analyticOnNhd_const)
  have hB : IsSemianalytic B :=
    (isSemianalytic_setOf_le analyticOnNhd_const analyticOnNhd_fst).inter
      (isSemianalytic_setOf_eq analyticOnNhd_snd analyticOnNhd_fst)
  convert hA.union hB using 1
  ext p
  simp only [mem_graphOn, mem_univ, true_and, A, B, mem_union, mem_inter_iff, mem_ofPred_eq]
  constructor
  · intro h
    rcases le_total p.1 0 with hp | hp
    · exact Or.inl ⟨hp, h.symm.trans (max_eq_left hp)⟩
    · exact Or.inr ⟨hp, h.symm.trans (max_eq_right hp)⟩
  · rintro (⟨hp, h⟩ | ⟨hp, h⟩)
    · exact (max_eq_left hp).trans h.symm
    · exact (max_eq_right hp).trans h.symm

/-- Closed balls in a real inner product space are semianalytic. -/
theorem isSemianalytic_closedBall {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x : H) (r : ℝ) : IsSemianalytic (closedBall x r) := by
  by_cases hr : 0 ≤ r
  · have ha : AnalyticOnNhd ℝ (fun y : H ↦ ‖y - x‖ ^ 2) univ :=
      analyticOnNhd_norm_sq.comp (analyticOnNhd_id.sub analyticOnNhd_const) (mapsTo_univ _ _)
    convert isSemianalytic_setOf_le ha (analyticOnNhd_const (v := r ^ 2)) using 1
    ext y
    rw [mem_closedBall, dist_eq_norm]
    exact (sq_le_sq₀ (norm_nonneg _) hr).symm
  · rw [closedBall_eq_empty.mpr (lt_of_not_ge hr)]
    exact isSemianalytic_empty

/-- The sum of two continuous real-valued subanalytic graphs on a compact set
has a subanalytic graph. -/
theorem isSubanalytic_graphOn_add_of_compact {X : Set E} {f g : E → ℝ}
    (hX : IsCompact X) (hf : ContinuousOn f X) (hg : ContinuousOn g X)
    (hfs : IsSubanalytic (X.graphOn f)) (hgs : IsSubanalytic (X.graphOn g)) :
    IsSubanalytic (X.graphOn (fun x ↦ f x + g x)) :=
  isSubanalytic_graphOn_postcomp_of_compact (f := fun x ↦ (f x, g x))
    (g := fun p : ℝ × ℝ ↦ p.1 + p.2) hX (hf.prodMk hg)
    (continuous_fst.fun_add continuous_snd).continuousOn (isSubanalytic_graph_pair hfs hgs)
    ((isSemianalytic_graph_real_analytic
      (analyticOnNhd_fst.fun_add analyticOnNhd_snd)).isSubanalytic)

/-- Finite sums of continuous subanalytic functions on a compact subanalytic
domain have subanalytic graphs. -/
theorem isSubanalytic_graphOn_sum_of_compact {ι : Type*} {X : Set E} (hX : IsCompact X)
    (hXs : IsSubanalytic X) (s : Finset ι) (f : ι → E → ℝ)
    (hf : ∀ i ∈ s, ContinuousOn (f i) X) (hfs : ∀ i ∈ s, IsSubanalytic (X.graphOn (f i))) :
    IsSubanalytic (X.graphOn (fun x ↦ ∑ i ∈ s, f i x)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact isSubanalytic_graphOn_restrict hXs (subset_univ _)
      ((isSemianalytic_graph_real_analytic analyticOnNhd_const).isSubanalytic)
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact isSubanalytic_graphOn_add_of_compact hX (hf a (Finset.mem_insert_self _ _))
      (continuousOn_finsetSum _ fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      (hfs a (Finset.mem_insert_self _ _))
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfs i (Finset.mem_insert_of_mem hi)))

/-- Finite intersections of subanalytic sets are subanalytic. -/
theorem IsSubanalytic.iInter_finite {ι : Type*} [Finite ι] {S : ι → Set E}
    (hS : ∀ i, IsSubanalytic (S i)) : IsSubanalytic (⋂ i, S i) := by
  classical
  have h : ∀ s : Finset ι, IsSubanalytic (⋂ i ∈ s, S i) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
        have hU : IsSemianalytic {x : E | (0 : ℝ) = 0} :=
          isSemianalytic_setOf_eq analyticOnNhd_const analyticOnNhd_const
        simpa using hU.isSubanalytic
    | insert i t _ ih =>
        rw [Finset.set_biInter_insert]
        exact (hS i).inter ih
  let := Fintype.ofFinite ι
  simpa using h Finset.univ

/-- The restricted inverse image of a subanalytic set is subanalytic if the
domain is compact and the defining map is continuous and subanalytic there. -/
theorem isSubanalytic_inter_preimage_of_compact {X : Set E} {A : Set F} {f : E → F}
    (hX : IsCompact X) (hf : ContinuousOn f X) (hfs : IsSubanalytic (X.graphOn f))
    (hA : IsSubanalytic A) : IsSubanalytic (X ∩ f ⁻¹' A) := by
  let B := X.graphOn f ∩ Prod.snd ⁻¹' A
  have hB : IsSubanalytic B := hfs.inter (hA.preimage analyticOnNhd_snd)
  have hG : IsCompact (X.graphOn f) :=
    hX.image_of_continuousOn (continuousOn_id.prodMk hf)
  have hBb : IsBounded B := hG.isBounded.subset inter_subset_left
  have hP := hB.image_fst_of_isCompact_closure hBb.isCompact_closure
  convert hP using 1
  ext x
  constructor
  · rintro ⟨hx, hfx⟩
    exact ⟨(x, f x), ⟨mem_graphOn.mpr ⟨hx, rfl⟩, hfx⟩, rfl⟩
  · rintro ⟨⟨x', y⟩, ⟨hxy, hy⟩, rfl⟩
    obtain ⟨hx, he⟩ := mem_graphOn.mp hxy
    refine ⟨hx, ?_⟩
    change f x' ∈ A
    change f x' = y at he
    rw [he]
    exact hy

/-- The restricted inverse-image result extends to closed domains by checking
it on a compact closed ball at each point. -/
theorem isSubanalytic_inter_preimage_of_isClosed
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {X : Set H} {A : Set F} {f : H → F} (hX : IsClosed X) (hXs : IsSubanalytic X)
    (hf : ContinuousOn f X) (hfs : IsSubanalytic (X.graphOn f))
    (hA : IsSubanalytic A) : IsSubanalytic (X ∩ f ⁻¹' A) := by
  intro x
  let U := X ∩ closedBall x 1
  have hU : IsCompact U := (isCompact_closedBall x 1).inter_left hX
  have hUs : IsSubanalytic U := hXs.inter (isSemianalytic_closedBall x 1).isSubanalytic
  have hsub : U ⊆ X := inter_subset_left
  have hp := isSubanalytic_inter_preimage_of_compact hU (hf.mono hsub)
    (isSubanalytic_graphOn_restrict hUs hsub hfs) hA
  refine (hp x).congr_on_open isOpen_ball (mem_ball_self zero_lt_one) ?_
  ext y
  exact ⟨fun h ↦ ⟨⟨⟨h.1.1, ball_subset_closedBall h.2⟩, h.1.2⟩, h.2⟩,
    fun h ↦ ⟨⟨h.1.1.1, h.1.2⟩, h.2⟩⟩

/-- Graphs on closed balls give the ambient graph by local agreement on the
open cylinder over the ball. -/
theorem isSubanalytic_graphOn_of_local_compact_graphs {f : E → F}
    (h : ∀ x : E, IsSubanalytic ((closedBall x 1).graphOn f)) :
    IsSubanalytic (univ.graphOn f) := by
  intro z
  let U : Set (E × F) := Prod.fst ⁻¹' ball z.1 1
  have hU : IsOpen U := isOpen_ball.preimage continuous_fst
  have hzU : z ∈ U := mem_ball_self zero_lt_one
  refine (h z.1 z).congr_on_open hU hzU ?_
  ext p
  simp only [mem_inter_iff, mem_graphOn, mem_univ, true_and]
  exact ⟨fun hp ↦ ⟨⟨ball_subset_closedBall hp.2, hp.1⟩, hp.2⟩,
    fun hp ↦ ⟨hp.1.2, hp.2⟩⟩

/-- Restrict the point-of-graph form of subanalyticity to a closed subanalytic
domain on which the function is continuous. -/
theorem isSubanalytic_graphOn_of_isClosed_of_pointwise {X U : Set E} {f : E → F}
    (hX : IsClosed X) (hXs : IsSubanalytic X) (hXU : X ⊆ U) (hf : ContinuousOn f X)
    (hfs : ∀ z ∈ U.graphOn f, IsSubanalyticAt (U.graphOn f) z) :
    IsSubanalytic (X.graphOn f) := by
  let Y : Set (E × F) := Prod.fst ⁻¹' X
  have hfc : ContinuousOn (fun q : E × F ↦ f q.1 - q.2) Y :=
    (hf.comp continuous_fst.continuousOn (fun _ hq ↦ hq)).sub continuous_snd.continuousOn
  have hG : IsClosed (X.graphOn f) := by
    convert hfc.preimage_isClosed_of_isClosed (hX.preimage continuous_fst)
      (isClosed_singleton (x := (0 : F))) using 1
    ext z
    simp only [mem_graphOn, mem_inter_iff, mem_preimage, mem_singleton_iff, sub_eq_zero, Y]
  apply hG.isSubanalytic_iff.mpr
  intro z hz
  have hzU : z ∈ U.graphOn f := mem_graphOn.mpr ⟨hXU (mem_graphOn.mp hz).1, (mem_graphOn.mp hz).2⟩
  have hY : IsSubanalytic Y := hXs.preimage analyticOnNhd_fst
  obtain ⟨A, hA, hzA, hGA⟩ := (hfs z hzU).exists_local_boundedProjection
  obtain ⟨B, hB, hzB, hYB⟩ := (hY z).exists_local_boundedProjection
  refine ⟨A ∩ B, hA.inter hB, ⟨hzA, hzB⟩, ?_⟩
  change HasBoundedSemianalyticProjection (X.graphOn f ∩ (A ∩ B))
  convert hGA.inter hYB using 1
  ext q
  simp only [mem_inter_iff, mem_graphOn, Y, mem_preimage]
  exact ⟨fun ⟨⟨hx, he⟩, ha, hb⟩ ↦ ⟨⟨⟨hXU hx, he⟩, ha⟩, hx, hb⟩,
    fun ⟨⟨⟨_, he⟩, ha⟩, hx, hb⟩ ↦ ⟨⟨hx, he⟩, ha, hb⟩⟩

end RealAnalyticGeometry
