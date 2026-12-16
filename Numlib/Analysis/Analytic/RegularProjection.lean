/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Numlib.Analysis.Analytic.SubanalyticGraphOperations

/-!
# Projection of a bounded semianalytic set with regular auxiliary equations
-/

open Bornology ContinuousLinearMap Filter Metric Set Topology

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- An analytic fiber with invertible derivative in the auxiliary variables
lies on a local analytic graph over the base. -/
theorem AnalyticAt.exists_analytic_fiber_graph {f : E × F → F} {p : E × F}
    (hf : AnalyticAt ℝ f p)
    (hD : Function.Injective ((fderiv ℝ f p).comp (ContinuousLinearMap.inr ℝ E F))) :
    ∃ a : E → F, AnalyticAt ℝ a p.1 ∧
      ∀ᶠ q in 𝓝 p, f q = f p → (q.1, a q.1) = q := by
  let _ := FiniteDimensional.completeSpace ℝ (E × F)
  let G (q : E × F) := (q.1, f q)
  let D := fderiv ℝ f p
  let L := (ContinuousLinearMap.fst ℝ E F).prod D
  have hL : Function.Injective L := (injective_iff_map_eq_zero L).mpr fun q hq => by
    have h₁ : q.1 = 0 := congrArg Prod.fst hq
    have h₂ : D q = 0 := congrArg Prod.snd hq
    have hzero : (D.comp (ContinuousLinearMap.inr ℝ E F)) q.2 = 0 := by
      change D (0, q.2) = 0
      rwa [← h₁, Prod.eta]
    exact Prod.ext h₁ (hD (hzero.trans (map_zero _).symm))
  let eL := (LinearEquiv.ofInjectiveEndo L.toLinearMap hL).toContinuousLinearEquiv
  have hG : HasStrictFDerivAt G (eL : (E × F) →L[ℝ] (E × F)) p :=
    hasStrictFDerivAt_fst.prodMk hf.hasStrictFDerivAt
  let e := hG.toOpenPartialHomeomorph G
  have he : p ∈ e.source := hG.mem_toOpenPartialHomeomorph_source
  have hGa : AnalyticAt ℝ e p := analyticAt_fst.prod hf
  have hInv : AnalyticAt ℝ e.symm (p.1, f p) := e.analyticAt_symm' he hGa hG.hasFDerivAt.fderiv
  let a (x : E) := (e.symm (x, f p)).2
  have hPair : AnalyticAt ℝ (fun x : E => (x, f p)) p.1 :=
    analyticAt_id.prod analyticAt_const
  have ha : AnalyticAt ℝ a p.1 :=
    analyticAt_snd.fun_comp (hInv.fun_comp_of_eq hPair rfl)
  refine ⟨a, ha, ?_⟩
  filter_upwards [e.open_source.mem_nhds he] with q hq
  intro hqf
  have hv : e q = (q.1, f p) := Prod.ext rfl hqf
  have hinv : e.symm (q.1, f p) = q := hv ▸ e.left_inv hq
  have hs := congrArg (fun q : E × F => q.2) hinv
  exact Prod.ext rfl hs

namespace RealAnalyticGeometry

private theorem regular_projection_closed_ball_patch
    {A : Set (E × F)} {f : E × F → F} (hA : IsSemianalytic A)
    {p : E × F} (hf : AnalyticAt ℝ f p)
    (hD : Function.Injective ((fderiv ℝ f p).comp (ContinuousLinearMap.inr ℝ E F)))
    (hzero : ∀ q ∈ A, f q = f p) :
    ∃ r > (0 : ℝ), IsSemianalytic (Prod.fst '' (A ∩ closedBall p r)) := by
  let _ := FiniteDimensional.completeSpace ℝ (E × F)
  obtain ⟨a, ha, hgraph⟩ := hf.exists_analytic_fiber_graph hD
  let Γ (x : E) := (x, a x)
  have hΓ : AnalyticAt ℝ Γ p.1 := analyticAt_id.prod ha
  obtain ⟨r₁, hr₁, hp₁⟩ := Metric.mem_nhds_iff.mp hgraph
  obtain ⟨r₂, hr₂, hp₂⟩ := Metric.mem_nhds_iff.mp hΓ.eventually_analyticAt
  let r := min (r₁ / 2) (r₂ / 2)
  have hr : 0 < r := lt_min (half_pos hr₁) (half_pos hr₂)
  have h₁ : closedBall p r ⊆ ball p r₁ :=
    closedBall_subset_ball ((min_le_left _ _).trans_lt (half_lt_self hr₁))
  have h₂ : closedBall p.1 r ⊆ ball p.1 r₂ :=
    closedBall_subset_ball ((min_le_right _ _).trans_lt (half_lt_self hr₂))
  have hB : IsSemianalytic (closedBall p r) := by
    rw [← Prod.eta p, ← closedBall_prod_same]
    exact (isSemianalytic_closedBall p.1 r).prod (isSemianalytic_closedBall p.2 r)
  have he : Prod.fst '' (A ∩ closedBall p r) =
      closedBall p.1 r ∩ Γ ⁻¹' (A ∩ closedBall p r) := by
    ext x
    constructor
    · rintro ⟨q, ⟨hq, hqb⟩, rfl⟩
      refine ⟨?_, ?_⟩
      · rw [← Prod.eta p, ← closedBall_prod_same] at hqb
        exact hqb.1
      · change (q.1, a q.1) ∈ A ∩ closedBall p r
        rw [hp₁ (h₁ hqb) (hzero q hq)]
        exact ⟨hq, hqb⟩
    · rintro ⟨_, hx⟩
      exact ⟨Γ x, hx, rfl⟩
  refine ⟨r, hr, ?_⟩
  rw [he]
  exact (hA.inter hB).inter_preimage_of_isClosed (isSemianalytic_closedBall _ _)
    isClosed_closedBall (fun x hx => hp₂ (h₂ hx))

/-- The first-coordinate projection of a semianalytic set is semianalytic
if its closure is compact and lies in a regular analytic fiber system.
The rank condition is only in the auxiliary variables. -/
theorem IsSemianalytic.fst_image_of_regular_fiber {A : Set (E × F)} {f : E × F → F}
    (hA : IsSemianalytic A) (hcompact : IsCompact (closure A))
    (hf : ∀ p ∈ closure A, AnalyticAt ℝ f p) (hzero : ∀ p ∈ closure A, f p = 0)
    (hD : ∀ p ∈ closure A,
      Function.Injective ((fderiv ℝ f p).comp (ContinuousLinearMap.inr ℝ E F))) :
    IsSemianalytic (Prod.fst '' A) := by
  classical
  have hpatch (p : closure A) : ∃ r > (0 : ℝ),
      IsSemianalytic (Prod.fst '' (A ∩ closedBall (p : E × F) r)) :=
    regular_projection_closed_ball_patch hA (hf p p.2) (hD p p.2) fun q hq =>
      (hzero q (subset_closure hq)).trans (hzero p p.2).symm
  choose r hr hsemi using hpatch
  have hcover : closure A ⊆ ⋃ p : closure A, ball (p : E × F) (r p) := by
    intro p hp
    exact mem_iUnion.mpr ⟨⟨p, hp⟩, mem_ball_self (hr ⟨p, hp⟩)⟩
  obtain ⟨I, hI⟩ := hcompact.elim_finite_subcover
    (fun p : closure A => ball (p : E × F) (r p)) (fun _ => isOpen_ball) hcover
  have he : Prod.fst '' A = ⋃ p ∈ I, Prod.fst '' (A ∩ closedBall (p : E × F) (r p)) := by
    ext x
    constructor
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨p, hp, hqp⟩ := mem_iUnion₂.mp (hI (subset_closure hq))
      exact mem_iUnion₂.mpr ⟨p, hp, q, ⟨hq, ball_subset_closedBall hqp⟩, rfl⟩
    · intro hx
      obtain ⟨p, _, q, ⟨hq, _⟩, rfl⟩ := mem_iUnion₂.mp hx
      exact ⟨q, hq, rfl⟩
  rw [he]
  exact IsSemianalytic.biUnion_finset (fun p _ => hsemi p)

/-- Such a regular projection has a subanalytic complement. -/
theorem IsSemianalytic.isSubanalytic_compl_fst_image_of_regular_fiber
    {A : Set (E × F)} {f : E × F → F} (hA : IsSemianalytic A)
    (hcompact : IsCompact (closure A))
    (hf : ∀ p ∈ closure A, AnalyticAt ℝ f p) (hzero : ∀ p ∈ closure A, f p = 0)
    (hD : ∀ p ∈ closure A,
      Function.Injective ((fderiv ℝ f p).comp (ContinuousLinearMap.inr ℝ E F))) :
    IsSubanalytic ((Prod.fst '' A)ᶜ) :=
  (hA.fst_image_of_regular_fiber hcompact hf hzero hD).compl.isSubanalytic

end RealAnalyticGeometry
