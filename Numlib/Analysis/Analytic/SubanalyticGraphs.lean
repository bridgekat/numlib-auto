/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Analytic.LowerEnvelopeComparison
import Numlib.Analysis.Analytic.SubanalyticClosure

/-!
# Graph operations and compact lower envelopes
-/

open Bornology Set

namespace RealAnalyticGeometry

variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]

/-- The two components of a pair map give the subanalytic graph of the pair. -/
theorem isSubanalytic_graph_pair {S : Set E} {f : E → F} {g : E → G}
    (hf : IsSubanalytic ((fun x ↦ (x, f x)) '' S))
    (hg : IsSubanalytic ((fun x ↦ (x, g x)) '' S)) :
    IsSubanalytic ((fun x ↦ (x, f x, g x)) '' S) := by
  let p (w : E × (F × G)) := (w.1, w.2.1)
  let q (w : E × (F × G)) := (w.1, w.2.2)
  have hp : AnalyticOnNhd ℝ p univ := analyticOnNhd_fst.prod
    (analyticOnNhd_fst.comp analyticOnNhd_snd (mapsTo_univ _ _))
  have hq : AnalyticOnNhd ℝ q univ := analyticOnNhd_fst.prod
    (analyticOnNhd_snd.comp analyticOnNhd_snd (mapsTo_univ _ _))
  convert (hf.preimage hp).inter (hg.preimage hq) using 1
  ext ⟨x, y, z⟩
  constructor
  · rintro ⟨u, hu, he⟩
    cases he
    exact ⟨⟨x, hu, rfl⟩, ⟨x, hu, rfl⟩⟩
  · rintro ⟨⟨u, hu, he⟩, ⟨v, hv, hv'⟩⟩
    have hx : u = x := congrArg Prod.fst he
    have hx' : v = x := congrArg Prod.fst hv'
    subst u
    subst v
    have hy : f x = y := congrArg (fun p : E × F ↦ p.2) he
    have hz : g x = z := congrArg (fun p : E × G ↦ p.2) hv'
    exact ⟨x, hu, Prod.ext rfl (Prod.ext hy hz)⟩

/-- Taking absolute values preserves subanalyticity of a real-valued graph. -/
theorem isSubanalytic_graph_abs {S : Set E} {f : E → ℝ}
    (hf : IsSubanalytic ((fun x ↦ (x, f x)) '' S)) :
    IsSubanalytic ((fun x ↦ (x, |f x|)) '' S) := by
  let r (z : E × ℝ) := (z.1, -z.2)
  let H := {z : E × ℝ | 0 ≤ z.2}
  have hr : AnalyticOnNhd ℝ r univ := analyticOnNhd_fst.prod analyticOnNhd_snd.neg
  have hH : IsSubanalytic H :=
    (isSemianalytic_setOf_le analyticOnNhd_const analyticOnNhd_snd).isSubanalytic
  convert (hf.union (hf.preimage hr)).inter hH using 1
  ext ⟨x, y⟩
  constructor
  · rintro ⟨u, hu, hu'⟩
    cases hu'
    refine ⟨?_, ?_⟩
    swap
    · change 0 ≤ |f x|
      exact abs_nonneg _
    by_cases h : 0 ≤ f x
    · exact Or.inl ⟨x, hu, Prod.ext rfl (abs_of_nonneg h).symm⟩
    · exact Or.inr ⟨x, hu, Prod.ext rfl (by
        change f x = -|f x|
        rw [abs_of_nonpos (le_of_not_ge h), neg_neg])⟩
  · rintro ⟨h, hy⟩
    change 0 ≤ y at hy
    rcases h with ⟨u, hu, he⟩ | ⟨u, hu, he⟩
    · have hx : u = x := congrArg Prod.fst he
      have hy' : f u = y := congrArg Prod.snd he
      exact ⟨u, hu, Prod.ext hx (by change |f u| = y; rw [hy', abs_of_nonneg hy])⟩
    · have hx : u = x := congrArg Prod.fst he
      have hy' : f u = -y := congrArg Prod.snd he
      exact ⟨u, hu, Prod.ext hx (by change |f u| = y; rw [hy', abs_neg, abs_of_nonneg hy])⟩

/-- A continuous map with subanalytic graph maps a compact domain to a subanalytic set. -/
theorem isSubanalytic_image_of_compact_graph {S : Set E} {f : E → F}
    (hS : IsCompact S) (hf : ContinuousOn f S)
    (hg : IsSubanalytic ((fun x ↦ (x, f x)) '' S)) : IsSubanalytic (f '' S) := by
  have hC : IsCompact ((fun x ↦ (x, f x)) '' S) := hS.image_of_continuousOn
    (continuousOn_id.prodMk hf)
  have hp := hg.image_snd_of_isCompact_closure (by rw [hC.isClosed.closure_eq]; exact hC)
  simpa only [image_image, Function.comp_def] using hp

/-- Bounded subanalytic projections allow universal comparisons once
complementation for bounded subanalytic sets is available. -/
theorem IsSubanalytic.inter_compl_projection_of_complement {P : Set E} {R : Set (E × F)}
    (hP : IsSubanalytic P) (hR : IsSubanalytic R) (hRb : IsBounded R)
    (hcomp : ∀ Q : Set E, IsBounded Q → IsSubanalytic Q → IsSubanalytic Qᶜ) :
    IsSubanalytic (P ∩ (Prod.fst '' R)ᶜ) :=
  hP.inter (hcomp _ hRb.image_fst (hR.image_fst_of_isCompact_closure hRb.isCompact_closure))

/-- The compact planar power-comparison lower envelope is subanalytic
provided complements of bounded subanalytic subsets of the plane are subanalytic. -/
theorem isSubanalytic_powerComparisonLowerEnvelope_of_complement {S : Set E}
    {f g : E → ℝ} (hS : IsCompact S) (hf : ContinuousOn f S) (hg : ContinuousOn g S)
    (hfs : IsSubanalytic ((fun x ↦ (x, f x)) '' S))
    (hgs : IsSubanalytic ((fun x ↦ (x, g x)) '' S))
    (hcomp : ∀ Q : Set (ℝ × ℝ), IsBounded Q → IsSubanalytic Q → IsSubanalytic Qᶜ) :
    IsSubanalytic (powerComparisonLowerEnvelope S f g) := by
  let P := (fun x ↦ (|g x|, |f x|)) '' S
  have hPs : IsSubanalytic P :=
    isSubanalytic_image_of_compact_graph hS (hg.abs.prodMk hf.abs)
      (isSubanalytic_graph_pair (isSubanalytic_graph_abs hgs) (isSubanalytic_graph_abs hfs))
  have hPb : IsBounded P := (hS.image_of_continuousOn (hg.abs.prodMk hf.abs)).isBounded
  let q (z : (ℝ × ℝ) × ℝ) := (z.1.1, z.2)
  let W := {z : (ℝ × ℝ) × ℝ | z.2 < z.1.2}
  let R := (Prod.fst ⁻¹' P ∩ q ⁻¹' P) ∩ W
  have hq : AnalyticOnNhd ℝ q univ :=
    (analyticOnNhd_fst.comp analyticOnNhd_fst (mapsTo_univ _ _)).prod analyticOnNhd_snd
  have hW : IsSubanalytic W :=
    (isSemianalytic_setOf_lt analyticOnNhd_snd
      (analyticOnNhd_snd.comp analyticOnNhd_fst (mapsTo_univ _ _))).isSubanalytic
  have hR : IsSubanalytic R := ((hPs.preimage analyticOnNhd_fst).inter (hPs.preimage hq)).inter hW
  have hRb : IsBounded R := (hPb.prod hPb.image_snd).subset fun z hz ↦
    ⟨hz.1.1, ⟨q z, hz.1.2, rfl⟩⟩
  convert hPs.inter_compl_projection_of_complement hR hRb hcomp using 1
  ext p
  constructor
  · rintro ⟨x, hx, hpx, hpy, hmin⟩
    refine ⟨⟨x, hx, Prod.ext hpx hpy⟩, ?_⟩
    rintro ⟨⟨z, w⟩, hw, hz⟩
    change z = p at hz
    subst z
    obtain ⟨y, hy, he⟩ := hw.1.2
    have ht : w < p.2 := hw.2
    have hy' : |f y| = w := congrArg Prod.snd he
    rw [← hy'] at ht
    exact (not_lt_of_ge (hmin y hy (congrArg Prod.fst he))) ht
  · rintro ⟨⟨x, hx, he⟩, hp⟩
    refine ⟨x, hx, congrArg Prod.fst he, congrArg Prod.snd he, fun y hy hgy ↦ ?_⟩
    by_contra! hlt
    exact hp ⟨(p, |f y|), ⟨⟨⟨x, hx, he⟩, ⟨y, hy, Prod.ext hgy rfl⟩⟩, hlt⟩, rfl⟩

end RealAnalyticGeometry
