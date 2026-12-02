/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Sobolev.Boundary.Polygon.RegularOpenTriangulation

/-!
# Physical trace on the common side of two triangles

An open neighborhood of the shared open side inside the two closed triangles
has a fitted triangulation with these two elements. Its polygon trace gives
pointwise agreement of the continuous representatives of a common weak
Sobolev function along the entire closed side.
-/

open MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped ENNReal InnerProductSpace

namespace EuclideanSpace

noncomputable section

local notation "V" => EuclideanSpace ℝ (Fin 2)
local notation "H[" Ω "]" => SobolevEuclidean 2 1 2 Ω
local notation "μ[" Ω "]" => volume.restrict (Ω : Set V)

private def edgeHeight (P Q x : V) : ℝ := ⟪perp (Q - P), x - P⟫_ℝ

private theorem edgeHeight_mul_neg_of_disjoint {P Q R S : V}
    (hr : LinearIndependent ℝ ![Q - P, R - P])
    (hs : LinearIndependent ℝ ![Q - P, S - P])
    (hd : Disjoint (openTriangle P Q R) (openTriangle P Q S)) :
    edgeHeight P Q R * edgeHeight P Q S < 0 := by
  have hr₀ : edgeHeight P Q R ≠ 0 :=
    (linearIndependent_pair_iff_inner_perp_ne_zero _ _).mp hr
  have hs₀ : edgeHeight P Q S ≠ 0 :=
    (linearIndependent_pair_iff_inner_perp_ne_zero _ _).mp hs
  refine lt_of_le_of_ne (le_of_not_gt fun h => ?_) (mul_ne_zero hr₀ hs₀)
  obtain ⟨x, hx⟩ := openTriangle_inter_nonempty_of_same_side h
  exact Set.disjoint_left.mp hd hx.1 hx.2

private theorem edgeHeight_affine (P Q R : V) (s t : ℝ) :
    edgeHeight P Q (P + s • (Q - P) + t • (R - P)) = t * edgeHeight P Q R := by
  unfold edgeHeight
  rw [show P + s • (Q - P) + t • (R - P) - P = s • (Q - P) + t • (R - P) by abel,
    inner_add_right, inner_smul_right, inner_smul_right, inner_perp_self, mul_zero, zero_add]

private theorem edgeHeight_eq_zero_of_mem_segment {P Q x : V} (hx : x ∈ segment ℝ P Q) :
    edgeHeight P Q x = 0 := by
  obtain ⟨s, _, rfl⟩ := (segment_eq_image_lineMap ℝ P Q) ▸ hx
  rw [AffineMap.lineMap_apply_module']
  have he := edgeHeight_affine P Q P s 0
  simpa only [zero_smul, add_zero, zero_mul, add_comm] using he

private theorem closedTriangles_inter_subset {P Q R S : V}
    (h : edgeHeight P Q R * edgeHeight P Q S < 0) :
    closedTriangle P Q R ∩ closedTriangle P Q S ⊆ segment ℝ P Q := by
  intro x hx
  obtain ⟨s, t, hs, ht, hst, he⟩ := mem_closedTriangle.1 hx.1
  obtain ⟨a, b, _, hb, _, he'⟩ := mem_closedTriangle.1 hx.2
  have hEq : t * edgeHeight P Q R = b * edgeHeight P Q S := by
    rw [← edgeHeight_affine P Q R s, ← edgeHeight_affine P Q S a, ← he, ← he']
  have ht₀ : t = 0 := by
    by_contra! ht₀
    have htpos := lt_of_le_of_ne ht ht₀.symm
    rcases mul_neg_iff.mp h with ⟨hr, hs'⟩ | ⟨hr, hs'⟩
    · exact (mul_pos htpos hr).not_ge (hEq.symm ▸ mul_nonpos_of_nonneg_of_nonpos hb hs'.le)
    · exact (mul_neg_of_pos_of_neg htpos hr).not_ge
        (hEq.symm ▸ mul_nonneg hb hs'.le)
  rw [segment_eq_image_lineMap]
  refine ⟨s, ⟨hs, by linarith⟩, ?_⟩
  rw [AffineMap.lineMap_apply_module', he, ht₀, zero_smul, add_zero, add_comm]

/-- The open common edge of two nondegenerate triangles with disjoint
interiors is in the interior of their closed union. -/
theorem openSegment_subset_interior_union_closedTriangles {P Q R S : V}
    (hr : LinearIndependent ℝ ![Q - P, R - P])
    (hs : LinearIndependent ℝ ![Q - P, S - P])
    (hd : Disjoint (openTriangle P Q R) (openTriangle P Q S)) :
    openSegment ℝ P Q ⊆ interior (closedTriangle P Q R ∪ closedTriangle P Q S) :=
  Triangulation.openSegment_subset_interior_closedTriangle_union hr hs
    (edgeHeight_mul_neg_of_disjoint hr hs hd)

private def sharedTriangleDomain (Ω : Opens V) (P Q R S : V) : Opens V :=
  Ω ⊓ ⟨interior (closedTriangle P Q R ∪ closedTriangle P Q S), isOpen_interior⟩

private def sharedTriangleTriangulation {Ω : Opens V} {P Q R S : V}
    (hr : LinearIndependent ℝ ![Q - P, R - P])
    (hs : LinearIndependent ℝ ![Q - P, S - P])
    (hopp : edgeHeight P Q R * edgeHeight P Q S < 0)
    (hrΩ : openTriangle P Q R ⊆ Ω) (hsΩ : openTriangle P Q S ⊆ Ω)
    (hd : Disjoint (openTriangle P Q R) (openTriangle P Q S)) :
    Triangulation (sharedTriangleDomain Ω P Q R S) := by
  classical
  let Tr : Fin 3 → V := ![P, Q, R]
  let Ts : Fin 3 → V := ![P, Q, S]
  have hr' : LinearIndependent ℝ ![Tr 1 - Tr 0, Tr 2 - Tr 0] := hr
  have hs' : LinearIndependent ℝ ![Ts 1 - Ts 0, Ts 2 - Ts 0] := hs
  have hinter : closedTriangle P Q R ∩ closedTriangle P Q S ⊆ segment ℝ P Q :=
    closedTriangles_inter_subset hopp
  refine { elems := {Tr, Ts}
           linearIndependent := ?_
           openTriangle_subset := ?_
           subset_iUnion := ?_
           disjoint := ?_
           conforming := ?_ }
  · intro T h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl
    · exact hr'
    · exact hs'
  · intro T h x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl
    · exact ⟨hrΩ hx, interior_maximal ((openTriangle_subset_closedTriangle P Q R).trans
        subset_union_left) (isOpen_openTriangle P Q R hr) hx⟩
    · exact ⟨hsΩ hx, interior_maximal ((openTriangle_subset_closedTriangle P Q S).trans
        subset_union_right) (isOpen_openTriangle P Q S hs) hx⟩
  · intro x hx
    rcases interior_subset hx.2 with hx | hx
    · exact mem_iUnion.2 ⟨Tr, mem_iUnion.2 ⟨by simp, hx⟩⟩
    · exact mem_iUnion.2 ⟨Ts, mem_iUnion.2 ⟨by simp, hx⟩⟩
  · intro T h T' h' hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at h h'
    rcases h with rfl | rfl <;> rcases h' with rfl | rfl
    · exact (hne rfl).elim
    · exact hd
    · exact hd.symm
    · exact (hne rfl).elim
  · intro T h T' h' hne x hx hx'
    simp only [Finset.mem_insert, Finset.mem_singleton] at h h'
    rcases h with rfl | rfl <;> rcases h' with rfl | rfl
    · exact (hne rfl).elim
    · exact Or.inr ⟨0, 1, 0, 1, by decide, rfl, rfl, hinter ⟨hx, hx'⟩⟩
    · exact Or.inr ⟨0, 1, 0, 1, by decide, rfl, rfl, hinter ⟨hx', hx⟩⟩
    · exact (hne rfl).elim

private theorem baseIndex_of_segment_subset {P Q R : V} (hr : edgeHeight P Q R ≠ 0)
    (a : Fin 3)
    (h : segment ℝ (![P, Q, R] a) (![P, Q, R] (a + 1)) ⊆ segment ℝ P Q) : a = 0 := by
  fin_cases a
  · rfl
  · have hR : R ∈ segment ℝ P Q := h (right_mem_segment ℝ _ _)
    exact (hr (edgeHeight_eq_zero_of_mem_segment hR)).elim
  · have hR : R ∈ segment ℝ P Q := h (left_mem_segment ℝ _ _)
    exact (hr (edgeHeight_eq_zero_of_mem_segment hR)).elim

/-- Let two nondegenerate triangles with disjoint interiors have common edge
$[P,Q]$. If the two interiors and the open edge lie in the ambient open set,
continuous representatives of its weak $H^1$ function on the two closed
triangles agree pointwise on the closed edge. -/
theorem eqOn_segment_of_memSobolev_of_two_triangles {Ω : Opens V} {P Q R S : V}
    (hr : LinearIndependent ℝ ![Q - P, R - P])
    (hs : LinearIndependent ℝ ![Q - P, S - P])
    (hrΩ : openTriangle P Q R ⊆ Ω) (hsΩ : openTriangle P Q S ⊆ Ω)
    (hd : Disjoint (openTriangle P Q R) (openTriangle P Q S))
    (heΩ : openSegment ℝ P Q ⊆ Ω)
    (u : H[Ω]) {f g : V → ℝ}
    (hf : fn u =ᵐ[volume.restrict (openTriangle P Q R)] f)
    (hg : fn u =ᵐ[volume.restrict (openTriangle P Q S)] g)
    (hfc : ContinuousOn f (closedTriangle P Q R))
    (hgc : ContinuousOn g (closedTriangle P Q S)) :
    EqOn f g (segment ℝ P Q) := by
  classical
  have hr₀ : edgeHeight P Q R ≠ 0 :=
    (linearIndependent_pair_iff_inner_perp_ne_zero _ _).mp hr
  have hs₀ : edgeHeight P Q S ≠ 0 :=
    (linearIndependent_pair_iff_inner_perp_ne_zero _ _).mp hs
  have hopp := edgeHeight_mul_neg_of_disjoint hr hs hd
  let Ω' := sharedTriangleDomain Ω P Q R S
  let T := sharedTriangleTriangulation hr hs hopp hrΩ hsΩ hd
  let A : T.elems := ⟨![P, Q, R], by
    change ![P, Q, R] ∈ ({![P, Q, R], ![P, Q, S]} : Finset (Fin 3 → V))
    simp⟩
  let B : T.elems := ⟨![P, Q, S], by
    change ![P, Q, S] ∈ ({![P, Q, R], ![P, Q, S]} : Finset (Fin 3 → V))
    simp⟩
  have hAB : A ≠ B := by
    intro h
    have he : R = S := congrArg (fun i : T.elems => i.val 2) h
    rw [← he] at hopp
    exact (mul_self_nonneg (edgeHeight P Q R)).not_gt hopp
  have hcases (X : T.elems) : X = A ∨ X = B := by
    have hX := X.property
    change X.val ∈ ({![P, Q, R], ![P, Q, S]} : Finset (Fin 3 → V)) at hX
    simp only [Finset.mem_insert, Finset.mem_singleton] at hX
    exact hX.imp Subtype.ext Subtype.ext
  have hEO : openSegment ℝ P Q ⊆ Ω' := fun x hx =>
    ⟨heΩ hx, Triangulation.openSegment_subset_interior_closedTriangle_union hr hs hopp hx⟩
  have hinter : closedTriangle P Q R ∩ closedTriangle P Q S ⊆ segment ℝ P Q :=
    closedTriangles_inter_subset hopp
  have hI : T.InteriorEdgesSubset := by
    intro X a ha
    obtain ⟨Y, b, hp⟩ := (T.not_isBoundaryEdge_iff_exists_partner X a).mp ha
    have hseg : segment ℝ (X.val a) (X.val (a + 1)) ⊆ segment ℝ P Q := by
      intro x hx
      have hX := T.segment_subset_closedK X a (a + 1) hx
      have hY := T.segment_subset_closedK Y b (b + 1) (hp.segment_eq ▸ hx)
      rcases hcases X with rfl | rfl <;> rcases hcases Y with rfl | rfl
      · exact (hp.1 rfl).elim
      · exact hinter ⟨hX, hY⟩
      · exact hinter ⟨hY, hX⟩
      · exact (hp.1 rfl).elim
    rcases hcases X with rfl | rfl
    · have ha₀ := baseIndex_of_segment_subset hr₀ a hseg
      subst a
      exact hEO
    · have ha₀ := baseIndex_of_segment_subset hs₀ a hseg
      subst a
      exact hEO
  have hp : T.IsPartner A 0 B 0 := ⟨hAB.symm, Or.inl ⟨rfl, rfl⟩⟩
  let u' : H[Ω'] := restrictL ℝ (OrthonormalBasis.toBasis (basisFun (Fin 2) ℝ))
    1 2 volume (inf_le_left : Ω' ≤ Ω) u
  let v (X : T.elems) := if X = A then f else g
  have hvA : v A = f := ite_eq_left rfl
  have hvB : v B = g := ite_eq_right hAB.symm
  have hvc (X : T.elems) : ContinuousOn (v X) (T.closedK X) := by
    rcases hcases X with rfl | rfl
    · rw [hvA]
      exact hfc
    · rw [hvB]
      exact hgc
  have hvr (X : T.elems) : fn u' =ᵐ[volume.restrict (T.K X)] v X := by
    have hu : fn u' =ᵐ[volume.restrict (T.K X)] fn u :=
      ae_restrict_of_ae_restrict_of_subset (T.K_subset X)
        (fn_restrictL (inf_le_left : Ω' ≤ Ω) u)
    rcases hcases X with rfl | rfl
    · rw [hvA]
      exact hu.trans hf
    · rw [hvB]
      exact hu.trans hg
  have h := T.eqOn_partner_of_memSobolev_of_continuousOn hI ENNReal.ofNat_ne_top u' hvc hvr hp
  rwa [hvA, hvB] at h

end
end EuclideanSpace
