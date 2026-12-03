/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Convex.Set.Face
import Numlib.Analysis.Variational.Inequality.Projection

/-!
# The normal cells of a closed convex set

A normal cell is the sum of a face and the normal cone at a relative interior point of that
face. The projected point and residual identify the unique decomposition of each point in
its normal cell. These decompositions show that the cells cover the ambient space and
that any two intersect at a common face.
-/

open Set
open scoped Pointwise

namespace ConvexAnalysis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {K F G : Set E} {x y p : E}

/-- At any point of a subset, the normals orthogonal to the direction to a relative
interior point of that subset are exactly the normals at the relative interior point. -/
theorem normalCone_eq_inter_orthogonal_of_mem_relint (hsub : F ⊆ K)
    (hx : x ∈ intrinsicInterior ℝ F) (hp : p ∈ F) :
    normalCone (innerₗ E) K x =
      normalCone (innerₗ E) K p ∩ {n | inner ℝ (x - p) n = 0} := by
  ext n
  constructor
  · intro hn
    have hmax : ∀ q ∈ F, innerₗ E q n ≤ innerₗ E x n :=
      fun q hq ↦ by
        have hq' := mem_normalCone.1 hn q (hsub hq)
        change (innerₗ E).flip n (q - x) ≤ 0 at hq'
        rwa [map_sub, sub_nonpos] at hq'
    have he := eq_of_isMaxOn_of_mem_relint (φ := (innerₗ E).flip n) hx hmax p hp
    change inner ℝ p n = inner ℝ x n at he
    refine ⟨mem_normalCone.2 fun q hq ↦ ?_, ?_⟩
    · simpa only [innerₗ_apply_apply, inner_sub_left, he] using (mem_normalCone.1 hn q hq)
    · change inner ℝ (x - p) n = 0
      rw [inner_sub_left, he, sub_self]
  · rintro ⟨hn, he⟩
    change inner ℝ (x - p) n = 0 at he
    rw [inner_sub_left, sub_eq_zero] at he
    refine mem_normalCone.2 fun q hq ↦ ?_
    simpa only [innerₗ_apply_apply, inner_sub_left, he] using (mem_normalCone.1 hn q hq)

private theorem normalCone_convex (K : Set E) (p : E) :
    Convex ℝ (normalCone (innerₗ E) K p) := by
  intro u hu v hv a b ha hb _
  refine mem_normalCone.2 fun q hq ↦ ?_
  have hu' := mem_normalCone.1 hu q hq
  have hv' := mem_normalCone.1 hv q hq
  rw [innerₗ_apply_apply] at hu' hv' ⊢
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha hu') (mul_nonpos_of_nonneg_of_nonpos hb hv')

/-- A normal cone at a relative interior point of a subset is an exposed face of the normal
cone at each point of that subset. -/
theorem isFace_normalCone_of_mem_relint (hsub : F ⊆ K)
    (hx : x ∈ intrinsicInterior ℝ F) (hp : p ∈ F) :
    IsFace (normalCone (innerₗ E) K p) (normalCone (innerₗ E) K x) := by
  rw [normalCone_eq_inter_orthogonal_of_mem_relint hsub hx hp]
  exact (normalCone_convex K p).isFace_inter_setOf_eq (g := innerₗ E (x - p))
    fun n hn ↦ mem_normalCone.1 hn x (hsub (intrinsicInterior_subset hx))

/-- The **normal cell** over a face $F$ of $K$ is the sum of $F$ and the normal cone to $K$
at a point $x$ of the relative interior of $F$. -/
noncomputable def normalCell (K F : Set E) (x : E) : Set E := F + normalCone (innerₗ E) K x

variable [FiniteDimensional ℝ E]

/-- A point of a normal cell has its metric projection in the corresponding face and its
projection residual in the corresponding normal cone. -/
theorem mem_normalCell_iff (hcl : IsClosed K) (hK : Convex ℝ K) (hF : F ⊆ K)
    (hx : x ∈ intrinsicInterior ℝ F) {z : E} :
    z ∈ normalCell K F x ↔
      bestApprox K z ∈ F ∧ z - bestApprox K z ∈ normalCone (innerₗ E) K x := by
  constructor
  · rintro ⟨p, hp, n, hn, rfl⟩
    have hpK := hF hp
    have hnp : n ∈ normalCone (innerₗ E) K p :=
      (isFace_normalCone_of_mem_relint hF hx hp).subset hn
    have hsub : p + n - p = n := add_sub_cancel_left p n
    have he := (bestApprox_eq_iff_sub_mem_normalCone ⟨p, hpK⟩ hcl hK (z := p + n) hpK).2
      (hsub.symm ▸ hnp)
    rw [he, hsub]
    exact ⟨hp, hn⟩
  · rintro ⟨hp, hn⟩
    exact ⟨_, hp, _, hn, by dsimp only; rw [add_comm, sub_add_cancel]⟩

/-- The cells of the nonempty faces of a nonempty closed convex set cover the entire
finite-dimensional space. Each relative interior point may serve as the reference point
of its face. -/
theorem iUnion_normalCell_eq_univ (hne : K.Nonempty) (hcl : IsClosed K)
    (hK : Convex ℝ K) :
    (⋃ (F : Set E) (_ : IsFace K F) (x : E) (_ : x ∈ intrinsicInterior ℝ F),
      normalCell K F x) = Set.univ := by
  refine Set.eq_univ_of_forall fun z ↦ ?_
  have hp := bestApprox_mem hne hcl hK z
  let p := bestApprox K z
  obtain ⟨F, hF, hx⟩ := exists_isFace_mem_relint hK hp
  refine mem_iUnion.2 ⟨F, mem_iUnion.2 ⟨hF, mem_iUnion.2 ⟨p, mem_iUnion.2 ⟨hx, ?_⟩⟩⟩⟩
  exact (mem_normalCell_iff hcl hK hF.subset hx).2
    ⟨intrinsicInterior_subset hx, (bestApprox_eq_iff_sub_mem_normalCone hne hcl hK hp).1 rfl⟩

/-- The intersection of two cells is the sum of the intersection of their faces and the
intersection of their normal cones. -/
theorem normalCell_inter (hcl : IsClosed K) (hK : Convex ℝ K) (hF : F ⊆ K) (hG : G ⊆ K)
    (hx : x ∈ intrinsicInterior ℝ F) (hy : y ∈ intrinsicInterior ℝ G) :
    normalCell K F x ∩ normalCell K G y =
      (F ∩ G) + (normalCone (innerₗ E) K x ∩ normalCone (innerₗ E) K y) := by
  ext z
  constructor
  · rintro ⟨h₁, h₂⟩
    obtain ⟨hpF, hnF⟩ := (mem_normalCell_iff hcl hK hF hx).1 h₁
    obtain ⟨hpG, hnG⟩ := (mem_normalCell_iff hcl hK hG hy).1 h₂
    exact ⟨_, ⟨hpF, hpG⟩, _, ⟨hnF, hnG⟩, by dsimp only; rw [add_comm, sub_add_cancel]⟩
  · rintro ⟨u, ⟨huF, huG⟩, v, ⟨hvF, hvG⟩, rfl⟩
    exact ⟨⟨u, huF, v, hvF, rfl⟩, ⟨u, huG, v, hvG, rfl⟩⟩

/-- Intersecting two normal cells gives a face of the first cell. The symmetric statement
follows by exchanging the cells. -/
theorem isFace_normalCell_inter (hcl : IsClosed K) (hK : Convex ℝ K)
    (hF : IsFace K F) (hG : IsFace K G) (hx : x ∈ intrinsicInterior ℝ F)
    (hy : y ∈ intrinsicInterior ℝ G) :
    IsFace (normalCell K F x) (normalCell K F x ∩ normalCell K G y) := by
  refine ⟨⟨inter_subset_left, ?_⟩,
    (hF.convex.add (normalCone_convex K x)).inter (hG.convex.add (normalCone_convex K y))⟩
  rintro z₁ ⟨u₁, hu₁, v₁, hv₁, rfl⟩ z₂ ⟨u₂, hu₂, v₂, hv₂, rfl⟩ z hz ⟨a, b, ha, hb, hab, rfl⟩
  let u := a • u₁ + b • u₂
  let v := a • v₁ + b • v₂
  have he : a • (u₁ + v₁) + b • (u₂ + v₂) = u + v := by
    dsimp only [u, v]
    simp only [smul_add]
    abel
  rw [he] at hz
  have hu := hF.convex hu₁ hu₂ ha.le hb.le hab
  have hv := (normalCone_convex K x) hv₁ hv₂ ha.le hb.le hab
  have huK := hF.subset hu
  have hvK := (isFace_normalCone_of_mem_relint hF.subset hx hu).subset hv
  have husub : u + v - u = v := add_sub_cancel_left u v
  have hp := (bestApprox_eq_iff_sub_mem_normalCone ⟨u, huK⟩ hcl hK (z := u + v) huK).2
    (husub.symm ▸ hvK)
  obtain ⟨huG, hvG⟩ := (mem_normalCell_iff hcl hK hG.subset hy).1 hz.2
  rw [hp] at huG hvG
  rw [husub] at hvG
  have hu₁G := hG.left_mem_of_mem_openSegment (hF.subset hu₁) (hF.subset hu₂) huG
    ⟨a, b, ha, hb, hab, rfl⟩
  have hNG := isFace_normalCone_of_mem_relint hG.subset hy huG
  have hsub := (isFace_normalCone_of_mem_relint hF.subset hx hu).subset
  have hv₁G := hNG.left_mem_of_mem_openSegment (hsub hv₁) (hsub hv₂) hvG
    ⟨a, b, ha, hb, hab, rfl⟩
  exact ⟨⟨u₁, hu₁, v₁, hv₁, rfl⟩, ⟨u₁, hu₁G, v₁, hv₁G, rfl⟩⟩

end ConvexAnalysis
