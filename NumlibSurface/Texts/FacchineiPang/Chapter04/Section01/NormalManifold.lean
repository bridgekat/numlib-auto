/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Numlib.Analysis.Convex.Polyhedral.Calculus
import Numlib.Analysis.InnerProductSpace.Projection.NormalManifold

/-!
# The normal manifold of a polyhedron

Section 4.1.1 of [facchinei2003finite] studies the cells formed by adding each nonempty
face of a polyhedron to the normal cone at a relative interior point of that face.
-/

open ConvexAnalysis Set
open scoped Pointwise

namespace FacchineiPang.Chapter04

/-- **Theorem 4.1.8** of [facchinei2003finite]. The normal cells of a nonempty polyhedron
cover the ambient space. Two cells intersect in the sum of the intersection of their
faces and the intersection of their normal cones, and that intersection is a common face.

**Reading.** Clause (a) on printed page 350 has a plus sign between the normal cones. The
proof uses their intersection, as does the formal statement. Nonemptiness is explicit.
The cells are indexed geometrically by faces and their relative interior points. -/
theorem theorem_4_1_8 {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK : Polyhedral K) (hne : K.Nonempty) :
    (⋃ (F : Set (EuclideanSpace ℝ (Fin n))) (_ : IsFace K F)
      (x : EuclideanSpace ℝ (Fin n)) (_ : x ∈ intrinsicInterior ℝ F),
      normalCell K F x) = Set.univ ∧
    ∀ {F G : Set (EuclideanSpace ℝ (Fin n))} {x y : EuclideanSpace ℝ (Fin n)},
      IsFace K F → IsFace K G → x ∈ intrinsicInterior ℝ F → y ∈ intrinsicInterior ℝ G →
        normalCell K F x ∩ normalCell K G y =
          (F ∩ G) + (normalCone (innerₗ _) K x ∩ normalCone (innerₗ _) K y) ∧
        IsFace (normalCell K F x) (normalCell K F x ∩ normalCell K G y) ∧
        IsFace (normalCell K G y) (normalCell K F x ∩ normalCell K G y) := by
  refine ⟨iUnion_normalCell_eq_univ hne hK.isClosed hK.convex,
    fun hF hG hx hy ↦ ⟨normalCell_inter hK.isClosed hK.convex hF.subset hG.subset hx hy,
      isFace_normalCell_inter hK.isClosed hK.convex hF hG hx hy, ?_⟩⟩
  rw [inter_comm]
  exact isFace_normalCell_inter hK.isClosed hK.convex hG hF hy hx

/-- The set $[0,\infty)$ gives a counterexample to the formula in the printed clause (a)
of Theorem 4.1.8 of [facchinei2003finite]. The face $\{0\}$ has normal cell $(-\infty,0]$,
whereas the face $[0,\infty)$ has normal cell $[0,\infty)$. Their cells meet at zero, and
using the sum of the normal cones on the right side would also include $-1$. -/
theorem theorem_4_1_8_normal_sum_counterexample :
    let K : Set ℝ := Ici 0
    let F : Set ℝ := {0}
    Polyhedral K ∧ IsFace K F ∧ IsFace K K ∧ F ≠ K ∧ (0 : ℝ) ∈ intrinsicInterior ℝ F ∧
      (1 : ℝ) ∈ intrinsicInterior ℝ K ∧
      (normalCell K F 0 ∩ normalCell K K 1).Nonempty ∧
      normalCell K F 0 ∩ normalCell K K 1 ≠
        (F ∩ K) + (normalCone (innerₗ ℝ) K 0 + normalCone (innerₗ ℝ) K 1) := by
  dsimp only
  let K : Set ℝ := Ici 0
  let F : Set ℝ := {0}
  change Polyhedral K ∧ IsFace K F ∧ IsFace K K ∧ F ≠ K ∧ (0 : ℝ) ∈ intrinsicInterior ℝ F ∧
    (1 : ℝ) ∈ intrinsicInterior ℝ K ∧ (normalCell K F 0 ∩ normalCell K K 1).Nonempty ∧ _
  have hK : Convex ℝ K := convex_Ici 0
  have hkP : Polyhedral K := by
    convert polyhedral_halfSpace (-(LinearMap.id : ℝ →ₗ[ℝ] ℝ)) 0 using 1
    ext q
    simp [K]
  have hF : IsFace K F := by
    have h := hK.isFace_inter_setOf_eq (g := -(LinearMap.id : ℝ →ₗ[ℝ] ℝ)) (α := 0)
      (fun _ (hx : 0 ≤ _) ↦ neg_nonpos.mpr hx)
    have he : K ∩ {w | (-(LinearMap.id : ℝ →ₗ[ℝ] ℝ)) w = 0} = F := by
      ext w
      simp [K, F]
    exact he ▸ h
  have hx : (0 : ℝ) ∈ intrinsicInterior ℝ F := by simp [F, intrinsicInterior_singleton]
  have hy : (1 : ℝ) ∈ intrinsicInterior ℝ K := by
    change (1 : ℝ) ∈ intrinsicInterior ℝ (Ici 0)
    rw [intrinsicInterior_Ici]
    exact show 0 < (1 : ℝ) from zero_lt_one
  have h0 : 0 ∈ K := show (0 : ℝ) ≤ 0 from le_rfl
  have hz (p : ℝ) : (0 : ℝ) ∈ normalCone (innerₗ ℝ) K p := by
    simp only [mem_normalCone, innerₗ_apply_apply, inner_zero_right, le_refl, implies_true]
  have hneg : (-1 : ℝ) ∈ normalCone (innerₗ ℝ) K 0 := by
    refine mem_normalCone.2 fun q (hq : 0 ≤ q) ↦ ?_
    simpa [innerₗ_apply_apply, Real.inner_apply] using neg_nonpos.mpr hq
  have hn₁ : normalCone (innerₗ ℝ) K 1 = {0} := by
    refine Set.Subset.antisymm (fun v hv ↦ ?_) (Set.singleton_subset_iff.2 (hz 1))
    have h₀ := mem_normalCone.1 hv 0 (by simp [K])
    have h₂ := mem_normalCone.1 hv 2 (by norm_num [K])
    simp only [innerₗ_apply_apply, Real.inner_apply] at h₀ h₂
    exact Set.mem_singleton_iff.2 (by linarith)
  have hne : F ≠ K := by
    intro he
    have h₁ : (1 : ℝ) ∈ K := intrinsicInterior_subset hy
    have hF₁ : (1 : ℝ) ∈ F := he.symm ▸ h₁
    simp [F] at hF₁
  refine ⟨hkP, hF, hK.isFace_self, hne, hx, hy, ⟨0, ?_, ?_⟩, ?_⟩
  · exact ⟨0, rfl, 0, hz 0, zero_add 0⟩
  · exact ⟨0, h0, 0, hz 1, zero_add 0⟩
  · intro he
    have hnegR : (-1 : ℝ) ∈ (F ∩ K) +
        (normalCone (innerₗ ℝ) K 0 + normalCone (innerₗ ℝ) K 1) :=
      ⟨0, ⟨rfl, h0⟩, -1, ⟨-1, hneg, 0, hz 1, add_zero _⟩, zero_add _⟩
    have hnegL : (-1 : ℝ) ∈ normalCell K K 1 := (he.symm ▸ hnegR).2
    rcases hnegL with ⟨p, (hp : 0 ≤ p), u, hu, hpu⟩
    rw [hn₁] at hu
    obtain rfl := Set.mem_singleton_iff.1 hu
    linarith

end FacchineiPang.Chapter04
