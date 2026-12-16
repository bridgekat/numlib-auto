/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Convex.Cone.InnerDual
import Numlib.Analysis.Convex.Recession.Cone
import Numlib.Analysis.Convex.Duality.PolarRelativeInterior

/-!
# Relative interior of the inner dual

For a closed convex cone, the relative interior of the dual consists of the vectors
that vanish precisely on the lineality space when paired with cone vectors.
Equivalently, the pairing is strictly positive on nonzero cone vectors orthogonal to
lineality. The same positivity condition characterizes bounded truncations of the
cone in the span of the dual.
-/

open Set ConvexAnalysis
open scoped Pointwise

namespace PointedCone

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Pairing a vector in the lineality space with any vector in the dual gives zero. -/
theorem inner_eq_zero_of_mem_lineal_of_mem_innerDual {C : PointedCone ℝ E} {x v : E}
    (hx : x ∈ C.lineal) (hv : v ∈ dual (innerₗ E) (C : Set E)) : inner ℝ x v = 0 := by
  have h := mem_dual.mp hv hx.1
  have hneg := mem_dual.mp hv hx.2
  simp only [innerₗ_apply_apply, inner_neg_left, neg_nonneg] at h hneg
  exact le_antisymm hneg h

/-- For a dual vector, the face of the cone on which the pairing vanishes is a
subspace exactly when it is the lineality space. -/
theorem innerDual_vanishingFace_eq_lineal_iff {C : PointedCone ℝ E} {v : E}
    (hv : v ∈ dual (innerₗ E) (C : Set E)) :
    (C : Set E) ∩ {x | inner ℝ x v = 0} = (C.lineal : Set E) ↔
      ∃ S : Submodule ℝ E, (C : Set E) ∩ {x | inner ℝ x v = 0} = (S : Set E) := by
  refine ⟨fun h => ⟨C.lineal, h⟩, ?_⟩
  rintro ⟨S, hS⟩
  apply Set.Subset.antisymm
  · intro x hx
    have hxS : x ∈ (S : Set E) := by rwa [← hS]
    have hnegS : -x ∈ (S : Set E) := S.neg_mem hxS
    rw [← hS] at hnegS
    exact ⟨hx.1, hnegS.1⟩
  · intro x hx
    exact ⟨hx.1, inner_eq_zero_of_mem_lineal_of_mem_innerDual hx hv⟩

variable [FiniteDimensional ℝ E]

/-- In the relative interior of the dual, the face where the inner product vanishes is
the lineality space. Conversely, any dual vector with that vanishing face is in the
relative interior. -/
theorem mem_intrinsicInterior_innerDual_iff (C : PointedCone ℝ E) (hC : IsClosed (C : Set E))
    {v : E} :
    v ∈ intrinsicInterior ℝ (dual (innerₗ E) (C : Set E) : Set E) ↔
      v ∈ dual (innerₗ E) (C : Set E) ∧
      (C : Set E) ∩ {x | inner ℝ x v = 0} = (C.lineal : Set E) := by
  let D := dual (innerₗ E) (C : Set E)
  have hneg : -v ∈ intrinsicInterior ℝ (polarCone (innerₗ E) (C : Set E)) ↔
      v ∈ intrinsicInterior ℝ (D : Set E) := by
    let negEquiv := (LinearIsometryEquiv.neg ℝ : E ≃ₗᵢ[ℝ] E).toAffineIsometryEquiv
    have he := negEquiv.intrinsicInterior_image (D : Set E)
    change intrinsicInterior ℝ ((fun x : E => -x) '' (D : Set E)) =
      (fun x : E => -x) '' intrinsicInterior ℝ (D : Set E) at he
    rw [polarCone_eq_neg_dual]
    simpa only [Set.image_neg_eq_neg, Set.mem_neg, neg_neg] using
      (Set.ext_iff.mp he (-v))
  have hchar (hv : v ∈ D) :
      v ∈ intrinsicInterior ℝ (D : Set E) ↔
        ∃ S : Submodule ℝ E, (C : Set E) ∩ {x | inner ℝ x v = 0} = (S : Set E) := by
    have hvneg : -v ∈ polarCone (innerₗ E) (C : Set E) := by
      rwa [polarCone_eq_neg_dual, Set.mem_neg, neg_neg]
    rw [← hneg, mem_intrinsicInterior_polarCone_iff_exists_submodule C hC hvneg]
    simp only [inner_neg_right, neg_eq_zero]
  refine ⟨fun h => ⟨intrinsicInterior_subset h, ?_⟩, fun ⟨hv, he⟩ => ?_⟩
  · exact (innerDual_vanishingFace_eq_lineal_iff (intrinsicInterior_subset h)).mpr
      ((hchar (intrinsicInterior_subset h)).mp h)
  · exact (hchar hv).mpr ((innerDual_vanishingFace_eq_lineal_iff hv).mp he)

/-- In the span of the dual, relative interior membership is equivalent to strict
positivity on the nonzero cone vectors in that span. -/
theorem mem_intrinsicInterior_innerDual_iff_pos (C : PointedCone ℝ E) (hC : IsClosed (C : Set E))
    {v : E} :
    v ∈ intrinsicInterior ℝ (dual (innerₗ E) (C : Set E) : Set E) ↔
      v ∈ Submodule.span ℝ (dual (innerₗ E) (C : Set E) : Set E) ∧
      ∀ x ∈ C, x ∈ Submodule.span ℝ (dual (innerₗ E) (C : Set E) : Set E) →
        x ≠ 0 → 0 < inner ℝ x v := by
  let _ := FiniteDimensional.completeSpace ℝ E
  rw [mem_intrinsicInterior_innerDual_iff C hC]
  constructor
  · rintro ⟨hv, he⟩
    refine ⟨Submodule.subset_span hv, fun x hx hxW hx0 => ?_⟩
    have hle : 0 ≤ inner ℝ x v := mem_dual.mp hv hx
    by_contra! h
    have hz : inner ℝ x v = 0 := le_antisymm h hle
    have hxL : x ∈ (C.lineal : Set E) := by
      rw [← he]
      exact ⟨hx, hz⟩
    rw [span_innerDual_eq_orthogonal_lineal C hC] at hxW
    exact hx0 (inner_self_eq_zero.mp (Submodule.inner_right_of_mem_orthogonal hxL hxW))
  · rw [span_innerDual_eq_orthogonal_lineal C hC]
    rintro ⟨hv, hp⟩
    have hsplit (x : E) (hx : x ∈ C) :
        ∃ y ∈ C, y ∈ C.linealᗮ ∧ inner ℝ x v = inner ℝ y v ∧
          (y = 0 → x ∈ C.lineal) := by
      let z := C.lineal.starProjection x
      have hz : z ∈ C.lineal := (C.lineal.orthogonalProjectionOnto x).property
      refine ⟨x - z, ?_, C.lineal.sub_starProjection_mem_orthogonal x, ?_, ?_⟩
      · rw [sub_eq_add_neg]
        exact C.add_mem hx hz.2
      · rw [inner_sub_left, Submodule.inner_right_of_mem_orthogonal hz hv, sub_zero]
      · exact fun h => sub_eq_zero.mp h ▸ hz
    constructor
    · apply mem_dual.mpr
      intro x hx
      obtain ⟨y, hy, hyW, he, _⟩ := hsplit x hx
      rw [innerₗ_apply_apply, he]
      by_cases hy0 : y = 0
      · simp [hy0]
      · exact (hp y hy hyW hy0).le
    · apply Set.Subset.antisymm
      · intro x hx
        obtain ⟨y, hy, hyW, he, hz⟩ := hsplit x hx.1
        apply hz
        by_contra hy0
        exact (hp y hy hyW hy0).ne' (he.symm.trans hx.2)
      · intro x hx
        exact ⟨hx.1, Submodule.inner_right_of_mem_orthogonal hx hv⟩

/-- Strict positivity on the nonzero cone vectors in the dual span is equivalent to
boundedness of every positive truncation in that span. -/
theorem innerDual_pos_iff_bounded (C : PointedCone ℝ E) (hC : IsClosed (C : Set E)) (v : E) :
    (∀ x ∈ C, x ∈ Submodule.span ℝ (dual (innerₗ E) (C : Set E) : Set E) →
      x ≠ 0 → 0 < inner ℝ x v) ↔
    ∀ η : ℝ, 0 < η → Bornology.IsBounded
      {x ∈ (C : Set E) ∩ (Submodule.span ℝ (dual (innerₗ E) (C : Set E) : Set E) : Set E) |
        inner ℝ x v ≤ η} := by
  let W := Submodule.span ℝ (dual (innerₗ E) (C : Set E) : Set E)
  let T := fun η : ℝ => {x ∈ (C : Set E) ∩ (W : Set E) | inner ℝ x v ≤ η}
  have hzero {η : ℝ} (hη : 0 ≤ η) : 0 ∈ T η := by
    exact ⟨⟨C.zero_mem, W.zero_mem⟩, by simpa only [inner_zero_left] using hη⟩
  have hbounded {η : ℝ} (hη : 0 ≤ η) :
      Bornology.IsBounded (T η) ↔ recessionCone (T η) = {0} := by
    have hconv : Convex ℝ (T η) :=
      ((C : ConvexCone ℝ E).convex.inter W.convex).inter
        (convex_halfSpace_le ((innerₗ E).flip v).isLinear η)
    have hhalfspace : IsClosed {x : E | inner ℝ x v ≤ η} :=
      isClosed_le (continuous_id.inner continuous_const) continuous_const
    have hclosed : IsClosed (T η) := (hC.inter W.isClosed_of_finiteDimensional).inter hhalfspace
    exact isBounded_iff_recessionCone_eq_zero hconv hclosed ⟨0, hzero hη⟩
  change (∀ x ∈ C, x ∈ W → x ≠ 0 → _) ↔ ∀ η : ℝ, 0 < η → Bornology.IsBounded (T η)
  constructor
  · intro hp η hη
    apply (hbounded hη.le).mpr
    apply Set.Subset.antisymm _ (by simp [zero_mem_recessionCone])
    intro d hd
    have hdT : d ∈ T η := by simpa using hd 0 (hzero hη.le) 1 zero_le_one
    apply Set.mem_singleton_iff.mpr
    by_contra hd0
    have hdv := hp d hdT.1.1 hdT.1.2 hd0
    let t := (η + 1) / inner ℝ d v
    have htd : t • d ∈ T η := by
      simpa only [zero_add] using hd 0 (hzero hη.le) t (div_nonneg (by linarith) hdv.le)
    have hle : inner ℝ (t • d) v ≤ η := htd.2
    rw [real_inner_smul_left] at hle
    dsimp [t] at hle
    rw [div_mul_cancel₀ _ hdv.ne'] at hle
    linarith
  · intro hb x hx hxW hx0
    by_contra! hnonpos
    have hxrec : x ∈ recessionCone (T 1) := by
      intro y hy t ht
      exact ⟨⟨C.add_mem hy.1.1 (C.smul_mem ht hx), W.add_mem hy.1.2 (W.smul_mem t hxW)⟩,
        by
          rw [inner_add_left, real_inner_smul_left]
          exact add_le_of_le_of_nonpos hy.2 (mul_nonpos_of_nonneg_of_nonpos ht hnonpos)⟩
    rw [(hbounded zero_le_one).mp (hb 1 zero_lt_one)] at hxrec
    exact hx0 (Set.mem_singleton_iff.mp hxrec)

end PointedCone
