/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Convex.Cone.DualRelativeInterior
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Relative interior of the dual cone

Section 2.4.1 of [facchinei2003finite] characterizes relative interior membership in the
dual cone by strict positivity, bounded truncations, and the vanishing face.
-/

open Set

namespace FacchineiPang.Chapter02

variable {n : ℕ}

local notation "Rⁿ" => EuclideanSpace ℝ (Fin n)

/-- **Proposition 2.4.1** of [facchinei2003finite], with the dual-span membership
condition added in (b) and (c). Relative interior membership in the dual of a closed
convex cone is equivalent to strict positivity on the nonzero cone vectors in the
dual span, boundedness of all positive truncations in that span, and the vanishing face
being a subspace for a dual vector. When any condition holds, the face is the lineality
space.

The extra membership condition is necessary. For the whole space as a cone, its dual
span is zero. Both the printed positivity test and the printed boundedness test then
hold for any vector, while the dual contains only zero. -/
theorem proposition_2_4_1 (C : PointedCone ℝ Rⁿ) (hC : IsClosed (C : Set Rⁿ)) (v : Rⁿ) :
    let D := PointedCone.dual (innerₗ Rⁿ) (C : Set Rⁿ)
    let W := Submodule.span ℝ (D : Set Rⁿ)
    let Z := (C : Set Rⁿ) ∩ {x | inner ℝ x v = 0}
    let a := v ∈ intrinsicInterior ℝ (D : Set Rⁿ)
    let b := v ∈ W ∧ ∀ x ∈ C, x ∈ W → x ≠ 0 → 0 < inner ℝ x v
    let c := v ∈ W ∧ ∀ η : ℝ, 0 < η →
      Bornology.IsBounded {x ∈ (C : Set Rⁿ) ∩ (W : Set Rⁿ) | inner ℝ x v ≤ η}
    let d := v ∈ D ∧ ∃ S : Submodule ℝ Rⁿ, Z = (S : Set Rⁿ)
    (a ↔ b) ∧ (a ↔ c) ∧ (a ↔ d) ∧ (a → Z = (C.lineal : Set Rⁿ)) := by
  dsimp only
  have hab := C.mem_intrinsicInterior_innerDual_iff_pos hC (v := v)
  have haz := C.mem_intrinsicInterior_innerDual_iff hC (v := v)
  refine ⟨hab, hab.trans (and_congr Iff.rfl (C.innerDual_pos_iff_bounded hC v)),
    ⟨fun ha => ?_, ?_⟩, fun ha => (haz.mp ha).2⟩
  · exact ⟨(haz.mp ha).1, C.lineal, (haz.mp ha).2⟩
  · rintro ⟨hv, hface⟩
    exact haz.mpr ⟨hv, (PointedCone.innerDual_vanishingFace_eq_lineal_iff hv).mpr hface⟩

/-- In Proposition 2.4.1 as printed, the whole real line as the cone and $v=1$
satisfy (b) and (c) but fail (a) and the dual membership required by (d). -/
theorem proposition_2_4_1_counterexample :
    let C : Set ℝ := univ
    let D := PointedCone.dual (innerₗ ℝ) C
    let W := Submodule.span ℝ (D : Set ℝ)
    let v : ℝ := 1
    ¬ (v ∈ intrinsicInterior ℝ (D : Set ℝ)) ∧
      (∀ x ∈ C, x ∈ W → x ≠ 0 → 0 < inner ℝ x v) ∧
      (∀ η : ℝ, 0 < η → Bornology.IsBounded {x ∈ C ∩ (W : Set ℝ) | inner ℝ x v ≤ η}) ∧
      v ∉ D := by
  dsimp only
  have hD : (PointedCone.dual (innerₗ ℝ) (univ : Set ℝ) : Set ℝ) = {0} := by
    ext v
    refine ⟨fun hv => ?_, fun hv => ?_⟩
    · have h := PointedCone.mem_dual.mp hv (mem_univ (-v))
      rw [innerₗ_apply_apply, inner_neg_left, neg_nonneg] at h
      exact Set.mem_singleton_iff.mpr (real_inner_self_nonpos.mp h)
    · rw [Set.mem_singleton_iff.mp hv]
      exact (PointedCone.dual (innerₗ ℝ) (univ : Set ℝ)).zero_mem
  have hW : Submodule.span ℝ (PointedCone.dual (innerₗ ℝ) (univ : Set ℝ) : Set ℝ) = ⊥ := by
    rw [hD]
    simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hD, intrinsicInterior_singleton]
    simp
  · rw [hW]
    intro x _ hx hx0
    exact (hx0 ((by simpa using hx))).elim
  · rw [hW]
    intro η _
    exact Bornology.isBounded_singleton.subset fun x hx =>
      by simpa using hx.1.2
  · change (1 : ℝ) ∉ (PointedCone.dual (innerₗ ℝ) (univ : Set ℝ) : Set ℝ)
    rw [hD]
    simp

end FacchineiPang.Chapter02
