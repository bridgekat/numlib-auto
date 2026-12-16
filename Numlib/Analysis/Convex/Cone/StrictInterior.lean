/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Convex.Recession.Conjugate

/-!
# Interior points of convex cones

Strict evaluation against every nonzero element of the polar places a point
in the interior of a finite-dimensional cone. The result applies to linear
images of cones, which may have a nonclosed image.
-/

open Set ConvexAnalysis
open scoped Pointwise RealInnerProductSpace

namespace PointedCone

/-- A point belongs to the interior of a finite-dimensional cone if it pairs
strictly negatively with every nonzero polar vector. -/
theorem mem_interior_of_forall_inner_neg {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (C : PointedCone ℝ E) {b : E}
    (hb : ∀ v ≠ 0, (∀ x ∈ (C : Set E), ⟪x, v⟫ ≤ 0) → ⟪b, v⟫ < 0) :
    b ∈ interior (C : Set E) := by
  let _ := FiniteDimensional.completeSpace ℝ E
  let _ : IsCompatiblePairing (innerₗ E).flip := by
    rw [flip_innerₗ]
    infer_instance
  let D : Set E := (C : Set E) - {b}
  have hC : Convex ℝ (C : Set E) := (C : ConvexCone ℝ E).convex
  have hD : Convex ℝ D := hC.sub (convex_singleton b)
  have hmem (x : E) (hx : x ∈ C) : x - b ∈ D :=
    sub_mem_sub hx (mem_singleton b)
  have hDne : D.Nonempty := ⟨0 - b, hmem 0 C.zero_mem⟩
  have hpol : polarCone (innerₗ E).flip D = {(0 : E)} := by
    refine subset_antisymm (fun v hv ↦ ?_) ?_
    · by_contra hv₀
      have hle (x : E) (hx : x ∈ C) : ⟪x, v⟫ ≤ ⟪b, v⟫ := by
        have hi := mem_polarCone.mp hv (x - b) (hmem x hx)
        simpa only [flip_innerₗ, innerₗ_apply_apply, inner_sub_left, sub_nonpos] using hi
      have hnonneg : 0 ≤ ⟪b, v⟫ := by simpa only [inner_zero_left] using hle 0 C.zero_mem
      have hsign (x : E) (hx : x ∈ C) : ⟪x, v⟫ ≤ 0 := by
        by_contra! hi
        let t := (⟪b, v⟫ + 1) / ⟪x, v⟫
        have ht : 0 ≤ t := div_nonneg (add_nonneg hnonneg zero_le_one) hi.le
        have hlarge := hle (t • x) (C.smul_mem ht hx)
        rw [real_inner_smul_left, show t * ⟪x, v⟫ = ⟪b, v⟫ + 1 from
          div_mul_cancel₀ _ hi.ne'] at hlarge
        linarith
      have hv_ne : v ≠ 0 := by simpa only [mem_singleton_iff] using hv₀
      exact (hb v hv_ne hsign).not_ge hnonneg
    · rintro v rfl x _
      simp
  have hz : (0 : E) ∈ interior D :=
    (zero_mem_interior_iff_polarCone_eq_zero hD hDne).mpr hpol
  apply (Convex.mem_interior_iff_absorbs hC).mpr
  intro d
  obtain ⟨t, ht, htd⟩ := (Convex.mem_interior_iff_absorbs hD).mp hz d
  rw [zero_add] at htd
  obtain ⟨x, hx, z, hz', heq⟩ := htd
  have hzb : z = b := hz'
  subst z
  have hxeq : x = b + t • d := by
    rw [← heq, add_comm b, sub_add_cancel]
  exact ⟨t, ht, hxeq ▸ hx⟩

end PointedCone
