/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.InnerProductSpace.Projection.Convex

/-!
# Metric projection in affine subspace coordinates
-/

open InnerProductSpace Set

namespace Submodule

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- A convex projector factors through affine subspace coordinates whenever
its range set lies in the translate of the subspace. -/
theorem bestApprox_eq_add_of_sub_mem (V : Submodule ℝ E) [CompleteSpace V]
    {S : Set E} (hne : S.Nonempty) (hcl : IsClosed S) (hc : Convex ℝ S)
    (a : E) (hsub : ∀ y ∈ S, y - a ∈ V) (x : E) :
    bestApprox S x = a +
      (bestApprox ((fun v : V ↦ a + (v : E)) ⁻¹' S) (V.orthogonalProjectionOnto (x - a)) : V) := by
  let C := (fun v : V ↦ a + (v : E)) ⁻¹' S
  have htranslate (y : E) (hy : y ∈ S) : (⟨y - a, hsub y hy⟩ : V) ∈ C := by
    change a + (y - a) ∈ S
    rwa [show a + (y - a) = y by abel]
  have hCne : C.Nonempty := by
    obtain ⟨y, hy⟩ := hne
    exact ⟨⟨y - a, hsub y hy⟩, htranslate y hy⟩
  have hCcl : IsClosed C := hcl.preimage (continuous_const.add V.subtypeL.continuous)
  have hCcv : Convex ℝ C := (hc.translate_preimage_right a).linear_preimage V.subtype
  let p := bestApprox C (V.orthogonalProjectionOnto (x - a))
  have hp : p ∈ C := bestApprox_mem hCne hCcl hCcv _
  refine (bestApprox_eq_iff hne hcl hc).2 ⟨hp, fun y hy ↦ ?_⟩
  let q : V := ⟨y - a, hsub y hy⟩
  have hyq : y - (a + (p : E)) = ((q - p : V) : E) := by
    change y - (a + (p : E)) = (y - a) - (p : E)
    abel
  have hxq : x - (a + (p : E)) = (x - a) - (p : E) := by abel
  have hinner := V.inner_orthogonalProjectionOnto_eq_of_mem_right (q - p) (x - a)
  rw [hxq, hyq, inner_sub_left, ← hinner, ← V.coe_inner p (q - p), ← inner_sub_left]
  exact inner_sub_bestApprox_le_zero hCne hCcl hCcv _ q (htranslate y hy)

end Submodule
