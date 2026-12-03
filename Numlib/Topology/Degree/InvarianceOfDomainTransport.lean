/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Topology.Degree.InvarianceOfDomain

/-!
# Invariance of domain in spaces with Euclidean coordinates
-/

open Set

namespace BrouwerDegree

variable {ι : Type*} [Fintype ι] {X Y : Type*}
  [TopologicalSpace X] [TopologicalSpace Y]

local notation "E" => EuclideanSpace ℝ ι

/-- A continuous injection on an open set is open when both ambient
spaces are homeomorphic to the same Euclidean space. -/
theorem isOpenMap_domRestrict_of_product_degree
    (d : BrouwerDegree E) (d₂ : BrouwerDegree (EuclideanSpace ℝ (ι ⊕ ι)))
    (eX : E ≃ₜ X) (eY : E ≃ₜ Y) {f : X → Y} {U : Set X}
    (hU : IsOpen U) (hf : ContinuousOn f U) (hi : InjOn f U) :
    IsOpenMap (U.domRestrict f) := by
  intro S hS
  let T : Set E := eX ⁻¹' (Subtype.val '' S)
  let g (x : E) := eY.symm (f (eX x))
  have hT : IsOpen T := (hU.isOpenMap_subtype_val S hS).preimage eX.continuous
  have hTU : MapsTo eX T U := by
    rintro x ⟨y, _, hxy⟩
    exact hxy ▸ y.2
  have hg : ContinuousOn g T := eY.symm.continuous.comp_continuousOn
    (hf.comp eX.continuous.continuousOn hTU)
  have hgi : InjOn g T := fun x hx y hy he =>
    eX.injective (hi (hTU hx) (hTU hy) (eY.symm.injective he))
  have he : U.domRestrict f '' S = eY '' (g '' T) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hxT : eX.symm x ∈ T := ⟨x, hx, (eX.apply_symm_apply x).symm⟩
      refine ⟨g (eX.symm x), ⟨eX.symm x, hxT, rfl⟩, ?_⟩
      simp [g]
    · rintro ⟨_, ⟨z, ⟨x, hx, hxe⟩, rfl⟩, rfl⟩
      exact ⟨x, hx, by simpa [g] using congrArg f hxe⟩
  rw [he]
  exact eY.isOpenMap _ (d.isOpen_image_of_injOn_of_product_degree d₂ hT hg hgi)

end BrouwerDegree
