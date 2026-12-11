/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Topology.Order.OpenImage
import NumlibSurface.Texts.FacchineiPang.Chapter02.Section01.GlobalHomeomorphism

/-!
# Global inversion in dimension one

In dimension one, the intermediate value theorem proves openness of the image of a
continuous injection on an open set. The global inverse theorem then applies to the
local homeomorphisms onto their images used by [facchinei2003finite].
-/

open Filter

namespace FacchineiPang.Chapter02

local notation "Line" => EuclideanSpace ℝ (Fin 1)

/-- **Theorem 2.1.11** of [facchinei2003finite] in dimension one. A continuous injection
on an open subset of the Euclidean line has open image. -/
theorem theorem_2_1_11_one_dimensional {f : Line → Line} {U : Set Line}
    (hU : IsOpen U) (hf : ContinuousOn f U) (hinj : Set.InjOn f U) : IsOpen (f '' U) := by
  let e : Line ≃ₜ ℝ := (PiLp.equivOfUnique (p := 2) (𝕜 := ℝ) (β := fun _ : Fin 1 ↦ ℝ)).toHomeomorph
  exact hf.isOpen_image_of_injOn_of_homeomorph_real e e hU hinj

/-- **Theorem 2.1.10** of [facchinei2003finite] in dimension one, with local homeomorphisms
onto their subtype images as in Definition 2.1.9(a). -/
theorem theorem_2_1_10_one_dimensional (f : Line → Line) (hf : Continuous f) :
    IsHomeomorph f ↔ Tendsto (fun x ↦ ‖f x‖) (Bornology.cobounded Line) atTop ∧
      ∀ x, IsLocalHomeomorphAtOn Set.univ f x :=
  theorem_2_1_10_of_open_image f hf fun _ hU hinj ↦
    theorem_2_1_11_one_dimensional hU hf.continuousOn hinj

end FacchineiPang.Chapter02
