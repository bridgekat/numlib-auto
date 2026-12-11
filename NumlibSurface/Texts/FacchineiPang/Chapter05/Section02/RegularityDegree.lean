/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Topology.Degree.LocalHomeomorphism
import NumlibSurface.Texts.FacchineiPang.Chapter05.Section02.Regularity

/-!
# Strong stability of a locally Lipschitz homeomorphism
-/

open Filter Set Topology
open scoped NNReal

namespace FacchineiPang.Chapter05

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

/-- **Theorem 5.2.8(b)** of [facchinei2003finite]. A locally Lipschitz
homeomorphism has a strongly stable zero. The image neighborhood follows
from bi-Lipschitzness and a supplied Brouwer degree. -/
theorem theorem_5_2_8_b (d : BrouwerDegree E)
    {D : Set E} {H : E → E} {a : E} (hH : ContinuousOn H D) (ha : H a = 0)
    (hchart : IsLocallyLipschitzHomeomorphAtOn D H a) : definition_5_2_6 D H a := by
  obtain ⟨V, hVD, hV, haV, _, _, hLip, hInv⟩ := hchart
  have hImage : H '' V ∈ 𝓝 (0 : E) := ha ▸ d.image_mem_nhds_of_bilipschitz hV haV hLip hInv
  exact theorem_5_2_8_b_of_image_mem_nhds hH ha hVD hV haV hInv hImage

/-- **Theorem 5.2.8** of [facchinei2003finite]. Strong stability and strong
regularity coincide, and for a locally Lipschitz map both are equivalent
to a locally Lipschitz homeomorphism at the zero. -/
theorem theorem_5_2_8 (d : BrouwerDegree E) {D : Set E} {H : E → E} {a : E}
    (hH : ContinuousOn H D) (ha : H a = 0) :
    (definition_5_2_6 D H a ↔ definition_5_2_7_stronglyRegular D H a) ∧
    (IsLocallyLipschitzHomeomorphAtOn D H a → definition_5_2_6 D H a) ∧
    ((∃ K : ℝ≥0, ∃ U ∈ 𝓝 a, LipschitzOnWith K H U) →
      definition_5_2_6 D H a → IsLocallyLipschitzHomeomorphAtOn D H a) :=
  ⟨theorem_5_2_8_a hH, theorem_5_2_8_b d hH ha, theorem_5_2_8_c hH⟩

end FacchineiPang.Chapter05
