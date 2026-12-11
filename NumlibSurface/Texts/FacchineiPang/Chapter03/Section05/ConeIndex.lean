/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Product.ConeIndex
import NumlibSurface.Texts.FacchineiPang.Chapter03.Section05.Semicopositive

/-!
# Natural and normal indices of semicopositive pairs
-/

open Set

namespace FacchineiPang.Chapter03

variable {N : ℕ} {d : Fin N → ℕ}

local notation "Blocks" => (fun i : Fin N => EuclideanSpace ℝ (Fin (d i)))
local notation "Profile" => PiLp 2 Blocks

/-- The final assertion of **Corollary 3.5.3** of [facchinei2003finite].
The natural and normal indices of a semicopositive R₀ cone pair are one. -/
theorem corollary_3_5_3_index {K : ∀ i, PointedCone ℝ (Blocks i)} {M : Profile →ₗ[ℝ] Profile}
    (hcl : ∀ i, IsClosed (K i : Set (Blocks i)))
    (hM : definition_3_5_2_a (fun i => (K i : Set (Blocks i))) M)
    (hR : AffineVI.IsRZero (ProductVI.feasibleCone K : Set Profile) M)
    (degree : BrouwerDegree Profile) :
    let D := (ProductVI.feasibleCone K : Set Profile)
    degree.index (variationalInequalityNaturalMap D M) 0 = 1 ∧
      degree.index (variationalInequalityNormalMap D M) 0 = 1 :=
  ProductVI.IsSemicopositiveOn.index_eq_one_of_isRZero hM hcl hR degree

end FacchineiPang.Chapter03
