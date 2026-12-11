/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Sensitivity.Polyhedral
import NumlibSurface.Texts.FacchineiPang.Chapter02.Section05

/-!
# Natural error bounds for polyhedral affine VIs
-/

open ConvexAnalysis FacchineiPang.Chapter01 FacchineiPang.Chapter02 Metric Set

namespace FacchineiPang.Chapter06

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "Mat" => Matrix (Fin n) (Fin n) ℝ

/-- The solvable AVI conclusion of **Corollary 6.2.2** of
[facchinei2003finite]. On a nonempty polyhedron the natural residual gives
a local Lipschitzian error bound, with polyhedrality as in Corollary 5.5.9. -/
theorem corollary_6_2_2_polyhedral {K : Set E} (hK : Polyhedral K) (hne : K.Nonempty)
    (q : E) (M : Mat) : HasLocalNaturalErrorBound K (equation_1_1_6 q M) :=
  hK.hasLocalNaturalErrorBound_affine M.toEuclideanLin q hne

/-- **Corollary 6.2.3** of [facchinei2003finite]. For a polyhedral cone, the
homogeneous natural residual gives a global Lipschitzian bound for the
distance to the complementarity kernel. -/
theorem corollary_6_2_3 (K : PointedCone ℝ E) (hK : Polyhedral (K : Set E)) (M : Mat) :
    ∃ c > (0 : ℝ), ∀ x : E, infDist x (viKernel (K : Set E) M) ≤
      c * ‖variationalInequalityNaturalMap (K : Set E) M.toEuclideanLin x‖ :=
  AffineVI.exists_pos_infDist_kernel_le_norm_naturalMap_of_polyhedral _ K hK

end FacchineiPang.Chapter06
