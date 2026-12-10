/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.AffineResidual
import NumlibSurface.Texts.FacchineiPang.Chapter02.Section05

/-!
# Coercivity of complementarity residuals

Section 2.6 of [facchinei2003finite] relates the norm-coercivity of the natural
map to existence and compactness of complementarity solution sets.
-/

open Set FacchineiPang.Chapter01

namespace FacchineiPang.Chapter02

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

/-- **Proposition 2.6.5** of [facchinei2003finite]. A conic affine problem is
$R_0$ exactly when any one affine shift has a norm-coercive natural map on the
cone. This also implies norm-coercivity throughout the ambient space for all shifts.
The formulation states both domains explicitly. -/
theorem proposition_2_6_5 (K : PointedCone ℝ E) (hcl : IsClosed (K : Set E))
    (M : Matrix (Fin n) (Fin n) ℝ) :
    let N (q : E) := variationalInequalityNaturalMap (K : Set E) (equation_1_1_6 q M)
    List.TFAE [
      ∀ q : E, IsNormCoerciveOn (N q) (K : Set E),
      ∃ q : E, IsNormCoerciveOn (N q) (K : Set E),
      IsNormCoerciveOn (variationalInequalityNaturalMap (K : Set E) M.toEuclideanLin) (K : Set E),
      isRZeroPair (K : Set E) M,
      ∀ q : E, IsNormCoerciveOn (N q) univ,
      ∃ q : E, IsNormCoerciveOn (N q) univ,
      IsNormCoerciveOn (variationalInequalityNaturalMap (K : Set E) M.toEuclideanLin) univ] := by
  dsimp only
  have hc (D : Set E) (hD : (K : Set E) ⊆ D) (q : E) :
      IsNormCoerciveOn (variationalInequalityNaturalMap (K : Set E) (equation_1_1_6 q M)) D ↔
        isRZeroPair (K : Set E) M :=
    AffineVI.isNormCoerciveOn_naturalMap_add_const_iff_isRZero K hcl hD (A := M.toEuclideanLin)
  have hzero : equation_1_1_6 (0 : E) M = M.toEuclideanLin := by
    funext x
    exact zero_add (M.toEuclideanLin x)
  tfae_have 1 → 2 := fun h => ⟨0, h 0⟩
  tfae_have 2 → 4 := fun ⟨q, h⟩ => (hc K Subset.rfl q).mp h
  tfae_have 3 ↔ 4 := by simpa only [hzero] using hc K Subset.rfl 0
  tfae_have 4 → 1 := fun h q => (hc K Subset.rfl q).mpr h
  tfae_have 4 → 5 := fun h q => (hc univ (subset_univ _) q).mpr h
  tfae_have 5 → 6 := fun h => ⟨0, h 0⟩
  tfae_have 6 → 4 := fun ⟨q, h⟩ => (hc univ (subset_univ _) q).mp h
  tfae_have 7 ↔ 4 := by simpa only [hzero] using hc univ (subset_univ _) 0
  tfae_finish

end FacchineiPang.Chapter02
