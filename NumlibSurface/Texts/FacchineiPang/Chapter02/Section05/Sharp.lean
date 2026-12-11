/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.AffineSharp
import NumlibSurface.Texts.FacchineiPang.Chapter02.Section05

/-!
# Sharp affine variational inequalities

Section 2.5 of [facchinei2003finite] gives sufficient conditions for sharpness
and uses the property to exclude nonzero solution rays.
-/

open Set FacchineiPang.Chapter01

namespace FacchineiPang.Chapter02

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "Mat" => Matrix (Fin n) (Fin n) ℝ

/-- The sharp property (2.5.6) of an affine VI pair in [facchinei2003finite]. -/
abbrev isSharpPair (K : Set E) (M : Mat) : Prop := AffineVI.IsSharp K M.toEuclideanLin

/-- **Proposition 2.5.5** of [facchinei2003finite]. Each of the five stated conditions gives
sharpness. Sharpness excludes nonzero solution-ray directions when the shift is interior
to the dual of the affine VI kernel. -/
theorem proposition_2_5_5 {K : Set E} (hK : Convex ℝ K) (hcl : IsClosed K) (M : Mat) :
    (viKernel K M = {0} → isSharpPair K M) ∧
    ((∀ z, 0 ≤ inner ℝ (M.toEuclideanLin z) z) →
      (∀ d ∈ viKernel K M, ∃ y ∈ K, 0 ≤ inner ℝ (M.toEuclideanLin y) d) → isSharpPair K M) ∧
    (0 ∈ K → (∀ d ∈ viKernel K M,
      (M + M.transpose).toEuclideanLin d ∈
        PointedCone.dual (innerₗ E) (PointedCone.hull ℝ K : Set E)) → isSharpPair K M) ∧
    (0 ∈ K → definition_2_5_1_a (PointedCone.hull ℝ K : Set E) M → isSharpPair K M) ∧
    ((∃ C : PointedCone ℝ E, K = (C : Set E)) → M.IsSymm → isSharpPair K M) ∧
    (isSharpPair K M → ∀ q ∈ interior (PointedCone.dual (innerₗ E) (viKernel K M) : Set E),
      ∀ d ∈ AffineVI.rayDirections (solutionSet K (equation_1_1_6 q M)), d = 0) := by
  refine ⟨AffineVI.IsRZero.isSharp, AffineVI.isSharp_of_forall_inner_nonneg hK hcl, ?_,
    AffineVI.isSharp_of_isCopositiveOn_hull hK hcl, ?_, ?_⟩
  · intro h₀ hm
    apply AffineVI.isSharp_of_add_adjoint_mem_dual_hull h₀
    simpa only [map_add, M.toEuclideanLin_transpose_eq_adjoint] using hm
  · rintro ⟨C, rfl⟩ hs
    exact AffineVI.isSharp_of_isSymmetric C hs.isSymmetric_toEuclideanLin
  · exact fun h q hq d hd => h.eq_zero_of_mem_rayDirections_solutions hK hcl hq hd

end FacchineiPang.Chapter02
