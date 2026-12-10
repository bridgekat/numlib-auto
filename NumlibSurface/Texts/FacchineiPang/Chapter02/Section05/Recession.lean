/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.AffineRecession
import NumlibSurface.Texts.FacchineiPang.Chapter02.Section05

/-!
# Rays of affine VI solutions

Section 2.5 of [facchinei2003finite] relates affine VI solution rays and
boundedness to the homogeneous kernel.
-/

open Set Bornology FacchineiPang.Chapter01

namespace FacchineiPang.Chapter02

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "Mat" => Matrix (Fin n) (Fin n) ℝ

/-- **Proposition 2.5.3** of [facchinei2003finite]. Affine VI solution rays belong to the
kernel. A trivial kernel gives bounded solution sets for all constant terms. -/
theorem proposition_2_5_3 {K : Set E} (hK : Convex ℝ K) (hcl : IsClosed K) (M : Mat) :
    (⋃ q : E, AffineVI.rayDirections (solutionSet K (equation_1_1_6 q M))) ⊆ viKernel K M ∧
      (viKernel K M = {0} → ∀ q : E, IsBounded (solutionSet K (equation_1_1_6 q M))) :=
  ⟨AffineVI.iUnion_rayDirections_solutions_subset_kernel hK hcl M.toEuclideanLin,
    fun h q => AffineVI.isBounded_solutions_of_isRZero (q := q) hK hcl h⟩

/-- **Proposition 2.5.4** of [facchinei2003finite]. A ray direction belongs to the kernel
and has a base solution orthogonal to the affine field and minimizing the linear
functional defined by the image of the direction. -/
theorem proposition_2_5_4 {K : Set E} (hK : Convex ℝ K) (hcl : IsClosed K) (q : E) (M : Mat)
    (d : E) :
    d ∈ AffineVI.rayDirections (solutionSet K (equation_1_1_6 q M)) ↔
      ∃ x ∈ solutionSet K (equation_1_1_6 q M), d ∈ viKernel K M ∧
        inner ℝ (equation_1_1_6 q M x) d = 0 ∧
        ∀ y ∈ K, inner ℝ (M.toEuclideanLin d) x ≤ inner ℝ (M.toEuclideanLin d) y :=
  AffineVI.mem_rayDirections_solutions_iff hK hcl

/-- **Proposition 2.5.6** of [facchinei2003finite]. For a closed convex cone, the affine VI
kernel consists of the solution ray directions over all shifts. The kernel is trivial
exactly when a single constant bounds every solution norm by the shift norm. -/
theorem proposition_2_5_6 (K : PointedCone ℝ E) (hcl : IsClosed (K : Set E)) (M : Mat) :
    (⋃ q : E, AffineVI.rayDirections (solutionSet (K : Set E) (equation_1_1_6 q M))) =
        viKernel (K : Set E) M ∧
      (isRZeroPair (K : Set E) M ↔
        ∃ c > (0 : ℝ), ∀ q : E, ∀ x ∈ solutionSet (K : Set E) (equation_1_1_6 q M),
          ‖x‖ ≤ c * ‖q‖) :=
  ⟨AffineVI.iUnion_rayDirections_solutions_eq_kernel K hcl M.toEuclideanLin,
    AffineVI.isRZero_iff_exists_norm_bound K hcl M.toEuclideanLin⟩

end FacchineiPang.Chapter02
