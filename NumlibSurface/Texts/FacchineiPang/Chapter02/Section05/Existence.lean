/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.AffineCopositiveExistence
import NumlibSurface.Texts.FacchineiPang.Chapter02.Section05

/-!
# Existence for copositive affine cone problems

Proposition 2.5.11 and Corollary 2.5.12 of [facchinei2003finite] give existence
on the interior of the kernel dual and on the full dual under closedness of the range.
-/

open Set FacchineiPang.Chapter01

namespace FacchineiPang.Chapter02

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "Mat" => Matrix (Fin n) (Fin n) ℝ

/-- **Proposition 2.5.11** of [facchinei2003finite]. For a copositive affine problem on
a closed convex cone, every shift in the interior of the kernel dual is in the range,
and its solution set is compact. -/
theorem proposition_2_5_11 (K : PointedCone ℝ E) (hcl : IsClosed (K : Set E)) (M : Mat)
    (hM : definition_2_5_1_a (K : Set E) M) :
    let D := (PointedCone.dual (innerₗ E) (viKernel (K : Set E) M) : Set E)
    interior D ⊆ viRange (K : Set E) M ∧
      ∀ q ∈ interior D, IsCompact (solutionSet (K : Set E) (equation_1_1_6 q M)) := by
  have hs (q : E)
      (hq : q ∈ interior (PointedCone.dual (innerₗ E) (viKernel (K : Set E) M) : Set E)) :=
    AffineVI.compact_nonempty_solutions_of_isCopositiveOn K hcl M.toEuclideanLin q hM hq
  exact ⟨fun q hq => (hs q hq).1, fun q hq => (hs q hq).2⟩

/-- **Corollary 2.5.12** of [facchinei2003finite]. If the kernel dual has nonempty
interior and the copositive affine problem has closed range, then the whole kernel
dual is contained in the range. -/
theorem corollary_2_5_12 (K : PointedCone ℝ E) (hcl : IsClosed (K : Set E)) (M : Mat)
    (hM : definition_2_5_1_a (K : Set E) M)
    (hne : (interior (PointedCone.dual (innerₗ E) (viKernel (K : Set E) M) : Set E)).Nonempty)
    (hR : IsClosed (viRange (K : Set E) M)) :
    (PointedCone.dual (innerₗ E) (viKernel (K : Set E) M) : Set E) ⊆ viRange (K : Set E) M :=
  AffineVI.dual_kernel_subset_range_of_isClosed K hcl M.toEuclideanLin hM hR hne

end FacchineiPang.Chapter02
