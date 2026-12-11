/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Matrix.ToEuclideanLin
import Numlib.Analysis.Variational.Inequality.Composite
import NumlibSurface.Texts.FacchineiPang.Chapter02.Section03.Monotonicity

/-!
# Strictly monotone composite variational inequalities

Corollary 2.3.13 of [facchinei2003finite] describes the solution set by a linear fiber
and a linear minimization problem.
-/

open Set ConvexAnalysis FacchineiPang.Chapter01

namespace FacchineiPang.Chapter02

variable {n m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "H" => EuclideanSpace ℝ (Fin m)

/-- **Corollary 2.3.13** of [facchinei2003finite]. A strictly monotone composite field has
constant $Ax$ and $F(x)$ on the nonempty solution set. The solution set consists of the
feasible minimizers of the common linear functional on the corresponding fiber of $A$.
It is polyhedral if the feasible set is polyhedral. -/
theorem corollary_2_3_13 {K : Set E} {F : E → E} {G : H → H} (b : E)
    (A : Matrix (Fin m) (Fin n) ℝ)
    (hF : ∀ x ∈ K, F x = A.transpose.toEuclideanLin (G (A.toEuclideanLin x)) + b)
    (hG : IsStrictlyMonotoneOn G (range A.toEuclideanLin))
    (hne : (solutionSet K F).Nonempty) :
    ∃ v : H, ∃ w : E,
      A.toEuclideanLin '' solutionSet K F = {v} ∧ F '' solutionSet K F = {w} ∧
        solutionSet K F =
          A.toEuclideanLin ⁻¹' {v} ∩ {x ∈ K | IsMinOn (fun y => inner ℝ w y) K x} ∧
        (Polyhedral K → Polyhedral (solutionSet K F)) := by
  obtain ⟨u, hu⟩ := hne
  let B : E →L[ℝ] H := A.toEuclideanLin.toContinuousLinearMap
  have hB (x : E) (hx : x ∈ K) : F x = B.adjoint (G (B x)) + b := by
    rw [hF x hx]
    change A.transpose.toEuclideanLin (G (B x)) + b = B.adjoint (G (B x)) + b
    congr 1
    exact congrArg (fun T : H →ₗ[ℝ] E => T (G (B x)))
      A.toEuclideanLin_transpose_eq_adjoint
  have huVI : IsVariationalInequalitySolution F 0 0 K u := hu
  have huK := (isVariationalInequalitySolution_zero_zero_iff.mp huVI).1
  have hiff {x : E} :
      x ∈ solutionSet K F ↔ B x = B u ∧ x ∈ K ∧ IsMinOn (fun y => inner ℝ (F u) y) K x :=
    isVariationalInequalitySolution_composite_iff hB hG huVI
  refine ⟨B u, F u, ?_, ?_, ?_, fun hk =>
    polyhedral_setOf_isVariationalInequalitySolution_composite hB hG huVI hk⟩
  · refine subset_antisymm ?_ (singleton_subset_iff.mpr (mem_image_of_mem _ hu))
    rintro _ ⟨x, hx, rfl⟩
    exact mem_singleton_iff.mpr (hiff.mp hx).1
  · refine subset_antisymm ?_ (singleton_subset_iff.mpr (mem_image_of_mem _ hu))
    rintro _ ⟨x, hx, rfl⟩
    have ⟨he, hxK, _⟩ := hiff.mp hx
    exact mem_singleton_iff.mpr (by rw [hB x hxK, hB u huK, he])
  · ext x
    exact hiff

end FacchineiPang.Chapter02
