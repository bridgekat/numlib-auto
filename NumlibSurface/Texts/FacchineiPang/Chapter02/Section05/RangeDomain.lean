/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.AffineDomain
import NumlibSurface.Texts.FacchineiPang.Chapter02.Section05

/-!
# Equality of the affine VI range and domain

Section 2.5 of [facchinei2003finite] compares solvable and feasible shifts.
The proof of Proposition 2.5.18 uses the dual $mathcal K(K,M)^*$ in the
difference $mathcal K(K,M)^* - MK$, as specified in (2.5.12).
The displayed chain in its printed proof omits the dual symbol.
-/

open Set ConvexAnalysis
open scoped Pointwise

namespace FacchineiPang.Chapter02

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "Mat" => Matrix (Fin n) (Fin n) ℝ

/-- Equation (2.5.12) of [facchinei2003finite]. The range is contained in its
convex hull, then in the domain, then in the kernel dual minus the feasible image. -/
theorem equation_2_5_12 (K : Set E) (hK : Convex ℝ K) (hcl : IsClosed K) (M : Mat) :
    viRange K M ⊆ convexHull ℝ (viRange K M) ∧
    convexHull ℝ (viRange K M) ⊆ viDomain K M ∧
    viDomain K M ⊆
      (PointedCone.dual (innerₗ E) (viKernel K M) : Set E) - M.toEuclideanLin '' K :=
  ⟨subset_convexHull ℝ _, convexHull_min (AffineVI.range_subset_domain hK hcl)
    (AffineVI.convex_domain hK), AffineVI.domain_subset_dual_kernel_sub_image⟩

/-- Proposition 2.5.18 of [facchinei2003finite]. On a closed convex cone with
a copositive matrix, solid kernel dual and closed range, equality throughout
the range-domain chain is equivalent to convexity of the range. -/
theorem proposition_2_5_18 (K : PointedCone ℝ E) (hcl : IsClosed (K : Set E)) (M : Mat)
    (hM : definition_2_5_1_a (K : Set E) M)
    (hDual : (interior (PointedCone.dual (innerₗ E) (viKernel (K : Set E) M) : Set E)).Nonempty)
    (hRange : IsClosed (viRange (K : Set E) M)) :
    (viRange (K : Set E) M = convexHull ℝ (viRange (K : Set E) M) ∧
      convexHull ℝ (viRange (K : Set E) M) = viDomain (K : Set E) M ∧
      viDomain (K : Set E) M =
        (PointedCone.dual (innerₗ E) (viKernel (K : Set E) M) : Set E) -
          M.toEuclideanLin '' (K : Set E)) ↔
    Convex ℝ (viRange (K : Set E) M) :=
  AffineVI.range_equalities_iff_convex_of_isCopositiveOn K hcl M.toEuclideanLin hM hRange hDual

/-- Lemma 2.5.19 of [facchinei2003finite]. For a polyhedron and a matrix
copositive plus on the recession cone, the domain is the kernel dual minus
the feasible image. -/
theorem lemma_2_5_19 (K : Set E) (hK : Polyhedral K) (M : Mat)
    (hM : definition_2_5_1_c (recessionCone K) M) :
    viDomain K M =
      (PointedCone.dual (innerₗ E) (viKernel K M) : Set E) - M.toEuclideanLin '' K :=
  AffineVI.domain_eq_dual_kernel_sub_image_of_isCopositivePlusOn hK hM

end FacchineiPang.Chapter02
