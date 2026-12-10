/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.AffineConvexity
import Numlib.Analysis.Variational.Inequality.AffineInterior
import Numlib.Analysis.Variational.Inequality.AffinePolyhedral
import NumlibSurface.Texts.FacchineiPang.Chapter01.Section02
import NumlibSurface.Texts.FacchineiPang.Chapter02.Section05

/-!
# Structure of the affine VI range and solution sets

Section 2.5 of [facchinei2003finite] gives geometric conditions for the kernel
dual to have interior, and proves finite polyhedral decompositions of affine
VI solution sets and ranges.
-/

open Bornology ConvexAnalysis Set FacchineiPang.Chapter01
open scoped Pointwise

namespace FacchineiPang.Chapter02

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "Mat" => Matrix (Fin n) (Fin n) ℝ

/-- **Lemma 2.5.13** of [facchinei2003finite]. An extreme point excludes lines.
Absence of lines is equivalent to pointedness of the recession directions.
Pointedness implies nonempty interior of the recession dual and then of the kernel dual. -/
theorem lemma_2_5_13 {K : Set E} (hK : Convex ℝ K) (hcl : IsClosed K) (M : Mat) :
    let a := (K.extremePoints ℝ).Nonempty
    let b := ¬ ∃ x d : E, d ≠ 0 ∧ ∀ t : ℝ, x + t • d ∈ K
    let c := ∀ d ∈ AffineVI.rayDirections K, -d ∈ AffineVI.rayDirections K → d = 0
    let d := (interior (PointedCone.dual (innerₗ E) (AffineVI.rayDirections K) : Set E)).Nonempty
    let e := (interior (PointedCone.dual (innerₗ E) (viKernel K M) : Set E)).Nonempty
    (a → b) ∧ (b ↔ c) ∧ (c → d) ∧ (d → e) :=
  AffineVI.kernelDual_interior_nonempty_conditions hK hcl M.toEuclideanLin

/-- **Theorem 2.5.15** of [facchinei2003finite]. If the feasible set is a polyhedron,
each affine VI solution set and its range are finite unions of polyhedra.
In particular, the range is closed. -/
theorem theorem_2_5_15 {K : Set E} (hK : Polyhedral K) (M : Mat) :
    (∀ q : E, PiecewisePolyhedral (solutionSet K (equation_1_1_6 q M))) ∧
      PiecewisePolyhedral (viRange K M) ∧ IsClosed (viRange K M) := by
  have hR := AffineVI.piecewisePolyhedral_range hK M.toEuclideanLin
  exact ⟨fun q => AffineVI.piecewisePolyhedral_solutions hK q M.toEuclideanLin, hR, hR.isClosed⟩

/-- **Corollary 2.5.16** of [facchinei2003finite]. An affine VI on a polyhedron
has a bounded solution set exactly when no solution ray has a nonzero direction. -/
theorem corollary_2_5_16 {K : Set E} (hK : Polyhedral K) (q : E) (M : Mat) :
    IsBounded (solutionSet K (equation_1_1_6 q M)) ↔
      ∀ d ∈ AffineVI.rayDirections (solutionSet K (equation_1_1_6 q M)), d = 0 :=
  AffineVI.isBounded_solutions_iff_no_nonzero_ray hK q M.toEuclideanLin

/-- **Theorem 2.5.17** of [facchinei2003finite]. For an affine VI on a polyhedron,
convexity of the solutions, vanishing cross pairings, vanishing quadratic form
on solution differences and polyhedrality of the solutions are equivalent. -/
theorem theorem_2_5_17 {K : Set E} (hK : Polyhedral K) (q : E) (M : Mat) :
    let F := equation_1_1_6 q M
    let S := solutionSet K F
    let a := Convex ℝ S
    let b := ∀ x ∈ S, ∀ y ∈ S, inner ℝ (F x) x = inner ℝ (F x) y
    let c := ∀ x ∈ S, ∀ y ∈ S, inner ℝ (M.toEuclideanLin (x - y)) (x - y) = 0
    let d := Polyhedral S
    (a ↔ b) ∧ (b ↔ c) ∧ (c ↔ d) := by
  let S := solutionSet K (equation_1_1_6 q M)
  let B := ∀ x ∈ S, ∀ y ∈ S, inner ℝ (equation_1_1_6 q M x) (y - x) = 0
  let B' := ∀ x ∈ S, ∀ y ∈ S, inner ℝ (equation_1_1_6 q M x) x = inner ℝ (equation_1_1_6 q M x) y
  let C := ∀ x ∈ S, ∀ y ∈ S, inner ℝ (M.toEuclideanLin (x - y)) (x - y) = 0
  have hB : B ↔ B' := by
    simp only [B, B', inner_sub_right, sub_eq_zero]
    exact forall₂_congr fun x _ => forall₂_congr fun y _ => eq_comm
  have hab : Convex ℝ S ↔ B := AffineVI.convex_solutions_iff_cross_pairing hK.convex
  have hbc : B ↔ C := AffineVI.cross_pairing_iff_quadratic_difference
  have hda : Polyhedral S ↔ Convex ℝ S := AffineVI.polyhedral_solutions_iff_convex hK
  exact ⟨hab.trans hB, hB.symm.trans hbc, hbc.symm.trans (hab.symm.trans hda.symm)⟩

private theorem inner_row_eq_coordinate {k : ℕ} (A : Matrix (Fin k) (Fin n) ℝ)
    (x : E) (i : Fin k) : inner ℝ x (WithLp.toLp 2 (A i) : E) = (A.toEuclideanLin x) i := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, WithLp.ofLp_toLp, star_trivial,
    Matrix.toEuclideanLin_apply]
  rfl

/-- Equation (2.5.11) of [facchinei2003finite]. Under the equivalent conditions of
Theorem 2.5.17 the solutions lie on their common active face. At each such point
the negative field belongs to the equality-normal space plus the cone of
common active inequality normals. -/
theorem equation_2_5_11 {m p : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (C : Matrix (Fin p) (Fin n) ℝ)
    (d : EuclideanSpace ℝ (Fin p)) (q : E) (M : Mat)
    (hS : Convex ℝ (solutionSet (equation_1_2_2 A b C d) (equation_1_1_6 q M))) :
    let K := equation_1_2_2 A b C d
    let F := equation_1_1_6 q M
    let S := solutionSet K F
    let β := {i | ∀ x ∈ S, (A.toEuclideanLin x) i = b i}
    S = {x ∈ K | -F x ∈
        (C.transpose.toEuclideanLin '' (univ : Set (EuclideanSpace ℝ (Fin p)))) +
          (PointedCone.hull ℝ ((fun i => (WithLp.toLp 2 (A i) : E)) '' β) : Set E) ∧
        ∀ i ∈ β, (A.toEuclideanLin x) i = b i} := by
  let a (i : Fin m) : E := WithLp.toLp 2 (A i)
  let c (j : Fin p) : E := WithLp.toLp 2 (C j)
  let K := equation_1_2_2 A b C d
  let F := equation_1_1_6 q M
  let S := solutionSet K F
  let K' := {x : E | (∀ i, inner ℝ x (a i) ≤ b i) ∧ (∀ j, inner ℝ x (c j) = d j)}
  have hK : K = K' := by
    ext x
    simp only [K, equation_1_2_2, K', mem_ofPred_eq, a, c, inner_row_eq_coordinate, PiLp.ext_iff]
  have hKc : Convex ℝ K := by
    rw [hK]
    have heq : K' = (⋂ i, {x | ((innerₗ E).flip (a i)) x ≤ b i}) ∩
        ⋂ j, ((innerₗ E).flip (c j)) ⁻¹' ({d j} : Set ℝ) := by
      ext x
      simp only [K', mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_preimage,
        mem_singleton_iff, LinearMap.flip_apply, innerₗ_apply_apply]
    rw [heq]
    exact (convex_iInter fun i => convex_halfSpace_le ((innerₗ E).flip (a i)).isLinear _).inter
      (convex_iInter fun j => (convex_singleton _).linear_preimage ((innerₗ E).flip (c j)))
  have hcross : ∀ x ∈ S, ∀ y ∈ S, inner ℝ (F x) (y - x) = 0 :=
    (AffineVI.convex_solutions_iff_cross_pairing hKc).mp hS
  have hnormal : (Submodule.span ℝ (Set.range c) : Set E) =
      C.transpose.toEuclideanLin '' (univ : Set (EuclideanSpace ℝ (Fin p))) := by
    ext y
    change y ∈ Submodule.span ℝ (Set.range c) ↔ _
    rw [Submodule.mem_span_range_iff_exists_fun]
    have hsum (l : Fin p → ℝ) : ∑ i, l i • c i = C.transpose.toEuclideanLin (WithLp.toLp 2 l) := by
      rw [Matrix.toEuclideanLin_apply_eq_sum, Matrix.transpose_transpose]
    simp only [hsum, mem_image, mem_univ, true_and]
    exact ⟨fun ⟨l, hl⟩ => ⟨WithLp.toLp 2 l, hl⟩, fun ⟨z, hz⟩ => ⟨WithLp.ofLp z, hz⟩⟩
  have hcross' : ∀ x ∈ {x | IsVariationalInequalitySolution F 0 0 K' x},
      ∀ y ∈ {x | IsVariationalInequalitySolution F 0 0 K' x}, inner ℝ (F x) (y - x) = 0 := by
    rw [← hK]
    exact hcross
  have H := AffineVI.solutions_eq_of_cross_pairing a (fun i => b i) c (fun j => d j) F hcross'
  change S = _
  dsimp only at H
  rw [← show K = {x | (∀ i, inner ℝ x (a i) ≤ b i) ∧ (∀ j, inner ℝ x (c j) = d j)} from hK,
    hnormal] at H
  simpa only [S, solutionSet, definition_1_1_1, a, inner_row_eq_coordinate] using H

end FacchineiPang.Chapter02
