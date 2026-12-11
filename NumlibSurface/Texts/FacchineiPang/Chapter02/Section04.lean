/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Matrix.ToEuclideanLin
import Numlib.Analysis.Variational.Inequality.Affine
import NumlibSurface.Texts.FacchineiPang.Chapter02.Section03.Monotonicity

/-!
# Monotone complementarity and affine variational inequalities

Section 2.4 of [facchinei2003finite] describes solutions of monotone affine problems by
their common symmetric linear image and quadratic value. This gives a linear-inequality
description and proves polyhedrality when the feasible set is polyhedral.
-/

open Set ConvexAnalysis FacchineiPang.Chapter01

namespace FacchineiPang.Chapter02

variable {n m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "H" => EuclideanSpace ℝ (Fin m)

private theorem add_transpose_toEuclideanLin (M : Matrix (Fin n) (Fin n) ℝ) :
    (M + M.transpose).toEuclideanLin = M.toEuclideanLin + M.toEuclideanLin.adjoint := by
  rw [map_add, M.toEuclideanLin_transpose_eq_adjoint]

/-- **Proposition 2.4.10(a)** of [facchinei2003finite]. Each solution of a
pseudomonotone complementarity problem is orthogonal to the field at every solution. -/
theorem proposition_2_4_10_a {K : Set E} {F : E → E} (hK : IsCone K) (h₀ : 0 ∈ K)
    (hF : IsPseudoMonotoneOn F K) {x y : E}
    (hx : definition_1_1_2 K F x) (hy : definition_1_1_2 K F y) : inner ℝ x (F y) = 0 :=
  Complementarity.inner_solution_eq_zero_of_pseudoMonotoneOn hK h₀ hF hx hy

/-- **Proposition 2.4.10(b)** of [facchinei2003finite]. An affine complementarity solution
set is convex exactly when it has the cross-complementarity property. -/
theorem proposition_2_4_10_b {K : Set E} (hK : Convex ℝ K) (q : E)
    (M : Matrix (Fin n) (Fin n) ℝ) :
    Convex ℝ {x | definition_1_1_2 K (equation_1_1_6 q M) x} ↔
      ∀ x y, definition_1_1_2 K (equation_1_1_6 q M) x →
        definition_1_1_2 K (equation_1_1_6 q M) y → inner ℝ x (equation_1_1_6 q M y) = 0 :=
  Complementarity.convex_setOf_isSolution_add_linearMap_iff hK

/-- **Lemma 2.4.12** of [facchinei2003finite]. For monotone affine conic complementarity, a
reference solution determines the symmetric image and the constant-term pairing of all
solutions. The two equalities and feasibility also suffice. -/
theorem lemma_2_4_12 {K : Set E} (hK : IsCone K) (h₀ : 0 ∈ K) (q : E)
    (M : Matrix (Fin n) (Fin n) ℝ) (hM : ∀ z, 0 ≤ inner ℝ (M.toEuclideanLin z) z)
    {u : E} (hu : definition_1_1_2 K (equation_1_1_6 q M) u) :
    {x | definition_1_1_2 K (equation_1_1_6 q M) x} =
      {x ∈ equation_1_1_4 K (equation_1_1_6 q M) |
        (M + M.transpose).toEuclideanLin (x - u) = 0 ∧ inner ℝ q (x - u) = 0} := by
  have huVI := (proposition_1_1_3 hK h₀).mpr hu
  have hu0 : inner ℝ (q + M.toEuclideanLin u) u = 0 :=
    (real_inner_comm _ _).trans hu.2
  ext x
  simp only [mem_ofPred_eq, add_transpose_toEuclideanLin, map_sub, sub_eq_zero, inner_sub_right]
  constructor
  · intro hx
    have hxVI := (proposition_1_1_3 hK h₀).mpr hx
    have hs := affine_solution_symm_eq hM hxVI huVI
    have hquad := affine_quadratic_eq_of_symm_eq hs
    have hx0 : inner ℝ (q + M.toEuclideanLin x) x = 0 := (real_inner_comm _ _).trans hx.2
    rw [inner_add_left] at hu0 hx0
    exact ⟨hx.1, hs, by linarith⟩
  · rintro ⟨hx, hs, hq⟩
    have hquad := affine_quadratic_eq_of_symm_eq hs
    refine ⟨hx, ?_⟩
    change inner ℝ x (q + M.toEuclideanLin x) = 0
    rwa [real_inner_comm, inner_add_left, hquad, hq, ← inner_add_left]

/-- **Theorem 2.4.13** of [facchinei2003finite]. The solution set of a monotone affine
variational inequality on a polyhedral feasible set is polyhedral. -/
theorem theorem_2_4_13 {K : Set E} (hK : Polyhedral K) (q : E)
    (M : Matrix (Fin n) (Fin n) ℝ) (hM : ∀ z, 0 ≤ inner ℝ (M.toEuclideanLin z) z) :
    Polyhedral (solutionSet K (equation_1_1_6 q M)) :=
  polyhedral_setOf_isVariationalInequalitySolution_affine hM hK

/-- **Lemma 2.4.14** of [facchinei2003finite]. The solutions have a common symmetric image
and a common nonnegative quadratic value. At an inequality-constrained KKT pair,
stationarity and complementary slackness give the scalar identity. -/
theorem lemma_2_4_14 {K : Set E} (q : E) (M : Matrix (Fin n) (Fin n) ℝ)
    (hM : ∀ z, 0 ≤ inner ℝ (M.toEuclideanLin z) z)
    (hne : (solutionSet K (equation_1_1_6 q M)).Nonempty) :
    ∃ d : E, ∃ σ : ℝ, 0 ≤ σ ∧
      (∀ x ∈ solutionSet K (equation_1_1_6 q M),
        (M + M.transpose).toEuclideanLin x = d ∧ inner ℝ (M.toEuclideanLin x) x = σ) ∧
      (∀ (A : Matrix (Fin m) (Fin n) ℝ) (b : H) (x : E) (l : H),
        x ∈ solutionSet K (equation_1_1_6 q M) →
        equation_1_1_6 q M x + A.transpose.toEuclideanLin l = 0 →
        inner ℝ l (b - A.toEuclideanLin x) = 0 →
        σ + inner ℝ q x + inner ℝ b l = 0) := by
  obtain ⟨u, hu⟩ := hne
  have invariants (x : E) (hx : x ∈ solutionSet K (equation_1_1_6 q M)) :
      (M + M.transpose).toEuclideanLin x = (M + M.transpose).toEuclideanLin u ∧
        inner ℝ (M.toEuclideanLin x) x = inner ℝ (M.toEuclideanLin u) u := by
    have hs := affine_solution_symm_eq hM
      (show IsVariationalInequalitySolution (fun z => q + M.toEuclideanLin z) 0 0 K x from hx)
      (show IsVariationalInequalitySolution (fun z => q + M.toEuclideanLin z) 0 0 K u from hu)
    rw [add_transpose_toEuclideanLin]
    exact ⟨hs, affine_quadratic_eq_of_symm_eq hs⟩
  refine ⟨_, _, hM u, invariants, ?_⟩
  intro A b x l hx hstat hcomp
  have hp := congrArg (fun v => inner ℝ v x) hstat
  change inner ℝ (q + M.toEuclideanLin x + A.transpose.toEuclideanLin l) x = _ at hp
  rw [A.toEuclideanLin_transpose_eq_adjoint, inner_add_left, inner_add_left,
    LinearMap.adjoint_inner_left, (invariants x hx).2, inner_zero_left] at hp
  rw [inner_sub_right, sub_eq_zero] at hcomp
  rw [real_inner_comm l b]
  linarith

/-- **Theorem 2.4.15** of [facchinei2003finite]. A reference solution supplies the constants
$d$ and $\sigma$. The set $\Omega'$ is expressed by the requirement that $\sigma+q^T x$
is a lower bound for the pairing of the field at $x$ with all feasible points. -/
theorem theorem_2_4_15 {K : Set E} (q : E) (M : Matrix (Fin n) (Fin n) ℝ)
    (hM : ∀ z, 0 ≤ inner ℝ (M.toEuclideanLin z) z)
    {u : E} (hu : u ∈ solutionSet K (equation_1_1_6 q M)) :
    solutionSet K (equation_1_1_6 q M) =
      K ∩ {x | ∀ y ∈ K, inner ℝ q x + inner ℝ (M.toEuclideanLin u) u ≤
        inner ℝ (equation_1_1_6 q M x) y} ∩
      {x | (M + M.transpose).toEuclideanLin x = (M + M.transpose).toEuclideanLin u} := by
  ext x
  change IsVariationalInequalitySolution (fun z => q + M.toEuclideanLin z) 0 0 K x ↔ _
  rw [isVariationalInequalitySolution_affine_iff hM
    (show IsVariationalInequalitySolution (fun z => q + M.toEuclideanLin z) 0 0 K u from hu)]
  simp only [mem_inter_iff, mem_ofPred_eq, add_transpose_toEuclideanLin, equation_1_1_6]
  tauto

end FacchineiPang.Chapter02
