/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Matrix.PosDef
import Numlib.Analysis.Matrix.ToEuclideanLin
import Numlib.Analysis.Variational.Inequality.ProjectionIteration.Weighted
import NumlibSurface.Texts.FacchineiPang.Chapter01.Section01

/-!
# Basic weighted projection method
-/

open FacchineiPang.Chapter01 Filter Set
open scoped Topology

namespace FacchineiPang.Chapter12

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "Mat" => Matrix (Fin n) (Fin n) ℝ

/-- The skewed natural map in §12.1.1 of [facchinei2003finite]. -/
noncomputable def weightedProjectionNaturalMap {K : Set E} (hne : K.Nonempty) (hcl : IsClosed K)
    (hK : Convex ℝ K) (D : Mat) (hD : D.PosDef) (F : E → E) (x : E) : E :=
  x - weightedProjectionStep hne hcl hK hD.isSymmetricCoercive_toEuclideanLin.2 F x

/-- The skewed natural equation in §12.1.1 is equivalent to the VI. -/
theorem weightedProjectionNaturalMap_eq_zero_iff {K : Set E} (hne : K.Nonempty)
    (hcl : IsClosed K) (hK : Convex ℝ K) (D : Mat) (hD : D.PosDef) (F : E → E) (x : E) :
    weightedProjectionNaturalMap hne hcl hK D hD F x = 0 ↔ x ∈ solutionSet K F := by
  rw [weightedProjectionNaturalMap, sub_eq_zero, eq_comm]
  exact (isVariationalInequalitySolution_iff_weightedProjectionStep_eq_self
    hne hcl hK hD.isSymmetricCoercive_toEuclideanLin.2).symm

/-- **Algorithm 12.1.1** of [facchinei2003finite]. A fixed positive definite
weight is used at each step, and a terminated run continues constantly. -/
abbrev algorithm_12_1_1 {K : Set E} (hne : K.Nonempty) (hcl : IsClosed K) (hK : Convex ℝ K)
    (D : Mat) (hD : D.PosDef) (F : E → E) (x : ℕ → E) : Prop :=
  IsWeightedProjectionIteration hne hcl hK hD.isSymmetricCoercive_toEuclideanLin.2 F x

/-- **Theorem 12.1.2** of [facchinei2003finite]. The spectral condition
gives contraction in the norm induced by the weight and convergence of
the iterates to the unique solution of the VI. -/
theorem theorem_12_1_2 [Nonempty (Fin n)] {K : Set E} {F : E → E} (hne : K.Nonempty)
    (hcl : IsClosed K) (hK : Convex ℝ K) (D : Mat) (hD : D.PosDef)
    {μ L : ℝ} (hμ : 0 < μ) (hL : 0 ≤ L)
    (hFμ : ∀ x ∈ K, ∀ y ∈ K, μ * ‖x - y‖ ^ 2 ≤ inner ℝ (F x - F y) (x - y))
    (hFL : ∀ x ∈ K, ∀ y ∈ K, ‖F x - F y‖ ≤ L * ‖x - y‖)
    (hcut : L ^ 2 * (⨆ i, hD.1.eigenvalues i) < 2 * μ * (⨅ i, hD.1.eigenvalues i) ^ 2) :
    let T := weightedProjectionStep hne hcl hK hD.isSymmetricCoercive_toEuclideanLin.2 F
    let nr (v : E) := Real.sqrt (inner ℝ (D.toEuclideanLin v) v)
    (∃ q ∈ Ico (0 : ℝ) 1, ∀ x ∈ K, ∀ y ∈ K, nr (T x - T y) ≤ q * nr (x - y)) ∧
      ∃ a ∈ solutionSet K F, (∀ y ∈ solutionSet K F, y = a) ∧
        ∀ x, algorithm_12_1_1 hne hcl hK D hD F x → Tendsto x atTop (𝓝 a) := by
  let m := ⨅ i, hD.1.eigenvalues i
  let B := ⨆ i, hD.1.eigenvalues i
  obtain ⟨i, hi⟩ := exists_eq_ciInf_of_finite (f := hD.1.eigenvalues)
  have hm : 0 < m := by
    change 0 < ⨅ j, hD.1.eigenvalues j
    rw [← hi]
    exact hD.eigenvalues_pos i
  have hB : 0 < B :=
    (hD.eigenvalues_pos i).trans_le (le_ciSup (finite_range _).bddAbove i)
  have hbound := hD.1.isSymmetricBoundedBy_toEuclideanLin (lmin := m) (lmax := B)
    (fun i => ⟨ciInf_le (finite_range _).bddBelow i, le_ciSup (finite_range _).bddAbove i⟩)
  obtain ⟨⟨κ, hκ, hctr⟩, hconv⟩ := exists_weightedProjection_contraction_and_unique_solution
    hne hcl hK hD.isSymmetricCoercive_toEuclideanLin.2 hbound.isSymmetric
    hm hB hμ hL (fun x => ⟨hbound.le_re_inner x, hbound.re_inner_le x⟩) hFμ hFL hcut
  refine ⟨⟨Real.sqrt κ, ⟨Real.sqrt_nonneg _, (Real.sqrt_lt' zero_lt_one).2 (by simpa using hκ.2)⟩,
    fun x hx y hy => ?_⟩, hconv⟩
  have he := Real.sqrt_le_sqrt (hctr x hx y hy)
  rwa [Real.sqrt_mul hκ.1] at he

end FacchineiPang.Chapter12
