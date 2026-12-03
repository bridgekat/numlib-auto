/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Calculus.PiecewiseAffine.Bouligand
import Numlib.Analysis.Matrix.ToEuclideanLin
import Numlib.Analysis.Variational.Inequality.AffineUniqueSolvability

/-!
# Global unique solvability of an affine VI

For Theorem 4.3.2 of [facchinei2003finite], the normal map encodes all shifts
of the affine VI. The natural map encodes only shifts in the range of $M-I$.
The converse natural-map criterion below therefore assumes surjectivity of
$I-M$.
-/

open Set

namespace FacchineiPang.Chapter04

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "Mat" => Matrix (Fin n) (Fin n) ℝ

/-- The normal-map equivalence in Theorem 4.3.2(a)–(b) of [facchinei2003finite]. -/
theorem theorem_4_3_2_normal_bijective_iff (K : Set E) (hne : K.Nonempty)
    (hK : ConvexAnalysis.Polyhedral K) (M : Mat) :
    Function.Bijective (variationalInequalityNormalMap K M.toEuclideanLin) ↔
      ∀ q : E, ∃! x, IsVariationalInequalitySolution
        (fun y => q + M.toEuclideanLin y) 0 0 K x :=
  variationalInequalityNormalMap_bijective_iff hne hK.isClosed hK.convex

/-- The natural-map implication from Theorem 4.3.2(b) to (a) of [facchinei2003finite]. -/
theorem theorem_4_3_2_natural_bijective (K : Set E) (hne : K.Nonempty)
    (hK : ConvexAnalysis.Polyhedral K) (M : Mat)
    (hU : ∀ q : E, ∃! x, IsVariationalInequalitySolution
      (fun y => q + M.toEuclideanLin y) 0 0 K x) :
    Function.Bijective (variationalInequalityNaturalMap K M.toEuclideanLin) :=
  AffineVI.naturalMap_bijective_of_globally_unique M.toEuclideanLin hne hK.isClosed hK.convex hU

/-- The natural-map equivalence in Theorem 4.3.2(a)–(b) of [facchinei2003finite]
with the additional hypothesis that $I-M$ is surjective. -/
theorem theorem_4_3_2_natural_bijective_iff (K : Set E) (hne : K.Nonempty)
    (hK : ConvexAnalysis.Polyhedral K) (M : Mat)
    (hM : Function.Surjective (1 - M.toEuclideanLin : E →ₗ[ℝ] E)) :
    Function.Bijective (variationalInequalityNaturalMap K M.toEuclideanLin) ↔
      ∀ q : E, ∃! x, IsVariationalInequalitySolution
        (fun y => q + M.toEuclideanLin y) 0 0 K x :=
  AffineVI.naturalMap_bijective_iff_globally_unique_of_one_sub_surjective
    M.toEuclideanLin hne hK.isClosed hK.convex hM

/-- The homeomorphism criteria in Theorem 4.3.2(e) of [facchinei2003finite],
corresponding to parts (a), (b), and (d) of Theorem 4.2.11, apply to either affine VI map. -/
theorem theorem_4_3_2_homeomorphism_criteria (K : Set E) (hne : K.Nonempty)
    (hK : ConvexAnalysis.Polyhedral K) (M : Mat) (f : E → E)
    (hf : f = variationalInequalityNormalMap K M.toEuclideanLin ∨
      f = variationalInequalityNaturalMap K M.toEuclideanLin) :
    (IsHomeomorph f ↔ Function.Bijective f) ∧
      (IsGloballyLipschitzHomeomorphism f ↔ Function.Bijective f) := by
  have hp : IsPiecewiseAffine f := by
    rcases hf with rfl | rfl
    · exact AffineVI.isPiecewiseAffine_normalMap M.toEuclideanLin hK hne
    · exact AffineVI.isPiecewiseAffine_naturalMap M.toEuclideanLin hK hne
  exact ⟨hp.isHomeomorph_iff_bijective, hp.isGloballyLipschitzHomeomorphism_iff_bijective⟩

/-- The piecewise-affine, Bouligand differentiable solution map in Theorem 4.3.2
of [facchinei2003finite]. -/
theorem theorem_4_3_2_piecewiseAffine_solutionMap (K : Set E) (hne : K.Nonempty)
    (hK : ConvexAnalysis.Polyhedral K) (M : Mat)
    (hU : ∀ q : E, ∃! x, IsVariationalInequalitySolution
      (fun y => q + M.toEuclideanLin y) 0 0 K x) :
    ∃ x : E → E, IsPiecewiseAffine x ∧ (∀ q, BouligandDifferentiableAt x q) ∧
      ∀ q, IsVariationalInequalitySolution (fun y => q + M.toEuclideanLin y) 0 0 K (x q) := by
  obtain ⟨x, hp, hx⟩ := AffineVI.exists_isPiecewiseAffine_solutionMap M.toEuclideanLin hne hK hU
  exact ⟨x, hp, hp.bouligandDifferentiableAt, hx⟩

end FacchineiPang.Chapter04
