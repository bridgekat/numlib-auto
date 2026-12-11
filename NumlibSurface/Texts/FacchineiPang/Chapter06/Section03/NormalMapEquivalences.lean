/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.AffineNormalInjective
import NumlibSurface.Texts.FacchineiPang.Chapter04.Section02.CoherentDegree
import NumlibSurface.Texts.FacchineiPang.Chapter06.Section03.OpenInverse
import NumlibSurface.Texts.FacchineiPang.Chapter06.Section03.UniformErrorBound

/-!
# Global affine VI and piecewise affine inverse equivalences
-/

open ConvexAnalysis Set

namespace FacchineiPang.Chapter06

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "Mat" => Matrix (Fin n) (Fin n) ℝ

/-- **Theorem 6.3.18** of [facchinei2003finite] for a fully solvable
polyhedral affine VI. A common error bound, a Lipschitzian pair, openness
of the normal map, and unique solvability for every load are equivalent.
They also characterize a globally Lipschitz normal map with globally
Lipschitz inverse. -/
theorem theorem_6_3_18 {K : Set E} (hK : Polyhedral K) (M : Mat)
    (hfull : AffineVI.range K M.toEuclideanLin = univ) :
    let A := M.toEuclideanLin
    let N := variationalInequalityNormalMap K A
    let U := AffineVI.HasUniformNaturalErrorBound K A
    let S := ∀ q : E, ∃! x, IsVariationalInequalitySolution (fun y => q + A y) 0 0 K x
    (U ↔ AffineVI.IsLipschitzian K A) ∧ (U ↔ IsOpenMap N) ∧ (U ↔ S) ∧
      (U ↔ IsGloballyLipschitzHomeomorphism N) := by
  dsimp only
  let A := M.toEuclideanLin
  let N := variationalInequalityNormalMap K A
  have hzero : (0 : E) ∈ AffineVI.range K A := hfull ▸ mem_univ _
  obtain ⟨x, hx⟩ := hzero
  have hne : K.Nonempty := ⟨x, (isVariationalInequalitySolution_zero_zero_iff.mp hx).1⟩
  have hPA : IsPiecewiseAffine N := AffineVI.isPiecewiseAffine_normalMap A hK hne
  have hopen := theorem_6_3_18_uniform_iff_normal_open hK M hfull
  have hbij : AffineVI.HasUniformNaturalErrorBound K A ↔ Function.Bijective N := by
    refine ⟨fun h => ?_, fun h => theorem_6_3_18_of_globally_unique hK M
      ((variationalInequalityNormalMap_bijective_iff hne hK.isClosed hK.convex).mp h)⟩
    have ho := hopen.mp h
    exact ⟨AffineVI.injective_normalMap_of_isOpenMap hK hne A ho,
      (hPA.isOpenMap_iff_surjective_and_hasLipschitzFibers.mp ho).1⟩
  exact ⟨theorem_6_3_18_uniform_iff_lipschitzian hK.isClosed hK.convex M, hopen,
    hbij.trans (variationalInequalityNormalMap_bijective_iff hne hK.isClosed hK.convex),
    hbij.trans hPA.isGloballyLipschitzHomeomorphism_iff_bijective.symm⟩

/-- The equidimensional clause of **Proposition 6.3.19** of
[facchinei2003finite]. A piecewise affine self-map is open precisely when
it is coherently oriented, equivalently when it is surjective and its
inverse fibers satisfy the global Lipschitz estimate. -/
theorem proposition_6_3_19_equidimensional {f : E → E} (hf : IsPiecewiseAffine f) :
    (IsOpenMap f ↔ IsCoherentlyOriented f) ∧
      (IsCoherentlyOriented f ↔ Function.Surjective f ∧ HasLipschitzFibers f) := by
  have ho := Chapter04.proposition_4_2_15 hf
  exact ⟨ho.symm, ho.trans (proposition_6_3_19_open_iff_lipschitz_fibers hf)⟩

end FacchineiPang.Chapter06
