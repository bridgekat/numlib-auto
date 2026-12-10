/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Calculus.PiecewiseAffine.GenericFiber
import Numlib.Analysis.Matrix.ToEuclideanLin
import Numlib.Analysis.Variational.Inequality.AffineUniqueSolvability
import Numlib.Analysis.Variational.Inequality.AffineKernel

/-!
# Generic finite affine VI solution sets

Proposition 6.3.17 of [facchinei2003finite] applies finite fibers of the
normal map at regular target values. The translation between shifts and
target values includes a sign change.
-/

open ConvexAnalysis Set

namespace FacchineiPang.Chapter06

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "Mat" => Matrix (Fin n) (Fin n) ℝ

/-- Proposition 6.3.17 of [facchinei2003finite]. An open subset of the affine
VI range contains a relatively dense open subset with finite nonempty solution sets. -/
theorem proposition_6_3_17 {K Ω : Set E} (hK : Polyhedral K) (M : Mat)
    (hΩ : IsOpen Ω) (hsub : Ω ⊆ AffineVI.range K M.toEuclideanLin) :
    let S (q : E) : Set E :=
      {x | IsVariationalInequalitySolution (fun y => q + M.toEuclideanLin y) 0 0 K x}
    ∃ U ⊆ Ω, IsOpen U ∧ Ω ⊆ closure U ∧ ∀ q ∈ U, (S q).Nonempty ∧ (S q).Finite := by
  rcases Ω.eq_empty_or_nonempty with h | ⟨q, hq⟩
  · subst Ω
    exact ⟨∅, subset_rfl, isOpen_empty, empty_subset _, fun _ h => (notMem_empty _ h).elim⟩
  obtain ⟨x, hx⟩ := hsub hq
  have hne : K.Nonempty := ⟨x, (isVariationalInequalitySolution_zero_zero_iff.mp hx).1⟩
  obtain ⟨D, hDo, hDd, hD⟩ :=
    (AffineVI.isPiecewiseAffine_normalMap M.toEuclideanLin hK hne).exists_isOpen_dense_finite_fiber
  let N := variationalInequalityNormalMap K M.toEuclideanLin
  let V := (fun q : E => -q) ⁻¹' D
  have hVo : IsOpen V := hDo.preimage continuous_neg
  have hVd : Dense V := hDd.preimage (Homeomorph.neg E).isOpenMap
  refine ⟨Ω ∩ V, inter_subset_left, hΩ.inter hVo, ?_, fun p hp => ?_⟩
  · intro y hy
    exact hΩ.inter_closure ⟨hy, hVd y⟩
  · refine ⟨hsub hp.1, ?_⟩
    apply ((hD (-p) hp.2).image (bestApprox K)).subset
    intro y hy
    have hyv : IsVariationalInequalitySolution (fun v => p + M.toEuclideanLin v) 0 0 K y := hy
    obtain ⟨z, he, hz⟩ :=
      (isVariationalInequalitySolution_iff_exists_normalMap_eq_zero
        (F := fun v : E => p + M.toEuclideanLin v) (x := y) hne hK.isClosed hK.convex).mp hyv
    rw [variationalInequalityNormalMap_add_const] at hz
    have hw : N z = -p := (eq_neg_iff_add_eq_zero).mpr (by rwa [add_comm])
    exact ⟨z, hw, he.symm⟩

end FacchineiPang.Chapter06
