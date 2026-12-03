/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Calculus.PiecewiseAffine.OrientationLine
import Numlib.Analysis.Calculus.PiecewiseAffine.Selection
import Numlib.Analysis.InnerProductSpace.Projection.NormalCellGeometry
import Numlib.Analysis.Matrix.ToEuclideanLin
import Numlib.Analysis.Variational.Inequality.AffineCriticalMap

/-!
# Coherently oriented affine VI normal maps

Theorem 4.3.1 of [facchinei2003finite] gives injectivity in all dimensions.
Here it is proved in dimension one and for affine subspaces. The critical-cone
reduction also isolates the remaining injectivity and open-image inputs.
-/

open Set ConvexAnalysis Filter
open scoped Topology

namespace FacchineiPang.Chapter04

local notation "E[" n "]" => EuclideanSpace ℝ (Fin n)

/-- Theorem 4.3.1 of [facchinei2003finite] in dimension one. -/
theorem theorem_4_3_1_line (K : Set (EuclideanSpace ℝ (Fin 1)))
    (M : Matrix (Fin 1) (Fin 1) ℝ)
    (hM : IsCoherentlyOriented (variationalInequalityNormalMap K M.toEuclideanLin)) :
    Function.Injective (variationalInequalityNormalMap K M.toEuclideanLin) :=
  hM.injective_of_finrank_eq_one (by simp)

/-- Theorem 4.3.1 of [facchinei2003finite] for a nonempty affine subspace. -/
theorem theorem_4_3_1_affineSubspace {n : ℕ}
    (K : AffineSubspace ℝ E[n]) (hne : (K : Set E[n]).Nonempty)
    (M : Matrix (Fin n) (Fin n) ℝ)
    (hM : IsCoherentlyOriented (variationalInequalityNormalMap (K : Set E[n]) M.toEuclideanLin)) :
    Function.Injective (variationalInequalityNormalMap (K : Set E[n]) M.toEuclideanLin) := by
  let E := EuclideanSpace ℝ (Fin n)
  obtain ⟨x, hx⟩ := hne
  obtain ⟨P, hP⟩ := exists_continuousAffine_bestApprox_affineSubspace hx
  let L := M.toEuclideanLin.toContinuousLinearMap.toContinuousAffineMap
  let I := (ContinuousLinearMap.id ℝ E).toContinuousAffineMap
  let N := L.comp P + I - P
  have he : variationalInequalityNormalMap (K : Set E) M.toEuclideanLin = N := by
    funext z
    rw [variationalInequalityNormalMap, hP]
    rfl
  rw [he] at hM ⊢
  obtain ⟨_, S, hS, hSdet⟩ := hM
  have hN := N.mem_finset_of_eqOn_open isOpen_univ univ_nonempty fun z _ => hS z
  have hdet : N.toAffineMap.linear.det ≠ 0 := by
    rcases hSdet with h | h
    · exact (h N hN).ne'
    · exact (h N hN).ne
  refine N.toAffineMap.linear_injective_iff.mp ?_
  rw [← LinearMap.ker_eq_bot]
  exact not_not.mp fun h => hdet (LinearMap.det_eq_zero_iff_ker_ne_bot.mpr h)

/-- The projection critical-cone reduction from the proof of Theorem 4.3.1
of [facchinei2003finite]. The local model inherits coherent orientation. -/
theorem theorem_4_3_1_criticalCone_model {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK : Polyhedral K) (hne : K.Nonempty) (M : Matrix (Fin n) (Fin n) ℝ)
    (hM : IsCoherentlyOriented (variationalInequalityNormalMap K M.toEuclideanLin))
    (x : EuclideanSpace ℝ (Fin n)) :
    let N := variationalInequalityNormalMap K M.toEuclideanLin
    let C := variationalInequalityNormalMap (projectionCriticalCone K x) M.toEuclideanLin
    (N =ᶠ[𝓝 x] fun y => N x + C (y - x)) ∧ IsCoherentlyOriented C :=
  ⟨AffineVI.eventuallyEq_normalMap_add_criticalCone hK hne M.toEuclideanLin x,
    AffineVI.isCoherentlyOriented_normalMap_criticalCone hK hne M.toEuclideanLin x hM⟩

/-- The global injectivity step in Theorem 4.3.1 of [facchinei2003finite].
The hypotheses specify the critical-cone injectivity and open-image inputs. -/
theorem theorem_4_3_1_of_criticalCone_injective_and_open_image {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : Polyhedral K) (hne : K.Nonempty)
    (M : Matrix (Fin n) (Fin n) ℝ)
    (hM : IsCoherentlyOriented (variationalInequalityNormalMap K M.toEuclideanLin))
    (hI : ∀ x,
      IsCoherentlyOriented
        (variationalInequalityNormalMap (projectionCriticalCone K x) M.toEuclideanLin) →
      Function.Injective
        (variationalInequalityNormalMap (projectionCriticalCone K x) M.toEuclideanLin))
    (ho : ∀ U : Set (EuclideanSpace ℝ (Fin n)), IsOpen U →
      InjOn (variationalInequalityNormalMap K M.toEuclideanLin) U →
      IsOpen (variationalInequalityNormalMap K M.toEuclideanLin '' U)) :
    Function.Injective (variationalInequalityNormalMap K M.toEuclideanLin) :=
  (AffineVI.normalMap_isHomeomorph_of_criticalCone_injective_and_open_image
    hK hne M.toEuclideanLin hM hI ho).injective

end FacchineiPang.Chapter04
