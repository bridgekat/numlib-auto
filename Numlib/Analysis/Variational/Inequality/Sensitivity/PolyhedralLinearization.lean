/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Calculus.FDeriv.Bouligand.Operations
import Numlib.Analysis.InnerProductSpace.Projection.Polyhedral
import Numlib.Analysis.Variational.Inequality.Projection

/-!
# The strong directional model of a polyhedral normal map
-/

open ContinuousLinearMap Filter InnerProductSpace Set Topology

namespace ConvexAnalysis.Polyhedral

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {K : Set E} {F : E → E}

/-- A polyhedral critical cone is the intersection of the active homogeneous
halfspaces with the hyperplane orthogonal to the normal. -/
theorem criticalConeAt (hK : Polyhedral K) {p : E} (hp : p ∈ K) (v : E) :
    Polyhedral (ConvexAnalysis.criticalConeAt K p v) := by
  obtain ⟨m, a, b, hK'⟩ := hK.exists_inner_halfspaces
  have hp' : ∀ i, inner ℝ p (a i) ≤ b i := by simpa only [hK', mem_ofPred_eq] using hp
  rw [ConvexAnalysis.criticalConeAt, hK', posTangentConeAt_halfspaces hp']
  apply Polyhedral.inter
  · let I := {i : Fin m | inner ℝ p (a i) = b i}
    have he : (activeHalfspaceCone a b p : Set E) = ⋂ i : I, {x | inner ℝ x (a i) ≤ 0} := by
      ext x
      simp only [SetLike.mem_coe, mem_activeHalfspaceCone, mem_iInter, mem_ofPred_eq]
      exact ⟨fun h i => h i i.property, fun h i hi => h ⟨i, hi⟩⟩
    rw [he]
    exact polyhedral_iInter fun i => polyhedral_halfSpace ((innerₗ E).flip (a i)) 0
  · let L := (innerₗ E).flip v
    have he : {d : E | inner ℝ d v = 0} = {d : E | L d ≤ 0} ∩ {d : E | (-L) d ≤ 0} := by
      ext d
      simp only [mem_ofPred_eq, mem_inter_iff, LinearMap.neg_apply, neg_nonpos]
      exact ⟨fun h => ⟨h.le, h.ge⟩, fun h => le_antisymm h.1 h.2⟩
    rw [he]
    exact (polyhedral_halfSpace L 0).inter (polyhedral_halfSpace (-L) 0)

/-- The strong Bouligand derivative of the polyhedral normal map is the
normal map of the field derivative on the projection critical cone. -/
theorem hasStrongBouligandDerivativeAt_normalMap (hK : Polyhedral K) (hne : K.Nonempty) (z : E)
    (hF : ContDiffAt ℝ 1 F (bestApprox K z)) :
    HasStrongBouligandDerivativeAt (variationalInequalityNormalMap K F)
      (variationalInequalityNormalMap (projectionCriticalCone K z)
        (fderiv ℝ F (bestApprox K z))) z := by
  let P := bestApprox K
  let C := bestApprox (projectionCriticalCone K z)
  let A := fderiv ℝ F (P z)
  let S (x : E) := F (P x) - P x
  let DS (d : E) := (A - ContinuousLinearMap.id ℝ E) (C d)
  have hOuter : HasStrictFDerivAt (fun y => F y - y)
      (A - ContinuousLinearMap.id ℝ E) (P z) :=
    (hF.hasStrictFDerivAt_fderiv one_ne_zero).sub (hasStrictFDerivAt_id (P z))
  have hS : HasStrongBouligandDerivativeAt S DS z :=
    (hK.hasStrongBouligandDerivativeAt_bestApprox hne z).comp_hasStrictFDerivAt hOuter
  let L : (E × E) →L[ℝ] E := fst ℝ E E + snd ℝ E E
  have hid := (hasStrictFDerivAt_id z).hasStrongBouligandDerivativeAt.1
  have hL : HasBouligandDerivativeAt (L : (E × E) → E) L (S z, z) :=
    L.hasStrictFDerivAt.hasStrongBouligandDerivativeAt.1
  have hSB : HasBouligandDerivativeAt (fun x => S x + x) (fun d => DS d + d) z :=
    HasBouligandDerivativeAt.comp (f := fun y : E => (S y, y)) (x := z)
      hL (hS.1.prodMk hid)
  have hN : variationalInequalityNormalMap K F = fun x => S x + x := by
    funext x
    simp only [variationalInequalityNormalMap, S, P]
    abel
  have hDN : variationalInequalityNormalMap (projectionCriticalCone K z) A =
      fun d => DS d + d := by
    funext d
    simp only [variationalInequalityNormalMap, DS, C, sub_apply, id_apply]
    abel
  rw [hN, hDN]
  refine ⟨hSB, ?_⟩
  have he : (fun x => S x + x - (S z + z) - (DS (x - z) + (x - z))) =
      fun x => S x - S z - DS (x - z) := by
    funext y
    abel
  rw [he]
  exact hS.2

end ConvexAnalysis.Polyhedral
