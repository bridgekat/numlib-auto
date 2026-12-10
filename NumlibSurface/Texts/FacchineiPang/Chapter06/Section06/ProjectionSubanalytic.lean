/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Analytic.PolyhedralSemianalytic
import Numlib.Analysis.Analytic.SubanalyticClosure
import Numlib.Analysis.InnerProductSpace.Projection.Polyhedral
import NumlibSurface.Texts.FacchineiPang.Chapter06.Section06.Projection
import NumlibSurface.Texts.FacchineiPang.Chapter06.Section06.Subanalytic

/-!
# Subanalyticity of projector graphs
-/

open ConvexAnalysis Metric RealAnalyticGeometry Set

namespace FacchineiPang.Chapter06

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

/-- **Lemma 6.6.2** of [facchinei2003finite] for a nonempty polyhedron.
Its projector graph is semianalytic. -/
theorem lemma_6_6_2_polyhedral {S : Set E} (hne : S.Nonempty) (hS : Polyhedral S) :
    definition_6_6_1_function univ (bestApprox S) := by
  have h := (hS.isPiecewiseAffine_bestApprox hne).isSemianalytic_graph.isSubanalytic
  simpa only [definition_6_6_1_function, image_univ] using
    fun z (_ : z ∈ range (fun x ↦ (x, bestApprox S x))) ↦ h z

/-- The metric argument of **Lemma 6.6.2** of [facchinei2003finite].
Subanalyticity of the squared distance graph suffices for subanalyticity
of the Euclidean projector graph. -/
theorem lemma_6_6_2_of_sqInfDist_subanalytic {S : Set E} (hne : S.Nonempty)
    (hcl : IsClosed S) (hcv : Convex ℝ S) (hS : definition_6_6_1_set S)
    (hd : IsSubanalytic (range (fun x ↦ (x, infDist x S ^ 2)))) :
    definition_6_6_1_function univ (bestApprox S) := by
  have hs := (definition_6_6_1_set_iff_isSubanalytic_of_isClosed hcl).mp hS
  let q (z : E × E) := (z.1, ‖z.1 - z.2‖ ^ 2)
  have hq : AnalyticOnNhd ℝ q univ :=
    analyticOnNhd_fst.prod (analyticOnNhd_norm_sq.comp
      (analyticOnNhd_fst.sub analyticOnNhd_snd) (mapsTo_univ _ _))
  have hdist : {z : E × E | dist z.1 z.2 ^ 2 - infDist z.1 S ^ 2 = 0} =
      q ⁻¹' range (fun x ↦ (x, infDist x S ^ 2)) := by
    ext z
    simp only [mem_ofPred_eq, sub_eq_zero, dist_eq_norm, mem_preimage, mem_range]
    constructor
    · intro hz
      exact ⟨z.1, Prod.ext rfl hz.symm⟩
    · rintro ⟨x, hx⟩
      have he : x = z.1 := congrArg Prod.fst hx
      subst x
      exact (congrArg Prod.snd hx).symm
  have hu : IsSemianalytic (univ : Set E) := by
    simpa using isSemianalytic_setOf_eq
      (analyticOnNhd_const (v := (0 : ℝ)) (s := (univ : Set E)))
      (analyticOnNhd_const (v := (0 : ℝ)))
  have hgraph : IsSubanalytic (range (fun x ↦ (x, bestApprox S x))) := by
    rw [lemma_6_6_2_graph hne hcl hcv, hdist]
    exact (hu.isSubanalytic.prod hs).inter (hd.preimage hq)
  simpa only [definition_6_6_1_function, image_univ] using
    fun z (_ : z ∈ range (fun x ↦ (x, bestApprox S x))) ↦ hgraph z

end FacchineiPang.Chapter06
