/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Calculus.PiecewiseAffine.OrientationGerm
import Numlib.Analysis.InnerProductSpace.Projection.Polyhedral
import Numlib.Analysis.Variational.Inequality.Projection
import Numlib.Topology.LocalHomeomorphism.OpenImage
import Numlib.Topology.LocalHomeomorphism.Proper

/-!
# The normal map of a projection critical cone

A polyhedral projection is affine in a neighborhood of each point after
adding the projection of the displacement onto the critical cone. This
identifies the exact local normal map and transfers coherent orientation to
that positively homogeneous map.
-/

open Filter Set ConvexAnalysis
open scoped Topology

namespace AffineVI

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {K : Set E} (hK : Polyhedral K) (hne : K.Nonempty) (A : E →ₗ[ℝ] E)
include hK hne

/-- The affine VI normal map agrees near each base point with its translated
projection critical-cone normal map. -/
theorem eventuallyEq_normalMap_add_criticalCone (x : E) :
    variationalInequalityNormalMap K A =ᶠ[𝓝 x] fun y =>
      variationalInequalityNormalMap K A x +
        variationalInequalityNormalMap (projectionCriticalCone K x) A (y - x) := by
  filter_upwards [hK.eventuallyEq_bestApprox_add_criticalCone hne x] with y hy
  simp only [variationalInequalityNormalMap]
  rw [hy, map_add]
  abel

/-- The critical-cone normal map inherits coherent orientation from the original
polyhedral normal map. -/
theorem isCoherentlyOriented_normalMap_criticalCone (x : E)
    (hA : IsCoherentlyOriented (variationalInequalityNormalMap K A)) :
    IsCoherentlyOriented (variationalInequalityNormalMap (projectionCriticalCone K x) A) := by
  have hp := (hK.hasStrongBouligandDerivativeAt_bestApprox hne x).1
  obtain ⟨L, s, hs, hL⟩ := hp.1
  have hcont : Continuous (bestApprox (projectionCriticalCone K x)) :=
    (hp.lipschitzWith hs hL).continuous
  refine hA.of_eventuallyEq_translated_homogeneous
    (((A.toContinuousLinearMap.continuous.comp hcont).add continuous_id).sub hcont)
    (fun t ht d => ?_) x (eventuallyEq_normalMap_add_criticalCone hK hne A x)
  simp only [variationalInequalityNormalMap, hp.map_nonneg_smul ht, map_smul, smul_add, smul_sub]

/-- Injectivity of the oriented critical-cone normal maps and openness of the
injective restrictions give a global normal-map homeomorphism. -/
theorem normalMap_isHomeomorph_of_criticalCone_injective_and_open_image
    (hc : IsCoherentlyOriented (variationalInequalityNormalMap K A))
    (hI : ∀ x,
      IsCoherentlyOriented (variationalInequalityNormalMap (projectionCriticalCone K x) A) →
      Function.Injective (variationalInequalityNormalMap (projectionCriticalCone K x) A))
    (hopen : ∀ U : Set E, IsOpen U → InjOn (variationalInequalityNormalMap K A) U →
      IsOpen (variationalInequalityNormalMap K A '' U)) :
    IsHomeomorph (variationalInequalityNormalMap K A) := by
  let N := variationalInequalityNormalMap K A
  refine (isHomeomorph_iff_tendsto_norm_atTop_and_isLocalHomeomorph hc.1).mpr
    ⟨hc.tendsto_norm_cobounded_atTop, ?_⟩
  rw [isLocalHomeomorph_iff_isLocalHomeomorphOn_univ,
    isLocalHomeomorphOn_iff_isLocalHomeomorphAtOn_of_open_image isOpen_univ (fun U _ => hopen U)]
  intro x hx
  obtain ⟨U, hU, hUopen, hxU⟩ :=
    mem_nhds_iff.mp (eventuallyEq_normalMap_add_criticalCone hK hne A x)
  have hNU : InjOn N U := by
    intro y hy z hz he
    have hey : N y = N x + variationalInequalityNormalMap (projectionCriticalCone K x) A (y - x) :=
      hU hy
    have hez : N z = N x + variationalInequalityNormalMap (projectionCriticalCone K x) A (z - x) :=
      hU hz
    rw [hey, hez] at he
    have hsub := hI x (isCoherentlyOriented_normalMap_criticalCone hK hne A x hc)
      (add_left_cancel he)
    simpa only [sub_add_cancel] using congrArg (fun w : E => w + x) hsub
  obtain ⟨V, _, hV, hxV, he⟩ :=
    isLocalHomeomorphAtOn_of_continuousOn_injOn hUopen hc.1.continuousOn hNU hxU
  exact ⟨V, subset_univ _, hV, hxV, he⟩

end AffineVI
