/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter04.TetrahedralTaylorHoodSchur

/-! # Inertia of the physical enclosed tetrahedral Taylor–Hood matrix -/

namespace ElmanSilvesterWathen.Chapter04.TetrahedralTaylorHood

open Approximation.SimplexLagrange Chapter01 Chapter03 Matrix Set SobolevMultiIndex TopologicalSpace
open scoped Matrix

noncomputable section

local notation "V" => FlowSpace 3

private theorem pressureNode_nonempty {Ω : Opens V} {I : Type*}
    (M : PoissonTetrahedralMesh Ω I) (hΩ : (Ω : Set V).Nonempty) :
    Nonempty (PressureNode M) := by
  obtain ⟨x, hx⟩ := hΩ
  have hx' : x ∈ ⋃ i, closure (poissonAffineTetrahedron (M.linear i) (M.origin i) : Set V) := by
    rw [← M.closure_eq]
    exact subset_closure hx
  obtain ⟨i, _⟩ := Set.mem_iUnion.mp hx'
  exact ⟨⟨_, ⟨(i, (0 : Fin 4)), rfl⟩⟩⟩

/-- **Equation (4.2) and Remark 4.13** of [elman2014finite].
An enclosed fitted tetrahedral Taylor–Hood matrix on the facet-patch mesh class has
one hydrostatic zero eigenvalue, one fewer negative eigenvalue than pressure unknowns,
and one positive eigenvalue per free velocity component. -/
theorem inertia {Ω : Opens V} {I : Type*} [Fintype I] (M : PoissonTetrahedralMesh Ω I)
    (hΩ : IsLipschitzDomain (d := 2) (Ω : Set V))
    (hb : Bornology.IsBounded (Ω : Set V)) (hc : IsConnected (Ω : Set V))
    {σ : ℝ} (hσ : 0 < σ)
    (hshape : ∀ i, stokesTetrahedronChartScale M i * ‖(M.linear i).symm.toContinuousLinearMap‖ ≤ σ)
    (hpatch : StokesTetrahedronFacetPatchEdgeConnected M) :
    let K := matrices M
    ∃ hHerm : (discreteStokesMatrix K.velocity K.divergence 0).IsHermitian,
      hHerm.inertia = (Fintype.card (PressureNode M) - 1, 1, Fintype.card (VelocityNode M)) := by
  classical
  intro K
  obtain ⟨hA, hker⟩ := schur_kernel M hΩ hb hc hσ hshape hpatch
  obtain ⟨p⟩ := pressureNode_nonempty M hc.nonempty
  have hone : (1 : PressureNode M → ℝ) ≠ 0 := by
    intro he
    have hp := congrFun he p
    exact one_ne_zero hp
  exact ⟨_, stokesMatrix_inertia_enclosed hA K.divergence PosSemidef.zero hone hker⟩

end

end ElmanSilvesterWathen.Chapter04.TetrahedralTaylorHood
