/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter01.RectangleMixedVertexPaths
import NumlibSurface.ElmanSilvesterWathen.Chapter03.StokesEstimatorCellData
import NumlibSurface.ElmanSilvesterWathen.Chapter08.NavierStokesRectanglePoissonReliability

/-! # Physical mixed-boundary residual estimates for rectangular Q₁–P₀ -/

namespace ElmanSilvesterWathen.Chapter08

open Chapter01 Chapter03 EuclideanSpace MeasureTheory Set SobolevMultiIndex TopologicalSpace

noncomputable section

local notation "V" => FlowSpace 2
local notation "H[" k "," Ω "]" => SobolevEuclidean 2 k 2 Ω

variable {D : Opens V} {I : Type*} [Fintype I] (M : PoissonRectangleQ1Mesh D I)
  (R : PoissonRectangleSideRefinement M) (B : Finset (I × Fin 4))

local notation "U" => StokesVelocity D
local notation "P" => StokesPressure D
local notation "C°[" i "]" => PoissonRectangle.cell (M.cells i)
local notation "ΓD" => M.essentialSides B
local notation "ΓN" => frontier (D : Set V) \ ΓD

omit [Fintype I] in
private theorem rectangularInteriorEdges (hD : Convex ℝ (D : Set V))
    (hne : (D : Set V).Nonempty) : M.triangulation.InteriorEdgesSubset := by
  apply M.triangulation.interiorEdgesSubset_of_regularOpen
  have h : (interior (D : Set V)).Nonempty := by
    rw [D.isOpen.interior_eq]
    exact hne
  exact (hD.interior_closure_eq_interior_of_nonempty_interior h).trans D.isOpen.interior_eq

variable (hD : Convex ℝ (D : Set V)) (hne : (D : Set V).Nonempty)

local notation "hI" => rectangularInteriorEdges M hD hne
local notation "tr" => M.triangulation.traceFamily hI
local notation "T_D" => stokesBoundaryTrace D tr ΓD
local notation "X" => homogeneousVelocitySpace D T_D
local notation "ℓ[" f "," g "]" => (navierStokesLoad D f +
  stokesWeakLoad D (stokesBoundaryTrace D tr ΓN) g)

set_option maxHeartbeats 6500000 in
-- The two estimators use the same dependent rectangle data and the same physical trace fibre.
/-- The weighted residual and the local Poisson estimator with oscillation
bound the physical gradient and pressure errors on a convex fitted rectangular mesh.
The actual Q₁–P₀ fields supply all cell data. The weak load includes the given
natural traction, and the nonlinear volume defect includes discrete convection. -/
theorem navierStokes_mixed_rectangular_q1pzero_reliability_of_nonsingular
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hB : ∀ e ∈ B, poissonRectangleIsBoundarySide M R e)
    (ha : ∀ i, (M.cells i).aspect ≤ ρ)
    (A : NavierStokesL4Embedding D) (Q : Submodule ℝ P) {ν : ℝ} (hν : 0 < ν)
    (f : Fin 2 → P) (gN : StokesBoundaryValues (M.triangulation.boundaryData.σ.restrict ΓN))
    {gD : StokesBoundaryValues (M.triangulation.boundaryData.σ.restrict ΓD)}
    {u : U} {p : P} (hu : IsWeakNavierStokesForLoad D A T_D gD ν ℓ[f,gN] u p)
    (hJ : (navierStokesWeakJacobian D A T_D Q ν u).IsInvertible) :
    ∃ δ > 0, ∃ C₁ > 0, ∃ C₂ > 0, ∀ (uh : U) (pc : I → ℝ),
      let ph := stokesRectanglePZeroExpansion M pc
      T_D uh = gD → p - ph ∈ Q → ‖u - uh‖ ≤ δ →
      (∀ j, uh j ∈ M.q1Space) →
      (∀ v : U, (∀ j, v j ∈ M.q1TestSpace tr B) →
        ν * stokesVelocityForm D uh v + navierStokesConvection D A uh uh v -
          stokesPressureForm D ph v = ℓ[f,gN] v) →
      ∃ (w : ∀ i, Fin 2 → H[2,C°[i]]) (r : ∀ i, H[1,C°[i]]),
        (∀ i j, stokesVelocityOfH2 C°[i] (w i) j = poissonRectangleRestrictH1 M i (uh j)) ∧
        (∀ i, weakDeriv (r i) 0 = poissonRectangleCellResidual M ph i) ∧
        (stokesVelocityGradientNorm (u - uh) + ‖p - ph‖ ≤
          C₁ * Real.sqrt (navierStokesRectangularExplicitEstimatorSq M R B ν f gN w r)) ∧
        (stokesVelocityGradientNorm (u - uh) + ‖p - ph‖ ≤
          C₂ * (navierStokesRectangleImplicitEstimator M R B hν f gN w r +
            Real.sqrt (navierStokesRectangularOscillationSq M R B ν f gN w r))) := by
  have hchains := poissonRectangleAveragingSideChain_mixedDirichlet M R
    (poissonRectangle_noPinchedVertices_of_convex M hD) B
  obtain ⟨δ₁, hδ₁, C₁, hC₁, hweighted⟩ :=
    navierStokes_rectangular_residual_reliability_of_nonsingular M R B hI A Q
      hρ hB hchains ha ν f gN hu hJ
  obtain ⟨δ₂, hδ₂, C₂, hC₂, himplicit⟩ :=
    proposition_8_9_rectangular_with_oscillation M R B hI A Q hρ hB hchains ha hν f gN hu hJ
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, C₁, hC₁, C₂, hC₂, ?_⟩
  intro uh pc ph ht hp hnear hQ1 hmom
  let e : X := ⟨u - uh, by
    change T_D (u - uh) = 0
    have hv : T_D u = gD := hu.1
    rw [map_sub, hv, ht, sub_self]⟩
  let z : X × Q := (e, ⟨p - ph, hp⟩)
  obtain ⟨w, r, hw, hr, _, _⟩ := exists_stokesRectangleQ1PZeroCellData M uh hQ1 pc
  have hw' (i : I) (j : Fin 2) :
      stokesVelocityOfH2 C°[i] (w i) j = poissonRectangleRestrictH1 M i (uh j) :=
    congrArg (fun v : StokesVelocity C°[i] => v j) (hw i).symm
  have hr' (i : I) : weakDeriv (r i) 0 = poissonRectangleCellResidual M ph i := (hr i).symm
  have horth (v : X) (hv : ∀ j, (v : U) j ∈ M.q1TestSpace tr B) :
      (navierStokesGaugeResidual A T_D Q ν ℓ[f,gN] uh ph).1 v = 0 := by
    change ℓ[f,gN] v - navierStokesConvection D A uh uh v -
      ν * stokesVelocityForm D uh v + stokesPressureForm D ph v = 0
    linarith only [hmom v hv]
  have h₁ : u - (z.1 : U) = uh := sub_sub_cancel _ _
  have h₂ : p - (z.2 : P) = ph := sub_sub_cancel _ _
  have hw'₀ (i : I) (j : Fin 2) : stokesVelocityOfH2 C°[i] (w i) j =
      poissonRectangleRestrictH1 M i ((u - (z.1 : U)) j) := by rw [h₁]; exact hw' i j
  have hr'₀ (i : I) : weakDeriv (r i) 0 =
      poissonRectangleCellResidual M (p - (z.2 : P)) i := by rw [h₂]; exact hr' i
  have horth₀ (v : X) (hv : ∀ j, (v : U) j ∈ M.q1TestSpace tr B) :
      (navierStokesGaugeResidual A T_D Q ν ℓ[f,gN] (u - (z.1 : U)) (p - (z.2 : P))).1 v = 0 := by
    rw [h₁, h₂]
    exact horth v hv
  exact ⟨w, r, hw', hr', hweighted z (hnear.trans (min_le_left _ _)) w r hw'₀ hr'₀ horth₀,
    himplicit z (hnear.trans (min_le_right _ _)) w r hw'₀ hr'₀ horth₀⟩

end

end ElmanSilvesterWathen.Chapter08
