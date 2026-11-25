/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter08.EnclosedSmallDataResidual
import NumlibSurface.ElmanSilvesterWathen.Chapter08.NavierStokesRectanglePoissonReliability
import NumlibSurface.ElmanSilvesterWathen.Chapter08.EnclosedNavierStokesConformingNorms
import NumlibSurface.ElmanSilvesterWathen.Chapter08.StabilizedGalerkinForms
import NumlibSurface.ElmanSilvesterWathen.Chapter03.StokesEstimatorCellData

/-!
# Corrected small-data reliability for enclosed rectangular Navier–Stokes flow

Strict (8.17) supplies the continuous inverse constant and a certified
velocity-error radius. For the assembled pressure-jump stabilized Q₁–P₀
pair, the local Poisson indicator and physical oscillation bound the error
inside that radius. The fixed continuous trace can be chosen independently
of the fitted rectangle mesh used to form the estimator. The oscillation
terms account for residual components missed by the estimator moments.
-/

namespace ElmanSilvesterWathen.Chapter08

open Chapter01 Chapter03 MeasureTheory Set SobolevMultiIndex TopologicalSpace

noncomputable section

local notation "V" => FlowSpace 2
local notation "H[" k "," D "]" => SobolevEuclidean 2 k 2 D

set_option synthInstance.maxSize 1024
set_option backward.isDefEq.respectTransparency false

section ResidualRestriction

variable {Ω : Opens V} (E : NavierStokesL4Embedding Ω)
  {σ₁ σ₂ : Measure V}
  (T₁ : StokesVelocity Ω →L[ℝ] StokesBoundaryValues σ₁)
  (T₂ : StokesVelocity Ω →L[ℝ] StokesBoundaryValues σ₂)
  (Q : Submodule ℝ (StokesPressure Ω))

set_option maxHeartbeats 2500000 in
-- The dual spaces depend on the kernels of traces with different measures.
/-- Restricting the test velocity space can only decrease the mixed dual
norm of the weak residual. Both pressure rows are taken on the same gauge. -/
theorem navierStokesGaugeResidual_norm_le_of_ker_le
    (hT : T₁.ker ≤ T₂.ker) (ν : ℝ) (ℓ : StokesVelocity Ω →L[ℝ] ℝ)
    (u : StokesVelocity Ω) (p : StokesPressure Ω) :
    ‖navierStokesGaugeResidual E T₁ Q ν ℓ u p‖ ≤
      ‖navierStokesGaugeResidual E T₂ Q ν ℓ u p‖ := by
  let a := navierStokesGaugeResidual E T₁ Q ν ℓ u p
  let b := navierStokesGaugeResidual E T₂ Q ν ℓ u p
  have h₁ : ‖a.1‖ ≤ ‖b.1‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
    let w : T₂.ker := ⟨v, hT v.property⟩
    change ‖b.1 w‖ ≤ ‖b.1‖ * ‖w‖
    exact b.1.le_opNorm w
  have h₂ : a.2 = b.2 := rfl
  change ‖a‖ ≤ ‖b‖
  rw [Prod.norm_def a]
  exact max_le (h₁.trans (norm_fst_le b)) (h₂ ▸ norm_snd_le b)

end ResidualRestriction

variable {Ω : Opens V} [IsFiniteMeasure (volume.restrict (Ω : Set V))]
variable {B : BoundaryData Ω} (T : B.TraceFamily) (E : NavierStokesL4Embedding Ω)

local notation "U" => StokesVelocity Ω
local notation "P" => StokesPressure Ω
local notation "Q" => stokesMeanZeroPressure Ω
local notation "T₀" => stokesBoundaryTrace Ω T univ

/-- The certified velocity-error radius from the small-data Newton
inverse and the quadratic weak residual estimate. -/
def enclosedNavierStokesSmallDataResidualRadius
    (ν α β : ℝ) (ℓ : U →L[ℝ] ℝ) : ℝ :=
  1 / (2 * (navierStokesSmallDataInverseBound Ω T₀ E ν α β ℓ *
    ‖navierStokesConvection Ω E‖ + 1))

set_option maxHeartbeats 3200000 in
-- Both sides use different physical triangulation and full-trace types.
omit [IsFiniteMeasure (volume.restrict (Ω : Set V))] in
private theorem rectangular_full_boundary {I : Type*} [Fintype I]
    (M : PoissonRectangleQ1Mesh Ω I) (R : PoissonRectangleSideRefinement M)
    (hreg : interior (closure (Ω : Set V)) = (Ω : Set V)) :
    frontier (Ω : Set V) ⊆ M.essentialSides (poissonRectangleDirichletSides M R) := by
  suffices frontier (Ω : Set V) = M.essentialSides (poissonRectangleDirichletSides M R) from
    this.le
  rw [poissonRectangleDirichletSides_essential_eq_triangular,
    M.triangulation.frontier_eq_iUnion_boundaryEdges_of_regularOpen hreg]
  rfl

set_option synthInstance.maxHeartbeats 300000 in
-- Infer the full-trace Sobolev and dual norm instances.
set_option maxHeartbeats 9000000 in
-- The model uses distinct Sobolev spaces on the domain, the cells, and the true sides.
/-- **Proposition 8.9**, corrected by physical residual oscillation, under
strict (8.17). A single mesh factor works for all shape-regular fitted
rectangular meshes. The local hypothesis is the certified Sobolev
velocity-error radius for the chosen full trace. -/
theorem proposition_8_9_smallData_with_oscillation
    (hzero : (T₀).ker ≤ stokesZeroBoundaryVelocity Ω)
    (hreg : interior (closure (Ω : Set V)) = (Ω : Set V))
    {ρ : ℝ} (hρ : 0 ≤ ρ) {ν α β : ℝ} (hν : 0 < ν) (hα : 0 < α)
    (hA : ∀ v : (T₀).ker, α * ‖v‖ ^ 2 ≤ stokesVelocityForm Ω v v)
    (hβ : 0 < β) (hB : stokesBStability Ω (T₀).ker Q β)
    (f : Fin 2 → P)
    (hsmall : optimalConvectionConstant Ω T₀ E *
      solenoidalForceNorm Ω T₀ (navierStokesLoad Ω f) < ν ^ 2)
    {u : U} {p : Q}
    (hu : IsWeakNavierStokesForLoad Ω E T₀ 0 ν (navierStokesLoad Ω f) u p) :
    let ℓ := navierStokesLoad Ω f
    let ε := enclosedNavierStokesSmallDataResidualRadius T E ν α β ℓ
    let C := navierStokesSmallDataInverseBound Ω T₀ E ν α β ℓ
    0 < ε ∧ ∃ K > 0, ∀ {I J : Type*} [Fintype I] [Fintype J]
      (M : PoissonRectangleQ1Mesh Ω I) (R : PoissonRectangleSideRefinement M)
      (A : StokesRectangleMacroelementPartition (J := J) M R)
      (_ha : ∀ i, (M.cells i).aspect ≤ ρ),
      let hI := M.triangulation.interiorEdgesSubset_of_regularOpen hreg
      let S := poissonRectangleDirichletSides M R
      let Xh := stokesRectangleQ1VelocityTestSpace M R hI
      let Qh := stokesRectanglePZeroMeanZero M
      ∀ (uh : Xh) (ph : Qh),
        IsIdeallyStabilizedNavierStokes Ω E Xh Qh A ν 0 ℓ uh ph →
        ‖u - (uh : U)‖ ≤ ε →
        ∃ (w : ∀ i, Fin 2 → H[2,(M.cells i).cell])
          (r : ∀ i, H[1,(M.cells i).cell]),
          (∀ i j, stokesVelocityOfH2 (M.cells i).cell (w i) j =
            poissonRectangleRestrictH1 M i ((uh : U) j)) ∧
          (∀ i, weakDeriv (r i) 0 = poissonRectangleCellResidual M (ph : P) i) ∧
          stokesVelocityGradientNorm (u - (uh : U)) + ‖(p : P) - (ph : P)‖ ≤ C * K *
            Real.sqrt (max (ν ^ 2) 1 *
              (navierStokesRectangleImplicitEstimator M R S hν f 0 w r) ^ 2 +
                navierStokesRectangularOscillationSq M R S ν f 0 w r) := by
  let ℓ := navierStokesLoad Ω f
  let ε := enclosedNavierStokesSmallDataResidualRadius T E ν α β ℓ
  let C := navierStokesSmallDataInverseBound Ω T₀ E ν α β ℓ
  obtain ⟨hε, hlocal⟩ := enclosedNavierStokesGaugeResidual_controls_error_of_strictSmallData
    T E hzero ℓ hν hα hA hβ hB hsmall hu
  obtain ⟨_, _, hC₀⟩ := enclosedNavierStokesWeakJacobian_inverse_le_of_strictSmallData_of_BStability
    Ω E T hzero ℓ hν hα hA hβ hB hsmall hu
  have hC : 0 ≤ C := (norm_nonneg _).trans hC₀
  obtain ⟨K₁, hK₁, hresidual⟩ := navierStokesRectangularGaugeResidual_le_estimator ρ hρ
  obtain ⟨K₂, hK₂, hcompare⟩ :=
    navierStokesRectangularExplicitEstimatorSq_le_implicit_oscillation ρ hρ
  refine ⟨hε, 4 * K₁ * Real.sqrt K₂, by positivity, ?_⟩
  intro I J _ _ M R A ha hI S Xh Qh uh ph hdisc hnear
  let tr := M.triangulation.traceFamily hI
  let TD := stokesBoundaryTrace Ω tr (M.essentialSides S)
  have hside (e : I × Fin 4) (he : e ∈ S) : poissonRectangleIsBoundarySide M R e := by
    simpa only [S, poissonRectangleDirichletSides, Finset.mem_filter, Finset.mem_univ, true_and]
      using he
  have hcover : frontier (Ω : Set V) ⊆ M.essentialSides S := rectangular_full_boundary M R hreg
  have hX : Xh ≤ (T₀).ker := (enclosedNavierStokes_concretePair_conforming M R hI hcover T).1
  have hQ : Qh ≤ Q := inf_le_right
  have hIncl : (T₀).ker ≤ TD.ker :=
    hzero.trans (stokesZeroBoundaryVelocity_le_ker_trace Ω tr (M.essentialSides S))
  let z : (T₀).ker × Q := (⟨u - (uh : U), (T₀).ker.sub_mem hu.1 (hX uh.property)⟩,
    ⟨(p : P) - (ph : P), (Q).sub_mem p.property (hQ ph.property)⟩)
  obtain ⟨c, hc⟩ := ph.property.1
  obtain ⟨w, r, hw, hr, _, _⟩ := exists_stokesRectangleQ1PZeroCellData M (uh : U)
    (fun j => (uh.property j).1) c
  have hw' (i : I) (j : Fin 2) : stokesVelocityOfH2 (M.cells i).cell (w i) j =
      poissonRectangleRestrictH1 M i ((uh : U) j) :=
    congrArg (fun v : StokesVelocity (M.cells i).cell => v j) (hw i).symm
  have hr' (i : I) : weakDeriv (r i) 0 = poissonRectangleCellResidual M (ph : P) i := by
    change weakDeriv (r i) 0 = stokesRectangleRestrictPressure M i (ph : P)
    rw [← hc]
    exact (hr i).symm
  let R₀ := navierStokesGaugeResidual E T₀ Q ν ℓ (uh : U) (ph : P)
  let RD := navierStokesGaugeResidual E TD Q ν ℓ (uh : U) (ph : P)
  have horth (v : TD.ker) (hv : ∀ j, (v : U) j ∈ M.q1TestSpace tr S) : RD.1 v = 0 := by
    have h := hdisc.1 ⟨v, hv⟩
    change ν * stokesVelocityForm Ω (0 + (uh : U)) v +
      navierStokesConvection Ω E (0 + (uh : U)) (0 + (uh : U)) v -
        stokesPressureForm Ω (ph : P) v = ℓ v at h
    simp only [zero_add] at h
    change ℓ v - navierStokesConvection Ω E (uh : U) (uh : U) v -
      ν * stokesVelocityForm Ω (uh : U) v + stokesPressureForm Ω (ph : P) v = 0
    linarith only [h]
  let N := navierStokesRectangularExplicitEstimatorSq M R S ν f 0 w r
  have hRD : ‖RD‖ ≤ K₁ * Real.sqrt N := by
    have h := hresidual M R S hI hside (poissonRectangleAveragingSideChain_fullDirichlet M R)
      ha E Q ν f 0 (uh : U) (ph : P) w r hw' hr'
    simp only [stokesWeakLoad_zero, add_zero] at h
    exact h (fun v hv => horth v hv)
  have hR₀ : ‖R₀‖ ≤ ‖RD‖ :=
    navierStokesGaugeResidual_norm_le_of_ker_le E T₀ TD Q hIncl ν ℓ _ _
  have hz : ‖z‖ ≤ 2 * C * ‖R₀‖ := by
    have h := hlocal z hnear
    change ‖z‖ ≤ 2 * C * ‖navierStokesGaugeResidual E T₀ Q ν ℓ
      (u - (u - (uh : U))) ((p : P) - ((p : P) - (ph : P)))‖ at h
    simpa only [sub_sub_cancel] using h
  have herr : stokesVelocityGradientNorm (u - (uh : U)) + ‖(p : P) - (ph : P)‖ ≤
      ‖z‖ + ‖z‖ :=
    add_le_add ((stokesVelocityGradientNorm_le (u - (uh : U))).trans (norm_fst_le z))
      (norm_snd_le z)
  let H := max (ν ^ 2) 1 * (navierStokesRectangleImplicitEstimator M R S hν f 0 w r) ^ 2 +
    navierStokesRectangularOscillationSq M R S ν f 0 w r
  have hcmp : N ≤ K₂ * H := hcompare M R S hside ha hν f 0 w r
  refine ⟨w, r, hw', hr', ?_⟩
  calc
    _ ≤ ‖z‖ + ‖z‖ := herr
    _ ≤ 2 * C * ‖R₀‖ + 2 * C * ‖R₀‖ := add_le_add hz hz
    _ = (4 * C) * ‖R₀‖ := by ring
    _ ≤ (4 * C) * (K₁ * Real.sqrt N) :=
      mul_le_mul_of_nonneg_left (hR₀.trans hRD) (by positivity)
    _ ≤ (4 * C) * (K₁ * Real.sqrt (K₂ * H)) := by gcongr
    _ = C * (4 * K₁ * Real.sqrt K₂) * Real.sqrt H := by rw [Real.sqrt_mul hK₂.le]; ring

end
end ElmanSilvesterWathen.Chapter08
