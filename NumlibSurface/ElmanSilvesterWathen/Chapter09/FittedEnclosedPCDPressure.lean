/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter04.FittedTaylorHoodUngauged
import NumlibSurface.ElmanSilvesterWathen.Chapter09.EnclosedPCDPressureBound
import NumlibSurface.ElmanSilvesterWathen.Chapter09.Section03

/-!
# Fitted rectangular pressure mass and Neumann stiffness for PCD

The continuous bilinear pressure hats belong to the assembled Sobolev
space and sum to one. The same physical corner map assembles the
pressure mass and the all-Neumann Laplacian of (9.18) in [elman2014finite].
-/

namespace ElmanSilvesterWathen.Chapter09

open Chapter01 Chapter03 Chapter04 Matrix MeasureTheory Set SobolevMultiIndex TopologicalSpace

noncomputable section

local notation "V" => FlowSpace 2
local notation "H[" D "]" => SobolevEuclidean 2 1 2 D

variable {D : Opens V} {I : Type*} [Fintype I] (M : PoissonRectangleQ1Mesh D I)

attribute [local instance] PoissonRectangleQ1Mesh.vertexFintype

set_option maxHeartbeats 1400000 in
-- The Sobolev and volume basis maps share the same fitted interpolation.
/-- The auxiliary Sobolev pressure hat and full Stokes pressure hat with
the same physical vertex have identical volume values. -/
theorem fittedPCD_pressure_basis_volume (i : M.Vertex) :
    poissonVolumeValue (poissonQ1MassBasis M i : H[D]) =
      (stokesFittedTaylorHoodFullPressureBasis M i : StokesPressure D) := by
  classical
  rw [poissonQ1MassBasis, stokesFittedTaylorHoodFullPressureBasis,
    Module.Basis.coe_ofEquivFun, Module.Basis.coe_ofEquivFun,
    LinearEquiv.symm_symm, LinearEquiv.symm_symm]
  rfl

variable [IsFiniteMeasure (volume.restrict (D : Set V))]

set_option maxHeartbeats 1700000 in
-- The coefficient-to-Sobolev map represents the same constant as the volume map.
/-- The physical fitted bilinear pressure basis sums to one in volume
measure. This makes the constant coefficient vector the pressure gauge
mode in the all-Neumann operator of §9.2.2 in [elman2014finite]. -/
theorem fittedPCD_pressure_partitionOfUnity :
    IsPoissonPartitionOfUnity (poissonQ1MassBasis M) := by
  classical
  let φ := poissonQ1MassBasis M
  let χ := stokesFittedTaylorHoodFullPressureBasis M
  have he (p : M.Vertex → ℝ) :
      poissonVolumeValue (φ.equivFun.symm p : H[D]) =
        (χ.equivFun.symm p : StokesPressure D) := by
    have hφ : (φ.equivFun.symm p : H[D]) = ∑ i, p i • (φ i : H[D]) := by
      simpa only [Submodule.coe_sum, Submodule.coe_smul] using
        congrArg Subtype.val (φ.equivFun_symm_apply p)
    have hχ : (χ.equivFun.symm p : StokesPressure D) = ∑ i, p i • (χ i : StokesPressure D) := by
      simpa only [Submodule.coe_sum, Submodule.coe_smul] using
        congrArg Subtype.val (χ.equivFun_symm_apply p)
    rw [hφ, hχ, map_sum]
    simp only [map_smul, fittedPCD_pressure_basis_volume M, φ, χ]
  have hs : (φ.equivFun.symm 1 : H[D]) = ∑ i, (φ i : H[D]) := by
    simpa only [Submodule.coe_sum, Submodule.coe_smul, Pi.one_apply, one_smul] using
      congrArg Subtype.val (φ.equivFun_symm_apply 1)
  change fn (∑ i, (φ i : H[D])) =ᵐ[volume.restrict (D : Set V)] fun _ => (1 : ℝ)
  rw [← hs]
  change ((poissonVolumeValue (φ.equivFun.symm 1 : H[D])) : V → ℝ)
    =ᵐ[volume.restrict (D : Set V)] fun _ => (1 : ℝ)
  rw [he, show (χ.equivFun.symm 1 : StokesPressure D) = stokesConstantPressure D from
    stokesFittedTaylorHoodFullPressureBasis_one M]
  exact (memLp_const (μ := volume.restrict (D : Set V)) (p := 2) (1 : ℝ)).coeFn_toLp

omit [IsFiniteMeasure (volume.restrict (D : Set V))] in
/-- The auxiliary PCD mass and the mass of the full fitted Taylor–Hood
system have identical physical pressure entries. -/
theorem fittedPCD_pressure_mass_eq_stokes :
    pcdPressureMass D (poissonQ1MassBasis M) =
      (stokesFittedTaylorHoodFullMatrices M).pressureMass := by
  rw [pcdPressureMass_eq_poissonMassMatrix]
  ext i j
  change inner ℝ (poissonVolumeValue (poissonQ1MassBasis M j : H[D]))
      (poissonVolumeValue (poissonQ1MassBasis M i : H[D])) =
    inner ℝ (stokesFittedTaylorHoodFullPressureBasis M i : StokesPressure D)
      (stokesFittedTaylorHoodFullPressureBasis M j : StokesPressure D)
  rw [fittedPCD_pressure_basis_volume, fittedPCD_pressure_basis_volume, real_inner_comm]

omit [IsFiniteMeasure (volume.restrict (D : Set V))] in
open Classical in
/-- Both auxiliary pressure matrices use the same corner incidence. In
particular, all pressure vertices remain in the fitted enclosed stiffness. -/
theorem fittedPCD_pressure_mass_laplacian_assembly :
    let φ := poissonQ1MassBasis M
    pcdPressureMass D φ =
        ∑ e, connectivity (poissonQ1MassNode M e) * rectangleQ1Mass (M.cells e) *
          (connectivity (poissonQ1MassNode M e))ᵀ ∧
      pressureLaplacianMatrix D (fun i => (φ i : H[D])) =
        ∑ e, connectivity (poissonQ1MassNode M e) * rectangleQ1Stiffness (M.cells e) *
          (connectivity (poissonQ1MassNode M e))ᵀ := by
  intro φ
  exact ⟨(pcdPressureMass_eq_poissonMassMatrix D φ).trans (poissonQ1Mass_assembly M),
    poissonQ1Stiffness_assembly M⟩

/-- The assembled all-Neumann pressure Laplacian has the physical constant
kernel on a connected fitted enclosure. -/
theorem fittedPCD_pressure_laplacian_kernel
    (hD : IsPreconnected (D : Set V)) :
    LinearMap.ker (pressureLaplacianMatrix D
      (fun i => (poissonQ1MassBasis M i : H[D]))).mulVecLin =
      ℝ ∙ (1 : M.Vertex → ℝ) :=
  enclosedPCD_laplacian_kernel (poissonQ1MassBasis M) hD (fittedPCD_pressure_partitionOfUnity M)

/-- With conservative tangential pressure transport, both fitted auxiliary
operators induce isomorphisms on the coefficient gauge orthogonal to the
constant-one vector. The Laplacian and Oseen actions use the same nodal basis. -/
theorem fittedPCD_pressure_gauged_isomorphisms
    (hD : IsPreconnected (D : Set V))
    {B : BoundaryData D} (T : B.TraceFamily) (hd : SobolevEuclidean.HasSmoothDensity 2 2 D)
    (W : EnclosedPCDWind B) {ν : ℝ} (hν : 0 < ν) :
    let ψ := fun i => (poissonQ1MassBasis M i : H[D])
    let G := enclosedPressureGauge (1 : M.Vertex → ℝ)
    ∃ A F : G ≃ₗ[ℝ] G, ∀ p : G,
      (A p : M.Vertex → ℝ) = pressureLaplacianMatrix D ψ *ᵥ (p : M.Vertex → ℝ) ∧
      (F p : M.Vertex → ℝ) =
        pressureConvectionDiffusionMatrix D ν W.toLp ψ *ᵥ (p : M.Vertex → ℝ) := by
  intro ψ G
  let φ := poissonQ1MassBasis M
  have hφ := fittedPCD_pressure_partitionOfUnity M
  exact ⟨enclosedPCDLaplacianEquiv φ hD hφ, enclosedPCDOseenEquiv φ hD hφ T hd W hν,
    fun _ => ⟨rfl, rfl⟩⟩

/-- The fitted bilinear Sobolev pressures with zero physical volume mean. -/
def fittedPCDMeanZeroSobolevPressure : Submodule ℝ H[D] :=
  M.q1Space ⊓ (stokesMeanZeroPressure D).comap
    (poissonVolumeValue : H[D] →L[ℝ] poissonL2 D).toLinearMap

/-- Taking volume values identifies the auxiliary Sobolev pressure gauge with the
physical pressure gauge of the Galerkin system. -/
def fittedPCDMeanZeroPressureVolumeEquiv :
    fittedPCDMeanZeroSobolevPressure M ≃ₗ[ℝ] stokesRectangleQ1MeanZero M := by
  let P := fittedPCDMeanZeroSobolevPressure M
  let Q := stokesRectangleQ1MeanZero M
  let L : P →ₗ[ℝ] Q := ((poissonVolumeValue : H[D] →L[ℝ] poissonL2 D).toLinearMap.comp
    P.subtype).codRestrict Q (fun u => ⟨⟨u.val, u.property.1, rfl⟩, u.property.2⟩)
  refine LinearEquiv.ofBijective L ⟨?_, ?_⟩
  · intro u v h
    apply Subtype.ext
    exact fnL_injective (congrArg Subtype.val h)
  · intro q
    obtain ⟨u, hu, hq⟩ := q.property.1
    have hq₀ : poissonVolumeValue u ∈ stokesMeanZeroPressure D :=
      (show poissonVolumeValue u = q.val from hq).symm ▸ q.property.2
    exact ⟨⟨u, hu, hq₀⟩, Subtype.ext hq⟩

omit [Fintype I] in
/-- The pressure coordinate equivalence preserves each volume function exactly. -/
@[simp]
theorem fittedPCDMeanZeroPressureVolumeEquiv_apply (u : fittedPCDMeanZeroSobolevPressure M) :
    (fittedPCDMeanZeroPressureVolumeEquiv M u : StokesPressure D) =
      poissonVolumeValue (u : H[D]) := rfl

omit [Fintype I] in
/-- The whole rectangular enclosure supplies a pressure Poincaré constant
for every fitted gauged bilinear space, with the enclosure's longest side as scale. -/
theorem fittedPCD_rectangle_pressure_poincare :
    ∃ C > 0, ∀ (R : PoissonRectangle) [IsFiniteMeasure (volume.restrict (R.cell : Set V))]
      (M : PoissonRectangleQ1Mesh R.cell I) (p : fittedPCDMeanZeroSobolevPressure M),
        ‖poissonVolumeValue (p : H[R.cell])‖ ≤ C * R.size * gradNorm (p : H[R.cell]) := by
  obtain ⟨C, hC, h⟩ := poissonRectangle_poincare_mean_zero
  refine ⟨C, hC, fun R _ M p => ?_⟩
  have hm : poissonVolumeValue (p : H[R.cell]) ∈ stokesMeanZeroPressure R.cell := p.property.2
  exact h R p ((mem_stokesMeanZeroPressure _ _).mp hm)

end

end ElmanSilvesterWathen.Chapter09
