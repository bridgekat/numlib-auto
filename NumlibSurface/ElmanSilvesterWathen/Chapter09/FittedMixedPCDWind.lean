/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter09.FittedMixedPCD

/-!
# The physical Robin matrix for smooth winds on a fixed rectangle
-/

namespace ElmanSilvesterWathen.Chapter09

open Chapter01 Chapter03 EuclideanSpace Matrix MeasureTheory Module Set SobolevMultiIndex
  TopologicalSpace
open scoped ENNReal InnerProductSpace ContDiff

noncomputable section

local notation "V" => FlowSpace 2
local notation "H[" R "]" => SobolevEuclidean 2 1 2 (PoissonRectangle.cell R)
local notation "B[" R "]" => stokesRectangleEnclosureBoundaryData R
local notation "T[" R "]" => stokesRectangleEnclosureTraceFamily R
local notation "μ[" R "]" => volume.restrict (PoissonRectangle.cell R : Set V)

private theorem rectangle_smoothDensity (R : PoissonRectangle) :
    SobolevEuclidean.HasSmoothDensity 2 2 R.cell :=
  (R.isSobolevExtensionDomainAll.isSobolevExtensionDomain 2).hasSmoothDensity ENNReal.ofNat_ne_top

variable {R : PoissonRectangle} {I : Type*} [Fintype I]
  {M : PoissonRectangleQ1Mesh R.cell I} {Γ : Set V} (hfit : FittedPCDOutlet M Γ)

attribute [local instance] PoissonRectangleQ1Mesh.vertexFintype

local instance fittedMixedPCDWindFreeDecidable :
    DecidablePred (fun i : M.Vertex => i.val ∉ closure Γ) :=
  Classical.decPred _

local instance fittedMixedPCDWindVertexDecidableEq : DecidableEq M.Vertex :=
  Classical.decEq _

local notation "J" => fittedMixedPCDFreeVertex M Γ
local notation "φ" => (fittedMixedPCDPressureBasis M Γ hfit)

/-- In advective coordinates the exact conservative matrix retains the
volume divergence term and subtracts the physical normal-wind trace
pairing on the boundary complementary to the outlet. -/
theorem fittedMixedPCDOseen_advective {W : V → V}
    (hW₀ : ContinuousOn W (closure (R.cell : Set V)))
    (hW : ContDiffOnClosure ℝ 1 W (R.cell : Set V))
    (ν : ℝ) (p q : J → ℝ) :
    let w := Chapter06.closureWindLp (B[R]) hW₀
    let u := ((φ).equivFun.symm p : H[R])
    let v := ((φ).equivFun.symm q : H[R])
    q ⬝ᵥ (fittedMixedPCDOseen hfit ν w *ᵥ p) =
      Chapter06.convectionDiffusionForm R.cell ν w u v +
        (∫ x, div W x * fn u x * fn v x ∂μ[R]) -
        ∫ x in frontier (R.cell : Set V) \ Γ,
          ⟪W x, (B[R]).ν x⟫_ℝ * (T[R]).traceL 2 ENNReal.ofNat_ne_top u x *
            (T[R]).traceL 2 ENNReal.ofNat_ne_top v x ∂(B[R]).σ := by
  dsimp only
  rw [fittedMixedPCDOseen_bilinear]
  exact pcdPressureConservativeForm_eq_advective T[R] hfit.measurable (rectangle_smoothDensity R)
    hW₀ hW ν _ _ ((φ).equivFun.symm q).property.2

set_option maxHeartbeats 3800000 in
-- The physical Green identity controls the conservative transport contribution.
/-- For smooth solenoidal winds with nonpositive outward normal speed on
the complement of the outlet, the conservative Robin energy is
nonnegative in addition to diffusion. Positive viscosity suffices. -/
theorem fittedMixedPCDOseen_isUnit_of_solenoidal_complement_inflow
    {W : V → V} (hW₀ : ContinuousOn W (closure (R.cell : Set V)))
    (hW : ContDiffOnClosure ℝ 1 W (R.cell : Set V))
    (hdiv : div W =ᵐ[μ[R]] 0)
    (hn : ∀ᵐ x ∂(B[R]).σ.restrict (frontier (R.cell : Set V) \ Γ), ⟪W x, (B[R]).ν x⟫_ℝ ≤ 0)
    {ν : ℝ} (hν : 0 < ν) :
    IsUnit (fittedMixedPCDOseen hfit ν (Chapter06.closureWindLp (B[R]) hW₀)) := by
  obtain ⟨C, _, hC⟩ := exists_fittedMixedPCD_pressure_poincare R hfit.measure_ne_zero
  apply Matrix.isUnit_of_forall_dotProduct_mulVec_pos
  intro p hp
  let u₀ := (φ).equivFun.symm p
  let u : H[R] := u₀
  let w := Chapter06.closureWindLp (B[R]) hW₀
  let t := (T[R]).traceL 2 ENNReal.ofNat_ne_top u
  have hu : u ∈ pcdPressureTestSpace T[R] Γ := u₀.property.2
  have hflux := Chapter06.convectionForm_symm T[R] (rectangle_smoothDensity R)
    hW₀ hW hdiv hfit.measurable u u hu
  have hnonpos : (∫ x in frontier (R.cell : Set V) \ Γ,
      t x * t x * ⟪W x, (B[R]).ν x⟫_ℝ ∂(B[R]).σ) ≤ 0 := by
    apply integral_nonpos_of_ae
    filter_upwards [hn] with x hx
    exact mul_nonpos_of_nonneg_of_nonpos (mul_self_nonneg _) hx
  have htransport : Chapter06.convectionForm R.cell w u u ≤ 0 := by
    have h := hflux.trans_le hnonpos
    change Chapter06.convectionForm R.cell w u u + Chapter06.convectionForm R.cell w u u ≤ 0 at h
    linarith only [h]
  have hu₀ : u₀ ≠ 0 := fun h => hp ((φ).equivFun.symm.injective (h.trans (map_zero _).symm))
  have hnorm : 0 < ‖u‖ := norm_pos_iff.mpr fun h => hu₀ (Subtype.ext h)
  have hg : 0 < gradNorm u := by
    by_contra! h
    have ht := hC u hu
    rw [le_antisymm h (gradNorm_nonneg _), mul_zero] at ht
    exact (not_lt_of_ge ht) hnorm
  rw [fittedMixedPCDOseen_bilinear, pcdPressureConservativeForm_apply]
  change 0 < ν * Elliptic.dirichletForm R.cell u u - Chapter06.convectionForm R.cell w u u
  rw [Elliptic.dirichletForm_self_eq_gradNorm_sq]
  apply (mul_pos hν (sq_pos_of_pos hg)).trans_le
  linarith only [htransport]

end
end ElmanSilvesterWathen.Chapter09
