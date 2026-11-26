/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.PoiseuilleOutletSchur
import NumlibSurface.ElmanSilvesterWathen.Chapter09.FittedMixedPCDCompletion

/-!
# Full-pressure mixed Taylor–Hood Schur bounds on fixed rectangular outlets
-/

namespace ElmanSilvesterWathen.Chapter09

open Chapter01 Chapter03 Chapter04 EuclideanSpace Matrix MeasureTheory Module Set
  SobolevMultiIndex TopologicalSpace

noncomputable section

local notation "V" => FlowSpace 2
local notation "B[" R "]" => stokesRectangleEnclosureBoundaryData R
local notation "T[" R "]" => stokesRectangleEnclosureTraceFamily R
local notation "G₂" => PoissonRectangleNodalGrid.evenlySpaced (k := 2) (by decide)

local instance fittedOutletTaylorHoodMeasureFinite (R : PoissonRectangle) :
    IsFiniteMeasure (volume.restrict (R.cell : Set V)) :=
  (B[R]).isFiniteMeasure_volume_restrict

attribute [local instance] PoissonRectangleQ1Mesh.vertexFintype

private theorem mixedTaylorHoodVelocity_finite {D : Opens V} {I : Type*} [Finite I]
    (M : PoissonRectangleQ1Mesh D I) {B : BoundaryData D} (T : B.TraceFamily) (Γ : Set V) :
    FiniteDimensional ℝ (stokesRectangleQ2MixedTestSpace M T Γ) := by
  let X := stokesRectangleQ2MixedTestSpace M T Γ
  let H := SobolevEuclidean 2 1 2 D
  let : Fintype (M.TensorNode G₂) := M.tensorNodeFintype G₂
  let : FiniteDimensional ℝ (M.tensorSpace G₂) := (M.tensorNodalInterpolation G₂).finiteDimensional
  let L : X →ₗ[ℝ] Fin 2 → M.tensorSpace G₂ := LinearMap.pi fun a =>
    (((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => H) a).toLinearMap).comp X.subtype).codRestrict
      (M.tensorSpace G₂) (fun v => v.property.1 a)
  apply FiniteDimensional.of_injective L
  intro v w he
  apply Subtype.ext
  apply PiLp.ext
  intro a
  exact congrArg (fun f : Fin 2 → M.tensorSpace G₂ => (f a : H)) he

variable {R : PoissonRectangle} {I : Type*} (M : PoissonRectangleQ1Mesh R.cell I)
  (Γ : Set V)

local notation "X" => stokesRectangleQ2MixedTestSpace M T[R] Γ
local notation "n" => Fin (finrank ℝ X)

/-- A finite basis of the actual fitted physical Q₂ velocity test space
with the specified homogeneous essential trace. -/
def fittedOutletTaylorHoodVelocityBasis [Finite I] : Basis n ℝ X := by
  let : FiniteDimensional ℝ X := mixedTaylorHoodVelocity_finite M T[R] Γ
  exact Module.finBasis ℝ X

/-- The physical mixed Taylor–Hood velocity stiffness, signed divergence,
full pressure mass and zero stabilization. -/
def fittedOutletTaylorHoodMatrices [Fintype I] : StokesMatrixForms n M.Vertex :=
  stokesMatrixForms R.cell (fittedOutletTaylorHoodVelocityBasis M Γ)
    (stokesFittedTaylorHoodFullPressureBasis M) 0

/-- Changing to the actual mixed velocity tests preserves exactly the
full physical Taylor–Hood pressure mass used in the completed PCD factor. -/
theorem fittedOutletTaylorHood_pressureMass [Fintype I] :
    (fittedOutletTaylorHoodMatrices M Γ).pressureMass =
      (stokesFittedTaylorHoodFullMatrices M).pressureMass := rfl

set_option maxHeartbeats 4900000 in
-- Transport both discrete coefficients to their physical weak pairings.
/-- The assembled fitted mixed Taylor–Hood Stokes Schur eigenvalues have
a mesh-uniform positive mass-relative lower bound and upper bound two.
The fixed outlet is allowed to occupy the whole open side. -/
theorem fittedOutletTaylorHood_uniformSchur
    (R : PoissonRectangle) (k : Fin 2) (upper : Bool) {a b ρ : ℝ}
    (ha : R.coordLower (k + 1) ≤ a) (hab : a < b) (hb : b ≤ R.coordUpper (k + 1))
    (hρ : 1 ≤ ρ) :
    let Γ₀ := (stokesRectangleOutletSubinterval R k upper a b)ᶜ
    ∃ ε > 0, ∃ β > 0, ∀ {I : Type*} [Fintype I] [Nontrivial I]
      (M : PoissonRectangleQ1Mesh R.cell I) (_S : PoissonRectangleSideRefinement M),
      (∀ i, (M.cells i).aspect ≤ ρ) → stokesRectangleEssentialBoundaryFitted M Γ₀ →
      M.meshSize ≤ ε →
      let K := fittedOutletTaylorHoodMatrices M Γ₀
      let Aₚ := Chapter03.stokesPressureSchur K.velocity K.divergence
      K.velocity.PosDef ∧ K.pressureMass.PosDef ∧ Aₚ.PosDef ∧
        ∀ p : M.Vertex → ℝ, β ^ 2 * (p ⬝ᵥ (K.pressureMass *ᵥ p)) ≤ p ⬝ᵥ (Aₚ *ᵥ p) ∧
          p ⬝ᵥ (Aₚ *ᵥ p) ≤ 2 * (p ⬝ᵥ (K.pressureMass *ᵥ p)) := by
  intro Γ₀
  obtain ⟨ε, hε, β, hβ, hInf⟩ := stokesRectangleOutletSubintervalQ2Q1_uniform_infSup
    R k upper ha hab hb hρ
  have hσ : 0 < (B[R]).σ Γ₀ :=
    (stokesRectangleOutlet_compl_measure_pos R k upper).trans_le
      (measure_mono (compl_subset_compl.mpr inter_subset_left))
  obtain ⟨α, hα, hcoer⟩ := stokesRectangleEnclosure_mixedVelocity_coercive R hσ.ne'
  refine ⟨ε, hε, β, hβ, ?_⟩
  intro I _ _ M S hshape hfit hm
  have h := stokesMatrixForms_schur_bounds_of_dual_infSup R.cell
    (fittedOutletTaylorHoodVelocityBasis M Γ₀) (stokesFittedTaylorHoodFullPressureBasis M)
    hα hβ (fun u => hcoer ⟨u, u.property.2⟩) (hInf M S hshape hfit hm)
  simpa only [fittedOutletTaylorHoodMatrices, Chapter04.stokesPressureSchur, zero_add,
    add_zero, Chapter03.stokesPressureSchur] using h

end
end ElmanSilvesterWathen.Chapter09
