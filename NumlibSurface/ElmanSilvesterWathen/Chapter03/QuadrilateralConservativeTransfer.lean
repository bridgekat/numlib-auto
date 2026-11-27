/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.QuadrilateralSquareMacroTiling

/-! # Conservative transfer on homogeneous Sobolev velocities -/

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 Filter MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped InnerProductSpace RealInnerProductSpace Topology

noncomputable section

local notation "V" => FlowSpace 2
local notation "H[" D "]" => SobolevEuclidean 2 1 2 D
local notation "H₀[" D "]" => SobolevEuclideanZero 2 1 2 D
local notation "m[" D "]" => (volume.restrict (D : Set V))

private theorem exists_momentLift_of_dense {U X : Type*}
    [NormedAddCommGroup U] [NormedAddCommGroup X] [ProperSpace X]
    {ι : Type*} {D : Set U} (hD : Dense D)
    (ℓ : ι → U → ℝ) (r : ι → X → ℝ)
    (hℓ : ∀ i, Continuous (ℓ i)) (hr : ∀ i, Continuous (r i))
    {K : ℝ} (hK : 0 ≤ K)
    (hlift : ∀ u ∈ D, ∃ v : X, ‖v‖ ≤ K * ‖u‖ ∧ ∀ i, r i v = ℓ i u)
    (u : U) : ∃ v : X, ‖v‖ ≤ K * ‖u‖ ∧ ∀ i, r i v = ℓ i u := by
  obtain ⟨f, hmem, hf⟩ := mem_closure_iff_seq_limit.mp (hD u)
  choose g hg hmoment using fun n => hlift (f n) (hmem n)
  have hnear : ∀ᶠ n in atTop, ‖f n‖ < ‖u‖ + 1 :=
    hf.norm.eventually_lt_const (by linarith)
  have hball : ∃ᶠ n in atTop, g n ∈ Metric.closedBall 0 (K * (‖u‖ + 1)) := by
    apply hnear.frequently.mono
    intro n hn
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (hg n).trans (mul_le_mul_of_nonneg_left hn.le hK)
  obtain ⟨v, _, φ, hφ, hv⟩ :=
    (isCompact_closedBall (0 : X) (K * (‖u‖ + 1))).tendsto_subseq' hball
  have hfu := hf.comp hφ.tendsto_atTop
  refine ⟨v, le_of_tendsto_of_tendsto' hv.norm ((tendsto_const_nhds).mul hfu.norm)
    (fun n => hg (φ n)), fun i => ?_⟩
  have hl := (hℓ i).continuousAt.tendsto.comp hfu
  have hq := (hr i).continuousAt.tendsto.comp hv
  exact tendsto_nhds_unique (hq.congr fun n => hmoment (φ n) i) hl

variable {Ω : Opens V}

/-- The actual homogeneous mapped Q₂ test space on a finite fitted mesh
is finite-dimensional by its scalar free nodal bases. -/
theorem finiteDimensional_stokesQuadrilateralQ2VelocitySpace
    {I : Type*} [Finite I] (M : PoissonConvexQuadrilateralMesh Ω I) :
    FiniteDimensional ℝ (stokesQuadrilateralQ2VelocitySpace M) := by
  let S := M.q2Assembly.space (by decide)
  let C := S.map (H₀[Ω]).subtype
  let T := stokesQuadrilateralQ2VelocitySpace M
  let _ : FiniteDimensional ℝ S := (M.q2Assembly.basis (by decide)).finiteDimensional_of_finite
  let _ : FiniteDimensional ℝ C := by dsimp only [C]; infer_instance
  let L : T →ₗ[ℝ] Fin 2 → C := LinearMap.pi fun a =>
    ((((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => H[Ω]) a).toLinearMap).comp T.subtype).codRestrict
      C (fun v => v.property a))
  apply FiniteDimensional.of_injective L
  intro u v he
  apply Subtype.ext
  apply PiLp.ext
  intro a
  exact congrArg (fun g : Fin 2 → C => (g a : H[Ω])) he

/-- The integral of weak divergence on a physical open subset is a
continuous functional on the ambient Sobolev velocity space. -/
def stokesIntegratedDivergenceL [IsFiniteMeasure m[Ω]] (U : Opens V) :
    StokesVelocity Ω →L[ℝ] ℝ :=
  stokesPressureForm Ω (indicatorConstLp 2 U.isOpen.measurableSet (measure_lt_top m[Ω] _).ne 1)

/-- The functional gives the physical volume integral whenever the open
subset is contained in the velocity domain. -/
theorem stokesIntegratedDivergenceL_apply [IsFiniteMeasure m[Ω]]
    {U : Opens V} (hU : U ≤ Ω) (v : StokesVelocity Ω) :
    stokesIntegratedDivergenceL U v = ∫ x in (U : Set V), stokesDivergence Ω v x := by
  let p : StokesPressure Ω :=
    indicatorConstLp 2 U.isOpen.measurableSet (measure_lt_top m[Ω] _).ne 1
  have hp : (p : V → ℝ) =ᵐ[m[Ω]] (U : Set V).indicator (fun _ => 1) :=
    indicatorConstLp_coeFn
  change ⟪p, stokesDivergence Ω v⟫_ℝ = _
  rw [L2.inner_eq_integral_mul]
  calc
    _ = ∫ x, (U : Set V).indicator (fun x => stokesDivergence Ω v x) x ∂m[Ω] := by
      apply integral_congr_ae
      filter_upwards [hp] with x hx
      rw [hx]
      by_cases hm : x ∈ (U : Set V) <;> simp [hm]
    _ = _ := by
      rw [integral_indicator U.isOpen.measurableSet, Measure.restrict_restrict_of_subset hU]

/-- A bounded conservative test on the dense smooth homogeneous velocities
extends to every homogeneous Sobolev velocity with the same norm constant.
All moments are preserved simultaneously on the prescribed physical subsets. -/
theorem stokesQuadrilateral_conservativeTransfer_of_smooth [IsFiniteMeasure m[Ω]]
    {I : Type*} [Finite I] (M : PoissonConvexQuadrilateralMesh Ω I)
    {A : Type*} (D : A → Opens V) (hD : ∀ a, D a ≤ Ω) {K : ℝ} (hK : 0 ≤ K)
    (hsmooth : ∀ u : stokesZeroBoundaryVelocity Ω, u ∈ stokesSmoothZeroBoundaryVelocities Ω →
      ∃ v : stokesQuadrilateralQ2VelocitySpace M, ‖v‖ ≤ K * ‖u‖ ∧
        ∀ a, (∫ x in (D a : Set V), stokesDivergence Ω v x) =
          ∫ x in (D a : Set V), stokesDivergence Ω u x) :
    ∃ T : stokesZeroBoundaryVelocity Ω → stokesQuadrilateralQ2VelocitySpace M,
      (∀ u, ‖T u‖ ≤ K * ‖u‖) ∧
      ∀ u a, (∫ x in (D a : Set V), stokesDivergence Ω (T u) x) =
        ∫ x in (D a : Set V), stokesDivergence Ω u x := by
  let X := stokesQuadrilateralQ2VelocitySpace M
  let _ : FiniteDimensional ℝ X := finiteDimensional_stokesQuadrilateralQ2VelocitySpace M
  let L (a : A) : stokesZeroBoundaryVelocity Ω →L[ℝ] ℝ :=
    (stokesIntegratedDivergenceL (D a)).comp (stokesZeroBoundaryVelocity Ω).subtypeL
  let R (a : A) : X →L[ℝ] ℝ :=
    (stokesIntegratedDivergenceL (D a)).comp X.subtypeL
  have happly (a : A) (v : X) (u : stokesZeroBoundaryVelocity Ω) :
      R a v = L a u ↔
        (∫ x in (D a : Set V), stokesDivergence Ω v x) =
          ∫ x in (D a : Set V), stokesDivergence Ω u x := by
    change stokesIntegratedDivergenceL (D a) (v : StokesVelocity Ω) =
      stokesIntegratedDivergenceL (D a) (u : StokesVelocity Ω) ↔ _
    rw [stokesIntegratedDivergenceL_apply (hD a), stokesIntegratedDivergenceL_apply (hD a)]
  have hl := exists_momentLift_of_dense (dense_stokesSmoothZeroBoundaryVelocities Ω)
    (fun a => L a) (fun a => R a) (fun a => (L a).continuous) (fun a => (R a).continuous) hK
    (fun u hu => by
      obtain ⟨v, hv, hm⟩ := hsmooth u hu
      exact ⟨v, hv, fun a => (happly a v u).mpr (hm a)⟩)
  choose T hb hm using hl
  exact ⟨T, hb, fun u a => (happly a (T u) u).mp (hm u a)⟩

/-- On any fitted face-to-face rectangular mesh the conservative lift
to homogeneous mapped Q₂ preserves all fine-cell divergence integrals
for every homogeneous Sobolev velocity. -/
theorem stokesFittedQuadrilateral_conservativeTransfer [IsFiniteMeasure m[Ω]]
    {I : Type*} [Finite I] [Nonempty I]
    (R : PoissonRectangleQ1Mesh Ω I) (M : PoissonConvexQuadrilateralMesh Ω I)
    (S : PoissonRectangleSideRefinement R)
    (hreg : interior (closure (Ω : Set V)) = (Ω : Set V))
    (hvertex : ∀ i, M.vertex i = (R.cells i).vertex)
    {ρ α : ℝ} (hρ : 0 ≤ ρ) (hα : 0 < α) (ha : ∀ i, (R.cells i).aspect ≤ ρ)
    (hcoer : ∀ v ∈ stokesZeroBoundaryVelocity Ω, α * ‖v‖ ^ 2 ≤ stokesVelocityForm Ω v v) :
    ∃ T : stokesZeroBoundaryVelocity Ω → stokesQuadrilateralQ2VelocitySpace M,
      (∀ u, ‖T u‖ ≤ (496 * ρ / Real.sqrt α) * ‖u‖) ∧
      ∀ u i, (∫ x in (M.partition.cell i : Set V), stokesDivergence Ω (T u) x) =
        ∫ x in (M.partition.cell i : Set V), stokesDivergence Ω u x :=
  stokesQuadrilateral_conservativeTransfer_of_smooth M M.partition.cell M.partition.cell_le
    (by positivity) (stokesFittedQuadrilateral_smoothConservativeTransfer R M S hreg hvertex
      hρ hα ha hcoer)

open Chapter02

local notation "D" => poissonUniformSquareDomain 3 1

/-- The concrete four-macrotile square tiling admits a bounded mapped Q₂
transfer on all homogeneous Sobolev velocities with exact macrotile
integrated weak divergence. -/
theorem stokesQuadrilateralSquareTiling_conservativeTransfer :
    ∃ K > 0, ∃ T : stokesZeroBoundaryVelocity D →
        stokesQuadrilateralQ2VelocitySpace stokesQuadrilateralSquareFineMesh,
      (∀ u, ‖T u‖ ≤ K * ‖u‖) ∧
      ∀ u a, (∫ x in (stokesQuadrilateralSquareTiling.cell a : Set V), stokesDivergence D (T u) x) =
        ∫ x in (stokesQuadrilateralSquareTiling.cell a : Set V), stokesDivergence D u x := by
  have hb : Bornology.IsBounded (D : Set V) :=
    Metric.isBounded_closedBall.subset (EuclideanSpace.rect_subset_closedBall _ _ _ _)
  let _ : IsFiniteMeasure m[D] := ⟨by rw [Measure.restrict_apply_univ]; exact hb.measure_lt_top⟩
  obtain ⟨K, hK, hs⟩ := stokesQuadrilateralSquareTiling_smoothConservativeTransfer
  exact ⟨K, hK, stokesQuadrilateral_conservativeTransfer_of_smooth
    stokesQuadrilateralSquareFineMesh stokesQuadrilateralSquareTiling.cell
    stokesQuadrilateralSquareTiling.cell_le hK.le hs⟩

end
end ElmanSilvesterWathen.Chapter03
