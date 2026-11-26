/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.BrickDiscontinuousAffineTensorInfSup
import NumlibSurface.ElmanSilvesterWathen.Chapter04.PhysicalStokesSchurControls

/-! # The physical enclosed brick Q₂–P₋₁ pressure pencil and hydrostatic kernel -/

namespace ElmanSilvesterWathen.Chapter04

open Chapter01 Chapter03 EuclideanSpace Matrix MeasureTheory Module Set SobolevMultiIndex
  TopologicalSpace
open scoped Matrix

noncomputable section

local notation "V" => FlowSpace 3

open scoped Classical in
/-- The physical discontinuous affine brick space contains constant pressure. -/
theorem stokesConstantPressure_mem_brickPMinusOne {Ω : Opens V}
    {I : Type*} (M : PoissonBrickMesh Ω I)
    [IsFiniteMeasure (volume.restrict (Ω : Set V))] :
    stokesConstantPressure Ω ∈ stokesBrickPMinusOne M := by
  rw [mem_stokesBrickPMinusOne_iff]
  intro i
  refine ⟨Pi.single none 1, ?_⟩
  have hle : volume.restrict (M.partition.cell i : Set V) ≤ volume.restrict (Ω : Set V) :=
    Measure.restrict_mono (M.partition.cell_le i) le_rfl
  have hc : (stokesConstantPressure Ω : V → ℝ) =ᵐ[volume.restrict (Ω : Set V)] fun _ => 1 :=
    (memLp_const (1 : ℝ)).coeFn_toLp
  filter_upwards [ae_mono hle hc] with x hx
  rw [hx]
  simp [stokesBrickAffinePressure, Pi.single_apply]

variable {lo hi : Fin 3 → ℝ}
local notation "D" => axisBox lo hi

local instance brickBoxFiniteVolume : IsFiniteMeasure (volume.restrict (D : Set V)) :=
  isFiniteMeasure_restrict.2 (axisBox_isBounded lo hi).measure_lt_top.ne

private theorem brickBox_const_ne_zero (hbox : ∀ k, lo k < hi k) :
    stokesConstantPressure D ≠ 0 := by
  have hmid : WithLp.toLp 2 (fun k => (lo k + hi k) / 2) ∈ (D : Set V) := by
    apply mem_axisBox.2
    intro k
    change lo k < (lo k + hi k) / 2 ∧ (lo k + hi k) / 2 < hi k
    constructor <;> linarith only [hbox k]
  have hpos : 0 < volume (D : Set V) :=
    IsOpen.measure_pos volume (axisBox lo hi).isOpen ⟨_, hmid⟩
  have hpos' : 0 < (volume.restrict (D : Set V)) Set.univ := by
    rwa [Measure.restrict_apply_univ]
  intro hz
  have heq := (memLp_const (μ := volume.restrict (D : Set V)) (p := 2)
    (1 : ℝ)).coeFn_toLp
  change (stokesConstantPressure D : V → ℝ) =ᵐ[_] _ at heq
  rw [hz] at heq
  have h := (Lp.coeFn_zero ℝ 2 (volume.restrict (D : Set V))).symm.trans heq
  have hf : ∀ᵐ _x ∂volume.restrict (D : Set V), False :=
    h.mono fun _ hx => zero_ne_one hx
  exact hpos'.ne' (by simpa using (ae_iff.mp hf))

set_option maxHeartbeats 9800000 in
-- The quotient and lifted load all use the physical coefficient of the same constant.
open scoped Classical in
/-- **Section 4.2** and **Remark 4.13** of [elman2014finite]. On the fixed
Cartesian box, fitted tensor Q₂–P₋₁ discretizations with a common brick
aspect bound and arbitrary positive cell counts have a mesh-uniform
positive pressure pencil interval.
The only full Schur kernel is the hydrostatic constant. The physical
lifted equations are consistent exactly at zero net outward flux, and the
full matrix has one hydrostatic zero eigenvalue. -/
theorem stokesBrickQ2PMinusOne_schur_load_inertia (hbox : ∀ k, lo k < hi k)
    {B : BoundaryData D} (T : B.TraceFamily) {σ : ℝ} (hσ : 0 < σ) :
    ∃ β > 0, ∀ {I : Type*} [Fintype I] {M : PoissonBrickMesh D I} {nx ny nz : ℕ}
      (G : StokesBrickTaylorHoodTensorGrid M nx ny nz),
      (∀ i k l, G.width i k ≤ σ * G.width i l) →
      ∀ {v p : Type*} [Fintype v] [Fintype p]
        (φ : Basis v ℝ (stokesBrickTaylorHoodVelocity M)) (ψ : Basis p ℝ (stokesBrickPMinusOne M)),
      let K := stokesMatrixForms D φ ψ 0
      let S := Chapter04.stokesPressureSchur K.velocity K.divergence 0
      let c := ψ.equivFun ⟨stokesConstantPressure D, stokesConstantPressure_mem_brickPMinusOne M⟩
      K.velocity.PosDef ∧ K.pressureMass.PosDef ∧ S.mulVecLin.ker = ℝ ∙ c ∧
      (∀ q ∈ stokesSchurGauge S K.pressureMass,
        β ^ 2 * (q ⬝ᵥ (K.pressureMass *ᵥ q)) ≤ q ⬝ᵥ (S *ᵥ q)) ∧
      (∀ q, q ⬝ᵥ (S *ᵥ q) ≤ q ⬝ᵥ (K.pressureMass *ᵥ q)) ∧
      pencilSpectrum S K.pressureMass ⊆ {0} ∪ Icc (β ^ 2) 1 ∧
      (∀ (ℓ : StokesVelocity D →L[ℝ] ℝ) (lift : StokesVelocity D),
        WithLp.toLp 2 (mixedStokesLoad D φ ψ ℓ lift) ∈
          (discreteStokesMatrix K.velocity K.divergence 0).toEuclideanLin.range ↔
            stokesBoundaryFlux D B T lift = 0) ∧
      ∃ hH : (discreteStokesMatrix K.velocity K.divergence 0).IsHermitian,
        hH.inertia = (Fintype.card p - 1, 1, Fintype.card v) := by
  obtain ⟨β, hβ, hstab⟩ := stokesBrickQ2PMinusOne_uniformInfSup_tensorBox lo hi hbox hσ
  refine ⟨β, hβ, ?_⟩
  intro I _ M nx ny nz G hshape v p _ _ φ ψ K S c
  let : IsFiniteMeasure (volume.restrict ((axisBox lo hi : Opens V) : Set V)) :=
    B.isFiniteMeasure_volume_restrict
  have hc : (ψ.equivFun.symm c : StokesPressure D) = stokesConstantPressure D := by
    simp [c]
  obtain ⟨hA, hker⟩ := enclosedStokes_schur_kernel_dimension (d := 2) (Ω := axisBox lo hi) φ ψ
    (axisBox_isBounded lo hi) T (stokesBrickTaylorHoodVelocity_le_zeroBoundary M) c hc
    hβ (hstab G hshape)
  have hQ : K.pressureMass.PosDef := stokesMatrixForms_pressureMass_posDef D φ ψ 0
  have hlo (q : p → ℝ) (hq : q ∈ stokesSchurGauge S K.pressureMass) :
      β ^ 2 * (q ⬝ᵥ (K.pressureMass *ᵥ q)) ≤ q ⬝ᵥ (S *ᵥ q) := by
    have hmean := stokesMatrixForms_gauge_mem_meanZero φ ψ 0 S c hker hc q hq
    let q₀ : stokesBrickPMinusOneMeanZero M :=
      ⟨(ψ.equivFun.symm q : StokesPressure D), (ψ.equivFun.symm q).property, hmean⟩
    simpa only [S, K, Chapter04.stokesPressureSchur, Chapter03.stokesPressureSchur, add_zero] using
      stokesMatrixForms_schur_lower_of_weakInfSup φ ψ 0 hA hβ.le q (hstab G hshape q₀)
  have hhi (q : p → ℝ) : q ⬝ᵥ (S *ᵥ q) ≤ q ⬝ᵥ (K.pressureMass *ᵥ q) := by
    simpa only [S, K, Chapter04.stokesPressureSchur, Chapter03.stokesPressureSchur, add_zero] using
      stokesMatrixForms_schur_upper_dirichlet_dimension D φ ψ 0
        (fun u => stokesBrickTaylorHoodVelocity_le_zeroBoundary M u.property) hA q
  have hS : S.PosSemidef := Chapter04.stokesPressureSchur_posSemidef hA K.divergence
  have hspec := stokesSchurGauge_pencilSpectrum_subset_zero_union hS.isSymm hQ hlo
    (b := 1) fun q _ => by simpa only [one_mul] using hhi q
  have hload := stokesMatrixForms_enclosed_load_iff_flux φ ψ T 0 PosSemidef.zero hA c hker hc
  have hc₀ : c ≠ 0 := by
    intro he
    rw [he, map_zero, Submodule.coe_zero] at hc
    exact brickBox_const_ne_zero hbox hc.symm
  exact ⟨hA, hQ, hker, hlo, hhi, hspec, hload,
    ⟨_, stokesMatrix_inertia_enclosed hA K.divergence PosSemidef.zero hc₀ hker⟩⟩

end

end ElmanSilvesterWathen.Chapter04
