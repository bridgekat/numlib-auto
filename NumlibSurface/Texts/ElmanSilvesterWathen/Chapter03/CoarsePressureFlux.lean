/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.PressureApproximation

/-!
# Elman, Silvester and Wathen, Chapter 3: Divergence preservation for coarse pressure tests

Testing with macroelement-constant pressures depends only on the integrated weak divergence on each
macroelement. A stable velocity transfer preserving these integrals supplies the required
coarse-pressure divergence tests. This material accompanies Chapter 3 of [elman2014finite].
-/

open MeasureTheory Set TopologicalSpace
open ContinuousLinearMap

namespace ElmanSilvesterWathen.Chapter03

noncomputable section

open Chapter01

local notation "V" => FlowSpace 2

variable {Ω : Opens V} {I J : Type*} [Fintype I] [Fintype J]
  {M : PoissonRectangleQ1Mesh Ω I} {R : PoissonRectangleSideRefinement M}
  (A : StokesRectangleMacroelementPartition (J := J) M R)

local notation "P" => StokesPressure Ω
local notation "U" => StokesVelocity Ω

/-- Testing with a cellwise constant pressure weights each cell's
integrated weak divergence by its pressure coefficient. -/
theorem stokesPressureForm_rectanglePZeroExpansion (p : I → ℝ) (u : U) :
    stokesPressureForm Ω (stokesRectanglePZeroExpansion M p) u =
      ∑ i, p i * (∫ x in ((M.cells i).cell : Set V), stokesDivergence Ω u x) := by
  rw [stokesRectanglePZeroExpansion_apply, map_sum, sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_apply, smul_eq_mul]
  congr 1
  unfold stokesRectanglePressureBasis stokesCellConstantPressure
  rw [stokesPressureForm_cellExtension]
  simp only [one_mul]
  rfl

omit [Fintype J] in
/-- A velocity transfer preserving total weak divergence on each
macroelement preserves the pressure coupling against all coarse constants. -/
theorem stokesRectangle_coarsePressure_pairing_eq_of_divergence_preserving [Finite J]
    {u v : U} (h : ∀ j,
      (∑ i ∈ stokesRectangleMacroelementCells A j,
        ∫ x in ((M.cells i).cell : Set V), stokesDivergence Ω u x) =
      ∑ i ∈ stokesRectangleMacroelementCells A j,
        ∫ x in ((M.cells i).cell : Set V), stokesDivergence Ω v x)
    {p : P} (hp : p ∈ stokesRectangleMacroelementPressureSpace A) :
    stokesPressureForm Ω p u = stokesPressureForm Ω p v := by
  let _ := Fintype.ofFinite J
  obtain ⟨c, rfl⟩ := hp
  have hexp (w : U) :
      stokesPressureForm Ω (stokesRectanglePZeroExpansion M (c ∘ A.owner)) w =
        ∑ j, c j * (∑ i ∈ stokesRectangleMacroelementCells A j,
          ∫ x in ((M.cells i).cell : Set V), stokesDivergence Ω w x) := by
    rw [stokesPressureForm_rectanglePZeroExpansion]
    classical
    have h := (Finset.sum_fiberwise Finset.univ A.owner
      (fun i => c (A.owner i) * (∫ x in ((M.cells i).cell : Set V), stokesDivergence Ω w x))).symm
    change _ = ∑ j, ∑ i ∈ stokesRectangleMacroelementCells A j, _ at h
    rw [Function.comp_def, h]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [show A.owner i = j from (Finset.mem_filter.mp hi).2]
  change stokesPressureForm Ω (stokesRectanglePZeroExpansion M (c ∘ A.owner)) u =
    stokesPressureForm Ω (stokesRectanglePZeroExpansion M (c ∘ A.owner)) v
  rw [hexp, hexp]
  exact Finset.sum_congr rfl fun j _ => congrArg (c j * ·) (h j)

/-- A norm-bounded velocity transfer preserving macroelement divergence
produces the coarse test required by the pressure-jump stability estimate. -/
theorem stokesRectangle_coarseDivergenceTest_of_transfer
    [IsFiniteMeasure (volume.restrict (Ω : Set V))]
    (X Xh : Submodule ℝ U) {L K : ℝ} (hK : 0 ≤ K)
    (hdiv : ∀ p : stokesMeanZeroPressure Ω, ∃ u : X,
      ‖u‖ ≤ L * ‖p‖ ∧ ‖p‖ ^ 2 ≤ stokesPressureForm Ω (p : P) u)
    (T : X → Xh) (hT : ∀ u : X, ‖T u‖ ≤ K * ‖u‖)
    (hpres : ∀ (u : X) j,
      (∑ i ∈ stokesRectangleMacroelementCells A j,
        ∫ x in ((M.cells i).cell : Set V), stokesDivergence Ω (T u) x) =
      ∑ i ∈ stokesRectangleMacroelementCells A j,
        ∫ x in ((M.cells i).cell : Set V), stokesDivergence Ω u x)
    (p : stokesRectanglePZeroMeanZero M) :
    ∃ v : Xh,
      let p₀ := stokesRectangleMacroelementGaugedProjection A p
      ‖v‖ ≤ (K * L) * ‖p₀‖ ∧ ‖p₀‖ ^ 2 ≤ stokesPressureForm Ω (p₀ : P) v := by
  let p₀ := stokesRectangleMacroelementGaugedProjection A p
  let q : stokesMeanZeroPressure Ω := ⟨p₀.val, p₀.property.2⟩
  obtain ⟨u, hu, hd⟩ := hdiv q
  refine ⟨T u, ?_, ?_⟩
  · exact ((hT u).trans (mul_le_mul_of_nonneg_left hu hK)).trans_eq (mul_assoc _ _ _).symm
  · have hpair := stokesRectangle_coarsePressure_pairing_eq_of_divergence_preserving
      A (hpres u) (show (p₀ : P) ∈ stokesRectangleMacroelementPressureSpace A from
        (stokesRectangleMacroelementPressureSpace A).starProjection_apply_mem (p : P))
    exact hd.trans_eq hpair.symm

end
end ElmanSilvesterWathen.Chapter03
