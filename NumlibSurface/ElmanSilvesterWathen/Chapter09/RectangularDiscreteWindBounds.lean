/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.RectangularQ2PatchEnergy
import NumlibSurface.ElmanSilvesterWathen.Chapter08.PerturbationConvectionBound

/-! # Essential bounds for fitted rectangular discrete winds -/

namespace ElmanSilvesterWathen.Chapter09

open Chapter01 Chapter03 Chapter08 Chapter10 EuclideanSpace MeasureTheory Set SobolevMultiIndex
  TopologicalSpace
open scoped ENNReal

noncomputable section

local notation "V" => FlowSpace 2
local notation "H[" D "]" => SobolevEuclidean 2 1 2 D
local notation "μ[" D "]" => volume.restrict (D : Set V)

variable {Ω : Opens V} {I : Type*} [Finite I]

set_option maxHeartbeats 2700000 in
-- Transfer the derivatives of the smooth cell representatives to the global Sobolev function.
/-- Every scalar function in a finite fitted rectangular tensor space has
essentially bounded physical values and first weak derivatives. -/
theorem rectangularTensorSpace_essentialBounds {k : ℕ}
    (M : PoissonRectangleQ1Mesh Ω I) (G : PoissonRectangleNodalGrid k)
    (u : H[Ω]) (hu : u ∈ M.tensorSpace G) :
    ∃ C ≥ 0, ∀ᵐ x ∂μ[Ω], |fn u x| ≤ C ∧
      ∀ j : Fin 2, |weakDeriv u (MultiIndexLE.single j) x| ≤ C := by
  let : Fintype I := Fintype.ofFinite I
  obtain ⟨data, rfl⟩ := hu
  let u := M.tensorInterp G data
  let f (i : I) := (M.cells i).tensorInterpolate G.axis data
  have hsmooth (i : I) : ContDiff ℝ 1 (f i) :=
    (M.cells i).tensorInterpolate_contDiff G.axis data 1
  have hcompact (i : I) : IsCompact (closure (((M.cells i).cell : Opens V) : Set V)) := by
    apply Bornology.IsBounded.isCompact_closure
    exact Metric.isBounded_closedBall.subset (EuclideanSpace.rect_subset_closedBall _ _ _ _)
  have hl (i : I) : ∃ B ≥ 0, ∀ x ∈ closure ((M.cells i).cell : Set V),
      |f i x| ≤ B ∧ ∀ j : Fin 2, |fderiv ℝ (f i) x (EuclideanSpace.single j 1)| ≤ B := by
    obtain ⟨K, hK⟩ := (hcompact i).exists_bound_of_continuousOn
      (hsmooth i).continuous.continuousOn
    obtain ⟨L, hL⟩ := (hcompact i).exists_bound_of_continuousOn
      ((hsmooth i).continuous_fderiv one_ne_zero).continuousOn
    refine ⟨max 0 (max K L), le_max_left _ _, fun x hx => ⟨?_, fun j => ?_⟩⟩
    · exact (by simpa only [Real.norm_eq_abs] using hK x hx : |f i x| ≤ K).trans
        ((le_max_left _ _).trans (le_max_right _ _))
    · rw [← Real.norm_eq_abs]
      calc
        _ ≤ ‖fderiv ℝ (f i) x‖ * ‖(EuclideanSpace.single j 1 : V)‖ :=
          (fderiv ℝ (f i) x).le_opNorm _
        _ = ‖fderiv ℝ (f i) x‖ := by simp
        _ ≤ _ := (hL x hx).trans ((le_max_right _ _).trans (le_max_right _ _))
  choose B hB hbound using hl
  let C := ∑ i, B i
  have hC : 0 ≤ C := Finset.sum_nonneg fun i _ => hB i
  refine ⟨C, hC, ?_⟩
  have hcell (i : I) :
      ∀ᵐ x ∂μ[(M.cells i).cell], |fn u x| ≤ C ∧
        ∀ j : Fin 2, |weakDeriv u (MultiIndexLE.single j) x| ≤ C := by
    let D := (M.cells i).cell
    let uD : H[D] := restrictL ℝ _ 1 2 volume (M.cell_le i) u
    have hrep : fn u =ᵐ[μ[D]] f i := M.fn_tensorInterp_on_cell G data i
    have hrepD : fn uD =ᵐ[μ[D]] f i := (fn_restrictL (M.cell_le i) u).trans hrep
    have hd (j : Fin 2) : weakDeriv u (MultiIndexLE.single j) =ᵐ[μ[D]]
        (fun x => fderiv ℝ (f i) x (EuclideanSpace.single j 1)) :=
      (weakDeriv_restrictL (M.cell_le i) u (MultiIndexLE.single j)).symm.trans
        (Elliptic.weakDeriv_single_ae_eq_fderiv_of_contDiffOn D (hsmooth i).contDiffOn hrepD j)
    have hi : B i ≤ C := Finset.single_le_sum (fun j _ => hB j) (Finset.mem_univ i)
    filter_upwards [hrep, ae_all_iff.2 hd, ae_restrict_mem D.isOpen.measurableSet] with x hv hw hx
    obtain ⟨hv', hw'⟩ := hbound i x (subset_closure hx)
    exact ⟨hv ▸ hv'.trans hi, fun j => hw j ▸ (hw' j).trans hi⟩
  have hcoverage := M.toPoissonRectanglePartition.ae_union
  apply (ae_restrict_iff' Ω.isOpen.measurableSet).2
  filter_upwards [hcoverage, ae_all_iff.2 (fun i =>
    (ae_restrict_iff' (M.cells i).cell.isOpen.measurableSet).1 (hcell i))] with x hx hloc hxΩ
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hx.mpr hxΩ)
  exact hloc i hi

set_option maxHeartbeats 2500000 in
-- Use both actual component functions and both diagonal weak derivatives.
/-- The actual homogeneous fitted rectangular Q₂ velocity has essentially
bounded magnitude and weak divergence on every finite mesh. -/
theorem stokesRectangleQ2Velocity_essentialWindBounds (M : PoissonRectangleQ1Mesh Ω I)
    (u : stokesRectangleQ2VelocitySpace M) :
    ∃ M₀ D₀ : ℝ, 0 ≤ M₀ ∧ 0 ≤ D₀ ∧
      (∀ᵐ x ∂μ[Ω], navierStokesVelocityMagnitude Ω u x ≤ M₀) ∧
        (∀ᵐ x ∂μ[Ω], |stokesDivergence Ω u x| ≤ D₀) := by
  let v : StokesVelocity Ω := u
  let G := PoissonRectangleNodalGrid.evenlySpaced (k := 2) (by decide)
  have hb (i : Fin 2) := rectangularTensorSpace_essentialBounds M G (v i) (u.property i).1
  choose C hC hbound using hb
  let B := C 0 + C 1
  have hB : 0 ≤ B := add_nonneg (hC 0) (hC 1)
  refine ⟨B, B, hB, hB, ?_, ?_⟩
  · filter_upwards [ae_all_iff.2 hbound] with x hx
    change ‖(WithLp.toLp 2 (fun i => fn (v i) x) : V)‖ ≤ B
    apply (sq_le_sq₀ (norm_nonneg _) hB).mp
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    have h0 := pow_le_pow_left₀ (abs_nonneg _) (hx 0).1 2
    have h1 := pow_le_pow_left₀ (abs_nonneg _) (hx 1).1 2
    rw [sq_abs] at h0 h1
    change fn (v 0) x ^ 2 + fn (v 1) x ^ 2 ≤ (C 0 + C 1) ^ 2
    nlinarith only [h0, h1, mul_nonneg (hC 0) (hC 1)]
  · rw [stokesDivergence_apply]
    filter_upwards [ae_all_iff.2 hbound,
      Lp.coeFn_finsetSum Finset.univ (fun i : Fin 2 => weakDeriv (v i) (MultiIndexLE.single i))]
      with x hx hsum
    rw [hsum, Finset.sum_apply, Fin.sum_univ_two]
    exact (abs_add_le _ _).trans (add_le_add ((hx 0).2 0) ((hx 1).2 1))

end

end ElmanSilvesterWathen.Chapter09
