/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.RectangleCover
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.MacroelementApproximation

/-!
# Elman, Silvester and Wathen, Chapter 3: First-order rectangular pressure approximation

Fine cells give the physical piecewise constant pressure projection. On rectangular macroelements
containing at most four fine cells, the coarse pressure approximation uses the same fine mesh scale.
This material accompanies Chapter 3 of [elman2014finite].
-/

open MeasureTheory Set TopologicalSpace

namespace ElmanSilvesterWathen.Chapter03

noncomputable section

local notation "V" => FlowSpace 2

section CoarseFineSize

open Chapter01 SobolevMultiIndex

variable {Ω : Opens V} {I J : Type*} [Fintype I] [Fintype J]
  {M : PoissonRectangleQ1Mesh Ω I} {R : PoissonRectangleSideRefinement M}
  (A : StokesRectangleMacroelementPartition (J := J) M R)
  (G : StokesRectangleMacroelementGeometry A)

omit [Fintype J] in
/-- On a macroelement containing at most four fine rectangles, its
longest edge is bounded by four times the fine mesh size. -/
theorem stokesRectangleMacroelement_size_le_fine [Nonempty I] (j : J)
    (hcard : (stokesRectangleMacroelementCells A j).card ≤ 4) :
    (G.coarse.cells j).size ≤ 4 * M.meshSize := by
  let S := stokesRectangleMacroelementCells A j
  have hh : 0 ≤ M.meshSize := by
    obtain ⟨i⟩ := (inferInstance : Nonempty I)
    exact ((M.cells i).width_pos.le.trans (le_max_left _ _)).trans (M.size_le_meshSize i)
  calc
    _ ≤ ∑ i ∈ S, (M.cells i).size :=
      poissonRectangle_size_le_sum_size_of_ae_cover (G.coarse.cells j) S M.cells (G.fine_cover j)
    _ ≤ ∑ _ ∈ S, M.meshSize := Finset.sum_le_sum fun i _ => M.size_le_meshSize i
    _ ≤ 4 * M.meshSize := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hh

/-- The pressure approximation on rectangular four-cell macroelements
is first-order in the longest fine-cell edge. -/
theorem exists_stokesRectangleMacroelementProjection_fine_error_le :
    ∃ C > 0, ∀ {Ω : Opens V} {I J : Type*} [Fintype I] [Fintype J] [Nonempty I]
      {M : PoissonRectangleQ1Mesh Ω I} {R : PoissonRectangleSideRefinement M}
      (A : StokesRectangleMacroelementPartition (J := J) M R)
      (_G : StokesRectangleMacroelementGeometry A),
      (∀ j, (stokesRectangleMacroelementCells A j).card ≤ 4) →
      ∀ p : SobolevEuclidean 2 1 2 Ω,
      ‖weakDeriv p 0 - stokesRectangleMacroelementProjection A (weakDeriv p 0)‖ ≤
        C * M.meshSize * gradNorm p := by
  obtain ⟨C, hC, happ⟩ := exists_stokesRectangleMacroelementProjection_error_le
  refine ⟨4 * C, by positivity, ?_⟩
  intro Ω I J _ _ _ M R A G hcard p
  obtain ⟨i⟩ := (inferInstance : Nonempty I)
  have hh : 0 ≤ M.meshSize :=
    ((M.cells i).width_pos.le.trans (le_max_left _ _)).trans (M.size_le_meshSize i)
  have h := happ A G p (4 * M.meshSize) (by positivity)
    (fun j => stokesRectangleMacroelement_size_le_fine A G j (hcard j))
  exact h.trans_eq (by ring)

end CoarseFineSize

section FinePressure

open Chapter01 SobolevMultiIndex

variable {Ω : Opens V} {I : Type*} [Fintype I]
  (M : PoissonRectangleQ1Mesh Ω I) (R : PoissonRectangleSideRefinement M)

local notation "P" => StokesPressure Ω

/-- The macroelement partition with one macroelement for each fine cell. -/
def stokesRectangleSingletonMacroelement :
    StokesRectangleMacroelementPartition (J := I) M R where
  owner := id
  internal := fun _ => ∅
  isInterior := fun _ _ h => (Finset.notMem_empty _ h).elim
  owner_left := fun _ _ h => (Finset.notMem_empty _ h).elim
  owner_right := fun _ _ h => (Finset.notMem_empty _ h).elim
  other_orientation_excluded := fun _ _ h => (Finset.notMem_empty _ h).elim
  covers_internal := fun e h hs => ((poissonRectanglePartner_endpoints M R e h).2 hs.symm).elim

/-- For the singleton partition the coarse rectangles are the fine rectangles. -/
def stokesRectangleSingletonMacroelementGeometry :
    StokesRectangleMacroelementGeometry (stokesRectangleSingletonMacroelement M R) where
  coarse := M.toPoissonRectanglePartition
  fine_cover j := by
    classical
    have he : stokesRectangleMacroelementCells (stokesRectangleSingletonMacroelement M R) j =
        {j} := by
      ext i
      rw [Finset.mem_singleton]
      unfold stokesRectangleMacroelementCells
      constructor
      · intro hi
        exact (Finset.mem_filter.mp hi).2
      · intro hi
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
    rw [he]
    refine Filter.Eventually.of_forall fun x => ?_
    simp

/-- The physical $L^2$ projection onto the cellwise constant pressures. -/
def stokesRectanglePZeroProjection : P →L[ℝ] P :=
  (LinearMap.range (stokesRectanglePZeroExpansion M)).starProjection

open scoped InnerProductSpace RealInnerProductSpace in
/-- On each fine rectangle the projected pressure is almost everywhere
its physical cell average. -/
theorem stokesRectanglePZeroProjection_ae_eq_cell (p : P) (i : I) :
    (stokesRectanglePZeroProjection M p : V → ℝ) =ᵐ[
      volume.restrict ((M.cells i).cell : Set V)] fun _ => stokesRectanglePressureMean M i p := by
  let Q := LinearMap.range (stokesRectanglePZeroExpansion M)
  let q := stokesRectanglePZeroProjection M p
  have hq : q ∈ Q := Q.starProjection_apply_mem p
  obtain ⟨c, hc⟩ := hq
  have hBasis : stokesRectanglePressureBasis M i ∈ Q := by
    change stokesRectanglePressureBasis M i ∈ LinearMap.range (stokesRectanglePZeroExpansion M)
    rw [stokesRectanglePZeroExpansion_range]
    exact Submodule.subset_span (Set.mem_range_self i)
  have h := Q.starProjection_inner_eq_zero p (stokesRectanglePressureBasis M i) hBasis
  change ⟪p - q, stokesRectanglePressureBasis M i⟫_ℝ = 0 at h
  have hmean : stokesRectanglePressureMean M i p = stokesRectanglePressureMean M i q := by
    rw [← sub_eq_zero, ← map_sub]
    unfold stokesRectanglePressureMean
    rw [smul_apply, innerSL_apply_apply, real_inner_comm, h, smul_zero]
  change (q : V → ℝ) =ᵐ[_] _
  rw [← hc, hmean, ← hc, stokesRectanglePZeroExpansion_mean]
  exact stokesRectanglePZeroExpansion_ae_cell c i

private theorem stokesRectangleSingletonMacroelement_projection :
    stokesRectangleMacroelementProjection (stokesRectangleSingletonMacroelement M R) =
      stokesRectanglePZeroProjection M := by
  have hEq : stokesRectangleMacroelementPressureSpace (stokesRectangleSingletonMacroelement M R) =
      LinearMap.range (stokesRectanglePZeroExpansion M) := by
    ext p
    change (∃ c : I → ℝ, stokesRectanglePZeroExpansion M
      (c ∘ (stokesRectangleSingletonMacroelement M R).owner) = p) ↔
        ∃ c : I → ℝ, stokesRectanglePZeroExpansion M c = p
    simp only [stokesRectangleSingletonMacroelement, Function.comp_id]
  simp only [stokesRectangleMacroelementProjection, stokesRectanglePZeroProjection, hEq]

/-- **Equation (3.130)** of [elman2014finite]. The physical cell-average
pressure projection is first-order for $H^1$ pressure on rectangular meshes. -/
theorem piecewiseConstantPressureApproximation :
    ∃ C > 0, ∀ {Ω : Opens V} {I : Type*} [Fintype I] [Nonempty I]
      (M : PoissonRectangleQ1Mesh Ω I) (_R : PoissonRectangleSideRefinement M)
      (p : SobolevEuclidean 2 1 2 Ω),
        ‖weakDeriv p 0 - stokesRectanglePZeroProjection M (weakDeriv p 0)‖ ≤
        C * M.meshSize * gradNorm p := by
  obtain ⟨C, hC, happ⟩ := exists_stokesRectangleMacroelementProjection_error_le
  refine ⟨C, hC, ?_⟩
  intro Ω I _ _ M R p
  obtain ⟨i⟩ := (inferInstance : Nonempty I)
  have hh : 0 ≤ M.meshSize :=
    ((M.cells i).width_pos.le.trans (le_max_left _ _)).trans (M.size_le_meshSize i)
  let A := stokesRectangleSingletonMacroelement M R
  let G := stokesRectangleSingletonMacroelementGeometry M R
  have h := happ A G p M.meshSize hh (fun j => M.size_le_meshSize j)
  change ‖weakDeriv p 0 - stokesRectangleMacroelementProjection
    (stokesRectangleSingletonMacroelement M R) (weakDeriv p 0)‖ ≤ _ at h
  rwa [stokesRectangleSingletonMacroelement_projection] at h

end FinePressure

end
end ElmanSilvesterWathen.Chapter03
