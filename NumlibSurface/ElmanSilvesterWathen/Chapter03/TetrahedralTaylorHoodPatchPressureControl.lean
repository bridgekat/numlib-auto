/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.TetrahedralTaylorHoodPatchGraph
import NumlibSurface.ElmanSilvesterWathen.Chapter03.TetrahedralTaylorHoodStability

/-!
# Quantitative pressure control using neighboring tetrahedra

The same assembled quadratic chord energy controls the weighted pressure
gradient when the cell vertices are connected by free edges in the facet
patch. An individual edge may be supplied by a neighboring cell. The
physical volume ratio and five-fold patch overlap keep the estimate uniform.
-/

namespace ElmanSilvesterWathen.Chapter03

open Approximation.SimplexLagrange Chapter01 EuclideanSpace Filter MeasureTheory Set
  SobolevMultiIndex TopologicalSpace

noncomputable section

local notation "V" => FlowSpace 3
local notation "H" => SobolevEuclidean 3 1 2
variable {Ω : Opens V} {I : Type*} (M : PoissonTetrahedralMesh Ω I) [Fintype I]
local notation "v(" i ", " r ")" => poissonTetrahedronVertex (M.linear i) (M.origin i) r
local notation "P(" i ")" => stokesTetrahedronFacetPatch M i
local notation "Vₖ(" i ")" => volume.real (M.partition.cell i : Set V)
local notation "h(" i ")" => stokesTetrahedronChartScale M i
local notation "inv(" i ")" => ‖ContinuousLinearEquiv.toContinuousLinearMap
  (ContinuousLinearEquiv.symm (M.linear i))‖
local notation "Dp(" p ", " i ")" => stokesTetrahedronP1Derivative M p i
local notation "E(" p ", " i ")" => stokesTetrahedronCellChordEnergy M p i
local notation "PG(" i ")" => stokesTetrahedronFacetPatchFreeEdgeGraph M i
local notation "PV(" i ")" => StokesTetrahedronFacetPatchVertex M i
local notation "cv(" i ", " a ")" => stokesTetrahedronFacetPatchCenterVertex M i a

/-- The physical chord energy from all actual cells in the facet patch. -/
def stokesTetrahedronFacetPatchChordEnergy (p : V → ℝ) (i : I) : ℝ :=
  ∑ j ∈ P(i), Vₖ(j) * E(p, j)

local notation "B(" p ", " i ")" => stokesTetrahedronFacetPatchChordEnergy M p i

omit [Fintype I] in
private theorem cell_weight_nonneg (p : V → ℝ) (i : I) : 0 ≤ Vₖ(i) * E(p, i) :=
  mul_nonneg ENNReal.toReal_nonneg (stokesTetrahedronCellChordEnergy_nonneg M p i)

/-- The patch chord energy is nonnegative. -/
theorem stokesTetrahedronFacetPatchChordEnergy_nonneg (p : V → ℝ) (i : I) : 0 ≤ B(p, i) :=
  Finset.sum_nonneg fun j _ => cell_weight_nonneg M p j

/-- At most five uses of any cell contribute to the summed patch energy. -/
theorem stokesTetrahedronFacetPatchChordEnergy_sum_le (p : V → ℝ) :
    (∑ i, B(p, i)) ≤ 5 * stokesTetrahedronChordEnergy M p :=
  stokesTetrahedronFacetPatch_sum_le M (fun j => Vₖ(j) * E(p, j)) (cell_weight_nonneg M p)

omit [Fintype I] in
private theorem volume_pos (i : I) : 0 < Vₖ(i) := by
  rw [stokesTetrahedronCell_volume_real]
  exact div_pos (abs_pos.mpr (LinearEquiv.isUnit_det' (M.linear i).toLinearEquiv).ne_zero)
    (by norm_num)

private theorem neighbor_cell_energy_le (p : V → ℝ) {σ : ℝ} (hσ : 0 < σ)
    (hs : ∀ i, h(i) * inv(i) ≤ σ) {i j : I} (hj : j ∈ P(i)) :
    E(p, j) ≤ (max 1 (18 * σ ^ 2) * B(p, i)) / Vₖ(i) := by
  set L : ℝ := max 1 (18 * σ ^ 2)
  have hE := stokesTetrahedronCellChordEnergy_nonneg M p j
  apply (le_div_iff₀' (volume_pos M i)).2
  calc
    _ ≤ (L * Vₖ(j)) * E(p, j) :=
      mul_le_mul_of_nonneg_right (stokesTetrahedronFacetPatch_volume_le M hσ hs hj) hE
    _ = L * (Vₖ(j) * E(p, j)) := mul_assoc _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (f := fun q => Vₖ(q) * E(p, q))
        (fun k _ => cell_weight_nonneg M p k) hj) (zero_le_one.trans (le_max_left _ _))

private theorem patch_differences_le (p : V → ℝ) {σ : ℝ} (hσ : 0 < σ)
    (hs : ∀ i, h(i) * inv(i) ≤ σ) (hc : StokesTetrahedronFacetPatchEdgeConnected M)
    (i : I) (r : Fin 4) :
    |p (v(i, r)) - p (v(i, 0))| ≤
      20 * Real.sqrt ((max 1 (18 * σ ^ 2) * B(p, i)) / Vₖ(i)) := by
  let f (x : PV(i)) := p x.val
  let b := Real.sqrt ((max 1 (18 * σ ^ 2) * B(p, i)) / Vₖ(i))
  have hp {x y : PV(i)} (he : (PG(i)).Adj x y) : dist (f x) (f y) ≤ b := by
    obtain ⟨_, j, hj, a, d, had, he, hx, hy⟩ := he
    change dist (p x.val) (p y.val) ≤ b
    rw [dist_comm, Real.dist_eq, ← hx, ← hy]
    exact (stokesTetrahedron_abs_edgeDifference_le M p j he had rfl).trans
      (Real.sqrt_le_sqrt (neighbor_cell_energy_le M p hσ hs hj))
  obtain ⟨w, hw⟩ := (hc i r 0).exists_isPath
  have hcard : Fintype.card (PV(i)) ≤ 20 := by
    simpa only [Fintype.card_coe] using stokesTetrahedronFacetPatchVertices_card_le M i
  have hl : (w.length : ℝ) ≤ 20 := by exact_mod_cast hw.length_lt.le.trans hcard
  change |f (cv(i, r)) - f (cv(i, 0))| ≤ 20 * b
  rw [← Real.dist_eq]
  exact (stokesPressureDist_le_walk_length_mul f (fun {_ _} he => hp he) w).trans
    (mul_le_mul_of_nonneg_right hl (Real.sqrt_nonneg _))

set_option maxHeartbeats 1100000 in
-- The physical weights are transported from a neighbor and then canceled on the central cell.
/-- A central cell's weighted physical affine derivative is controlled by
the chord energy of its whole-facet patch. -/
theorem stokesTetrahedronP1Derivative_sq_le_facetPatchChordEnergy
    (p : V → ℝ) {σ : ℝ} (hσ : 0 < σ) (hs : ∀ i, h(i) * inv(i) ≤ σ)
    (hc : StokesTetrahedronFacetPatchEdgeConnected M) (i : I) :
    Vₖ(i) * (h(i) ^ 2 * ‖Dp(p, i)‖ ^ 2) ≤
      ((240 * σ) ^ 2 * max 1 (18 * σ ^ 2)) * B(p, i) := by
  let L := max 1 (18 * σ ^ 2)
  let e := L * B(p, i) / Vₖ(i)
  have hV := volume_pos M i
  have hE : 0 ≤ e := div_nonneg
    (mul_nonneg (zero_le_one.trans (le_max_left _ _))
      (stokesTetrahedronFacetPatchChordEnergy_nonneg M p i)) hV.le
  have hH := stokesTetrahedronChartScale_pos M i
  have hd := stokesTetrahedronP1Derivative_norm_le_vertexDifferences M p i
    (patch_differences_le M p hσ hs hc i)
  have hgrad : h(i) * ‖Dp(p, i)‖ ≤ (240 * σ) * Real.sqrt e := by
    calc
      _ ≤ h(i) * (12 * inv(i) * (20 * Real.sqrt e)) :=
        mul_le_mul_of_nonneg_left hd hH.le
      _ = 240 * (h(i) * inv(i)) * Real.sqrt e := by ring
      _ ≤ _ := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hs i) (by norm_num)) (Real.sqrt_nonneg _)
  calc
    _ = Vₖ(i) * (h(i) * ‖Dp(p, i)‖) ^ 2 := by rw [mul_pow]
    _ ≤ Vₖ(i) * ((240 * σ) * Real.sqrt e) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀
        (mul_nonneg hH.le (norm_nonneg _)) hgrad 2) hV.le
    _ = _ := by
      rw [mul_pow, Real.sq_sqrt hE]
      change Vₖ(i) * ((240 * σ) ^ 2 * (L * B(p, i) / Vₖ(i))) =
        ((240 * σ) ^ 2 * L) * B(p, i)
      field_simp [hV.ne']

/-- The assembled chord test controls the squared weighted pressure
gradient with an explicit shape-only coefficient. -/
theorem stokesTetrahedronWeightedPressureGradientSq_le_facetPatch
    (p : V → ℝ) {σ : ℝ} (hσ : 0 < σ) (hs : ∀ i, h(i) * inv(i) ≤ σ)
    (hc : StokesTetrahedronFacetPatchEdgeConnected M) :
    stokesTetrahedronWeightedPressureGradientSq M p ≤
      (5 * ((240 * σ) ^ 2 * max 1 (18 * σ ^ 2))) * stokesTetrahedronChordEnergy M p := by
  let C := (240 * σ) ^ 2 * max 1 (18 * σ ^ 2)
  have hC : 0 ≤ C := mul_nonneg (sq_nonneg _) (zero_le_one.trans (le_max_left _ _))
  unfold stokesTetrahedronWeightedPressureGradientSq
  calc
    _ ≤ ∑ i, C * B(p, i) := Finset.sum_le_sum fun i _ =>
      stokesTetrahedronP1Derivative_sq_le_facetPatchChordEnergy M p hσ hs hc i
    _ = C * ∑ i, B(p, i) := (Finset.mul_sum ..).symm
    _ ≤ C * (5 * stokesTetrahedronChordEnergy M p) :=
      mul_le_mul_of_nonneg_left (stokesTetrahedronFacetPatchChordEnergy_sum_le M p) hC
    _ = _ := by
      change C * (5 * stokesTetrahedronChordEnergy M p) = (5 * C) * _
      ring

/-- On the bounded domain, the actual no-slip quadratic velocity dual
bounds the weighted pressure gradient uniformly over the facet-patch class. -/
theorem exists_stokesTetrahedronTaylorHood_weightedPressureGradient_le_of_facetPatch
    (hb : Bornology.IsBounded (Ω : Set V)) {σ : ℝ} (hσ : 0 < σ) :
    ∃ C > 0, ∀ {I' : Type*} [Fintype I'] (N : PoissonTetrahedralMesh Ω I'),
      (∀ i, stokesTetrahedronChartScale N i * ‖(N.linear i).symm.toContinuousLinearMap‖ ≤ σ) →
      StokesTetrahedronFacetPatchEdgeConnected N →
      ∀ (p : V → ℝ) (w : H Ω),
        fn w =ᵐ[volume.restrict (Ω : Set V)] N.p1Interpolate p →
        Real.sqrt (stokesTetrahedronWeightedPressureGradientSq N p) ≤
          C * ‖(stokesPressureForm Ω (weakDeriv w 0)).comp
            (stokesTetrahedronP2Velocity N).subtypeL‖ := by
  obtain ⟨r, hr, hball⟩ := hb.subset_ball_lt 0 (0 : V)
  obtain ⟨α, hα, hco⟩ := exists_stokesZeroBoundaryVelocity_coercivity hr.le hball
  let A := 5 * ((240 * σ) ^ 2 * max 1 (18 * σ ^ 2))
  let B := 5 * Real.sqrt (9 * 288 ^ (2 : ℕ) * σ ^ 2 / α)
  have hL : 0 < max 1 (18 * σ ^ 2) := zero_lt_one.trans_le (le_max_left _ _)
  have hA : 0 < A := by dsimp [A]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨Real.sqrt A * B, mul_pos (Real.sqrt_pos.2 hA) hB, ?_⟩
  intro I' _ N hs hc p w hw
  have hW := Real.sqrt_le_sqrt (stokesTetrahedronWeightedPressureGradientSq_le_facetPatch
    N p hσ hs hc)
  change _ ≤ Real.sqrt (A * stokesTetrahedronChordEnergy N p) at hW
  rw [Real.sqrt_mul hA.le] at hW
  exact hW.trans ((mul_le_mul_of_nonneg_left
    (stokesTetrahedronChordEnergy_sqrt_le_dual N hα hσ hco hs p w hw)
    (Real.sqrt_nonneg A)).trans_eq (mul_assoc _ _ _).symm)

end
end ElmanSilvesterWathen.Chapter03
