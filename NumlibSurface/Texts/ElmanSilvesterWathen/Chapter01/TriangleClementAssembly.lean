/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.TriangleResidualDual
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.Section06
import Numlib.Analysis.Sobolev.Boundary.Polygon.RegularOpenTriangulation

/-!
# Elman, Silvester and Wathen, Chapter 1: Triangular averaging interpolation and vertex overlap

This module accompanies Chapter 1 of [elman2014finite]. The physical mean of a Sobolev function on
an open triangle.
-/

namespace ElmanSilvesterWathen.Chapter01

open Chapter06 EuclideanSpace MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped ENNReal

noncomputable section

local notation "V" => FlowSpace 2
local notation "H[" D "]" => SobolevEuclidean 2 1 2 D
local notation "p₂" => ENNReal.ofNat_ne_top (n := 2)

variable {D : Opens V} (M : Triangulation D)

/-- The physical mean of a Sobolev function on an open triangle. -/
def poissonTriangleCellMean (K : M.elems) (v : H[D]) : ℝ :=
  (∫ x in M.K K, fn v x) / volume.real (M.K K)

/-- At every free vertex fix one incident triangle for the averaging datum.
Boundary vertex data are zero under full homogeneous Dirichlet conditions. -/
def poissonTriangleP1AveragingData (v : H[D]) (x : V) : ℝ := by
  classical
  exact if x ∈ frontier (D : Set V) then 0
    else if h : ∃ K : M.elems, ∃ a : Fin 3, K.1 a = x then
      poissonTriangleCellMean M h.choose v else 0

/-- The single conforming $P_1$ interpolant of the triangular averaging data. -/
def poissonTriangleP1AveragingInterpolant (v : H[D]) : M.polySpace 2 1 :=
  poissonP1Interpolant M (poissonTriangleP1AveragingData M v)

/-- The physical Dirichlet trace of the averaging interpolant is zero
on a regular-open fitted enclosure. -/
theorem poissonTriangleP1AveragingInterpolant_mem_closed
    (hI : M.InteriorEdgesSubset) (hreg : interior (closure (D : Set V)) = (D : Set V))
    (v : H[D]) :
    (poissonTriangleP1AveragingInterpolant M v : H[D]) ∈ poissonTriangleP1ClosedTestSpace M := by
  let w := poissonTriangleP1AveragingInterpolant M v
  let Γ := poissonP1EssentialEdges M M.boundaryEdges
  have hΓ : Γ = frontier (D : Set V) :=
    (M.frontier_eq_iUnion_boundaryEdges_of_regularOpen hreg).symm
  have hw : w ∈ triangleFreeNodalSpace (conformingTriangleP1 M) Γ := by
    intro i hi
    change globalSimplicialNodalSpaces (conformingTriangleP1 M) w i = 0
    change globalSimplicialNodalSpaces (conformingTriangleP1 M)
      ((globalSimplicialNodalSpaces (conformingTriangleP1 M)).symm
        (fun j => poissonTriangleP1AveragingData M v j.val)) i = 0
    rw [LinearEquiv.apply_symm_apply]
    have hiF : i.val ∈ frontier (D : Set V) := hΓ ▸ hi
    simp [poissonTriangleP1AveragingData, hiF]
  have ht : poissonBoundaryTrace (M.traceFamily hI) Γ (w : H[D]) = 0 :=
    poissonP1FreeNodalSpace_le_traceKer M hI M.boundaryEdges ⟨w, hw, rfl⟩
  refine ⟨w.property, ?_⟩
  have hμ : M.boundaryMeasure.restrict Γ = M.boundaryMeasure :=
    Measure.restrict_eq_self_of_ae_mem (hΓ.symm ▸ M.boundaryData.ae_mem_frontier)
  let γ : V → ℝ := (M.traceFamily hI).traceL 2 p₂ (w : H[D])
  have hae : γ =ᵐ[M.boundaryMeasure.restrict Γ] (0 : V → ℝ) :=
    (poissonBoundaryTrace_ae_eq (M.traceFamily hI) Γ (w : H[D])).symm.trans
      (Lp.eq_zero_iff_ae_eq_zero.mp ht)
  have hg : γ =ᵐ[M.boundaryMeasure] (0 : V → ℝ) := by
    rw [← hμ]
    exact hae
  exact Lp.eq_zero_iff_ae_eq_zero.mpr hg

/-- Local gradient energy on the union of the three vertex stars, counted
with multiplicity when two triangles share more than one vertex. -/
def poissonTriangleVertexPatchEnergy (v : H[D]) (K : M.elems) : ℝ :=
  ∑ a : Fin 3, ∑ L : M.elems, ∑ b : Fin 3,
    if triangleGlobalNode M (conformingTriangleP1 M).node K a =
        triangleGlobalNode M (conformingTriangleP1 M).node L b then
      gradNorm (triangulationRestrictH1 M L v) ^ 2 else 0

/-- The energy of the vertex-patch restriction is nonnegative. -/
theorem poissonTriangleVertexPatchEnergy_nonneg (v : H[D]) (K : M.elems) :
    0 ≤ poissonTriangleVertexPatchEnergy M v K := by
  unfold poissonTriangleVertexPatchEnergy
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => ite_nonneg (sq_nonneg _) le_rfl

/-- The sum of squared gradient norms over the open triangles is the
squared physical gradient norm. -/
theorem poissonTriangle_gradNorm_sq_sum (v : H[D]) :
    (∑ K, gradNorm (triangulationRestrictH1 M K v) ^ 2) = gradNorm v ^ 2 := by
  have hV := memSobolev_fn v
  have h := sobolevSeminorm_rpow_eq_sum (p := 2) ENNReal.ofNat_ne_top
    M.Kopens_le M.pairwise_disjoint_K M.ae_eq_iUnion_K hV
  simp only [ENNReal.toReal_ofNat, ← Nat.cast_ofNat (R := ℝ) (n := 2), ENNReal.rpow_natCast] at h
  have he := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_sum (fun i _ => ENNReal.pow_ne_top
    (hV.mono_set (M.Kopens_le i)).sobolevSeminorm_ne_top)] at he
  have hS : poissonTriangleDerivativeSq D 1 (fn v) =
      ∑ i, poissonTriangleDerivativeSq (M.Kopens i) 1 (fn v) := by
    simpa only [poissonTriangleDerivativeSq, ENNReal.toReal_pow] using he
  rw [← poissonTriangleDerivativeSq_one, hS]
  refine Finset.sum_congr rfl fun K _ => ?_
  rw [← poissonTriangleDerivativeSq_one]
  unfold poissonTriangleDerivativeSq triangulationRestrictH1
  rw [sobolevSeminorm_congr_ae (fn_restrictL (M.Kopens_le K) v)]

set_option maxHeartbeats 1800000 in
-- Group the incidences by their actual assembled nodes and use the minimum angle bound.
/-- A common minimum angle bounds the total overlap of the physical
vertex-patch energies with a constant independent of the mesh size. -/
theorem poissonTriangleVertexPatchEnergy_sum_le {θ : ℝ}
    (hθ : 0 < θ) (hθ' : θ ≤ Real.pi / 3)
    (hangle : ∀ K : M.elems, θ ≤ poissonTriangleMinAngle (poissonTriangleSimplex M K))
    (v : H[D]) :
    (∑ K, poissonTriangleVertexPatchEnergy M v K) ≤
      (3 * (4 * Real.pi / Real.sin θ)) * gradNorm v ^ 2 := by
  classical
  let I := M.elems × Fin 3
  let node (s : I) := triangleGlobalNode M (conformingTriangleP1 M).node s.1 s.2
  let g (K : M.elems) := gradNorm (triangulationRestrictH1 M K v) ^ 2
  have hsum : (∑ K, poissonTriangleVertexPatchEnergy M v K) =
      ∑ s : I, ∑ t : I, if node s = node t then g t.1 else 0 := by
    simp only [poissonTriangleVertexPatchEnergy, Fintype.sum_prod_type, I, node, g]
  rw [hsum, Finset.sum_comm]
  have hi (t : I) : (∑ s : I, if node s = node t then g t.1 else 0) =
      poissonNodeIncidence (triangleGlobalNode M (conformingTriangleP1 M).node)
        (node t) * g t.1 := by
    unfold poissonNodeIncidence
    simp only [Fintype.sum_prod_type, I, Finset.sum_mul, node]
    exact Finset.sum_congr rfl fun K _ =>
      Finset.sum_congr rfl fun a _ => by split_ifs <;> simp
  simp only [hi]
  calc
    _ ≤ ∑ t : I, (4 * Real.pi / Real.sin θ) * g t.1 :=
      Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_right
        (poissonP1NodeIncidence_le_of_minAngle M hθ hθ' hangle (node t)) (sq_nonneg _)
    _ = (3 * (4 * Real.pi / Real.sin θ)) * ∑ K, g K := by
      simp only [Fintype.sum_prod_type, I, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        Nat.cast_ofNat, nsmul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun K _ => by ring
    _ = _ := by rw [poissonTriangle_gradNorm_sq_sum M v]

set_option maxHeartbeats 2000000 in
-- Sum the unit-free local norms of one common physical interpolant.
/-- The local volume and arclength estimates for the actual averaging
interpolant imply the weighted approximation property. The minimum-angle
condition supplies the bounded patch overlap. -/
theorem poissonTriangleP1WeightedApproximation_of_localBounds
    (hI : M.InteriorEdgesSubset) (hreg : interior (closure (D : Set V)) = (D : Set V))
    {θ C : ℝ} (hθ : 0 < θ) (hθ' : θ ≤ Real.pi / 3)
    (hangle : ∀ K : M.elems, θ ≤ poissonTriangleMinAngle (poissonTriangleSimplex M K))
    (hC : 0 ≤ C)
    (hlocal : ∀ v : H[D], M.traceL 2 p₂ v = 0 →
      let e := v - (poissonTriangleP1AveragingInterpolant M v : H[D])
      ∀ K : M.elems,
        ‖weakDeriv (triangulationRestrictH1 M K e) 0‖ ≤
          C * poissonTriangleSize (poissonTriangleSimplex M K) *
            Real.sqrt (poissonTriangleVertexPatchEnergy M v K) ∧
        ∀ a : Fin 3, ‖poissonTriangleIncidenceTraceL M K a e‖ ≤
          C * Real.sqrt (poissonTriangleIncidenceLength M K a) *
            Real.sqrt (poissonTriangleVertexPatchEnergy M v K)) :
    PoissonTriangleP1WeightedApproximation M
      (2 * C * Real.sqrt (3 * (4 * Real.pi / Real.sin θ))) := by
  intro v hv
  let w : poissonTriangleP1ClosedTestSpace M :=
    ⟨_, poissonTriangleP1AveragingInterpolant_mem_closed M hI hreg v⟩
  refine ⟨w, ?_⟩
  let e := v - (w : H[D])
  let G (K : M.elems) := poissonTriangleVertexPatchEnergy M v K
  let J := 3 * (4 * Real.pi / Real.sin θ)
  have hJ : 0 ≤ J := by
    dsimp only [J]
    have hs := Real.sin_pos_of_pos_of_lt_pi hθ (hθ'.trans_lt (by linarith [Real.pi_pos]))
    positivity
  change poissonTriangleWeightedDefectSq M e ≤ (2 * C * Real.sqrt J * gradNorm v) ^ 2
  calc
    _ ≤ ∑ K, 4 * C ^ 2 * G K := by
      unfold poissonTriangleWeightedDefectSq
      refine Finset.sum_le_sum fun K _ => ?_
      have hK := hlocal v hv K
      have hvK : ‖weakDeriv (triangulationRestrictH1 M K e) 0‖ /
          poissonTriangleSize (poissonTriangleSimplex M K) ≤ C * Real.sqrt (G K) := by
        apply (div_le_iff₀ (poissonTriangleCellSize_pos M K)).2
        exact hK.1.trans_eq (by ring)
      have heK (a : Fin 3) : ‖poissonTriangleIncidenceTraceL M K a e‖ /
          Real.sqrt (poissonTriangleIncidenceLength M K a) ≤ C * Real.sqrt (G K) := by
        apply (div_le_iff₀ (Real.sqrt_pos.2 (poissonTriangleIncidenceLength_pos M K a))).2
        exact (hK.2 a).trans_eq (by ring)
      have hV₀ : 0 ≤ ‖weakDeriv (triangulationRestrictH1 M K e) 0‖ /
          poissonTriangleSize (poissonTriangleSimplex M K) :=
        div_nonneg (norm_nonneg _) (poissonTriangleCellSize_pos M K).le
      have hG : 0 ≤ G K := poissonTriangleVertexPatchEnergy_nonneg M v K
      refine (add_le_add (pow_le_pow_left₀ hV₀ hvK 2)
        (Finset.sum_le_sum fun a _ => pow_le_pow_left₀ (by positivity) (heK a) 2)).trans_eq ?_
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_ofNat, mul_pow, Real.sq_sqrt hG]
      ring
    _ = (4 * C ^ 2) * ∑ K, G K := (Finset.mul_sum _ _ _).symm
    _ ≤ (4 * C ^ 2) * (J * gradNorm v ^ 2) :=
      mul_le_mul_of_nonneg_left (poissonTriangleVertexPatchEnergy_sum_le M hθ hθ' hangle v)
        (mul_nonneg (by norm_num) (pow_nonneg hC 2))
    _ = _ := by rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hJ]; ring

end
end ElmanSilvesterWathen.Chapter01
