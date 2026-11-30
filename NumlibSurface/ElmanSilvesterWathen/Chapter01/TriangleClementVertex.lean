/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter01.TriangleClementLocal
import Numlib.Analysis.Sobolev.Boundary.Polygon.TriangleVertexPaths

/-!
# Elman, Silvester and Wathen, Chapter 1: Local triangular averaging estimates along physical vertex paths

The trace mean agrees across a shared edge and vanishes on a boundary edge for homogeneous data.
Comparing it with the cell means and summing along a simple path bounds the nodal discrepancy in the
averaging interpolant. This material accompanies Chapter 1 of [elman2014finite].
-/

namespace ElmanSilvesterWathen.Chapter01

open Chapter06 EuclideanSpace MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped ENNReal InnerProductSpace

noncomputable section

local notation "V" => FlowSpace 2
local notation "H[" D "]" => SobolevEuclidean 2 1 2 D
local notation "p₂" => ENNReal.ofNat_ne_top (n := 2)

variable {D : Opens V} (M : Triangulation D)

local notation "σ[" K "," a "]" => poissonTriangleIncidenceMeasure M K a
local notation "ℓ[" K "," a "]" => poissonTriangleIncidenceLength M K a

/-- The mean of the physical weak trace with respect to arclength on one edge. -/
def poissonTriangleIncidenceMean (K : M.elems) (a : Fin 3) (v : H[D]) : ℝ :=
  (∫ x, poissonTriangleIncidenceTraceL M K a v x ∂σ[K,a]) / ℓ[K,a]

/-- A centered edge norm controls the difference between the physical edge
mean and the centering constant. -/
theorem poissonTriangleIncidenceMean_sub_le (K : M.elems) (a : Fin 3) (v : H[D]) (c : ℝ) :
    |poissonTriangleIncidenceMean M K a v - c| ≤
      ‖poissonTriangleIncidenceTraceL M K a v - poissonTriangleEdgeConstant M K a c‖ /
        Real.sqrt ℓ[K,a] := by
  let w := poissonTriangleIncidenceTraceL M K a v
  let z := poissonTriangleEdgeConstant M K a c
  let o := Lp.const 2 σ[K,a] (1 : ℝ)
  have hm := poissonTriangleIncidenceMeasure_real_univ M K a
  have hℓ := poissonTriangleIncidenceLength_pos M K a
  have hi : ⟪o, w - z⟫_ℝ = (∫ x, w x ∂σ[K,a]) - ℓ[K,a] * c := by
    rw [L2.inner_eq_integral_mul]
    calc
      _ = ∫ x, w x - c ∂σ[K,a] := by
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_const 2 σ[K,a] (1 : ℝ), Lp.coeFn_sub w z,
          Lp.coeFn_const 2 σ[K,a] c] with x ho hz hc
        change o x = 1 at ho
        change z x = c at hc
        rw [ho, hz, Pi.sub_apply, hc, one_mul]
      _ = _ := by
        rw [integral_sub ((Lp.memLp w).integrable (by norm_num)) (integrable_const _),
          integral_const, hm, smul_eq_mul]
  have ho : ‖o‖ ≤ Real.sqrt ℓ[K,a] := by
    simpa only [norm_one, one_mul, hm, Real.sqrt_eq_rpow, ENNReal.toReal_ofNat]
      using (Lp.norm_const_le (p := 2) (μ := σ[K,a]) (c := (1 : ℝ)))
  rw [poissonTriangleIncidenceMean, div_sub' hℓ.ne', ← hi, abs_div, abs_of_pos hℓ]
  calc
    _ ≤ (Real.sqrt ℓ[K,a] * ‖w - z‖) / ℓ[K,a] :=
      (div_le_div_iff_of_pos_right hℓ).2 <|
        (abs_real_inner_le_norm o (w - z)).trans (mul_le_mul_of_nonneg_right ho (norm_nonneg _))
    _ = _ := by
      apply (div_eq_div_iff hℓ.ne' (Real.sqrt_pos.2 hℓ).ne').2
      rw [mul_right_comm, Real.mul_self_sqrt hℓ.le, mul_comm]

/-- Partner incidences use the same physical weak trace mean. -/
theorem poissonTriangleIncidenceMean_partner (hI : M.InteriorEdgesSubset)
    {K L : M.elems} {a b : Fin 3} (h : M.IsPartner K a L b) (v : H[D]) :
    poissonTriangleIncidenceMean M K a v = poissonTriangleIncidenceMean M L b v := by
  have hm : σ[L,b] = σ[K,a] := h.edgeMeasure_eq
  have hℓ : ℓ[L,b] = ℓ[K,a] := by
    rw [← poissonTriangleIncidenceMeasure_real_univ,
      ← poissonTriangleIncidenceMeasure_real_univ, hm]
  let f : V → ℝ := poissonTriangleIncidenceTraceL M L b v
  have hL : f =ᵐ[σ[L,b]] (M.elemTraceL 2 p₂ L v : V → ℝ) :=
    poissonTriangleIncidenceTraceL_ae_eq M L b v
  rw [hm] at hL
  have htrace := (poissonTriangleIncidenceTraceL_ae_eq M K a v).trans
    ((M.traceL_partner_ae_eq hI p₂ h v).trans hL.symm)
  change (∫ x, poissonTriangleIncidenceTraceL M K a v x ∂σ[K,a]) / ℓ[K,a] =
    (∫ x, f x ∂σ[L,b]) / ℓ[L,b]
  rw [hℓ, hm, integral_congr_ae htrace]

/-- The incidence trace on a boundary edge is zero when the full glued trace
is zero. -/
theorem poissonTriangleIncidenceTraceL_eq_zero_of_boundary {K : M.elems} {a : Fin 3}
    (h : M.IsBoundaryEdge K a) (v : H[D]) (hv : M.traceL 2 p₂ v = 0) :
    poissonTriangleIncidenceTraceL M K a v = 0 := by
  apply Lp.eq_zero_iff_ae_eq_zero.mpr
  refine (poissonTriangleIncidenceTraceL_ae_eq M K a v).trans
    ((M.traceL_ae_eq_triangle p₂ h v).symm.trans ?_)
  rw [hv]
  exact (Lp.coeFn_zero ℝ 2 _).filter_mono (ae_mono (M.edgeMeasure_le_boundaryMeasure h))

private theorem incidenceMean_eq_zero_of_boundary {K : M.elems} {a : Fin 3}
    (h : M.IsBoundaryEdge K a) (v : H[D]) (hv : M.traceL 2 p₂ v = 0) :
    poissonTriangleIncidenceMean M K a v = 0 := by
  unfold poissonTriangleIncidenceMean
  rw [poissonTriangleIncidenceTraceL_eq_zero_of_boundary M h v hv,
    integral_congr_ae (Lp.coeFn_zero ℝ 2 _)]
  simp

private theorem p1Node_val (K : M.elems) (a : Fin 3) :
    (triangleGlobalNode M (conformingTriangleP1 M).node K a).val = K.val a :=
  M.affine_referenceTriangleVertex K a

private theorem vertexStar_card_le {θ : ℝ} (hθ : 0 < θ) (hθ' : θ ≤ Real.pi / 3)
    (hangle : ∀ K : M.elems, θ ≤ poissonTriangleMinAngle (poissonTriangleSimplex M K))
    (K : M.elems) (i : Fin 3) :
    (Fintype.card (M.VertexStar (K.val i)) : ℝ) ≤ 4 * Real.pi / Real.sin θ := by
  classical
  let node := triangleGlobalNode M (conformingTriangleP1 M).node
  let v := node K i
  let f (L : M.VertexStar (K.val i)) : {p : M.elems × Fin 3 // node p.1 p.2 = v} :=
    ⟨(L.val, L.property.choose), Subtype.ext
      ((p1Node_val M _ _).trans (L.property.choose_spec.trans (p1Node_val M K i).symm))⟩
  have hf : Function.Injective f := fun _ _ h =>
    Subtype.ext (congrArg (fun p => p.val.1) h)
  calc
    _ ≤ (Fintype.card {p : M.elems × Fin 3 // node p.1 p.2 = v} : ℝ) := by
      exact_mod_cast Fintype.card_le_of_injective f hf
    _ = poissonNodeIncidence node v := by
      unfold poissonNodeIncidence
      rw [Fintype.card_subtype, ← Finset.sum_boole, Fintype.sum_prod_type]
    _ ≤ _ := poissonP1NodeIncidence_le_of_minAngle M hθ hθ' hangle v

private theorem dist_le_walk_length_mul {X : Type*} {S : SimpleGraph X}
    {Y : Type*} [PseudoMetricSpace Y] (f : X → Y) {B : ℝ}
    (h : ∀ ⦃x y⦄, S.Adj x y → dist (f x) (f y) ≤ B)
    {x y : X} (p : S.Walk x y) : dist (f x) (f y) ≤ p.length * B := by
  induction p with
  | nil => simp
  | cons e q ih =>
    rw [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    exact (dist_triangle _ _ _).trans ((add_le_add (h e) ih).trans_eq (add_comm _ _))

set_option maxHeartbeats 1300000 in
-- The path argument elaborates the dependent arclength and Sobolev spaces together.
/-- Centered physical edge estimates give all nodal discrepancies of the
incident-cell averaging interpolant. Simple paths in the actual vertex star
graph give a path length bounded by the minimum-angle incidence cap. -/
theorem poissonTriangleP1Averaging_nodalBounds
    (hI : M.InteriorEdgesSubset) (hreg : interior (closure (D : Set V)) = (D : Set V))
    (hstar : M.ConnectedVertexStars) {θ C : ℝ} (hθ : 0 < θ) (hθ' : θ ≤ Real.pi / 3)
    (hangle : ∀ K : M.elems, θ ≤ poissonTriangleMinAngle (poissonTriangleSimplex M K))
    (hC : 0 ≤ C) (v : H[D]) (hv : M.traceL 2 p₂ v = 0)
    (hedge : ∀ (K : M.elems) (a : Fin 3),
      ‖poissonTriangleIncidenceTraceL M K a v -
        poissonTriangleEdgeConstant M K a (poissonTriangleCellMean M K v)‖ ≤
      C * Real.sqrt ℓ[K,a] * gradNorm (triangulationRestrictH1 M K v))
    (K : M.elems) (i : Fin 3) :
    |poissonTriangleP1AveragingData M v (K.val i) - poissonTriangleCellMean M K v| ≤
      (2 * (4 * Real.pi / Real.sin θ) + 1) * C *
        Real.sqrt (poissonTriangleVertexPatchEnergy M v K) := by
  classical
  let x := K.val i
  let P := Real.sqrt (poissonTriangleVertexPatchEnergy M v K)
  let N := 4 * Real.pi / Real.sin θ
  let K₀ : M.VertexStar x := ⟨K, mem_range_self i⟩
  let m (L : M.VertexStar x) := poissonTriangleCellMean M L.val v
  have hP : 0 ≤ P := Real.sqrt_nonneg _
  have hN : 0 ≤ N :=
    (Nat.cast_nonneg _).trans (vertexStar_card_le M hθ hθ' hangle K i)
  have hside (L : M.VertexStar x) (a : Fin 3) :
      |poissonTriangleIncidenceMean M L.val a v - m L| ≤ C * P := by
    obtain ⟨b, hb⟩ := L.property
    refine (poissonTriangleIncidenceMean_sub_le M L.val a v (m L)).trans ?_
    have hℓ := Real.sqrt_pos.2 (poissonTriangleIncidenceLength_pos M L.val a)
    apply (div_le_iff₀ hℓ).2
    refine (hedge L.val a).trans ?_
    calc
      _ ≤ C * Real.sqrt ℓ[L.val,a] * P :=
        mul_le_mul_of_nonneg_left
          (poissonTriangle_cellGrad_le_patchEnergy_of_vertex M v K L.val i b hb)
          (by positivity)
      _ = _ := by ring
  have hstep {L Q : M.VertexStar x} (e : (M.vertexStarGraph x).Adj L Q) :
      dist (m L) (m Q) ≤ 2 * C * P := by
    obtain ⟨a, b, he, _⟩ := (M.vertexStarGraph_adj_iff).mp e
    have hmean := poissonTriangleIncidenceMean_partner M hI he v
    calc
      _ ≤ dist (m L) (poissonTriangleIncidenceMean M L.val a v) +
          dist (poissonTriangleIncidenceMean M L.val a v) (m Q) := dist_triangle _ _ _
      _ = |poissonTriangleIncidenceMean M L.val a v - m L| +
          |poissonTriangleIncidenceMean M Q.val b v - m Q| := by
        rw [Real.dist_eq, Real.dist_eq, abs_sub_comm (m L), ← hmean]
      _ ≤ _ := by linarith [hside L a, hside Q b]
  have hpath (L : M.VertexStar x) : dist (m L) (m K₀) ≤ N * (2 * C * P) := by
    obtain ⟨p, hp⟩ := (hstar x L K₀).exists_isPath
    have hcard : (p.length : ℝ) ≤ (Fintype.card (M.VertexStar x) : ℝ) := by
      exact_mod_cast hp.length_lt.le
    exact (dist_le_walk_length_mul m (fun {_ _} e => hstep e) p).trans
      (mul_le_mul_of_nonneg_right
        (hcard.trans (vertexStar_card_le M hθ hθ' hangle K i)) (by positivity))
  by_cases hx : x ∈ frontier (D : Set V)
  · obtain ⟨L, a, hB, _⟩ := M.exists_boundaryEdge_at_vertex hreg (M.vertex_mem_vertices K i) hx
    have hBmean := hside L a
    rw [incidenceMean_eq_zero_of_boundary M hB v hv] at hBmean
    change |poissonTriangleP1AveragingData M v x - m K₀| ≤ _
    rw [show poissonTriangleP1AveragingData M v x = 0 by simp [poissonTriangleP1AveragingData, hx]]
    have ht := dist_triangle (0 : ℝ) (m L) (m K₀)
    rw [Real.dist_eq, Real.dist_eq] at ht
    calc
      _ ≤ _ := ht
      _ ≤ C * P + N * (2 * C * P) := add_le_add hBmean (hpath L)
      _ = _ := by ring
  · let hex : ∃ L : M.elems, ∃ b : Fin 3, L.val b = x := ⟨K, i, rfl⟩
    let L : M.VertexStar x := ⟨hex.choose, hex.choose_spec⟩
    change |poissonTriangleP1AveragingData M v x - m K₀| ≤ _
    rw [show poissonTriangleP1AveragingData M v x = m L by
      unfold poissonTriangleP1AveragingData
      rw [ite_eq_right hx, dite_eq_left hex], ← Real.dist_eq]
    refine (hpath L).trans ?_
    linarith [mul_nonneg hC hP]

end
end ElmanSilvesterWathen.Chapter01
