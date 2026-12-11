/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.RectangularAveragingGradient
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.RectangleSideTraceBounds

/-!
# Elman, Silvester and Wathen, Chapter 1: Weak side means and nodal discrepancies on rectangles

Local smooth density extends the side mean estimates to physical $H^1$ functions. The two incidences
of an interior side use the same arclength trace. A side chain then gives the local nodal
discrepancy used in [elman2014finite], Lemma 1.26.
-/

open EuclideanSpace MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped ENNReal RealInnerProductSpace

namespace ElmanSilvesterWathen.Chapter01

noncomputable section

local notation "V" => FlowSpace 2
local notation "H[" Ω "]" => SobolevEuclidean 2 1 2 Ω
local notation "μ[" Ω "]" => volume.restrict (Ω : Set V)
local notation "Basis2" => OrthonormalBasis.toBasis (basisFun (Fin 2) ℝ)

private def integralL2 (μ : Measure V) [IsFiniteMeasure μ] : Lp ℝ 2 μ →L[ℝ] ℝ :=
  innerSL ℝ (Lp.const 2 μ 1)

private theorem integralL2_apply (μ : Measure V) [IsFiniteMeasure μ] (f : Lp ℝ 2 μ) :
    integralL2 μ f = ∫ x, f x ∂μ := by
  rw [integralL2, innerSL_apply_apply, L2.inner_eq_integral_mul]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_const (p := 2) (μ := μ) (c := (1 : ℝ))] with x hx
  rw [hx, Function.const_apply, one_mul]

variable {Ω : Opens V} {I : Type*}
  (M : PoissonRectangleQ1Mesh Ω I) (R : PoissonRectangleSideRefinement M)

/-- The mean of the actual Sobolev trace along a physical rectangle side. -/
def poissonRectangleSideMean (e : I × Fin 4) (u : H[Ω]) : ℝ :=
  let P := poissonRectangleSideEndpoints M e
  (∫ x, poissonRectangleSideTrace M R e u x ∂poissonRectangleSideMeasure M e) / ‖P.2 - P.1‖

private theorem cellMean_continuous (T : PoissonRectangle) :
    Continuous (fun w : H[T.cell] => poissonRectangleCellMean T (fn w)) := by
  let : IsFiniteMeasure μ[T.cell] := isFiniteMeasure_restrict.mpr
    (Metric.isBounded_closedBall.subset
      (EuclideanSpace.rect_subset_closedBall _ _ _ _)).measure_lt_top.ne
  let F := fnL ℝ Basis2 1 2 T.cell volume
  have hc := ((integralL2 μ[T.cell]).continuous.comp F.continuous).div_const (T.width * T.height)
  simpa only [F, Function.comp_apply, integralL2_apply, fnL_apply,
    poissonRectangleCellMean] using hc

set_option maxHeartbeats 1000000 in
-- Passing to the limit uses two distinct Sobolev derivative indices.
/-- For a physical Sobolev function, the difference between the trace mean
and the cell mean is controlled by the local gradient and the cell aspect ratio. -/
theorem poissonRectangle_sideMean_sub_cellMean_le_weak (e : I × Fin 4) (u : H[Ω]) :
    ‖poissonRectangleSideMean M R e u - poissonRectangleCellMean (M.cells e.1) (fn u)‖ ≤
      Real.sqrt (M.cells e.1).aspect * gradNorm (poissonRectangleRestrictH1 M e.1 u) := by
  let T := M.cells e.1
  let w := poissonRectangleRestrictH1 M e.1 u
  let : IsFiniteMeasure (poissonRectangleSideMeasure M e) :=
    isFiniteMeasure_edgeMeasure _ _
  let S := poissonRectangleCellSideTraceL M R e
  let P := poissonRectangleSideEndpoints M e
  let length := ‖P.2 - P.1‖
  let D := weakDerivL ℝ Basis2 1 2 T.cell volume (MultiIndexLE.single (![1, 0, 1, 0] e.2))
  let sideMean (v : H[T.cell]) := (∫ x, S v x ∂poissonRectangleSideMeasure M e) / length
  have hside : Continuous sideMean := by
    have hc := ((integralL2 (poissonRectangleSideMeasure M e)).continuous.comp
      S.continuous).div_const length
    simpa only [sideMean, Function.comp_apply, integralL2_apply] using hc
  have hD : SobolevEuclidean.HasSmoothDensity 2 2 T.cell :=
    (T.isSobolevExtensionDomainAll.isSobolevExtensionDomain 2).hasSmoothDensity ENNReal.ofNat_ne_top
  obtain ⟨f, hf, _, z, hz, hlim⟩ := hD.exists_seq_contDiff_one w
  have hlhs := ((hside.sub (cellMean_continuous T)).norm.tendsto w).comp hlim
  have hnorm_cont : Continuous (fun v : H[T.cell] => Real.sqrt T.aspect * ‖D v‖) :=
    continuous_const.mul D.continuous.norm
  have hrhs := (hnorm_cont.tendsto w).comp hlim
  have hbound :
      ‖sideMean w - poissonRectangleCellMean T (fn w)‖ ≤ Real.sqrt T.aspect * ‖D w‖ := by
    refine le_of_tendsto_of_tendsto' hlhs hrhs ?_
    intro n
    have htrace := poissonRectangleCellSideTraceL_ae_eq_of_representative M R e (z n)
      (hf n).continuous (hz n)
    have hpartial := Elliptic.weakDeriv_single_ae_eq_fderiv_of_contDiffOn T.cell
      (hf n).contDiffOn (hz n) (![1, 0, 1, 0] e.2)
    have hnorm : ‖D (z n)‖ = Real.sqrt (∫ x in (T.cell : Set V),
        (fderiv ℝ (f n) x (EuclideanSpace.single (![1, 0, 1, 0] e.2) 1)) ^ 2) := by
      refine (Real.sqrt_sq (norm_nonneg _)).symm.trans (congrArg Real.sqrt ?_)
      change ‖weakDeriv (z n) (MultiIndexLE.single (![1, 0, 1, 0] e.2))‖ ^ 2 = _
      rw [← real_inner_self_eq_norm_sq, L2.inner_eq_integral_mul]
      exact integral_congr_ae ((hpartial.mul hpartial).mono (fun _ h => by simpa [pow_two] using h))
    change ‖sideMean (z n) - poissonRectangleCellMean T (fn (z n))‖ ≤
      Real.sqrt T.aspect * ‖D (z n)‖
    rw [hnorm]
    change ‖(∫ x, S (z n) x ∂poissonRectangleSideMeasure M e) / length - _‖ ≤ _
    rw [integral_congr_ae htrace, poissonRectangleCellMean, integral_congr_ae (hz n)]
    exact poissonRectangle_sideMean_sub_cellMean_le T e.2 (hf n)
  have hside_eq : sideMean w = poissonRectangleSideMean M R e u := by
    dsimp only [sideMean, S, w, poissonRectangleSideMean, length, P]
    rw [← poissonRectangleSideTraceL_eq_cellSideTraceL M R e u]
    exact congrArg (· / _) (integral_congr_ae (poissonRectangleSideTraceL_ae_eq M R e u))
  have hcell_eq : poissonRectangleCellMean T (fn w) = poissonRectangleCellMean T (fn u) :=
    congrArg (· / (T.width * T.height)) (integral_congr_ae (fn_restrictL (M.cell_le e.1) u))
  rw [← hside_eq, ← hcell_eq]
  exact hbound.trans (mul_le_mul_of_nonneg_left (norm_weakDeriv_single_le_gradNorm w _)
    (Real.sqrt_nonneg _))

set_option maxHeartbeats 600000 in
-- Partner incidences have equal arclength measures and trace classes.
/-- The two incidences of an interior side have the same physical trace mean. -/
theorem poissonRectangleSideMean_partner_eq (hI : M.triangulation.InteriorEdgesSubset)
    (e : I × Fin 4) (he : ¬ poissonRectangleIsBoundarySide M R e) (u : H[Ω]) :
    poissonRectangleSideMean M R (poissonRectanglePartner M R e he) u =
      poissonRectangleSideMean M R e u := by
  let e' := poissonRectanglePartner M R e he
  have h := (poissonRectanglePartner_endpoints M R e he).1
  have hμ : poissonRectangleSideMeasure M e' = poissonRectangleSideMeasure M e := by
    change edgeMeasure (poissonRectangleSideEndpoints M e').1
        (poissonRectangleSideEndpoints M e').2 =
      edgeMeasure (poissonRectangleSideEndpoints M e).1 (poissonRectangleSideEndpoints M e).2
    rw [h]
  change poissonRectangleSideMean M R e' u = _
  unfold poissonRectangleSideMean
  dsimp only
  rw [h, hμ, integral_congr_ae (poissonRectangleSideTrace_partner_ae_eq M R hI e he u).symm]

/-- The weak cell means of neighboring rectangles differ by at most the
sum of their side-to-cell mean bounds. -/
theorem poissonRectangle_neighbor_cellMean_le_weak (hI : M.triangulation.InteriorEdgesSubset)
    (e : I × Fin 4) (he : ¬ poissonRectangleIsBoundarySide M R e) (u : H[Ω]) :
    let e' := poissonRectanglePartner M R e he
    ‖poissonRectangleCellMean (M.cells e.1) (fn u) -
      poissonRectangleCellMean (M.cells e'.1) (fn u)‖ ≤
      Real.sqrt (M.cells e.1).aspect * gradNorm (poissonRectangleRestrictH1 M e.1 u) +
      Real.sqrt (M.cells e'.1).aspect * gradNorm (poissonRectangleRestrictH1 M e'.1 u) := by
  let e' := poissonRectanglePartner M R e he
  let left := poissonRectangleCellMean (M.cells e.1) (fn u)
  let right := poissonRectangleCellMean (M.cells e'.1) (fn u)
  let mean := poissonRectangleSideMean M R e u
  have hL := poissonRectangle_sideMean_sub_cellMean_le_weak M R e u
  have hR := poissonRectangle_sideMean_sub_cellMean_le_weak M R e' u
  rw [poissonRectangleSideMean_partner_eq M R hI e he u] at hR
  have h := dist_triangle left mean right
  simp only [dist_eq_norm, norm_sub_rev left mean] at h
  exact h.trans (add_le_add hL hR)

/-- The restriction of a homogeneous boundary trace to each selected exterior
side is zero for the side's physical arclength measure. -/
theorem poissonRectangleSideTrace_ae_eq_zero_of_boundaryTrace_eq_zero
    (hI : M.triangulation.InteriorEdgesSubset) (sides : Finset (I × Fin 4)) (u : H[Ω])
    (hu : poissonBoundaryTrace (M.triangulation.traceFamily hI) (M.essentialSides sides) u = 0)
    (e : I × Fin 4) (he : e ∈ sides) (hexterior : poissonRectangleIsBoundarySide M R e) :
    poissonRectangleSideTrace M R e u =ᵐ[poissonRectangleSideMeasure M e] 0 := by
  let t := (R.side e).val
  have he' : M.triangulation.IsBoundaryEdge t.1 t.2 := hexterior
  have hle : poissonRectangleSideMeasure M e ≤ M.triangulation.boundaryMeasure := by
    rw [← poissonRectangleSideMeasure_eq_triangleEdge M R e]
    exact M.triangulation.edgeMeasure_le_boundaryMeasure he'
  have hside : ∀ᵐ x ∂poissonRectangleSideMeasure M e, x ∈ M.essentialSides sides := by
    refine (ae_mem_segment _ _).mono fun x hx => ?_
    exact Set.mem_iUnion₂.mpr ⟨e, he, hx⟩
  have hrestrict : poissonRectangleSideMeasure M e ≤
      M.triangulation.boundaryMeasure.restrict (M.essentialSides sides) := by
    calc
      _ = (poissonRectangleSideMeasure M e).restrict (M.essentialSides sides) :=
        (Measure.restrict_eq_self_of_ae_mem hside).symm
      _ ≤ _ := Measure.restrict_mono le_rfl hle
  have hglobal := (poissonBoundaryTrace_ae_eq (M.triangulation.traceFamily hI)
    (M.essentialSides sides) u).filter_mono (ae_mono hrestrict)
  rw [hu, Triangulation.traceFamily_traceL] at hglobal
  have hlocal := M.triangulation.traceL_ae_eq_triangle ENNReal.ofNat_ne_top he' u
  change _ =ᵐ[edgeMeasure (t.1.val t.2) (t.1.val (t.2 + 1))] _ at hlocal
  rw [show edgeMeasure (t.1.val t.2) (t.1.val (t.2 + 1)) = poissonRectangleSideMeasure M e
    from poissonRectangleSideMeasure_eq_triangleEdge M R e] at hlocal
  have hzero : ((0 : Lp ℝ 2 (M.triangulation.boundaryMeasure.restrict
      (M.essentialSides sides))) : V → ℝ) =ᵐ[poissonRectangleSideMeasure M e] 0 :=
    (Lp.coeFn_zero ℝ 2 _).filter_mono (ae_mono hrestrict)
  exact hlocal.symm.trans (hglobal.symm.trans hzero)

/-- A physical cell mean adjacent to a zero-trace side is controlled by the
local gradient and the cell aspect ratio. -/
theorem poissonRectangle_cellMean_le_of_zero_sideTrace (e : I × Fin 4) (u : H[Ω])
    (hu : poissonRectangleSideTrace M R e u =ᵐ[poissonRectangleSideMeasure M e] 0) :
    ‖poissonRectangleCellMean (M.cells e.1) (fn u)‖ ≤
      Real.sqrt (M.cells e.1).aspect * gradNorm (poissonRectangleRestrictH1 M e.1 u) := by
  have hmean : poissonRectangleSideMean M R e u = 0 := by
    unfold poissonRectangleSideMean
    dsimp only
    rw [integral_congr_ae hu]
    simp
  simpa only [hmean, zero_sub, norm_neg] using
    poissonRectangle_sideMean_sub_cellMean_le_weak M R e u

section VertexPatch

variable [Fintype I]

/-- On any selection of exterior Dirichlet sides, an averaging side chain
gives the physical nodal discrepancy estimate at its starting vertex. -/
theorem poissonRectangleAveragingData_nodal_patch_bound_weak_of_sideChain
    (hI : M.triangulation.InteriorEdgesSubset) (sides : Finset (I × Fin 4))
    (hexterior : ∀ e ∈ sides, poissonRectangleIsBoundarySide M R e) (u : H[Ω])
    (hu : poissonBoundaryTrace (M.triangulation.traceFamily hI) (M.essentialSides sides) u = 0)
    (i : I) (a : Fin 4) (hchain : PoissonRectangleAveragingSideChain M R sides i a) {ρ : ℝ}
    (ha : ∀ j ∈ poissonRectangleVertexPatch M i, (M.cells j).aspect ≤ ρ) :
    ‖poissonRectangleAveragingData M sides (fn u) ((M.cells i).vertex a) -
      poissonRectangleCellMean (M.cells i) (fn u)‖ ≤
      7 * Real.sqrt ρ * Real.sqrt (∑ j ∈ poissonRectangleVertexPatch M i,
        gradNorm (poissonRectangleRestrictH1 M j u) ^ 2) := by
  refine poissonRectangleAveragingData_nodal_patch_bound_of_sideBounds M R sides (fn u) i a hchain ρ
    (fun j => gradNorm (poissonRectangleRestrictH1 M j u)) (fun _ => gradNorm_nonneg _) ?_ ?_
  · intro e he hl hr
    rw [mul_add]
    refine (poissonRectangle_neighbor_cellMean_le_weak M R hI e he u).trans (add_le_add ?_ ?_)
    · exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (ha _ hl)) (gradNorm_nonneg _)
    · exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (ha _ hr)) (gradNorm_nonneg _)
  · intro e he hpatch
    have hzero := poissonRectangleSideTrace_ae_eq_zero_of_boundaryTrace_eq_zero M R hI sides u hu
      e he (hexterior e he)
    exact (poissonRectangle_cellMean_le_of_zero_sideTrace M R e u hzero).trans
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (ha _ hpatch)) (gradNorm_nonneg _))

/-- For arbitrary physical H¹ data with homogeneous full Dirichlet trace,
each coefficient of the incident-cell averaging interpolant differs from
the cell mean by at most seven times the square root of the patch aspect
cap times the physical patch gradient norm. -/
theorem poissonRectangleAveragingData_nodal_patch_bound_weak
    (hI : M.triangulation.InteriorEdgesSubset) (u : H[Ω])
    (hu : poissonBoundaryTrace (M.triangulation.traceFamily hI)
      (M.essentialSides (poissonRectangleDirichletSides M R)) u = 0)
    (i : I) (a : Fin 4) {ρ : ℝ}
    (ha : ∀ j ∈ poissonRectangleVertexPatch M i, (M.cells j).aspect ≤ ρ) :
    ‖poissonRectangleAveragingData M (poissonRectangleDirichletSides M R)
        (fn u) ((M.cells i).vertex a) - poissonRectangleCellMean (M.cells i) (fn u)‖ ≤
      7 * Real.sqrt ρ * Real.sqrt (∑ j ∈ poissonRectangleVertexPatch M i,
        gradNorm (poissonRectangleRestrictH1 M j u) ^ 2) := by
  classical
  exact poissonRectangleAveragingData_nodal_patch_bound_weak_of_sideChain M R hI
    (poissonRectangleDirichletSides M R) (fun _ he => (Finset.mem_filter.mp he).2) u hu i a
    (poissonRectangleAveragingSideChain_fullDirichlet M R i a) ha

/-- The incident-cell averaging interpolant is a homogeneous conforming Q₁
test, and its glued representative satisfies all local coefficient bounds. -/
theorem poissonRectangleAveragingInterpolant_fullDirichlet_spec
    (hI : M.triangulation.InteriorEdgesSubset) (u : H[Ω])
    (hu : poissonBoundaryTrace (M.triangulation.traceFamily hI)
      (M.essentialSides (poissonRectangleDirichletSides M R)) u = 0) :
    let sides := poissonRectangleDirichletSides M R
    let d := poissonRectangleAveragingData M sides (fn u)
    poissonRectangleAveragingInterpolant M sides (fn u) ∈
        M.q1TestSpace (M.triangulation.traceFamily hI) sides ∧
      (fn (poissonRectangleAveragingInterpolant M sides (fn u)) =ᵐ[μ[Ω]] M.glued d) ∧
      ∀ (i : I) (a : Fin 4) (ρ : ℝ),
        (∀ j ∈ poissonRectangleVertexPatch M i, (M.cells j).aspect ≤ ρ) →
        ‖M.glued d ((M.cells i).vertex a) - poissonRectangleCellMean (M.cells i) (fn u)‖ ≤
          7 * Real.sqrt ρ * Real.sqrt (∑ j ∈ poissonRectangleVertexPatch M i,
            gradNorm (poissonRectangleRestrictH1 M j u) ^ 2) := by
  refine ⟨poissonRectangleAveragingInterpolant_mem_testSpace M _ _ _, M.fn_q1Interp _, ?_⟩
  intro i a ρ ha
  rw [M.glued_vertex]
  exact poissonRectangleAveragingData_nodal_patch_bound_weak M R hI u hu i a ha

omit [Fintype I] in
/-- The same mixed-trace averaging interpolant satisfies a uniform gradient
bound for arbitrary physical Sobolev data. -/
theorem poissonRectangleAveragingInterpolant_gradNorm_le_weak_of_sideChains [Finite I]
    (hI : M.triangulation.InteriorEdgesSubset) (sides : Finset (I × Fin 4))
    (hexterior : ∀ e ∈ sides, poissonRectangleIsBoundarySide M R e)
    (hchain : ∀ i a, PoissonRectangleAveragingSideChain M R sides i a)
    (u : H[Ω])
    (hu : poissonBoundaryTrace (M.triangulation.traceFamily hI) (M.essentialSides sides) u = 0)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (ha : ∀ i, (M.cells i).aspect ≤ ρ) :
    gradNorm (poissonRectangleAveragingInterpolant M sides (fn u)) ≤ 112 * ρ * gradNorm u := by
  let := Fintype.ofFinite I
  exact poissonRectangle_q1Interp_gradNorm_le_of_nodal_patch_bound M u
    (poissonRectangleAveragingData M sides (fn u))
    (fun i => poissonRectangleCellMean (M.cells i) (fn u)) hρ ha
      (fun i a => poissonRectangleAveragingData_nodal_patch_bound_weak_of_sideChain
        M R hI sides hexterior u hu i a (hchain i a) (fun j _ => ha j))


end VertexPatch
end
end ElmanSilvesterWathen.Chapter01
