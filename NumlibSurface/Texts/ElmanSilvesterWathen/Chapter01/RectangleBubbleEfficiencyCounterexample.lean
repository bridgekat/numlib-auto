/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.PoissonRectangleRefinement
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.RectangleBubbleRecovery
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.RectangleBubbleEfficiency
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.RectangleVertexPaths
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.RectangleBoundaryBasics

/-!
# Elman, Silvester and Wathen, Chapter 1: Failure of oscillation-free efficiency

On a single square with homogeneous Dirichlet data the conforming bilinear solution is zero. On the
reference square $(-1,1)^2$, the source $f_n(x,y)=(n+1)((x+1)/2)^n$ has mean one. Its primitive in
the first coordinate is $2((x+1)/2)^{n+1}$ and has squared $L^2$ norm $16/(2n+3)$. Green's formula
on the full Dirichlet trace kernel bounds the load by the norm of this primitive times the test
gradient norm. The solved local estimator continues to detect the fixed volume mean. This material
accompanies Chapter 1 of [elman2014finite].
-/

open Approximation EuclideanSpace MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped ENNReal InnerProductSpace
open ElmanSilvesterWathen.Chapter06

namespace ElmanSilvesterWathen.Chapter01

noncomputable section

local notation "V" => FlowSpace 2
local notation "H[" Ω "]" => SobolevEuclidean 2 1 2 Ω
local notation "μ[" Ω "]" => volume.restrict (Ω : Set V)
local notation "L²[" Ω "]" => Lp ℝ 2 μ[Ω]
local notation "S" => poissonUnitReferenceRectangle
local notation "Ω₀" => poissonUnitReferenceRectangle.cell

private theorem referenceRectangle_linearPart :
    poissonUnitReferenceRectangle.linearPart = ContinuousLinearEquiv.refl ℝ V := by
  ext x j
  rw [PoissonRectangle.linearPart_apply]
  fin_cases j <;> simp [poissonUnitReferenceRectangle]

private theorem referenceRectangle_bounded : Bornology.IsBounded (Ω₀ : Set V) :=
  Metric.isBounded_closedBall.subset (EuclideanSpace.rect_subset_closedBall _ _ _ _)

private theorem integral_referenceRectangle_axis (g : ℝ → ℝ) :
    (∫ x, g (x 0) ∂μ[Ω₀]) = 2 * ∫ t in Ioo (-1 : ℝ) 1, g t := by
  have h := poissonRectangle_integral_separable S g (fun _ => 1)
  have hcenter : poissonUnitReferenceRectangle.center = 0 := rfl
  have hw : poissonUnitReferenceRectangle.width = 2 := rfl
  have hh : poissonUnitReferenceRectangle.height = 2 := rfl
  have hc : (∫ _ : ℝ in Ioo (-1 : ℝ) 1, (1 : ℝ)) = 2 := by
    norm_num [measureReal_def, Real.volume_Ioo]
  simp only [referenceRectangle_linearPart, ContinuousLinearEquiv.refl_symm,
    ContinuousLinearEquiv.refl_apply, hcenter, sub_zero, mul_one, hw, hh, hc] at h
  calc
    _ = (2 * 2 / 4) * ((∫ t in Ioo (-1 : ℝ) 1, g t) * 2) := h
    _ = _ := by ring

private def axisPower (n : ℕ) (t : ℝ) : ℝ := ((t + 1) / 2) ^ n

private theorem integral_axisPower (n : ℕ) :
    (∫ t in Ioo (-1 : ℝ) 1, axisPower n t) = 2 / (n + 1 : ℝ) := by
  let F (t : ℝ) := (2 / (n + 1 : ℝ)) * axisPower (n + 1) t
  have hF (t : ℝ) : HasDerivAt F (axisPower n t) t := by
    have ha : HasDerivAt (fun x : ℝ => (x + 1) / 2) (1 / 2) t :=
      ((hasDerivAt_id t).add_const 1).div_const 2
    apply ((ha.pow (n + 1)).const_mul (2 / (n + 1 : ℝ))).congr_deriv
    simp only [axisPower, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
    have hn : (n + 1 : ℝ) ≠ 0 := by positivity
    field_simp
  have hc : Continuous (axisPower n) := by unfold axisPower; fun_prop
  rw [rectangleReferenceInterval_integral_eq_sub hc hF]
  simp [F, axisPower]

private def boundaryPrimitive (n : ℕ) (x : V) : ℝ := 2 * axisPower (n + 1) (x 0)

private def boundarySource (n : ℕ) (x : V) : ℝ := (n + 1 : ℝ) * axisPower n (x 0)

private theorem boundaryPrimitive_partial (n : ℕ) (x : V) :
    fderiv ℝ (boundaryPrimitive n) x (EuclideanSpace.single 0 1) = boundarySource n x := by
  have hd (t : ℝ) :
      HasDerivAt (fun y : ℝ => 2 * axisPower (n + 1) y) ((n + 1 : ℝ) * axisPower n t) t := by
    have ha : HasDerivAt (fun y : ℝ => (y + 1) / 2) (1 / 2) t :=
      ((hasDerivAt_id t).add_const 1).div_const 2
    apply ((ha.pow (n + 1)).const_mul 2).congr_deriv
    simp only [axisPower, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
    ring
  have h := (hd (x 0)).comp_hasFDerivAt x
    (EuclideanSpace.proj 0 : V →L[ℝ] ℝ).hasFDerivAt
  change HasFDerivAt (boundaryPrimitive n) _ x at h
  rw [h.fderiv]
  simp [boundarySource, EuclideanSpace.single]

private theorem integral_boundarySource (n : ℕ) :
    (∫ x, boundarySource n x ∂μ[Ω₀]) = 4 := by
  rw [show (boundarySource n) = (fun x : V => (n + 1 : ℝ) * axisPower n (x 0)) from rfl,
    integral_const_mul, integral_referenceRectangle_axis, integral_axisPower]
  have hn : (n + 1 : ℝ) ≠ 0 := by positivity
  field_simp
  ring

private theorem integral_boundaryPrimitive_sq (n : ℕ) :
    (∫ x, boundaryPrimitive n x ^ 2 ∂μ[Ω₀]) = 16 / (2 * (n + 1 : ℝ) + 1) := by
  have h : (fun x => boundaryPrimitive n x ^ 2) =
      fun x : V => 4 * axisPower (2 * (n + 1)) (x 0) := by
    funext x
    simp only [boundaryPrimitive, axisPower, mul_pow, pow_mul, Nat.mul_comm 2 (n + 1)]
    norm_num
  rw [h, integral_const_mul, integral_referenceRectangle_axis, integral_axisPower]
  push_cast
  ring

/-- There are volume sources of mean one whose loads on the full Dirichlet trace
kernel are arbitrarily small in the dual of the gradient norm. -/
theorem poissonReferenceSquare_exists_small_load_of_mean_one
    {B : BoundaryData Ω₀} (T : B.TraceFamily) (δ : ℝ) (hδ : 0 < δ) :
    ∃ f : L²[Ω₀], elementResidualMean f = 1 ∧
      ∀ v : H[Ω₀], T.traceL 2 ENNReal.ofNat_ne_top v = 0 →
        |Elliptic.load Ω₀ f v| ≤ δ * gradNorm v := by
  obtain ⟨n, hn⟩ := exists_nat_gt (16 / δ ^ 2)
  have hG : ContDiff ℝ 1 (boundaryPrimitive n) := by
    unfold boundaryPrimitive axisPower
    fun_prop
  have hF : Continuous (boundarySource n) := by unfold boundarySource axisPower; fun_prop
  have hmem : MemLp (boundarySource n) 2 μ[Ω₀] :=
    hF.memLp_restrict_of_isBounded referenceRectangle_bounded 2
  let f := hmem.toLp (boundarySource n)
  have hf : (f : V → ℝ) =ᵐ[μ[Ω₀]] boundarySource n := hmem.coeFn_toLp
  refine ⟨f, ?_, fun v hv => ?_⟩
  · unfold elementResidualMean
    rw [average_congr hf, average_eq, integral_boundarySource, poissonRectangle_measureReal_cell]
    norm_num [poissonUnitReferenceRectangle]
  obtain ⟨w, hw⟩ := (hG.memSobolev_of_isBounded (μ := volume) referenceRectangle_bounded 2)
    |>.memSobolevMultiIndex (b := (basisFun (Fin 2) ℝ).toBasis) |>.exists_sobolevMultiIndex
  have hw' : weakDeriv w (MultiIndexLE.single (0 : Fin 2)) =ᵐ[μ[Ω₀]] boundarySource n :=
    (SobolevEuclidean.weakDeriv_single_ae_eq_fderiv w hG hw 0).trans
      (Filter.Eventually.of_forall (boundaryPrimitive_partial n))
  let w₀ := weakDeriv w 0
  have hw₀ : (w₀ : V → ℝ) =ᵐ[μ[Ω₀]] boundaryPrimitive n := hw
  have hnorm : ‖w₀‖ ≤ δ := by
    have hsq : ‖w₀‖ ^ 2 = 16 / (2 * (n + 1 : ℝ) + 1) := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_eq_integral_mul,
        ← integral_boundaryPrimitive_sq n]
      apply integral_congr_ae
      filter_upwards [hw₀] with x hx
      rw [hx, pow_two]
    apply (sq_le_sq₀ (norm_nonneg _) hδ.le).mp
    rw [hsq, div_le_iff₀ (by positivity)]
    have hn' := (div_lt_iff₀ (sq_pos_of_pos hδ)).mp hn
    have hn₀ : 0 ≤ (n : ℝ) := by positivity
    nlinarith only [hn', mul_nonneg (sq_nonneg δ) hn₀, sq_nonneg δ]
  let d := weakDeriv v (MultiIndexLE.single (0 : Fin 2))
  have hgreen := T.green 2 2 ENNReal.ofNat_ne_top ENNReal.ofNat_ne_top v w 0
  rw [hv] at hgreen
  have hboundary : (∫ x, (0 : Lp ℝ 2 B.σ) x *
      T.traceL 2 ENNReal.ofNat_ne_top w x * B.ν x 0 ∂B.σ) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [Lp.coeFn_zero ℝ 2 B.σ] with x hx
    rw [hx, Pi.zero_apply, zero_mul, zero_mul]
  rw [hboundary] at hgreen
  have hfirst : (∫ x, d x * fn w x ∂μ[Ω₀]) = ⟪d, w₀⟫_ℝ := by
    rw [L2.inner_eq_integral_mul, weakDeriv_zero]
  have hsecond : (∫ x, fn v x * weakDeriv w (MultiIndexLE.single (0 : Fin 2)) x ∂μ[Ω₀]) =
      Elliptic.load Ω₀ f v := by
    rw [Elliptic.load_apply_inner, L2.inner_eq_integral_mul, weakDeriv_zero]
    apply integral_congr_ae
    filter_upwards [hw', hf] with x hx hy
    rw [hx, hy, mul_comm]
  change (∫ x, d x * fn w x ∂μ[Ω₀]) +
    (∫ x, fn v x * weakDeriv w (MultiIndexLE.single (0 : Fin 2)) x ∂μ[Ω₀]) = 0 at hgreen
  rw [hfirst, hsecond] at hgreen
  have hload : Elliptic.load Ω₀ f v = -⟪d, w₀⟫_ℝ := by linarith only [hgreen]
  rw [hload, abs_neg]
  calc
    _ ≤ ‖d‖ * ‖w₀‖ := abs_real_inner_le_norm _ _
    _ ≤ gradNorm v * δ :=
      mul_le_mul (norm_weakDeriv_single_le_gradNorm v 0) hnorm (norm_nonneg _) (gradNorm_nonneg _)
    _ = _ := mul_comm _ _

private theorem square_convex : Convex ℝ (Ω₀ : Set V) := PoissonRectangle.convex_cell S

private theorem square_regular : interior (closure (Ω₀ : Set V)) = (Ω₀ : Set V) :=
  PoissonRectangle.regularOpen_cell S

private def squarePartition : PoissonRectanglePartition Ω₀ Unit where
  cells _ := S
  cell_le _ := le_rfl
  pairwise_disjoint := fun _ _ h => (h (Subsingleton.elim _ _)).elim
  ae_union := Filter.EventuallyEqSet.of_eq (Set.iUnion_const _)

private theorem squarePartition_faceToFace : squarePartition.FaceToFace :=
  fun _ _ h => (h (Subsingleton.elim _ _)).elim

private theorem squarePartition_fitted :
    interior (⋃ i, closure ((squarePartition.cells i).cell : Set V)) = (Ω₀ : Set V) := by
  change interior (⋃ _ : Unit, closure (Ω₀ : Set V)) = (Ω₀ : Set V)
  rw [iUnion_const]
  exact square_regular

private def squareMesh := squarePartition.diagonalMesh squarePartition_faceToFace

private def squareRefinement := squarePartition.diagonalSideRefinement squarePartition_faceToFace

private theorem squareInteriorEdges : squareMesh.triangulation.InteriorEdgesSubset :=
  squareMesh.triangulation.interiorEdgesSubset_of_regularOpen square_regular

private abbrev squareTrace := squareMesh.triangulation.traceFamily squareInteriorEdges

private theorem square_isBoundarySide (e : Unit × Fin 4) :
    poissonRectangleIsBoundarySide squareMesh squareRefinement e := by
  by_contra he
  exact (poissonRectanglePartner_endpoints squareMesh squareRefinement e he).2
    (Subsingleton.elim _ _)

private theorem square_essentialSides :
    squareMesh.essentialSides Finset.univ = frontier (Ω₀ : Set V) := by
  rw [squarePartition.diagonalMesh_frontier_eq_iUnion_boundarySides
    squarePartition_faceToFace squarePartition_fitted]
  ext x
  constructor
  · intro hx
    obtain ⟨e, _, he⟩ := Set.mem_iUnion₂.mp hx
    exact Set.mem_iUnion₂.mpr ⟨e, square_isBoundarySide e, he⟩
  · intro hx
    obtain ⟨e, _, he⟩ := Set.mem_iUnion₂.mp hx
    exact Set.mem_iUnion₂.mpr ⟨e, Finset.mem_univ e, he⟩

private theorem square_boundaryMeasure_ne_zero :
    squareMesh.triangulation.boundaryMeasure
      (squareMesh.essentialSides Finset.univ) ≠ 0 := by
  let e := squareRefinement.side ((), (0 : Fin 4))
  have he := square_isBoundarySide ((), 0)
  have hpos : 0 < squareMesh.triangulation.boundaryMeasure univ := by
    apply squareMesh.triangulation.boundaryMeasure_pos_of_isOpen isOpen_univ
    refine ⟨e.val, Triangulation.mem_boundaryEdges.mpr he, ?_⟩
    rw [Set.univ_inter]
    exact ⟨_, midpoint_mem_openSegment _ _⟩
  have hrestrict : squareMesh.triangulation.boundaryMeasure.restrict
        (squareMesh.essentialSides Finset.univ) = squareMesh.triangulation.boundaryMeasure := by
    rw [square_essentialSides]
    exact Measure.restrict_eq_self_of_ae_mem squareMesh.triangulation.boundaryData.ae_mem_frontier
  have hu := congrArg (fun m : Measure V => m univ) hrestrict
  rw [Measure.restrict_apply_univ] at hu
  exact (hu ▸ hpos).ne'

private theorem square_q1TestSpace_eq_bot :
    squareMesh.q1TestSpace (squareTrace)
      Finset.univ = ⊥ := by
  have hs : squareMesh.AreBoundarySides Finset.univ :=
    (squarePartition.diagonalMesh_areBoundarySides_iff squarePartition_faceToFace _).2
      (fun e _ => square_isBoundarySide e)
  apply squareMesh.q1TestSpace_eq_bot_of_vertexSet_subset_essentialSides
    squareInteriorEdges Finset.univ hs
  rintro x ⟨⟨i, a⟩, rfl⟩
  exact mem_iUnion₂.mpr ⟨(i, poissonRectangleCornerSuccessorSide a),
    Finset.mem_univ _, poissonRectangle_corner_mem_successorSide _ _⟩

private theorem square_zero_galerkin (f : L²[Ω₀]) :
    isPoissonGalerkinSolution
      (squareMesh.q1TestSpace (squareTrace) Finset.univ)
      0 (poissonLoad (poissonBoundaryTrace (squareTrace)
        (frontier (Ω₀ : Set V) \ squareMesh.essentialSides Finset.univ)) f 0) 0 := by
  rw [square_q1TestSpace_eq_bot]
  refine ⟨by simp [poissonDiscreteSpaces], fun v hv => ?_⟩
  rw [Submodule.mem_bot] at hv
  subst v
  simp

private theorem square_exists_small_solution (δ : ℝ) (hδ : 0 < δ) :
    ∃ (f : L²[Ω₀]) (u : H[Ω₀]),
      elementResidualMean f = 1 ∧ gradNorm u ≤ δ ∧
      isWeakPoissonSolution Ω₀
        (poissonBoundaryTrace (squareTrace)
          (squareMesh.essentialSides Finset.univ))
        (poissonBoundaryTrace (squareTrace)
          (frontier (Ω₀ : Set V) \ squareMesh.essentialSides Finset.univ)) 0 0 f u := by
  let B := squareMesh.triangulation.boundaryData
  let T := squareTrace
  let Γ := squareMesh.essentialSides Finset.univ
  obtain ⟨f, hf, hload⟩ := poissonReferenceSquare_exists_small_load_of_mean_one T δ hδ
  obtain ⟨u, hu⟩ := (weakPoisson_existsUnique T
    (squareMesh.measurableSet_essentialSides Finset.univ) square_boundaryMeasure_ne_zero
    square_convex.isPreconnected squareMesh.triangulation.isCompactEmbedding_fnL
    0 0 f 0 (map_zero _)).exists
  have hzero : poissonBoundaryTrace T Γ u = 0 := hu.1
  have htrace : T.traceL 2 ENNReal.ofNat_ne_top u = 0 := by
    apply Lp.eq_zero_iff_ae_eq_zero.mpr
    have h := (poissonBoundaryTrace_ae_eq T Γ u).symm.trans (Lp.eq_zero_iff_ae_eq_zero.mp hzero)
    have hμ : B.σ.restrict Γ = B.σ := by
      change B.σ.restrict (squareMesh.essentialSides Finset.univ) = B.σ
      rw [square_essentialSides]
      exact Measure.restrict_eq_self_of_ae_mem B.ae_mem_frontier
    rwa [hμ] at h
  have henergy := hu.2 ⟨u, hzero⟩
  change Elliptic.dirichletForm Ω₀ u u = poissonWeakLoad Ω₀ (poissonBoundaryTrace T Γᶜ) f 0 u
    at henergy
  rw [Elliptic.dirichletForm_self_eq_gradNorm_sq, poissonWeakLoad_apply,
    inner_zero_left, add_zero] at henergy
  have hs := hload u htrace
  rw [← henergy, abs_of_nonneg (sq_nonneg _)] at hs
  have huδ : gradNorm u ≤ δ := by
    by_contra! h
    exact (not_lt_of_ge hs) (by
      simpa only [pow_two] using mul_lt_mul_of_pos_right h (hδ.trans h))
  refine ⟨f, u, hf, huδ, hzero, fun v => ?_⟩
  have hweak := hu.2 v
  simpa only [poissonWeakLoad_apply, inner_zero_left, add_zero] using hweak

private theorem square_estimator_pos_of_mean_one (f : L²[Ω₀]) (hf : elementResidualMean f = 1) :
    4 ≤ (9 / 4 * Real.sqrt (256 / 45)) *
      poissonBubbleEstimator squareMesh Finset.univ squareRefinement f 0 0 () := by
  have h := poissonRectangleBubbleEstimator_controls_volume
    squareMesh squareRefinement Finset.univ f 0 0 ()
  have hm : poissonRectangleResidualMean squareMesh f () = 1 := by
    rw [poissonRectangleResidualMean]
    unfold elementResidualMean at hf ⊢
    exact (average_congr (Lp.coeFn_monoMeasureL _ f)).trans hf
  have hsize : (squareMesh.cells ()).size = 2 := by
    change max (2 : ℝ) 2 = 2
    simp
  have harea : (squareMesh.cells ()).width * (squareMesh.cells ()).height = 4 := by
    change (2 : ℝ) * 2 = 4
    norm_num
  have haspect : (squareMesh.cells ()).aspect = 1 := by
    change max ((2 : ℝ) / 2) (2 / 2) = 1
    norm_num
  rw [hm, hsize, harea, haspect, abs_one, mul_one, mul_one,
    show Real.sqrt (4 : ℝ) = 2 by
      rw [← show (2 : ℝ) ^ 2 = 4 by norm_num, Real.sqrt_sq (by norm_num)],
    show (2 : ℝ) * 2 = 4 by norm_num] at h
  exact h

private theorem square_patch_error_eq (u : H[Ω₀]) :
    Real.sqrt (∑ j ∈ poissonRectangleEdgePatch squareMesh (),
      gradNorm (poissonRectangleRestrictH1 squareMesh j u) ^ 2) = gradNorm u := by
  classical
  have hp : poissonRectangleEdgePatch squareMesh () = {()} := by
    ext j
    cases j
    simp [poissonRectangleEdgePatch]
  have hr : poissonRectangleRestrictH1 squareMesh () u = u := by
    apply ext_of_fn_ae_eq
    exact fn_restrictL (squareMesh.cell_le ()) u
  rw [hp, Finset.sum_singleton, hr]
  change Real.sqrt (gradNorm u ^ 2) = gradNorm u
  exact Real.sqrt_sq (gradNorm_nonneg u)

/-- **Proposition 1.29** of [elman2014finite], equation (1.111), fails for
general $L^2$ sources if the volume-oscillation term is omitted. On one
fixed full-Dirichlet square of aspect ratio one, every proposed coefficient
is violated by a mean-one source and its actual weak and Galerkin solutions. -/
theorem proposition_1_29_allL2_counterexample :
    ∃ (M : PoissonRectangleQ1Mesh Ω₀ Unit)
      (R : PoissonRectangleSideRefinement M) (hI : M.triangulation.InteriorEdgesSubset),
      let D : Finset (Unit × Fin 4) := Finset.univ
      let T := M.triangulation.traceFamily hI
      let ΓD := M.essentialSides D
      let ΓN := frontier (Ω₀ : Set V) \ ΓD
      PoissonRectangleEssentialBoundary M R D ∧ ΓD = frontier (Ω₀ : Set V) ∧
        (∀ i, (M.cells i).aspect = 1) ∧
        ∀ C > 0, ∃ (f : L²[Ω₀]) (u : H[Ω₀]),
          elementResidualMean f = 1 ∧
          isWeakPoissonSolution Ω₀ (poissonBoundaryTrace T ΓD)
            (poissonBoundaryTrace T ΓN) 0 0 f u ∧
          isPoissonGalerkinSolution (M.q1TestSpace T D) 0
            (poissonLoad (poissonBoundaryTrace T ΓN) f 0) 0 ∧
          C * Real.sqrt (∑ j ∈ poissonRectangleEdgePatch M (),
            gradNorm (poissonRectangleRestrictH1 M j u) ^ 2) <
              poissonBubbleEstimator M D R f 0 0 () := by
  refine ⟨squareMesh, squareRefinement, squareInteriorEdges, fun e _ => square_isBoundarySide e,
    square_essentialSides, ?_, ?_⟩
  · intro i
    change max ((2 : ℝ) / 2) (2 / 2) = 1
    norm_num
  intro C hC
  let K : ℝ := 9 / 4 * Real.sqrt (256 / 45)
  have hK : 0 < K := by unfold K; positivity
  let δ := 2 / (K * C)
  have hδ : 0 < δ := div_pos (by norm_num) (mul_pos hK hC)
  obtain ⟨f, u, hf, hsmall, hu⟩ := square_exists_small_solution δ hδ
  refine ⟨f, u, hf, hu, square_zero_galerkin f, ?_⟩
  rw [square_patch_error_eq u]
  have heta := square_estimator_pos_of_mean_one f hf
  change 4 ≤ K * poissonBubbleEstimator squareMesh Finset.univ squareRefinement f 0 0 () at heta
  have hscaled : C * gradNorm u * K <
      poissonBubbleEstimator squareMesh Finset.univ squareRefinement f 0 0 () * K := by
    calc
      _ ≤ C * δ * K := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hsmall hC.le) hK.le
      _ = 2 := by
        dsimp only [δ]
        field_simp
      _ < 4 := by norm_num
      _ ≤ _ := by
        rw [mul_comm _ K]
        exact heta
  exact (mul_lt_mul_iff_left₀ hK).mp hscaled

end

end ElmanSilvesterWathen.Chapter01
