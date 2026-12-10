/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter06.Section04
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.RectangleBubbleSource

/-!
# Elman, Silvester and Wathen, Chapter 6: Local efficiency for rectangular convection–diffusion

The physical correction is the rectangular Poisson correction with the trial wind derivative
absorbed into the volume residual. Comparing it with the corresponding correction for the exact
solution gives the patch estimate, including the wind derivative and oscillation terms. This
material accompanies Chapter 6 of [elman2014finite].
-/

open MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped InnerProductSpace RealInnerProductSpace

namespace ElmanSilvesterWathen.Chapter06

noncomputable section

open Chapter01

local notation "V" => FlowSpace 2
local notation "H[" T "]" => (SobolevEuclidean 2 1 2 T)
local notation "μ[" T "]" => volume.restrict (T : Set V)
local notation "L²[" T "]" => Lp ℝ 2 μ[T]

variable {Ω : Opens V}

/-- In the $Q_1$ residual, dividing by diffusivity puts the volume data
into Poisson units. The wind derivative is taken at the specified trial. -/
def convectionDiffusionPoissonSource (ε : ℝ) (f : L²[Ω]) (w : Lp V ⊤ μ[Ω])
    (u : H[Ω]) : L²[Ω] :=
  ε⁻¹ • (f - windDerivative Ω w u)

set_option maxHeartbeats 600000 in
-- Elaboration identifies the two weak forms through the inherited trace maps.
/-- The exact convection–diffusion solution solves Poisson with its own
wind derivative absorbed into the volume source. The natural datum remains
the prescribed derivative. -/
theorem convectionDiffusion_weakPoisson
    {B : BoundaryData Ω} (T : B.TraceFamily) (ΓD : Set V)
    {ε : ℝ} (hε : 0 < ε) (f : L²[Ω]) (w : Lp V ⊤ μ[Ω])
    (gD : Lp ℝ 2 (B.σ.restrict ΓD))
    (gN : Lp ℝ 2 (B.σ.restrict (frontier (Ω : Set V) \ ΓD))) {u : H[Ω]}
    (hu : IsWeakConvectionDiffusionSolution Ω T ΓD ε w gD gN f u) :
    isWeakPoissonSolution Ω (poissonBoundaryTrace T ΓD)
      (poissonBoundaryTrace T (frontier (Ω : Set V) \ ΓD)) gD gN
      (convectionDiffusionPoissonSource ε f w u) u := by
  refine ⟨hu.1, fun v => ?_⟩
  let N := poissonBoundaryTrace T (frontier (Ω : Set V) \ ΓD)
  have hv : poissonBoundaryTrace T ΓD v = 0 := v.property
  have h : convectionDiffusionForm Ω ε w u v = convectionDiffusionLoad Ω ε N f gN v :=
    hu.2 v hv
  rw [convectionDiffusionForm_apply, convectionForm_apply_inner, convectionDiffusionLoad_apply] at h
  rw [poissonWeakLoad_apply, Elliptic.load_apply_inner, convectionDiffusionPoissonSource,
    real_inner_smul_left, inner_sub_left]
  have hcancel : ε * ε⁻¹ = 1 := mul_inv_cancel₀ hε.ne'
  apply (mul_right_inj' hε.ne').mp
  rw [mul_add, ← mul_assoc, hcancel, one_mul]
  simp only [fnL_eq_weakDeriv_zero, N] at h
  linarith only [h]

/-- Changing the trial in the normalized volume source introduces the
wind derivative of the difference divided by diffusivity. -/
theorem convectionDiffusionPoissonSource_sub (ε : ℝ)
    (f : L²[Ω]) (w : Lp V ⊤ μ[Ω]) (u v : H[Ω]) :
    convectionDiffusionPoissonSource ε f w v - convectionDiffusionPoissonSource ε f w u =
      ε⁻¹ • windDerivative Ω w (u - v) := by
  rw [convectionDiffusionPoissonSource, convectionDiffusionPoissonSource, ← smul_sub, map_sub]
  congr 1
  abel

section RectangleResidual

variable {I : Type*} (M : PoissonRectangleQ1Mesh Ω I)

/-- The wind derivative on a physical rectangle, using the restricted wind
and the restricted Sobolev solution. -/
def convectionDiffusionRectangleWindDerivative (w : Lp V ⊤ μ[Ω]) (i : I) (v : H[Ω]) :
    L²[(M.cells i).cell] :=
  windDerivative (M.cells i).cell
    (Lp.monoMeasureL (Measure.restrict_mono (M.cell_le i) le_rfl) w)
    (poissonRectangleRestrictH1 M i v)

/-- The physical wind derivative commutes with restriction to the rectangle. -/
theorem convectionDiffusionRectangleWindDerivative_eq_restrict
    (w : Lp V ⊤ μ[Ω]) (i : I) (u : H[Ω]) :
    convectionDiffusionRectangleWindDerivative M w i u =
      poissonRectangleCellResidual M (windDerivative Ω w u) i := by
  let T := (M.cells i).cell
  have hm : μ[T] ≤ μ[Ω] := Measure.restrict_mono (M.cell_le i) le_rfl
  let w' : Lp V ⊤ μ[T] := Lp.monoMeasureL hm w
  let u' := poissonRectangleRestrictH1 M i u
  have hg : gradFn u' =ᵐ[μ[T]] gradFn u := by
    filter_upwards [ae_all_iff.2 fun j : Fin 2 =>
      weakDeriv_restrictL (M.cell_le i) u (MultiIndexLE.single j)] with x hx
    ext j
    simpa only [gradFn_apply, u', poissonRectangleRestrictH1] using hx j
  apply Lp.ext
  filter_upwards [coeFn_windDerivative T w' u', Lp.coeFn_monoMeasureL hm w, hg,
    Lp.coeFn_monoMeasureL hm (windDerivative Ω w u),
    (coeFn_windDerivative Ω w u).filter_mono (ae_mono hm)] with x h₁ h₂ h₃ h₄ h₅
  change windDerivative T w' u' x = (Lp.monoMeasureL hm (windDerivative Ω w u) : L²[T]) x
  rw [h₁, h₂, h₃, h₄, h₅]

/-- The volume residual for a physical bilinear trial. The in-cell
Laplacian vanishes, leaving only the source and the wind derivative. -/
def convectionDiffusionRectangleResidual (f : L²[Ω]) (w : Lp V ⊤ μ[Ω])
    (uh : M.q1Space) (i : I) : L²[(M.cells i).cell] :=
  poissonRectangleCellResidual M (f - windDerivative Ω w (uh : H[Ω])) i

/-- The actual rectangular residual agrees with (6.61) with the zero
Laplacian of a bilinear function. -/
theorem convectionDiffusionRectangleResidual_eq_element
    (ε : ℝ) (f : L²[Ω]) (w : Lp V ⊤ μ[Ω]) (uh : M.q1Space) (i : I) :
    convectionDiffusionRectangleResidual M f w uh i =
      elementResidual ε (poissonRectangleCellResidual M f i)
        (Lp.monoMeasureL (Measure.restrict_mono (M.cell_le i) le_rfl) w)
        (poissonRectangleRestrictH1 M i uh) 0 := by
  change (Lp.monoMeasureL (Measure.restrict_mono (M.cell_le i) le_rfl) :
    L²[Ω] →L[ℝ] L²[(M.cells i).cell]) (f - windDerivative Ω w uh) = _
  rw [map_sub]
  simp only [elementResidual, smul_zero, add_zero]
  change poissonRectangleCellResidual M f i -
    poissonRectangleCellResidual M (windDerivative Ω w uh) i =
      poissonRectangleCellResidual M f i - convectionDiffusionRectangleWindDerivative M w i uh
  rw [convectionDiffusionRectangleWindDerivative_eq_restrict]

variable [Fintype I]

private theorem rectangleCellLoad_sum (f : L²[Ω]) (v : H[Ω]) :
    (∑ i, ⟪poissonRectangleCellResidual M f i, weakDeriv (poissonRectangleRestrictH1 M i v) 0⟫_ℝ) =
      Elliptic.load Ω f v := by
  rw [Elliptic.load_apply, ← setIntegral_congr_set M.ae_union]
  have hi : IntegrableOn (fun x => f x * fn v x) (Ω : Set V) :=
    (Lp.memLp f).integrable_mul (Lp.memLp (weakDeriv v 0))
  rw [integral_iUnion_fintype (fun i => (M.cells i).cell.isOpen.measurableSet)
    M.pairwise_disjoint (fun i => hi.mono_set (M.cell_le i))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [L2.inner_eq_integral_mul]
  exact integral_congr_ae ((Lp.coeFn_monoMeasureL
    (Measure.restrict_mono (M.cell_le i) le_rfl) f).mul (fn_restrictL (M.cell_le i) v))

set_option maxHeartbeats 700000 in
-- The rectangular and global load forms use different Sobolev restriction types.
/-- **Equations (6.60)–(6.62)** of [elman2014finite] for the physical
rectangular $Q_1$ space. Each whole side uses the outward normal
derivative, with two half jumps on an interior side. -/
theorem convectionDiffusion_residualIdentity_rectangular (R : PoissonRectangleSideRefinement M)
    (hI : M.triangulation.InteriorEdgesSubset) {ΓD : Set V} (hΓD : MeasurableSet ΓD)
    {ε : ℝ} (hε : 0 < ε) (f : L²[Ω]) (w : Lp V ⊤ μ[Ω])
    (gD : Lp ℝ 2 (M.triangulation.boundaryMeasure.restrict ΓD))
    (gN : Lp ℝ 2 (M.triangulation.boundaryMeasure.restrict (frontier (Ω : Set V) \ ΓD)))
    (u : H[Ω]) (uh : M.q1Space)
    (v : poissonHomogeneousTraceSpace Ω (poissonBoundaryTrace (M.triangulation.traceFamily hI) ΓD))
    (hu : IsWeakConvectionDiffusionSolution Ω (M.triangulation.traceFamily hI) ΓD ε w gD gN f u) :
    convectionDiffusionForm Ω ε w (u - (uh : H[Ω])) v =
      ∑ i, (⟪convectionDiffusionRectangleResidual M f w uh i,
        weakDeriv (poissonRectangleRestrictH1 M i v) 0⟫_ℝ -
        ε * ∑ a : Fin 4, ∫ x, poissonRectangleEdgeResidual M R ΓD gN uh (i, a) x *
          poissonRectangleSideTrace M R (i, a) v x ∂poissonRectangleSideMeasure M (i, a)) := by
  let e := u - (uh : H[Ω])
  let F := M.triangulation.traceFamily hI
  let U := convectionDiffusionPoissonSource ε f w u
  let H := convectionDiffusionPoissonSource ε f w (uh : H[Ω])
  have hU := convectionDiffusion_weakPoisson F ΓD hε f w gD gN hu
  have he := poissonRectangularResidualLocalization M R hI hΓD U gN hU uh v
  let J := ∑ i, ∑ a : Fin 4, ∫ x, poissonRectangleEdgeResidual M R ΓD gN uh (i, a) x *
      poissonRectangleSideTrace M R (i, a) v x ∂poissonRectangleSideMeasure M (i, a)
  unfold poissonRectangleResidualAction at he
  rw [Finset.sum_sub_distrib, rectangleCellLoad_sum] at he
  change Elliptic.dirichletForm Ω e v = Elliptic.load Ω U v - J at he
  have hdelta : Elliptic.load Ω H v - Elliptic.load Ω U v =
      ε⁻¹ * convectionForm Ω w e v := by
    simp only [Elliptic.load_apply_inner, ← inner_sub_left]
    change ⟪H - U, weakDeriv (v : H[Ω]) 0⟫_ℝ = _
    rw [convectionDiffusionPoissonSource_sub, real_inner_smul_left, convectionForm_apply_inner,
      fnL_eq_weakDeriv_zero]
  have hraw (i : I) : poissonRectangleCellResidual M H i =
      ε⁻¹ • convectionDiffusionRectangleResidual M f w uh i := by
    change (Lp.monoMeasureL (Measure.restrict_mono (M.cell_le i) le_rfl) :
      L²[Ω] →L[ℝ] L²[(M.cells i).cell]) (ε⁻¹ • (f - windDerivative Ω w uh)) = _
    exact map_smul _ _ _
  have hv := rectangleCellLoad_sum M H (v : H[Ω])
  simp only [hraw, real_inner_smul_left, ← Finset.mul_sum] at hv
  rw [convectionDiffusionForm_apply, Finset.sum_sub_distrib, ← Finset.mul_sum]
  change ε * Elliptic.dirichletForm Ω e v + convectionForm Ω w e v =
    (∑ i, ⟪convectionDiffusionRectangleResidual M f w uh i,
      weakDeriv (poissonRectangleRestrictH1 M i v) 0⟫_ℝ) - ε * J
  have hinv := mul_inv_cancel₀ hε.ne'
  replace hdelta := congrArg (ε * ·) hdelta
  rw [mul_sub, ← mul_assoc, hinv, one_mul] at hdelta
  replace hv := congrArg (ε * ·) hv
  rw [← mul_assoc, hinv, one_mul] at hv
  rw [he, hv, mul_sub]
  linarith only [hdelta]


end RectangleResidual

section RectangleCorrection

variable {I : Type*} (M : PoissonRectangleQ1Mesh Ω I)
  (R : PoissonRectangleSideRefinement M) (D : Finset (I × Fin 4))

local notation "ΓD" => M.essentialSides D
local notation "ΓN" => (frontier (Ω : Set V) \ ΓD)
local notation "A[" i "]" => poissonRectangleActiveBubbleSides D i
local notation "Q[" i "]" => poissonRectangleBubbleSpace (M.cells i) A[i]

/-- The local rectangular correction of (6.64) uses the mean of the
physical convection–diffusion residual and the midpoint flux moments. -/
def convectionDiffusionRectangleBubbleCorrection (ε : ℝ) (f : L²[Ω]) (w : Lp V ⊤ μ[Ω])
    (gN : Lp ℝ 2 (M.triangulation.boundaryMeasure.restrict ΓN))
    (uh : M.q1Space) (i : I) : Q[i] :=
  poissonRectangleBubbleCorrection M D R
    (convectionDiffusionPoissonSource ε f w (uh : H[Ω])) gN uh i

/-- The rectangular gradient estimator of (6.63)–(6.64). -/
def convectionDiffusionRectangleEstimator (ε : ℝ) (f : L²[Ω]) (w : Lp V ⊤ μ[Ω])
    (gN : Lp ℝ 2 (M.triangulation.boundaryMeasure.restrict ΓN))
    (uh : M.q1Space) (i : I) : ℝ :=
  localConvectionDiffusionEstimator
    (convectionDiffusionRectangleBubbleCorrection M R D ε f w gN uh i : H[(M.cells i).cell])

/-- The oscillation of the actual unscaled physical rectangular residual. -/
def convectionDiffusionRectangleOscillation (f : L²[Ω]) (w : Lp V ⊤ μ[Ω])
    (uh : M.q1Space) (i : I) : ℝ :=
  poissonRectangleResidualOscillation M (f - windDerivative Ω w (uh : H[Ω])) i

private theorem rectangle_poissonSource_residual (ε : ℝ) (f : L²[Ω]) (w : Lp V ⊤ μ[Ω])
    (uh : M.q1Space) (i : I) :
    poissonRectangleCellResidual M (convectionDiffusionPoissonSource ε f w uh) i =
      ε⁻¹ • convectionDiffusionRectangleResidual M f w uh i := by
  change (Lp.monoMeasureL (Measure.restrict_mono (M.cell_le i) le_rfl) :
    L²[Ω] →L[ℝ] L²[(M.cells i).cell]) (ε⁻¹ • (f - windDerivative Ω w uh)) = _
  exact map_smul _ _ _

/-- The normalized correction satisfies the physical bubble equation
with diffusivity on both the gradient and edge contributions. -/
theorem convectionDiffusionRectangleBubbleCorrection_spec (ε : ℝ) (f : L²[Ω]) (w : Lp V ⊤ μ[Ω])
    (gN : Lp ℝ 2 (M.triangulation.boundaryMeasure.restrict ΓN))
    (uh : M.q1Space) (i : I) (hε : 0 < ε) (v : Q[i]) :
    ε * Elliptic.dirichletForm (M.cells i).cell
        (convectionDiffusionRectangleBubbleCorrection M R D ε f w gN uh i : H[(M.cells i).cell])
        (v : H[(M.cells i).cell]) =
      (∫ x in ((M.cells i).cell : Set V), elementResidualMean
        (convectionDiffusionRectangleResidual M f w uh i) *
          poissonRectangleBubbleRep (M.cells i) A[i] v x) -
        ε * ∑ a : Fin 4, ∫ x, poissonRectangleEdgeResidual M R ΓD gN uh (i, a) x *
          poissonRectangleBubbleRep (M.cells i) A[i] v x ∂poissonRectangleSideMeasure M (i, a) := by
  let T := M.cells i
  let p := poissonRectangleBubbleRep T A[i] v
  let : IsFiniteMeasure μ[T.cell] := isFiniteMeasure_restrict.mpr
    (Metric.isBounded_closedBall.subset
      (EuclideanSpace.rect_subset_closedBall _ _ _ _)).measure_lt_top.ne
  let S := convectionDiffusionPoissonSource ε f w (uh : H[Ω])
  let m := elementResidualMean (convectionDiffusionRectangleResidual M f w uh i)
  have hm : poissonRectangleResidualMean M S i = ε⁻¹ * m := by
    change elementResidualMeanL (poissonRectangleCellResidual M S i) =
      ε⁻¹ • elementResidualMeanL (convectionDiffusionRectangleResidual M f w uh i)
    rw [rectangle_poissonSource_residual M ε f w uh i, map_smul]
  have h := poissonRectangleBubbleCorrection_spec M R D S uh i gN v
  change ε * Elliptic.dirichletForm T.cell
    (poissonRectangleBubbleCorrection M D R S gN uh i : H[T.cell]) (v : H[T.cell]) = _
  rw [h, hm, mul_sub]
  rw [integral_const_mul, integral_const_mul, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hε.ne',
    one_mul]

private theorem rectangle_poissonSource_oscillation (ε : ℝ) (f : L²[Ω]) (w : Lp V ⊤ μ[Ω])
    (uh : M.q1Space) (i : I) (hε : 0 < ε) :
    poissonRectangleResidualOscillation M (convectionDiffusionPoissonSource ε f w uh) i =
      ε⁻¹ * convectionDiffusionRectangleOscillation M f w uh i := by
  let T := M.cells i
  let : IsFiniteMeasure μ[T.cell] := isFiniteMeasure_restrict.mpr
    (Metric.isBounded_closedBall.subset
      (EuclideanSpace.rect_subset_closedBall _ _ _ _)).measure_lt_top.ne
  change ‖elementResidualCentering (poissonRectangleCellResidual M
      (convectionDiffusionPoissonSource ε f w uh) i)‖ =
    ε⁻¹ * ‖elementResidualCentering (convectionDiffusionRectangleResidual M f w uh i)‖
  rw [rectangle_poissonSource_residual, map_smul, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hε)]

end RectangleCorrection

section OscillationComparison

variable {I : Type*} (M : PoissonRectangleQ1Mesh Ω I)

private theorem rectangle_residualOscillation_le_add (f g : L²[Ω]) (i : I) :
    poissonRectangleResidualOscillation M f i ≤ poissonRectangleResidualOscillation M g i +
      ‖poissonRectangleCellResidual M (f - g) i‖ := by
  let T := M.cells i
  let : IsFiniteMeasure μ[T.cell] := isFiniteMeasure_restrict.mpr
    (Metric.isBounded_closedBall.subset
      (EuclideanSpace.rect_subset_closedBall _ _ _ _)).measure_lt_top.ne
  let P := elementResidualCentering (T := T.cell)
  let S : L²[Ω] →L[ℝ] L²[T.cell] :=
    Lp.monoMeasureL (Measure.restrict_mono (M.cell_le i) le_rfl)
  change ‖P (S f)‖ ≤ ‖P (S g)‖ + ‖S (f - g)‖
  have hsplit : P (S f) = P (S g) + P (S (f - g)) := by
    rw [map_sub, map_sub]
    abel
  rw [hsplit]
  exact (norm_add_le _ _).trans (add_le_add_right (elementResidualCentering_norm_le (S (f - g))) _)

variable (ε : ℝ) (f : L²[Ω]) (w : Lp V ⊤ μ[Ω])

private theorem rectangle_poissonSourceDifference_norm (hε : 0 < ε)
    (u v : H[Ω]) (i : I) :
    ‖poissonRectangleCellResidual M
        (convectionDiffusionPoissonSource ε f w v - convectionDiffusionPoissonSource ε f w u) i‖ =
      ε⁻¹ * ‖convectionDiffusionRectangleWindDerivative M w i (u - v)‖ := by
  rw [convectionDiffusionPoissonSource_sub, convectionDiffusionRectangleWindDerivative_eq_restrict]
  change ‖(Lp.monoMeasureL (Measure.restrict_mono (M.cell_le i) le_rfl) :
    L²[Ω] →L[ℝ] L²[(M.cells i).cell]) (ε⁻¹ • windDerivative Ω w (u - v))‖ = _
  rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hε)]
  rfl

end OscillationComparison


set_option maxHeartbeats 850000 in
-- The normalized and physical residuals use dependent cell Sobolev types.
/-- **Proposition 6.11, (6.66)** of [elman2014finite]. The rectangular
Poisson bubble estimator for a convection–diffusion trial is bounded by
the patch energy error, the wind derivative error, and the volume
oscillation. The constant is uniform in the diffusivity. Any
essentially bounded wind is allowed. Since the trial is arbitrary in
the fitted $Q_1$ space, the estimate applies to both Galerkin and
streamline-diffusion trials. -/
theorem proposition_6_11 :
    ∃ C > 0, ∀ {Ω : Opens V} {I : Type*} [Fintype I] (M : PoissonRectangleQ1Mesh Ω I)
      (R : PoissonRectangleSideRefinement M) (D : Finset (I × Fin 4))
      (hI : M.triangulation.InteriorEdgesSubset), PoissonRectangleEssentialBoundary M R D →
      ∀ {ε : ℝ}, 0 < ε →
      ∀ (f : L²[Ω]) (w : Lp V ⊤ μ[Ω])
        (gD : Lp ℝ 2 (M.triangulation.boundaryMeasure.restrict (M.essentialSides D)))
        (gN : Lp ℝ 2 (M.triangulation.boundaryMeasure.restrict
          (frontier (Ω : Set V) \ M.essentialSides D)))
        (u : H[Ω]),
        IsWeakConvectionDiffusionSolution Ω (M.triangulation.traceFamily hI)
          (M.essentialSides D) ε w gD gN f u →
        ∀ (uh : M.q1Space) (i : I) (β : ℝ),
          (∀ j ∈ poissonRectangleEdgePatch M i, (M.cells j).aspect ≤ β) →
          convectionDiffusionRectangleEstimator M R D ε f w gN uh i ≤ C * β ^ 2 *
            (Real.sqrt (∑ j ∈ poissonRectangleEdgePatch M i,
              gradNorm (poissonRectangleRestrictH1 M j (u - (uh : H[Ω]))) ^ 2) +
            (∑ j ∈ poissonRectangleEdgePatch M i, ((M.cells j).size / ε) *
              ‖convectionDiffusionRectangleWindDerivative M w j (u - (uh : H[Ω]))‖) +
            ∑ j ∈ poissonRectangleEdgePatch M i, ((M.cells j).size / ε) *
              convectionDiffusionRectangleOscillation M f w uh j) := by
  classical
  obtain ⟨C, hC, hPoisson⟩ := proposition_1_29_with_oscillation
  obtain ⟨K, hK, hSource⟩ := exists_poissonBubbleEstimator_source_lipschitz
  refine ⟨C + K, by positivity, ?_⟩
  intro Ω I _ M R D hI hD ε hε f w gD gN u hu uh i β hβ
  let P := poissonRectangleEdgePatch M i
  let F := convectionDiffusionPoissonSource ε f w u
  let G := convectionDiffusionPoissonSource ε f w (uh : H[Ω])
  let e := u - (uh : H[Ω])
  let E := Real.sqrt (∑ j ∈ P, gradNorm (poissonRectangleRestrictH1 M j e) ^ 2)
  let d (j : I) := (M.cells j).size / ε * ‖convectionDiffusionRectangleWindDerivative M w j e‖
  let o (j : I) := (M.cells j).size / ε * convectionDiffusionRectangleOscillation M f w uh j
  let Z := E + (∑ j ∈ P, d j) + ∑ j ∈ P, o j
  let ηF := poissonBubbleEstimator M D R F gN uh i
  let ηG := poissonBubbleEstimator M D R G gN uh i
  have he : 0 ≤ E := Real.sqrt_nonneg _
  have hs (j : I) : 0 ≤ (M.cells j).size :=
    (M.cells j).width_pos.le.trans (le_max_left _ _)
  have hd (j : I) : 0 ≤ d j := mul_nonneg (div_nonneg (hs j) hε.le) (norm_nonneg _)
  have ho (j : I) : 0 ≤ o j := by
    change 0 ≤ (M.cells j).size / ε *
      ‖poissonRectangleResidualDefect M (f - windDerivative Ω w uh) j‖
    exact mul_nonneg (div_nonneg (hs j) hε.le) (norm_nonneg _)
  have hZ : 0 ≤ Z := add_nonneg (add_nonneg he (Finset.sum_nonneg fun j _ => hd j))
    (Finset.sum_nonneg fun j _ => ho j)
  have hi : i ∈ P := by change i ∈ insert i _; exact Finset.mem_insert_self _ _
  have hβ₁ : 1 ≤ β := (M.cells i).one_le_aspect.trans (hβ i hi)
  have hβ₀ : 0 ≤ β := zero_le_one.trans hβ₁
  have hβ₂ : β ≤ β ^ 2 := by nlinarith only [mul_nonneg hβ₀ (sub_nonneg.mpr hβ₁)]
  have hδ (j : I) : ‖poissonRectangleCellResidual M (G - F) j‖ =
      ε⁻¹ * ‖convectionDiffusionRectangleWindDerivative M w j e‖ :=
    rectangle_poissonSourceDifference_norm M ε f w hε u uh j
  let oF (j : I) := (M.cells j).size * poissonRectangleResidualOscillation M F j
  have hoF (j : I) : 0 ≤ oF j := mul_nonneg (hs j) (norm_nonneg _)
  have hδrev (j : I) : ‖poissonRectangleCellResidual M (F - G) j‖ =
      ‖poissonRectangleCellResidual M (G - F) j‖ := by
    let S : L²[Ω] →L[ℝ] L²[(M.cells j).cell] :=
      Lp.monoMeasureL (Measure.restrict_mono (M.cell_le j) le_rfl)
    change ‖S (F - G)‖ = ‖S (G - F)‖
    rw [map_sub, map_sub, norm_sub_rev]
  have hO (j : I) : oF j ≤ d j + o j := by
    have h := rectangle_residualOscillation_le_add M F G j
    rw [hδrev, hδ, rectangle_poissonSource_oscillation M ε f w uh j hε] at h
    calc
      _ ≤ (M.cells j).size *
        (ε⁻¹ * convectionDiffusionRectangleOscillation M f w uh j +
          ε⁻¹ * ‖convectionDiffusionRectangleWindDerivative M w j e‖) :=
        mul_le_mul_of_nonneg_left h (hs j)
      _ = _ := by dsimp [d, o]; rw [div_eq_mul_inv]; ring
  have hℓ₂ : Real.sqrt (∑ j ∈ P, oF j ^ 2) ≤ ∑ j ∈ P, (d j + o j) := by
    have h := Real.sqrt_le_sqrt
      (Finset.sum_sq_le_sq_sum_of_nonneg (s := P) (fun j _ => hoF j))
    rw [Real.sqrt_sq (Finset.sum_nonneg fun j _ => hoF j)] at h
    exact h.trans (Finset.sum_le_sum fun j _ => hO j)
  have hU := convectionDiffusion_weakPoisson (M.triangulation.traceFamily hI)
    (M.essentialSides D) hε f w gD gN hu
  have hp : ηF ≤ C * β ^ 2 * (E + Real.sqrt (∑ j ∈ P, oF j ^ 2)) :=
    hPoisson M R D hI hD F gN hU uh i β hβ
  have hηF : ηF ≤ C * β ^ 2 * Z := by
    refine hp.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    change E + Real.sqrt (∑ j ∈ P, oF j ^ 2) ≤ E + (∑ j ∈ P, d j) + ∑ j ∈ P, o j
    rw [Finset.sum_add_distrib] at hℓ₂
    linarith only [hℓ₂]
  have hηG : ηG - ηF ≤ K * β ^ 2 * Z := by
    have h := hSource M R D G F gN uh i
    change |ηG - ηF| ≤ K * Real.sqrt (M.cells i).aspect * (M.cells i).size *
      ‖poissonRectangleCellResidual M (G - F) i‖ at h
    rw [hδ] at h
    have hsqrt : Real.sqrt (M.cells i).aspect ≤ β ^ 2 :=
      ((Real.sqrt_le_sqrt (hβ i hi)).trans (Real.sqrt_le_self_iff.mpr (Or.inr hβ₁))).trans hβ₂
    have hdi : d i ≤ Z := by
      have hsum : d i ≤ ∑ j ∈ P, d j := Finset.single_le_sum (fun j _ => hd j) hi
      dsimp only [Z]
      have hoSum : 0 ≤ ∑ j ∈ P, o j := Finset.sum_nonneg fun j _ => ho j
      linarith only [hsum, he, hoSum]
    calc
      _ ≤ |ηG - ηF| := le_abs_self _
      _ ≤ K * Real.sqrt (M.cells i).aspect * (M.cells i).size *
            (ε⁻¹ * ‖convectionDiffusionRectangleWindDerivative M w i e‖) := h
      _ = K * Real.sqrt (M.cells i).aspect * d i := by dsimp [d]; rw [div_eq_mul_inv]; ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hsqrt hK.le) hdi (hd i) (by positivity)
  change ηG ≤ (C + K) * β ^ 2 * Z
  calc
    _ = ηF + (ηG - ηF) := by ring
    _ ≤ C * β ^ 2 * Z + K * β ^ 2 * Z := add_le_add hηF hηG
    _ = _ := by ring


end
end ElmanSilvesterWathen.Chapter06
