/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter01.Section02
import NumlibSurface.ElmanSilvesterWathen.Chapter06.Section02
import Numlib.Analysis.PDE.Elliptic.Spectral
import Numlib.Analysis.Sobolev.Triangulation
import Mathlib.MeasureTheory.Integral.Average

/-!
# Convection–diffusion residuals and local error estimation

The volume residual, outward diffusive flux residuals, and local correction problem of
§6.4.2 of [elman2014finite] give a gradient estimator and a cell oscillation term.

## Deviations from the source

* **Equations (6.61)–(6.62)** (correction). With the exterior normal and the minus sign
  in (6.62), the Neumann residual is the computed normal derivative minus the datum.
* **Remark 6.10** (correction). Constant source and wind can give a nonconstant residual on
  rectangular $Q_1$ cells.
* **Theorem 6.9** (correction). Zero wind suppresses the printed oscillation term even for a
  nonzero exact error with zero local estimators.

## Not formalized

* Mesh-wide localization, corrected reliability, patch efficiency, and the a priori estimates
  remain open.
-/

open MeasureTheory Set TopologicalSpace SobolevMultiIndex
open scoped ENNReal InnerProductSpace Laplacian

namespace ElmanSilvesterWathen.Chapter06

local notation "V" => FlowSpace 2
private noncomputable abbrev cellVolume {n : ℕ} (T : Opens (FlowSpace n)) : Measure (FlowSpace n) :=
  volume.restrict (T : Set (FlowSpace n))

local notation "μ[" T "]" => cellVolume T
local notation "H[" T "]" => SobolevEuclidean _ 1 2 T
local notation "L²[" T "]" => Lp ℝ 2 (cellVolume T)

section Residual

variable {n : ℕ} {T : Opens (FlowSpace n)}

/-- The volume residual in (6.61) of [elman2014finite], with the weak Laplacian taken on
the cell and the wind derivative formed using the restriction of the discrete function. -/
noncomputable def elementResidual (ε : ℝ) (f : L²[T]) (w : Lp (FlowSpace n) ⊤ (μ[T]))
    (u : H[T]) (laplace : L²[T]) : L²[T] :=
  f + ε • laplace - windDerivative T w u

/-- The cell residual is represented by the source plus diffusion minus convection. -/
theorem coeFn_elementResidual (ε : ℝ) (f : L²[T]) (w : Lp (FlowSpace n) ⊤ (μ[T]))
    (u : H[T]) (laplace : L²[T]) :
    (elementResidual ε f w u laplace : FlowSpace n → ℝ) =ᵐ[μ[T]]
      fun x => f x + ε * laplace x - ⟪w x, gradFn u x⟫_ℝ := by
  filter_upwards [Lp.coeFn_sub (f + ε • laplace) (windDerivative T w u),
    Lp.coeFn_add f (ε • laplace), Lp.coeFn_smul ε laplace, coeFn_windDerivative T w u]
    with x hs ha hm hw
  simp only [elementResidual, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    hs, ha, hm, hw]

/-- The scalar mean of the volume residual on a cell. -/
noncomputable def elementResidualMean (r : L²[T]) : ℝ :=
  ⨍ x, r x ∂(μ[T])

/-- The cell oscillation in Remark 6.10 of [elman2014finite] is the $L^2$ norm of the
residual minus its cell mean. -/
noncomputable def elementResidualOscillation [IsFiniteMeasure (μ[T])] (r : L²[T]) : ℝ :=
  ‖r - Lp.const 2 (μ[T]) (elementResidualMean r)‖

/-- The centered residual has zero volume integral. -/
theorem integral_elementResidual_sub_mean [IsFiniteMeasure (μ[T])] (r : L²[T]) :
    (∫ x, r x - elementResidualMean r ∂(μ[T])) = 0 :=
  integral_sub_average (μ[T]) r

/-- On a positive finite-volume cell, zero oscillation is equivalent to an almost everywhere
constant residual. -/
theorem elementResidualOscillation_eq_zero_iff [IsFiniteMeasure (μ[T])]
    [NeZero (μ[T])] (r : L²[T]) :
    elementResidualOscillation r = 0 ↔ ∃ c : ℝ, (r : FlowSpace n → ℝ) =ᵐ[μ[T]] fun _ => c := by
  rw [elementResidualOscillation, norm_eq_zero, sub_eq_zero]
  constructor
  · intro h
    refine ⟨elementResidualMean r, ?_⟩
    exact (show (r : FlowSpace n → ℝ) =ᵐ[μ[T]]
      (Lp.const 2 (μ[T]) (elementResidualMean r) : Lp ℝ 2 (μ[T])) from
        Filter.Eventually.of_forall fun x => congrArg (fun g : L²[T] => g x) h).trans
      (Lp.coeFn_const 2 (μ[T]) (elementResidualMean r))
  · rintro ⟨c, hc⟩
    have hmean : elementResidualMean r = c :=
      (average_congr hc).trans (average_const (μ[T]) c)
    rw [hmean]
    exact Lp.ext (hc.trans (Lp.coeFn_const 2 (μ[T]) c).symm)

/-- Data on an interior, Neumann, or Dirichlet edge for (6.62) of [elman2014finite].
The two interior samples use their own cells' outward normals. -/
inductive ResidualEdgeData (F : Type*) where
  | interior (outward neighborOutward : F)
  | neumann (outward prescribed : F)
  | dirichlet

/-- The residual flux subtracted in (6.62) of [elman2014finite]. The interior sum is split
between the two incident cells. On a Neumann edge, the load in (6.11) adds the prescribed
normal derivative, so the residual subtracted there is the computed derivative minus the datum. -/
noncomputable def edgeResidual {F : Type*} [AddCommGroup F] [Module ℝ F] :
    ResidualEdgeData F → F
  | .interior q q' => (1 / 2 : ℝ) • (q + q')
  | .neumann q g => q - g
  | .dirichlet => 0

/-- The two incidences of an interior edge recover its full outward flux jump. -/
theorem edgeResidual_interior_add {F : Type*} [AddCommGroup F] [Module ℝ F] (q q' : F) :
    edgeResidual (.interior q q') + edgeResidual (.interior q' q) = q + q' := by
  simp only [edgeResidual, add_comm q' q, ← add_smul]
  norm_num

/-- Subtracting the Neumann residual yields the datum minus the outgoing numerical flux. -/
theorem neg_edgeResidual_neumann {F : Type*} [AddCommGroup F] [Module ℝ F] (q g : F) :
    -edgeResidual (.neumann q g) = g - q := neg_sub _ _

end Residual

section Correction

variable {n : ℕ} {T : Opens (FlowSpace n)} {E : Type*}

/-- Edge trace maps and outward residual data for one correction cell. Each edge can
have its own arclength measure. -/
structure CorrectionFaces (T : Opens (FlowSpace n)) (E : Type*) where
  measure : E → Measure (FlowSpace n)
  trace : ∀ e, H[T] →L[ℝ] Lp ℝ 2 (measure e)
  data : ∀ e, ResidualEdgeData (Lp ℝ 2 (measure e))

/-- The continuous load in (6.64) of [elman2014finite] pairs the cell mean with the test
function and subtracts the weighted edge residuals. -/
noncomputable def localCorrectionLoad [Fintype E] [IsFiniteMeasure (μ[T])]
    (ε mean : ℝ) (faces : CorrectionFaces T E) : H[T] →L[ℝ] ℝ :=
  Elliptic.load T (Lp.const 2 (μ[T]) mean) -
    ε • ∑ e, (innerSL ℝ (edgeResidual (faces.data e))).comp (faces.trace e)

/-- The cell and edge pairings defining the correction load. -/
theorem localCorrectionLoad_apply [Fintype E] [IsFiniteMeasure (μ[T])]
    (ε mean : ℝ) (faces : CorrectionFaces T E) (v : H[T]) :
    localCorrectionLoad ε mean faces v =
      ⟪Lp.const 2 (μ[T]) mean, weakDeriv v 0⟫_ℝ -
        ε * ∑ e, ⟪edgeResidual (faces.data e), faces.trace e v⟫_ℝ := by
  simp [localCorrectionLoad, Elliptic.load_apply_inner]

/-- The local Poisson correction in (6.64) of [elman2014finite] uses the mean residual
and the incident edge residuals on the specified correction space. -/
def IsLocalConvectionDiffusionCorrection [Fintype E] [IsFiniteMeasure (μ[T])]
    (ε : ℝ) (r : L²[T]) (faces : CorrectionFaces T E) (Q : Submodule ℝ H[T]) (u : H[T]) : Prop :=
  IsGalerkinSolution (ε • Elliptic.dirichletForm T)
    (localCorrectionLoad ε (elementResidualMean r) faces) Q u

/-- The gradient norm of the local correction, as in (6.63) of [elman2014finite]. -/
noncomputable def localConvectionDiffusionEstimator (u : H[T]) : ℝ :=
  gradNorm u

/-- The zero correction has zero gradient estimator. -/
@[simp]
theorem localConvectionDiffusionEstimator_zero :
    localConvectionDiffusionEstimator (0 : H[T]) = 0 := by
  have hs := Elliptic.dirichletForm_self_eq_gradNorm_sq T (0 : H[T])
  simp at hs
  change gradNorm (0 : H[T]) = 0
  exact (pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0)).mp hs.symm

/-- The estimator over a finite mesh is the square root of the sum of squared cell
estimators. -/
noncomputable def convectionDiffusionEstimator [Fintype E] (η : E → ℝ) : ℝ :=
  Real.sqrt (∑ e, η e ^ 2)

/-- The global effectivity for a nonzero gradient error. -/
noncomputable def convectionDiffusionEffectivity [Fintype E] (η : E → ℝ)
    (error : {x : ℝ // 0 < x}) : ℝ :=
  convectionDiffusionEstimator η / error.1

/-- The correction equation has a unique solution when the diffusion form is coercive
on the complete correction space. -/
theorem existsUnique_localConvectionDiffusionCorrection [Fintype E]
    [IsFiniteMeasure (μ[T])] (ε : ℝ) (r : L²[T]) (faces : CorrectionFaces T E)
    (Q : Submodule ℝ H[T]) [CompleteSpace Q]
    (h : ((ε • Elliptic.dirichletForm T).restrict Q).IsCoercive) :
    ∃! u, IsLocalConvectionDiffusionCorrection ε r faces Q u := by
  obtain ⟨c, hc, hQ⟩ := h
  exact IsGalerkinSolution.existsUnique_of_restrict hc hQ

/-- On a finite-dimensional correction space, a positive diffusion coefficient and
positive gradient norm on each nonzero function ensure unique solvability. -/
theorem existsUnique_localCorrection_of_pos_gradient [Fintype E]
    [IsFiniteMeasure (μ[T])] {ε : ℝ} (hε : 0 < ε) (r : L²[T]) (faces : CorrectionFaces T E)
    (Q : Submodule ℝ H[T]) [FiniteDimensional ℝ Q]
    (hQ : ∀ v : Q, v ≠ 0 → 0 < gradNorm (v : H[T])) :
    ∃! u, IsLocalConvectionDiffusionCorrection ε r faces Q u := by
  let a : SesqForm ℝ ↥Q := (ε • Elliptic.dirichletForm T).restrict Q
  let A : ↥Q →ₗ[ℝ] ↥Q := (SesqForm.toOperator a).toLinearMap
  have h := (@LinearMap.isCoercive_iff_forall_pos ℝ ↥Q inferInstance inferInstance
    (Submodule.innerProductSpace Q) inferInstance A).mpr fun v hv => by
    change 0 < RCLike.re ⟪SesqForm.toOperator a v, v⟫_ℝ
    rw [SesqForm.inner_toOperator, RCLike.re_to_real]
    change 0 < ε * Elliptic.dirichletForm T (v : H[T]) v
    rw [Elliptic.dirichletForm_self_eq_gradNorm_sq]
    exact mul_pos hε (pow_pos (hQ v hv) 2)
  obtain ⟨c, hc, hcoer⟩ := h
  exact existsUnique_localConvectionDiffusionCorrection ε r faces Q
    ⟨c, hc, (a.isCoerciveWith_iff_toOperator c).mpr hcoer⟩

/-- A zero cell mean and zero edge residuals give the zero local correction and estimator. -/
theorem localConvectionDiffusionCorrection_zero [Fintype E] [IsFiniteMeasure (μ[T])]
    (ε : ℝ) (r : L²[T]) (faces : CorrectionFaces T E) (Q : Submodule ℝ H[T])
    (hr : elementResidualMean r = 0) (hf : ∀ e, edgeResidual (faces.data e) = 0) :
    IsLocalConvectionDiffusionCorrection ε r faces Q 0 ∧
      localConvectionDiffusionEstimator (0 : H[T]) = 0 := by
  refine ⟨⟨Q.zero_mem, fun v _ => ?_⟩, localConvectionDiffusionEstimator_zero⟩
  simp [localCorrectionLoad_apply, hr, hf]

set_option maxHeartbeats 800000 in
-- Combining the two forms with the bundled weak Laplacian takes extra elaboration.
/-- The single-cell form of (6.61)–(6.62) of [elman2014finite] follows from Green's
identity with the cell's outward normal trace. The boundary load is scaled as in (6.11). -/
theorem convectionDiffusion_cellResidualIdentity {B : BoundaryData T} (F : B.TraceFamily)
    (ε : ℝ) (f : L²[T]) (w : Lp (FlowSpace n) ⊤ (μ[T])) (g : Lp ℝ 2 B.σ)
    (u : SobolevEuclidean n 2 2 T) (v : H[T]) :
    let u₁ := toLowerOrderL ℝ (EuclideanSpace.basisFun (Fin n) ℝ).toBasis 2 T volume
      (by decide : 1 ≤ 2) u
    let tr := F.traceL 2 ENNReal.ofNat_ne_top
    let q := (F.memLp_normalTrace u).toLp (F.normalTrace u)
    let Δu := sobolevLaplacianL T u
    convectionDiffusionLoad T ε tr f g v - convectionDiffusionForm T ε w u₁ v =
      ⟪elementResidual ε f w u₁ Δu, weakDeriv v 0⟫_ℝ -
        ε * ⟪edgeResidual (.neumann q g), tr v⟫_ℝ := by
  dsimp only
  rw [convectionDiffusionLoad_apply, convectionDiffusionForm_apply,
    Chapter01.greenPoisson_h2 F u v, Chapter01.poissonWeakLoad_apply,
    convectionForm_apply_inner]
  simp only [Elliptic.load_apply_inner, elementResidual, edgeResidual, inner_sub_left,
    inner_add_left, inner_neg_left, real_inner_smul_left]
  have hv : fnL ℝ (EuclideanSpace.basisFun (Fin n) ℝ).toBasis 1 2 T volume v =
      weakDeriv v 0 := rfl
  rw [hv]
  ring

end Correction

section Classical

/-- The classical cell residual at a point when the cell function has classical derivatives. -/
noncomputable def classicalElementResidual (ε : ℝ) (f : V → ℝ) (w : V → V)
    (u : V → ℝ) (x : V) : ℝ :=
  f x + ε * Laplacian.laplacian u x - ⟪w x, gradient u x⟫_ℝ

/-- On a cell with a classical representative, the $L^2$ residual agrees with the
pointwise residual almost everywhere. -/
theorem coeFn_elementResidual_of_classical {T : Opens V}
    (ε : ℝ) (f : L²[T]) (w : Lp V ⊤ (μ[T])) (u : SobolevEuclidean 2 2 2 T)
    {φ : V → ℝ} (hφ : ContDiffOn ℝ 2 φ (↑T : Set V)) (hu : fn u =ᵐ[μ[T]] φ) :
    let u₁ := toLowerOrder ℝ (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis 2 T volume
      (by decide : 1 ≤ 2) u
    (elementResidual ε f w u₁ (sobolevLaplacianL T u) : V → ℝ) =ᵐ[μ[T]]
      classicalElementResidual ε f w φ := by
  dsimp only
  let u₁ := toLowerOrder ℝ (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis 2 T volume
    (by decide : 1 ≤ 2) u
  have hgrad : gradFn u₁ =ᵐ[μ[T]] gradient φ := by
    have hd (i : Fin 2) :=
      Elliptic.weakDeriv_single_ae_eq_fderiv_of_contDiffOn T (hφ.of_le (by decide))
        (U := u₁) hu i
    filter_upwards [ae_all_iff.mpr hd] with x hx
    ext i
    rw [SobolevMultiIndex.gradFn_apply, EuclideanSpace.gradient_apply]
    exact hx i
  filter_upwards [coeFn_elementResidual ε f w u₁ (sobolevLaplacianL T u),
    Chapter01.poissonLaplacian_ae_eq hφ hu, hgrad] with x hr hL hG
  change elementResidual ε f w u₁ (sobolevLaplacianL T u) x = classicalElementResidual ε f w φ x
  rw [hr, hL, hG, classicalElementResidual]

/-- The four monomials of a rectangular $Q_1$ function in physical coordinates. -/
def rectangularQ1 (a b c d : ℝ) (x : V) : ℝ :=
  a + b * x 0 + c * x 1 + d * (x 0 * x 1)

private noncomputable abbrev coord (i : Fin 2) : V →L[ℝ] ℝ := EuclideanSpace.proj i

private theorem fderiv_rectangularQ1 (a b c d : ℝ) (x : V) :
    fderiv ℝ (rectangularQ1 a b c d) x =
      (b + d * x 1) • coord 0 + (c + d * x 0) • coord 1 := by
  have h₀ := (coord 0).hasFDerivAt (x := x)
  have h₁ := (coord 1).hasFDerivAt (x := x)
  have h := (((h₀.const_mul b).const_add a).add (h₁.const_mul c)).add
    ((h₀.mul h₁).const_mul d)
  have hd := h.fderiv
  change fderiv ℝ (rectangularQ1 a b c d) x = _ at hd
  rw [hd]
  ext z
  simp [coord]
  ring

/-- The two gradient entries of a rectangular $Q_1$ function. -/
theorem gradient_rectangularQ1 (a b c d : ℝ) (x : V) :
    gradient (rectangularQ1 a b c d) x =
      WithLp.toLp 2 ![b + d * x 1, c + d * x 0] := by
  ext i
  change (gradient (rectangularQ1 a b c d) x).ofLp i = _
  rw [EuclideanSpace.gradient_apply, fderiv_rectangularQ1]
  fin_cases i <;> simp [coord, EuclideanSpace.single]

/-- Each pure second derivative of a rectangular $Q_1$ function is zero. -/
theorem laplacian_rectangularQ1 (a b c d : ℝ) (x : V) :
    Laplacian.laplacian (rectangularQ1 a b c d) x = 0 := by
  rw [EuclideanSpace.laplacian_eq_sum_fderiv_fderiv_single]
  rw [show fderiv ℝ (rectangularQ1 a b c d) = _ from funext (fderiv_rectangularQ1 a b c d)]
  let L : V →L[ℝ] V →L[ℝ] ℝ :=
    (coord 1).smulRight (d • coord 0) + (coord 0).smulRight (d • coord 1)
  have hL : (fun y : V => (b + d * y 1) • coord 0 + (c + d * y 0) • coord 1) =
      fun y => L y + (b • coord 0 + c • coord 1) := by
    funext y
    ext z
    simp [L, coord, add_mul]
    ring
  rw [hL, (L.hasFDerivAt.add_const _).fderiv]
  rw [Fin.sum_univ_two]
  simp [L, coord, EuclideanSpace.single]

/-- With constant data the residual of a rectangular $Q_1$ function is affine, and its
two slopes are the wind components multiplied by the mixed coefficient. -/
theorem classicalElementResidual_rectangularQ1 (ε f a b c d : ℝ) (w x : V) :
    classicalElementResidual ε (fun _ => f) (fun _ => w) (rectangularQ1 a b c d) x =
      f - w 0 * (b + d * x 1) - w 1 * (c + d * x 0) := by
  rw [classicalElementResidual, laplacian_rectangularQ1, gradient_rectangularQ1,
    EuclideanSpace.real_inner_eq_sum, Fin.sum_univ_two]
  simp
  ring

private def rectPoint (x y : ℝ) : V := WithLp.toLp 2 ![x, y]

private theorem rectPoint_mem {a b c d x y : ℝ}
    (hx₁ : a < x) (hx₂ : x < b) (hy₁ : c < y) (hy₂ : y < d) :
    rectPoint x y ∈ (EuclideanSpace.rect a b c d : Set V) := ⟨hx₁, hx₂, hy₁, hy₂⟩

/-- **Remark 6.10** of [elman2014finite], corrected. On a nondegenerate rectangle with
constant source and wind, the $Q_1$ residual is almost everywhere constant exactly when
both products of a wind component with the mixed coefficient vanish. In particular, affine
shapes with constant data always have constant residual. -/
theorem remark_6_10 {a₁ b₁ a₂ b₂ : ℝ} (h₁ : a₁ < b₁) (h₂ : a₂ < b₂)
    (ε f a b c d : ℝ) (w : V) :
    (∃ K : ℝ, classicalElementResidual ε (fun _ => f) (fun _ => w) (rectangularQ1 a b c d)
      =ᵐ[μ[EuclideanSpace.rect a₁ b₁ a₂ b₂]] fun _ => K) ↔ d * w 0 = 0 ∧ d * w 1 = 0 := by
  simp only [show classicalElementResidual ε (fun _ => f) (fun _ => w)
    (rectangularQ1 a b c d) = fun x => f - w 0 * (b + d * x 1) - w 1 * (c + d * x 0) from
    funext (classicalElementResidual_rectangularQ1 ε f a b c d w)]
  constructor
  · rintro ⟨K, hK⟩
    let T := EuclideanSpace.rect a₁ b₁ a₂ b₂
    have hcont : Continuous (fun x : V => f - w 0 * (b + d * x 1) -
        w 1 * (c + d * x 0)) := by
      exact (continuous_const.sub (continuous_const.mul
        (continuous_const.add (continuous_const.mul (coord 1).continuous)))).sub
        (continuous_const.mul (continuous_const.add (continuous_const.mul (coord 0).continuous)))
    have heq := Measure.eqOn_of_ae_eq hK hcont.continuousOn continuousOn_const
      (by rw [T.isOpen.interior_eq]; exact subset_closure)
    let x := (a₁ + b₁) / 2
    let y := (a₂ + b₂) / 2
    let x' := (x + b₁) / 2
    let y' := (y + b₂) / 2
    have hxy := heq (rectPoint_mem (x := x) (y := y) (by dsimp [x]; linarith)
      (by dsimp [x]; linarith) (by dsimp [y]; linarith) (by dsimp [y]; linarith))
    have hxy' := heq (rectPoint_mem (x := x) (y := y') (by dsimp [x]; linarith)
      (by dsimp [x]; linarith) (by dsimp [y', y]; linarith) (by dsimp [y', y]; linarith))
    have hx'y := heq (rectPoint_mem (x := x') (y := y) (by dsimp [x', x]; linarith)
      (by dsimp [x', x]; linarith) (by dsimp [y]; linarith) (by dsimp [y]; linarith))
    change f - w 0 * (b + d * y) - w 1 * (c + d * x) = K at hxy
    change f - w 0 * (b + d * y') - w 1 * (c + d * x) = K at hxy'
    change f - w 0 * (b + d * y) - w 1 * (c + d * x') = K at hx'y
    have hy : (d * w 0) * (y' - y) = 0 := by linear_combination hxy - hxy'
    have hx : (d * w 1) * (x' - x) = 0 := by linear_combination hxy - hx'y
    exact ⟨(mul_eq_zero.mp hy).resolve_right (by dsimp [y', y]; linarith),
      (mul_eq_zero.mp hx).resolve_right (by dsimp [x', x]; linarith)⟩
  · rintro ⟨h₀, h₁'⟩
    refine ⟨f - w 0 * b - w 1 * c, Filter.Eventually.of_forall fun x => ?_⟩
    linear_combination -x 1 * h₀ - x 0 * h₁'

/-- The unit square, zero source and horizontal unit wind give residual $-y$ for $u_h=xy$.
It is nonconstant even up to a set of volume zero. -/
theorem remark_6_10_counterexample (ε : ℝ) :
    let w : V := WithLp.toLp 2 ![1, 0]
    (∀ x, classicalElementResidual ε (fun _ => 0) (fun _ => w) (rectangularQ1 0 0 0 1) x =
        -x 1) ∧
      ¬ ∃ K : ℝ, classicalElementResidual ε (fun _ => 0) (fun _ => w)
        (rectangularQ1 0 0 0 1) =ᵐ[μ[EuclideanSpace.rect 0 1 0 1]] fun _ => K := by
  dsimp only
  refine ⟨fun x => ?_, fun h => ?_⟩
  · rw [classicalElementResidual_rectangularQ1]
    change 0 - 1 * (0 + 1 * x 1) - 0 * (0 + 1 * x 0) = -x 1
    ring
  · have hz := (remark_6_10 zero_lt_one zero_lt_one ε 0 0 0 0 1
      (WithLp.toLp 2 ![1, 0])).mp h
    have hbad : (1 : ℝ) * 1 = 0 := hz.1
    norm_num at hbad

end Classical

section ReliabilityCounterexample

local notation "U" => EuclideanSpace.rect 0 1 0 1

private theorem unitSquare_bounded : Bornology.IsBounded (↑U : Set V) :=
  Metric.isBounded_closedBall.subset (EuclideanSpace.rect_subset_closedBall 0 1 0 1)

local instance : IsFiniteMeasure (μ[U]) :=
  isFiniteMeasure_restrict.mpr unitSquare_bounded.measure_lt_top.ne

/-- The constant-wind example has strictly positive $L^2$ oscillation for every diffusion
coefficient. The discrete shape is represented by an actual $H^2$ function on the square. -/
theorem remark_6_10_positive_oscillation (ε : ℝ) :
    ∃ u : SobolevEuclidean 2 2 2 U, fn u =ᵐ[μ[U]] rectangularQ1 0 0 0 1 ∧
      0 < elementResidualOscillation (elementResidual ε 0
        (Lp.const ⊤ (μ[U]) (WithLp.toLp 2 ![1, 0]))
        (toLowerOrder ℝ (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis 2 U volume
          (by decide : 1 ≤ 2) u) (sobolevLaplacianL U u)) := by
  let φ := rectangularQ1 0 0 0 1
  let w₀ : V := WithLp.toLp 2 ![1, 0]
  let w := Lp.const ⊤ (μ[U]) w₀
  have hφ : ContDiff ℝ 2 φ := by
    rw [show φ = (fun x : V => x 0 * x 1) from funext (by intro x; simp [φ, rectangularQ1])]
    exact (coord 0).contDiff.mul (coord 1).contDiff
  have hmem := hφ.memSobolev_of_isBounded (μ := volume) unitSquare_bounded 2
  obtain ⟨u, hu⟩ := (hmem.memSobolevMultiIndex
    (b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis)).exists_sobolevMultiIndex
  refine ⟨u, hu, ?_⟩
  let r := elementResidual ε 0 w
    (toLowerOrder ℝ (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis 2 U volume
      (by decide : 1 ≤ 2) u) (sobolevLaplacianL U u)
  have hr : (r : V → ℝ) =ᵐ[μ[U]] classicalElementResidual ε (fun _ => 0) (fun _ => w₀) φ := by
    refine (coeFn_elementResidual_of_classical ε 0 w u hφ.contDiffOn hu).trans ?_
    filter_upwards [Lp.coeFn_zero ℝ 2 (μ[U]), Lp.coeFn_const ⊤ (μ[U]) w₀] with x hx hw
    simp only [classicalElementResidual, hx, show w x = w₀ from hw, Pi.zero_apply]
  let : NeZero (μ[U]) := ⟨fun h => by
    have hz := congrArg (fun μ : Measure V => μ univ) h
    change (volume.restrict (↑U : Set V)) univ = _ at hz
    rw [Measure.restrict_apply_univ] at hz
    exact (EuclideanSpace.rect 0 1 0 1).isOpen.measure_ne_zero volume
      ⟨rectPoint (1/2) (1/2),
        rectPoint_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩ (by simpa using hz)⟩
  change 0 < elementResidualOscillation r
  by_contra! h
  have hz : elementResidualOscillation r = 0 := le_antisymm h (norm_nonneg _)
  obtain ⟨k, hk⟩ := (elementResidualOscillation_eq_zero_iff r).mp hz
  exact (remark_6_10_counterexample ε).2 ⟨k, hr.symm.trans hk⟩

/-- A single rectangular $Q_1$ element with all four nodal values prescribed to be
zero has no free trial or test functions. -/
theorem unitSquareQ1_eq_zero_of_vertexValues {a b c d : ℝ} (v : H[U])
    (hv : fn v =ᵐ[μ[U]] rectangularQ1 a b c d)
    (h00 : rectangularQ1 a b c d (WithLp.toLp 2 ![0, 0]) = 0)
    (h10 : rectangularQ1 a b c d (WithLp.toLp 2 ![1, 0]) = 0)
    (h01 : rectangularQ1 a b c d (WithLp.toLp 2 ![0, 1]) = 0)
    (h11 : rectangularQ1 a b c d (WithLp.toLp 2 ![1, 1]) = 0) : v = 0 := by
  change a + b * 0 + c * 0 + d * (0 * 0) = 0 at h00
  change a + b * 1 + c * 0 + d * (1 * 0) = 0 at h10
  change a + b * 0 + c * 1 + d * (0 * 1) = 0 at h01
  change a + b * 1 + c * 1 + d * (1 * 1) = 0 at h11
  have ha : a = 0 := by linarith
  have hb : b = 0 := by linarith
  have hc : c = 0 := by linarith
  have hd : d = 0 := by linarith
  apply ext_of_fn_ae_eq
  refine hv.trans ?_
  filter_upwards [fn_zero (F := ℝ) (b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis)
    (k := 1) (p := 2) (Ω := U) (μ := volume)] with x hx
  simp [rectangularQ1, ha, hb, hc, hd, hx]

private theorem exists_nonzero_zeroMean_unitSquare :
    ∃ f : L²[U], f ≠ 0 ∧ elementResidualMean f = 0 := by
  let g : V → ℝ := coord 0
  let m := ⨍ x, g x ∂(μ[U])
  have hcont : Continuous (fun x => g x - m) := (coord 0).continuous.sub continuous_const
  have hg := hcont.memLp_restrict_of_isBounded (μ := volume) unitSquare_bounded (2 : ℝ≥0∞)
  let f := hg.toLp (fun x => g x - m)
  have hf : (f : V → ℝ) =ᵐ[μ[U]] (fun x => g x - m) := hg.coeFn_toLp
  refine ⟨f, fun hzero => ?_, ?_⟩
  · have hz := hf.symm.trans (Lp.eq_zero_iff_ae_eq_zero.mp hzero)
    have heq := Measure.eqOn_of_ae_eq hz hcont.continuousOn continuousOn_const
      (by rw [(EuclideanSpace.rect 0 1 0 1).isOpen.interior_eq]; exact subset_closure)
    have h₁ := heq (rectPoint_mem (x := (1/4 : ℝ)) (y := (1/2 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) :
        rectPoint (1/4) (1/2) ∈ (↑U : Set V))
    have h₂ := heq (rectPoint_mem (x := (3/4 : ℝ)) (y := (1/2 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) :
        rectPoint (3/4) (1/2) ∈ (↑U : Set V))
    change (1 : ℝ) / 4 - m = 0 at h₁
    change (3 : ℝ) / 4 - m = 0 at h₂
    linarith
  · rw [elementResidualMean, average_congr hf, average_eq]
    rw [show (∫ x, g x - m ∂(μ[U])) = 0 from integral_sub_average (μ[U]) g, smul_zero]

set_option maxHeartbeats 800000 in
-- The coercivity and load-injectivity lemmas use two presentations of the Sobolev spaces.
private theorem unitSquare_dirichlet_solution (f : L²[U]) (hf : f ≠ 0) :
    ∃ u, IsGalerkinSolution (Elliptic.dirichletForm U) (Elliptic.load U f)
      (SobolevEuclideanZero 2 1 2 U) u ∧ 0 < gradNorm u := by
  obtain ⟨c, hc, hcoer⟩ := Elliptic.dirichletForm_restrict_isCoercive U unitSquare_bounded
  obtain ⟨u, hu, -⟩ := IsGalerkinSolution.existsUnique_of_restrict (ℓ := Elliptic.load U f) hc hcoer
  refine ⟨u, hu, ?_⟩
  have hne : u ≠ 0 := by
    intro hu0
    apply hf
    apply SobolevEuclideanZero.toDualL2_injective
    ext v
    rw [map_zero, zero_apply, SobolevEuclideanZero.toDualL2_apply,
      ← Elliptic.load_apply]
    simpa [hu0] using (hu.2 v v.property).symm
  have hb := ((SesqForm.isCoerciveWith_real_iff _ _).mp hcoer) ⟨u, hu.1⟩
  rw [SesqForm.restrict_apply, Elliptic.dirichletForm_self_eq_gradNorm_sq] at hb
  have hp : 0 < c * ‖(⟨u, hu.1⟩ : SobolevEuclideanZero 2 1 2 U)‖ ^ 2 := by
    have hnorm : 0 < ‖(⟨u, hu.1⟩ : SobolevEuclideanZero 2 1 2 U)‖ :=
      norm_pos_iff.mpr (fun H => hne (congrArg Subtype.val H))
    positivity
  by_contra! h
  have hz : gradNorm u = 0 := le_antisymm h (gradNorm_nonneg u)
  rw [hz, zero_pow (by decide)] at hb
  exact (not_le.mpr hp) hb

/-- **Theorem 6.9** of [elman2014finite], counterexample to (6.65).
On a single unit square with full Dirichlet conditions, the homogeneous $Q_1$ space is
zero. With zero wind and unit diffusion, a nonzero mean-zero source gives a nonzero weak
solution and discrete solution zero. The local correction is zero for any correction
space when every face is Dirichlet, including the space of the interior bubble.
The printed oscillation contribution is zero because it is multiplied by the wind norm. -/
theorem theorem_6_9_counterexample :
    ∃ (f : L²[U]) (u : H[U]),
      f ≠ 0 ∧ elementResidualMean f = 0 ∧
      IsGalerkinSolution (Elliptic.dirichletForm U) (Elliptic.load U f)
        (SobolevEuclideanZero 2 1 2 U) u ∧
      IsGalerkinSolution (Elliptic.dirichletForm U) (Elliptic.load U f) ⊥ 0 ∧
      (∀ (faces : CorrectionFaces U (Fin 4)) (Q : Submodule ℝ H[U]),
        (∀ e, faces.data e = .dirichlet) →
        IsLocalConvectionDiffusionCorrection 1 (elementResidual 1 f 0 0 0) faces Q 0) ∧
      ∀ C : ℝ, ¬ gradNorm (u - 0) ≤ C * Real.sqrt
        (localConvectionDiffusionEstimator (0 : H[U]) ^ 2 +
          ((1 / 1 : ℝ) * ‖(0 : Lp V 2 (μ[U]))‖) ^ 2 *
            elementResidualOscillation (elementResidual 1 f 0 0 0) ^ 2) := by
  obtain ⟨f, hf, hmean⟩ := exists_nonzero_zeroMean_unitSquare
  obtain ⟨u, hu, hpos⟩ := unitSquare_dirichlet_solution f hf
  have hr : elementResidual 1 f 0 0 0 = f := by simp [elementResidual]
  refine ⟨f, u, hf, hmean, hu, ⟨Submodule.zero_mem _, ?_⟩, ?_, ?_⟩
  · intro v hv
    rw [show v = 0 from hv]
    simp
  · intro faces Q hd
    apply (localConvectionDiffusionCorrection_zero 1 _ faces Q ?_ ?_).1
    · rwa [hr]
    · intro e
      rw [hd e]
      rfl
  · intro C
    simpa using (not_le.mpr hpos)

end ReliabilityCounterexample

end ElmanSilvesterWathen.Chapter06
