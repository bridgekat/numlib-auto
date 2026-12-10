/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.Section02
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter06.Section02
import Numlib.Analysis.PDE.Elliptic.Spectral
import Numlib.Analysis.Sobolev.Boundary.Polygon.Trace
import Mathlib.MeasureTheory.Integral.Average

/-!
# Elman, Silvester and Wathen, Section 6.4: Theory of errors

Section 6.4.1 of [elman2014finite] gives the Galerkin gradient best-approximation bound and the mesh
Péclet estimate for conforming triangular $P_1$ and fitted rectangular $Q_1$ discretizations. The
comparison energy retains the natural outflow convection flux. The gradient bound uses the minimum
angle of the triangles or the maximum aspect ratio of the rectangles. Both estimates use an exact
discrete essential lift and closure-continuous nodal interpolation. The triangular and fitted
rectangular streamline diffusion rates are proved in
`ElmanSilvesterWathen.Chapter06.StreamlineError`.

The volume residual, outward diffusive flux residuals, and local correction problem of §6.4.2 of
[elman2014finite] give a gradient estimator and a cell oscillation term. On conforming
triangulations without slit edges, element Green identities and the agreement of Sobolev test traces
assemble the global error equation. The corrections use these same residuals. Stable tests and
reproduction of the mean and edge loads give conditional reliability with an explicit coarse-test
defect.

## Deviations from the source

* **Equations (6.22)–(6.23)** (correction). In the mixed problem the length in the continuity
  constant is the actual Poincaré–Friedrichs constant for the chosen essential boundary, as in the
  correction to Lemma 1.2.
* **Equation (6.48)** (reading). The proof uses $h\|w\|_\infty/\epsilon$, twice the mesh Péclet
  convention of (6.24).
* **Equations (6.61)–(6.62)** (correction). With the exterior normal and the minus sign in (6.62),
  the Neumann residual is the computed normal derivative minus the datum.
* **Remark 6.10** (correction). Constant source and wind can give a nonconstant residual on
  rectangular $Q_1$ cells.
* **Theorem 6.9** (correction). Zero wind suppresses the printed oscillation term even for a nonzero
  exact error with zero local estimators. The corrected weight is $h_T/\epsilon$ under the stated
  residual test stability bounds.

## Not formalized

* Rectangular-mesh residual localization, mesh-uniform coarse and correction-space stability, the
  streamline diffusion bound for the coarse-test defect, and patch efficiency remain open.

* **Section 6.4, estimator efficiency on further fitted meshes.** The local bounds require trace
  liftings and patch interpolation estimates uniform in mesh shape.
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

section TriangulationResidual

open EuclideanSpace

variable {Ω : Opens V} (mesh : Triangulation Ω)

local notation "b₂" => OrthonormalBasis.toBasis (EuclideanSpace.basisFun (Fin 2) ℝ)
local notation "H²[" T "]" => SobolevEuclidean 2 2 2 T
local notation "tr₂" => ENNReal.ofNat_ne_top (n := 2)

/-- Restrict a global $H^1$ function and its weak derivatives to an open triangle. -/
noncomputable def triangulationRestrictH1 (K : mesh.elems) (v : H[Ω]) :
    H[mesh.Kopens K] :=
  restrictL ℝ b₂ 1 2 volume (mesh.Kopens_le K) v

private theorem triangulation_restrictMeasure_le (K : mesh.elems) : μ[mesh.Kopens K] ≤ μ[Ω] :=
  Measure.restrict_mono (mesh.K_subset K) le_rfl

private noncomputable def triangulationCellSource (K : mesh.elems) (f : L²[Ω]) :
    L²[mesh.Kopens K] :=
  Lp.monoMeasureL (triangulation_restrictMeasure_le mesh K) f

private noncomputable def triangulationCellWind (K : mesh.elems) (w : Lp V ⊤ μ[Ω]) :
    Lp V ⊤ μ[mesh.Kopens K] :=
  (Lp.memLp w).mono_measure (triangulation_restrictMeasure_le mesh K) |>.toLp w

/-- View a cell $H^2$ function as an $H^1$ function for the transport form. -/
noncomputable def transportLowerOrder {T : Opens V} (u : H²[T]) : H[T] :=
  toLowerOrderL ℝ b₂ 2 T volume (by decide : 1 ≤ 2) u

/-- The broken volume residual on a triangle, with the global source and wind restricted
to that open element. -/
noncomputable def triangulationCellResidual (ε : ℝ) (f : L²[Ω]) (w : Lp V ⊤ μ[Ω])
    (K : mesh.elems) (U : H²[mesh.Kopens K]) : L²[mesh.Kopens K] :=
  elementResidual ε (triangulationCellSource mesh K f) (triangulationCellWind mesh K w)
    (transportLowerOrder U) (sobolevLaplacianL (mesh.Kopens K) U)

local notation "γ[" K "]" => mesh.elemTraceL 2 tr₂ K
local notation "γΩ" => mesh.traceL 2 tr₂
local notation "λ[" K ", " a "]" => edgeMeasure (K.1 a) (K.1 (a + 1))
local notation "ΓN[" Γ "]" => (frontier (Ω : Set V) \ Γ)

private theorem triangulation_grad_restrict_ae (K : mesh.elems) (u : H[Ω]) :
    gradFn (triangulationRestrictH1 mesh K u) =ᵐ[μ[mesh.Kopens K]] gradFn u := by
  filter_upwards [ae_all_iff.2 fun i : Fin 2 =>
    weakDeriv_restrictL (mesh.Kopens_le K) u (MultiIndexLE.single i)] with x hx
  ext i
  simpa only [gradFn_apply, triangulationRestrictH1] using hx i

private theorem triangulation_volumeForm (ε : ℝ) (f : L²[Ω]) (w : Lp V ⊤ μ[Ω]) (u v : H[Ω]) :
    Elliptic.load Ω f v - convectionDiffusionForm Ω ε w u v =
      ∑ K, (Elliptic.load (mesh.Kopens K) (triangulationCellSource mesh K f)
          (triangulationRestrictH1 mesh K v) -
        convectionDiffusionForm (mesh.Kopens K) ε (triangulationCellWind mesh K w)
          (triangulationRestrictH1 mesh K u) (triangulationRestrictH1 mesh K v)) := by
  have hload : Elliptic.load Ω f v = ∑ K, Elliptic.load (mesh.Kopens K)
      (triangulationCellSource mesh K f) (triangulationRestrictH1 mesh K v) := by
    simp only [Elliptic.load_apply]
    have hi : IntegrableOn (fun x => f x * fn v x) (Ω : Set V) :=
      (Lp.memLp f).integrable_mul (memLp v)
    rw [mesh.setIntegral_eq_sum_K hi]
    refine Finset.sum_congr rfl fun K _ => integral_congr_ae ?_
    filter_upwards [Lp.coeFn_monoMeasureL (triangulation_restrictMeasure_le mesh K) f,
      fn_restrictL (mesh.Kopens_le K) v] with x hf hv
    rw [show triangulationCellSource mesh K f x = f x from hf,
      show fn (triangulationRestrictH1 mesh K v) x = fn v x from hv]
  have hc : convectionForm Ω w u v = ∑ K, convectionForm (mesh.Kopens K)
      (triangulationCellWind mesh K w) (triangulationRestrictH1 mesh K u)
      (triangulationRestrictH1 mesh K v) := by
    simp only [convectionForm_apply]
    have hint := ((Lp.memLp (windDerivative Ω w u)).integrable_mul (memLp v)).congr
      ((coeFn_windDerivative Ω w u).mono fun x hx => congrArg (· * fn v x) hx)
    rw [mesh.setIntegral_eq_sum_K hint]
    refine Finset.sum_congr rfl fun K _ => integral_congr_ae ?_
    have hwind := (Lp.memLp w).mono_measure (triangulation_restrictMeasure_le mesh K)
    filter_upwards [hwind.coeFn_toLp,
      triangulation_grad_restrict_ae mesh K u, fn_restrictL (mesh.Kopens_le K) v] with x hw hu hv
    rw [show triangulationCellWind mesh K w x = w x from hw, hu,
      show fn (triangulationRestrictH1 mesh K v) x = fn v x from hv]
  have hd : Elliptic.dirichletForm Ω u v = ∑ K, Elliptic.dirichletForm (mesh.Kopens K)
      (triangulationRestrictH1 mesh K u) (triangulationRestrictH1 mesh K v) := by
    simp only [Elliptic.dirichletForm_apply]
    have hi : IntegrableOn (fun x => ∑ i : Fin 2, weakDeriv u (MultiIndexLE.single i) x *
        weakDeriv v (MultiIndexLE.single i) x) (Ω : Set V) :=
      integrable_finsetSum _ fun i _ =>
        (Lp.memLp (weakDeriv u (MultiIndexLE.single i))).integrable_mul
          (Lp.memLp (weakDeriv v (MultiIndexLE.single i)))
    rw [mesh.setIntegral_eq_sum_K hi]
    refine Finset.sum_congr rfl fun K _ => integral_congr_ae ?_
    filter_upwards [ae_all_iff.2 (fun i : Fin 2 => weakDeriv_restrictL (mesh.Kopens_le K) u
      (MultiIndexLE.single i)),
      ae_all_iff.2 (fun i : Fin 2 => weakDeriv_restrictL (mesh.Kopens_le K) v
        (MultiIndexLE.single i))] with x hu hv
    refine Finset.sum_congr rfl fun i _ => ?_
    exact congrArg₂ (· * ·) (hu i).symm (hv i).symm
  simp only [convectionDiffusionForm_apply, hload, hc, hd]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]

/-- The outward normal derivative of the broken $H^2$ field on the boundary of a cell. -/
noncomputable def triangulationOutwardFlux (U : ∀ K : mesh.elems, H²[mesh.Kopens K])
    (K : mesh.elems) : V → ℝ :=
  (mesh.elemTraceFamily K).normalTrace (U K)

/-- The flux residual at a triangle-edge incidence. Interior incidences each carry half
of the two outward derivatives. Boundary incidences carry the Neumann mismatch on the
Neumann part and zero on the Dirichlet part. The boundary split may cut an edge. -/
noncomputable def triangulationEdgeResidual (ΓD : Set V)
    (gN : Lp ℝ 2 (mesh.boundaryMeasure.restrict ΓN[ΓD]))
    (U : ∀ K : mesh.elems, H²[mesh.Kopens K]) (K : mesh.elems) (a : Fin 3) : V → ℝ := by
  classical
  exact if h : mesh.IsBoundaryEdge K a then
    ΓN[ΓD].indicator (edgeResidual (.neumann (triangulationOutwardFlux mesh U K) (gN : V → ℝ)))
  else
    edgeResidual (.interior (triangulationOutwardFlux mesh U K)
      (triangulationOutwardFlux mesh U (mesh.partner K a h).1))

private theorem triangulation_inner_normalTrace_eq_sum (K : mesh.elems)
    (U : ∀ K : mesh.elems, H²[mesh.Kopens K]) (v : H[Ω]) :
    let F := mesh.elemTraceFamily K
    ⟪(F.memLp_normalTrace (U K)).toLp (F.normalTrace (U K)), γ[K] v⟫_ℝ =
      ∑ a : Fin 3, ∫ x, triangulationOutwardFlux mesh U K x * γ[K] v x ∂λ[K, a] := by
  let F := mesh.elemTraceFamily K
  let q := triangulationOutwardFlux mesh U K
  let t : Lp ℝ 2 (mesh.elemBoundaryData K).σ := γ[K] v
  change ⟪(F.memLp_normalTrace (U K)).toLp q, t⟫_ℝ = _
  rw [L2.inner_eq_integral_mul]
  have heq : (∫ x, (F.memLp_normalTrace (U K)).toLp q x * t x ∂(mesh.elemBoundaryData K).σ) =
      ∫ x, q x * t x ∂(mesh.elemBoundaryData K).σ :=
    integral_congr_ae ((F.memLp_normalTrace (U K)).coeFn_toLp.mono fun x hx =>
      congrArg (· * t x) hx)
  rw [heq]
  have hi := (F.memLp_normalTrace (U K)).integrable_mul (Lp.memLp (γ[K] v))
  have hE (a : Fin 3) : Integrable (fun x => q x * γ[K] v x) λ[K, a] :=
    hi.mono_measure (edgeMeasure_le_triangleBoundaryMeasure K.1 a)
  change (∫ x, q x * t x ∂triangleBoundaryMeasure (K.1 0) (K.1 1) (K.1 2)) =
    ∑ a : Fin 3, ∫ x, q x * t x ∂λ[K, a]
  rw [Fin.sum_univ_three]
  exact integral_triangleBoundaryMeasure (hE 0) (hE 1) (hE 2)

private theorem triangulation_neumann_pairing {ΓD : Set V} (hΓD : MeasurableSet ΓD)
    (gN : Lp ℝ 2 (mesh.boundaryMeasure.restrict ΓN[ΓD])) (v : H[Ω]) :
    ⟪gN, Lp.monoMeasureL Measure.restrict_le_self (γΩ v)⟫_ℝ =
      ∑ e ∈ mesh.boundaryEdges,
        ∫ x, (ΓN[ΓD].indicator (gN : V → ℝ)) x * γ[e.1] v x ∂λ[e.1, e.2] := by
  have hΓN : MeasurableSet ΓN[ΓD] := isClosed_frontier.measurableSet.diff hΓD
  rw [L2.inner_eq_integral_mul]
  have heq : (∫ x, gN x * (Lp.monoMeasureL Measure.restrict_le_self (γΩ v) :
      Lp ℝ 2 (mesh.boundaryMeasure.restrict ΓN[ΓD])) x ∂mesh.boundaryMeasure.restrict ΓN[ΓD]) =
      ∫ x in ΓN[ΓD], gN x * γΩ v x ∂mesh.boundaryMeasure := by
    exact integral_congr_ae ((Lp.coeFn_monoMeasureL Measure.restrict_le_self (γΩ v)).mono
      fun x hx => congrArg (gN x * ·) hx)
  rw [heq, ← integral_indicator hΓN]
  have hf := (memLp_indicator_iff_restrict hΓN.nullMeasurableSet).mpr (Lp.memLp gN)
  have hi : Integrable (fun x => (ΓN[ΓD].indicator (gN : V → ℝ)) x * γΩ v x)
      mesh.boundaryMeasure := hf.integrable_mul (Lp.memLp (γΩ v))
  simp_rw [Set.indicator_mul_left]
  rw [mesh.integral_boundaryMeasure (fun e he =>
    hi.mono_measure (mesh.edgeMeasure_le_boundaryMeasure (Triangulation.mem_boundaryEdges.1 he)))]
  refine Finset.sum_congr rfl fun e he => integral_congr_ae ?_
  exact (mesh.traceL_ae_eq_triangle tr₂ (Triangulation.mem_boundaryEdges.1 he) v).mono
    fun x hx => congrArg ((ΓN[ΓD].indicator (gN : V → ℝ)) x * ·) hx

private theorem triangulation_edgeResidual_add_partner (hI : mesh.InteriorEdgesSubset)
    {ΓD : Set V} (gN : Lp ℝ 2 (mesh.boundaryMeasure.restrict ΓN[ΓD]))
    (U : ∀ K : mesh.elems, H²[mesh.Kopens K]) (v : H[Ω])
    {K L : mesh.elems} {a b : Fin 3} (h : mesh.IsPartner K a L b) :
    (∫ x, triangulationEdgeResidual mesh ΓD gN U K a x * γ[K] v x ∂λ[K, a]) +
      (∫ x, triangulationEdgeResidual mesh ΓD gN U L b x * γ[L] v x ∂λ[L, b]) =
    (∫ x, triangulationOutwardFlux mesh U K x * γ[K] v x ∂λ[K, a]) +
      (∫ x, triangulationOutwardFlux mesh U L x * γ[L] v x ∂λ[L, b]) := by
  classical
  have hpK := (Triangulation.partner_unique h (mesh.isPartner_partner K a h.not_isBoundaryEdge)).1
  have hpL := (Triangulation.partner_unique h.symm
    (mesh.isPartner_partner L b h.symm.not_isBoundaryEdge)).1
  simp only [triangulationEdgeResidual, dite_eq_right h.not_isBoundaryEdge,
    dite_eq_right h.symm.not_isBoundaryEdge, hpK, hpL]
  rw [h.edgeMeasure_eq]
  let q := triangulationOutwardFlux mesh U K
  let r := triangulationOutwardFlux mesh U L
  let t := γ[K] v
  let s := γ[L] v
  have ht : (t : V → ℝ) =ᵐ[λ[K, a]] s := mesh.traceL_partner_ae_eq hI tr₂ h v
  have hq : MemLp q 2 λ[K, a] :=
    ((mesh.elemTraceFamily K).memLp_normalTrace (U K)).mono_measure
      (edgeMeasure_le_triangleBoundaryMeasure K.1 a)
  have hr : MemLp r 2 λ[K, a] := by
    rw [← h.edgeMeasure_eq]
    exact ((mesh.elemTraceFamily L).memLp_normalTrace (U L)).mono_measure
      (edgeMeasure_le_triangleBoundaryMeasure L.1 b)
  have htLp : MemLp (t : V → ℝ) 2 λ[K, a] :=
    (Lp.memLp t).mono_measure (edgeMeasure_le_triangleBoundaryMeasure K.1 a)
  have hsLp : MemLp (s : V → ℝ) 2 λ[K, a] := htLp.ae_eq ht
  have hhalf (p q : V → ℝ) (hp : MemLp p 2 λ[K, a]) (hq : MemLp q 2 λ[K, a]) :
      MemLp (edgeResidual (.interior p q)) 2 λ[K, a] := (hp.add hq).const_smul (1 / 2 : ℝ)
  have h₁ : Integrable (fun x => edgeResidual (.interior q r) x * t x) λ[K, a] :=
    (hhalf q r hq hr).integrable_mul htLp
  have h₂ : Integrable (fun x => edgeResidual (.interior r q) x * s x) λ[K, a] :=
    (hhalf r q hr hq).integrable_mul hsLp
  have h₃ : Integrable (fun x => q x * t x) λ[K, a] := hq.integrable_mul htLp
  have h₄ : Integrable (fun x => r x * s x) λ[K, a] := hr.integrable_mul hsLp
  change (∫ x, _ ∂λ[K, a]) + (∫ x, _ ∂λ[K, a]) = (∫ x, _ ∂λ[K, a]) + (∫ x, _ ∂λ[K, a])
  rw [← integral_add h₁ h₂, ← integral_add h₃ h₄]
  refine integral_congr_ae (ht.mono fun x hx => ?_)
  change edgeResidual (.interior q r) x * t x + edgeResidual (.interior r q) x * s x =
    q x * t x + r x * s x
  rw [← hx, ← add_mul, ← add_mul]
  exact congrArg (fun f : V → ℝ => f x * t x) (edgeResidual_interior_add q r)

private theorem triangulation_boundaryResidual_pairing {ΓD : Set V} (hΓD : MeasurableSet ΓD)
    (gN : Lp ℝ 2 (mesh.boundaryMeasure.restrict ΓN[ΓD]))
    (U : ∀ K : mesh.elems, H²[mesh.Kopens K]) (v : H[Ω])
    (hv : Lp.monoMeasureL (μ := mesh.boundaryMeasure) (ν := mesh.boundaryMeasure.restrict ΓD)
      Measure.restrict_le_self (γΩ v) = (0 : Lp ℝ 2 (mesh.boundaryMeasure.restrict ΓD)))
    {K : mesh.elems} {a : Fin 3} (hb : mesh.IsBoundaryEdge K a) :
    (∫ x, triangulationEdgeResidual mesh ΓD gN U K a x * γ[K] v x ∂λ[K, a]) =
      (∫ x, triangulationOutwardFlux mesh U K x * γ[K] v x ∂λ[K, a]) -
      (∫ x, (ΓN[ΓD].indicator (gN : V → ℝ)) x * γ[K] v x ∂λ[K, a]) := by
  classical
  let q := triangulationOutwardFlux mesh U K
  let t := γ[K] v
  let g := ΓN[ΓD].indicator (gN : V → ℝ)
  have hΓN : MeasurableSet ΓN[ΓD] := isClosed_frontier.measurableSet.diff hΓD
  have hbμ := mesh.edgeMeasure_le_boundaryMeasure hb
  have ht : MemLp (t : V → ℝ) 2 λ[K, a] :=
    (Lp.memLp t).mono_measure (edgeMeasure_le_triangleBoundaryMeasure K.1 a)
  have hq : MemLp q 2 λ[K, a] :=
    ((mesh.elemTraceFamily K).memLp_normalTrace (U K)).mono_measure
      (edgeMeasure_le_triangleBoundaryMeasure K.1 a)
  have hg : MemLp g 2 λ[K, a] :=
    ((memLp_indicator_iff_restrict hΓN.nullMeasurableSet).mpr (Lp.memLp gN)).mono_measure hbμ
  have hI₁ : Integrable (fun x => q x * t x) λ[K, a] := hq.integrable_mul ht
  have hI₂ : Integrable (fun x => g x * t x) λ[K, a] := hg.integrable_mul ht
  change _ = (∫ x, q x * t x ∂λ[K, a]) - (∫ x, g x * t x ∂λ[K, a])
  rw [← integral_sub hI₁ hI₂, triangulationEdgeResidual, dite_eq_left hb]
  have hzero : (γΩ v : V → ℝ) =ᵐ[mesh.boundaryMeasure.restrict ΓD] 0 :=
    (Lp.coeFn_monoMeasureL Measure.restrict_le_self (γΩ v)).symm.trans
      (Lp.eq_zero_iff_ae_eq_zero.mp hv)
  refine integral_congr_ae ?_
  filter_upwards [ae_mono hbμ ((ae_restrict_iff' hΓD).mp hzero),
    ae_mono hbμ mesh.boundaryData.ae_mem_frontier, mesh.traceL_ae_eq_triangle tr₂ hb v]
    with x hd hfr htrace
  change (ΓN[ΓD].indicator (fun y => q y - gN y)) x * t x = q x * t x - g x * t x
  by_cases hx : x ∈ ΓD
  · have hz : t x = 0 := htrace.symm.trans (hd hx)
    simp [hz]
  · have hxN : x ∈ ΓN[ΓD] := ⟨hfr, hx⟩
    simp only [g, Set.indicator_of_mem hxN]
    ring

private theorem triangulation_residualFlux_sum (hI : mesh.InteriorEdgesSubset)
    {ΓD : Set V} (hΓD : MeasurableSet ΓD)
    (gN : Lp ℝ 2 (mesh.boundaryMeasure.restrict ΓN[ΓD]))
    (U : ∀ K : mesh.elems, H²[mesh.Kopens K]) (v : H[Ω])
    (hv : Lp.monoMeasureL (μ := mesh.boundaryMeasure) (ν := mesh.boundaryMeasure.restrict ΓD)
      Measure.restrict_le_self (γΩ v) = (0 : Lp ℝ 2 (mesh.boundaryMeasure.restrict ΓD))) :
    (∑ K, ∑ a : Fin 3, ∫ x, triangulationEdgeResidual mesh ΓD gN U K a x * γ[K] v x ∂λ[K, a]) =
      (∑ K, ∑ a : Fin 3, ∫ x, triangulationOutwardFlux mesh U K x * γ[K] v x ∂λ[K, a]) -
      ⟪gN, Lp.monoMeasureL Measure.restrict_le_self (γΩ v)⟫_ℝ := by
  classical
  let res (K : mesh.elems) (a : Fin 3) := ∫ x, triangulationEdgeResidual mesh ΓD gN U K a x *
    γ[K] v x ∂λ[K, a]
  let out (K : mesh.elems) (a : Fin 3) := ∫ x, triangulationOutwardFlux mesh U K x *
    γ[K] v x ∂λ[K, a]
  let data (e : mesh.elems × Fin 3) := ∫ x, (ΓN[ΓD].indicator (gN : V → ℝ)) x *
    γ[e.1] v x ∂λ[e.1, e.2]
  have hi := mesh.sum_interior_eq_zero_of_add_partner (fun K a => res K a - out K a)
    (fun K a L b h => by
      have he : res K a + res L b = out K a + out L b :=
        triangulation_edgeResidual_add_partner mesh hI gN U v h
      linarith only [he])
  have he : (∑ K, ∑ a : Fin 3, (res K a - out K a)) = -(∑ e ∈ mesh.boundaryEdges, data e) := by
    rw [← Fintype.sum_prod_type', ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun e : mesh.elems × Fin 3 => mesh.IsBoundaryEdge e.1 e.2), hi, add_zero,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun e he => ?_
    have hb : mesh.IsBoundaryEdge e.1 e.2 := (Finset.mem_filter.mp he).2
    have hh : res e.1 e.2 = out e.1 e.2 - data e :=
      triangulation_boundaryResidual_pairing mesh hΓD gN U v hv hb
    linarith only [hh]
  simp only [Finset.sum_sub_distrib] at he
  rw [triangulation_neumann_pairing mesh hΓD]
  change (∑ K, ∑ a : Fin 3, res K a) = (∑ K, ∑ a : Fin 3, out K a) -
    ∑ e ∈ mesh.boundaryEdges, data e
  linarith only [he]

/-- The assembled residual action with one term for every triangle and each of its
three edge incidences. The test uses its actual broken volume and edge traces. -/
noncomputable def triangulationResidualAction (ε : ℝ) (f : L²[Ω]) (w : Lp V ⊤ μ[Ω])
    (ΓD : Set V) (gN : Lp ℝ 2 (mesh.boundaryMeasure.restrict ΓN[ΓD]))
    (U : ∀ K : mesh.elems, H²[mesh.Kopens K]) (v : H[Ω]) : ℝ :=
  ∑ K, (⟪triangulationCellResidual mesh ε f w K (U K),
        weakDeriv (triangulationRestrictH1 mesh K v) 0⟫_ℝ -
    ε * ∑ a : Fin 3, ∫ x, triangulationEdgeResidual mesh ΓD gN U K a x * γ[K] v x ∂λ[K, a])

/-- The global load minus the discrete form is the broken residual action on any
test with zero Dirichlet trace. The open triangles cover the volume almost
everywhere. The two incidences of an interior edge use their common test trace. -/
theorem triangulationResidualAction_eq_load_sub_form (hI : mesh.InteriorEdgesSubset)
    {ΓD : Set V} (hΓD : MeasurableSet ΓD)
    (ε : ℝ) (f : L²[Ω]) (w : Lp V ⊤ μ[Ω])
    (gN : Lp ℝ 2 (mesh.boundaryMeasure.restrict ΓN[ΓD]))
    (uh v : H[Ω]) (U : ∀ K : mesh.elems, H²[mesh.Kopens K])
    (hU : ∀ K, transportLowerOrder (U K) = triangulationRestrictH1 mesh K uh)
    (hv : Chapter01.poissonBoundaryTrace (mesh.traceFamily hI) ΓD v = 0) :
    convectionDiffusionLoad Ω ε
      (Chapter01.poissonBoundaryTrace (mesh.traceFamily hI) ΓN[ΓD]) f gN v -
      convectionDiffusionForm Ω ε w uh v =
        triangulationResidualAction mesh ε f w ΓD gN U v := by
  have hc (K : mesh.elems) :
      Elliptic.load (mesh.Kopens K) (triangulationCellSource mesh K f)
          (triangulationRestrictH1 mesh K v) -
        convectionDiffusionForm (mesh.Kopens K) ε (triangulationCellWind mesh K w)
          (triangulationRestrictH1 mesh K uh) (triangulationRestrictH1 mesh K v) =
      ⟪triangulationCellResidual mesh ε f w K (U K),
        weakDeriv (triangulationRestrictH1 mesh K v) 0⟫_ℝ -
        ε * ∑ a : Fin 3, ∫ x, triangulationOutwardFlux mesh U K x * γ[K] v x ∂λ[K, a] := by
    let F := mesh.elemTraceFamily K
    have he := convectionDiffusion_cellResidualIdentity F ε (triangulationCellSource mesh K f)
      (triangulationCellWind mesh K w) 0 (U K) (triangulationRestrictH1 mesh K v)
    dsimp only at he
    have hload0 : convectionDiffusionLoad (mesh.Kopens K) ε (F.traceL 2 tr₂)
        (triangulationCellSource mesh K f) 0 (triangulationRestrictH1 mesh K v) =
      Elliptic.load (mesh.Kopens K) (triangulationCellSource mesh K f)
        (triangulationRestrictH1 mesh K v) := by
      have hzero : (innerSL ℝ (0 : Lp ℝ 2 (mesh.elemBoundaryData K).σ)) = 0 := map_zero _
      unfold convectionDiffusionLoad
      rw [hzero, ContinuousLinearMap.zero_comp, smul_zero, add_zero]
    rw [hload0] at he
    simp only [edgeResidual, sub_zero] at he
    change Elliptic.load (mesh.Kopens K) _ _ -
      convectionDiffusionForm (mesh.Kopens K) ε _ (transportLowerOrder (U K)) _ =
      ⟪triangulationCellResidual mesh ε f w K (U K),
        weakDeriv (triangulationRestrictH1 mesh K v) 0⟫_ℝ -
      ε * ⟪(F.memLp_normalTrace (U K)).toLp (F.normalTrace (U K)), γ[K] v⟫_ℝ at he
    rw [hU K, triangulation_inner_normalTrace_eq_sum mesh K U v] at he
    exact he
  have hflux := triangulation_residualFlux_sum mesh hI hΓD gN U v hv
  have hvol := (triangulation_volumeForm mesh ε f w uh v).trans
    (Finset.sum_congr rfl fun K _ => hc K)
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at hvol
  unfold triangulationResidualAction
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hflux]
  change Elliptic.load Ω f v +
      ε * ⟪gN, Lp.monoMeasureL Measure.restrict_le_self (γΩ v)⟫_ℝ -
      convectionDiffusionForm Ω ε w uh v = _
  linarith only [hvol]

/-- **Equations (6.60)–(6.62)** of [elman2014finite] on a conforming triangulation
without slit edges. The exact error pairs with the assembled volume residual,
the two half jumps on interior edges, and the outward derivative minus the
prescribed Neumann datum on the natural boundary. -/
theorem convectionDiffusion_residualIdentity (hI : mesh.InteriorEdgesSubset)
    {ΓD : Set V} (hΓD : MeasurableSet ΓD)
    (ε : ℝ) (f : L²[Ω]) (w : Lp V ⊤ μ[Ω])
    (gD : Lp ℝ 2 (mesh.boundaryMeasure.restrict ΓD))
    (gN : Lp ℝ 2 (mesh.boundaryMeasure.restrict ΓN[ΓD]))
    (u uh v : H[Ω]) (U : ∀ K : mesh.elems, H²[mesh.Kopens K])
    (hU : ∀ K, transportLowerOrder (U K) = triangulationRestrictH1 mesh K uh)
    (hu : IsWeakConvectionDiffusionSolution Ω (mesh.traceFamily hI) ΓD ε w gD gN f u)
    (hv : Chapter01.poissonBoundaryTrace (mesh.traceFamily hI) ΓD v = 0) :
    convectionDiffusionForm Ω ε w (u - uh) v =
      triangulationResidualAction mesh ε f w ΓD gN U v := by
  have he : convectionDiffusionForm Ω ε w u v =
      convectionDiffusionLoad Ω ε
        (Chapter01.poissonBoundaryTrace (mesh.traceFamily hI) ΓN[ΓD]) f gN v := hu.2 v hv
  rw [map_sub, sub_apply, he]
  exact triangulationResidualAction_eq_load_sub_form mesh hI hΓD ε f w gN uh v U hU hv

private theorem triangulationOutwardFlux_memLp (U : ∀ K : mesh.elems, H²[mesh.Kopens K])
    (K : mesh.elems) (a : Fin 3) :
    MemLp (triangulationOutwardFlux mesh U K) 2 λ[K, a] :=
  ((mesh.elemTraceFamily K).memLp_normalTrace (U K)).mono_measure
    (edgeMeasure_le_triangleBoundaryMeasure K.1 a)

private theorem triangulationNeumann_memLp {ΓD : Set V} (hΓD : MeasurableSet ΓD)
    (gN : Lp ℝ 2 (mesh.boundaryMeasure.restrict ΓN[ΓD]))
    {K : mesh.elems} {a : Fin 3} (hb : mesh.IsBoundaryEdge K a) :
    MemLp (ΓN[ΓD].indicator (gN : V → ℝ)) 2 λ[K, a] := by
  have hΓN : MeasurableSet ΓN[ΓD] := isClosed_frontier.measurableSet.diff hΓD
  exact ((memLp_indicator_iff_restrict hΓN.nullMeasurableSet).mpr (Lp.memLp gN)).mono_measure
    (mesh.edgeMeasure_le_boundaryMeasure hb)

private theorem triangulationPartnerFlux_memLp (U : ∀ K : mesh.elems, H²[mesh.Kopens K])
    {K : mesh.elems} {a : Fin 3} (hb : ¬ mesh.IsBoundaryEdge K a) :
    MemLp (triangulationOutwardFlux mesh U (mesh.partner K a hb).1) 2 λ[K, a] := by
  rw [← (mesh.isPartner_partner K a hb).edgeMeasure_eq]
  exact triangulationOutwardFlux_memLp mesh U _ _

private noncomputable def triangulationCorrectionEdgeData {ΓD : Set V} (hΓD : MeasurableSet ΓD)
    (gN : Lp ℝ 2 (mesh.boundaryMeasure.restrict ΓN[ΓD]))
    (U : ∀ K : mesh.elems, H²[mesh.Kopens K]) (K : mesh.elems) (a : Fin 3) :
    ResidualEdgeData (Lp ℝ 2 λ[K, a]) := by
  classical
  let q := triangulationOutwardFlux mesh U K
  let hq := triangulationOutwardFlux_memLp mesh U K a
  have hΓN : MeasurableSet ΓN[ΓD] := isClosed_frontier.measurableSet.diff hΓD
  exact if hb : mesh.IsBoundaryEdge K a then
    .neumann ((hq.indicator hΓN.nullMeasurableSet).toLp (ΓN[ΓD].indicator q))
      ((triangulationNeumann_memLp mesh hΓD gN hb).toLp (ΓN[ΓD].indicator (gN : V → ℝ)))
  else
    .interior (hq.toLp q) ((triangulationPartnerFlux_memLp mesh U hb).toLp
      (triangulationOutwardFlux mesh U (mesh.partner K a hb).1))

/-- Correction face data from the actual triangle traces and flux residuals.
On a boundary incidence the two input normal derivatives are restricted to
the Neumann part before subtraction. -/
noncomputable def triangulationCorrectionFaces {ΓD : Set V} (hΓD : MeasurableSet ΓD)
    (gN : Lp ℝ 2 (mesh.boundaryMeasure.restrict ΓN[ΓD]))
    (U : ∀ K : mesh.elems, H²[mesh.Kopens K]) (K : mesh.elems) :
    CorrectionFaces (mesh.Kopens K) (Fin 3) where
  measure a := λ[K, a]
  trace a := (Lp.monoMeasureL (edgeMeasure_le_triangleBoundaryMeasure K.1 a)).comp
    ((mesh.elemTraceFamily K).traceL 2 tr₂)
  data a := triangulationCorrectionEdgeData mesh hΓD gN U K a

private theorem coeFn_triangulationCorrectionEdgeData {ΓD : Set V} (hΓD : MeasurableSet ΓD)
    (gN : Lp ℝ 2 (mesh.boundaryMeasure.restrict ΓN[ΓD]))
    (U : ∀ K : mesh.elems, H²[mesh.Kopens K]) (K : mesh.elems) (a : Fin 3) :
    ((edgeResidual (triangulationCorrectionEdgeData mesh hΓD gN U K a) :
      Lp ℝ 2 λ[K, a]) : V → ℝ) =ᵐ[λ[K, a]] triangulationEdgeResidual mesh ΓD gN U K a := by
  classical
  have hΓN : MeasurableSet ΓN[ΓD] := isClosed_frontier.measurableSet.diff hΓD
  let q := triangulationOutwardFlux mesh U K
  let hq := triangulationOutwardFlux_memLp mesh U K a
  by_cases hb : mesh.IsBoundaryEdge K a
  · let p := (hq.indicator hΓN.nullMeasurableSet).toLp (ΓN[ΓD].indicator q)
    let g := (triangulationNeumann_memLp mesh hΓD gN hb).toLp (ΓN[ΓD].indicator (gN : V → ℝ))
    rw [triangulationCorrectionEdgeData, triangulationEdgeResidual,
      dite_eq_left hb, dite_eq_left hb]
    change ⇑(p - g) =ᵐ[λ[K, a]] ΓN[ΓD].indicator (fun x => q x - gN x)
    filter_upwards [Lp.coeFn_sub p g, (hq.indicator hΓN.nullMeasurableSet).coeFn_toLp,
      (triangulationNeumann_memLp mesh hΓD gN hb).coeFn_toLp] with x hsub hp hg
    simp only [Pi.sub_apply] at hsub
    rw [hsub, show p x = ΓN[ΓD].indicator q x from hp,
      show g x = ΓN[ΓD].indicator (gN : V → ℝ) x from hg]
    by_cases hx : x ∈ ΓN[ΓD] <;> simp [hx]
  · let p := hq.toLp q
    let r := triangulationOutwardFlux mesh U (mesh.partner K a hb).1
    let hr := triangulationPartnerFlux_memLp mesh U hb
    let s := hr.toLp r
    rw [triangulationCorrectionEdgeData, triangulationEdgeResidual,
      dite_eq_right hb, dite_eq_right hb]
    change ⇑((1 / 2 : ℝ) • (p + s)) =ᵐ[λ[K, a]] fun x => (1 / 2 : ℝ) * (q x + r x)
    filter_upwards [Lp.coeFn_smul (1 / 2 : ℝ) (p + s), Lp.coeFn_add p s,
      hq.coeFn_toLp, hr.coeFn_toLp] with x hmul hadd hp hr
    rw [hmul, Pi.smul_apply, smul_eq_mul, hadd, Pi.add_apply,
      show p x = q x from hp, show s x = r x from hr]

/-- The assembled residual is the sum of full cell loads for the actual
correction faces evaluated on the restrictions of the test. -/
theorem triangulationResidualAction_eq_cellPairings {ΓD : Set V} (hΓD : MeasurableSet ΓD)
    (ε : ℝ) (f : L²[Ω]) (w : Lp V ⊤ μ[Ω])
    (gN : Lp ℝ 2 (mesh.boundaryMeasure.restrict ΓN[ΓD]))
    (U : ∀ K : mesh.elems, H²[mesh.Kopens K]) (v : H[Ω]) :
    triangulationResidualAction mesh ε f w ΓD gN U v =
      ∑ K, let faces := triangulationCorrectionFaces mesh hΓD gN U K
        let vK := triangulationRestrictH1 mesh K v
        (⟪triangulationCellResidual mesh ε f w K (U K), weakDeriv vK 0⟫_ℝ -
          ε * ∑ a, ⟪edgeResidual (faces.data a), faces.trace a vK⟫_ℝ) := by
  unfold triangulationResidualAction
  refine Finset.sum_congr rfl fun K _ => ?_
  congr 2
  apply Finset.sum_congr rfl
  intro a _
  let q := edgeResidual (triangulationCorrectionEdgeData mesh hΓD gN U K a)
  let t := Lp.monoMeasureL (edgeMeasure_le_triangleBoundaryMeasure K.1 a) (γ[K] v)
  change (∫ x, _ ∂λ[K, a]) = ⟪q, t⟫_ℝ
  rw [L2.inner_eq_integral_mul]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_triangulationCorrectionEdgeData mesh hΓD gN U K a,
    Lp.coeFn_monoMeasureL (edgeMeasure_le_triangleBoundaryMeasure K.1 a) (γ[K] v)]
    with x hq ht
  rw [show q x = _ from hq, show t x = _ from ht]

end TriangulationResidual

section Reliability

variable {n : ℕ} {T : Opens (FlowSpace n)} {E : Type*} [Fintype E]

/-- A cell's full residual load is the correction load using the mean plus a volume
pairing with the centered residual. The edge contributions are identical. -/
theorem localResidual_split [IsFiniteMeasure (μ[T])] (ε : ℝ) (r : L²[T])
    (faces : CorrectionFaces T E) (v : H[T]) :
    (⟪r, weakDeriv v 0⟫_ℝ - ε * ∑ a, ⟪edgeResidual (faces.data a), faces.trace a v⟫_ℝ) =
      localCorrectionLoad ε (elementResidualMean r) faces v +
        ⟪r - Lp.const 2 (μ[T]) (elementResidualMean r), weakDeriv v 0⟫_ℝ := by
  rw [localCorrectionLoad_apply, inner_sub_left]
  ring

/-- Test the local correction with a bubble that reproduces the mean and edge load
of the residual test. The remaining term is the volume oscillation. -/
theorem localResidual_le_estimator_add_oscillation [IsFiniteMeasure (μ[T])]
    {ε : ℝ} (hε : 0 ≤ ε) (r : L²[T]) (faces : CorrectionFaces T E)
    (Q : Submodule ℝ H[T]) (u v b : H[T])
    (hu : IsLocalConvectionDiffusionCorrection ε r faces Q u) (hb : b ∈ Q)
    (hmatch : localCorrectionLoad ε (elementResidualMean r) faces v =
      localCorrectionLoad ε (elementResidualMean r) faces b) :
    (⟪r, weakDeriv v 0⟫_ℝ - ε * ∑ a, ⟪edgeResidual (faces.data a), faces.trace a v⟫_ℝ) ≤
      ε * localConvectionDiffusionEstimator u * gradNorm b +
        elementResidualOscillation r * ‖weakDeriv v 0‖ := by
  have he : ε * Elliptic.dirichletForm T u b =
      localCorrectionLoad ε (elementResidualMean r) faces b := hu.2 b hb
  rw [localResidual_split, hmatch, ← he, mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left
    ((le_abs_self _).trans (Elliptic.abs_dirichletForm_le T u b)) hε)
    ((le_abs_self _).trans (abs_real_inner_le_norm _ _))

/-- On a homogeneous Dirichlet test shared with the conforming Galerkin space,
the coarse residual is zero. -/
theorem convectionDiffusion_errorForm_eq_zero_of_galerkin {Ω : Opens (FlowSpace n)}
    {σD : Measure (FlowSpace n)} (traceD : H[Ω] →L[ℝ] Lp ℝ 2 σD) (gD : Lp ℝ 2 σD)
    (a : SesqForm ℝ H[Ω]) (ℓ : H[Ω] →L[ℝ] ℝ)
    (u uh χ : H[Ω]) (hu : IsWeakConvectionDiffusionSolutionForForm Ω traceD gD a ℓ u)
    (hχ : traceD χ = 0) (hgal : a uh χ = ℓ χ) : a (u - uh) χ = 0 := by
  rw [map_sub, sub_apply, hu.2 χ hχ, hgal, sub_self]

end Reliability

section GalerkinOrthogonality

variable {n : ℕ} {Ω : Opens (FlowSpace n)} {σD : Measure (FlowSpace n)}
  {traceD : H[Ω] →L[ℝ] Lp ℝ 2 σD} {gD : Lp ℝ 2 σD}
  {a : SesqForm ℝ H[Ω]} {ℓ : H[Ω] →L[ℝ] ℝ} {S : Submodule ℝ H[Ω]}
  {lift u uh : H[Ω]}

/-- Every trial with an exact Dirichlet lift and a homogeneous conforming
increment has the prescribed essential trace. -/
theorem convectionDiffusionGalerkin_trace_eq (hS : S ≤ traceD.ker)
    (hlift : traceD lift = gD) {v : H[Ω]} (hv : v - lift ∈ S) : traceD v = gD := by
  have hz : traceD (v - lift) = 0 := hS hv
  rwa [map_sub, hlift, sub_eq_zero] at hz

/-- Equation (6.46) of [elman2014finite]. The continuous and conforming discrete
equations have the same load, including the natural boundary term. -/
theorem convectionDiffusionGalerkin_orthogonal (hS : S ≤ traceD.ker)
    (hu : IsWeakConvectionDiffusionSolutionForForm Ω traceD gD a ℓ u)
    (huh : IsConvectionDiffusionGalerkin a ℓ S lift uh) (v : S) :
    a (u - uh) v = 0 :=
  convectionDiffusion_errorForm_eq_zero_of_galerkin traceD gD a ℓ u uh v hu
    (hS v.property) (huh.2 v v.property)

/-- The Galerkin error energy can be tested against the error to any member of
the affine discrete trial space, as in (6.47). -/
theorem convectionDiffusionGalerkin_energy_identity (hS : S ≤ traceD.ker)
    (hu : IsWeakConvectionDiffusionSolutionForForm Ω traceD gD a ℓ u)
    (huh : IsConvectionDiffusionGalerkin a ℓ S lift uh)
    (v : H[Ω]) (hv : v - lift ∈ S) :
    a (u - uh) (u - uh) = a (u - uh) (u - v) := by
  have hz : v - uh ∈ S := by
    rw [show v - uh = (v - lift) - (uh - lift) by abel]
    exact S.sub_mem hv huh.1
  calc
    a (u - uh) (u - uh) = a (u - uh) (u - v + (v - uh)) :=
      congrArg (a (u - uh)) (by abel)
    _ = _ := by
      rw [map_add, convectionDiffusionGalerkin_orthogonal hS hu huh ⟨v - uh, hz⟩, add_zero]

end GalerkinOrthogonality

section GalerkinError

open Chapter01

variable {n : ℕ} {Ω : Opens (FlowSpace n)} {B : BoundaryData Ω}
  {ΓD : Set (FlowSpace n)} {ε : ℝ} {W : FlowSpace n → FlowSpace n}
  (T : B.TraceFamily) (hd : SobolevEuclidean.HasSmoothDensity n 2 Ω)
  (hW₀ : ContinuousOn W (closure (Ω : Set (FlowSpace n))))
  (hW : ContDiffOnClosure ℝ 1 W (Ω : Set (FlowSpace n)))
  (hdiv : EuclideanSpace.div W =ᵐ[μ[Ω]] 0) (hΓD : MeasurableSet ΓD)

local notation "ΓN[" Ω ", " D "]" => (frontier (Ω : Set _) \ D)
local notation "I₂[" Ω "]" =>
  (fnL ℝ (OrthonormalBasis.toBasis (EuclideanSpace.basisFun (Fin _) ℝ)) 1 2 Ω volume)

variable {gD : Lp ℝ 2 (B.σ.restrict ΓD)}
  {S : Submodule ℝ H[Ω]} {lift u uh : H[Ω]}
  {a : SesqForm ℝ H[Ω]} {ℓ : H[Ω] →L[ℝ] ℝ}
  (ha : a = convectionDiffusionForm Ω ε (closureWindLp B hW₀))
  (hS : S ≤ (poissonBoundaryTrace T ΓD).ker) (hlift : poissonBoundaryTrace T ΓD lift = gD)
  (hu : IsWeakConvectionDiffusionSolutionForForm Ω (poissonBoundaryTrace T ΓD) gD a ℓ u)
  (huh : IsConvectionDiffusionGalerkin a ℓ S lift uh)

set_option maxHeartbeats 650000 in
-- Elaborating the Sobolev trace and form maps requires extra heartbeats.
include hd hW hdiv hΓD ha hS hlift hu huh in
/-- Equations (6.47) and (6.49) with the Neumann wind flux retained on the
left. The error has homogeneous Dirichlet trace because the lift is exact. -/
theorem convectionDiffusionGalerkin_energy_flux_le (hε : 0 ≤ ε)
    (v : H[Ω]) (hv : v - lift ∈ S) :
    ε * gradNorm (u - uh) ^ 2 +
      (∫ x in ΓN[Ω, ΓD], (T.traceL 2 ENNReal.ofNat_ne_top (u - uh) : FlowSpace n → ℝ) x ^ 2 *
        ⟪W x, B.ν x⟫_ℝ ∂B.σ) / 2 ≤
      gradNorm (u - uh) *
        (ε * gradNorm (u - v) + ‖closureWindLp B hW₀‖ * ‖I₂[Ω] (u - v)‖) := by
  have htrace : poissonBoundaryTrace T ΓD (u - uh) = 0 := by
    rw [map_sub, show poissonBoundaryTrace T ΓD u = gD from hu.1,
      convectionDiffusionGalerkin_trace_eq hS hlift huh.1, sub_self]
  rw [← convectionDiffusion_self_eq_gradNorm_sq_add_flux T hd hW₀ hW hdiv hΓD ε _ htrace,
    ← ha, convectionDiffusionGalerkin_energy_identity hS hu huh v hv, ha,
    convectionDiffusionForm_apply]
  calc
    _ ≤ ε * (gradNorm (u - uh) * gradNorm (u - v)) +
        ‖closureWindLp B hW₀‖ * gradNorm (u - uh) * ‖I₂[Ω] (u - v)‖ :=
      add_le_add (mul_le_mul_of_nonneg_left
        ((le_abs_self _).trans (Elliptic.abs_dirichletForm_le Ω _ _)) hε)
        ((le_abs_self _).trans (abs_convectionForm_le Ω (closureWindLp B hW₀) _ _))
    _ = _ := by ring

variable (hN : ∀ᵐ x ∂B.σ.restrict ΓN[Ω, ΓD], 0 ≤ ⟪W x, B.ν x⟫_ℝ) (hε : 0 < ε)

set_option maxHeartbeats 650000 in
-- Elaborating the Sobolev trace and form maps requires extra heartbeats.
include hd hW hdiv hΓD ha hS hlift hu huh hN hε in
/-- The comparison estimate (6.49). On the natural boundary the outgoing
convection flux is nonnegative, so the diagonal controls the gradient. -/
theorem convectionDiffusionGalerkin_gradient_le (v : H[Ω]) (hv : v - lift ∈ S) :
    gradNorm (u - uh) ≤ gradNorm (u - v) + (‖closureWindLp B hW₀‖ / ε) * ‖I₂[Ω] (u - v)‖ := by
  have hf := convectionDiffusionGalerkin_energy_flux_le T hd hW₀ hW hdiv hΓD
    ha hS hlift hu huh hε.le v hv
  have hflux : 0 ≤ ∫ x in ΓN[Ω, ΓD],
      (T.traceL 2 ENNReal.ofNat_ne_top (u - uh) : FlowSpace n → ℝ) x ^ 2 *
        ⟪W x, B.ν x⟫_ℝ ∂B.σ :=
    integral_nonneg_of_ae (hN.mono fun x hx => mul_nonneg (sq_nonneg _) hx)
  let E := gradNorm (u - uh)
  have henergy : ε * E ^ 2 ≤
      E * (ε * gradNorm (u - v) + ‖closureWindLp B hW₀‖ * ‖I₂[Ω] (u - v)‖) :=
    (le_add_of_nonneg_right (div_nonneg hflux (by norm_num : (0 : ℝ) ≤ 2))).trans hf
  by_cases hE : E = 0
  · change E ≤ _
    rw [hE]
    exact add_nonneg (gradNorm_nonneg _) (by positivity)
  · change E ≤ _
    have he : 0 < E := lt_of_le_of_ne (gradNorm_nonneg _) (Ne.symm hE)
    apply le_of_mul_le_mul_left _ (mul_pos hε he)
    calc
      ε * E * E = ε * E ^ 2 := by ring
      _ ≤ E * (ε * gradNorm (u - v) + ‖closureWindLp B hW₀‖ * ‖I₂[Ω] (u - v)‖) := henergy
      _ = _ := by field_simp [hε.ne']

set_option maxHeartbeats 650000 in
-- Elaborating the Sobolev trace and form maps requires extra heartbeats.
include hd hW hdiv hΓD ha hS hlift hu huh hN hε in
/-- The pointwise gradient bound (6.22)–(6.23). Here $L$ is a valid mixed
Poincaré–Friedrichs constant on the common homogeneous trace space. -/
theorem convectionDiffusionGalerkin_gradientQuasiOptimal {L : ℝ}
    (hP : ∀ z : H[Ω], poissonBoundaryTrace T ΓD z = 0 → ‖I₂[Ω] z‖ ≤ L * gradNorm z)
    (v : H[Ω]) (hv : v - lift ∈ S) :
    gradNorm (u - uh) ≤ (1 + ‖closureWindLp B hW₀‖ * L / ε) * gradNorm (u - v) := by
  have hz : poissonBoundaryTrace T ΓD (u - v) = 0 := by
    rw [map_sub, show poissonBoundaryTrace T ΓD u = gD from hu.1,
      convectionDiffusionGalerkin_trace_eq hS hlift hv, sub_self]
  calc
    _ ≤ gradNorm (u - v) + (‖closureWindLp B hW₀‖ / ε) * ‖I₂[Ω] (u - v)‖ :=
      convectionDiffusionGalerkin_gradient_le T hd hW₀ hW hdiv hΓD ha hS hlift hu huh hN hε v hv
    _ ≤ gradNorm (u - v) + (‖closureWindLp B hW₀‖ / ε) * (L * gradNorm (u - v)) :=
      add_le_add (le_refl _) (mul_le_mul_of_nonneg_left (hP _ hz)
        (div_nonneg (norm_nonneg (closureWindLp B hW₀)) hε.le))
    _ = _ := by ring

set_option maxHeartbeats 650000 in
-- Elaborating the Sobolev trace and form maps requires extra heartbeats.
include hd hW hdiv hΓD ha hS hlift hu huh hN hε in
/-- **Theorem 6.3** of [elman2014finite]. The gradient error is at most the
best error in the affine discrete trial space times $1+\|w\|_\infty L/\epsilon$.
The natural boundary can contain outflow and characteristic portions.
For mixed boundary data $L$ is the Poincaré–Friedrichs constant of the actual
homogeneous trace space. -/
theorem theorem_6_3 {L : ℝ} (hL : 0 ≤ L)
    (hP : ∀ z : H[Ω], poissonBoundaryTrace T ΓD z = 0 → ‖I₂[Ω] z‖ ≤ L * gradNorm z) :
    gradNorm (u - uh) ≤ (1 + ‖closureWindLp B hW₀‖ * L / ε) *
      ⨅ v : S, gradNorm (u - (lift + (v : H[Ω]))) := by
  let C := 1 + ‖closureWindLp B hW₀‖ * L / ε
  have hC : 0 < C := by dsimp [C]; positivity
  let F (v : S) : ℝ := gradNorm (u - (lift + (v : H[Ω])))
  have hpoint (v : S) : gradNorm (u - uh) / C ≤ F v := by
    have htrial : (lift + (v : H[Ω])) - lift ∈ S := by
      rw [add_sub_cancel_left]
      exact v.property
    have hb : gradNorm (u - uh) ≤ C * F v :=
      convectionDiffusionGalerkin_gradientQuasiOptimal T hd hW₀ hW hdiv hΓD
        ha hS hlift hu huh hN hε hP _ htrial
    exact (div_le_iff₀' hC).mpr hb
  have hbound : gradNorm (u - uh) / C ≤ ⨅ v : S, F v := le_ciInf hpoint
  exact (div_le_iff₀' hC).mp hbound

set_option maxHeartbeats 650000 in
-- Elaborating the Sobolev trace and form maps requires extra heartbeats.
include hd hW hdiv hΓD hε in
/-- A fixed mixed problem on a connected domain with compact inclusion and
positive-measure essential boundary has a single mesh-independent constant in
Theorem 6.3. The essential boundary contains inflow almost everywhere. -/
theorem theorem_6_3_of_inflow
    (hΩ : IsPreconnected (Ω : Set (FlowSpace n))) (hΓ : B.σ ΓD ≠ 0)
    (hcompact : IsCompactEmbedding (I₂[Ω]).toLinearMap)
    (hin : ∀ᵐ x ∂B.σ, ⟪W x, B.ν x⟫_ℝ < 0 → x ∈ ΓD) :
    ∃ L : ℝ, 0 < L ∧
      (∀ z : H[Ω], poissonBoundaryTrace T ΓD z = 0 → ‖I₂[Ω] z‖ ≤ L * gradNorm z) ∧
      ∀ {gD : Lp ℝ 2 (B.σ.restrict ΓD)} {S : Submodule ℝ H[Ω]} {lift u uh : H[Ω]}
        {a : SesqForm ℝ H[Ω]} {ℓ : H[Ω] →L[ℝ] ℝ},
        a = convectionDiffusionForm Ω ε (closureWindLp B hW₀) →
        S ≤ (poissonBoundaryTrace T ΓD).ker → poissonBoundaryTrace T ΓD lift = gD →
        IsWeakConvectionDiffusionSolutionForForm Ω (poissonBoundaryTrace T ΓD) gD a ℓ u →
        IsConvectionDiffusionGalerkin a ℓ S lift uh →
        gradNorm (u - uh) ≤ (1 + ‖closureWindLp B hW₀‖ * L / ε) *
          ⨅ v : S, gradNorm (u - (lift + (v : H[Ω]))) := by
  obtain ⟨L, hL, hP⟩ := lemma_1_2 T hΓ hΩ hcompact
  refine ⟨L, hL, hP, ?_⟩
  intro gD S lift u uh a ℓ ha hS hlift hu huh
  exact theorem_6_3 T hd hW₀ hW hdiv hΓD ha hS hlift hu huh
    (normalWind_nonneg_neumann_of_inflow (B := B) hΓD hin) hε hL.le hP

set_option maxHeartbeats 650000 in
-- Elaborating the Sobolev trace and form maps requires extra heartbeats.
include hd hW hdiv hΓD ha hS hlift hu huh hN hε in
/-- Equation (6.48) from an affine trial satisfying first-order gradient and
second-order volume approximation bounds. The factor uses the Péclet
convention of this estimate, $h\|w\|_\infty/\epsilon$. -/
theorem convectionDiffusionGalerkin_hessianBound_of_approximation
    (v : H[Ω]) (hv : v - lift ∈ S) {C₀ C₁ h D₂ : ℝ}
    (hh : 0 ≤ h) (hD₂ : 0 ≤ D₂)
    (hg : gradNorm (u - v) ≤ C₁ * h * D₂)
    (hvol : ‖I₂[Ω] (u - v)‖ ≤ C₀ * h ^ 2 * D₂) :
    gradNorm (u - uh) ≤ max C₀ C₁ * (1 + h * ‖closureWindLp B hW₀‖ / ε) * h * D₂ := by
  calc
    _ ≤ gradNorm (u - v) + (‖closureWindLp B hW₀‖ / ε) * ‖I₂[Ω] (u - v)‖ :=
      convectionDiffusionGalerkin_gradient_le T hd hW₀ hW hdiv hΓD ha hS hlift hu huh hN hε v hv
    _ ≤ C₁ * h * D₂ + (‖closureWindLp B hW₀‖ / ε) * (C₀ * h ^ 2 * D₂) :=
      add_le_add hg (mul_le_mul_of_nonneg_left hvol
        (div_nonneg (norm_nonneg (closureWindLp B hW₀)) hε.le))
    _ ≤ max C₀ C₁ * h * D₂ + (‖closureWindLp B hW₀‖ / ε) * (max C₀ C₁ * h ^ 2 * D₂) :=
      add_le_add
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hh) hD₂)
        (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)) hD₂)
          (div_nonneg (norm_nonneg _) hε.le))
    _ = _ := by ring

end GalerkinError

section TriangularGalerkinError

open Chapter01

set_option maxHeartbeats 650000 in
-- The nodal and trace spaces have several reducible inclusions.
/-- **Theorem 6.4** of [elman2014finite], on conforming triangular $P_1$
meshes. The constants are uniform in the wind, mesh and diffusivity before
the explicit minimum-angle and Péclet factors. The Dirichlet data admit a
piecewise affine lift with the exact trace. The natural load is scaled by
viscosity, and inflow lies in the designated essential edges almost everywhere. -/
theorem theorem_6_4_triangularP1 :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∃ C₁ : ℝ, 0 ≤ C₁ ∧
      ∀ {Ω : Opens V} (mesh : Triangulation Ω) (hI : mesh.InteriorEdgesSubset)
        (edges : Finset (mesh.elems × Fin 3)),
        (∀ e ∈ edges, mesh.IsBoundaryEdge e.1 e.2) →
        IsSobolevExtensionDomainAll 2 Ω → SobolevEuclidean.HasSmoothDensity 2 2 Ω →
        ∀ (θ : ℝ), 0 < θ → θ ≤ Real.pi / 3 →
        (∀ e, θ ≤ poissonTriangleMinAngle (poissonTriangleSimplex mesh e)) →
        ∀ {W : V → V} (hW₀ : ContinuousOn W (closure (Ω : Set V))),
          ContDiffOnClosure ℝ 1 W (Ω : Set V) → EuclideanSpace.div W =ᵐ[μ[Ω]] 0 →
        let ΓD := poissonP1EssentialEdges mesh edges
        let ΓN := frontier (Ω : Set V) \ ΓD
        let F := mesh.traceFamily hI
        let w := closureWindLp mesh.boundaryData hW₀
        let S := (triangleFreeNodalSpace (conformingTriangleP1 mesh) ΓD).map
          (mesh.polySpace 2 1).subtype
        (∀ᵐ x ∂mesh.boundaryData.σ, ⟪W x, mesh.boundaryData.ν x⟫_ℝ < 0 → x ∈ ΓD) →
        ∀ {ε : ℝ}, 0 < ε →
        ∀ (gD : Lp ℝ 2 (mesh.boundaryData.σ.restrict ΓD))
          (gN : Lp ℝ 2 (mesh.boundaryData.σ.restrict ΓN)) (f : L²[Ω])
          (lift : mesh.polySpace 2 1) (u : SobolevEuclidean 2 2 2 Ω) (uh : H[Ω]),
        poissonBoundaryTrace F ΓD lift.val = gD →
        IsWeakConvectionDiffusionSolution Ω F ΓD ε w gD gN f (poissonH2ToH1 u) →
        IsConvectionDiffusionGalerkin (convectionDiffusionForm Ω ε w)
          (convectionDiffusionLoad Ω ε (poissonBoundaryTrace F ΓN) f gN) S lift.val uh →
        gradNorm (poissonH2ToH1 u - uh) ≤
          max C₀ (C₁ / Real.sin θ) * (1 + mesh.meshSize * ‖w‖ / ε) *
            mesh.meshSize * Real.sqrt (poissonHessianSq u) := by
  obtain ⟨C₀, hC₀, hL2⟩ := poissonP1Interpolation_L2_le
  obtain ⟨C₁, hC₁, hgrad⟩ := poissonP1Interpolation_gradNorm_le
  refine ⟨C₀, hC₀, C₁, hC₁, ?_⟩
  intro Ω mesh hI edges hboundary hExt hd θ hθ hθ' hangle W hW₀ hW hdiv
    ΓD ΓN F w S hin ε hε gD gN f lift u uh hlift hu huh
  obtain ⟨v, hv, hc⟩ := exists_poissonH2_continuous_representative hExt mesh.isBounded u
  let I := poissonP1Interpolant mesh v
  have hztrace : poissonBoundaryTrace F ΓD (poissonH2ToH1 u - lift.val) = 0 := by
    rw [map_sub, show poissonBoundaryTrace F ΓD (poissonH2ToH1 u) = gD from hu.1,
      hlift, sub_self]
  have hrep : fn (poissonH2ToH1 u - lift.val) =ᵐ[μ[Ω]] v - mesh.polySpaceRep 2 lift :=
    (fn_sub _ _).trans (hv.sub (mesh.fn_ae_eq_polySpaceRep 2 lift))
  have hnodal := poissonP1EssentialEdges_eq_zero_of_trace mesh hI edges hboundary
    (poissonH2ToH1 u - lift.val) hrep (hc.sub (mesh.continuousOn_polySpaceRep 2 lift)) hztrace
  have htrial : I.val - lift.val ∈ S := by
    refine ⟨I - lift, ?_, rfl⟩
    intro i hi
    change globalSimplicialNodalSpaces (conformingTriangleP1 mesh) (I - lift) i = 0
    rw [map_sub, Pi.sub_apply, globalSimplicialNodalSpaces_apply,
      globalSimplicialNodalSpaces_apply]
    let j : TriangleGlobalNode mesh EuclideanSpace.referenceTriangleVertex := i
    exact (congrArg (fun z : ℝ => z - mesh.polySpaceRep 2 lift i.val)
      (poissonP1Interpolant_apply_node mesh v j)).trans (hnodal hi)
  have hΓ := measurableSet_poissonP1EssentialEdges mesh edges
  exact convectionDiffusionGalerkin_hessianBound_of_approximation F hd hW₀ hW hdiv hΓ rfl
    (poissonP1FreeNodalSpace_le_traceKer mesh hI edges) hlift
    (show IsWeakConvectionDiffusionSolutionForForm Ω (poissonBoundaryTrace F ΓD) gD _
      (convectionDiffusionLoad Ω ε (poissonBoundaryTrace F ΓN) f gN) (poissonH2ToH1 u) from hu)
    huh
    (normalWind_nonneg_neumann_of_inflow hΓ hin) hε I.val htrial
    mesh.meshSize_nonneg (Real.sqrt_nonneg _)
    (hgrad mesh u v hv hc θ hθ hθ' hangle) (hL2 mesh u v hv hc)

end TriangularGalerkinError

section RectangularGalerkinError

open Chapter01

set_option maxHeartbeats 850000 in
-- The rectangular nodal, trace, and Sobolev restriction types elaborate together.
/-- **Theorem 6.4** of [elman2014finite], on fitted rectangular $Q_1$ meshes.
The Dirichlet lift has the exact essential trace. The aspect-ratio bound
enters the gradient interpolation estimate, while the volume estimate is
independent of the aspect ratio. -/
theorem theorem_6_4_rectangularQ1 :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∃ C₁ : ℝ, 0 ≤ C₁ ∧
      ∀ {Ω : Opens V} {I : Type*} [Fintype I] [Nonempty I]
        (M : PoissonRectangleQ1Mesh Ω I) (hI : M.triangulation.InteriorEdgesSubset)
        (sides : Finset (I × Fin 4)), M.AreBoundarySides sides →
        IsSobolevExtensionDomainAll 2 Ω → SobolevEuclidean.HasSmoothDensity 2 2 Ω →
        ∀ β : ℝ, 0 ≤ β → (∀ i, (M.cells i).aspect ≤ β) →
        ∀ {W : V → V} (hW₀ : ContinuousOn W (closure (Ω : Set V))),
          ContDiffOnClosure ℝ 1 W (Ω : Set V) → EuclideanSpace.div W =ᵐ[μ[Ω]] 0 →
        let ΓD := M.essentialSides sides
        let ΓN := frontier (Ω : Set V) \ ΓD
        let F := M.triangulation.traceFamily hI
        let w := closureWindLp M.triangulation.boundaryData hW₀
        let S := M.q1TestSpace F sides
        (∀ᵐ x ∂M.triangulation.boundaryData.σ,
          ⟪W x, M.triangulation.boundaryData.ν x⟫_ℝ < 0 → x ∈ ΓD) →
        ∀ {ε : ℝ}, 0 < ε →
        ∀ (gD : Lp ℝ 2 (M.triangulation.boundaryData.σ.restrict ΓD))
          (gN : Lp ℝ 2 (M.triangulation.boundaryData.σ.restrict ΓN)) (f : L²[Ω])
          (g : V → ℝ) (u : SobolevEuclidean 2 2 2 Ω) (uh : H[Ω]),
        ContinuousOn g ΓD →
        (gD : V → ℝ) =ᵐ[M.triangulation.boundaryData.σ.restrict ΓD] g →
        poissonBoundaryTrace F ΓD (M.q1EssentialLift g) = gD →
        IsWeakConvectionDiffusionSolution Ω F ΓD ε w gD gN f (poissonH2ToH1 u) →
        IsConvectionDiffusionGalerkin (convectionDiffusionForm Ω ε w)
          (convectionDiffusionLoad Ω ε (poissonBoundaryTrace F ΓN) f gN) S
            (M.q1EssentialLift g) uh →
        gradNorm (poissonH2ToH1 u - uh) ≤
          max C₀ (C₁ * β) * (1 + M.meshSize * ‖w‖ / ε) *
            M.meshSize * Real.sqrt (poissonHessianSq u) := by
  obtain ⟨C₀, hC₀, hL2⟩ := poissonQ1Interpolation_L2_le
  obtain ⟨C₁, hC₁, hgrad⟩ := poissonQ1Interpolation_gradNorm_le
  refine ⟨C₀, hC₀, C₁, hC₁, ?_⟩
  intro Ω I _ _ M hI sides hs hExt hd β hβ hasp W hW₀ hW hdiv
    ΓD ΓN F w S hin ε hε gD gN f g u uh hcg hdata hlift hu huh
  obtain ⟨v, hv, hcv⟩ := exists_poissonH2_continuous_representative hExt
    M.triangulation.isBounded u
  let iv := M.q1Interp v
  have hsize : 0 ≤ M.meshSize := by
    obtain ⟨i⟩ := (inferInstance : Nonempty I)
    exact ((M.cells i).width_pos.le.trans (le_max_left _ _)).trans (M.size_le_meshSize i)
  have htrace : poissonBoundaryTrace F ΓD (poissonH2ToH1 u) = gD := hu.1
  have hagree := M.agreeOnSideVertices_of_trace hI sides hs (poissonH2ToH1 u)
    hv hcv hcg (htrace.symm ▸ hdata)
  have htrial : iv - M.q1EssentialLift g ∈ S := M.q1Interp_mem_trial F sides hagree
  have hfree : S ≤ (poissonBoundaryTrace F ΓD).ker := inf_le_right
  have hΓ := M.measurableSet_essentialSides sides
  exact convectionDiffusionGalerkin_hessianBound_of_approximation F hd hW₀ hW hdiv hΓ rfl
    hfree hlift
    (show IsWeakConvectionDiffusionSolutionForForm Ω (poissonBoundaryTrace F ΓD) gD _
      (convectionDiffusionLoad Ω ε (poissonBoundaryTrace F ΓN) f gN) (poissonH2ToH1 u) from hu)
    huh (normalWind_nonneg_neumann_of_inflow hΓ hin) hε iv htrial
    hsize (Real.sqrt_nonneg _)
    (hgrad M.toPoissonRectanglePartition u v hv hcv iv (M.fn_q1Interp_on_cell v)
      β M.meshSize hβ hsize hasp M.size_le_meshSize)
    (hL2 M.toPoissonRectanglePartition u v hv hcv iv (M.fn_q1Interp_on_cell v)
      M.meshSize M.size_le_meshSize)

end RectangularGalerkinError

open scoped Asymptotics in
/-- **Remark 6.5** of [elman2014finite]. The Galerkin estimate (6.48)
gives a uniform first-order gradient rate when the mesh Péclet factor
is at most one and the Hessian seminorm is uniformly bounded. -/
theorem remark_6_5_of_boundedHessian {ι : Type*} (l : Filter ι)
    {error h peclet hessian : ι → ℝ} {C M : ℝ} (hC : 0 ≤ C)
    (hsize : ∀ᶠ i in l, 0 ≤ h i) (he : ∀ᶠ i in l, 0 ≤ error i)
    (hP : ∀ᶠ i in l, peclet i ≤ 1)
    (hH : ∀ᶠ i in l, 0 ≤ hessian i ∧ hessian i ≤ M)
    (hgal : ∀ᶠ i in l, error i ≤ C * (1 + peclet i) * h i * hessian i) :
    error =O[l] h := by
  apply Asymptotics.IsBigO.of_bound (2 * C * M)
  filter_upwards [hsize, he, hP, hH, hgal] with i hi hei hpi hHi hgi
  rw [Real.norm_of_nonneg hei, Real.norm_of_nonneg hi]
  calc
    _ ≤ C * (1 + peclet i) * h i * hessian i := hgi
    _ ≤ C * 2 * h i * hessian i :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by linarith only [hpi]) hC) hi) hHi.1
    _ ≤ C * 2 * h i * M := mul_le_mul_of_nonneg_left hHi.2 (by positivity)
    _ = _ := by ring

section MeshReliability

variable {n : ℕ} {Ω : Opens (FlowSpace n)} {I : Type*} [Fintype I]
variable {K : I → Opens (FlowSpace n)} [∀ i, IsFiniteMeasure (μ[K i])]
variable {A : I → Type*} [∀ i, Fintype (A i)]

/-- **Theorem 6.9** of [elman2014finite], conditional reliability with corrected
oscillation weight. The cell tests are restrictions of the residual test
$e-\chi$ in the localization identity. A correction-space test reproduces its
mean and face load on each cell. The stability assumption controls the combined
squared gradient seminorms of these correction-space tests and the squared
volume norms of the residual test divided by the cell lengths $h_i$.
A coarse-test defect bounded by $\epsilon D\|\nabla e\|$ contributes $D$
to the estimate. For Galerkin, orthogonality gives $D=0$. -/
theorem theorem_6_9_corrected_conditional (a : SesqForm ℝ H[Ω]) (e χ : H[Ω])
    {ε C D : ℝ} (hε : 0 < ε) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (h : I → ℝ) (hh : ∀ i, 0 < h i)
    (r : ∀ i, L²[K i]) (faces : ∀ i, CorrectionFaces (K i) (A i))
    (Q : ∀ i, Submodule ℝ H[K i]) (u v b : ∀ i, H[K i])
    (hu : ∀ i, IsLocalConvectionDiffusionCorrection ε (r i) (faces i) (Q i) (u i))
    (hb : ∀ i, b i ∈ Q i)
    (hmatch : ∀ i, localCorrectionLoad ε (elementResidualMean (r i)) (faces i) (v i) =
      localCorrectionLoad ε (elementResidualMean (r i)) (faces i) (b i))
    (hlocal : a e (e - χ) = ∑ i, (⟪r i, weakDeriv (v i) 0⟫_ℝ -
      ε * ∑ j, ⟪edgeResidual ((faces i).data j), (faces i).trace j (v i)⟫_ℝ))
    (hstab : (∑ i, gradNorm (b i) ^ 2) + (∑ i, (‖weakDeriv (v i) 0‖ / h i) ^ 2) ≤
      (C * gradNorm e) ^ 2)
    (hcoer : ε * gradNorm e ^ 2 ≤ a e e)
    (hdefect : a e χ ≤ ε * D * gradNorm e) :
    gradNorm e ≤ C * Real.sqrt ((∑ i, localConvectionDiffusionEstimator (u i) ^ 2) +
      (∑ i, (h i / ε * elementResidualOscillation (r i)) ^ 2)) + D := by
  let η (i : I) := localConvectionDiffusionEstimator (u i)
  let ω (i : I) := h i / ε * elementResidualOscillation (r i)
  let s (i : I) := gradNorm (b i)
  let t (i : I) := ‖weakDeriv (v i) 0‖ / h i
  let est := Real.sqrt ((∑ i, η i ^ 2) + ∑ i, ω i ^ 2)
  change gradNorm e ≤ C * est + D
  rcases eq_or_lt_of_le (gradNorm_nonneg e) with he | he
  · rw [← he]
    exact add_nonneg (mul_nonneg hC (Real.sqrt_nonneg _)) hD
  have hlocal' : a e (e - χ) ≤ ε * ((∑ i, η i * s i) + ∑ i, ω i * t i) := by
    rw [hlocal, mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    have hi := localResidual_le_estimator_add_oscillation hε.le (r i) (faces i)
      (Q i) (u i) (v i) (b i) (hu i) (hb i) (hmatch i)
    have heq : ε * (ω i * t i) = elementResidualOscillation (r i) * ‖weakDeriv (v i) 0‖ := by
      dsimp [ω, t]
      field_simp [(hh i).ne', hε.ne']
    rw [heq]
    simpa only [η, s, mul_assoc] using hi
  have hCS : (∑ i, η i * s i) + (∑ i, ω i * t i) ≤
      est * Real.sqrt ((∑ i, s i ^ 2) + ∑ i, t i ^ 2) := by
    simpa only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, est] using
      Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (I ⊕ I)) (Sum.elim η ω) (Sum.elim s t)
  have hsqrt : Real.sqrt ((∑ i, s i ^ 2) + ∑ i, t i ^ 2) ≤ C * gradNorm e :=
    (Real.sqrt_le_sqrt hstab).trans_eq (Real.sqrt_sq (mul_nonneg hC he.le))
  have ht := hlocal'.trans (mul_le_mul_of_nonneg_left
    (hCS.trans (mul_le_mul_of_nonneg_left hsqrt (Real.sqrt_nonneg _))) hε.le)
  have hsplit : a e e = a e (e - χ) + a e χ := by rw [map_sub]; ring
  have hbound : ε * gradNorm e ^ 2 ≤ ε * (est * (C * gradNorm e)) + ε * D * gradNorm e :=
    hcoer.trans (hsplit ▸ add_le_add ht hdefect)
  refine le_of_mul_le_mul_left (le_of_mul_le_mul_right ?_ he) hε
  nlinarith only [hbound]

end MeshReliability

section TriangulationReliability

variable {Ω : Opens V} (mesh : Triangulation Ω)

local notation "H²[" T "]" => SobolevEuclidean 2 2 2 T
local notation "ΓN[" Γ "]" => (frontier (Ω : Set V) \ Γ)

local instance cellFiniteMeasure (K : mesh.elems) : IsFiniteMeasure (μ[mesh.Kopens K]) :=
  (mesh.elemBoundaryData K).isFiniteMeasure_volume_restrict

/-- Corrected residual reliability on a triangulated mixed problem, with geometric
outflow coercivity and the actual volume and edge residuals. The hypotheses on
the coarse test and the local correction-space tests state the stability
estimates needed for a mesh-uniform result. -/
theorem theorem_6_9_corrected_triangulation (hI : mesh.InteriorEdgesSubset)
    (hd : SobolevEuclidean.HasSmoothDensity 2 2 Ω)
    {W : V → V} (hW₀ : ContinuousOn W (closure (Ω : Set V)))
    (hW : ContDiffOnClosure ℝ 1 W (Ω : Set V))
    (hdiv : EuclideanSpace.div W =ᵐ[μ[Ω]] 0)
    {ΓD : Set V} (hΓD : MeasurableSet ΓD)
    (hin : ∀ᵐ x ∂mesh.boundaryMeasure, ⟪W x, mesh.boundaryData.ν x⟫_ℝ < 0 → x ∈ ΓD)
    {ε C D : ℝ} (hε : 0 < ε) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (f : L²[Ω]) (gD : Lp ℝ 2 (mesh.boundaryMeasure.restrict ΓD))
    (gN : Lp ℝ 2 (mesh.boundaryMeasure.restrict ΓN[ΓD]))
    (u uh χ : H[Ω]) (U : ∀ K : mesh.elems, H²[mesh.Kopens K])
    (hU : ∀ K, transportLowerOrder (U K) = triangulationRestrictH1 mesh K uh)
    (hu : IsWeakConvectionDiffusionSolution Ω (mesh.traceFamily hI) ΓD ε
      (closureWindLp mesh.boundaryData hW₀) gD gN f u)
    (huh : Chapter01.poissonBoundaryTrace (mesh.traceFamily hI) ΓD uh = gD)
    (hχ : Chapter01.poissonBoundaryTrace (mesh.traceFamily hI) ΓD χ = 0)
    (h : mesh.elems → ℝ) (hh : ∀ K, 0 < h K)
    (Q : ∀ K : mesh.elems, Submodule ℝ H[mesh.Kopens K])
    (corr b : ∀ K : mesh.elems, H[mesh.Kopens K]) :
    let e := u - uh
    let w := closureWindLp mesh.boundaryData hW₀
    let a := convectionDiffusionForm Ω ε w
    let r (K : mesh.elems) := triangulationCellResidual mesh ε f w K (U K)
    let faces (K : mesh.elems) := triangulationCorrectionFaces mesh hΓD gN U K
    let v (K : mesh.elems) := triangulationRestrictH1 mesh K (e - χ)
    (∀ K, IsLocalConvectionDiffusionCorrection ε (r K) (faces K) (Q K) (corr K)) →
    (∀ K, b K ∈ Q K) →
    (∀ K, localCorrectionLoad ε (elementResidualMean (r K)) (faces K) (v K) =
      localCorrectionLoad ε (elementResidualMean (r K)) (faces K) (b K)) →
    ((∑ K, gradNorm (b K) ^ 2) + (∑ K, (‖weakDeriv (v K) 0‖ / h K) ^ 2) ≤
      (C * gradNorm e) ^ 2) →
    a e χ ≤ ε * D * gradNorm e →
    gradNorm e ≤ C * Real.sqrt ((∑ K, localConvectionDiffusionEstimator (corr K) ^ 2) +
      (∑ K, (h K / ε * elementResidualOscillation (r K)) ^ 2)) + D := by
  dsimp only
  intro hcorr hb hmatch hstab hdefect
  let w := closureWindLp mesh.boundaryData hW₀
  let e := u - uh
  let traceD := Chapter01.poissonBoundaryTrace (mesh.traceFamily hI) ΓD
  have he : traceD e = 0 := by
    change traceD (u - uh) = 0
    rw [map_sub, show traceD u = gD from hu.1, show traceD uh = gD from huh]
    exact sub_self gD
  have hv : traceD (e - χ) = 0 := by
    rw [map_sub, he, show traceD χ = 0 from hχ, sub_self]
  have hlocal := (convectionDiffusion_residualIdentity mesh hI hΓD ε f w
    gD gN u uh (e - χ) U hU hu hv).trans
    (triangulationResidualAction_eq_cellPairings mesh hΓD ε f w gN U (e - χ))
  have hN := normalWind_nonneg_neumann_of_inflow (B := mesh.boundaryData) hΓD hin
  have hcoer := convectionDiffusion_coercive (mesh.traceFamily hI) hd hW₀ hW hdiv hΓD hN ε e he
  exact theorem_6_9_corrected_conditional (convectionDiffusionForm Ω ε w) e χ hε hC hD h hh
    (fun K => triangulationCellResidual mesh ε f w K (U K))
    (triangulationCorrectionFaces mesh hΓD gN U) Q corr
    (fun K => triangulationRestrictH1 mesh K (e - χ)) b hcorr hb hmatch hlocal hstab hcoer hdefect

end TriangulationReliability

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
