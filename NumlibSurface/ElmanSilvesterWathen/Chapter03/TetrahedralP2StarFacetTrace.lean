/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Sobolev.Boundary.Density
import NumlibSurface.ElmanSilvesterWathen.Chapter03.TetrahedralP2StarMeshFlux

/-!
# Physical $L^2$ facet traces on tetrahedral meshes

For the tetrahedral face enrichment in §3.3.4 of [elman2014finite],
apply the physical Gauss–Green formula to the squared smooth scalar field
times the radial vector from the opposite vertex. Its normal component is
the height on the chosen facet and zero on the other three facets. Density
extends the resulting scaled estimate and the physical restriction to
cellwise Sobolev functions. The two cell restrictions of a global homogeneous
field agree on the actual shared facet by smooth density.

## Main results

* `ElmanSilvesterWathen.Chapter03.stokesTetrahedronCellTraceL_norm_sq_le`
  gives the scalar cell trace estimate in terms of physical height.
* `StokesTetrahedronFacetFamily.physicalInteriorTrace_norm_sq_le_of_shape`
  gives the scaled global velocity estimate from either incident cell.
* `ElmanSilvesterWathen.Chapter03.stokesTetrahedronCellFluxBalance_physical`
  supplies the weak Gauss–Green balance using the constructed traces.
-/

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 EuclideanSpace Filter MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped ContDiff Distributions ENNReal InnerProductSpace

noncomputable section

local notation "V" => FlowSpace 3

variable {Ω : Opens V} {I E : Type*} (M : PoissonTetrahedralMesh Ω I)

local notation "K" i => M.partition.cell i
local notation "H" => SobolevEuclidean 3 1 2
local notation "μ(" i ", " r ")" => stokesTetrahedronFaceMeasure M i r
local notation "D(" i ", " r ")" => stokesTetrahedronFaceHeight M i r
local notation "scale(" i ")" => stokesTetrahedronChartScale M i
local notation "n(" i ", " r ")" => stokesTetrahedronFaceOutwardNormal M i r
local notation "vertex(" i ", " r ")" => poissonTetrahedronVertex (M.linear i) (M.origin i) r
local notation "massL(" A ")" =>
  SobolevMultiIndex.fnL ℝ (OrthonormalBasis.toBasis (basisFun (Fin 3) ℝ)) 1 2 A volume

private theorem cell_integrable_of_continuous (i : I) {f : V → ℝ} (hf : Continuous f) :
    IntegrableOn f (K i : Set V) :=
  (hf.continuousOn.integrableOn_compact
    (M.bounded.subset (M.cell_le i)).isCompact_closure).mono_set subset_closure

private theorem sum_single_coordinates (a : V) :
    (∑ k : Fin 3, single k (a k)) = a := by
  ext j
  simp

private theorem norm_lp_two_sq_eq_integral {W : Type*} [NormedAddCommGroup W]
    {μ : Measure V} (z : Lp W 2 μ) : ‖z‖ ^ 2 = ∫ x, ‖z x‖ ^ 2 ∂μ := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
    Lp.norm_rpow_eq_integral (p := (2 : ℝ≥0∞)) (by norm_num) ENNReal.ofNat_ne_top z

private theorem memLp_scalar_facet (i : I) (r : Fin 4) {f : V → ℝ} (hf : Continuous f) :
    MemLp f 2 (μ(i, r)) :=
  (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).2
    (stokesTetrahedronFaceMeasure_integrable_of_continuous M i r (hf.pow 2))

/-- Gauss–Green for the radial field based at the opposite vertex, with a
scalar multiplier. Only the selected physical facet contributes. -/
theorem stokesTetrahedron_radial_facet_integral (i : I) (r : Fin 4)
    {f : V → ℝ} (hf : ContDiff ℝ 1 f) :
    D(i, r) * (∫ x, f x ∂μ(i, r)) =
      ∫ x in (K i : Set V), 3 * f x + fderiv ℝ f x (x - vertex(i, r)) := by
  classical
  let v := vertex(i, r)
  let g (k : Fin 3) (x : V) := f x * (x k - v k)
  have hg (k : Fin 3) : ContDiff ℝ 1 (g k) := by
    change ContDiff ℝ 1 (fun x => f x * (EuclideanSpace.proj k x - v k))
    have hk : ContDiff ℝ 1 ((EuclideanSpace.proj k : V →L[ℝ] ℝ) : V → ℝ) :=
      ContinuousLinearMap.contDiff _
    exact hf.mul (hk.sub contDiff_const)
  have hd (k : Fin 3) (x : V) :
      fderiv ℝ (g k) x (single k 1) = f x + fderiv ℝ f x (single k ((x - v) k)) := by
    let p : V →L[ℝ] ℝ := EuclideanSpace.proj k
    have hp : HasFDerivAt (fun y : V => p y - v k) p x :=
      p.hasFDerivAt.sub_const (v k)
    have hder := ((hf.differentiable one_ne_zero x).hasFDerivAt).mul hp
    change HasFDerivAt (g k) _ x at hder
    have hsingle : (single k (x k - v k) : V) = (x k - v k) • single k (1 : ℝ) := by
      ext j
      by_cases he : j = k <;> simp [he]
    rw [hder.fderiv]
    change _ = f x + fderiv ℝ f x (single k (x k - v k))
    rw [hsingle]
    simp [p]
  have hcell : (∑ k : Fin 3, ∫ x in (K i : Set V), fderiv ℝ (g k) x (single k 1)) =
      ∫ x in (K i : Set V), 3 * f x + fderiv ℝ f x (x - v) := by
    rw [← integral_finsetSum]
    · congr 1
      funext x
      simp_rw [hd]
      rw [Finset.sum_add_distrib, ← map_sum, sum_single_coordinates]
      simp
    · intro k _
      exact cell_integrable_of_continuous M i
        (((hg k).continuous_fderiv one_ne_zero).clm_apply continuous_const)
  have hfaces (s : Fin 4) :
      (∑ k : Fin 3, ∫ x, g k x * ⟪n(i, s), single k 1⟫_ℝ ∂μ(i, s)) =
      if s = r then D(i, r) * (∫ x, f x ∂μ(i, r)) else 0 := by
    rw [← integral_finsetSum]
    · have he : (∫ x, ∑ k : Fin 3, g k x * ⟪n(i, s), single k 1⟫_ℝ ∂μ(i, s)) =
          ∫ x, f x * (if s = r then D(i, r) else 0) ∂μ(i, s) := by
        apply integral_congr_ae
        filter_upwards [ae_iff.2 (stokesTetrahedronFaceMeasure_compl_openFace M i s)] with x hx
        rw [← stokesTetrahedron_inner_outward_sub_vertex M i r s hx]
        simp only [g, EuclideanSpace.inner_single_right, starRingEnd_apply, star_trivial, one_mul]
        simp only [inner_eq_star_dotProduct, star_trivial, dotProduct, PiLp.sub_apply]
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by
          change f x * (x k - v k) * n(i, s) k = f x * ((x k - v k) * n(i, s) k)
          ring
      rw [he, integral_mul_const]
      by_cases hsr : s = r <;> simp [hsr, mul_comm]
    · intro k _
      exact stokesTetrahedronFaceMeasure_integrable_of_continuous M i s
        ((hg k).continuous.mul continuous_const)
  calc
    _ = ∑ s : Fin 4, if s = r then D(i, r) * (∫ x, f x ∂μ(i, r)) else 0 := by simp
    _ = ∑ s : Fin 4, ∑ k : Fin 3, ∫ x, g k x * ⟪n(i, s), single k 1⟫_ℝ ∂μ(i, s) :=
      Finset.sum_congr rfl fun s _ => (hfaces s).symm
    _ = _ := by
      rw [Finset.sum_comm, ← hcell]
      exact Finset.sum_congr rfl fun k _ =>
        (stokesTetrahedron_integral_fderiv_eq_facetFlux M i (hg k) (single k 1)).symm

private theorem smooth_facet_integral_sq_le (i : I) (r : Fin 4) {f : V → ℝ}
    (hf : ContDiff ℝ 1 f) :
    (∫ x, f x ^ 2 ∂μ(i, r)) ≤ (D(i, r))⁻¹ *
      (5 * (∫ x in (K i : Set V), f x ^ 2) +
        2 * scale(i) ^ 2 * (∫ x in (K i : Set V), ‖fderiv ℝ f x‖ ^ 2)) := by
  have hp := stokesTetrahedronFaceHeight_pos M i r
  apply (le_inv_mul_iff₀ hp).2
  rw [stokesTetrahedron_radial_facet_integral M i r (hf.pow 2),
    ← integral_const_mul, ← integral_const_mul, ← integral_add]
  · apply setIntegral_mono_on
    · exact cell_integrable_of_continuous M i (by fun_prop)
    · exact cell_integrable_of_continuous M i (by fun_prop)
    · exact (K i).isOpen.measurableSet
    · intro x hx
      have hn : ‖x - vertex(i, r)‖ ≤ 2 * scale(i) :=
        stokesTetrahedron_norm_sub_vertex_le M i r hx
      have hcross : f x * fderiv ℝ f x (x - vertex(i, r)) ≤
          |f x| * (‖fderiv ℝ f x‖ * (2 * scale(i))) := by
        refine (le_abs_self _).trans ?_
        rw [abs_mul, ← Real.norm_eq_abs (fderiv ℝ f x (x - vertex(i, r)))]
        exact mul_le_mul_of_nonneg_left (((fderiv ℝ f x).le_opNorm _).trans
          (mul_le_mul_of_nonneg_left hn (norm_nonneg _))) (abs_nonneg _)
      rw [((hf.differentiable one_ne_zero x).hasFDerivAt.pow 2).fderiv]
      change 3 * f x ^ 2 + ((2 : ℕ) • f x ^ 1) *
          fderiv ℝ f x (x - vertex(i, r)) ≤ _
      simp only [nsmul_eq_mul, Nat.cast_ofNat, pow_one]
      nlinarith only [hcross, sq_nonneg (|f x| - scale(i) * ‖fderiv ℝ f x‖), sq_abs (f x)]
  · exact cell_integrable_of_continuous M i (by fun_prop)
  · exact cell_integrable_of_continuous M i
      ((hf.continuous_fderiv one_ne_zero).norm.pow 2 |>.const_mul _)

private theorem integral_fderiv_sq_eq_gradNorm {A : Opens V} (u : H A) {f : V → ℝ}
    (hf : ContDiff ℝ 1 f) (hu : fn u =ᵐ[volume.restrict (A : Set V)] f) :
    (∫ x in (A : Set V), ‖fderiv ℝ f x‖ ^ 2) = gradNorm u ^ 2 := by
  rw [gradNorm_eq_toReal_eLpNorm_gradFn]
  have hg := SobolevEuclidean.norm_fderiv_ae_eq_norm_gradFn u hf hu
  calc
    _ = ∫ x in (A : Set V), ‖gradFn u x‖ ^ 2 :=
      integral_congr_ae (hg.mono fun x hx => congrArg (fun z : ℝ => z ^ 2) hx)
    _ = _ := by
      let w := SobolevEuclidean.gradFnL 2 A (Subset.rfl : (A : Set V) ⊆ A) u
      have hrep := SobolevEuclidean.coeFn_gradFnL (Subset.rfl : (A : Set V) ⊆ A) u
      have he : eLpNorm (gradFn u) 2 (volume.restrict (A : Set V)) = eLpNorm w 2 _ :=
        eLpNorm_congr_ae hrep.symm
      rw [he, ← Lp.norm_def, norm_lp_two_sq_eq_integral]
      exact integral_congr_ae (hrep.symm.mono fun _ hx => congrArg (fun a : V => ‖a‖ ^ 2) hx)

private theorem cell_hasSmoothDensity (i : I) : SobolevEuclidean.HasSmoothDensity 3 2 (K i) := by
  change SobolevEuclidean.HasSmoothDensity 3 2 (poissonAffineTetrahedron (M.linear i) (M.origin i))
  unfold poissonAffineTetrahedron
  exact (isSobolevExtensionDomainAll_referenceTetrahedron.affinePreimage
    (M.linear i).symm (-(M.linear i).symm (M.origin i)) 2).hasSmoothDensity ENNReal.ofNat_ne_top

private theorem ae_eq_on_facet_of_continuous (i : I) (r : Fin 4) (u : H (K i))
    {f g : V → ℝ} (hf : Continuous f) (hg : Continuous g)
    (huf : fn u =ᵐ[volume.restrict (K i : Set V)] f)
    (hug : fn u =ᵐ[volume.restrict (K i : Set V)] g) : f =ᵐ[μ(i, r)] g :=
  (ae_iff.2 (stokesTetrahedronFaceMeasure_compl_openFace M i r)).mono fun _ hx =>
    SobolevEuclidean.eqOn_closure_of_ae_eq_of_continuousOn u huf hug hf.continuousOn hg.continuousOn
      (stokesTetrahedronOpenFace_subset_closure M i r hx)

private def smoothFacetTrace (i : I) (r : Fin 4) :
    SobolevEuclidean.smoothRestrictions 3 2 (K i) →ₗ[ℝ] Lp ℝ 2 (μ(i, r)) where
  toFun w := (memLp_scalar_facet M i r (SobolevEuclidean.continuous_smoothRep w)).toLp _
  map_add' u v := by
    rw [← MemLp.toLp_add]
    refine MemLp.toLp_congr _ _ (ae_eq_on_facet_of_continuous M i r
      (u + v : H (K i)) (SobolevEuclidean.continuous_smoothRep (u + v))
      ((SobolevEuclidean.continuous_smoothRep u).add (SobolevEuclidean.continuous_smoothRep v))
      (SobolevEuclidean.fn_ae_eq_smoothRep (u + v)) ?_)
    exact (fn_add _ _).trans ((SobolevEuclidean.fn_ae_eq_smoothRep u).add
      (SobolevEuclidean.fn_ae_eq_smoothRep v))
  map_smul' c u := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    refine MemLp.toLp_congr _ _ (ae_eq_on_facet_of_continuous M i r
      (c • u : H (K i)) (SobolevEuclidean.continuous_smoothRep (c • u))
      ((SobolevEuclidean.continuous_smoothRep u).const_smul c)
      (SobolevEuclidean.fn_ae_eq_smoothRep (c • u)) ?_)
    exact (fn_smul _ _).trans ((SobolevEuclidean.fn_ae_eq_smoothRep u).const_smul c)

private theorem smoothFacetTrace_norm_sq_le (i : I) (r : Fin 4)
    (w : SobolevEuclidean.smoothRestrictions 3 2 (K i)) :
    ‖smoothFacetTrace M i r w‖ ^ 2 ≤ (D(i, r))⁻¹ *
      (5 * ‖massL(K i) w.val‖ ^ 2 + 2 * scale(i) ^ 2 * gradNorm w.val ^ 2) := by
  have hc : ContDiff ℝ 1 (SobolevEuclidean.smoothRep w) :=
    (SobolevEuclidean.contDiff_smoothRep w).of_le (by simp)
  have hr := SobolevEuclidean.fn_ae_eq_smoothRep w
  have hL := SobolevEuclidean.integral_abs_rpow_eq_norm_fnL ENNReal.ofNat_ne_top w.val hr
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, sq_abs] at hL
  rw [norm_lp_two_sq_eq_integral]
  have htrace : (smoothFacetTrace M i r w : V → ℝ) =ᵐ[μ(i, r)] SobolevEuclidean.smoothRep w :=
    MemLp.coeFn_toLp (memLp_scalar_facet M i r (SobolevEuclidean.continuous_smoothRep w))
  have hs : (fun x => ‖(smoothFacetTrace M i r w) x‖ ^ 2) =ᵐ[μ(i, r)]
      fun x => SobolevEuclidean.smoothRep w x ^ 2 :=
    htrace.mono fun x hx => by
      change ‖(smoothFacetTrace M i r w) x‖ ^ 2 = _
      rw [hx, Real.norm_eq_abs, sq_abs]
  rw [integral_congr_ae hs]
  rw [← hL, ← integral_fderiv_sq_eq_gradNorm w.val hc hr]
  exact smooth_facet_integral_sq_le M i r hc

private def smoothFacetTraceL (i : I) (r : Fin 4) :
    SobolevEuclidean.smoothRestrictions 3 2 (K i) →L[ℝ] Lp ℝ 2 (μ(i, r)) :=
  (smoothFacetTrace M i r).mkContinuous
    (Real.sqrt ((D(i, r))⁻¹ * (5 + 2 * scale(i) ^ 2))) fun w => by
    have hp := stokesTetrahedronFaceHeight_pos M i r
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).1
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    refine (smoothFacetTrace_norm_sq_le M i r w).trans ?_
    rw [mul_assoc (D(i, r))⁻¹, add_mul]
    exact mul_le_mul_of_nonneg_left
      (add_le_add
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
          (norm_fnL_apply_le w.val) 2) (by norm_num))
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (gradNorm_nonneg _)
          (gradNorm_le_norm w.val) 2) (by positivity))) (inv_nonneg.2 hp.le)

/-- The physical scalar $L^2$ trace on one facet of a whole affine tetrahedron.
It is the bounded extension of pointwise restriction of smooth functions. -/
def stokesTetrahedronCellTraceL (i : I) (r : Fin 4) :
    H (K i) →L[ℝ] Lp ℝ 2 (μ(i, r)) :=
  (smoothFacetTraceL M i r).extend (SobolevEuclidean.smoothRestrictions 3 2 (K i)).subtypeL

private theorem cellTraceL_apply_smooth (i : I) (r : Fin 4)
    (w : SobolevEuclidean.smoothRestrictions 3 2 (K i)) :
    stokesTetrahedronCellTraceL M i r w.val = smoothFacetTrace M i r w :=
  ContinuousLinearMap.extend_eq (smoothFacetTraceL M i r)
    (cell_hasSmoothDensity M i).dense_smoothRestrictions.denseRange_val
    isUniformEmbedding_subtype_val.isUniformInducing w

/-- On a smooth representative, the cell trace is its pointwise physical
restriction to the facet, up to equality in the actual surface measure. -/
theorem stokesTetrahedronCellTraceL_ae_eq_of_contDiff (i : I) (r : Fin 4)
    (u : H (K i)) {f : V → ℝ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (hu : fn u =ᵐ[volume.restrict (K i : Set V)] f) :
    (stokesTetrahedronCellTraceL M i r u : V → ℝ) =ᵐ[μ(i, r)] f := by
  let w : SobolevEuclidean.smoothRestrictions 3 2 (K i) := ⟨u, f, hf, hfc, hu⟩
  rw [show u = w.val from rfl, cellTraceL_apply_smooth]
  exact (MemLp.coeFn_toLp
    (memLp_scalar_facet M i r (SobolevEuclidean.continuous_smoothRep w))).trans
    (ae_eq_on_facet_of_continuous M i r u (SobolevEuclidean.continuous_smoothRep w) hf.continuous
      (SobolevEuclidean.fn_ae_eq_smoothRep w) hu)

/-- A constant scalar representative has the same constant physical trace. -/
theorem stokesTetrahedronCellTraceL_ae_eq_const (i : I) (r : Fin 4)
    (u : H (K i)) (c : ℝ) (hu : fn u =ᵐ[volume.restrict (K i : Set V)] fun _ => c) :
    (stokesTetrahedronCellTraceL M i r u : V → ℝ) =ᵐ[μ(i, r)] fun _ => c := by
  have hc := (M.bounded.subset (M.cell_le i)).isCompact_closure
  obtain ⟨θ, hθ, hθ1, hθc, _⟩ :=
    hc.exists_contDiff_eqOn_one_hasCompactSupport isOpen_univ (subset_univ _)
  let g := fun x => c * θ x
  have hg : ContDiff ℝ ∞ g := (contDiff_const : ContDiff ℝ ∞ fun _ : V => c).mul hθ
  have hgc : HasCompactSupport g := hθc.mul_left
  have he (x : V) (hx : x ∈ closure (K i : Set V)) : g x = c := by
    simp [g, hθ1 hx]
  have hs : fn u =ᵐ[volume.restrict (K i : Set V)] g := by
    filter_upwards [hu, ae_restrict_mem (K i).isOpen.measurableSet] with x hx hxi
    exact hx.trans (he x (subset_closure hxi)).symm
  refine (stokesTetrahedronCellTraceL_ae_eq_of_contDiff M i r u hg hgc hs).trans ?_
  filter_upwards [ae_iff.2 (stokesTetrahedronFaceMeasure_compl_openFace M i r)] with x hx
  exact he x (stokesTetrahedronOpenFace_subset_closure M i r hx)

/-- The scaled trace inequality on one tetrahedron bounds the surface norm
using its physical volume mass and weak gradient, with the reciprocal height. -/
theorem stokesTetrahedronCellTraceL_norm_sq_le (i : I) (r : Fin 4) (u : H (K i)) :
    ‖stokesTetrahedronCellTraceL M i r u‖ ^ 2 ≤ (D(i, r))⁻¹ *
      (5 * ‖massL(K i) u‖ ^ 2 + 2 * scale(i) ^ 2 * gradNorm u ^ 2) := by
  let S : Set (H (K i)) := {w | ‖stokesTetrahedronCellTraceL M i r w‖ ^ 2 ≤ (D(i, r))⁻¹ *
    (5 * ‖massL(K i) w‖ ^ 2 + 2 * scale(i) ^ 2 * gradNorm w ^ 2)}
  have hclosed : IsClosed S := isClosed_le (by fun_prop)
    (continuous_const.mul
      ((continuous_const.mul (((massL(K i)).continuous.norm).pow 2)).add
        (continuous_const.mul ((SobolevEuclidean.continuous_gradNorm).pow 2))))
  apply hclosed.closure_subset_iff.mpr ?_
    ((cell_hasSmoothDensity M i).dense_smoothRestrictions u)
  intro w hw
  change ‖stokesTetrahedronCellTraceL M i r w‖ ^ 2 ≤ _
  rw [cellTraceL_apply_smooth M i r ⟨w, hw⟩]
  exact smoothFacetTrace_norm_sq_le M i r ⟨w, hw⟩

local notation "U₀" => stokesZeroBoundaryVelocity Ω

/-- Restrict one component of the global homogeneous velocity to a cell,
including its actual weak derivatives. -/
def stokesTetrahedronRestrictVelocityComponentL (i : I) (k : Fin 3) :
    U₀ →L[ℝ] H (K i) :=
  (SobolevMultiIndex.restrictL ℝ (basisFun (Fin 3) ℝ).toBasis 1 2 volume (M.cell_le i)).comp
    ((PiLp.proj 2 (fun _ : Fin 3 => H Ω) k).comp (stokesZeroBoundaryVelocity Ω).subtypeL)

local notation "restrictV(" i ", " k ")" => stokesTetrahedronRestrictVelocityComponentL M i k

/-- The squared $L^2$ norm of the velocity on one physical cell. -/
def stokesTetrahedronCellVelocityL2Sq (i : I) (u : U₀) : ℝ :=
  ∑ k : Fin 3, ‖massL(K i) (restrictV(i, k) u)‖ ^ 2

/-- The squared $L^2$ norm of the weak velocity gradient on one physical cell. -/
def stokesTetrahedronCellVelocityGradientSq (i : I) (u : U₀) : ℝ :=
  ∑ k : Fin 3, gradNorm (restrictV(i, k) u) ^ 2

private def cellTraceComponentL (i : I) (r : Fin 4) (k : Fin 3) :
    U₀ →L[ℝ] Lp ℝ 2 (μ(i, r)) :=
  (stokesTetrahedronCellTraceL M i r).comp (restrictV(i, k))

private def velocityComponentInjection (k : Fin 3) : ℝ →L[ℝ] V :=
  ContinuousLinearMap.toSpanSingleton ℝ (single k 1)

private theorem velocityComponentInjection_apply (k : Fin 3) (a : ℝ) :
    velocityComponentInjection k a = single k a := by
  ext j
  by_cases h : j = k <;>
    simp [velocityComponentInjection, ContinuousLinearMap.toSpanSingleton_apply, h]

/-- The vector trace from a given cell, applied to a global homogeneous
Sobolev velocity and taking values in the actual physical facet $L^2$. -/
def stokesTetrahedronGlobalCellTraceL (i : I) (r : Fin 4) :
    U₀ →L[ℝ] Lp V 2 (μ(i, r)) :=
  ∑ k : Fin 3, ((velocityComponentInjection k).compLpL 2 (μ(i, r))).comp
    (cellTraceComponentL M i r k)

private theorem globalCellTraceL_ae_eq_components (i : I) (r : Fin 4) (u : U₀) :
    (stokesTetrahedronGlobalCellTraceL M i r u : V → V) =ᵐ[μ(i, r)]
      fun x => WithLp.toLp 2 (fun k => cellTraceComponentL M i r k u x) := by
  let v := fun k : Fin 3 =>
    (velocityComponentInjection k).compLpL 2 (μ(i, r)) (cellTraceComponentL M i r k u)
  simp only [stokesTetrahedronGlobalCellTraceL, sum_apply,
    ContinuousLinearMap.comp_apply]
  change (↑↑(∑ k, v k) : V → V) =ᵐ[μ(i, r)] _
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ v, ae_all_iff.2
    (fun k => (velocityComponentInjection k).coeFn_compLpL (cellTraceComponentL M i r k u))]
    with x hx hk
  rw [hx]
  simp only [v, hk, velocityComponentInjection_apply]
  exact sum_single_coordinates (WithLp.toLp 2 fun k => cellTraceComponentL M i r k u x)

/-- The global vector trace computed on a cell agrees with the pointwise
restriction of the same compactly supported smooth global representative. -/
theorem stokesTetrahedronGlobalCellTraceL_agrees_smooth (i : I) (r : Fin 4) (u : U₀)
    (φ : Fin 3 → 𝓓(Ω, ℝ))
    (hφ : ∀ k, fn (u.val k) =ᵐ[volume.restrict (Ω : Set V)] φ k) :
    (stokesTetrahedronGlobalCellTraceL M i r u : V → V) =ᵐ[μ(i, r)]
      fun x => WithLp.toLp 2 (fun k => φ k x) := by
  have hcomp (k : Fin 3) :
      (cellTraceComponentL M i r k u : V → ℝ) =ᵐ[μ(i, r)] φ k := by
    change (stokesTetrahedronCellTraceL M i r (restrictV(i, k) u) : V → ℝ) =ᵐ[μ(i, r)] φ k
    apply stokesTetrahedronCellTraceL_ae_eq_of_contDiff M i r _
      (φ k).contDiff (φ k).hasCompactSupport
    refine (SobolevMultiIndex.fn_restrictL (M.cell_le i) (u.val k)).trans ?_
    exact ae_mono (Measure.restrict_mono (M.cell_le i) le_rfl) (hφ k)
  refine (globalCellTraceL_ae_eq_components M i r u).trans ?_
  filter_upwards [ae_all_iff.2 hcomp] with x hx
  ext k
  exact hx k

/-- A global homogeneous Sobolev velocity has zero trace on a local facet
whose relative interior lies in the exterior frontier. -/
theorem stokesTetrahedronGlobalCellTraceL_eq_zero_of_frontier (i : I) (r : Fin 4)
    (hb : stokesTetrahedronOpenFace M i r ⊆ frontier (Ω : Set V)) (u : U₀) :
    stokesTetrahedronGlobalCellTraceL M i r u = 0 := by
  let T := stokesTetrahedronGlobalCellTraceL M i r
  let S : Set U₀ := {w | T w = 0}
  have hc : IsClosed S := isClosed_eq T.continuous continuous_const
  apply hc.closure_subset_iff.mpr ?_ (dense_stokesSmoothZeroBoundaryVelocities Ω u)
  rintro w ⟨φ, hφ⟩
  change T w = 0
  apply Lp.eq_zero_iff_ae_eq_zero.mpr
  refine (stokesTetrahedronGlobalCellTraceL_agrees_smooth M i r w φ hφ).trans ?_
  filter_upwards [ae_iff.2 (stokesTetrahedronFaceMeasure_compl_openFace M i r)] with x hx
  ext k
  change φ k x = 0
  by_contra hn
  have ht : x ∈ tsupport (φ k : V → ℝ) :=
    subset_tsupport (φ k : V → ℝ) (Function.mem_support.2 hn)
  exact Set.disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr Ω.isOpen) (hb hx)
    ((φ k).tsupport_subset ht)

private theorem globalCellTraceL_norm_sq_eq_sum (i : I) (r : Fin 4) (u : U₀) :
    ‖stokesTetrahedronGlobalCellTraceL M i r u‖ ^ 2 =
      ∑ k : Fin 3, ‖cellTraceComponentL M i r k u‖ ^ 2 := by
  rw [norm_lp_two_sq_eq_integral]
  calc
    _ = ∫ x, ∑ k : Fin 3, ‖cellTraceComponentL M i r k u x‖ ^ 2 ∂μ(i, r) := by
      apply integral_congr_ae
      filter_upwards [globalCellTraceL_ae_eq_components M i r u] with x hx
      rw [hx, PiLp.norm_eq_of_L2, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    _ = _ := by
      rw [integral_finsetSum]
      · simp_rw [← norm_lp_two_sq_eq_integral]
      · intro k _
        simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
          (Lp.memLp (cellTraceComponentL M i r k u)).integrable_norm_rpow
            (by norm_num) ENNReal.ofNat_ne_top

local notation "massSq(" i ", " u ")" => stokesTetrahedronCellVelocityL2Sq M i u
local notation "gradSq(" i ", " u ")" => stokesTetrahedronCellVelocityGradientSq M i u

/-- The global homogeneous field has a cell-local trace estimate with the
actual mass and weak-gradient energies of its restriction. -/
theorem stokesTetrahedronGlobalCellTraceL_norm_sq_le (i : I) (r : Fin 4) (u : U₀) :
    ‖stokesTetrahedronGlobalCellTraceL M i r u‖ ^ 2 ≤
      (D(i, r))⁻¹ * (5 * massSq(i, u) + 2 * scale(i) ^ 2 * gradSq(i, u)) := by
  rw [globalCellTraceL_norm_sq_eq_sum]
  unfold stokesTetrahedronCellVelocityL2Sq stokesTetrahedronCellVelocityGradientSq
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, mul_add]
  refine Finset.sum_le_sum fun k _ => ?_
  simpa only [cellTraceComponentL, ContinuousLinearMap.comp_apply, mul_add] using
    stokesTetrahedronCellTraceL_norm_sq_le M i r (restrictV(i, k) u)

private theorem positive_chartScale (i : I) : 0 < scale(i) := by
  unfold stokesTetrahedronChartScale
  apply norm_pos_iff.2
  intro hz
  have h : M.linear i (single 0 1 : V) = M.linear i 0 := by
    change (M.linear i).toContinuousLinearMap (single 0 1) = (M.linear i).toContinuousLinearMap 0
    simp [hz]
  have he := congrArg (‖·‖) ((M.linear i).injective h)
  simp at he

/-- The dimensionless bound on the affine chart gives the usual scaled trace
estimate at the cell size, with a constant linear in the shape bound. -/
theorem stokesTetrahedronGlobalCellTraceL_norm_sq_le_of_shape (i : I) (r : Fin 4)
    (u : U₀) {σ : ℝ} (hshape : scale(i) * ‖(M.linear i).symm.toContinuousLinearMap‖ ≤ σ) :
    ‖stokesTetrahedronGlobalCellTraceL M i r u‖ ^ 2 ≤
      15 * σ * (massSq(i, u) / scale(i) + scale(i) * gradSq(i, u)) := by
  have hp := positive_chartScale M i
  have hm : 0 ≤ massSq(i, u) := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hg : 0 ≤ gradSq(i, u) := Finset.sum_nonneg fun _ _ => sq_nonneg _
  let b := ‖(M.linear i).symm.toContinuousLinearMap‖
  have hb : 0 ≤ b := norm_nonneg _
  calc
    _ ≤ (D(i, r))⁻¹ * (5 * massSq(i, u) + 2 * scale(i) ^ 2 * gradSq(i, u)) :=
      stokesTetrahedronGlobalCellTraceL_norm_sq_le M i r u
    _ ≤ (3 * b) * (5 * massSq(i, u) + 2 * scale(i) ^ 2 * gradSq(i, u)) :=
      mul_le_mul_of_nonneg_right (stokesTetrahedronFaceHeight_inv_le M i r) (by positivity)
    _ ≤ (3 * b) * (5 * (massSq(i, u) + scale(i) ^ 2 * gradSq(i, u))) := by
      gcongr
      nlinarith only [mul_nonneg (sq_nonneg scale(i)) hg]
    _ = 15 * (scale(i) * b) * (massSq(i, u) / scale(i) + scale(i) * gradSq(i, u)) := by
      field_simp [hp.ne']
      ring
    _ ≤ _ := by gcongr

private def transportTraceMeasure {μ ν : Measure V} (he : μ = ν) :
    Lp V 2 μ →L[ℝ] Lp V 2 ν := he ▸ ContinuousLinearMap.id ℝ (Lp V 2 μ)

private theorem transportTraceMeasure_ae_eq {μ ν : Measure V} (he : μ = ν) (w : Lp V 2 μ) :
    (transportTraceMeasure he w : V → V) =ᵐ[ν] (w : V → V) := by
  subst ν
  exact EventuallyEq.rfl

private theorem norm_transportTraceMeasure {μ ν : Measure V} (he : μ = ν) (w : Lp V 2 μ) :
    ‖transportTraceMeasure he w‖ = ‖w‖ := by
  subst ν
  rfl

variable {M}

set_option maxHeartbeats 1400000 in
-- The surface measure equality transports between two dependent facet L² codomains.
private theorem sharedCellTraceL_eq (F : StokesTetrahedronInteriorFace M) (u : U₀) :
    transportTraceMeasure F.faceMeasure_eq
      (stokesTetrahedronGlobalCellTraceL M F.right F.rightOpposite u) =
      stokesTetrahedronGlobalCellTraceL M F.left F.leftOpposite u := by
  let A := stokesTetrahedronGlobalCellTraceL M F.left F.leftOpposite
  let B := stokesTetrahedronGlobalCellTraceL M F.right F.rightOpposite
  let P := transportTraceMeasure F.faceMeasure_eq
  let S : Set U₀ := {u | P (B u) = A u}
  have hclosed : IsClosed S := isClosed_eq (P.continuous.comp B.continuous) A.continuous
  apply hclosed.closure_subset_iff.mpr ?_ (dense_stokesSmoothZeroBoundaryVelocities Ω u)
  rintro w ⟨φ, hφ⟩
  change P (B w) = A w
  apply Lp.ext
  have hb := stokesTetrahedronGlobalCellTraceL_agrees_smooth M F.right F.rightOpposite w φ hφ
  change (B w : V → V) =ᵐ[μ(F.right, F.rightOpposite)] _ at hb
  have hle : ae (μ(F.left, F.leftOpposite)) ≤ ae (μ(F.right, F.rightOpposite)) := by
    rw [F.faceMeasure_eq]
  exact ((transportTraceMeasure_ae_eq F.faceMeasure_eq (B w)).trans (hb.filter_mono hle)).trans
    (stokesTetrahedronGlobalCellTraceL_agrees_smooth M F.left F.leftOpposite w φ hφ).symm

/-- The left and right cell traces of a global homogeneous velocity agree
almost everywhere on the shared physical surface measure. -/
theorem StokesTetrahedronInteriorFace.globalCellTraceL_ae_eq
    (F : StokesTetrahedronInteriorFace M) (u : U₀) :
    (stokesTetrahedronGlobalCellTraceL M F.right F.rightOpposite u : V → V)
      =ᵐ[F.surfaceMeasure] (stokesTetrahedronGlobalCellTraceL M F.left F.leftOpposite u : V → V) :=
  (transportTraceMeasure_ae_eq F.faceMeasure_eq _).symm.trans
    (Filter.EventuallyEq.of_eq (congrArg (fun w : Lp V 2 F.surfaceMeasure => (w : V → V))
      (sharedCellTraceL_eq F u)))

/-- Each component of a global homogeneous field has the same scalar trace
from both incident cell restrictions. -/
theorem StokesTetrahedronInteriorFace.scalarCellTrace_ae_eq
    (F : StokesTetrahedronInteriorFace M) (u : U₀) (k : Fin 3) :
    (stokesTetrahedronCellTraceL M F.right F.rightOpposite
      (restrictV(F.right, k) u) : V → ℝ) =ᵐ[F.surfaceMeasure]
      (stokesTetrahedronCellTraceL M F.left F.leftOpposite (restrictV(F.left, k) u) : V → ℝ) := by
  have hl := globalCellTraceL_ae_eq_components M F.left F.leftOpposite u
  have hr := globalCellTraceL_ae_eq_components M F.right F.rightOpposite u
  have hle : ae F.surfaceMeasure ≤ ae (μ(F.right, F.rightOpposite)) := by
    change ae (μ(F.left, F.leftOpposite)) ≤ _
    rw [F.faceMeasure_eq]
  filter_upwards [hl, hr.filter_mono hle, F.globalCellTraceL_ae_eq u] with x hx hy hxy
  exact congrArg (fun v : V => v k) (hy.symm.trans (hxy.trans hx))

namespace StokesTetrahedronFacetFamily

variable (G : StokesTetrahedronFacetFamily M E)

/-- The physical mesh trace data used in the coarse divergence transfer.
Each facet uses its actual $L^2$ restriction, computed from the left cell. -/
def physicalInteriorTrace : StokesTetrahedronInteriorTrace G where
  trace e := stokesTetrahedronGlobalCellTraceL M (G.face e).left (G.face e).leftOpposite
  agrees_smooth e u φ hφ :=
    stokesTetrahedronGlobalCellTraceL_agrees_smooth M (G.face e).left (G.face e).leftOpposite u φ hφ

/-- The trace at an interior facet satisfies the chart-scaled estimate from
either incident cell. -/
theorem physicalInteriorTrace_norm_sq_le_of_shape (e : E) (i : I) (hi : (G.face e).Incident i)
    (u : U₀) {σ : ℝ} (hshape : scale(i) * ‖(M.linear i).symm.toContinuousLinearMap‖ ≤ σ) :
    ‖G.physicalInteriorTrace.trace e u‖ ^ 2 ≤
      15 * σ * (massSq(i, u) / scale(i) + scale(i) * gradSq(i, u)) := by
  rcases hi with rfl | rfl
  · exact stokesTetrahedronGlobalCellTraceL_norm_sq_le_of_shape M _ _ u hshape
  · change ‖stokesTetrahedronGlobalCellTraceL M (G.face e).left (G.face e).leftOpposite u‖ ^ 2 ≤ _
    rw [← sharedCellTraceL_eq (G.face e) u, norm_transportTraceMeasure]
    exact stokesTetrahedronGlobalCellTraceL_norm_sq_le_of_shape M _ _ u hshape

/-- The actual trace operators supply the weak Gauss–Green balance of a
covering physical facet family. -/
theorem cellFluxBalance_physicalInteriorTrace [Finite I] [Fintype E] (hG : G.CoversInterior) :
    G.CellFluxBalance G.physicalInteriorTrace :=
  G.cellFluxBalance_of_coversInterior hG G.physicalInteriorTrace

end StokesTetrahedronFacetFamily


/-- The canonical physical mesh has signed weak Gauss–Green rows with the
constructed shared $L^2$ traces. -/
theorem stokesTetrahedronCellFluxBalance_physical [Finite I] :
    let G := stokesTetrahedronInteriorFacetFamily M
    G.CellFluxBalance G.physicalInteriorTrace :=
  stokesTetrahedronCellFluxBalance _

end
end ElmanSilvesterWathen.Chapter03
