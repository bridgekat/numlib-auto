/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Sobolev.FirstOrderSeminorm
import Numlib.Analysis.Sobolev.DenyLions
import Numlib.Analysis.Sobolev.Triangulation
import NumlibSurface.ElmanSilvesterWathen.Chapter03.TetrahedralP2StarFacetTrace

/-!
# Mean-zero Poincaré and physical affine averaging on a tetrahedral mesh

The coarse velocity correction for §3.3.4 of [elman2014finite] starts from
a conforming affine approximation. The bounded affine chart transfers the
reference mean-zero cell estimate to the physical size. Incident-cell means
at free vertices define one physical linear operator with the homogeneous
nodal boundary condition. Shape regularity bounds the overlap of the
vertex-star energies by packing disjoint physical balls.

## Not formalized

* §3.3.4. Uniform vertex-star estimates for this averaging map and their
  summed local interpolation residuals.
-/

namespace ElmanSilvesterWathen.Chapter03

open Approximation.SimplexLagrange Chapter01 EuclideanSpace Filter MeasureTheory Set
  SobolevMultiIndex TopologicalSpace
open scoped ENNReal InnerProductSpace

noncomputable section

local notation "V" => FlowSpace 3
local notation "H" => SobolevEuclidean 3 1 2
local notation "H₀" => SobolevEuclideanZero 3 1 2
local notation "Kref" => EuclideanSpace.referenceTetrahedron
local notation "p₂" => ENNReal.ofNat_ne_top (n := 2)

private theorem referenceTetrahedron_nonempty : (Kref : Set V).Nonempty := by
  let x : V := WithLp.toLp 2 (fun _ : Fin 3 => (1 / 4 : ℝ))
  exact ⟨x, mem_referenceTetrahedron.2 (by constructor <;> norm_num [x])⟩

private theorem referenceTetrahedron_meanZero :
    ∃ C : ℝ, 0 < C ∧ ∀ u : H Kref,
      (∫ x in (Kref : Set V), fn u x) = 0 → ‖u‖ ≤ C * gradNorm u := by
  let S := Kref
  have hfinite : volume (S : Set V) ≠ ⊤ := isBounded_referenceTetrahedron.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (S : Set V)) := isFiniteMeasure_restrict.mpr hfinite
  have hvol : 0 < volume.real (S : Set V) :=
    ENNReal.toReal_pos (S.isOpen.measure_ne_zero volume referenceTetrahedron_nonempty) hfinite
  let L := Elliptic.load S (Lp.const 2 (volume.restrict (S : Set V)) (1 : ℝ))
  have hL (u : H S) : L u = ∫ x in (S : Set V), fn u x := by
    rw [show L = Elliptic.load S (Lp.const 2 (volume.restrict (S : Set V)) (1 : ℝ)) from rfl,
      Elliptic.load_apply]
    exact integral_congr_ae ((Lp.coeFn_const 2 (volume.restrict (S : Set V)) (1 : ℝ)).mono
      fun x hx => by
        change (Lp.const 2 (volume.restrict (S : Set V)) (1 : ℝ)) x * fn u x = _
        change (Lp.const 2 (volume.restrict (S : Set V)) (1 : ℝ)) x = 1 at hx
        rw [hx, one_mul])
  have hker (u : H S)
      (hu : ∃ q ∈ MvPolynomial.restrictTotalDegree (Fin 3) ℝ 0,
        fn u =ᵐ[volume.restrict (S : Set V)] fun x => MvPolynomial.eval (fun i => x i) q)
      (hzero : L u = 0) : u = 0 := by
    obtain ⟨q, hq, hrep⟩ := hu
    have hq0 : q.totalDegree = 0 := Nat.le_zero.mp
      ((MvPolynomial.mem_restrictTotalDegree _ _ _).mp hq)
    have hc : fn u =ᵐ[volume.restrict (S : Set V)] fun _ => q.coeff 0 :=
      hrep.mono fun x hx =>
        hx.trans ((congrArg (MvPolynomial.eval (fun i => x i))
          ((MvPolynomial.totalDegree_eq_zero_iff_eq_C).mp hq0)).trans (MvPolynomial.eval_C _))
    rw [hL, integral_congr_ae hc, setIntegral_const, smul_eq_mul] at hzero
    have hc0 : q.coeff 0 = 0 := (mul_eq_zero.mp hzero).resolve_left hvol.ne'
    have hz : fn u =ᵐ[volume.restrict (S : Set V)] (0 : V → ℝ) :=
      hc.mono fun _ hx => hx.trans hc0
    exact ext_of_fn_ae_eq (hz.trans fn_zero.symm)
  obtain ⟨C, hC, h⟩ :=
    SobolevEuclidean.exists_norm_le_topSeminorm_add_abs_of_isPreconnected (k := 0) (p := 2)
      (isSobolevExtensionDomainAll_referenceTetrahedron.isSobolevExtensionDomain 2)
      hfinite convex_referenceTetrahedron.isPreconnected L hker
  refine ⟨C, hC, fun u hu => ?_⟩
  have ht : topSeminorm ℝ (basisFun (Fin 3) ℝ).toBasis (0 + 1)
      ((2 : NNReal) : ℝ≥0∞) S volume u = gradNorm u := topSeminorm_one_eq_gradNorm u
  have hzero : L u = 0 := (hL u).trans hu
  have hu' : ‖u‖ ≤ C * (gradNorm u + |L u|) := by rw [← ht]; exact h u
  rwa [hzero, abs_zero, add_zero] at hu'

variable {Ω : Opens V} {I : Type*} (M : PoissonTetrahedralMesh Ω I)

local notation "K(" i ")" => M.partition.cell i
local notation "volumeMeasure(" i ")" => volume.restrict (K(i) : Set V)
local notation "vertex(" i ", " r ")" => poissonTetrahedronVertex (M.linear i) (M.origin i) r
local notation "massL(" A ")" =>
  SobolevMultiIndex.fnL ℝ (OrthonormalBasis.toBasis (basisFun (Fin 3) ℝ)) 1 2 A volume

set_option maxHeartbeats 1200000 in
-- The affine transfer uses the order-zero and order-one Sobolev seminorms.
/-- One reference constant bounds the mass of every mean-zero physical cell
function by the forward chart size times its physical weak gradient norm. -/
theorem exists_stokesTetrahedron_cell_meanZero_poincare :
    ∃ C : ℝ, 0 < C ∧ ∀ {D : Opens V} {J : Type*} (N : PoissonTetrahedralMesh D J)
      (i : J) (u : H (N.partition.cell i)),
      (∫ x in (N.partition.cell i : Set V), fn u x) = 0 →
        ‖massL(N.partition.cell i) u‖ ≤ C * stokesTetrahedronChartScale N i * gradNorm u := by
  obtain ⟨C, hC, hRef⟩ := referenceTetrahedron_meanZero
  refine ⟨C, hC, ?_⟩
  intro D J N i u hu
  let T := N.linear i
  let c := N.origin i
  let det := |LinearMap.det (T : V →ₗ[ℝ] V)|
  have hdet : 0 < det := abs_pos.mpr (LinearEquiv.isUnit_det' T.toLinearEquiv).ne_zero
  have hsqrt : 0 < Real.sqrt det := Real.sqrt_pos.2 hdet
  have himage : (fun x => T x + c) '' (Kref : Set V) = N.partition.cell i :=
    poissonAffineTetrahedron_image T c
  have hpull := memSobolev_comp_affine T c (memSobolev_fn u)
  rw [affinePreimage_eq_of_image_eq _ _ himage] at hpull
  obtain ⟨z, hz⟩ := (hpull.memSobolevMultiIndex
    (b := (basisFun (Fin 3) ℝ).toBasis)).exists_sobolevMultiIndex
  have hgrad : gradNorm z ≤
      (‖T.toContinuousLinearMap‖ * (Real.sqrt det)⁻¹) * gradNorm u := by
    have h := sobolevSeminorm_comp_affine_le_of_image T c himage (memSobolev_fn u)
    rw [← sobolevSeminorm_congr_ae hz, pow_one, Real.rpow_neg (abs_nonneg _),
      ← Real.sqrt_eq_rpow] at h
    have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (memSobolev_fn u).sobolevSeminorm_ne_top) h
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
      SobolevEuclidean.sobolevSeminorm_fn_one_toReal_eq_gradNorm,
      SobolevEuclidean.sobolevSeminorm_fn_one_toReal_eq_gradNorm] at hreal
    exact hreal
  have hmass : ‖massL(N.partition.cell i) u‖ ≤ Real.sqrt det * ‖massL(Kref) z‖ := by
    have h := sobolevSeminorm_le_comp_affine_of_image T c himage
      ((memSobolev_fn u).mono_order (by decide : (0 : ℕ∞) ≤ 1))
    rw [← sobolevSeminorm_congr_ae hz, pow_zero, one_mul, ← Real.sqrt_eq_rpow] at h
    have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      ((memSobolev_fn z).mono_order (by decide : (0 : ℕ∞) ≤ 1)).sobolevSeminorm_ne_top) h
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.sqrt_nonneg _),
      SobolevEuclidean.sobolevSeminorm_fn_zero_toReal_eq_norm,
      SobolevEuclidean.sobolevSeminorm_fn_zero_toReal_eq_norm] at hreal
    exact hreal
  have hz0 : (∫ x in (Kref : Set V), fn z x) = 0 := by
    rw [integral_congr_ae hz, ← affinePreimage_eq_of_image_eq _ _ himage]
    change (∫ x in (fun y => T y + c) ⁻¹' (N.partition.cell i : Set V),
      fn u (T x + c)) = 0
    rw [setIntegral_comp_affine (μ := volume), hu, smul_zero]
  calc
    _ ≤ Real.sqrt det * ‖massL(Kref) z‖ := hmass
    _ ≤ Real.sqrt det * (C * gradNorm z) :=
      mul_le_mul_of_nonneg_left ((norm_fnL_apply_le z).trans (hRef z hz0)) hsqrt.le
    _ ≤ Real.sqrt det * (C * ((‖T.toContinuousLinearMap‖ * (Real.sqrt det)⁻¹) * gradNorm u)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hgrad hC.le) hsqrt.le
    _ = _ := by
      change _ = C * ‖T.toContinuousLinearMap‖ * gradNorm u
      field_simp [hsqrt.ne']

/-- A bounded functional giving the normalized physical volume integral of a
scalar Sobolev function on a cell. -/
def stokesTetrahedronCellMeanL (i : I) : H (K(i)) →L[ℝ] ℝ := by
  letI : IsFiniteMeasure (volumeMeasure(i)) :=
    isFiniteMeasure_restrict.2 ((M.bounded.subset (M.cell_le i)).measure_lt_top.ne)
  exact (volume.real (K(i) : Set V))⁻¹ • Elliptic.load (K(i)) (Lp.const 2 (volumeMeasure(i)) 1)

/-- The cell mean functional evaluates the actual Sobolev representative. -/
theorem stokesTetrahedronCellMeanL_apply (i : I) (u : H (K(i))) :
    stokesTetrahedronCellMeanL M i u =
      (∫ x in (K(i) : Set V), fn u x) / volume.real (K(i) : Set V) := by
  let : IsFiniteMeasure (volumeMeasure(i)) :=
    isFiniteMeasure_restrict.2 ((M.bounded.subset (M.cell_le i)).measure_lt_top.ne)
  rw [stokesTetrahedronCellMeanL, smul_apply, smul_eq_mul, div_eq_inv_mul, Elliptic.load_apply]
  congr 1
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_const 2 (volumeMeasure(i)) (1 : ℝ)] with x hx
  change (Lp.const 2 (volumeMeasure(i)) (1 : ℝ)) x = 1 at hx
  change (Lp.const 2 (volumeMeasure(i)) (1 : ℝ)) x * fn u x = fn u x
  rw [hx, one_mul]

/-- The constant class in the physical surface $L^2$ space on a local facet. -/
def stokesTetrahedronFacetConstant (i : I) (r : Fin 4) (c : ℝ) :
    Lp ℝ 2 (stokesTetrahedronFaceMeasure M i r) := by
  letI := stokesTetrahedronFaceMeasure_isFinite M i r
  exact Lp.const 2 _ c

private theorem exists_centered_cell (i : I) (u : H (K(i))) :
    ∃ w : H (K(i)),
      (fn w =ᵐ[volumeMeasure(i)] fun x => fn u x - stokesTetrahedronCellMeanL M i u) ∧
      (∫ x in (K(i) : Set V), fn w x) = 0 ∧
      gradNorm w = gradNorm u ∧
      ∀ r : Fin 4, stokesTetrahedronCellTraceL M i r w =
        stokesTetrahedronCellTraceL M i r u -
          stokesTetrahedronFacetConstant M i r (stokesTetrahedronCellMeanL M i u) := by
  let c := stokesTetrahedronCellMeanL M i u
  have hb := M.bounded.subset (M.cell_le i)
  have hne : (K(i) : Set V).Nonempty := by
    change ((poissonAffineTetrahedron (M.linear i) (M.origin i) : Set V)).Nonempty
    rw [← poissonAffineTetrahedron_image (M.linear i) (M.origin i)]
    exact referenceTetrahedron_nonempty.image _
  have hvol : 0 < volume.real (K(i) : Set V) :=
    ENNReal.toReal_pos ((K(i)).isOpen.measure_ne_zero volume hne) hb.measure_lt_top.ne
  let : IsFiniteMeasure (volumeMeasure(i)) :=
    isFiniteMeasure_restrict.2 hb.measure_lt_top.ne
  have hm : MemSobolev (fun _ : V => c) 1 2 (K(i)) volume :=
    (contDiff_const : ContDiff ℝ 1 fun _ : V => c).memSobolev_of_isBounded hb 2
  obtain ⟨z, hz⟩ := (hm.memSobolevMultiIndex
    (b := (basisFun (Fin 3) ℝ).toBasis)).exists_sobolevMultiIndex
  have hu : fn (u - z) =ᵐ[volumeMeasure(i)] fun x => fn u x - c :=
    (fn_sub u z).trans ((EventuallyEq.refl _ _).sub hz)
  refine ⟨u - z, hu, ?_, ?_, ?_⟩
  · have hi : Integrable (fn u) (volumeMeasure(i)) :=
      (Lp.memLp (weakDeriv u 0)).integrable (by norm_num)
    rw [integral_congr_ae hu, integral_sub hi (integrable_const _), integral_const, smul_eq_mul]
    rw [Measure.real, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, ← Measure.real]
    change (∫ x in (K(i) : Set V), fn u x) - volume.real (K(i) : Set V) *
      stokesTetrahedronCellMeanL M i u = 0
    rw [stokesTetrahedronCellMeanL_apply, sub_eq_zero]
    exact (mul_div_cancel₀ _ hvol.ne').symm
  · have hzero (k : Fin 3) : weakDeriv z (MultiIndexLE.single k) = 0 := by
      apply Lp.eq_zero_iff_ae_eq_zero.mpr
      have h := SobolevEuclidean.weakDeriv_single_ae_eq_fderiv z contDiff_const hz k
      exact h.mono fun x hx => by simpa using hx
    have hsub (k : Fin 3) : weakDeriv (u - z) (MultiIndexLE.single k) =
        weakDeriv u (MultiIndexLE.single k) - weakDeriv z (MultiIndexLE.single k) :=
      (weakDerivL ℝ (basisFun (Fin 3) ℝ).toBasis 1 2 (K(i)) volume
        (MultiIndexLE.single k)).map_sub u z
    simp only [gradNorm_eq_sum p₂, hsub, hzero, sub_zero]
  · intro r
    rw [map_sub]
    congr 1
    let := stokesTetrahedronFaceMeasure_isFinite M i r
    change stokesTetrahedronCellTraceL M i r z =
      Lp.const 2 (stokesTetrahedronFaceMeasure M i r) c
    apply Lp.ext
    exact (stokesTetrahedronCellTraceL_ae_eq_const M i r z c hz).trans
      (Lp.coeFn_const 2 (stokesTetrahedronFaceMeasure M i r) c).symm

set_option maxHeartbeats 1000000 in
-- The centered estimate combines physical-height scaling with the cell Poincaré bound.
/-- There is a reference constant controlling the facet fluctuation from the
cell volume mean by the chart size and the physical cell's weak gradient. -/
theorem exists_stokesTetrahedron_centeredFacetTrace :
    ∃ C : ℝ, 0 < C ∧ ∀ {D : Opens V} {J : Type*} (N : PoissonTetrahedralMesh D J)
      (i : J) (r : Fin 4) (u : H (N.partition.cell i)),
      ‖stokesTetrahedronCellTraceL N i r u -
        stokesTetrahedronFacetConstant N i r (stokesTetrahedronCellMeanL N i u)‖ ^ 2 ≤
        C * (stokesTetrahedronChartScale N i * ‖(N.linear i).symm.toContinuousLinearMap‖) *
          stokesTetrahedronChartScale N i * gradNorm u ^ 2 := by
  obtain ⟨C, hC, hP⟩ := exists_stokesTetrahedron_cell_meanZero_poincare
  refine ⟨3 * (5 * C ^ 2 + 2), by positivity, ?_⟩
  intro D J N i r u
  obtain ⟨w, _, hmean, hgrad, htrace⟩ := exists_centered_cell N i u
  rw [← htrace r]
  let a := stokesTetrahedronChartScale N i
  let b := ‖(N.linear i).symm.toContinuousLinearMap‖
  let d := (stokesTetrahedronFaceHeight N i r)⁻¹
  let e := ‖massL(N.partition.cell i) w‖
  have hp := pow_le_pow_left₀ (show 0 ≤ e from norm_nonneg _) (hP N i w hmean) 2
  change e ^ 2 ≤ (C * a * gradNorm w) ^ 2 at hp
  have hd : 0 ≤ d := inv_nonneg.2 (stokesTetrahedronFaceHeight_pos N i r).le
  calc
    _ ≤ d * (5 * e ^ 2 + 2 * a ^ 2 * gradNorm w ^ 2) :=
      stokesTetrahedronCellTraceL_norm_sq_le N i r w
    _ ≤ d * (5 * (C * a * gradNorm w) ^ 2 + 2 * a ^ 2 * gradNorm w ^ 2) := by
      gcongr
    _ ≤ (3 * b) * (5 * (C * a * gradNorm w) ^ 2 + 2 * a ^ 2 * gradNorm w ^ 2) :=
      mul_le_mul_of_nonneg_right (stokesTetrahedronFaceHeight_inv_le N i r) (by positivity)
    _ = _ := by
      rw [hgrad]
      change 3 * b * (5 * (C * a * gradNorm u) ^ 2 + 2 * a ^ 2 * gradNorm u ^ 2) =
        3 * (5 * C ^ 2 + 2) * (a * b) * a * gradNorm u ^ 2
      ring

/-- The volume fluctuation about the actual cell mean satisfies the
reference Poincaré bound at the physical chart size. -/
theorem exists_stokesTetrahedron_centeredCellMass :
    ∃ C : ℝ, 0 < C ∧ ∀ {D : Opens V} {J : Type*} (N : PoissonTetrahedralMesh D J)
      (i : J) (u : H (N.partition.cell i)),
      (∫ x in (N.partition.cell i : Set V), (fn u x - stokesTetrahedronCellMeanL N i u) ^ 2) ≤
        C * stokesTetrahedronChartScale N i ^ 2 * gradNorm u ^ 2 := by
  obtain ⟨C, hC, hP⟩ := exists_stokesTetrahedron_cell_meanZero_poincare
  refine ⟨C ^ 2, by positivity, ?_⟩
  intro D J N i u
  obtain ⟨w, hw, hz, hg, _⟩ := exists_centered_cell N i u
  have hi := SobolevEuclidean.integral_abs_rpow_eq_norm_fnL p₂ w hw
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, sq_abs] at hi
  rw [hi, ← hg]
  have hp := pow_le_pow_left₀ (norm_nonneg _) (hP N i w hz) 2
  simpa only [mul_pow] using hp

private theorem facet_norm_sq {μ : Measure V} (f : Lp ℝ 2 μ) :
    ‖f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
    Lp.norm_rpow_eq_integral (p := (2 : ℝ≥0∞)) (by norm_num) ENNReal.ofNat_ne_top f

set_option maxHeartbeats 1400000 in
-- Both trace representatives are compared over the same physical measure.
/-- The squared jump of the two incident physical volume means, weighted
by the facet area, is controlled by their centered facet traces. -/
theorem StokesTetrahedronInteriorFace.cellMean_jump_sq_mul_area_le
    (F : StokesTetrahedronInteriorFace M) (u : stokesZeroBoundaryVelocity Ω) (k : Fin 3) :
    let wₗ := stokesTetrahedronRestrictVelocityComponentL M F.left k u
    let wᵣ := stokesTetrahedronRestrictVelocityComponentL M F.right k u
    let mₗ := stokesTetrahedronCellMeanL M F.left wₗ
    let mᵣ := stokesTetrahedronCellMeanL M F.right wᵣ
    let fₗ := stokesTetrahedronCellTraceL M F.left F.leftOpposite wₗ -
      stokesTetrahedronFacetConstant M F.left F.leftOpposite mₗ
    let fᵣ := stokesTetrahedronCellTraceL M F.right F.rightOpposite wᵣ -
      stokesTetrahedronFacetConstant M F.right F.rightOpposite mᵣ
    F.area * (mₗ - mᵣ) ^ 2 ≤ 2 * (‖fₗ‖ ^ 2 + ‖fᵣ‖ ^ 2) := by
  dsimp only
  let wₗ := stokesTetrahedronRestrictVelocityComponentL M F.left k u
  let wᵣ := stokesTetrahedronRestrictVelocityComponentL M F.right k u
  let mₗ := stokesTetrahedronCellMeanL M F.left wₗ
  let mᵣ := stokesTetrahedronCellMeanL M F.right wᵣ
  let μ := F.surfaceMeasure
  let ν := stokesTetrahedronFaceMeasure M F.right F.rightOpposite
  let Tₗ : Lp ℝ 2 μ := stokesTetrahedronCellTraceL M F.left F.leftOpposite wₗ
  let Tᵣ : Lp ℝ 2 ν := stokesTetrahedronCellTraceL M F.right F.rightOpposite wᵣ
  let : IsFiniteMeasure ν := stokesTetrahedronFaceMeasure_isFinite M F.right F.rightOpposite
  let fₗ := Tₗ - Lp.const 2 μ mₗ
  let fᵣ := Tᵣ - Lp.const 2 ν mᵣ
  change F.area * (mₗ - mᵣ) ^ 2 ≤ 2 * (‖fₗ‖ ^ 2 + ‖fᵣ‖ ^ 2)
  have hm : ν = μ := F.faceMeasure_eq
  have hle : ae μ ≤ ae ν := by rw [hm]
  have hl : (fₗ : V → ℝ) =ᵐ[μ] fun x => Tₗ x - mₗ :=
    (Lp.coeFn_sub Tₗ _).trans ((EventuallyEq.refl _ _).sub (Lp.coeFn_const 2 μ mₗ))
  have hr : (fᵣ : V → ℝ) =ᵐ[μ] fun x => Tᵣ x - mᵣ :=
    ((Lp.coeFn_sub Tᵣ _).trans
      ((EventuallyEq.refl _ _).sub (Lp.coeFn_const 2 ν mᵣ))).filter_mono hle
  have hpoint : ∀ᵐ x ∂μ, (mₗ - mᵣ) ^ 2 ≤ 2 * (‖fₗ x‖ ^ 2 + ‖fᵣ x‖ ^ 2) := by
    filter_upwards [hl, hr, F.scalarCellTrace_ae_eq u k] with x hx hy hz
    have hEq : Tᵣ x = Tₗ x := hz
    change fₗ x = Tₗ x - mₗ at hx
    change fᵣ x = Tᵣ x - mᵣ at hy
    rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, hx, hy, hEq]
    nlinarith only [sq_nonneg ((Tₗ x - mₗ) + (Tₗ x - mᵣ))]
  have hi (ρ : Measure V) (f : Lp ℝ 2 ρ) :
      Integrable (fun x => ‖f x‖ ^ 2) ρ := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      (Lp.memLp f).integrable_norm_rpow (by norm_num) ENNReal.ofNat_ne_top
  have hir : Integrable (fun x => ‖fᵣ x‖ ^ 2) μ :=
    Eq.mp (congrArg (fun ρ => Integrable (fun x => ‖fᵣ x‖ ^ 2) ρ) hm) (hi ν fᵣ)
  have hh := integral_mono_ae (integrable_const _) (((hi μ fₗ).add hir).const_mul 2) hpoint
  rw [integral_const, smul_eq_mul, integral_const_mul] at hh
  simp only [Pi.add_apply] at hh
  rw [integral_add (hi μ fₗ) hir] at hh
  rw [facet_norm_sq, facet_norm_sq]
  rw [congrArg (fun ρ : Measure V => ∫ x, ‖fᵣ x‖ ^ 2 ∂ρ) hm]
  exact hh

local notation "freeVertices" => M.freeNodes (p1Node (d := 3))

/-- Choose a physically incident cell and local slot for each free vertex. -/
def stokesTetrahedronAveragingVertexCell (a : freeVertices) : I × Fin 4 :=
  (show ∃ p : I × Fin 4, vertex(p.1, p.2) = a.val from a.property.1).choose

/-- The source cell for each mean contains the actual free vertex. -/
theorem stokesTetrahedronAveragingVertexCell_vertex (a : freeVertices) :
    vertex((stokesTetrahedronAveragingVertexCell M a).1,
      (stokesTetrahedronAveragingVertexCell M a).2) = a.val :=
  (show ∃ p : I × Fin 4, vertex(p.1, p.2) = a.val from a.property.1).choose_spec

private theorem finite_freeVertices [Finite I] : (freeVertices).Finite :=
  (Set.finite_range (fun p : I × Fin 4 => vertex(p.1, p.2))).subset Set.sdiff_subset

/-- The bounded free-vertex functional is the mean on the chosen incident cell. -/
def stokesTetrahedronVertexMeanL (a : freeVertices) : H Ω →L[ℝ] ℝ :=
  let i := (stokesTetrahedronAveragingVertexCell M a).1
  (stokesTetrahedronCellMeanL M i).comp
    (SobolevMultiIndex.restrictL ℝ (basisFun (Fin 3) ℝ).toBasis 1 2 volume (M.cell_le i))

/-- The vertex mean uses the actual weak function on its incident tetrahedron. -/
theorem stokesTetrahedronVertexMeanL_apply (a : freeVertices) (u : H Ω) :
    stokesTetrahedronVertexMeanL M a u =
      let i := (stokesTetrahedronAveragingVertexCell M a).1
      (∫ x in (K(i) : Set V), fn u x) / volume.real (K(i) : Set V) := by
  dsimp only [stokesTetrahedronVertexMeanL, ContinuousLinearMap.comp_apply]
  rw [stokesTetrahedronCellMeanL_apply]
  congr 1
  exact integral_congr_ae (SobolevMultiIndex.fn_restrictL _ u)

/-- The physical affine averaging map. Each free nodal coefficient is the
mean on its chosen incident cell, and homogeneous boundary coefficients are
zero by the existing physical nodal expansion. -/
def stokesTetrahedronP1AveragingL [Finite I] : H Ω →L[ℝ] H₀ Ω := by
  classical
  letI := (finite_freeVertices M).fintype
  exact ∑ a : freeVertices,
    (stokesTetrahedronVertexMeanL M a).smulRight (M.p1FreeExpansion (Pi.single a 1))

/-- The averaging map assembles the physical means through the free nodal
expansion, so its output is in the actual conforming affine space. -/
theorem stokesTetrahedronP1AveragingL_apply [Finite I] (u : H Ω) :
    stokesTetrahedronP1AveragingL M u =
      M.p1FreeExpansion (fun a => stokesTetrahedronVertexMeanL M a u) := by
  classical
  let := (finite_freeVertices M).fintype
  rw [stokesTetrahedronP1AveragingL, sum_apply]
  simp only [ContinuousLinearMap.smulRight_apply, ← map_smul, ← map_sum]
  congr 1
  funext a
  simp [Pi.single_apply]

local notation "U₀" => stokesZeroBoundaryVelocity Ω

private def averagedComponentL [Finite I] (k : Fin 3) : U₀ →L[ℝ] H₀ Ω :=
  (stokesTetrahedronP1AveragingL M).comp
    ((PiLp.proj 2 (fun _ : Fin 3 => H Ω) k).comp (stokesZeroBoundaryVelocity Ω).subtypeL)

/-- Apply physical incident-cell averaging to each component of the global
homogeneous velocity using the same free vertex and cell choices. -/
def stokesTetrahedronP1VelocityAveragingL [Finite I] : U₀ →L[ℝ] U₀ :=
  (((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => H Ω)).symm.toContinuousLinearMap).comp
    (ContinuousLinearMap.pi fun k => (H₀ Ω).subtypeL.comp (averagedComponentL M k))).codRestrict
    (stokesZeroBoundaryVelocity Ω) fun u k => (averagedComponentL M k u).property

/-- The averaged homogeneous velocity has all components in the physical
conforming affine nodal space. -/
theorem stokesTetrahedronP1VelocityAveragingL_nodal [Finite I] (u : U₀) (k : Fin 3) :
    (⟨(stokesTetrahedronP1VelocityAveragingL M u).val k,
      (stokesTetrahedronP1VelocityAveragingL M u).property k⟩ : H₀ Ω) ∈ M.p1NodalSpace := by
  change stokesTetrahedronP1AveragingL M (u.val k) ∈ M.p1NodalSpace
  rw [stokesTetrahedronP1AveragingL_apply]
  exact ⟨_, rfl⟩

variable [Fintype I]

/-- The physical cell gradient energies add to the global Stokes Dirichlet
energy, since the open tetrahedral partition covers up to volume-null facets. -/
theorem stokesTetrahedronCellVelocityGradientSq_sum (u : U₀) :
    (∑ i, stokesTetrahedronCellVelocityGradientSq M i u) = stokesVelocityForm Ω u.val u.val := by
  simp only [stokesTetrahedronCellVelocityGradientSq, stokesVelocityForm_apply,
    Elliptic.dirichletForm_self_eq_gradNorm_sq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hV := memSobolev_fn (u.val k)
  have he := sobolevSeminorm_rpow_eq_sum (p := 2) ENNReal.ofNat_ne_top
    M.cell_le M.partition.cell_disjoint M.partition.iUnion_cell_ae_eq hV
  simp only [ENNReal.toReal_ofNat, ← Nat.cast_ofNat (R := ℝ) (n := 2), ENNReal.rpow_natCast] at he
  have hs := congrArg ENNReal.toReal he
  rw [ENNReal.toReal_sum (fun i _ => ENNReal.pow_ne_top
    (hV.mono_set (M.cell_le i)).sobolevSeminorm_ne_top)] at hs
  simp only [ENNReal.toReal_pow, SobolevEuclidean.sobolevSeminorm_fn_one_toReal_eq_gradNorm] at hs
  rw [hs]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hr : fn (stokesTetrahedronRestrictVelocityComponentL M i k u)
      =ᵐ[volumeMeasure(i)] fn (u.val k) :=
    SobolevMultiIndex.fn_restrictL (M.cell_le i) (u.val k)
  rw [← SobolevEuclidean.sobolevSeminorm_fn_one_toReal_eq_gradNorm
    (stokesTetrahedronRestrictVelocityComponentL M i k u), sobolevSeminorm_congr_ae hr]
  rfl

/-- The physical vertex-star patch energy counts each cell once for every
pair of local slots at the same physical vertex. -/
def stokesTetrahedronVertexPatchEnergy (u : U₀) (i : I) : ℝ := by
  classical
  exact ∑ r : Fin 4, ∑ j : I, ∑ s : Fin 4,
    if vertex(i, r) = vertex(j, s) then stokesTetrahedronCellVelocityGradientSq M j u else 0

/-- A geometric bound on the number of local incidences at any physical
vertex bounds the total overlap of all vertex-star gradient energies. -/
theorem stokesTetrahedronVertexPatchEnergy_sum_le (u : U₀) {B : ℝ}
    (hB : ∀ z : V, (((Finset.univ : Finset (I × Fin 4)).filter
      (fun p => vertex(p.1, p.2) = z)).card : ℝ) ≤ B) :
    (∑ i, stokesTetrahedronVertexPatchEnergy M u i) ≤
      (4 * B) * stokesVelocityForm Ω u.val u.val := by
  classical
  let node (p : I × Fin 4) := vertex(p.1, p.2)
  let g (i : I) := stokesTetrahedronCellVelocityGradientSq M i u
  have hnonneg (i : I) : 0 ≤ g i := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have he : (∑ i, stokesTetrahedronVertexPatchEnergy M u i) =
      ∑ p : I × Fin 4, ∑ q : I × Fin 4, if node p = node q then g q.1 else 0 := by
    simp only [stokesTetrahedronVertexPatchEnergy, Fintype.sum_prod_type, node, g]
  rw [he, Finset.sum_comm, ← stokesTetrahedronCellVelocityGradientSq_sum M u]
  calc
    _ ≤ ∑ q : I × Fin 4, B * g q.1 := by
      refine Finset.sum_le_sum fun q _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (hB (node q)) (hnonneg q.1)
    _ = _ := by
      simp only [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_ofNat, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring


omit [Fintype I] in
private theorem cell_chartScale_pos (i : I) : 0 < stokesTetrahedronChartScale M i := by
  have he := (M.linear i).toContinuousLinearMap.le_opNorm (single 0 (1 : ℝ))
  have hn : (M.linear i) (single 0 (1 : ℝ)) ≠ 0 :=
    (map_ne_zero_iff (M.linear i) (M.linear i).injective).2 (by simp)
  exact (norm_pos_iff.2 hn).trans_le (by simpa [stokesTetrahedronChartScale] using he)

omit [Fintype I] in
private theorem vertex_index_injective (i : I) :
    Function.Injective (poissonTetrahedronVertex (M.linear i) (M.origin i)) := by
  intro r s h
  have he : p1Node r = p1Node s :=
    WithLp.toLp_injective 2 ((M.linear i).injective (add_right_cancel h))
  have hz := congrArg (fun v => MvPolynomial.eval v (bary r)) he
  by_contra hn
  simp [eval_bary_p1Node, hn] at hz

set_option maxHeartbeats 1400000 in
-- Use radius δ common to the vertex star and the reference inscribed ball.
/-- Shape regularity alone bounds the number of cells incident at any
physical vertex. Each incident tetrahedron contains a different small ball
inside one ball about the vertex. -/
theorem stokesTetrahedron_vertexIncidence_card_le_of_shape {σ : ℝ} (hσ : 0 < σ)
    (hshape : ∀ i, stokesTetrahedronChartScale M i *
      ‖(M.linear i).symm.toContinuousLinearMap‖ ≤ σ) (z : V) :
    (((Finset.univ : Finset (I × Fin 4)).filter
      (fun p => vertex(p.1, p.2) = z)).card : ℝ) ≤ (48 * (σ + 1)) ^ 3 := by
  classical
  let a := stokesTetrahedronChartScale M
  let m (i : I) := min (a i) 1
  let δ : ℝ := ∏ i : I, m i
  have hm (i : I) : 0 < m i := lt_min (cell_chartScale_pos M i) zero_lt_one
  have hδ : 0 < δ := Finset.prod_pos fun i _ => hm i
  have hδa (i : I) : δ ≤ a i := by
    change (∏ j, m j) ≤ a i
    rw [← Finset.mul_prod_erase _ m (Finset.mem_univ i)]
    exact (mul_le_of_le_one_right (hm i).le
      (Finset.prod_le_one₀ (fun j _ => (hm j).le) (fun j _ => min_le_right (a j) 1))).trans
      (min_le_left _ _)
  let τ (i : I) := δ / a i
  have hτ (i : I) : 0 < τ i := div_pos hδ (cell_chartScale_pos M i)
  have hτ₁ (i : I) : τ i ≤ 1 := (div_le_one (cell_chartScale_pos M i)).2 (hδa i)
  let s : ℝ := δ / (16 * (σ + 1))
  have hs : 0 < s := by dsimp [s]; positivity
  have hsδ : s ≤ δ := by
    apply (div_le_iff₀ (by positivity : 0 < 16 * (σ + 1))).2
    nlinarith only [hδ, hσ, mul_nonneg hδ.le hσ.le]
  let q : V := WithLp.toLp 2 (fun _ : Fin 3 => (1 / 4 : ℝ))
  have hq : q ∈ Kref := closedBall_subset_referenceTetrahedron (by simp [q])
  let c (i : I) := M.linear i q + M.origin i
  have hc (i : I) : c i ∈ K(i) := by
    change c i ∈ (poissonAffineTetrahedron (M.linear i) (M.origin i) : Set V)
    rw [← poissonAffineTetrahedron_image]
    exact mem_image_of_mem _ hq
  let y (p : I × Fin 4) := vertex(p.1, p.2) + τ p.1 • (c p.1 - vertex(p.1, p.2))
  let B (p : I × Fin 4) := Metric.ball (y p) s
  have hBi (p : I × Fin 4) : B p ⊆ (K(p.1) : Set V) := by
    intro x hx
    let i := p.1
    let T := M.linear i
    let v : V := WithLp.toLp 2 (p1Node p.2)
    let w := q + (τ i)⁻¹ • T.symm (x - y p)
    have hdist : ‖x - y p‖ ≤ s := le_of_lt (Metric.mem_ball.1 hx)
    have hw : w ∈ Kref := by
      apply closedBall_subset_referenceTetrahedron
      change dist w q ≤ 1 / 16
      rw [dist_eq_norm, show w - q = (τ i)⁻¹ • T.symm (x - y p) from add_sub_cancel_left _ _,
        norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (hτ i).le)]
      calc
        _ ≤ (τ i)⁻¹ * (‖T.symm.toContinuousLinearMap‖ * s) :=
          mul_le_mul_of_nonneg_left ((T.symm.toContinuousLinearMap.le_opNorm _).trans
            (mul_le_mul_of_nonneg_left hdist (norm_nonneg _))) (inv_nonneg.2 (hτ i).le)
        _ = (a i * ‖T.symm.toContinuousLinearMap‖) / (16 * (σ + 1)) := by
          dsimp [τ, s]
          field_simp [hδ.ne', (cell_chartScale_pos M i).ne', hσ.ne', show σ + 1 ≠ 0 by positivity]
        _ ≤ 1 / 16 := (div_le_iff₀ (by positivity)).2 (by linarith [hshape i])
    have hv : v ∈ closure (Kref : Set V) :=
      poissonTetrahedronReferencePoint_mem_closure (p1Node_mem p.2)
    have hcomb : τ i • w + (1 - τ i) • v ∈ Kref := by
      have hi : w ∈ interior (Kref : Set V) := by
        rwa [EuclideanSpace.referenceTetrahedron.isOpen.interior_eq]
      exact interior_subset (convex_referenceTetrahedron.combo_interior_closure_mem_interior hi hv
        (hτ i) (sub_nonneg.2 (hτ₁ i)) (by ring : τ i + (1 - τ i) = 1))
    have heq : T (τ i • w + (1 - τ i) • v) + M.origin i = x := by
      rw [show w = q + (τ i)⁻¹ • T.symm (x - y p) from rfl]
      simp only [map_add, map_smul, ContinuousLinearEquiv.apply_symm_apply, smul_add, smul_smul,
        mul_inv_cancel₀ (hτ i).ne', one_smul]
      change τ i • T q + (x - (T v + M.origin i +
        τ i • (T q + M.origin i - (T v + M.origin i)))) +
        (1 - τ i) • T v + M.origin i = x
      module
    rw [← heq]
    change T (τ i • w + (1 - τ i) • v) + M.origin i ∈
      (poissonAffineTetrahedron T (M.origin i) : Set V)
    rw [← poissonAffineTetrahedron_image T (M.origin i)]
    exact mem_image_of_mem _ hcomb
  let S := (Finset.univ : Finset (I × Fin 4)).filter (fun p => vertex(p.1, p.2) = z)
  have hdisj : Set.PairwiseDisjoint (S : Set (I × Fin 4)) B := by
    intro p hp r hr hne
    have hpz := (Finset.mem_filter.1 hp).2
    have hrz := (Finset.mem_filter.1 hr).2
    have hpr : p.1 ≠ r.1 := by
      intro h
      apply hne
      apply Prod.ext h
      apply vertex_index_injective M p.1
      simpa only [← h] using hpz.trans hrz.symm
    exact (M.partition.cell_disjoint hpr).mono (hBi p) (hBi r)
  have hsub : (⋃ p ∈ S, B p) ⊆ Metric.ball z (3 * δ) := by
    intro x hx
    obtain ⟨p, hp, hx⟩ := Set.mem_iUnion₂.1 hx
    have hpz := (Finset.mem_filter.1 hp).2
    have hcenter : dist (y p) z ≤ 2 * δ := by
      rw [← hpz, dist_eq_norm]
      change ‖vertex(p.1, p.2) + τ p.1 • (c p.1 - vertex(p.1, p.2)) -
        vertex(p.1, p.2)‖ ≤ _
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (hτ p.1).le]
      calc
        _ ≤ τ p.1 * (2 * a p.1) := mul_le_mul_of_nonneg_left
          (stokesTetrahedron_norm_sub_vertex_le M _ _ (hc p.1)) (hτ p.1).le
        _ = (δ / a p.1 * a p.1) * 2 := by dsimp only [τ]; ring
        _ = _ := by rw [div_mul_cancel₀ δ (show a p.1 ≠ 0 from (cell_chartScale_pos M p.1).ne')];
                    ring
    apply Metric.mem_ball.2
    have htri := dist_triangle x (y p) z
    linarith only [htri, Metric.mem_ball.1 hx, hcenter, hsδ]
  let b := volume.real (Metric.ball (0 : V) 1)
  have hb : 0 < b := ENNReal.toReal_pos (Metric.measure_ball_pos volume _ zero_lt_one).ne'
    measure_ball_lt_top.ne
  have ball_volume (x : V) {ρ : ℝ} (hρ : 0 < ρ) :
      volume.real (Metric.ball x ρ) = ρ ^ 3 * b := by
    rw [measureReal_def, Measure.addHaar_ball_of_pos volume x hρ, finrank_euclideanSpace_fin,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
    rfl
  have hh := measureReal_mono hsub (measure_ball_lt_top (μ := (volume : Measure V))).ne
  rw [measureReal_biUnion_finset hdisj (fun _ _ => measurableSet_ball),
    ball_volume z (by positivity)] at hh
  have hs' : 0 < s ^ 3 * b := by positivity
  have he : (∑ p ∈ S, volume.real (B p)) = (S.card : ℝ) * (s ^ 3 * b) := by
    simp only [B, ball_volume _ hs, Finset.sum_const, nsmul_eq_mul]
  rw [he] at hh
  apply (mul_le_mul_iff_left₀ hs').1
  refine hh.trans_eq ?_
  dsimp [s]
  field_simp [show σ + 1 ≠ 0 by positivity]
  ring


/-- The total physical vertex-star energy has a shape-uniform overlap bound
even if the tetrahedral chart sizes vary over the mesh. -/
theorem stokesTetrahedronVertexPatchEnergy_sum_le_of_shape (u : U₀) {σ : ℝ} (hσ : 0 < σ)
    (hshape : ∀ i, stokesTetrahedronChartScale M i *
      ‖(M.linear i).symm.toContinuousLinearMap‖ ≤ σ) :
    (∑ i, stokesTetrahedronVertexPatchEnergy M u i) ≤
      (4 * (48 * (σ + 1)) ^ 3) * stokesVelocityForm Ω u.val u.val :=
  stokesTetrahedronVertexPatchEnergy_sum_le M u
    (stokesTetrahedron_vertexIncidence_card_le_of_shape M hσ hshape)


end
end ElmanSilvesterWathen.Chapter03
