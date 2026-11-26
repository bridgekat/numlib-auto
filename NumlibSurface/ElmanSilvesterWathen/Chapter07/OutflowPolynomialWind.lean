/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter07.OutflowVariableRobin

/-!
# A polynomial inflow–outlet benchmark for variable Robin regularity

The half-square has essential data on the left, bottom, and top, with natural
outflow on the right as in the setting of §7.3.4 of [elman2014finite]. The
polynomial wind below is an explicit test of this configuration. Its normal
speed varies along the outlet and the adjoint retains that physical coefficient.
-/

open Filter MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped ENNReal InnerProductSpace

namespace ElmanSilvesterWathen.Chapter07

open Chapter01 Chapter03 Chapter06 Chapter11

noncomputable section

local notation "V" => FlowSpace 2
local notation "D" => rectangularCavity (1 / 2) 1
private theorem polynomialOutflow_width_pos : (0 : ℝ) < 1 / 2 := by norm_num
local notation "hL" => polynomialOutflow_width_pos
local notation "B" => rectangularCavityBoundaryData hL zero_lt_one
local notation "T" => rectangularCavity_traceFamily hL zero_lt_one
local notation "Γ" => rectangularOutflowEssential (1 / 2) 1
local notation "N" => CavityWall.right.face (1 / 2) 1
local notation "K" => rectangularOutflowSpace hL zero_lt_one
local notation "H₁" => SobolevEuclidean 2 1 2 D
local notation "H₂" => SobolevEuclidean 2 2 2 D
local notation "F" => poissonL2 D
local notation "vol" => volume.restrict (D : Set V)
local notation "σN" => Measure.restrict (BoundaryData.σ B) N
local notation "V₂" => poissonVolumeValue
local notation "e" => fun i : Fin 2 ↦ EuclideanSpace.single i (1 : ℝ)
local notation "px" => EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
local notation "py" => EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)

/-- A polynomial incompressible wind with a transverse component in the interior.
The horizontal speed is $1+x+2(1-x)y$ and the vertical speed is $y(y-1)$. -/
def outflowPolynomialWind (x : V) : V :=
  planeVector (1 + x 0 + 2 * (1 - x 0) * x 1) (x 1 * (x 1 - 1))

/-- The physical outward normal speed on the right wall, at height `y`. -/
def outflowPolynomialRobinProfile (y : ℝ) : ℝ := 3 / 2 + y

/-- The polynomial wind is smooth on the ambient plane. -/
theorem outflowPolynomialWind_smooth : ContDiff ℝ 2 outflowPolynomialWind := by
  have hx : ContDiff ℝ 2 (fun x : V ↦ x 0) := (px : V →L[ℝ] ℝ).contDiff
  have hy : ContDiff ℝ 2 (fun x : V ↦ x 1) := (py : V →L[ℝ] ℝ).contDiff
  unfold outflowPolynomialWind planeVector
  exact (((contDiff_const.add hx).add ((contDiff_const.mul (contDiff_const.sub hx)).mul hy)).smul
    contDiff_const).add ((hy.mul (hy.sub contDiff_const)).smul contDiff_const)

private theorem outflowPolynomialProfile_smooth : ContDiff ℝ 2 outflowPolynomialRobinProfile :=
  contDiff_const.add contDiff_id

private theorem outflowPolynomialWind_fderiv (x d : V) :
    fderiv ℝ outflowPolynomialWind x d =
      planeVector ((1 - 2 * x 1) * d 0 + 2 * (1 - x 0) * d 1) ((2 * x 1 - 1) * d 1) := by
  have hx := (px : V →L[ℝ] ℝ).hasFDerivAt (x := x)
  have hy := (py : V →L[ℝ] ℝ).hasFDerivAt (x := x)
  have h₀ := (hx.const_add (1 : ℝ)).add
    ((((hx.const_sub (1 : ℝ)).const_mul (2 : ℝ))).mul hy)
  have h₁ := hy.mul (hy.sub_const (1 : ℝ))
  have h := (h₀.smul_const (e 0)).add (h₁.smul_const (e 1))
  change HasFDerivAt outflowPolynomialWind _ x at h
  rw [h.fderiv]
  apply WithLp.ofLp_injective 2
  funext i
  fin_cases i <;> simp [planeVector, EuclideanSpace.single, smul_eq_mul] <;> ring

/-- The polynomial benchmark has zero divergence pointwise. -/
theorem outflowPolynomialWind_div (x : V) : EuclideanSpace.div outflowPolynomialWind x = 0 := by
  simp [EuclideanSpace.div, outflowPolynomialWind_fderiv, Fin.sum_univ_two]

private theorem polynomialOutflow_normal_right {x : V} (hx : x ∈ N) :
    (B).ν x = e 0 := by
  change rectangularCavityNormal (1 / 2) 1 x = _
  rw [rectangularCavityNormal_eq_wall hL zero_lt_one .right hx]
  simp [CavityWall.normal, planeVector]

/-- The right-face normal speed equals the affine Robin coefficient pointwise. -/
theorem outflowPolynomialWind_normal_right {x : V} (hx : x ∈ N) :
    ⟪outflowPolynomialWind x, (B).ν x⟫_ℝ = outflowPolynomialRobinProfile (x 1) := by
  have hx₀ : x 0 = 1 / 2 := hx.1
  calc
    ⟪outflowPolynomialWind x, (B).ν x⟫_ℝ = outflowPolynomialWind x 0 := by
      rw [polynomialOutflow_normal_right hx]
      simp [EuclideanSpace.inner_single_right]
    _ = _ := by
      simp only [outflowPolynomialWind, planeVector_zero_coord, outflowPolynomialRobinProfile, hx₀]
      ring

/-- The right face is a strict outflow. Heights are the physical outlet coordinates. -/
theorem outflowPolynomialRobinProfile_bounds {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    (3 / 2 : ℝ) ≤ outflowPolynomialRobinProfile y ∧ outflowPolynomialRobinProfile y ≤ 5 / 2 := by
  dsimp only [outflowPolynomialRobinProfile]
  exact ⟨by linarith [hy.1], by linarith [hy.2]⟩

/-- The Robin coefficient is genuinely variable even on the open outlet. -/
theorem outflowPolynomialRobinProfile_strictMono : StrictMono outflowPolynomialRobinProfile := by
  intro s t h
  dsimp only [outflowPolynomialRobinProfile]
  linarith only [h]

private theorem polynomialOutflow_normal_ae :
    ∀ᵐ x ∂σN, ⟪outflowPolynomialWind x, (B).ν x⟫_ℝ = outflowPolynomialRobinProfile (x 1) :=
  (ae_restrict_mem (CavityWall.right.measurableSet_face (1 / 2) 1)).mono
    fun _ hx ↦ outflowPolynomialWind_normal_right hx

/-- The left wall is a strict inflow, and the horizontal walls are impermeable. -/
theorem outflowPolynomialWind_other_faces :
    (∀ x ∈ CavityWall.left.face (1 / 2) 1,
      ⟪outflowPolynomialWind x, (B).ν x⟫_ℝ = -(1 + 2 * x 1)) ∧
    (∀ x ∈ CavityWall.bottom.face (1 / 2) 1, ⟪outflowPolynomialWind x, (B).ν x⟫_ℝ = 0) ∧
    (∀ x ∈ CavityWall.top.face (1 / 2) 1, ⟪outflowPolynomialWind x, (B).ν x⟫_ℝ = 0) := by
  constructor
  · intro x hx
    have he : x 0 = 0 := hx.1
    change ⟪outflowPolynomialWind x, rectangularCavityNormal (1 / 2) 1 x⟫_ℝ = _
    rw [rectangularCavityNormal_eq_wall hL zero_lt_one .left hx]
    simp [CavityWall.normal, planeVector, EuclideanSpace.inner_single_right, outflowPolynomialWind,
      he]
  constructor
  · intro x hx
    have hy : x 1 = 0 := hx.1
    change ⟪outflowPolynomialWind x, rectangularCavityNormal (1 / 2) 1 x⟫_ℝ = _
    rw [rectangularCavityNormal_eq_wall hL zero_lt_one .bottom hx]
    simp [CavityWall.normal, planeVector, EuclideanSpace.inner_single_right, outflowPolynomialWind,
      hy]
  · intro x hx
    have hy : x 1 = 1 := hx.1
    change ⟪outflowPolynomialWind x, rectangularCavityNormal (1 / 2) 1 x⟫_ℝ = _
    rw [rectangularCavityNormal_eq_wall hL zero_lt_one .top hx]
    simp [CavityWall.normal, planeVector, EuclideanSpace.inner_single_right, outflowPolynomialWind,
      hy]

/-- The normal speed is strictly negative on the inlet and strictly positive on the outlet. -/
theorem outflowPolynomialWind_normal_sign :
    (∀ x ∈ CavityWall.left.face (1 / 2) 1, ⟪outflowPolynomialWind x, (B).ν x⟫_ℝ < 0) ∧
    (∀ x ∈ N, 0 < ⟪outflowPolynomialWind x, (B).ν x⟫_ℝ) := by
  constructor
  · intro x hx
    rw [outflowPolynomialWind_other_faces.1 x hx]
    have hy : (0 : ℝ) < x 1 := hx.2.1
    linarith only [hy]
  · intro x hx
    rw [outflowPolynomialWind_normal_right hx]
    exact (by norm_num : (0 : ℝ) < 3 / 2).trans_le
      (outflowPolynomialRobinProfile_bounds (Ioo_subset_Icc_self hx.2)).1

private theorem norm_planeVector_le (a b : ℝ) : ‖planeVector a b‖ ≤ ‖a‖ + ‖b‖ := by
  unfold planeVector
  simpa [norm_smul, EuclideanSpace.single] using
    (norm_add_le (a • e 0) (b • e 1))

/-- On the physical half-square both the wind and its derivative have norm at most four. -/
theorem outflowPolynomialWind_norm_bounds {x : V} (hx : x ∈ (D : Set V)) :
    ‖outflowPolynomialWind x‖ ≤ 4 ∧ ‖fderiv ℝ outflowPolynomialWind x‖ ≤ 4 := by
  change x 0 ∈ Ioo (0 : ℝ) (1 / 2) ∧ x 1 ∈ Ioo (0 : ℝ) 1 at hx
  have h₀ := hx.1.1.le
  have h₁ := hx.1.2.le
  have h₂ := hx.2.1.le
  have h₃ := hx.2.2.le
  have hm : 0 ≤ 1 - x 0 := by linarith
  have a : |1 - 2 * x 1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have b : |2 * (1 - x 0)| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have c : |2 * x 1 - 1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  constructor
  · have hA : |1 + x 0 + 2 * (1 - x 0) * x 1| ≤ 3 := by
      have hposX : 0 ≤ 1 + x 0 + 2 * (1 - x 0) * x 1 := by positivity
      have hU : (2 * (1 - x 0)) * x 1 ≤ (2 * (1 - x 0)) * 1 :=
        mul_le_mul_of_nonneg_left h₃ (by positivity)
      rw [abs_of_nonneg hposX]
      linarith
    have hB : |x 1 * (x 1 - 1)| ≤ 1 := by
      rw [abs_mul]
      have hX : |x 1| ≤ 1 := (abs_of_nonneg h₂).trans_le h₃
      have hY : |x 1 - 1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      simpa only [one_mul] using mul_le_mul hX hY (abs_nonneg _) zero_le_one
    unfold outflowPolynomialWind
    exact (norm_planeVector_le _ _).trans (by
      exact (add_le_add hA hB).trans_eq (by norm_num))
  · refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun d ↦ ?_
    rw [outflowPolynomialWind_fderiv]
    have hd₀ : |d 0| ≤ ‖d‖ := PiLp.norm_apply_le d 0
    have hd₁ : |d 1| ≤ ‖d‖ := PiLp.norm_apply_le d 1
    have hA : |(1 - 2 * x 1) * d 0| ≤ ‖d‖ := by
      rw [abs_mul]
      exact (mul_le_mul a hd₀ (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    have hB : |2 * (1 - x 0) * d 1| ≤ 2 * ‖d‖ := by
      rw [abs_mul]
      exact mul_le_mul b hd₁ (abs_nonneg _) (by norm_num)
    have hC : |(2 * x 1 - 1) * d 1| ≤ ‖d‖ := by
      rw [abs_mul]
      exact (mul_le_mul c hd₁ (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    exact (norm_planeVector_le _ _).trans
      ((add_le_add ((abs_add_le _ _).trans (add_le_add hA hB)) hC).trans_eq (by ring))

/-- The actual outlet profile and its two derivatives are bounded by $5/2$ on the wall. -/
theorem outflowPolynomialRobinProfile_deriv_bounds {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1)
    (k : ℕ) (hk : k ≤ 2) : ‖iteratedDeriv k outflowPolynomialRobinProfile y‖ ≤ 5 / 2 := by
  have h₁ : deriv outflowPolynomialRobinProfile = fun _ ↦ 1 := by
    funext t
    exact ((hasDerivAt_id t).const_add (3 / 2 : ℝ)).deriv
  have hcases : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases hcases with rfl | rfl | rfl
  · have hpos : 0 ≤ outflowPolynomialRobinProfile y :=
      (by norm_num : (0 : ℝ) ≤ 3 / 2).trans (outflowPolynomialRobinProfile_bounds hy).1
    rw [iteratedDeriv_zero, Real.norm_eq_abs, abs_of_nonneg hpos]
    exact (outflowPolynomialRobinProfile_bounds hy).2
  · rw [iteratedDeriv_one, h₁]
    norm_num
  · change ‖iteratedDeriv (1 + 1) outflowPolynomialRobinProfile y‖ ≤ _
    rw [iteratedDeriv_succ, iteratedDeriv_one, h₁, deriv_const]
    norm_num

local notation "w" => closureWindLp B outflowPolynomialWind_smooth.continuous.continuousOn
local notation "A[" ε "]" => convectionDiffusionForm D ε w

/-- In this strictly outward-flowing benchmark the convection term carries no negative
contribution to the energy. -/
theorem outflowPolynomialWind_grad_coercive (ε : ℝ) (u : H₁) (hu : u ∈ K) :
    ε * gradNorm u ^ 2 ≤ A[ε] u u := by
  have hW : ContDiff ℝ 1 outflowPolynomialWind := outflowPolynomialWind_smooth.of_le (by norm_num)
  have hdiv : EuclideanSpace.div outflowPolynomialWind =ᵐ[vol] 0 :=
    Eventually.of_forall outflowPolynomialWind_div
  have hN : ∀ᵐ x ∂((B).σ.restrict (frontier (D : Set V) \ Γ)),
      0 ≤ ⟪outflowPolynomialWind x, (B).ν x⟫_ℝ := by
    rw [Measure.restrict_congr_set (rectangularOutflow_natural_ae_eq hL zero_lt_one)]
    filter_upwards [polynomialOutflow_normal_ae,
      ae_restrict_mem (CavityWall.right.measurableSet_face (1 / 2) 1)] with x hx hxN
    rw [hx]
    exact (by norm_num : (0 : ℝ) ≤ 3 / 2).trans
      (outflowPolynomialRobinProfile_bounds (Ioo_subset_Icc_self hxN.2)).1
  exact convectionDiffusion_coercive T (rectangularCavity_hasSmoothDensity hL zero_lt_one)
    hW.continuous.continuousOn (hW.contDiffOn.contDiffOnClosure (D).isOpen) hdiv
    (measurableSet_rectangularOutflowEssential _ _) hN ε u hu

private def verticalPoincareWind (x : V) : V := (x 1 - 1 / 2) • e 1

private theorem verticalPoincareWind_smooth : ContDiff ℝ 1 verticalPoincareWind :=
  ((py : V →L[ℝ] ℝ).contDiff.sub contDiff_const).smul contDiff_const

private theorem verticalPoincareWind_div (x : V) :
    EuclideanSpace.div verticalPoincareWind x = 1 := by
  have hy := ((py : V →L[ℝ] ℝ).hasFDerivAt (x := x)).sub_const (1 / 2 : ℝ)
  have h := hy.smul_const (e 1)
  change HasFDerivAt verticalPoincareWind _ x at h
  simp [EuclideanSpace.div, h.fderiv, Fin.sum_univ_two, EuclideanSpace.single]

private theorem verticalPoincareWind_flux_zero (u : H₁) (hu : u ∈ K) :
    (∫ x, ((T).traceL 2 ENNReal.ofNat_ne_top u) x *
      ((T).traceL 2 ENNReal.ofNat_ne_top u) x *
        ⟪verticalPoincareWind x, (B).ν x⟫_ℝ ∂(B).σ) = 0 := by
  have hz : poissonBoundaryTrace T Γ u = 0 := hu
  have hzero := (ae_restrict_iff' (measurableSet_rectangularOutflowEssential _ _)).mp
    ((poissonBoundaryTrace_ae_eq T Γ u).symm.trans (Lp.eq_zero_iff_ae_eq_zero.mp hz))
  apply integral_eq_zero_of_ae
  filter_upwards [hzero, (rectangularCavitySurface hL zero_lt_one).ae_openFaces] with x hx hface
  obtain ⟨wall, hw⟩ := hface
  cases wall with
  | bottom =>
    simp only [hx (Or.inl (Or.inr hw)), Pi.zero_apply, zero_mul]
  | top =>
    simp only [hx (Or.inr hw), Pi.zero_apply, zero_mul]
  | left =>
    have h : ⟪verticalPoincareWind x, (B).ν x⟫_ℝ = 0 := by
      change ⟪verticalPoincareWind x, rectangularCavityNormal (1 / 2) 1 x⟫_ℝ = _
      rw [rectangularCavityNormal_eq_wall hL zero_lt_one .left hw]
      simp [verticalPoincareWind, CavityWall.normal, planeVector, EuclideanSpace.inner_single_right]
    rw [h, mul_zero, Pi.zero_apply]
  | right =>
    have h : ⟪verticalPoincareWind x, (B).ν x⟫_ℝ = 0 := by
      change ⟪verticalPoincareWind x, rectangularCavityNormal (1 / 2) 1 x⟫_ℝ = _
      rw [rectangularCavityNormal_eq_wall hL zero_lt_one .right hw]
      simp [verticalPoincareWind, CavityWall.normal, planeVector, EuclideanSpace.inner_single_right]
    rw [h, mul_zero, Pi.zero_apply]

private theorem verticalPoincareWind_deriv_le (u : H₁) :
    ‖windDerivative D (closureWindLp B verticalPoincareWind_smooth.continuous.continuousOn) u‖
      ≤ (1 / 2) * gradNorm u := by
  let q (x : V) := x 1 - 1 / 2
  have hb : ∀ᵐ x ∂vol, ‖q x‖ ≤ 1 / 2 := by
    filter_upwards [ae_restrict_mem (D).isOpen.measurableSet] with x hx
    change x 0 ∈ Ioo (0 : ℝ) (1 / 2) ∧ x 1 ∈ Ioo (0 : ℝ) 1 at hx
    change |x 1 - 1 / 2| ≤ 1 / 2
    exact abs_le.mpr ⟨by linarith [hx.2.1], by linarith [hx.2.2]⟩
  have hq : MemLp q ⊤ vol := memLp_top_of_bound
    (((py : V →L[ℝ] ℝ).continuous.sub continuous_const).aestronglyMeasurable) (1 / 2) hb
  let Q := hq.toLp q
  let d := weakDeriv u (MultiIndexLE.single (1 : Fin 2))
  let P := (ContinuousLinearMap.mul ℝ ℝ).holder 2 Q d
  let Y := closureWindLp B verticalPoincareWind_smooth.continuous.continuousOn
  have hQ : ‖Q‖ ≤ 1 / 2 :=
    Lp.norm_top_le_of_ae_bound (by norm_num)
      (by
        filter_upwards [hb, hq.coeFn_toLp] with x h₁ h₂
        change Q x = q x at h₂
        rw [h₂]
        exact h₁)
  have hmul : ‖ContinuousLinearMap.mul ℝ ℝ‖ ≤ 1 :=
    LinearMap.mkContinuous₂_norm_le _ zero_le_one _
  have hEq : windDerivative D Y u = P := by
    apply Lp.ext
    filter_upwards [coeFn_windDerivative D Y u, (ContinuousLinearMap.mul ℝ ℝ).coeFn_holder
      (r := 2) Q d, hq.coeFn_toLp,
      coeFn_closureWindLp B verticalPoincareWind_smooth.continuous.continuousOn]
      with x hw hp hq' hy
    change windDerivative D Y u x = ⟪Y x, gradFn u x⟫_ℝ at hw
    change P x = (ContinuousLinearMap.mul ℝ ℝ) (Q x) (d x) at hp
    change Q x = q x at hq'
    change Y x = verticalPoincareWind x at hy
    rw [hw, hp, hy, hq']
    simp only [verticalPoincareWind, real_inner_smul_left, EuclideanSpace.inner_single_left,
      gradFn_apply, q, d, conj_trivial, one_mul]
    rfl
  rw [hEq]
  refine ((ContinuousLinearMap.mul ℝ ℝ).norm_holder_apply_apply_le Q d).trans ?_
  calc
    _ ≤ 1 * (1 / 2) * gradNorm u :=
      mul_le_mul (mul_le_mul hmul hQ (norm_nonneg _) zero_le_one)
        (norm_weakDeriv_single_le_gradNorm u 1) (norm_nonneg _) (by norm_num)
    _ = _ := by ring

/-- An explicit Poincaré bound on the physical half-square. Centering the vertical test wind at
mid-height gives $|u|_2 le |
abla u|_2$ on the homogeneous three-wall space. -/
theorem outflowPolynomial_halfSquare_poincare (u : H₁) (hu : u ∈ K) :
    ‖u‖ ^ 2 ≤ 2 * gradNorm u ^ 2 := by
  let Y := closureWindLp B verticalPoincareWind_smooth.continuous.continuousOn
  let f := V₂ u
  let g := windDerivative D Y u
  have h := convectionForm_green B T (rectangularCavity_hasSmoothDensity hL zero_lt_one)
    verticalPoincareWind_smooth.continuous.continuousOn
    (verticalPoincareWind_smooth.contDiffOn.contDiffOnClosure (D).isOpen) u u
  rw [verticalPoincareWind_flux_zero u hu] at h
  simp only [verticalPoincareWind_div, one_mul, convectionForm_apply_inner] at h
  have hf : (∫ x, fn u x * fn u x ∂vol) = ‖f‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, poissonL2_inner]
    rfl
  rw [hf] at h
  change ⟪g, f⟫_ℝ + ⟪g, f⟫_ℝ + ‖f‖ ^ 2 = 0 at h
  have hgn : ‖g‖ ≤ (1 / 2) * gradNorm u := verticalPoincareWind_deriv_le u
  have hcs : -⟪g, f⟫_ℝ ≤ ((1 / 2) * gradNorm u) * ‖f‖ :=
    (neg_le_abs _).trans ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right hgn (norm_nonneg _)))
  have hfact : ‖f‖ * ‖f‖ ≤ gradNorm u * ‖f‖ := by linarith only [h, hcs]
  have hP : ‖f‖ ≤ gradNorm u := by
    rcases eq_or_lt_of_le (norm_nonneg f) with hz | hp
    · rw [← hz]
      exact gradNorm_nonneg _
    · exact le_of_mul_le_mul_right hfact hp
  have hnorm : ‖u‖ ^ 2 = ‖f‖ ^ 2 + gradNorm u ^ 2 := by
    rw [norm_eq_gradNorm (p := (2 : ℝ≥0∞)) ENNReal.ofNat_ne_top u]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, ← Real.sqrt_eq_rpow]
    exact Real.sq_sqrt (by positivity)
  rw [hnorm]
  nlinarith only [pow_le_pow_left₀ (norm_nonneg f) hP 2]

/-- The coercivity margin for the full physical $H^1$ norm is $epsilon/2$. -/
theorem outflowPolynomialWind_coercive {ε : ℝ} (hε : 0 < ε)
    (u : H₁) (hu : u ∈ K) : (ε / 2) * ‖u‖ ^ 2 ≤ A[ε] u u := by
  calc
    _ ≤ (ε / 2) * (2 * gradNorm u ^ 2) :=
      mul_le_mul_of_nonneg_left (outflowPolynomial_halfSquare_poincare u hu) (by positivity)
    _ = ε * gradNorm u ^ 2 := by ring
    _ ≤ A[ε] u u := outflowPolynomialWind_grad_coercive ε u hu

/-- Exact positive Robin weight for the polynomial benchmark. It is one on the actual outlet,
and its normal derivative cancels the strictly positive, nonconstant normal wind. -/
theorem outflowPolynomialWind_robinWeight {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : V → ℝ) (a : ℝ), IsContDiffConstOffCompact 2 m ∧ 0 < a ∧ (∀ x, a ≤ m x) ∧
      ∀ᵐ x ∂σN, m x = 1 ∧
        ε * ⟪gradient m x, (B).ν x⟫_ℝ + outflowPolynomialRobinProfile (x 1) = 0 ∧
        ⟪outflowRobinConjugateFlux ε m outflowPolynomialWind x, (B).ν x⟫_ℝ = 0 := by
  obtain ⟨m, a, hm, ha, hpos, hnormal⟩ :=
    exists_outflowVariableRobinMultiplier hε outflowPolynomialRobinProfile
      outflowPolynomialProfile_smooth
  refine ⟨m, a, hm, ha, hpos, ?_⟩
  filter_upwards [hnormal, polynomialOutflow_normal_ae] with x hx hw
  refine ⟨hx.1, hx.2, ?_⟩
  rw [outflowRobinConjugateFlux, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    hx.1, hw, one_mul]
  exact hx.2

/-- The actual polynomial wind has quantitative primal and adjoint Hessian estimates,
for every positive diffusivity and every physical $L^2$ volume load. -/
theorem outflowPolynomialWind_hessian {ε : ℝ} (hε : 0 < ε) :
    GalerkinHessianRegularity (ContinuousLinearMap.toLinearMap₁₂ (A[ε])) K
      (outflowRobinPrimalHessianBound ε (ε / 2) 4)
      (outflowRobinAdjointProfileHessianBound ε (ε / 2) 4 4 (5 / 2)) := by
  have hW : ContDiff ℝ 1 outflowPolynomialWind := outflowPolynomialWind_smooth.of_le (by norm_num)
  exact convectionDiffusionOutflowHessianRegularity_quantitativeProfile
    hε (half_pos hε) hW outflowPolynomialRobinProfile outflowPolynomialProfile_smooth
    polynomialOutflow_normal_ae (fun u hu ↦ outflowPolynomialWind_coercive hε u hu)
    (by norm_num) (by norm_num) (by norm_num)
    (fun _ hx ↦ (outflowPolynomialWind_norm_bounds hx).1)
    (fun _ hx ↦ (outflowPolynomialWind_norm_bounds hx).2)
    (fun _ hy k hk ↦ outflowPolynomialRobinProfile_deriv_bounds hy k hk)

private theorem polynomialOutflow_energy_injective :
    Function.Injective (poissonH2ToH1 : H₂ → H₁) :=
  toLowerOrderL_injective (show 1 ≤ 2 by decide)

private theorem polynomialOutflow_multiplier_mem {m : V → ℝ} (hm : IsContDiffConstOffCompact 1 m)
    {u : H₁} (hu : u ∈ K) : mulConstOffCompactL hm u ∈ K := by
  change poissonBoundaryTrace T Γ (mulConstOffCompactL hm u) = 0
  rw [outflowMultiplier_trace T (rectangularCavity_hasSmoothDensity hL zero_lt_one) hm Γ u,
    show poissonBoundaryTrace T Γ u = 0 from hu, map_zero]

/-- The quantitative primal solution has the physical zero Neumann trace on the outlet. -/
theorem outflowPolynomialWind_primal_neumann {ε : ℝ} (hε : 0 < ε) (f : F) :
    ∃ u : H₂, poissonH2ToH1 u ∈ K ∧ rectangularOutletDerivative hL zero_lt_one u = 0 ∧
      (∀ v ∈ K, A[ε] (poissonH2ToH1 u) v = ⟪f, V₂ v⟫_ℝ) ∧
      Real.sqrt (poissonHessianSq u) ≤ outflowRobinPrimalHessianBound ε (ε / 2) 4 * ‖f‖ := by
  obtain ⟨u, hu, hweak, hbound⟩ := (outflowPolynomialWind_hessian hε).primal f
  let U := poissonH2ToH1 u
  let p := windDerivative D w
  let g := ε⁻¹ • (f - p U)
  have hw (v : H₁) (hv : v ∈ K) :
      Elliptic.dirichletForm D U v = ⟪g, V₂ v⟫_ℝ := by
    have h := hweak v hv
    change A[ε] U v = _ at h
    rw [convectionDiffusionForm_apply, convectionForm_apply_inner] at h
    change _ = ⟪ε⁻¹ • (f - p U), V₂ v⟫_ℝ
    rw [real_inner_smul_left, inner_sub_left, ← h]
    field_simp
    ring
  obtain ⟨z, hz, hzN, -⟩ := outflowHalfSquare_mixedPoisson_upgrade g U hu hw
  have he : z = u := polynomialOutflow_energy_injective hz
  exact ⟨u, hu, he ▸ hzN, hweak, hbound⟩

set_option maxHeartbeats 1200000 in
-- Match the weighted mixed Neumann lift with the quantitative adjoint by energy injectivity.
/-- Each physical adjoint volume load has a homogeneous mixed Neumann lift for the same
positive weight. The weighted field solves the exact adjoint variational equation and obeys
the pointwise a.e. Robin trace with coefficient $3/2+y$ on the outlet. -/
theorem outflowPolynomialWind_adjoint_lift {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : V → ℝ) (a : ℝ) (hm : IsContDiffConstOffCompact 2 m), 0 < a ∧ (∀ x, a ≤ m x) ∧
      (∀ᵐ x ∂σN, m x = 1 ∧
        ε * ⟪gradient m x, (B).ν x⟫_ℝ + outflowPolynomialRobinProfile (x 1) = 0) ∧
      ∀ f : F, ∃ z : H₂, poissonH2ToH1 z ∈ K ∧ rectangularOutletDerivative hL zero_lt_one z = 0 ∧
        let u := mulConstOffCompactL hm z
        poissonH2ToH1 u ∈ K ∧ (∀ v ∈ K, A[ε] v (poissonH2ToH1 u) = ⟪f, V₂ v⟫_ℝ) ∧
        (∀ᵐ x ∂σN, ε * rectangularOutletDerivative hL zero_lt_one u x +
          outflowPolynomialRobinProfile (x 1) *
            rectangularOutletTrace hL zero_lt_one (poissonH2ToH1 u) x = 0) ∧
        Real.sqrt (poissonHessianSq u) ≤
          outflowRobinAdjointProfileHessianBound ε (ε / 2) 4 4 (5 / 2) * ‖f‖ := by
  obtain ⟨m, a, hm, ha, hpos, hnormal⟩ := outflowPolynomialWind_robinWeight hε
  have hflux : ∀ᵐ x ∂σN, ⟪outflowRobinConjugateFlux ε m outflowPolynomialWind x, (B).ν x⟫_ℝ = 0 :=
    hnormal.mono fun _ hx ↦ hx.2.2
  refine ⟨m, a, hm, ha, hpos, hnormal.mono (fun _ hx ↦ ⟨hx.1, hx.2.1⟩), ?_⟩
  intro f
  obtain ⟨U, hU, heq, hB⟩ := (outflowPolynomialWind_hessian hε).adjoint f
  have hW : ContDiff ℝ 1 outflowPolynomialWind := outflowPolynomialWind_smooth.of_le (by norm_num)
  obtain ⟨z, hz, hzN, hUz, -⟩ :=
    outflowHalfSquare_variableRobin_H2_transfer hε ha hm hpos hW hflux f
      (poissonH2ToH1 U) hU heq
  have hZ : poissonH2ToH1 z ∈ K := by
    rw [hz]
    exact polynomialOutflow_multiplier_mem ((hm.inv ha hpos).of_le (by decide)) hU
  have hEq : mulConstOffCompactL hm z = U := polynomialOutflow_energy_injective hUz
  refine ⟨z, hZ, hzN, ?_⟩
  dsimp only
  refine ⟨hEq.symm ▸ hU, fun v hv ↦ ?_, ?_, hEq.symm ▸ hB⟩
  · rw [hEq]
    exact heq v hv
  · have hR := outflowHalfSquare_variableRobin_trace ε hm outflowPolynomialWind hflux z hzN
    filter_upwards [hR, polynomialOutflow_normal_ae] with x hx hw
    simpa only [hw] using hx

end

end ElmanSilvesterWathen.Chapter07
