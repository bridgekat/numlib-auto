/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter07.OutflowMixedPoissonRegularity

/-!
# The mixed Poisson problem for independently sized outflow rectangles

The horizontal and vertical frequencies have separate scales. The reference
sine series is reweighted before it is transferred to the physical volume.
-/

open Filter MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped ENNReal InnerProductSpace Laplacian

namespace ElmanSilvesterWathen.Chapter07

open Chapter01 Chapter11

noncomputable section

local notation "V" => FlowSpace 2
local notation "D" => rectangularCavity (1 / 2) 1
local notation "G" => rectangularCavity 1 1
local notation "H₂[" Ω "]" => SobolevEuclidean 2 2 2 Ω
local notation "vol[" Ω "]" => volume.restrict ((Ω : Opens V) : Set V)
local notation "b" => OrthonormalBasis.toBasis (EuclideanSpace.basisFun (Fin 2) ℝ)
local notation "ω" => poissonSquareFrequency
local notation "λ₀" => poissonSquareModeEigenvalue
local notation "F" => poissonSquareSineBasis

/-- Eigenvalues of the weighted negative coordinate Laplacians on the unit square. -/
def outflowTensorEigenvalue (a d : ℝ) (j : ℕ × ℕ) : ℝ :=
  a * ω j.1 ^ 2 + d * ω j.2 ^ 2

private theorem frequency_pos (j : ℕ) : 0 < ω j := by
  unfold poissonSquareFrequency
  positivity

private theorem eigenvalue_lower {a d : ℝ} (j : ℕ × ℕ) :
    min a d * λ₀ j ≤ outflowTensorEigenvalue a d j := by
  unfold poissonSquareModeEigenvalue outflowTensorEigenvalue
  rw [mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _))
    (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _))

private theorem eigenvalue_pos {a d : ℝ} (ha : 0 < a) (hd : 0 < d) (j : ℕ × ℕ) :
    0 < outflowTensorEigenvalue a d j := by
  have he : 0 < λ₀ j := add_pos (pow_pos (frequency_pos _) _) (pow_pos (frequency_pos _) _)
  exact (mul_pos (lt_min ha hd) he).trans_le (eigenvalue_lower j)

set_option maxHeartbeats 850000 in
-- Compare the weighted inverse coefficients in the existing square sine basis.
/-- The independently weighted sine inverse converges in the reference square's $H^2$ space. -/
theorem outflowTensorSineSeries_hasSum {a d : ℝ} (ha : 0 < a) (hd : 0 < d) (g : poissonL2 G) :
    ∃ u : H₂[G],
      HasSum (fun j ↦ ((F).repr g j / outflowTensorEigenvalue a d j) • poissonSquareSineH2 j) u ∧
      ‖u‖ ≤ Real.sqrt (Fintype.card (MultiIndexLE (Fin 2) 2)) * (min a d)⁻¹ * ‖g‖ := by
  let c := (F).repr g
  let k := min a d
  have hk : 0 < k := lt_min ha hd
  let e (j : ℕ × ℕ) := c j * (λ₀ j / outflowTensorEigenvalue a d j)
  let f := k⁻¹ • c
  have hb (j : ℕ × ℕ) : ‖e j‖ ≤ ‖f j‖ := by
    have hEig : 0 < λ₀ j := add_pos (pow_pos (frequency_pos _) _) (pow_pos (frequency_pos _) _)
    have hp := eigenvalue_pos ha hd j
    have hr : λ₀ j / outflowTensorEigenvalue a d j ≤ k⁻¹ := by
      rw [div_le_iff₀ hp, ← div_eq_inv_mul, le_div_iff₀ hk]
      simpa only [mul_comm] using (eigenvalue_lower (a := a) (d := d) j)
    change ‖c j * (λ₀ j / outflowTensorEigenvalue a d j)‖ ≤ ‖k⁻¹ * c j‖
    rw [norm_mul, norm_mul, Real.norm_of_nonneg (div_pos hEig hp).le,
      Real.norm_of_nonneg (inv_nonneg.mpr hk.le), mul_comm ‖c j‖]
    exact mul_le_mul_of_nonneg_right hr (norm_nonneg _)
  have hm : Memℓp e 2 := by
    apply memℓp_gen
    exact Summable.of_nonneg_of_le (fun j ↦ Real.rpow_nonneg (norm_nonneg _) _)
      (fun j ↦ Real.rpow_le_rpow (norm_nonneg _) (hb j) ENNReal.toReal_nonneg)
      ((lp.memℓp f).summable (by norm_num))
  let p : lp (fun _ : ℕ × ℕ ↦ ℝ) 2 := ⟨e, hm⟩
  let z := (F).repr.symm p
  have hz : (F).repr z = p := (F).repr.apply_symm_apply p
  obtain ⟨u, hu, hnorm⟩ := poissonSquareSineSeries_hasSum z
  refine ⟨u, ?_, ?_⟩
  · convert hu using 1
    funext j
    rw [hz]
    change _ • poissonSquareSineH2 j =
      ((F).repr g j * (λ₀ j / outflowTensorEigenvalue a d j) / λ₀ j) • poissonSquareSineH2 j
    congr 1
    have hn : λ₀ j ≠ 0 := (add_pos (pow_pos (frequency_pos _) _)
      (pow_pos (frequency_pos _) _) : 0 < λ₀ j).ne'
    field_simp
  · have hp : ‖p‖ ≤ ‖f‖ := lp.norm_mono (x := p) (y := f) (by norm_num) hb
    have hnormz : ‖z‖ ≤ k⁻¹ * ‖g‖ := by
      rw [← (F).repr.norm_map z, hz]
      refine hp.trans_eq ?_
      simp only [f, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hk.le), c,
        LinearIsometryEquiv.norm_map]
    exact hnorm.trans ((mul_le_mul_of_nonneg_left hnormz (Real.sqrt_nonneg _)).trans_eq
      (by ring))

private def diagCell {a d : ℝ} (ha : 0 < a) (hd : 0 < d) : PoissonRectangle :=
  ⟨0, 2 * a, 2 * d, by positivity, by positivity⟩

private abbrev diag {a d : ℝ} (ha : 0 < a) (hd : 0 < d) : V ≃L[ℝ] V :=
  (diagCell ha hd).linearPart

private theorem diag_coord {a d : ℝ} (ha : 0 < a) (hd : 0 < d) (x : V) (i : Fin 2) :
    diag ha hd x i = (![a, d] : Fin 2 → ℝ) i * x i := by
  rw [PoissonRectangle.linearPart_apply]
  fin_cases i <;> simp [diagCell]

private theorem exists_affineH2 (M : V ≃L[ℝ] V) (Ω : Opens V) :
    ∃ A : H₂[Ω] →L[ℝ] H₂[affinePreimage M 0 Ω],
      ∀ u, fn (A u) =ᵐ[vol[affinePreimage M 0 Ω]] fun x ↦ fn u (M x) := by
  let h := isDiffeoOnWithBoundedJacobian_affine M 0 Ω
  let A₁ := SobolevEuclidean.compDiffeoL (p := 2) (Ω' := affinePreimage M 0 Ω) h
  have hf (u : H₂[Ω]) :
      fn (A₁ (toLowerOrderL ℝ b 2 Ω volume (by decide : 1 ≤ 2) u))
        =ᵐ[vol[affinePreimage M 0 Ω]] fun x ↦ fn u (M x + 0) :=
    fn_compDiffeoL h _
  obtain ⟨A, hA⟩ := exists_continuousLinearMap_of_order (by decide : 1 ≤ 2) A₁
    (fun u ↦ ((memSobolev_comp_affine M 0
      (memSobolevMultiIndex u).memSobolev).memSobolevMultiIndex).congr_ae (hf u).symm)
  exact ⟨A, fun u ↦ (hA u).trans ((hf u).mono fun x hx ↦ by simpa only [add_zero] using hx)⟩

private abbrev phys {L H : ℝ} (hL : 0 < L) (hH : 0 < H) : V ≃L[ℝ] V :=
  diag (inv_pos.mpr (mul_pos two_pos hL)) (inv_pos.mpr hH)

private theorem phys_preimage {L H : ℝ} (hL : 0 < L) (hH : 0 < H) :
    affinePreimage (phys hL hH) 0 D = rectangularCavity L H := by
  ext x
  change (phys hL hH x + 0) ∈ D ↔ x ∈ rectangularCavity L H
  rw [add_zero]
  change ((phys hL hH x) 0 ∈ Ioo (0 : ℝ) (1 / 2) ∧
      (phys hL hH x) 1 ∈ Ioo (0 : ℝ) 1) ↔
    x 0 ∈ Ioo (0 : ℝ) L ∧ x 1 ∈ Ioo (0 : ℝ) H
  simp only [diag_coord, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    mem_Ioo, inv_mul_eq_div, lt_div_iff₀ (mul_pos two_pos hL), div_lt_iff₀ (mul_pos two_pos hL),
    lt_div_iff₀ hH, div_lt_iff₀ hH, zero_mul, one_mul]
  constructor <;> rintro ⟨⟨h₁, h₂⟩, h₃, h₄⟩ <;>
    exact ⟨⟨h₁, by linarith⟩, h₃, h₄⟩

private theorem exists_physicalH2 {L H : ℝ} (hL : 0 < L) (hH : 0 < H) :
    ∃ A : H₂[D] →L[ℝ] H₂[rectangularCavity L H],
      ∀ u, fn (A u) =ᵐ[vol[rectangularCavity L H]] fun x ↦ fn u (phys hL hH x) := by
  have h := exists_affineH2 (phys hL hH) D
  rw [phys_preimage hL hH] at h
  exact h

private theorem physical_ae {L H : ℝ} (hL : 0 < L) (hH : 0 < H) {Q : V → Prop}
    (h : ∀ᵐ x ∂vol[D], Q x) : ∀ᵐ x ∂vol[rectangularCavity L H], Q (phys hL hH x) := by
  have h' := (isDiffeoOnWithBoundedJacobian_affine (phys hL hH) 0 D).ae_comp_restrict
    (Ω' := affinePreimage (phys hL hH) 0 D) h
  rw [phys_preimage hL hH] at h'
  simpa only [add_zero] using h'


private theorem affine_ae (M : V ≃L[ℝ] V) {Ω : Opens V} {Q : V → Prop}
    (h : ∀ᵐ x ∂vol[Ω], Q x) :
    ∀ᵐ x ∂vol[affinePreimage M 0 Ω], Q (M x) := by
  have h' := (isDiffeoOnWithBoundedJacobian_affine M 0 Ω).ae_comp_restrict
    (Ω' := affinePreimage M 0 Ω) h
  filter_upwards [h'] with x hx
  simpa only [add_zero] using hx

private def volumePull (M : V ≃L[ℝ] V) {Ω : Opens V} (f : poissonL2 Ω) :
    poissonL2 (affinePreimage M 0 Ω) :=
  (memLp_comp_affine M 0 Ω.isOpen.measurableSet (Lp.memLp f)).toLp (fun x ↦ f (M x + 0))

private theorem volumePull_ae (M : V ≃L[ℝ] V) {Ω : Opens V} (f : poissonL2 Ω) :
    (volumePull M f : V → ℝ) =ᵐ[vol[affinePreimage M 0 Ω]] fun x ↦ f (M x) := by
  have h : (volumePull M f : V → ℝ) =ᵐ[vol[affinePreimage M 0 Ω]]
      fun x ↦ f (M x + 0) := MemLp.coeFn_toLp _
  filter_upwards [h] with x hx
  simpa only [add_zero] using hx

private abbrev jac (M : V ≃L[ℝ] V) : ℝ :=
  Real.sqrt |(LinearMap.det (M : V →ₗ[ℝ] V))⁻¹|

private theorem norm_affine_rep (M : V ≃L[ℝ] V) {Ω : Opens V}
    {f : poissonL2 Ω} {g : poissonL2 (affinePreimage M 0 Ω)} {c : ℝ} (hc : 0 ≤ c)
    (hg : (g : V → ℝ) =ᵐ[vol[affinePreimage M 0 Ω]] fun x ↦ c * f (M x)) :
    ‖g‖ = c * jac M * ‖f‖ := by
  have h : ‖g‖ ^ 2 = (c * jac M * ‖f‖) ^ 2 := calc
    _ = ⟪g, g⟫_ℝ := (real_inner_self_eq_norm_sq _).symm
    _ = c ^ 2 * ∫ x in (affinePreimage M 0 Ω : Set V), f (M x + 0) * f (M x + 0) := by
      rw [L2.inner_eq_integral_mul, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [hg] with x hx
      rw [hx, add_zero]
      ring
    _ = _ := by
      have hi := setIntegral_comp_affine (μ := (volume : Measure V)) M 0
        (fun x ↦ f x * f x) (Ω : Set V)
      rw [ENNReal.toReal_ofReal (abs_nonneg _), smul_eq_mul] at hi
      change c ^ 2 * (∫ x in (fun x ↦ M x + 0) ⁻¹' (Ω : Set V), f (M x + 0) * f (M x + 0)) = _
      rw [hi, ← L2.inner_eq_integral_mul, real_inner_self_eq_norm_sq]
      unfold jac
      rw [mul_pow, mul_pow, Real.sq_sqrt (abs_nonneg _)]
      ring
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp h

private def volumePullLinear (M : V ≃L[ℝ] V) (Ω : Opens V) :
    poissonL2 Ω →ₗ[ℝ] poissonL2 (affinePreimage M 0 Ω) where
  toFun := volumePull M
  map_add' f g := Lp.ext (by
    filter_upwards [volumePull_ae M (f + g), volumePull_ae M f, volumePull_ae M g,
      Lp.coeFn_add (volumePull M f) (volumePull M g), affine_ae M (Lp.coeFn_add f g)]
      with x hfg hf hg hadd h
    change volumePull M (f + g) x = (volumePull M f + volumePull M g) x
    simp only [hfg, h, hadd, Pi.add_apply, hf, hg])
  map_smul' a f := Lp.ext (by
    filter_upwards [volumePull_ae M (a • f), volumePull_ae M f,
      Lp.coeFn_smul a (volumePull M f), affine_ae M (Lp.coeFn_smul a f)]
      with x haf hf hsmul h
    change volumePull M (a • f) x = (a • volumePull M f) x
    simp only [haf, h, hsmul, Pi.smul_apply, hf])

private def volumePullL (M : V ≃L[ℝ] V) (Ω : Opens V) :
    poissonL2 Ω →L[ℝ] poissonL2 (affinePreimage M 0 Ω) :=
  (volumePullLinear M Ω).mkContinuous (jac M) fun f ↦ by
    change ‖volumePull M f‖ ≤ _
    have h := norm_affine_rep M (f := f) zero_le_one ((volumePull_ae M f).mono
      fun x hx ↦ by
        change volumePull M f x = 1 * f (M x)
        rwa [one_mul])
    rw [one_mul] at h
    exact h.le

private def sine (p x : ℝ) : ℝ := Real.sqrt 2 * Real.sin (p * x)
private def cosine (p x : ℝ) : ℝ := Real.sqrt 2 * Real.cos (p * x)

private theorem sine_deriv (p x : ℝ) : HasDerivAt (sine p) (p * cosine p x) x := by
  convert (((hasDerivAt_id x).const_mul p).sin.const_mul (Real.sqrt 2)) using 1
  · rfl
  · simp only [cosine, id_eq, mul_one]
    ring

private theorem cosine_deriv (p x : ℝ) : HasDerivAt (cosine p) (-p * sine p x) x := by
  convert (((hasDerivAt_id x).const_mul p).cos.const_mul (Real.sqrt 2)) using 1
  · rfl
  · simp only [sine, id_eq, mul_one]
    ring

private def mode (p q : ℝ) (x : V) : ℝ := sine p (x 0) * sine q (x 1)

private theorem smooth_mode (p q : ℝ) : ContDiff ℝ 2 (mode p q) := by
  have h (r : ℝ) (i : Fin 2) : ContDiff ℝ 2 (fun x : V ↦ sine r (x i)) :=
    contDiff_const.mul (Real.contDiff_sin.comp
      (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff))
  exact (h p 0).mul (h q 1)

private theorem mode_partials (p q : ℝ) (x : V) :
    fderiv ℝ (mode p q) x (EuclideanSpace.single 0 1) =
      (p * cosine p (x 0)) * sine q (x 1) ∧
    fderiv ℝ (mode p q) x (EuclideanSpace.single 1 1) =
      sine p (x 0) * (q * cosine q (x 1)) :=
  square_product_coordinate_partials (sine_deriv p (x 0)) (sine_deriv q (x 1))

private theorem mode_laplacian (p q : ℝ) (x : V) : -(Δ (mode p q) x) =
    (p ^ 2 + q ^ 2) * mode p q x := by
  rw [Elliptic.laplacian_eq_sum_fderiv_fderiv (⊤ : Opens V)
    ((smooth_mode p q).contDiffOn) (by simp : x ∈ (⊤ : Opens V)), Fin.sum_univ_two]
  have h₀ := (square_product_coordinate_partials ((cosine_deriv p (x 0)).const_mul p)
    (sine_deriv q (x 1))).1
  have h₁ := (square_product_coordinate_partials (sine_deriv p (x 0))
    ((cosine_deriv q (x 1)).const_mul q)).2
  rw [show _ = _ from funext fun y ↦ (mode_partials p q y).1,
    show _ = _ from funext fun y ↦ (mode_partials p q y).2, h₀, h₁]
  unfold mode
  ring

section Physical

variable {L H : ℝ} (hL : 0 < L) (hH : 0 < H)

local notation "Ω" => rectangularCavity L H
local notation "T" => rectangularCavity_traceFamily hL hH
local notation "B" => rectangularCavityBoundaryData hL hH
local notation "N" => CavityWall.right.face L H
local notation "Γ" => rectangularOutflowEssential L H
local notation "r" => (2 * L)⁻¹
local notation "t" => H⁻¹

private def physicalMode (j : ℕ × ℕ) : V → ℝ := mode (r * ω j.1) (t * ω j.2)

private theorem physicalMode_eq (j : ℕ × ℕ) (x : V) :
    physicalMode (L := L) (H := H) j x = poissonSquareMode false false j (phys hL hH x) := by
  simp [physicalMode, mode, sine, poissonSquareMode, poissonSquareAxisMode, sinUnitFun,
    diag_coord, poissonSquareFrequency, mul_assoc, mul_left_comm]

private theorem physicalMode_sine {u : H₂[Ω]} (j : ℕ × ℕ)
    (hu : fn u =ᵐ[vol[Ω]] physicalMode (L := L) (H := H) j) :
    poissonBoundaryTrace T Γ (poissonH2ToH1 u) = 0 := by
  let g := physicalMode (L := L) (H := H) j
  have hcont : Continuous g := (smooth_mode _ _).continuous
  apply Lp.eq_zero_iff_ae_eq_zero.2
  refine (poissonBoundaryTrace_ae_eq T Γ _).trans ?_
  have ht : ((T).traceL 2 ENNReal.ofNat_ne_top (poissonH2ToH1 u) : V → ℝ)
      =ᵐ[(B).σ.restrict Γ] g := ae_mono Measure.restrict_le_self
    ((T).traceL_ae_eq 2 ENNReal.ofNat_ne_top (poissonH2ToH1 u) g hu hcont.continuousOn)
  refine ht.trans ?_
  filter_upwards [ae_restrict_mem (measurableSet_rectangularOutflowEssential L H)] with x hx
  change physicalMode (L := L) (H := H) j x = 0
  rcases hx with (hx | hx) | hx
  · have he : x 0 = 0 := hx.1
    simp [physicalMode, mode, sine, he]
  · have he : x 1 = 0 := hx.1
    simp [physicalMode, mode, sine, he]
  · have he : x 1 = H := hx.1
    have hsin : Real.sin (ω j.2) = 0 := by
      rw [poissonSquareFrequency, show ((j.2 : ℝ) + 1) = ((j.2 + 1 : ℕ) : ℝ) by push_cast; ring,
        Real.sin_nat_mul_pi]
    have hs : t * ω j.2 * H = ω j.2 := by field_simp
    simp [physicalMode, mode, sine, he, hs, hsin]

private theorem physicalMode_normal {u : H₂[Ω]} (j : ℕ × ℕ) (heven : Even j.1)
    (hu : fn u =ᵐ[vol[Ω]] physicalMode (L := L) (H := H) j) :
    rectangularOutletDerivative hL hH u = 0 := by
  let g := physicalMode (L := L) (H := H) j
  let Dg (x : V) := fderiv ℝ g x (EuclideanSpace.single 0 1)
  have hg : ContDiff ℝ 1 g := (smooth_mode _ _).of_le (by norm_num)
  let Du := partialDerivL ℝ b 2 Ω volume 0 u
  have hDu : fn Du =ᵐ[vol[Ω]] Dg := by
    have h := Elliptic.weakDeriv_single_ae_eq_fderiv_of_contDiffOn Ω hg.contDiffOn
      (U := poissonH2ToH1 u) hu 0
    change fn (partialDerivL ℝ b 2 Ω volume 0 u) =ᵐ[vol[Ω]] Dg
    rw [partialDerivL_apply, fn_partialDeriv]
    exact h
  have hdc : Continuous Dg := (hg.continuous_fderiv (by norm_num)).clm_apply continuous_const
  apply Lp.eq_zero_iff_ae_eq_zero.2
  refine (poissonBoundaryTrace_ae_eq T N Du).trans ?_
  have ht : ((T).traceL 2 ENNReal.ofNat_ne_top Du : V → ℝ) =ᵐ[(B).σ.restrict N] Dg :=
    ae_mono Measure.restrict_le_self
      ((T).traceL_ae_eq 2 ENNReal.ofNat_ne_top Du Dg hDu hdc.continuousOn)
  refine ht.trans ?_
  filter_upwards [ae_restrict_mem (CavityWall.right.measurableSet_face L H)] with x hx
  change Dg x = 0
  have he : x 0 = L := hx.1
  have hs : r * ω j.1 * L = ω j.1 * (1 / 2) := by field_simp
  have hz : Real.cos (ω j.1 * (1 / 2)) = 0 := by
    obtain ⟨k, hk⟩ := heven
    rw [poissonSquareFrequency, hk]
    push_cast
    rw [show ((k + k : ℝ) + 1) * Real.pi * (1 / 2) =
      (k : ℝ) * Real.pi + Real.pi / 2 by ring,
      Real.cos_add_pi_div_two, Real.sin_nat_mul_pi, neg_zero]
  rw [show Dg x = _ from (mode_partials (r * ω j.1) (t * ω j.2) x).1]
  simp only [cosine, he, hs, hz, mul_zero, zero_mul]

private theorem exists_physicalVolume :
    ∃ A : poissonL2 D →L[ℝ] poissonL2 Ω,
      ∀ u, (A u : V → ℝ) =ᵐ[vol[Ω]] fun x ↦ u (phys hL hH x) := by
  let M := phys hL hH
  have h : ∃ A : poissonL2 D →L[ℝ] poissonL2 (affinePreimage M 0 D),
      ∀ u, (A u : V → ℝ) =ᵐ[vol[affinePreimage M 0 D]] fun x ↦ u (M x) :=
    ⟨volumePullL M D, volumePull_ae M⟩
  rwa [phys_preimage hL hH] at h

private theorem exists_referenceLoad (f : poissonL2 Ω) :
    ∃ g : poissonL2 D, (g : V → ℝ) =ᵐ[vol[D]] (fun y ↦ f ((phys hL hH).symm y)) ∧
      ‖g‖ = jac (phys hL hH).symm * ‖f‖ := by
  let M := phys hL hH
  have hp : affinePreimage M.symm 0 Ω = D := by
    have h := affinePreimage_symm M 0 D
    rwa [map_zero, neg_zero, phys_preimage hL hH] at h
  have h : ∃ g : poissonL2 (affinePreimage M.symm 0 Ω),
      (g : V → ℝ) =ᵐ[vol[affinePreimage M.symm 0 Ω]] (fun y ↦ f (M.symm y)) ∧
      ‖g‖ = jac M.symm * ‖f‖ := by
    refine ⟨volumePull M.symm f, volumePull_ae M.symm f, ?_⟩
    simpa only [one_mul] using norm_affine_rep M.symm (f := f) zero_le_one
      ((volumePull_ae M.symm f).mono fun x hx ↦ by
        change volumePull M.symm f x = 1 * f (M.symm x)
        rwa [one_mul])
  rwa [hp] at h

private abbrev cut : H₂[G] →L[ℝ] H₂[D] := restrictL ℝ b 2 2 volume outflowHalfSquare_le

private theorem cut_rep (j : ℕ × ℕ) :
    fn (cut (poissonSquareSineH2 j)) =ᵐ[vol[D]] poissonSquareMode false false j :=
  (fn_restrictL outflowHalfSquare_le _).trans
    (ae_mono (Measure.restrict_mono outflowHalfSquare_le le_rfl) (poissonSquareSineH2_ae_eq j))

private theorem physical_mode_rep (A : H₂[D] →L[ℝ] H₂[Ω])
    (hA : ∀ u, fn (A u) =ᵐ[vol[Ω]] fun x ↦ fn u (phys hL hH x)) (j : ℕ × ℕ) :
    fn (A (cut (poissonSquareSineH2 j))) =ᵐ[vol[Ω]] physicalMode (L := L) (H := H) j := by
  refine (hA _).trans ?_
  filter_upwards [physical_ae hL hH (cut_rep j)] with x hx
  exact hx.trans (physicalMode_eq hL hH j x).symm

private theorem physical_mode_eigen (A : H₂[D] →L[ℝ] H₂[Ω])
    (hA : ∀ u, fn (A u) =ᵐ[vol[Ω]] fun x ↦ fn u (phys hL hH x))
    (Vmap : poissonL2 D →L[ℝ] poissonL2 Ω)
    (hV : ∀ u, (Vmap u : V → ℝ) =ᵐ[vol[Ω]] fun x ↦ u (phys hL hH x)) (j : ℕ × ℕ) :
    -sobolevLaplacianL Ω (A (cut (poissonSquareSineH2 j))) =
      outflowTensorEigenvalue (r ^ 2) (t ^ 2) j •
        Vmap (outflowHalfSquareVolumeRestriction ((F) j)) := by
  let g := physicalMode (L := L) (H := H) j
  let u := A (cut (poissonSquareSineH2 j))
  let Λ := outflowTensorEigenvalue (r ^ 2) (t ^ 2) j
  let v := Vmap (outflowHalfSquareVolumeRestriction ((F) j))
  have ht : ((F) j : V → ℝ) =ᵐ[vol[G]] poissonSquareMode false false j := by
    rw [poissonSquareSineBasis_apply]
    exact poissonSquareModeLp_ae_eq false false j
  have hr : (outflowHalfSquareVolumeRestriction ((F) j) : V → ℝ)
      =ᵐ[vol[D]] poissonSquareMode false false j :=
    (Lp.coeFn_monoMeasureL _ _).trans (ae_mono
      (Measure.restrict_mono outflowHalfSquare_le le_rfl) ht)
  apply Lp.ext
  change (-sobolevLaplacianL Ω u : poissonL2 Ω) =ᵐ[vol[Ω]] (Λ • v : poissonL2 Ω)
  filter_upwards [Lp.coeFn_neg (sobolevLaplacianL Ω u), Lp.coeFn_smul Λ v,
    poissonLaplacian_ae_eq (smooth_mode _ _).contDiffOn (physical_mode_rep hL hH A hA j),
    hV (outflowHalfSquareVolumeRestriction ((F) j)), physical_ae hL hH hr] with x hn hs hΔ hv hx
  rw [hn, hs, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, hΔ]
  change -(Δ g x) = Λ * v x
  rw [show v x = g x from (hv.trans hx).trans (physicalMode_eq hL hH j x).symm]
  change -(Δ (mode (r * ω j.1) (t * ω j.2)) x) = _
  rw [mode_laplacian]
  congr 1
  dsimp [Λ, outflowTensorEigenvalue]
  ring

set_option maxHeartbeats 1100000 in
-- Each direction in a naming tuple is a coordinate eigenvector of the diagonal chart.
private theorem physical_derivative_norm (A : H₂[D] →L[ℝ] H₂[Ω])
    (hA : ∀ u, fn (A u) =ᵐ[vol[Ω]] fun x ↦ fn u (phys hL hH x))
    (u : H₂[D]) (α : MultiIndexEq (Fin 2) 2) :
    ‖topDeriv (A u) α‖ ≤ (max r t) ^ 2 * jac (phys hL hH) * ‖topDeriv u α‖ := by
  let M := phys hL hH
  let z := multiIndexTuple (b : Fin 2 → V) α.1.1
  let c (v : V) := r * v 0 + t * v 1
  have hb (j : Fin (∑ i, α.1.1 i)) : ∃ i : Fin 2, b i = z j := by
    have hm : z j ∈ multiIndexDirections (b : Fin 2 → V) α.1.1 := by
      rw [multiIndexDirections_eq_ofFn]
      exact List.mem_ofFn.mpr ⟨j, rfl⟩
    rw [multiIndexDirections, List.mem_flatMap] at hm
    obtain ⟨i, -, hi⟩ := hm
    exact ⟨i, (List.eq_of_mem_replicate hi).symm⟩
  have hC (j : Fin (∑ i, α.1.1 i)) : M (z j) = c (z j) • z j ∧
      0 ≤ c (z j) ∧ c (z j) ≤ max r t := by
    obtain ⟨i, hi⟩ := hb j
    rw [← hi, EuclideanSpace.basisFun_toBasis_apply]
    fin_cases i
    · have he : c (EuclideanSpace.single 0 1) = r := by
        simp [c, EuclideanSpace.single]
      refine ⟨?_, he ▸ (by positivity : 0 ≤ r), he ▸ le_max_left r t⟩
      ext l
      fin_cases l <;> simp [M, diag_coord, he, EuclideanSpace.single, PiLp.smul_apply, smul_eq_mul]
    · have he : c (EuclideanSpace.single 1 1) = t := by
        simp [c, EuclideanSpace.single]
      refine ⟨?_, he ▸ (by positivity : 0 ≤ t), he ▸ le_max_right r t⟩
      ext l
      fin_cases l <;> simp [M, diag_coord, he, EuclideanSpace.single, PiLp.smul_apply, smul_eq_mul]
  let k := ∏ j, c (z j)
  have hk : 0 ≤ k := Finset.prod_nonneg fun j _ ↦ (hC j).2.1
  have hk' : k ≤ (max r t) ^ 2 := calc
    k ≤ ∏ _ : Fin (∑ i, α.1.1 i), max r t :=
      Finset.prod_le_prod₀ (fun j _ ↦ (hC j).2.1) fun j _ ↦ (hC j).2.2
    _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, α.2]
  obtain ⟨W, hW, -⟩ := (memSobolevMultiIndex u).memSobolev.2 _ (by exact_mod_cast α.1.2)
  have hline := (hasWeakIteratedLineDerivOn u α.1).ae_eq (hW.lineDeriv z)
  have hv := hA u
  have hP := phys_preimage hL hH
  generalize hΩ : rectangularCavity L H = P at A hA hv ⊢
  rw [hΩ] at hP
  subst P
  have hv' := hv.mono (fun x hx ↦ by simpa only [add_zero] using hx :
    ∀ x, _ → fn (A u) x = fn u (M x + 0))
  have he := (ae_restrict_iff' (affinePreimage M 0 D).isOpen.measurableSet).2
    (((hasWeakIteratedLineDerivOn (A u) α.1).congr_ae hv' (EventuallyEq.refl _ _)).ae_eq
      ((hW.comp_affineEquiv M 0).lineDeriv z))
  have hu := affine_ae M ((ae_restrict_iff' (D).isOpen.measurableSet).2 hline)
  have heq : (topDeriv (A u) α : V → ℝ) =ᵐ[vol[affinePreimage M 0 D]]
      fun x ↦ k * topDeriv u α (M x) := by
    filter_upwards [he, hu] with x hx hux
    change topDeriv (A u) α x = W (M x + 0) (fun j ↦ M (z j)) at hx
    change topDeriv u α (M x) = W (M x) z at hux
    rw [hx, add_zero, hux, show (fun j ↦ M (z j)) = fun j ↦ c (z j) • z j from
      funext fun j ↦ (hC j).1]
    exact (W (M x)).map_smul_univ (fun j ↦ c (z j)) z
  rw [norm_affine_rep M hk heq]
  gcongr

private theorem physical_Hessian_bound (A : H₂[D] →L[ℝ] H₂[Ω])
    (hA : ∀ u, fn (A u) =ᵐ[vol[Ω]] fun x ↦ fn u (phys hL hH x)) (u : H₂[D]) :
    Real.sqrt (poissonHessianSq (A u)) ≤ (max r t) ^ 2 * jac (phys hL hH) * ‖u‖ := by
  let k := (max r t) ^ 2 * jac (phys hL hH)
  have hk : 0 ≤ k := by dsimp [k]; positivity
  have htop (v : H₂[Ω]) : Real.sqrt (poissonHessianSq v) = ‖topDeriv v‖ := by
    rw [poissonHessianSq, ← PiLp.norm_sq_eq_of_L2, Real.sqrt_sq (norm_nonneg _)]
  rw [htop]
  have hb : ‖topDeriv (A u)‖ ^ 2 ≤ (k * ‖u‖) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, mul_pow]
    calc
      _ ≤ ∑ α : MultiIndexEq (Fin 2) 2, (k * ‖topDeriv u α‖) ^ 2 :=
        Finset.sum_le_sum fun α _ ↦ pow_le_pow_left₀ (norm_nonneg _)
          (physical_derivative_norm hL hH A hA u α) 2
      _ = k ^ 2 * ‖topDeriv u‖ ^ 2 := by
        simp only [mul_pow, ← Finset.mul_sum, PiLp.norm_sq_eq_of_L2]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (topSeminorm_le_norm u) 2) (sq_nonneg _)
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hk (norm_nonneg _))).mp hb


/-- A dimensionless aspect-ratio bound for the physical mixed Poisson Hessian. -/
def outflowRectanglePoissonHessianBound (L H : ℝ) : ℝ :=
  2 * Real.sqrt (Fintype.card (MultiIndexLE (Fin 2) 2)) *
    (max (2 * L)⁻¹ H⁻¹) ^ 2 / min ((2 * L)⁻¹ ^ 2) (H⁻¹ ^ 2)

private theorem jac_cancel (M : V ≃L[ℝ] V) : jac M * jac M.symm = 1 := by
  have hd : LinearMap.det (M : V →ₗ[ℝ] V) ≠ 0 :=
    (LinearEquiv.isUnit_det' M.toLinearEquiv).ne_zero
  unfold jac
  rw [ContinuousLinearEquiv.det_symm_eq_inv, inv_inv, ← Real.sqrt_mul (abs_nonneg _),
    ← abs_mul, inv_mul_cancel₀ hd, abs_one, Real.sqrt_one]

set_option maxHeartbeats 1000000 in
-- Pass the two physical traces and the Laplacian through the same mode expansion.
/-- Mixed Poisson regularity on any positive coordinate rectangle with a right outlet.
Both boundary conditions use the physical arclength trace. -/
theorem outflowRectangle_poissonH2 (f : poissonL2 Ω) :
    ∃ u : H₂[Ω], poissonH2ToH1 u ∈ rectangularOutflowSpace hL hH ∧
      rectangularOutletDerivative hL hH u = 0 ∧ -sobolevLaplacianL Ω u = f ∧
      Real.sqrt (poissonHessianSq u) ≤ outflowRectanglePoissonHessianBound L H * ‖f‖ := by
  obtain ⟨A, hA⟩ := exists_physicalH2 hL hH
  obtain ⟨Vmap, hV⟩ := exists_physicalVolume hL hH
  obtain ⟨g, hg, hgn⟩ := exists_referenceLoad hL hH f
  have hVg : Vmap g = f := by
    apply Lp.ext
    filter_upwards [hV g, physical_ae hL hH hg] with x hx h
    exact hx.trans (h.trans (congrArg f ((phys hL hH).symm_apply_apply x)))
  obtain ⟨e, he, hen, hodd⟩ := outflowHalfSquare_even_volume_extension g
  have hr : 0 < r ^ 2 := by positivity
  have ht : 0 < t ^ 2 := by positivity
  let Λ := outflowTensorEigenvalue (r ^ 2) (t ^ 2)
  obtain ⟨U, hU, hUn⟩ := outflowTensorSineSeries_hasSum hr ht e
  let m := A.comp cut
  let u := m U
  let tr := (poissonBoundaryTrace T Γ).comp
    (toLowerOrderL ℝ b 2 Ω volume (by decide : 1 ≤ 2))
  have hz : tr u = 0 := by
    apply HasSum.unique ((hU.mapL m).mapL tr)
    have hm (j : ℕ × ℕ) :
        tr (m (((F).repr e j / Λ j) • poissonSquareSineH2 j)) = 0 := by
      rw [map_smul, map_smul]
      change _ • poissonBoundaryTrace T Γ (poissonH2ToH1 (A (cut (poissonSquareSineH2 j)))) = 0
      rw [physicalMode_sine hL hH j (physical_mode_rep hL hH A hA j), smul_zero]
    change HasSum (fun j ↦ tr (m (((F).repr e j / Λ j) • poissonSquareSineH2 j))) 0
    simp only [hm]
    exact hasSum_zero
  let n := rectangularOutletDerivative hL hH
  have hn : n u = 0 := by
    apply HasSum.unique ((hU.mapL m).mapL n)
    have hm (j : ℕ × ℕ) :
        n (m (((F).repr e j / Λ j) • poissonSquareSineH2 j)) = 0 := by
      rw [map_smul, map_smul]
      rcases Nat.even_or_odd j.1 with hj | hj
      · change _ • n (A (cut (poissonSquareSineH2 j))) = 0
        rw [physicalMode_normal hL hH j hj (physical_mode_rep hL hH A hA j), smul_zero]
      · rw [hodd j hj, zero_div, zero_smul]
    change HasSum (fun j ↦ n (m (((F).repr e j / Λ j) • poissonSquareSineH2 j))) 0
    simp only [hm]
    exact hasSum_zero
  refine ⟨u, hz, hn, ?_, ?_⟩
  · apply HasSum.unique ((hU.mapL m).mapL (-sobolevLaplacianL Ω))
    have hm (j : ℕ × ℕ) :
        (-sobolevLaplacianL Ω) (m (((F).repr e j / Λ j) • poissonSquareSineH2 j)) =
          Vmap (outflowHalfSquareVolumeRestriction ((F).repr e j • (F) j)) := by
      rw [map_smul, map_smul, map_smul, map_smul]
      change _ • -sobolevLaplacianL Ω (A (cut (poissonSquareSineH2 j))) = _
      rw [physical_mode_eigen hL hH A hA Vmap hV, smul_smul, div_mul_cancel₀ _]
      exact (eigenvalue_pos hr ht j).ne'
    change HasSum (fun j ↦
      (-sobolevLaplacianL Ω) (m (((F).repr e j / Λ j) • poissonSquareSineH2 j))) f
    simp only [hm]
    simpa only [he, hVg] using
      (((F).hasSum_repr e).mapL outflowHalfSquareVolumeRestriction).mapL Vmap
  · let J := jac (phys hL hH)
    let K := jac (phys hL hH).symm
    let C := Real.sqrt (Fintype.card (MultiIndexLE (Fin 2) 2)) * (min (r ^ 2) (t ^ 2))⁻¹
    have hC : 0 ≤ C := by dsimp [C]; positivity
    have hJ : J * K = 1 := jac_cancel (phys hL hH)
    have hcut : ‖cut U‖ ≤ C * (2 * (K * ‖f‖)) := by
      refine (norm_restrictL_apply_le _ _).trans (hUn.trans ?_)
      apply mul_le_mul_of_nonneg_left _ hC
      exact hen.trans_eq (by rw [hgn])
    calc
      _ ≤ (max r t) ^ 2 * J * ‖cut U‖ := physical_Hessian_bound hL hH A hA (cut U)
      _ ≤ (max r t) ^ 2 * J * (C * (2 * (K * ‖f‖))) :=
        mul_le_mul_of_nonneg_left hcut (by positivity)
      _ = (2 * C * (max r t) ^ 2) * (J * K) * ‖f‖ := by ring
      _ = _ := by
        rw [hJ, mul_one]
        unfold C outflowRectanglePoissonHessianBound
        rw [div_eq_mul_inv]
        ring

/-- A scalar weak convection–diffusion solution on any positive rectangle
has a physical homogeneous Neumann outlet and an explicit Hessian estimate
in terms of its volume convection residual. -/
theorem outflowRectangle_convectionH2_upgrade {ε : ℝ} (hε : 0 < ε)
    (w : Lp V ⊤ vol[Ω]) (f : poissonL2 Ω) (u : SobolevEuclidean 2 1 2 Ω)
    (hu : u ∈ rectangularOutflowSpace hL hH)
    (hweak : ∀ v ∈ rectangularOutflowSpace hL hH,
      Chapter06.convectionDiffusionForm Ω ε w u v = ⟪f, poissonVolumeValue v⟫_ℝ) :
    ∃ z : H₂[Ω], poissonH2ToH1 z = u ∧ rectangularOutletDerivative hL hH z = 0 ∧
      Real.sqrt (poissonHessianSq z) ≤ outflowRectanglePoissonHessianBound L H / ε *
        ‖f - Chapter06.windDerivative Ω w u‖ := by
  let g := ε⁻¹ • (f - Chapter06.windDerivative Ω w u)
  obtain ⟨z, hz, hzN, hzΔ, hb⟩ := outflowRectangle_poissonH2 hL hH g
  obtain ⟨P, -, hP⟩ := rectangularOutflow_poincare hL hH
  let e := poissonH2ToH1 z - u
  have he : e ∈ rectangularOutflowSpace hL hH := (rectangularOutflowSpace hL hH).sub_mem hz hu
  have hEq : Elliptic.dirichletForm Ω e e = 0 := by
    have hz' := rectangularOutflow_green hL hH z e he
    rw [hzΔ, hzN, inner_zero_left, add_zero] at hz'
    have h := hweak e he
    rw [Chapter06.convectionDiffusionForm_apply, Chapter06.convectionForm_apply_inner] at h
    have hu' : Elliptic.dirichletForm Ω u e = ⟪g, poissonVolumeValue e⟫_ℝ := by
      change _ = ⟪ε⁻¹ • (f - Chapter06.windDerivative Ω w u), poissonVolumeValue e⟫_ℝ
      rw [real_inner_smul_left, inner_sub_left, ← h]
      field_simp
      ring
    change Elliptic.dirichletForm Ω (poissonH2ToH1 z - u) e = 0
    rw [map_sub (Elliptic.dirichletForm Ω), sub_apply, hz', hu', sub_self]
  have hgrad : gradNorm e = 0 := by
    rwa [Elliptic.dirichletForm_self_eq_gradNorm_sq, sq_eq_zero_iff] at hEq
  have hp := hP e he
  rw [hgrad, mul_zero, norm_le_zero_iff] at hp
  refine ⟨z, sub_eq_zero.mp hp, hzN, hb.trans_eq ?_⟩
  change _ * ‖ε⁻¹ • (f - Chapter06.windDerivative Ω w u)‖ = _
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hε.le), ← mul_assoc, ← div_eq_mul_inv]

private theorem horizontal_derivative_bound (speed : ℝ) (hs : 0 ≤ speed)
    (u : SobolevEuclidean 2 1 2 Ω) :
    ‖Chapter06.windDerivative Ω (rectangularOutflowWind hL hH speed) u‖ ≤ speed * gradNorm u := by
  let p := weakDeriv u (MultiIndexLE.single (0 : Fin 2))
  let w := rectangularOutflowWind hL hH speed
  have he : Chapter06.windDerivative Ω w u = speed • p := by
    have hw := Chapter06.coeFn_closureWindLp B
      (W := fun _ : V ↦ Chapter03.planeVector speed 0) continuousOn_const
    apply Lp.ext
    filter_upwards [Chapter06.coeFn_windDerivative Ω w u, hw, Lp.coeFn_smul speed p] with x hx ha hb
    change _ = ⟪w x, gradFn u x⟫_ℝ at hx
    change w x = Chapter03.planeVector speed 0 at ha
    rw [hx, ha, hb, Pi.smul_apply, smul_eq_mul]
    simp [Chapter03.planeVector, p, gradFn_apply, real_inner_smul_left,
      EuclideanSpace.inner_single_left]
  rw [he, norm_smul, Real.norm_of_nonneg hs]
  exact mul_le_mul_of_nonneg_left (norm_weakDeriv_single_le_gradNorm u 0) hs

/-- Positive horizontal convection on any positive rectangle has a physical
primal $H^2$ solution with homogeneous Neumann outflow. For every valid
three-wall Poincaré constant `P`, the estimate displays the diffusion,
wind speed and aspect ratio. Such a constant exists by `rectangularOutflow_poincare`. -/
theorem outflowRectangle_horizontal_convectionH2 {ε speed P : ℝ} (hε : 0 < ε) (hs : 0 ≤ speed)
    (hP : 0 < P) (hp : ∀ u ∈ rectangularOutflowSpace hL hH, ‖u‖ ≤ P * gradNorm u)
    (f : poissonL2 Ω) :
    let w := rectangularOutflowWind hL hH speed
    ∃ z : H₂[Ω], poissonH2ToH1 z ∈ rectangularOutflowSpace hL hH ∧
      rectangularOutletDerivative hL hH z = 0 ∧
      (∀ v ∈ rectangularOutflowSpace hL hH,
        Chapter06.convectionDiffusionForm Ω ε w (poissonH2ToH1 z) v =
          ⟪f, poissonVolumeValue v⟫_ℝ) ∧
      Real.sqrt (poissonHessianSq z) ≤
        (outflowRectanglePoissonHessianBound L H / ε) * (1 + speed * P / ε) * ‖f‖ := by
  intro w
  let K := rectangularOutflowSpace hL hH
  let : CompleteSpace K := (rectangularOutflowSpace_isClosed hL hH).completeSpace_coe
  let A := (Chapter06.convectionDiffusionForm Ω ε w).restrict K
  let c := ε / P ^ 2
  have hc : 0 < c := by dsimp [c]; positivity
  have hA : A.IsCoerciveWith c := (A.isCoerciveWith_real_iff c).2 fun u ↦ by
    change c * ‖u.val‖ ^ 2 ≤ A u u
    calc
      _ ≤ c * (P * gradNorm u.val) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hp _ u.property) 2) hc.le
      _ = ε * gradNorm u.val ^ 2 := by dsimp [c]; field_simp
      _ ≤ _ := rectangularOutflow_coercive hL hH hs ε u.val u.property
  obtain ⟨u, hu, -⟩ := A.laxMilgram ((Elliptic.load Ω f).comp K.subtypeL) hc hA
  have hweak : ∀ v ∈ K, Chapter06.convectionDiffusionForm Ω ε w u.val v =
      ⟪f, poissonVolumeValue v⟫_ℝ := fun v hv ↦ hu ⟨v, hv⟩
  have hG : gradNorm u.val ≤ (P / ε) * ‖f‖ := by
    by_cases hz : gradNorm u.val = 0
    · rw [hz]
      positivity
    have hpos := lt_of_le_of_ne (gradNorm_nonneg u.val) (Ne.symm hz)
    have hh : ε * gradNorm u.val ^ 2 ≤ ‖f‖ * (P * gradNorm u.val) := calc
      _ ≤ A u u := rectangularOutflow_coercive hL hH hs ε u.val u.property
      _ = ⟪f, poissonVolumeValue u.val⟫_ℝ := hu u
      _ ≤ ‖f‖ * ‖poissonVolumeValue u.val‖ := real_inner_le_norm _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left
        ((norm_fnL_apply_le _).trans (hp _ u.property)) (norm_nonneg _)
    have hcancel : gradNorm u.val * ε ≤ P * ‖f‖ := by
      apply le_of_mul_le_mul_right _ hpos
      convert hh using 1 <;> ring
    exact ((le_div_iff₀ hε).2 hcancel).trans_eq (by ring)
  obtain ⟨z, he, hn, hb⟩ := outflowRectangle_convectionH2_upgrade hL hH hε w f
    u.val u.property hweak
  refine ⟨z, he.symm ▸ u.property, hn, he.symm ▸ hweak, hb.trans ?_⟩
  have hd := (horizontal_derivative_bound hL hH speed hs u.val).trans
    (mul_le_mul_of_nonneg_left hG hs)
  have hC : 0 ≤ outflowRectanglePoissonHessianBound L H / ε := by
    unfold outflowRectanglePoissonHessianBound
    positivity
  calc
    _ ≤ (outflowRectanglePoissonHessianBound L H / ε) *
        (‖f‖ + speed * ((P / ε) * ‖f‖)) :=
      mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add le_rfl hd)) hC
    _ = _ := by ring

end Physical

end

end ElmanSilvesterWathen.Chapter07
