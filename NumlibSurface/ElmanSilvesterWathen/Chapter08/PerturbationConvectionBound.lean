/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter08.PerturbationEnergy
import Numlib.MeasureTheory.Integral.IntervalIntegral

/-! # The spatial convection estimate for Navier–Stokes perturbations -/

open EuclideanSpace Filter MeasureTheory SobolevMultiIndex TopologicalSpace
open scoped BigOperators ENNReal InnerProductSpace NNReal

namespace ElmanSilvesterWathen.Chapter08

open Chapter03 Chapter10

noncomputable section

private instance : ENNReal.HolderTriple 4 4 2 := ⟨by
  have h := congrArg (fun x : ℝ≥0 => (x : ℝ≥0∞))
    (show (4 : ℝ≥0)⁻¹ + 4⁻¹ = 2⁻¹ by norm_num)
  simpa only [ENNReal.coe_add, ENNReal.coe_inv (by norm_num : (4 : ℝ≥0) ≠ 0),
    ENNReal.coe_inv (by norm_num : (2 : ℝ≥0) ≠ 0), ENNReal.coe_ofNat] using h⟩

private def finiteL2Magnitude {X I : Type*} [MeasurableSpace X] [Fintype I]
    {μ : Measure X} (f : I → Lp ℝ 2 μ) (x : X) : ℝ :=
  ‖(WithLp.toLp 2 (fun i => f i x) : EuclideanSpace ℝ I)‖

private theorem finiteL2Magnitude_sq {X I : Type*} [MeasurableSpace X] [Fintype I]
    {μ : Measure X} (f : I → Lp ℝ 2 μ) (x : X) :
    finiteL2Magnitude f x ^ 2 = ∑ i, f i x ^ 2 := by
  rw [finiteL2Magnitude, EuclideanSpace.real_norm_sq_eq]

private theorem finiteL2Magnitude_memLp {X I : Type*} [MeasurableSpace X] [Fintype I]
    {μ : Measure X} (f : I → Lp ℝ 2 μ) : MemLp (finiteL2Magnitude f) 2 μ := by
  have hs : AEMeasurable (fun x => ∑ i, f i x ^ 2) μ := by
    have heq : (fun x => ∑ i, f i x ^ 2) = ∑ i, (fun x => f i x ^ 2) := by
      funext x
      rw [Finset.sum_apply]
    rw [heq]
    exact Finset.aemeasurable_sum (Finset.univ : Finset I)
      (fun i _ => (Lp.aestronglyMeasurable (f i)).aemeasurable.pow_const 2)
  have hm : AEMeasurable (finiteL2Magnitude f) μ := by
    have heq : finiteL2Magnitude f = fun x => √(∑ i, f i x ^ 2) := by
      funext x
      rw [← finiteL2Magnitude_sq f]
      exact (Real.sqrt_sq (show 0 ≤ finiteL2Magnitude f x from norm_nonneg _)).symm
    rw [heq]
    exact Real.continuous_sqrt.measurable.comp_aemeasurable hs
  apply (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2
  simpa only [finiteL2Magnitude_sq] using
    (integrable_finsetSum Finset.univ fun i _ => (Lp.memLp (f i)).integrable_sq)

private theorem finiteL2Magnitude_integral_sq {X I : Type*} [MeasurableSpace X] [Fintype I]
    {μ : Measure X} (f : I → Lp ℝ 2 μ) :
    ∫ x, finiteL2Magnitude f x ^ 2 ∂μ = ∑ i, ‖f i‖ ^ 2 := by
  simp only [finiteL2Magnitude_sq, L2.norm_sq_eq_integral_sq]
  exact integral_finsetSum Finset.univ fun i _ => (Lp.memLp (f i)).integrable_sq

private theorem abs_contraction_le {I J : Type*} [Fintype I] [Fintype J]
    (p : EuclideanSpace ℝ I) (q : EuclideanSpace ℝ J) (D : EuclideanSpace ℝ (I × J)) :
    |∑ i, ∑ j, q j * D (i, j) * p i| ≤ ‖p‖ * ‖q‖ * ‖D‖ := by
  let P : EuclideanSpace ℝ (I × J) := WithLp.toLp 2 fun ij => p ij.1 * q ij.2
  have hn : ‖P‖ = ‖p‖ * ‖q‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by change (p i * q j) ^ 2 = _; ring
  have hi : ⟪P, D⟫_ℝ = ∑ i, ∑ j, q j * D (i, j) * p i := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      change D (i, j) * (p i * q j) = _
      ring
  rw [← hi, ← hn]
  exact abs_real_inner_le_norm _ _

variable {n : ℕ} (Ω : Opens (FlowSpace n))
local notation "V" => FlowSpace n
local notation "U" => StokesVelocity Ω
local notation "μ" => volume.restrict (Ω : Set V)

/-- The pointwise Euclidean magnitude of the spatial Sobolev velocity. -/
def navierStokesVelocityMagnitude (u : U) (x : V) : ℝ :=
  finiteL2Magnitude (fun i => velocityL2Component Ω i u) x

/-- The essential supremum of the pointwise Euclidean velocity magnitude. -/
def navierStokesVelocityEssSup (u : U) : ℝ≥0∞ :=
  essSup (fun x => ENNReal.ofReal (navierStokesVelocityMagnitude Ω u x)) μ

private def perturbationGradient (e : U) (i : Fin n × Fin n) : Lp ℝ 2 μ :=
  weakDeriv (e i.1) (MultiIndexLE.single i.2)

private theorem magnitude_integral_sq (e : U) :
    ∫ x, navierStokesVelocityMagnitude Ω e x ^ 2 ∂μ = ‖velocityToL2 Ω e‖ ^ 2 := by
  change (∫ x, finiteL2Magnitude (fun i => velocityL2Component Ω i e) x ^ 2 ∂μ) = _
  rw [finiteL2Magnitude_integral_sq, PiLp.norm_sq_eq_of_L2]
  rfl

private theorem gradient_magnitude_integral_sq (e : U) :
    ∫ x, finiteL2Magnitude (perturbationGradient Ω e) x ^ 2 ∂μ =
      stokesVelocityForm Ω e e := by
  rw [finiteL2Magnitude_integral_sq, Fintype.sum_prod_type, stokesVelocityForm_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Elliptic.dirichletForm_self_eq_gradNorm_sq, gradNorm, PiLp.norm_sq_eq_of_L2]
  rfl

set_option maxHeartbeats 1300000 in
-- Express the two remaining magnitude factors in the common weak derivative measure.
private theorem convection_le_of_pointwise (E : NavierStokesL4Embedding Ω) (w u v : U)
    {M : ℝ} (hM : 0 ≤ M) (f g : V → ℝ) (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (hbound : ∀ᵐ x ∂μ, |∑ i, ∑ j, fn (w j) x *
      perturbationGradient Ω u (i, j) x * fn (v i) x| ≤ M * (f x * g x)) :
    |navierStokesConvection Ω E w u v| ≤
      M * (√(∫ x, f x ^ 2 ∂μ) * √(∫ x, g x ^ 2 ∂μ)) := by
  let T (i j : Fin n) (x : V) := fn (w j) x * perturbationGradient Ω u (i, j) x * fn (v i) x
  have hi (i j : Fin n) : Integrable (T i j) μ := by
    have hw : MemLp (fn (w j)) 4 μ := (Lp.memLp (E.toL4 (w j))).ae_eq (E.ae_eq (w j))
    have hv : MemLp (fn (v i)) 4 μ := (Lp.memLp (E.toL4 (v i))).ae_eq (E.ae_eq (v i))
    have hpair : MemLp (fun x => fn (w j) x * fn (v i) x) 2 μ := hw.fun_mul hv
    have h := hpair.integrable_mul (Lp.memLp (perturbationGradient Ω u (i, j)))
    exact h.congr (.of_forall fun x => by
      change fn (w j) x * fn (v i) x * perturbationGradient Ω u (i, j) x = _
      exact mul_right_comm _ _ _)
  rw [navierStokesConvection_apply]
  change |∑ i, ∑ j, ∫ x, T i j x ∂μ| ≤ _
  simp_rw [← integral_finsetSum Finset.univ (fun j _ => hi _ j)]
  rw [← integral_finsetSum Finset.univ (fun i _ =>
    integrable_finsetSum Finset.univ fun j _ => hi i j)]
  refine abs_integral_le_integral_abs.trans ?_
  have hsum : Integrable (fun x => |∑ i, ∑ j, T i j x|) μ :=
    (integrable_finsetSum Finset.univ fun i _ => integrable_finsetSum Finset.univ fun j _ =>
      hi i j).abs
  calc
    _ ≤ ∫ x, M * (f x * g x) ∂μ :=
      integral_mono_ae hsum ((hf.integrable_mul hg).const_mul M) hbound
    _ = M * ∫ x, f x * g x ∂μ := integral_const_mul _ _
    _ ≤ M * |∫ x, f x * g x ∂μ| := mul_le_mul_of_nonneg_left (le_abs_self _) hM
    _ ≤ _ := mul_le_mul_of_nonneg_left (abs_integral_mul_le_sqrt_mul_sqrt hf hg) hM

set_option maxHeartbeats 1400000 in
-- Infer the physical Sobolev component and gradient measures in the pointwise argument.
/-- The sharp spatial convection estimate used in (8.27) of [elman2014finite].
Any essential upper bound for the Euclidean velocity magnitude can be used. -/
theorem navierStokesConvection_perturbation_le_of_ae_bound (E : NavierStokesL4Embedding Ω)
    (u e : U) {M : ℝ} (hM : 0 ≤ M)
    (hu : ∀ᵐ x ∂μ, navierStokesVelocityMagnitude Ω u x ≤ M) :
    |navierStokesConvection Ω E e e u| ≤ M * ‖velocityToL2 Ω e‖ *
      √(stokesVelocityForm Ω e e) := by
  have h := convection_le_of_pointwise Ω E e e u hM (navierStokesVelocityMagnitude Ω e)
    (finiteL2Magnitude (perturbationGradient Ω e)) (finiteL2Magnitude_memLp _)
    (finiteL2Magnitude_memLp _) (by
      filter_upwards [hu] with x hx
      refine (abs_contraction_le (WithLp.toLp 2 (fun i => fn (u i) x))
        (WithLp.toLp 2 (fun j => fn (e j) x))
        (WithLp.toLp 2 (fun ij => perturbationGradient Ω e ij x))).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right hx (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
  rwa [magnitude_integral_sq, gradient_magnitude_integral_sq,
    Real.sqrt_sq (norm_nonneg _), ← mul_assoc] at h

set_option maxHeartbeats 1400000 in
-- The pointwise convection contraction uses the speed in the wind slot.
/-- With an essentially bounded wind, the weak convection quadratic is
bounded by the product of the physical $L^2$ and gradient norms. -/
theorem navierStokesConvection_self_le_of_ae_wind_bound (E : NavierStokesL4Embedding Ω)
    (w u : U) {M : ℝ} (hM : 0 ≤ M)
    (hw : ∀ᵐ x ∂μ, navierStokesVelocityMagnitude Ω w x ≤ M) :
    |navierStokesConvection Ω E w u u| ≤ M * ‖velocityToL2 Ω u‖ *
      √(stokesVelocityForm Ω u u) := by
  have h := convection_le_of_pointwise Ω E w u u hM (navierStokesVelocityMagnitude Ω u)
    (finiteL2Magnitude (perturbationGradient Ω u)) (finiteL2Magnitude_memLp _)
    (finiteL2Magnitude_memLp _) (by
      filter_upwards [hw] with x hx
      have h := abs_contraction_le (WithLp.toLp 2 (fun i => fn (u i) x))
        (WithLp.toLp 2 (fun j => fn (w j) x))
        (WithLp.toLp 2 (fun ij => perturbationGradient Ω u ij x))
      refine h.trans ?_
      let g := finiteL2Magnitude (perturbationGradient Ω u) x
      let f := navierStokesVelocityMagnitude Ω u x
      change f * navierStokesVelocityMagnitude Ω w x * g ≤ M * (f * g)
      rw [mul_comm f, mul_assoc]
      exact mul_le_mul_of_nonneg_right hx (mul_nonneg
        (show 0 ≤ f from norm_nonneg _) (show 0 ≤ g from norm_nonneg _)))
  rwa [magnitude_integral_sq, gradient_magnitude_integral_sq,
    Real.sqrt_sq (norm_nonneg _), ← mul_assoc] at h

/-- The estimate in (8.27) with the spatial $L^\infty$ norm of the
Euclidean velocity, whenever the essential supremum is finite. -/
theorem navierStokesConvection_perturbation_le_essSup (E : NavierStokesL4Embedding Ω)
    (u e : U) (hu : navierStokesVelocityEssSup Ω u ≠ ⊤) :
    |navierStokesConvection Ω E e e u| ≤
      (navierStokesVelocityEssSup Ω u).toReal * ‖velocityToL2 Ω e‖ *
        √(stokesVelocityForm Ω e e) := by
  apply navierStokesConvection_perturbation_le_of_ae_bound Ω E u e ENNReal.toReal_nonneg
  have h : ∀ᵐ x ∂μ, ENNReal.ofReal (navierStokesVelocityMagnitude Ω u x) ≤
      navierStokesVelocityEssSup Ω u :=
    ENNReal.ae_le_essSup (fun x => ENNReal.ofReal (navierStokesVelocityMagnitude Ω u x))
  filter_upwards [h] with x hx
  have hnonneg : 0 ≤ navierStokesVelocityMagnitude Ω u x := norm_nonneg _
  simpa only [ENNReal.toReal_ofReal hnonneg] using ENNReal.toReal_mono hu hx


end
end ElmanSilvesterWathen.Chapter08
