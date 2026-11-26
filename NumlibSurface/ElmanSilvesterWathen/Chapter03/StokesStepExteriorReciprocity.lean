/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import NumlibSurface.ElmanSilvesterWathen.Chapter03.StokesCornerAnnularBalance
import NumlibSurface.ElmanSilvesterWathen.Chapter03.StokesCornerTractionFlux
import NumlibSurface.ElmanSilvesterWathen.Chapter03.StokesStepDualCorrection

/-!
# Exterior reciprocal work for the backward-facing step

The Cartesian reciprocal current has divergence equal to the signed difference
of the two force works. On the physical corner sector, its flux through the
radial arcs is the standard Stokes traction flux.

## Deviations from the source

* **Remark 3.10** of [elman2014finite]. The exterior identity is stated with
  classical regularity on the excised corner sector. The expansion and
  nonvanishing for the prescribed weak solution remain open.
-/

namespace ElmanSilvesterWathen.Chapter03

open Filter InnerProductSpace MeasureTheory Set SobolevMultiIndex intervalIntegral
open scoped ContDiff Gradient InnerProductSpace Interval Laplacian Topology

noncomputable section

local notation "V" => FlowSpace 2
local notation "β" => (3 * Real.pi / 4)
local notation "X" => stokesStepCornerAnnularPoint
local notation "D" => fderiv ℝ
local notation "frame" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "divV" => EuclideanSpace.div

private def velocityComponent (u : V → V) (i : Fin 2) : V → ℝ :=
  fun x ↦ u x i

private theorem component_contDiff {u : V → V} {x : V} {k : ℕ∞ω}
    (hu : ContDiffAt ℝ k u x) (i : Fin 2) :
    ContDiffAt ℝ k (velocityComponent u i) x := by
  let L : V →L[ℝ] ℝ := EuclideanSpace.proj i
  exact L.contDiff.contDiffAt.comp x hu

private theorem component_directional {u : V → V} {x : V}
    (hu : DifferentiableAt ℝ u x) (n : V) (i : Fin 2) :
    D (velocityComponent u i) x n = (D u x n) i := by
  let L : V →L[ℝ] ℝ := EuclideanSpace.proj i
  exact congrArg (fun A : V →L[ℝ] ℝ ↦ A n)
    (L.hasFDerivAt.comp x hu.hasFDerivAt).fderiv

private theorem gradient_contDiff {f : V → ℝ} {x : V} (hf : ContDiffAt ℝ 2 f x) :
    ContDiffAt ℝ 1 (∇ f) x :=
  (toDual ℝ V).symm.contDiff.contDiffAt.comp x (hf.fderiv_right (m := 1) le_rfl)

private def momCurrent (u v : V → V) (q : V → ℝ) : V → V :=
  (fun x ↦ u x 0 • ∇ (velocityComponent v 0) x) +
    (fun x ↦ u x 1 • ∇ (velocityComponent v 1) x) - (fun x ↦ q x • u x)

/-- The Stokes reciprocal current pairs each velocity with the traction of
the other. Its normal component is the difference of the two traction works. -/
def stokesReciprocalCurrent (u v : V → V) (p q : V → ℝ) : V → V :=
  momCurrent u v q - momCurrent v u p

private theorem momCurrent_contDiff {u v : V → V} {q : V → ℝ} {x : V}
    (hu : ContDiffAt ℝ 1 u x) (hv : ContDiffAt ℝ 2 v x) (hq : ContDiffAt ℝ 1 q x) :
    ContDiffAt ℝ 1 (momCurrent u v q) x :=
  (((component_contDiff hu 0).smul (gradient_contDiff (component_contDiff hv 0))).add
    ((component_contDiff hu 1).smul (gradient_contDiff (component_contDiff hv 1)))).sub (hq.smul hu)

private theorem reciprocal_contDiff {u v : V → V} {p q : V → ℝ} {x : V}
    (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x)
    (hp : ContDiffAt ℝ 1 p x) (hq : ContDiffAt ℝ 1 q x) :
    ContDiffAt ℝ 1 (stokesReciprocalCurrent u v p q) x :=
  (momCurrent_contDiff (hu.of_le (by decide)) hv hq).sub
    (momCurrent_contDiff (hv.of_le (by decide)) hu hp)

private theorem div_sub_at {F G : V → V} {x : V}
    (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G x) :
    divV (F - G) x = divV F x - divV G x := by
  rw [sub_eq_add_neg, EuclideanSpace.div_add hF hG.neg, EuclideanSpace.div_neg, sub_eq_add_neg]

private theorem momCurrent_div {u v : V → V} {q : V → ℝ} {x : V}
    (hu : ContDiffAt ℝ 1 u x) (hv : ContDiffAt ℝ 2 v x) (hq : ContDiffAt ℝ 1 q x) :
    divV (momCurrent u v q) x =
      ⟪∇ (velocityComponent u 0) x, ∇ (velocityComponent v 0) x⟫_ℝ +
      ⟪∇ (velocityComponent u 1) x, ∇ (velocityComponent v 1) x⟫_ℝ +
      ⟪u x, Δ v x - ∇ q x⟫_ℝ - q x * divV u x := by
  have h (i : Fin 2) : DifferentiableAt ℝ
      (fun y ↦ u y i • ∇ (velocityComponent v i) y) x :=
    ((component_contDiff hu i).smul (gradient_contDiff (component_contDiff hv i))).differentiableAt
      one_ne_zero
  have h0 (i : Fin 2) : DifferentiableAt ℝ (velocityComponent u i) x :=
    (component_contDiff hu i).differentiableAt one_ne_zero
  have hg (i : Fin 2) : DifferentiableAt ℝ (∇ (velocityComponent v i)) x :=
    (gradient_contDiff (component_contDiff hv i)).differentiableAt one_ne_zero
  have hdq := hq.differentiableAt one_ne_zero
  have hdu := hu.differentiableAt one_ne_zero
  have hL (i : Fin 2) : Δ (velocityComponent v i) x = (Δ v x) i :=
    hv.laplacian_CLM_comp_left (l := EuclideanSpace.proj i)
  change divV (((fun y ↦ u y 0 • ∇ (velocityComponent v 0) y) +
    (fun y ↦ u y 1 • ∇ (velocityComponent v 1) y)) - q • u) x = _
  rw [div_sub_at ((h 0).add (h 1)) (hdq.smul hdu), EuclideanSpace.div_add (h 0) (h 1)]
  change (divV (fun y ↦ velocityComponent u 0 y • ∇ (velocityComponent v 0) y) x +
    divV (fun y ↦ velocityComponent u 1 y • ∇ (velocityComponent v 1) y) x) -
      divV (fun y ↦ q y • u y) x = _
  rw [EuclideanSpace.div_smul_fun (h0 0) (hg 0), EuclideanSpace.div_smul_fun (h0 1) (hg 1),
    EuclideanSpace.div_smul_fun hdq hdu, EuclideanSpace.div_gradient_eq_laplacian,
    EuclideanSpace.div_gradient_eq_laplacian, hL 0, hL 1, inner_sub_right,
    real_inner_comm (∇ q x) (u x)]
  simp only [velocityComponent, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply,
    conj_trivial]
  ring

/-- In Cartesian coordinates the divergence of the reciprocal Stokes current
is the work of the primal force on the dual velocity minus the reverse work. -/
theorem stokesReciprocalCurrent_div {u v f g : V → V} {p q : V → ℝ} {x : V}
    (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x)
    (hp : ContDiffAt ℝ 1 p x) (hq : ContDiffAt ℝ 1 q x)
    (hU : -Δ u x + ∇ p x = f x ∧ divV u x = 0)
    (hV : -Δ v x + ∇ q x = g x ∧ divV v x = 0) :
    divV (stokesReciprocalCurrent u v p q) x = ⟪v x, f x⟫_ℝ - ⟪u x, g x⟫_ℝ := by
  have hp' : Δ u x - ∇ p x = -f x :=
    (show Δ u x - ∇ p x = -(-Δ u x + ∇ p x) by abel).trans (congrArg Neg.neg hU.1)
  have hq' : Δ v x - ∇ q x = -g x :=
    (show Δ v x - ∇ q x = -(-Δ v x + ∇ q x) by abel).trans (congrArg Neg.neg hV.1)
  have hu' : ContDiffAt ℝ 1 u x := hu.of_le (by decide)
  have hv' : ContDiffAt ℝ 1 v x := hv.of_le (by decide)
  unfold stokesReciprocalCurrent
  rw [div_sub_at ((momCurrent_contDiff hu' hv hq).differentiableAt one_ne_zero)
      ((momCurrent_contDiff hv' hu hp).differentiableAt one_ne_zero),
    momCurrent_div hu' hv hq, momCurrent_div hv' hu hp, hU.2, hV.2, hp', hq',
    inner_neg_right, inner_neg_right, real_inner_comm (∇ (velocityComponent v 0) x),
    real_inner_comm (∇ (velocityComponent v 1) x)]
  ring

private theorem momCurrent_inner {u v : V → V} {q : V → ℝ} {x : V}
    (hv : DifferentiableAt ℝ v x) (n : V) :
    ⟪momCurrent u v q x, n⟫_ℝ = ⟪u x, D v x n - q x • n⟫_ℝ := by
  change ⟪u x 0 • ∇ (velocityComponent v 0) x + u x 1 • ∇ (velocityComponent v 1) x
    - q x • u x, n⟫_ℝ = _
  rw [inner_sub_left, inner_add_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_left, real_inner_smul_left, real_inner_smul_right,
    inner_gradient_left, inner_gradient_left, component_directional hv n 0,
    component_directional hv n 1]
  simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]
  ring

private theorem reciprocalCurrent_inner {u v : V → V} {p q : V → ℝ} {x : V}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) (n : V) :
    ⟪stokesReciprocalCurrent u v p q x, n⟫_ℝ =
      ⟪u x, D v x n - q x • n⟫_ℝ - ⟪v x, D u x n - p x • n⟫_ℝ := by
  change ⟪momCurrent u v q x - momCurrent v u p x, n⟫_ℝ = _
  rw [inner_sub_left, momCurrent_inner hv n, momCurrent_inner hu n]

private def normal (θ : ℝ) : V := planeVector (Real.cos (θ + Real.pi / 4))
  (Real.sin (θ + Real.pi / 4))

private def tangent (θ : ℝ) : V := planeVector (-(Real.sin (θ + Real.pi / 4)))
  (Real.cos (θ + Real.pi / 4))

private theorem arc_eq (r θ : ℝ) : X r θ = r • normal θ := by
  simp only [stokesStepCornerAnnularPoint, Curvilinear.polarPoint, normal, planeVector,
    EuclideanSpace.basisFun_apply, smul_add, smul_smul]

private theorem normal_eq (θ : ℝ) : normal θ = X 1 θ := by rw [arc_eq, one_smul]

private theorem normal_deriv (θ : ℝ) : HasDerivAt normal (tangent θ) θ := by
  have ht := (hasDerivAt_id θ).add_const (Real.pi / 4)
  have hcos := (Real.hasDerivAt_cos (θ + Real.pi / 4)).comp θ ht
  have hsin := (Real.hasDerivAt_sin (θ + Real.pi / 4)).comp θ ht
  convert (hcos.smul_const (EuclideanSpace.single 0 (1 : ℝ) : V)).add
    (hsin.smul_const (EuclideanSpace.single 1 (1 : ℝ) : V)) using 1
  · rfl
  · simp only [tangent, planeVector, mul_one]

private theorem tangent_deriv (θ : ℝ) : HasDerivAt tangent (-normal θ) θ := by
  have ht := (hasDerivAt_id θ).add_const (Real.pi / 4)
  have hcos := (Real.hasDerivAt_cos (θ + Real.pi / 4)).comp θ ht
  have hsin := (Real.hasDerivAt_sin (θ + Real.pi / 4)).comp θ ht
  convert (hsin.neg.smul_const (EuclideanSpace.single 0 (1 : ℝ) : V)).add
    (hcos.smul_const (EuclideanSpace.single 1 (1 : ℝ) : V)) using 1
  · rfl
  · simp only [normal, planeVector, mul_one, neg_add, neg_smul]

private theorem arc_radial (r θ : ℝ) : HasDerivAt (fun s ↦ X s θ) (normal θ) r := by
  simp_rw [arc_eq]
  simpa only [one_smul, id_eq] using (hasDerivAt_id r).smul_const (normal θ)

private theorem arc_angular (r θ : ℝ) : HasDerivAt (X r) (r • tangent θ) θ := by
  rw [show X r = (fun t ↦ r • normal t) from funext (arc_eq r)]
  exact (normal_deriv θ).const_smul r

private theorem trace_in_polar_frame (M : V →L[ℝ] V) (θ : ℝ) :
    ⟪M (normal θ), normal θ⟫_ℝ + ⟪M (tangent θ), tangent θ⟫_ℝ =
      (M (EuclideanSpace.single 0 1)) 0 + (M (EuclideanSpace.single 1 1)) 1 := by
  let C := Real.cos (θ + Real.pi / 4)
  let S := Real.sin (θ + Real.pi / 4)
  have hN (i : Fin 2) : (M (normal θ)) i =
      C * (M (EuclideanSpace.single 0 1)) i + S * (M (EuclideanSpace.single 1 1)) i := by
    simp [normal, planeVector, C, S, PiLp.smul_apply]
  have hT (i : Fin 2) : (M (tangent θ)) i =
      (-S) * (M (EuclideanSpace.single 0 1)) i + C * (M (EuclideanSpace.single 1 1)) i := by
    simp [tangent, planeVector, C, S, PiLp.smul_apply]
  have hN₀ : normal θ 0 = C := planeVector_zero_coord _ _
  have hN₁ : normal θ 1 = S := planeVector_one_coord _ _
  have hT₀ : tangent θ 0 = -S := planeVector_zero_coord _ _
  have hT₁ : tangent θ 1 = C := planeVector_one_coord _ _
  simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial,
    hN, hT, hN₀, hN₁, hT₀, hT₁, C, S]
  linear_combination ((M (EuclideanSpace.single 0 1)) 0 + (M (EuclideanSpace.single 1 1)) 1) *
    Real.cos_sq_add_sin_sq (θ + Real.pi / 4)

private def radialCurrent (F : V → V) (r θ : ℝ) : ℝ := r * ⟪F (X r θ), normal θ⟫_ℝ
private def angularCurrent (F : V → V) (r θ : ℝ) : ℝ := ⟪F (X r θ), tangent θ⟫_ℝ
private def radialDerivative (F : V → V) (r θ : ℝ) : ℝ :=
  ⟪F (X r θ), normal θ⟫_ℝ + r * ⟪D F (X r θ) (normal θ), normal θ⟫_ℝ
private def angularDerivative (F : V → V) (r θ : ℝ) : ℝ :=
  r * ⟪D F (X r θ) (tangent θ), tangent θ⟫_ℝ - ⟪F (X r θ), normal θ⟫_ℝ

private theorem radial_current_deriv {F : V → V} {r θ : ℝ}
    (hF : DifferentiableAt ℝ F (X r θ)) :
    HasDerivAt (fun s ↦ radialCurrent F s θ) (radialDerivative F r θ) r := by
  have he := HasDerivAt.inner ℝ (hF.hasFDerivAt.comp_hasDerivAt r (arc_radial r θ))
    (hasDerivAt_const r (normal θ))
  convert (hasDerivAt_id r).mul he using 1
  · rfl
  · simp only [radialDerivative, id_eq, one_mul, inner_zero_right, zero_add,
      Function.comp_apply]

private theorem angular_current_deriv {F : V → V} {r θ : ℝ}
    (hF : DifferentiableAt ℝ F (X r θ)) :
    HasDerivAt (angularCurrent F r) (angularDerivative F r θ) θ := by
  have he := HasDerivAt.inner ℝ (hF.hasFDerivAt.comp_hasDerivAt θ (arc_angular r θ))
    (tangent_deriv θ)
  convert he using 1
  · rfl
  · simp only [angularDerivative, map_smul, real_inner_smul_left, inner_neg_right,
      Function.comp_apply, sub_eq_add_neg, add_comm]

private theorem radial_add_angular (F : V → V) (r θ : ℝ) :
    radialDerivative F r θ + angularDerivative F r θ = r * divV F (X r θ) := by
  rw [EuclideanSpace.div, Fin.sum_univ_two, ← trace_in_polar_frame (D F (X r θ)) θ]
  unfold radialDerivative angularDerivative
  ring

/-- The radial flux of a Cartesian vector field across the physical step arc,
with respect to the outward radial normal. -/
def stokesStepArcFlux (F : V → V) (r : ℝ) : ℝ :=
  ∫ θ in (-β)..β, radialCurrent F r θ

private theorem polar_continuous : Continuous (fun z : ℝ × ℝ ↦ X z.1 z.2) := by
  unfold stokesStepCornerAnnularPoint Curvilinear.polarPoint
  fun_prop

/-- Cartesian divergence integrated in physical polar coordinates gives the
net radial arc flux when the current vanishes on both wall rays. -/
theorem stokesStepArcFlux_annular_divergence {F : V → V} {a b : ℝ} (hab : a < b)
    (hF : ∀ r ∈ Icc a b, ∀ θ ∈ Icc (-β) β, ContDiffAt ℝ 1 F (X r θ))
    (hWall : ∀ r ∈ Icc a b, F (X r (-β)) = 0 ∧ F (X r β) = 0) :
    stokesStepArcFlux F b - stokesStepArcFlux F a =
      ∫ r in a..b, ∫ θ in (-β)..β, r * divV F (X r θ) := by
  have hcont (z : ℝ × ℝ) (hz : z ∈ Icc a b ×ˢ Icc (-β) β) :=
    hF z.1 hz.1 z.2 hz.2
  have hFval : ContinuousOn (fun z : ℝ × ℝ ↦ F (X z.1 z.2)) (Icc a b ×ˢ Icc (-β) β) :=
    fun z hz ↦ ((hcont z hz).continuousAt.comp'
      (f := fun w : ℝ × ℝ ↦ X w.1 w.2) (polar_continuous.continuousAt (x := z))).continuousWithinAt
  have hDF : ContinuousOn (fun z : ℝ × ℝ ↦ D F (X z.1 z.2)) (Icc a b ×ˢ Icc (-β) β) :=
    fun z hz ↦ (((hcont z hz).fderiv_right (m := 0) (by simp)).continuousAt.comp'
      (f := fun w : ℝ × ℝ ↦ X w.1 w.2) (polar_continuous.continuousAt (x := z))).continuousWithinAt
  have hN : ContinuousOn (fun z : ℝ × ℝ ↦ normal z.2) (Icc a b ×ˢ Icc (-β) β) :=
    ((continuous_iff_continuousAt.mpr fun θ ↦ (normal_deriv θ).continuousAt).comp
      continuous_snd).continuousOn
  have hT : ContinuousOn (fun z : ℝ × ℝ ↦ tangent z.2) (Icc a b ×ˢ Icc (-β) β) :=
    ((continuous_iff_continuousAt.mpr fun θ ↦ (tangent_deriv θ).continuousAt).comp
      continuous_snd).continuousOn
  have hJ : ContinuousOn (radialCurrent F).uncurry (Icc a b ×ˢ Icc (-β) β) :=
    continuous_fst.continuousOn.mul (hFval.inner hN)
  have hH : ContinuousOn (radialDerivative F).uncurry (Icc a b ×ˢ Icc (-β) β) :=
    (hFval.inner hN).add (continuous_fst.continuousOn.mul ((hDF.clm_apply hN).inner hN))
  have hL : ContinuousOn (angularDerivative F).uncurry (Icc a b ×ˢ Icc (-β) β) :=
    (continuous_fst.continuousOn.mul ((hDF.clm_apply hT).inner hT)).sub (hFval.inner hN)
  have hd (r : ℝ) (hr : r ∈ Icc a b) (θ : ℝ) (hθ : θ ∈ Icc (-β) β) :=
    (hF r hr θ hθ).differentiableAt one_ne_zero
  unfold stokesStepArcFlux
  rw [stepCornerRectangleBalance hab (by linarith [Real.pi_pos])
    hJ hH hL (fun θ hθ r hr ↦ radial_current_deriv (hd r (Ioo_subset_Icc_self hr) θ hθ))
    (fun r hr θ hθ ↦ (angular_current_deriv (hd r hr θ hθ)).continuousAt.continuousWithinAt)
    (fun r hr θ hθ ↦ angular_current_deriv (hd r hr θ (Ioo_subset_Icc_self hθ)))
    (fun r hr ↦ by simp only [angularCurrent, (hWall r hr).1, (hWall r hr).2, inner_zero_left])]
  simp only [radial_add_angular]

/-- The open physical annular sector cut out of the step by two circles. -/
def stokesStepOpenAnnularSector (a b : ℝ) : Set V :=
  stepDomain ∩ {x | a < ‖x‖ ∧ ‖x‖ < b}

private theorem measurable_stepAnnularSector (a b : ℝ) :
    MeasurableSet (stokesStepOpenAnnularSector a b) :=
  isOpen_stepDomain.measurableSet.inter
    ((isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)).measurableSet

private def complexFrame : V ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm
private def sectorChart : V ≃ₗᵢ[ℝ] ℂ := stokesStepCornerRotation.trans complexFrame

private theorem complex_polar (r θ : ℝ) :
    complexFrame (Curvilinear.polarPoint frame r θ) =
      (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
  apply Complex.ext <;>
    simp [complexFrame, Complex.orthonormalBasisOneI_repr_symm_apply, Curvilinear.polarPoint,
      EuclideanSpace.basisFun_apply, Complex.exp_mul_I, Complex.mul_re, Complex.mul_im]

private theorem chart_arc (r θ : ℝ) :
    sectorChart (X r θ) = Complex.polarCoord.symm (r, θ) := by
  change complexFrame (stokesStepCornerRotation (X r θ)) = _
  have he :
      complexFrame (stokesStepCornerRotation (X r θ)) =
        (Circle.exp (-(Real.pi / 4)) : ℂ) * complexFrame (X r θ) := by
    change complexFrame (complexFrame.symm
      (rotation (Circle.exp (-(Real.pi / 4))) (complexFrame (X r θ)))) = _
    rw [LinearIsometryEquiv.apply_symm_apply, rotation_apply]
  rw [he]
  change _ * complexFrame (Curvilinear.polarPoint frame r (θ + Real.pi / 4)) = _
  rw [complex_polar, Circle.coe_exp, mul_left_comm, ← Complex.exp_add,
    Complex.polarCoord_symm_apply]
  congr 1
  rw [show ((-(Real.pi / 4) : ℝ) : ℂ) * Complex.I +
    ((θ + Real.pi / 4 : ℝ) : ℂ) * Complex.I = (θ : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I]
  simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin]

private theorem norm_arc {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) : ‖X r θ‖ = r := by
  rw [← sectorChart.norm_map, chart_arc, Complex.norm_polarCoord_symm, abs_of_nonneg hr]

private theorem polar_rect_subset_target {a b : ℝ} (ha : 0 ≤ a) :
    Ioo a b ×ˢ Ioo (-β) β ⊆ Complex.polarCoord.target := by
  rw [Complex.polarCoord_target]
  intro z hz
  exact ⟨ha.trans_lt hz.1.1, ⟨by linarith [hz.2.1, Real.pi_pos],
    by linarith [hz.2.2, Real.pi_pos]⟩⟩

private theorem chart_mem_sector_iff {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1)
    {z : ℝ × ℝ} (hz : z ∈ Complex.polarCoord.target) :
    sectorChart.symm (Complex.polarCoord.symm z) ∈ stokesStepOpenAnnularSector a b ↔
      z ∈ Ioo a b ×ˢ Ioo (-β) β := by
  let x := sectorChart.symm (Complex.polarCoord.symm z)
  have hchart : sectorChart x = Complex.polarCoord.symm z := sectorChart.apply_symm_apply _
  have hp : Complex.polarCoord (sectorChart x) = z := by
    rw [hchart]
    exact Complex.polarCoord.right_inv hz
  constructor
  · intro hx
    have hθ : Complex.arg (sectorChart x) ∈ Ioo (-β) β :=
      (stepDomain_subset_stokesStepCornerCone hx.1).2
    rw [← hp, Complex.polarCoord_apply, sectorChart.norm_map]
    exact ⟨hx.2, hθ⟩
  · intro hz'
    have hx : X z.1 z.2 = x := by
      apply sectorChart.injective
      rw [chart_arc, hchart]
    change x ∈ stokesStepOpenAnnularSector a b
    rw [← hx]
    have hpos : 0 < z.1 := ha.trans_lt hz'.1.1
    exact ⟨stokesStepCornerAnnularPoint_mem hpos (hz'.1.2.trans_le hb) hz'.2,
      by
        change a < ‖X z.1 z.2‖ ∧ ‖X z.1 z.2‖ < b
        rw [norm_arc hpos.le]
        exact hz'.1⟩

/-- Physical Lebesgue integration over the step annulus is integration over
the polar rectangle with its actual Jacobian $r$. -/
theorem stokesStepAnnularSector_integral {f : V → ℝ} {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hb : b ≤ 1)
    (hf : ContinuousOn (fun z : ℝ × ℝ ↦ f (X z.1 z.2)) (Icc a b ×ˢ Icc (-β) β)) :
    (∫ x in stokesStepOpenAnnularSector a b, f x) =
      ∫ r in a..b, ∫ θ in (-β)..β, r * f (X r θ) := by
  let Q := Ioo a b ×ˢ Ioo (-β) β
  let A := stokesStepOpenAnnularSector a b
  let A' := sectorChart.symm ⁻¹' A
  let H := fun z : ℝ × ℝ ↦ z.1 * f (X z.1 z.2)
  have hQ : MeasurableSet Q := measurableSet_Ioo.prod measurableSet_Ioo
  have hA' : MeasurableSet A' :=
    (measurable_stepAnnularSector a b).preimage sectorChart.symm.continuous.measurable
  have hm := sectorChart.symm.measurePreserving.setIntegral_preimage_emb
    sectorChart.symm.toHomeomorph.measurableEmbedding f A
  have hi := Complex.integral_comp_polarCoord_symm (A'.indicator (f ∘ sectorChart.symm))
  rw [MeasureTheory.integral_indicator hA'] at hi
  rw [← hm]
  change (∫ z in A', (f ∘ sectorChart.symm) z) = _
  rw [← hi]
  have he : ∀ z ∈ polarCoord.target,
      z.1 • (A'.indicator (f ∘ sectorChart.symm)) (Complex.polarCoord.symm z) =
        Q.indicator H z := by
    intro z hz
    have hx : Complex.polarCoord.symm z ∈ A' ↔ z ∈ Q :=
      chart_mem_sector_iff ha hb hz
    by_cases h : z ∈ Q
    · rw [indicator_of_mem h, indicator_of_mem (hx.mpr h)]
      change z.1 * f (sectorChart.symm (Complex.polarCoord.symm z)) = _
      rw [← chart_arc z.1 z.2, sectorChart.symm_apply_apply]
    · rw [indicator_of_notMem h, indicator_of_notMem (fun h' ↦ h (hx.mp h')), smul_zero]
  have hQT : Q ⊆ polarCoord.target := polar_rect_subset_target ha
  rw [setIntegral_congr_fun polarCoord.open_target.measurableSet he,
    setIntegral_indicator hQ, inter_eq_self_of_subset_right hQT]
  have hH : IntegrableOn H Q volume :=
    ((continuous_fst.continuousOn.mul hf).integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).mono_set
        (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  rw [Measure.volume_eq_prod] at hH ⊢
  rw [MeasureTheory.setIntegral_prod H hH]
  have hb' : -β ≤ β := by linarith [Real.pi_pos]
  simp_rw [intervalIntegral.integral_of_le hab.le, intervalIntegral.integral_of_le hb',
    integral_Ioc_eq_integral_Ioo]
  rfl

private theorem sector_point_exists {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1)
    {x : V} (hx : x ∈ stokesStepOpenAnnularSector a b) :
    ∃ r ∈ Ioo a b, ∃ θ ∈ Ioo (-β) β, X r θ = x := by
  have hx' : sectorChart x ∈ Complex.polarCoord.source :=
    (stepDomain_subset_stokesStepCornerCone hx.1).1
  let z := Complex.polarCoord (sectorChart x)
  have hz : z ∈ Complex.polarCoord.target := Complex.polarCoord.map_source hx'
  have h : sectorChart.symm (Complex.polarCoord.symm z) = x := by
    rw [Complex.polarCoord.left_inv hx', sectorChart.symm_apply_apply]
  have hz' := (chart_mem_sector_iff ha hb hz).mp (h.symm ▸ hx)
  refine ⟨z.1, hz'.1, z.2, hz'.2, sectorChart.injective ?_⟩
  rw [chart_arc]
  exact Complex.polarCoord.left_inv hx'

private theorem div_continuousOn_sector {F : V → V} {a b : ℝ}
    (hF : ∀ r ∈ Icc a b, ∀ θ ∈ Icc (-β) β, ContDiffAt ℝ 1 F (X r θ)) :
    ContinuousOn (fun z : ℝ × ℝ ↦ divV F (X z.1 z.2)) (Icc a b ×ˢ Icc (-β) β) := by
  intro z hz
  apply ContinuousAt.continuousWithinAt
  have hD : ContinuousAt (fun s : ℝ × ℝ ↦ D F (X s.1 s.2)) z :=
    ((hF z.1 hz.1 z.2 hz.2).fderiv_right (m := 0) (by simp)).continuousAt.comp'
      (f := fun w : ℝ × ℝ ↦ X w.1 w.2) (polar_continuous.continuousAt (x := z))
  have h (i : Fin 2) : ContinuousAt
      (fun s : ℝ × ℝ ↦ (D F (X s.1 s.2) (EuclideanSpace.single i 1)) i) z :=
    (EuclideanSpace.proj i : V →L[ℝ] ℝ).continuous.continuousAt.comp'
      (hD.clm_apply continuousAt_const)
  unfold EuclideanSpace.div
  simp only [Fin.sum_univ_two]
  exact (h 0).add (h 1)

private theorem reciprocalArc_eq {u v : V → V} {p q : V → ℝ} {r : ℝ}
    (h : ∀ θ ∈ Icc (-β) β, DifferentiableAt ℝ u (X r θ) ∧ DifferentiableAt ℝ v (X r θ)) :
    stokesStepArcFlux (stokesReciprocalCurrent u v p q) r =
      stokesStepReciprocalTractionFlux u v p q r := by
  have hb : -β ≤ β := by linarith [Real.pi_pos]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hb]
  intro θ hθ
  change r * ⟪stokesReciprocalCurrent u v p q (X r θ), normal θ⟫_ℝ = _
  rw [normal_eq, reciprocalCurrent_inner (h θ hθ).1 (h θ hθ).2]

/-- The physical annular Stokes reciprocity identity balances the difference
of radial traction fluxes against the actual Cartesian volume work.
The two wall velocities vanish on both radial sides. -/
theorem stokesStepReciprocalTractionFlux_annular_work
    {u v f g : V → V} {p q : V → ℝ} {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (hreg : ∀ r ∈ Icc a b, ∀ θ ∈ Icc (-β) β,
      ContDiffAt ℝ 2 u (X r θ) ∧ ContDiffAt ℝ 2 v (X r θ) ∧
        ContDiffAt ℝ 1 p (X r θ) ∧ ContDiffAt ℝ 1 q (X r θ))
    (hwall : ∀ r ∈ Icc a b, ∀ θ ∈ ({-β, β} : Set ℝ),
      u (X r θ) = 0 ∧ v (X r θ) = 0)
    (hU : StokesEquations (stokesStepOpenAnnularSector a b) u p f)
    (hV : StokesEquations (stokesStepOpenAnnularSector a b) v q g) :
    stokesStepReciprocalTractionFlux u v p q b - stokesStepReciprocalTractionFlux u v p q a =
      ∫ x in stokesStepOpenAnnularSector a b, ⟪v x, f x⟫_ℝ - ⟪u x, g x⟫_ℝ := by
  let F := stokesReciprocalCurrent u v p q
  have hF (r : ℝ) (hr : r ∈ Icc a b) (θ : ℝ) (hθ : θ ∈ Icc (-β) β) :
      ContDiffAt ℝ 1 F (X r θ) := by
    obtain ⟨hu, hv, hp, hq⟩ := hreg r hr θ hθ
    exact reciprocal_contDiff hu hv hp hq
  have hw (r : ℝ) (hr : r ∈ Icc a b) (θ : ℝ) (hθ : θ ∈ ({-β, β} : Set ℝ)) :
      F (X r θ) = 0 := by
    obtain ⟨hu, hv⟩ := hwall r hr θ hθ
    simp only [F, stokesReciprocalCurrent, momCurrent, Pi.sub_apply, Pi.add_apply, hu, hv,
      PiLp.zero_apply, zero_smul, smul_zero, add_zero, sub_self]
  have hA := stokesStepArcFlux_annular_divergence hab hF
    (fun r hr ↦ ⟨hw r hr (-β) (by simp), hw r hr β (by simp)⟩)
  have hEq (r : ℝ) (hr : r ∈ Icc a b) :
      stokesStepArcFlux F r = stokesStepReciprocalTractionFlux u v p q r :=
    reciprocalArc_eq (fun θ hθ ↦ ⟨(hreg r hr θ hθ).1.differentiableAt (by decide),
      (hreg r hr θ hθ).2.1.differentiableAt (by decide)⟩)
  rw [hEq b ⟨hab.le, le_rfl⟩, hEq a ⟨le_rfl, hab.le⟩, ←
    stokesStepAnnularSector_integral ha hab hb (div_continuousOn_sector hF)] at hA
  rw [hA]
  apply setIntegral_congr_fun (measurable_stepAnnularSector a b)
  intro x hx
  obtain ⟨r, hr, θ, hθ, rfl⟩ := sector_point_exists ha hb hx
  obtain ⟨hu, hv, hp, hq⟩ := hreg r (Ioo_subset_Icc_self hr) θ (Ioo_subset_Icc_self hθ)
  exact stokesReciprocalCurrent_div hu hv hp hq (hU _ hx) (hV _ hx)

private theorem arc_mem_closure {r θ : ℝ} (hr : 0 < r) (hr₁ : r < 1)
    (hθ : θ ∈ Icc (-β) β) : X r θ ∈ closure stepDomain := by
  have hX : Continuous (X r) := by
    unfold stokesStepCornerAnnularPoint Curvilinear.polarPoint
    fun_prop
  have hp : -β ≠ β := ne_of_lt (by linarith [Real.pi_pos])
  rw [← closure_Ioo hp] at hθ
  change θ ∈ (X r) ⁻¹' closure stepDomain
  have hsub : Ioo (-β) β ⊆ (X r) ⁻¹' closure stepDomain :=
    fun t ht ↦ subset_closure (stokesStepCornerAnnularPoint_mem hr hr₁ ht)
  exact closure_minimal hsub (isClosed_closure.preimage hX) hθ

private theorem arc_wall_frontier {r θ : ℝ} (hr : 0 < r) (hr₁ : r < 1)
    (hθ : θ ∈ ({-β, β} : Set ℝ)) : X r θ ∈ frontier stepDomain := by
  have hb : -β ≤ β := by linarith [Real.pi_pos]
  have hθ' : θ = -β ∨ θ = β := by simpa using hθ
  have hθ'' : θ ∈ Icc (-β) β := by
    rcases hθ' with rfl | rfl
    · exact ⟨le_rfl, hb⟩
    · exact ⟨hb, le_rfl⟩
  rw [isOpen_stepDomain.frontier_eq]
  refine ⟨arc_mem_closure hr hr₁ hθ'', fun hx ↦ hx.2 ?_⟩
  rcases hθ' with rfl | rfl
  · have he : -β + Real.pi / 4 = -(Real.pi / 2) := by ring
    simp [arc_eq, normal, he, PiLp.smul_apply, hr.le]
  · have he : β + Real.pi / 4 = Real.pi := by ring
    simp [arc_eq, normal, he, PiLp.smul_apply, hr.le]

private theorem cutoff_flux_outer (u : V → V) (p : V → ℝ) (α : ℝ) :
    stokesStepReciprocalTractionFlux u (-stokesStepCutoffVelocity (-α)) p
      (-stokesStepCutoffPressure (-α)) (3 / 4) = 0 := by
  unfold stokesStepReciprocalTractionFlux
  rw [← intervalIntegral.integral_zero]
  apply intervalIntegral.integral_congr
  intro θ _
  let x := X (3 / 4) θ
  have hx : 1 / 2 < ‖x‖ := by
    dsimp only [x]
    rw [norm_arc (by norm_num : (0 : ℝ) ≤ 3 / 4)]
    norm_num
  obtain ⟨hu, hp⟩ := stokesStepCutoff_outer_nhds (-α) hx
  change (3 / 4 : ℝ) * (⟪u x, D (-stokesStepCutoffVelocity (-α)) x (X 1 θ) -
    (-stokesStepCutoffPressure (-α)) x • X 1 θ⟫_ℝ -
    ⟪(-stokesStepCutoffVelocity (-α)) x, D u x (X 1 θ) - p x • X 1 θ⟫_ℝ) = 0
  rw [fderiv_neg, hu.fderiv_eq, Pi.neg_apply, hp.eq_of_nhds, Pi.neg_apply, hu.eq_of_nhds]
  simp

private theorem cutoff_flux_inner (u : V → V) (p : V → ℝ) (α : ℝ) {a : ℝ}
    (ha : 0 < a) (ha' : a < 1 / 4) :
    stokesStepReciprocalTractionFlux u (-stokesStepCutoffVelocity (-α)) p
      (-stokesStepCutoffPressure (-α)) a =
      stokesStepReciprocalTractionFlux u (-stokesStepCornerVelocity (-α)) p
        (-stokesStepCornerPressure (-α)) a := by
  apply intervalIntegral.integral_congr_Ioo_of_le (by linarith [Real.pi_pos])
  intro θ hθ
  let x := X a θ
  have hx : x ∈ stepDomain ∩ Metric.ball (0 : V) (1 / 4) :=
    ⟨stokesStepCornerAnnularPoint_mem ha (ha'.trans (by norm_num)) hθ,
      mem_ball_zero_iff.mpr (by simpa only [x, norm_arc ha.le] using ha')⟩
  obtain ⟨hu, hp⟩ := stokesStepCutoff_eq_mode_nhds (-α) hx
  dsimp only
  rw [show X a θ = x from rfl]
  rw [fderiv_neg, fderiv_neg, hu.fderiv_eq, Pi.neg_apply, hp.eq_of_nhds,
    Pi.neg_apply, hu.eq_of_nhds, Pi.neg_apply, Pi.neg_apply]

/-- A smooth homogeneous primal Stokes pair on the excised corner sector has
inner reciprocal traction flux equal to the normalized cutoff force work.
The physical cutoff vanishes at the exterior radius and its force work is
supported in the fixed annulus. -/
theorem stokesStepReciprocalTractionFlux_eq_cutoffWork
    {u : V → V} {p : V → ℝ} {α a : ℝ}
    (ha : 0 < a) (ha' : a < 1 / 4) (hroot : Real.sin (2 * β * α) = α)
    (hreg : ∀ r ∈ Icc a (3 / 4), ∀ θ ∈ Icc (-β) β,
      ContDiffAt ℝ 2 u (X r θ) ∧ ContDiffAt ℝ 1 p (X r θ))
    (hwall : ∀ r ∈ Icc a (3 / 4), ∀ θ ∈ ({-β, β} : Set ℝ), u (X r θ) = 0)
    (hU : StokesEquations (stokesStepOpenAnnularSector a (3 / 4)) u p 0) :
    stokesStepReciprocalTractionFlux u (-stokesStepCornerVelocity (-α)) p
      (-stokesStepCornerPressure (-α)) a =
      ∫ x in stokesStepDualCutoffAnnulus, ⟪u x, (-stokesStepCutoffForce (-α)) x⟫_ℝ := by
  let v := -stokesStepCutoffVelocity (-α)
  let q := -stokesStepCutoffPressure (-α)
  let g := -stokesStepCutoffForce (-α)
  have hroot' : Real.sin (2 * β * (-α)) = -α := by rw [mul_neg, Real.sin_neg, hroot]
  have hx0 (r : ℝ) (hr : r ∈ Icc a (3 / 4)) (θ : ℝ) : X r θ ≠ 0 := by
    have hp := ha.trans_le hr.1
    exact norm_pos_iff.mp (by rwa [norm_arc hp.le])
  have hs : StokesEquations (stokesStepOpenAnnularSector a (3 / 4)) v q g :=
    fun x hx ↦ stokesStepDualCutoff_stokesEquations α x hx.1
  have h := stokesStepReciprocalTractionFlux_annular_work ha.le (ha'.trans (by norm_num))
    (by norm_num : (3 / 4 : ℝ) ≤ 1)
    (fun r hr θ hθ ↦ by
      have hc := arc_mem_closure (ha.trans_le hr.1) (hr.2.trans_lt (by norm_num)) hθ
      have hvq := stokesStepCutoff_velocityPressure_contDiffAt (n := 2) (-α) hc (hx0 r hr θ)
      exact ⟨(hreg r hr θ hθ).1, hvq.1.neg, (hreg r hr θ hθ).2, (hvq.2.of_le (by decide)).neg⟩)
    (fun r hr θ hθ ↦ by
      have hF := arc_wall_frontier (ha.trans_le hr.1) (hr.2.trans_lt (by norm_num)) hθ
      exact ⟨hwall r hr θ hθ, by
        change -(stokesStepCutoffVelocity (-α) (X r θ)) = 0
        rw [stokesStepCutoff_noSlip_nonzero hroot' hF (hx0 r hr θ), neg_zero]⟩)
    hU hs
  change stokesStepReciprocalTractionFlux u v p q (3 / 4) -
    stokesStepReciprocalTractionFlux u v p q a =
      ∫ x in stokesStepOpenAnnularSector a (3 / 4), ⟪v x, (0 : V → V) x⟫_ℝ -
        ⟪u x, g x⟫_ℝ at h
  have hb : stokesStepReciprocalTractionFlux u v p q (3 / 4) = 0 := cutoff_flux_outer u p α
  have h0 : stokesStepReciprocalTractionFlux u v p q a =
      ∫ x in stokesStepOpenAnnularSector a (3 / 4), ⟪u x, g x⟫_ℝ := by
    simpa only [hb, zero_sub, Pi.zero_apply, inner_zero_right, MeasureTheory.integral_neg,
      neg_inj] using h
  rw [← cutoff_flux_inner u p α ha ha', h0]
  apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (measurable_stepAnnularSector _ _)
  · intro x hx
    exact ⟨hx.1, ha'.trans_le hx.2.1, hx.2.2.trans_lt (by norm_num)⟩
  · intro x hx
    have hR : ‖x‖ < 1 / 4 ∨ 1 / 2 < ‖x‖ := by
      have hn : ¬ ((1 / 4 : ℝ) ≤ ‖x‖ ∧ ‖x‖ ≤ 1 / 2) := fun ht ↦ hx.2 ⟨hx.1.1, ht⟩
      simpa only [not_and_or, not_le] using hn
    simp only [g, Pi.neg_apply, stokesStepCutoffForce_eq_zero (-α) hx.1.1 hR,
      neg_zero, inner_zero_right]

local notation "Ω" => stokesStepOpenDomain
local notation "U" => StokesVelocity Ω
local notation "P" => StokesPressure Ω
local notation "A" => stokesStepDualCutoffAnnulus

/-- Identifying the classical velocity with a weak representative on the
force support makes the physical reciprocal arc flux the verified weak cutoff load. -/
theorem stokesStepReciprocalTractionFlux_eq_weakCutoffLoad
    {u : V → V} {p : V → ℝ} (w : U) {α a : ℝ}
    (ha : 0 < a) (ha' : a < 1 / 4) (hroot : Real.sin (2 * β * α) = α)
    (hreg : ∀ r ∈ Icc a (3 / 4), ∀ θ ∈ Icc (-β) β,
      ContDiffAt ℝ 2 u (X r θ) ∧ ContDiffAt ℝ 1 p (X r θ))
    (hwall : ∀ r ∈ Icc a (3 / 4), ∀ θ ∈ ({-β, β} : Set ℝ), u (X r θ) = 0)
    (hU : StokesEquations (stokesStepOpenAnnularSector a (3 / 4)) u p 0)
    (hw : ∀ i : Fin 2, fn (w i) =ᵐ[volume.restrict A] fun x ↦ u x i) :
    stokesStepReciprocalTractionFlux u (-stokesStepCornerVelocity (-α)) p
      (-stokesStepCornerPressure (-α)) a = stokesStepDualCutoffLoad α w := by
  rw [stokesStepReciprocalTractionFlux_eq_cutoffWork ha ha' hroot hreg hwall hU,
    stokesStepDualCutoffLoad_apply, Fin.sum_univ_two]
  let f := stokesStepCutoffForce (-α)
  have hμ : volume.restrict A ≤ volume.restrict (Ω : Set V) :=
    Measure.restrict_mono inter_subset_left le_rfl
  have hi (i : Fin 2) :
      Integrable (fun x ↦ f x i * fn (w i) x) (volume.restrict A) := by
    let L : V →L[ℝ] ℝ := EuclideanSpace.proj i
    have hf : MemLp (fun x ↦ f x i) 2 (volume.restrict A) :=
      (L.comp_memLp' (stokesStepCutoffForce_memLp (-α))).mono_measure hμ
    exact hf.integrable_mul ((SobolevMultiIndex.memLp (w i)).mono_measure hμ)
  have he : (∫ x in A, ⟪u x, (-f) x⟫_ℝ) =
      -(∫ x in A, f x 0 * fn (w 0) x + f x 1 * fn (w 1) x) := by
    rw [← MeasureTheory.integral_neg]
    apply MeasureTheory.integral_congr_ae
    filter_upwards [hw 0, hw 1] with x h₀ h₁
    simp only [Pi.neg_apply, inner_neg_right, h₀, h₁, PiLp.inner_apply, Fin.sum_univ_two,
      RCLike.inner_apply, conj_trivial]
  rw [he, MeasureTheory.integral_add (hi 0) (hi 1)]

local notation "Γ[" c "]" => StokesReferenceData.essentialBoundary (example_3_1_2 c)
local notation "T" => stokesStepTraceFamily
local notation "TD[" c "]" => stokesBoundaryTrace Ω T Γ[c]
private abbrev stepExteriorHomogeneous (c : ℝ) := (TD[c]).ker

/-- On classical annular representatives of the prescribed weak solution,
the arc flux is the weak inlet conormal of the unique mixed dual correction. -/
theorem stokesStepReciprocalTractionFlux_eq_weakInletConormal
    {u : V → V} {p : V → ℝ} {w e z : U} {π pw : P} {α a c : ℝ}
    (ha : 0 < a) (ha' : a < 1 / 4) (hroot : Real.sin (2 * β * α) = α)
    (hreg : ∀ r ∈ Icc a (3 / 4), ∀ θ ∈ Icc (-β) β,
      ContDiffAt ℝ 2 u (X r θ) ∧ ContDiffAt ℝ 1 p (X r θ))
    (hwall : ∀ r ∈ Icc a (3 / 4), ∀ θ ∈ ({-β, β} : Set ℝ), u (X r θ) = 0)
    (hU : StokesEquations (stokesStepOpenAnnularSector a (3 / 4)) u p 0)
    (hw : ∀ i : Fin 2, fn (w i) =ᵐ[volume.restrict A] fun x ↦ u x i)
    (hz : IsStokesStepDualCorrection c α z π)
    (hdiv : stokesDivergence Ω w = 0)
    (hmom : ∀ v : stepExteriorHomogeneous c,
      stokesVelocityForm Ω w v - stokesPressureForm Ω pw v = 0)
    (he : TD[c] e = TD[c] w) :
    stokesStepReciprocalTractionFlux u (-stokesStepCornerVelocity (-α)) p
      (-stokesStepCornerPressure (-α)) a = stokesStepDualWeakConormal α z π e := by
  rw [stokesStepReciprocalTractionFlux_eq_weakCutoffLoad w ha ha' hroot hreg hwall hU hw,
    stokesStepDualWeakConormal_eq_cutoffLoad hz hdiv hmom he]

end

end ElmanSilvesterWathen.Chapter03
