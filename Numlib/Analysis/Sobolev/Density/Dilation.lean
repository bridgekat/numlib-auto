/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Sobolev.Domain.Affine
import Numlib.Analysis.Sobolev.Zero

/-!
# Exact dilation of first-order Sobolev derivatives
-/

open Filter MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped ENNReal

noncomputable section

variable {d : ℕ}

local notation "V" => EuclideanSpace ℝ (Fin d)
local notation "H[" Ω "]" => SobolevEuclidean d 1 2 Ω
local notation "μ[" Ω "]" => Measure.restrict volume (Ω : Set V)

/-- Multiplication of Euclidean coordinates by a nonzero real factor. -/
def EuclideanSpace.dilationEquiv {L : ℝ} (hL : L ≠ 0) : V ≃L[ℝ] V :=
  (LinearEquiv.smulOfNeZero ℝ V L hL).toContinuousLinearEquiv

/-- The Euclidean dilation acts on vectors by scalar multiplication. -/
@[simp] theorem EuclideanSpace.dilationEquiv_apply {L : ℝ} (hL : L ≠ 0) (x : V) :
    dilationEquiv hL x = L • x := rfl

local notation "dilate[" hL "," Ω "]" =>
  affinePreimage (EuclideanSpace.dilationEquiv (d := d) hL) 0 Ω

/-- The determinant of a scalar dilation is the scale to the spatial dimension. -/
theorem EuclideanSpace.det_dilationEquiv {L : ℝ} (hL : L ≠ 0) :
    LinearMap.det (EuclideanSpace.dilationEquiv (d := d) hL : V →ₗ[ℝ] V) = L ^ d := by
  have h : (dilationEquiv (d := d) hL : V →ₗ[ℝ] V) = L • LinearMap.id := by
    ext x
    rfl
  rw [h, LinearMap.det_smul, finrank_euclideanSpace_fin, LinearMap.det_id, mul_one]

/-- Volume integration in dilated coordinates acquires the reciprocal Jacobian. -/
theorem EuclideanSpace.setIntegral_comp_dilation {Ω : Opens V} {L : ℝ}
    (hL : L ≠ 0) (f : V → ℝ) :
    (∫ x in (dilate[hL,Ω] : Set V), f (L • x)) =
      (|L| ^ d)⁻¹ * ∫ x in (Ω : Set V), f x := by
  have h := setIntegral_comp_affine (μ := (volume : Measure V))
    (dilationEquiv hL) 0 f (Ω : Set V)
  rw [det_dilationEquiv, ENNReal.toReal_ofReal (abs_nonneg _), abs_inv, abs_pow] at h
  change (∫ x in (fun x : V => dilationEquiv (d := d) hL x + 0) ⁻¹' (Ω : Set V), f (L • x)) = _
  simpa only [dilationEquiv_apply, add_zero, smul_eq_mul] using h

/-- Bounded pullback of $H^1$ fields under the Euclidean dilation $x=Lξ$. -/
def SobolevEuclidean.dilationL {Ω : Opens V} {L : ℝ} (hL : L ≠ 0) :
    H[Ω] →L[ℝ] H[dilate[hL,Ω]] :=
  SobolevEuclidean.compDiffeoL (isDiffeoOnWithBoundedJacobian_affine
    (EuclideanSpace.dilationEquiv (d := d) hL) 0 Ω)

/-- The pullback represents the original field evaluated at the dilated coordinates. -/
theorem SobolevEuclidean.fn_dilationL {Ω : Opens V} {L : ℝ}
    (hL : L ≠ 0) (u : H[Ω]) :
    fn (dilationL hL u) =ᵐ[μ[dilate[hL,Ω]]] fun x => fn u (L • x) := by
  unfold dilationL
  have h := fn_compDiffeoL (Ω' := dilate[hL,Ω]) (isDiffeoOnWithBoundedJacobian_affine
    (EuclideanSpace.dilationEquiv (d := d) hL) 0 Ω) u
  simpa only [EuclideanSpace.dilationEquiv_apply, add_zero] using h

set_option maxHeartbeats 2200000 in
-- Compare the partial weak derivative of the pullback with the affine chain rule.
/-- Each weak coordinate derivative of the dilated field acquires the factor $L$. -/
theorem SobolevEuclidean.weakDeriv_dilationL {Ω : Opens V} {L : ℝ}
    (hL : L ≠ 0) (u : H[Ω]) (i : Fin d) :
    (weakDeriv (dilationL hL u) (MultiIndexLE.single i) : V → ℝ) =ᵐ[μ[dilate[hL,Ω]]]
      fun x => L * weakDeriv u (MultiIndexLE.single i) (L • x) := by
  let T := EuclideanSpace.dilationEquiv (d := d) hL
  let Ω' := affinePreimage T 0 Ω
  let f (x : V) := T x + 0
  let v : H[Ω'] := dilationL hL u
  have hfx (x : V) : f x = L • x := by simp [f, T]
  have hv : fn v =ᵐ[μ[Ω']] fun x => fn u (f x) := by
    simpa only [hfx] using fn_dilationL hL u
  obtain ⟨D, hD, _, hDi, _⟩ := exists_hasWeakFDerivOn_fn u
  have hmap := isDiffeoOnWithBoundedJacobian_affine T 0 Ω
  have hcomp := hD.comp_diffeoOn (Ω' := Ω') hmap
  let bᵢ := EuclideanSpace.single i (1 : ℝ)
  have hline₁ := (hcomp : HasWeakIteratedFDerivOn 1 _ _ Ω' volume).lineDeriv ![bᵢ]
  have hline₂ := (SobolevEuclidean.hasWeakIteratedLineDerivOn_fn_single v i).congr_ae hv
    (EventuallyEq.refl _ _)
  have hderiv := (ae_restrict_iff' Ω'.isOpen.measurableSet).2 (hline₂.ae_eq hline₁)
  have hi : (fun x => D (f x) bᵢ) =ᵐ[μ[Ω']] fun x => weakDeriv u (MultiIndexLE.single i) (f x) := by
    have h := hDi i
    rw [EuclideanSpace.basisFun_toBasis_apply] at h
    exact hmap.ae_comp_restrict h
  have hfderiv (x : V) : fderiv ℝ f x = (T : V →L[ℝ] V) := by
    have hf : f = (T : V →L[ℝ] V) := funext fun y => by
      change T y + 0 = T y
      exact add_zero _
    rw [hf]
    exact (T : V →L[ℝ] V).hasFDerivAt.fderiv
  filter_upwards [hderiv, hi] with x hx hxi
  change weakDeriv v (MultiIndexLE.single i) x =
    ((D (f x)).comp (fderiv ℝ f x)) bᵢ at hx
  rw [hx, hfderiv, ContinuousLinearMap.comp_apply,
    show (T : V →L[ℝ] V) bᵢ = L • bᵢ from rfl, map_smul, hxi, hfx, smul_eq_mul]


private def dilationInverseL {Ω : Opens V} {L : ℝ} (hL : L ≠ 0) :
    H[dilate[hL,Ω]] →L[ℝ] H[Ω] :=
  SobolevEuclidean.compDiffeoL (isDiffeoOnWithBoundedJacobian_affine
    (EuclideanSpace.dilationEquiv (d := d) hL) 0 Ω).symm

set_option maxHeartbeats 1800000 in
-- Compose the inverse change of variable on the transported domain.
private theorem dilationInverseL_rightInverse {Ω : Opens V} {L : ℝ} (hL : L ≠ 0) :
    Function.RightInverse (dilationInverseL (Ω := Ω) hL) (SobolevEuclidean.dilationL hL) := by
  let T := EuclideanSpace.dilationEquiv (d := d) hL
  let Ω' := affinePreimage T 0 Ω
  have h := isDiffeoOnWithBoundedJacobian_affine T 0 Ω
  let R : H[Ω'] →L[ℝ] H[Ω] := dilationInverseL hL
  intro v
  apply ext_of_fn_ae_eq
  have g := fn_compDiffeoL h.symm v
  have hg := h.ae_comp_restrict (Ω' := Ω')
    (P := fun x => fn (R v) x = fn v (T.symm (x - 0))) g
  filter_upwards [SobolevEuclidean.fn_dilationL hL (R v), hg] with x hx hR
  change fn (R v) (T x + 0) = _ at hR
  rw [add_zero, sub_zero, T.symm_apply_apply] at hR
  exact hx.trans (by simpa only [T, EuclideanSpace.dilationEquiv_apply] using hR)

/-- Pullback under a nonzero dilation is surjective on the first-order Sobolev fields. -/
theorem SobolevEuclidean.dilationL_surjective {Ω : Opens V} {L : ℝ} (hL : L ≠ 0) :
    Function.Surjective (dilationL (Ω := Ω) hL) :=
  (dilationInverseL_rightInverse hL).surjective

/-- A homogeneous Sobolev boundary condition is preserved under dilation. -/
theorem SobolevEuclidean.dilationL_mem_zero {Ω : Opens V} {L : ℝ} (hL : L ≠ 0)
    {u : H[Ω]} (hu : u ∈ SobolevEuclideanZero d 1 2 Ω) :
    dilationL hL u ∈ SobolevEuclideanZero d 1 2 (dilate[hL,Ω]) :=
  SobolevMultiIndexZero.compDiffeoL_mem ENNReal.ofNat_ne_top
    (isDiffeoOnWithBoundedJacobian_affine (EuclideanSpace.dilationEquiv (d := d) hL) 0 Ω) hu


/-- Every homogeneous test on the dilated domain is pulled back from a
homogeneous test on the original domain. -/
theorem SobolevEuclidean.exists_zero_mem_dilationL_eq {Ω : Opens V} {L : ℝ}
    (hL : L ≠ 0) {v : H[dilate[hL,Ω]]}
    (hv : v ∈ SobolevEuclideanZero d 1 2 (dilate[hL,Ω])) :
    ∃ u : H[Ω], u ∈ SobolevEuclideanZero d 1 2 Ω ∧ dilationL hL u = v := by
  refine ⟨dilationInverseL hL v, ?_, dilationInverseL_rightInverse hL v⟩
  exact SobolevMultiIndexZero.compDiffeoL_mem ENNReal.ofNat_ne_top
    (isDiffeoOnWithBoundedJacobian_affine (EuclideanSpace.dilationEquiv (d := d) hL) 0 Ω).symm hv

end
