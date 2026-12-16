/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Complementarity.Merit.RowwiseModels
import Numlib.Analysis.Calculus.FDeriv.Semismooth.Products
import Numlib.Optimization.FischerBurmeister.Differential
import Mathlib.Analysis.Normed.Operator.Prod

/-!
# Fischer–Burmeister residuals for mixed complementarity
-/

open ContinuousLinearMap Filter InnerProductSpace Numlib.Optimization Set Topology
open scoped NNReal

namespace Complementarity

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

local notation "X" => EuclideanSpace ℝ (ι ⊕ κ)
local notation "U" => EuclideanSpace ℝ ι
local notation "V" => EuclideanSpace ℝ κ
local notation "Pair" => ℝ × ℝ
local notation "Row" => Pair →L[ℝ] ℝ

/-- One constrained input pair of a mixed residual. -/
def mixedResidualCoordinate (H : X → V) (i : κ) (x : X) : Pair := (x (Sum.inr i), H x i)

private theorem contDiff_mixedResidualCoordinate {H : X → V} (hH : ContDiff ℝ 1 H) (i : κ) :
    ContDiff ℝ 1 (mixedResidualCoordinate H i) :=
  (EuclideanSpace.proj (Sum.inr i)).contDiff.prodMk ((EuclideanSpace.proj i).contDiff.comp hH)

/-- A mixed Fischer–Burmeister residual uses the free equations and the
scalar Fischer–Burmeister functions on the constrained pairs. -/
noncomputable def mixedFischerBurmeisterResidual (G : X → U) (H : X → V) (x : X) : X :=
  WithLp.toLp 2 (Sum.elim (fun i ↦ G x i) (fun i ↦ fischerBurmeister (x (Sum.inr i)) (H x i)))

/-- The squared-residual merit of the mixed equations. -/
noncomputable def mixedFischerBurmeisterMerit (G : X → U) (H : X → V) (x : X) : ℝ :=
  ‖mixedFischerBurmeisterResidual G H x‖ ^ 2 / 2

private theorem mixedMerit_eq_sum (G : X → U) (H : X → V) (x : X) :
    mixedFischerBurmeisterMerit G H x =
      (∑ i, G x i ^ 2 / 2) + ∑ i, fischerBurmeister (x (Sum.inr i)) (H x i) ^ 2 / 2 := by
  rw [mixedFischerBurmeisterMerit, EuclideanSpace.real_norm_sq_eq, Finset.sum_div,
    Fintype.sum_sum_type]
  rfl

/-- The linear mixed models take the ordinary derivative in each free row
and compose an independently chosen scalar model with each constrained pair. -/
def mixedResidualNewtonModels (T : Pair → Set Row) (G : X → U) (H : X → V) (x : X) :
    Set (X →L[ℝ] X) :=
  {A | ∃ J : κ → Row, (∀ i, J i ∈ T (mixedResidualCoordinate H i x)) ∧
    (∀ i w, A w (Sum.inl i) = fderiv ℝ G x w i) ∧
    ∀ i w, A w (Sum.inr i) = J i (w (Sum.inr i), fderiv ℝ H x w i)}

/-- The mixed squared-residual merit is continuously differentiable. -/
theorem contDiff_mixedFischerBurmeisterMerit {G : X → U} {H : X → V}
    (hG : ContDiff ℝ 1 G) (hH : ContDiff ℝ 1 H) :
    ContDiff ℝ 1 (mixedFischerBurmeisterMerit G H) := by
  rw [funext (mixedMerit_eq_sum G H)]
  apply ContDiff.add
  · refine ContDiff.sum fun i _ ↦ ?_
    exact (((EuclideanSpace.proj i).contDiff.comp hG).pow 2).div_const _
  · refine ContDiff.sum fun i _ ↦ ?_
    exact (contDiff_fischerBurmeister_sq.comp (contDiff_mixedResidualCoordinate hH i)).div_const _

/-- The mixed Fischer–Burmeister residual is semismooth for continuously
differentiable fields. -/
theorem isSemismoothAt_mixedFischerBurmeisterResidual {G : X → U} {H : X → V}
    (hG : ContDiff ℝ 1 G) (hH : ContDiff ℝ 1 H) (x : X) :
    IsSemismoothAt (mixedFischerBurmeisterResidual G H) x := by
  let L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι ⊕ κ ↦ ℝ)).symm.toContinuousLinearMap
  let R (z : X) (i : ι ⊕ κ) : ℝ :=
    Sum.elim (fun i ↦ G z i) (fun i ↦ fischerBurmeister (z (Sum.inr i)) (H z i)) i
  have hR : IsSemismoothAt R x := by
    refine IsSemismoothAt.pi fun i ↦ ?_
    cases i with
    | inl i => exact ((EuclideanSpace.proj i).contDiff.comp hG).contDiffAt.isSemismoothAt
    | inr i =>
      have hFB := isStronglySemismoothAt_fischerBurmeister (mixedResidualCoordinate H i x)
      exact hFB.isSemismoothAt.comp
        (contDiff_mixedResidualCoordinate hH i).contDiffAt.isSemismoothAt
  exact (L.contDiff.contDiffAt.isSemismoothAt (a := R x)).comp hR

private theorem contDiffAt_strong_of_lipschitz_fderiv {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] {F : X → Y} {K : ℝ≥0} (hF : ContDiff ℝ 1 F)
    (hLip : LipschitzWith K (fderiv ℝ F)) (x : X) : IsStronglySemismoothAt F x :=
  hF.contDiffAt.isStronglySemismoothAt_of_lipschitzOnWith_fderiv univ_mem hLip.lipschitzOnWith

/-- Lipschitz field derivatives give strong semismoothness of the mixed residual. -/
theorem isStronglySemismoothAt_mixedFischerBurmeisterResidual {G : X → U} {H : X → V}
    {K₁ K₂ : ℝ≥0} (hG : ContDiff ℝ 1 G) (hH : ContDiff ℝ 1 H)
    (hG' : LipschitzWith K₁ (fderiv ℝ G)) (hH' : LipschitzWith K₂ (fderiv ℝ H)) (x : X) :
    IsStronglySemismoothAt (mixedFischerBurmeisterResidual G H) x := by
  let L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι ⊕ κ ↦ ℝ)).symm.toContinuousLinearMap
  let R (z : X) (i : ι ⊕ κ) : ℝ :=
    Sum.elim (fun i ↦ G z i) (fun i ↦ fischerBurmeister (z (Sum.inr i)) (H z i)) i
  have hR : IsStronglySemismoothAt R x := by
    refine IsStronglySemismoothAt.pi fun i ↦ ?_
    have hGx := contDiffAt_strong_of_lipschitz_fderiv hG hG' x
    have hHx := contDiffAt_strong_of_lipschitz_fderiv hH hH' x
    cases i with
    | inl i => exact ((EuclideanSpace.proj i).isStronglySemismoothAt (G x)).comp hGx
    | inr i =>
      have hHi : IsStronglySemismoothAt (fun z : X ↦ H z i) x :=
        IsStronglySemismoothAt.comp (g := ⇑(EuclideanSpace.proj i : V →L[ℝ] ℝ)) (f := H)
          (a := x) ((EuclideanSpace.proj i).isStronglySemismoothAt (H x)) hHx
      have hP : IsStronglySemismoothAt (fun z : X ↦ z (Sum.inr i)) x :=
        ContinuousLinearMap.isStronglySemismoothAt
          (EuclideanSpace.proj (Sum.inr i) : X →L[ℝ] ℝ) x
      have hPair : IsStronglySemismoothAt (mixedResidualCoordinate H i) x :=
        IsStronglySemismoothAt.prodMk (f := fun z : X ↦ z (Sum.inr i))
          (g := fun z : X ↦ H z i) (a := x) hP hHi
      exact IsStronglySemismoothAt.comp (g := fun q : ℝ × ℝ ↦ fischerBurmeister q.1 q.2)
        (f := mixedResidualCoordinate H i) (a := x)
        (isStronglySemismoothAt_fischerBurmeister (mixedResidualCoordinate H i x)) hPair
  exact IsStronglySemismoothAt.comp (g := ⇑L) (f := R) (a := x) (L.isStronglySemismoothAt (R x)) hR

private theorem hasFDerivAt_FB_halfSq_of_clarke {p : Pair} {J : Row}
    (hJ : J ∈ clarkeJacobianWithin (fun z : Pair ↦ fischerBurmeister z.1 z.2) univ p) :
    HasFDerivAt (fun z : Pair ↦ fischerBurmeister z.1 z.2 ^ 2 / 2)
      (fischerBurmeister p.1 p.2 • J) p := by
  obtain ⟨_, hL⟩ := exists_lipschitzWith_fischerBurmeister
  by_cases hp : fischerBurmeister p.1 p.2 = 0
  · have hd := (hL.locallyLipschitz.hasFDerivAt_sq_of_eq_zero hp).const_mul (1 / 2 : ℝ)
    convert hd using 1
    · funext y
      ring
    · simp [hp]
  · have hp₀ : p ≠ 0 := fun he ↦ hp (by simp [he, fischerBurmeister])
    have hSmooth := contDiffAt_fischerBurmeister (n := 1) hp₀
    rw [hSmooth.clarkeJacobianWithin_eq_singleton (mem_univ p), mem_singleton_iff] at hJ
    have hd := ((hSmooth.differentiableAt one_ne_zero).hasFDerivAt.pow 2).const_mul (1 / 2 : ℝ)
    rw [hJ]
    convert hd using 1
    · funext y
      ring
    · apply ContinuousLinearMap.ext
      intro y
      simp [smul_eq_mul]
      ring

set_option linter.unusedFintypeInType false in
/-- The derivative of the constrained input pair uses the coordinate projection
and the field derivative. -/
theorem hasFDerivAt_mixedResidualCoordinate {H : X → V} {x : X}
    (hH : DifferentiableAt ℝ H x) (i : κ) :
    HasFDerivAt (mixedResidualCoordinate H i)
      ((EuclideanSpace.proj (Sum.inr i)).prod ((EuclideanSpace.proj i).comp (fderiv ℝ H x))) x :=
  (EuclideanSpace.proj (Sum.inr i)).hasFDerivAt.prodMk
    ((EuclideanSpace.proj i).hasFDerivAt.comp x hH.hasFDerivAt)

/-- Every mixed rowwise Clarke model gives the adjoint formula for the
merit gradient. -/
theorem gradient_mixedFischerBurmeisterMerit_eq_adjoint {G : X → U} {H : X → V}
    {T : Pair → Set Row} {x : X} {A : X →L[ℝ] X}
    (hG : DifferentiableAt ℝ G x) (hH : DifferentiableAt ℝ H x)
    (hT : ∀ p, T p ⊆
      clarkeJacobianWithin (fun z : Pair ↦ fischerBurmeister z.1 z.2) univ p)
    (hA : A ∈ mixedResidualNewtonModels T G H x) :
    gradient (mixedFischerBurmeisterMerit G H) x =
      A.adjoint (mixedFischerBurmeisterResidual G H x) := by
  classical
  obtain ⟨J, hJ, hGl, hHr⟩ := hA
  let A₁ (i : ι) := G x i • ((EuclideanSpace.proj i).comp (fderiv ℝ G x))
  let A₂ (i : κ) := (fischerBurmeister (x (Sum.inr i)) (H x i) • J i).comp
    ((EuclideanSpace.proj (Sum.inr i)).prod ((EuclideanSpace.proj i).comp (fderiv ℝ H x)))
  have h₁ (i : ι) : HasFDerivAt (fun x ↦ G x i ^ 2 / 2) (A₁ i) x := by
    have hd := (((EuclideanSpace.proj i).hasFDerivAt.comp x hG.hasFDerivAt).pow 2).const_mul
      (1 / 2 : ℝ)
    convert hd using 1
    · funext y
      change G y i ^ 2 / 2 = (1 / 2 : ℝ) * G y i ^ 2
      ring
    · apply ContinuousLinearMap.ext
      intro y
      simp [A₁, smul_eq_mul]
      ring
  have h₂ (i : κ) :
      HasFDerivAt (fun x ↦ fischerBurmeister (x (Sum.inr i)) (H x i) ^ 2 / 2) (A₂ i) x :=
    (hasFDerivAt_FB_halfSq_of_clarke (hT _ (hJ i))).comp x
      (hasFDerivAt_mixedResidualCoordinate hH i)
  have hd : HasFDerivAt (mixedFischerBurmeisterMerit G H) ((∑ i, A₁ i) + ∑ i, A₂ i) x := by
    have hf := (HasFDerivAt.sum (u := Finset.univ) fun i _ ↦ h₁ i).add
      (HasFDerivAt.sum (u := Finset.univ) fun i _ ↦ h₂ i)
    rw [funext (mixedMerit_eq_sum G H)]
    convert hf using 1
    funext y
    simp only [Pi.add_apply, Finset.sum_apply]
  refine (ext_iff_inner_right (𝕜 := ℝ)).mpr fun w ↦ ?_
  rw [inner_gradient_left, ContinuousLinearMap.adjoint_inner_left, hd.fderiv,
    add_apply, sum_apply, sum_apply, PiLp.inner_apply, Fintype.sum_sum_type]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    simp [A₁, mixedFischerBurmeisterResidual, RCLike.inner_apply, hGl, smul_eq_mul, mul_comm]
  · apply Finset.sum_congr rfl
    intro i _
    simp [A₂, mixedFischerBurmeisterResidual, RCLike.inner_apply, hHr, smul_eq_mul, mul_comm]

end Complementarity
