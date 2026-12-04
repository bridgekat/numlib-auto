/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Complementarity.KKT.BorderedPositivity
import Numlib.Analysis.Variational.Inequality.Complementarity.KKT.PerturbedInversion
import Numlib.Optimization.Constrained.ConstraintQualification
import Numlib.Optimization.Constrained.VariationalInequality
import Numlib.Optimization.Optimality.Approximate

/-!
# The mixed complementarity representation of KKT stationarity
-/

open Constrained ContinuousLinearMap Matrix Numlib.Optimization Optimization
open scoped InnerProductSpace

namespace Complementarity.KKT

variable {n e ι : Type*} [Fintype n] [Fintype e] [Fintype ι]
local notation "E" => EuclideanSpace ℝ n
local notation "U" => EuclideanSpace ℝ (n ⊕ e)
local notation "V" => EuclideanSpace ℝ ι
local notation "X" => EuclideanSpace ℝ ((n ⊕ e) ⊕ ι)

/-- Pack the primal variable, equality multipliers and inequality multipliers
in the mixed complementarity coordinates. -/
def pack (x : E) (μ : e → ℝ) (l : ι → ℝ) : X :=
  WithLp.toLp 2 (Sum.elim (Sum.elim (WithLp.ofLp x) μ) l)

/-- The original KKT equations are precisely the vanishing residual
of its mixed Fischer–Burmeister formulation. -/
theorem fischerBurmeisterResidual_pack_eq_zero_iff (F : E → E) (h : e → E → ℝ)
    (g : ι → E → ℝ) (x : E) (μ : e → ℝ) (l : ι → ℝ) :
    fischerBurmeisterResidual F h g (pack x μ l) = 0 ↔ IsVIKKTPoint F h g x μ l := by
  rw [isVIKKTPoint_iff, mem_feasible]
  constructor
  · intro hz
    have hL (i : n) : vectorLagrangian F h g x μ l i = 0 :=
      congrArg (fun z : X => z (Sum.inl (Sum.inl i))) hz
    have hh (i : e) : -h i x = 0 := congrArg (fun z : X => z (Sum.inl (Sum.inr i))) hz
    have hg (i : ι) : 0 ≤ l i ∧ 0 ≤ -g i x ∧ l i * -g i x = 0 :=
      fischerBurmeister_eq_zero_iff.mp (congrArg (fun z : X => z (Sum.inr i)) hz)
    exact ⟨⟨fun i => neg_eq_zero.mp (hh i), fun i => neg_nonneg.mp (hg i).2.1⟩,
      by ext i; exact hL i, fun i => (hg i).1,
      fun i => by simpa only [mul_neg, neg_eq_zero] using (hg i).2.2⟩
  · rintro ⟨⟨hh, hg⟩, hL, hl, hc⟩
    ext ((i | i) | i)
    · exact congrArg (fun y : E => y i) hL
    · change -h i x = 0
      rw [hh i, neg_zero]
    · exact fischerBurmeister_eq_zero_iff.mpr
        ⟨hl i, neg_nonneg.mpr (hg i), by
          change l i * -g i x = 0
          rw [mul_neg, hc i, neg_zero]⟩

/-- The Euclidean coordinate rows of the constraint gradients. -/
noncomputable def gradientRows {j : Type*} (g : j → E → ℝ) (x : E) : Matrix j n ℝ :=
  Matrix.of fun i k => gradient (g i) x k

private theorem fderiv_single_eq_gradient [DecidableEq n] (g : E → ℝ) (x : E) (j : n) :
    fderiv ℝ g x (EuclideanSpace.single j 1) = gradient g x j := by
  have h := inner_gradient_left (x := x) (f := g) (y := EuclideanSpace.single j 1)
  simpa only [EuclideanSpace.inner_single_right, RCLike.conj_to_real, one_mul] using h.symm

private noncomputable def primalPart : X →L[ℝ] E :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : n => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i => EuclideanSpace.proj (Sum.inl (Sum.inl i)))

private noncomputable def eqRow (i : e) : X →L[ℝ] ℝ := EuclideanSpace.proj (Sum.inl (Sum.inr i))
private noncomputable def ineqRow (i : ι) : X →L[ℝ] ℝ := EuclideanSpace.proj (Sum.inr i)

private theorem contDiffAt_gradient {g : E → ℝ} {x : E} (hg : ContDiffAt ℝ 2 g x) :
    ContDiffAt ℝ 1 (gradient g) x := by
  change ContDiffAt ℝ 1 ((InnerProductSpace.toDual ℝ E).symm ∘ (fderiv ℝ g)) x
  exact (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp x
    (hg.fderiv_right (by norm_num))

/-- Local C¹/C² regularity of the original data gives local C¹ regularity
of both mixed complementarity fields at the packed triple. -/
theorem contDiffAt_fields_pack {F : E → E} {h : e → E → ℝ} {g : ι → E → ℝ}
    {x : E} (μ : e → ℝ) (l : ι → ℝ)
    (hF : ContDiffAt ℝ 1 F x) (hh : ∀ i, ContDiffAt ℝ 2 (h i) x)
    (hg : ∀ i, ContDiffAt ℝ 2 (g i) x) :
    ContDiffAt ℝ 1 (freeField F h g) (pack x μ l) ∧
      ContDiffAt ℝ 1 (slackField (e := e) g) (pack x μ l) := by
  let z := pack x μ l
  let p : X →L[ℝ] E := primalPart
  have hp : p z = x := rfl
  have hstat : ContDiffAt ℝ 1 (fun w : X =>
      F (p w) + (∑ i, eqRow i w • gradient (h i) (p w)) +
        ∑ i, ineqRow i w • gradient (g i) (p w)) z := by
    refine (((hp.symm ▸ hF).comp z p.contDiff.contDiffAt).add (ContDiffAt.sum fun i _ => ?_)).add
      (ContDiffAt.sum fun i _ => ?_)
    · exact (eqRow (n := n) (ι := ι) i).contDiff.contDiffAt.smul
        (((hp.symm ▸ contDiffAt_gradient (hh i))).comp z p.contDiff.contDiffAt)
    · exact (ineqRow (n := n) (e := e) i).contDiff.contDiffAt.smul
        (((hp.symm ▸ contDiffAt_gradient (hg i))).comp z p.contDiff.contDiffAt)
  refine ⟨(contDiffAt_piLp 2).mpr ?_, (contDiffAt_piLp 2).mpr ?_⟩
  · rintro (i | i)
    · exact (EuclideanSpace.proj i).contDiff.contDiffAt.comp z hstat
    · exact (((hp.symm ▸ hh i).of_le (show (1 : WithTop ℕ∞) ≤ 2 by norm_num)).comp
        z p.contDiff.contDiffAt).neg
  · intro i
    exact (((hp.symm ▸ hg i).of_le (show (1 : WithTop ℕ∞) ≤ 2 by norm_num)).comp
      z p.contDiff.contDiffAt).neg

variable [DecidableEq n] [DecidableEq e] [DecidableEq ι]

private theorem toEuclideanLin_symm_apply_single {j : Type*} [Fintype j] [DecidableEq j]
    (A : EuclideanSpace ℝ j →ₗ[ℝ] EuclideanSpace ℝ j) (i k : j) :
    Matrix.toEuclideanLin.symm A i k = A (EuclideanSpace.single k 1) i := by
  have h := congrArg (fun v : EuclideanSpace ℝ j => v i)
    (LinearMap.congr_fun (Matrix.toEuclideanLin.apply_symm_apply A) (EuclideanSpace.single k 1))
  change ((Matrix.toEuclideanLin.symm A).toEuclideanLin (EuclideanSpace.single k 1)) i = _ at h
  rw [Matrix.toEuclideanLin_apply] at h
  change ((Matrix.toEuclideanLin.symm A) *ᵥ Pi.single k 1) i = _ at h
  rwa [Matrix.mulVec_single_one] at h

/-- The original stationarity system has the saddle Jacobian whose primal
block is the fixed-multiplier Lagrangian derivative and whose off-diagonal
blocks consist of the constraint gradient rows. -/
theorem mixedFieldJacobian_pack {F : E → E} {h : e → E → ℝ} {g : ι → E → ℝ}
    {x : E} (μ : e → ℝ) (l : ι → ℝ)
    (hF : ContDiffAt ℝ 1 F x) (hh : ∀ i, ContDiffAt ℝ 2 (h i) x)
    (hg : ∀ i, ContDiffAt ℝ 2 (g i) x) :
    mixedFieldJacobian (freeField F h g) (slackField g) (pack x μ l) =
      saddleMatrix (Matrix.toEuclideanLin.symm
        (fderiv ℝ (fun y => vectorLagrangian F h g y μ l) x).toLinearMap)
        (gradientRows h x) (gradientRows g x) := by
  let z := pack x μ l
  let p : X →L[ℝ] E := primalPart
  have hp : p z = x := rfl
  let A := fderiv ℝ (fun y => vectorLagrangian F h g y μ l) x
  let P : X →L[ℝ] E := A.comp p +
    (∑ i, (eqRow i).smulRight (gradient (h i) x)) +
      ∑ i, (ineqRow i).smulRight (gradient (g i) x)
  have hA : A = fderiv ℝ F x +
      (∑ i, μ i • hessianOperator (h i) x) + ∑ i, l i • hessianOperator (g i) x :=
    ((hF.differentiableAt one_ne_zero).hasFDerivAt.add
      (HasFDerivAt.fun_sum fun i _ => (hasFDerivAt_gradient_hessianOperator (hh i)).const_smul
        (μ i)) |>.add
      (HasFDerivAt.fun_sum fun i _ => (hasFDerivAt_gradient_hessianOperator (hg i)).const_smul
        (l i))).fderiv
  have hstat : HasFDerivAt (fun w : X => F (p w) +
      (∑ i, eqRow i w • gradient (h i) (p w)) +
      ∑ i, ineqRow i w • gradient (g i) (p w)) P z := by
    have hF' := (hp.symm ▸ (hF.differentiableAt one_ne_zero).hasFDerivAt).comp z p.hasFDerivAt
    have hE (i : e) := (eqRow i).hasFDerivAt.smul
      ((hp.symm ▸ hasFDerivAt_gradient_hessianOperator (hh i)).comp z p.hasFDerivAt)
    have hI (i : ι) := (ineqRow i).hasFDerivAt.smul
      ((hp.symm ▸ hasFDerivAt_gradient_hessianOperator (hg i)).comp z p.hasFDerivAt)
    refine ((hF'.add (HasFDerivAt.fun_sum fun i _ => hE i)).add
      (HasFDerivAt.fun_sum fun i _ => hI i)).congr_fderiv ?_
    ext1 v
    have he (i : e) : eqRow i z = μ i := rfl
    have hi (i : ι) : ineqRow i z = l i := rfl
    simp only [P, hA, hp, he, hi, add_apply, ContinuousLinearMap.comp_apply, sum_apply, smul_apply,
      smulRight_apply, Finset.sum_add_distrib, Function.comp_apply]
    abel
  obtain ⟨hGD, hHD⟩ := contDiffAt_fields_pack μ l hF hh hg
  have hG₁ (i : n) (v : X) :
      EuclideanSpace.proj (Sum.inl i) (fderiv ℝ (freeField F h g) z v) = P v i := by
    have hleft := ((EuclideanSpace.proj (Sum.inl i) : U →L[ℝ] ℝ).hasFDerivAt.comp z
      (hGD.differentiableAt one_ne_zero).hasFDerivAt)
    have hright := (EuclideanSpace.proj i).hasFDerivAt.comp z hstat
    exact congrArg (fun T : X →L[ℝ] ℝ => T v) (hleft.unique hright)
  have hG₂ (i : e) (v : X) : (EuclideanSpace.proj (Sum.inr i)) (fderiv ℝ (freeField F h g) z v) =
      -fderiv ℝ (h i) x (p v) := by
    have hleft := ((EuclideanSpace.proj (Sum.inr i) : U →L[ℝ] ℝ).hasFDerivAt.comp z
      (hGD.differentiableAt one_ne_zero).hasFDerivAt)
    have hh' := hp.symm ▸ ((hh i).differentiableAt (by norm_num)).hasFDerivAt
    have hright := (hh'.comp z p.hasFDerivAt).neg
    exact congrArg (fun T : X →L[ℝ] ℝ => T v) (hleft.unique hright)
  have hH (i : ι) (v : X) :
      EuclideanSpace.proj i (fderiv ℝ (slackField g) z v) = -fderiv ℝ (g i) x (p v) := by
    have hleft := ((EuclideanSpace.proj i : V →L[ℝ] ℝ).hasFDerivAt.comp z
      (hHD.differentiableAt one_ne_zero).hasFDerivAt)
    have hg' := hp.symm ▸ ((hg i).differentiableAt (by norm_num)).hasFDerivAt
    have hright := (hg'.comp z p.hasFDerivAt).neg
    exact congrArg (fun T : X →L[ℝ] ℝ => T v) (hleft.unique hright)
  have hp₁ (j : n) : p (EuclideanSpace.single (Sum.inl (Sum.inl j)) 1) =
      EuclideanSpace.single j 1 := by
    ext i
    change EuclideanSpace.single (Sum.inl (Sum.inl j)) (1 : ℝ) (Sum.inl (Sum.inl i)) = _
    simp [EuclideanSpace.single, PiLp.single_apply]
  have hp₂ (j : e) : p (EuclideanSpace.single (Sum.inl (Sum.inr j)) 1) = 0 := by
    ext i
    change (EuclideanSpace.single (Sum.inl (Sum.inr j)) (1 : ℝ) : X) (Sum.inl (Sum.inl i)) = _
    simp [EuclideanSpace.single]
  have hp₃ (j : ι) : p (EuclideanSpace.single (Sum.inr j) 1) = 0 := by
    ext i
    change (EuclideanSpace.single (Sum.inr j) (1 : ℝ) : X) (Sum.inl (Sum.inl i)) = _
    simp [EuclideanSpace.single]
  ext i j
  rw [mixedFieldJacobian, toEuclideanLin_symm_apply_single, ← show z = pack x μ l from rfl,
    coe_coe, assembleResidualRows_apply]
  rcases i with (i | i) | i <;> rcases j with (j | j) | j
  · rw [Sum.elim_inl, ContinuousLinearMap.comp_apply, hG₁]
    change P (EuclideanSpace.single (Sum.inl (Sum.inl j)) 1) i =
      Matrix.toEuclideanLin.symm A.toLinearMap i j
    rw [toEuclideanLin_symm_apply_single]
    simp [P, eqRow, ineqRow, hp₁, EuclideanSpace.single]
  · rw [Sum.elim_inl, ContinuousLinearMap.comp_apply, hG₁]
    change P (EuclideanSpace.single (Sum.inl (Sum.inr j)) 1) i = gradient (h j) x i
    simp [P, eqRow, ineqRow, hp₂, EuclideanSpace.single, PiLp.single_apply, Finset.sum_ite_eq']
  · rw [Sum.elim_inl, ContinuousLinearMap.comp_apply, hG₁]
    change P (EuclideanSpace.single (Sum.inr j) 1) i = gradient (g j) x i
    simp [P, eqRow, ineqRow, hp₃, EuclideanSpace.single, PiLp.single_apply, Finset.sum_ite_eq']
  · rw [Sum.elim_inl, ContinuousLinearMap.comp_apply, hG₂, hp₁,
      fderiv_single_eq_gradient]
    rfl
  · rw [Sum.elim_inl, ContinuousLinearMap.comp_apply, hG₂, hp₂, map_zero, neg_zero]
    rfl
  · rw [Sum.elim_inl, ContinuousLinearMap.comp_apply, hG₂, hp₃, map_zero, neg_zero]
    rfl
  · rw [Sum.elim_inr, ContinuousLinearMap.comp_apply, hH, hp₁,
      fderiv_single_eq_gradient]
    rfl
  · rw [Sum.elim_inr, ContinuousLinearMap.comp_apply, hH, hp₂, map_zero, neg_zero]
    rfl
  · rw [Sum.elim_inr, ContinuousLinearMap.comp_apply, hH, hp₃, map_zero, neg_zero]
    rfl

omit [DecidableEq n] [DecidableEq e] in
/-- The selected constraint gradient rows are linearly independent exactly
when LICQ holds at the KKT triple. -/
theorem linearIndependent_constraintRows_iff_isLICQPoint
    {F : E → E} {h : e → E → ℝ} {g : ι → E → ℝ} {x : E} {μ : e → ℝ} {l : ι → ℝ}
    (hz : IsVIKKTPoint F h g x μ l) :
    LinearIndependent ℝ ((constraintRows (gradientRows h x) (gradientRows g x)
      (positive (fun i => g i x) l ∪ biactive (fun i => g i x) l)).row) ↔
      IsLICQPoint h g x := by
  classical
  let S := positive (fun i => g i x) l ∪ biactive (fun i => g i x) l
  have hs (i : ι) : i ∈ S ↔ g i x = 0 := by
    simp only [S, Finset.mem_union, positive, biactive, Finset.mem_filter, Finset.mem_univ,
      true_and, ← and_or_left]
    exact ⟨And.left, fun hi => ⟨hi, (hz.nonneg i).lt_or_eq'⟩⟩
  let equiv : S ≃ activeSet g x := Equiv.subtypeEquiv (Equiv.refl ι) hs
  rw [IsLICQPoint, and_iff_right hz.mem_feasible]
  have hrow : (constraintRows (gradientRows h x) (gradientRows g x) S).row =
      (WithLp.linearEquiv 2 ℝ (n → ℝ)) ∘ (activeGradientFamily h g x) ∘
        (Equiv.sumCongr (Equiv.refl e) equiv) := by
    funext i j
    rcases i with i | i <;> rfl
  rw [hrow, ← Function.comp_assoc]
  exact (linearIndependent_equiv _).trans
    ((WithLp.linearEquiv 2 ℝ (n → ℝ)).toLinearMap.linearIndependent_iff
      (LinearMap.ker_eq_bot.mpr (WithLp.linearEquiv 2 ℝ (n → ℝ)).injective))

end Complementarity.KKT
