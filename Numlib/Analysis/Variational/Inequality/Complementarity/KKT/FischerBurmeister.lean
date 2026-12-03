/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Calculus.FDeriv.Smoothing.Basic
import Numlib.Analysis.Variational.Inequality.Complementarity.Merit.MixedNewton
import Numlib.Optimization.FischerBurmeister.Clarke

/-!
# The Fischer–Burmeister residual of a KKT system
-/

open InnerProductSpace Numlib.Optimization Set

namespace Complementarity.KKT

variable {κ ι : Type*} [Fintype κ] [Fintype ι]

local notation "X" => EuclideanSpace ℝ (κ ⊕ ι)
local notation "U" => EuclideanSpace ℝ κ
local notation "V" => EuclideanSpace ℝ ι

/-- The row family uses ordinary derivatives in the free rows and admissible
Fischer–Burmeister coefficients for the complementarity rows. -/
def fischerBurmeisterModels (G : X → U) (H : X → V) (x : X) : Set (X →L[ℝ] X) :=
  {A | ∃ w : ι → ℝ × ℝ,
    (∀ i, IsFischerBurmeisterWeights (x (Sum.inr i), H x i) (w i)) ∧
    (∀ i v, A v (Sum.inl i) = fderiv ℝ G x v i) ∧
    ∀ i v, A v (Sum.inr i) = (w i).1 * v (Sum.inr i) + (w i).2 * fderiv ℝ H x v i}

/-- Every mixed Fischer–Burmeister Clarke Jacobian has the shifted-disk coefficient
form. -/
theorem clarkeJacobianWithin_subset_fischerBurmeisterModels {G : X → U} {H : X → V}
    (hG : ContDiff ℝ 1 G) (hH : ContDiff ℝ 1 H) {D : Set X} {x : X} (hx : x ∈ D) :
    clarkeJacobianWithin (mixedFischerBurmeisterResidual G H) D x ⊆
      fischerBurmeisterModels G H x := by
  intro A hA
  have hRow := clarkeJacobianWithin_subset_componentwiseClarkeJacobianWithin hA
  have hFree (i : κ) (v : X) : A v (Sum.inl i) = fderiv ℝ G x v i := by
    let L : U →L[ℝ] ℝ := EuclideanSpace.proj i
    have hC : ContDiffAt ℝ 1 (fun y => G y i) x := (L.contDiff.comp hG).contDiffAt
    have hD := hRow (Sum.inl i)
    change (EuclideanSpace.proj (Sum.inl i)).comp A ∈
      clarkeJacobianWithin (fun y => G y i) D x at hD
    rw [hC.clarkeJacobianWithin_eq_singleton hx, mem_singleton_iff] at hD
    change _ = fderiv ℝ (L ∘ G) x at hD
    rw [(L.hasFDerivAt.comp x (hG.differentiable one_ne_zero x).hasFDerivAt).fderiv] at hD
    exact congrArg (fun B : X →L[ℝ] ℝ => B v) hD
  have hComp (i : ι) : ∃ w, IsFischerBurmeisterWeights (x (Sum.inr i), H x i) w ∧
      ∀ v, A v (Sum.inr i) = w.1 * v (Sum.inr i) + w.2 * fderiv ℝ H x v i := by
    let p := mixedResidualCoordinate H i
    have hp : ContDiff ℝ 1 p :=
      (EuclideanSpace.proj (Sum.inr i)).contDiff.prodMk ((EuclideanSpace.proj i).contDiff.comp hH)
    have hD := hRow (Sum.inr i)
    change (EuclideanSpace.proj (Sum.inr i)).comp A ∈
      clarkeJacobianWithin ((fun q : ℝ × ℝ => fischerBurmeister q.1 q.2) ∘ p) D x at hD
    obtain ⟨w, hw, he⟩ := clarkeJacobianWithin_fischerBurmeister_comp_subset hp hD
    refine ⟨w, hw, fun v => ?_⟩
    have hEval := congrArg (fun B : X →L[ℝ] ℝ => B v) he
    rw [(hasFDerivAt_mixedResidualCoordinate (hH.differentiable one_ne_zero x) i).fderiv] at hEval
    exact hEval
  choose w hw he using hComp
  exact ⟨w, hw, hFree, he⟩

/-- The full coefficient family is a linear Newton approximation of the residual. -/
theorem isLinearApproximationAt_fischerBurmeisterModels {G : X → U} {H : X → V}
    (hG : ContDiff ℝ 1 G) (hH : ContDiff ℝ 1 H) (x : X) :
    Newton.IsLinearApproximationAt (mixedFischerBurmeisterResidual G H)
      (fischerBurmeisterModels G H) x := by
  let T := clarkeJacobianWithin (fun p : ℝ × ℝ => fischerBurmeister p.1 p.2) univ
  have hEq (z : X) : fischerBurmeisterModels G H z = mixedResidualNewtonModels T G H z := by
    ext A
    constructor
    · rintro ⟨w, hw, hfree, hcomp⟩
      exact ⟨fun i => fischerBurmeisterLinear (w i),
        fun i => fischerBurmeisterLinear_mem_clarkeJacobianWithin (hw i), hfree, hcomp⟩
    · rintro ⟨J, hJ, hfree, hcomp⟩
      have h (i : ι) := clarkeJacobianWithin_fischerBurmeister_subset (hJ i)
      choose w hw hE using h
      refine ⟨w, hw, hfree, fun i v => ?_⟩
      rw [hcomp i v, hE i]
      rfl
  rw [funext hEq]
  exact isLinearApproximationAt_mixedResidualNewtonModels hG hH
    isLinearApproximationAt_fischerBurmeister_clarke

variable {n e : Type*} [Fintype n] [Fintype e]

local notation "E" => EuclideanSpace ℝ n
local notation "KKTVector" => EuclideanSpace ℝ ((n ⊕ e) ⊕ ι)
local notation "FreeVector" => EuclideanSpace ℝ (n ⊕ e)

private noncomputable def coordinateRestriction {j k : Type*} [Fintype j] [Fintype k]
    (f : j → k) : EuclideanSpace ℝ k →L[ℝ] EuclideanSpace ℝ j :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : j => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i => EuclideanSpace.proj (f i))

private noncomputable def primal : KKTVector →L[ℝ] E :=
  coordinateRestriction fun i => Sum.inl (Sum.inl i)

private noncomputable def equalityMultiplier : KKTVector →L[ℝ] EuclideanSpace ℝ e :=
  coordinateRestriction fun i => Sum.inl (Sum.inr i)

/-- The field and the two sets of multiplier-weighted constraint gradients. -/
noncomputable def lagrangian (F : E → E) (h : e → E → ℝ) (g : ι → E → ℝ) (x : E)
    (mu : EuclideanSpace ℝ e) (l : V) : E :=
  F x + (∑ i, mu i • gradient (h i) x) + ∑ i, l i • gradient (g i) x

/-- The KKT free equations consist of the Lagrangian and the negative equality function. -/
noncomputable def freeField (F : E → E) (h : e → E → ℝ) (g : ι → E → ℝ)
    (z : KKTVector) : FreeVector :=
  WithLp.toLp 2 (Sum.elim
    (fun i => lagrangian F h g (primal z) (equalityMultiplier z)
      (coordinateRestriction Sum.inr z) i)
    (fun j => -h j (primal z)))

/-- The KKT constrained field consists of the inequality slacks. -/
noncomputable def slackField (g : ι → E → ℝ) (z : KKTVector) : V :=
  WithLp.toLp 2 (fun i => -g i (primal (n := n) (e := e) z))

/-- The Fischer–Burmeister residual of the original KKT equations. -/
noncomputable def fischerBurmeisterResidual (F : E → E) (h : e → E → ℝ) (g : ι → E → ℝ)
    (z : KKTVector) : KKTVector :=
  mixedFischerBurmeisterResidual (freeField F h g) (slackField g) z

private theorem contDiff_gradient_of_two {f : E → ℝ} (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 1 (gradient f) := by
  change ContDiff ℝ 1 ((InnerProductSpace.toDual ℝ E).symm ∘ (fderiv ℝ f))
  exact (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.contDiff.comp
    (hf.fderiv_right (by norm_num))

/-- The free KKT equations are continuously differentiable for a C¹ field
and C² equality and inequality constraints. -/
theorem contDiff_freeField {F : E → E} {h : e → E → ℝ} {g : ι → E → ℝ}
    (hF : ContDiff ℝ 1 F) (hh : ∀ i, ContDiff ℝ 2 (h i)) (hg : ∀ i, ContDiff ℝ 2 (g i)) :
    ContDiff ℝ 1 (freeField F h g) := by
  apply (contDiff_piLp 2).mpr
  intro i
  cases i with
  | inr i =>
    let p : KKTVector →L[ℝ] E := primal
    have hh₁ : ContDiff ℝ 1 (h i) := (hh i).of_le (by norm_num)
    exact (hh₁.comp p.contDiff).neg
  | inl i =>
    let p : KKTVector →L[ℝ] E := primal
    let m : KKTVector →L[ℝ] EuclideanSpace ℝ e := equalityMultiplier
    let l : KKTVector →L[ℝ] V := coordinateRestriction Sum.inr
    have hm (j : e) : ContDiff ℝ 1 (fun z => (m z j) • gradient (h j) (p z)) :=
      ((EuclideanSpace.proj j).contDiff.comp m.contDiff).smul
        ((contDiff_gradient_of_two (hh j)).comp p.contDiff)
    have hl (j : ι) : ContDiff ℝ 1 (fun z => (l z j) • gradient (g j) (p z)) :=
      ((EuclideanSpace.proj j).contDiff.comp l.contDiff).smul
        ((contDiff_gradient_of_two (hg j)).comp p.contDiff)
    have hm' := ContDiff.sum (s := Finset.univ) fun j _ => hm j
    have hl' := ContDiff.sum (s := Finset.univ) fun j _ => hl j
    exact (EuclideanSpace.proj i).contDiff.comp (((hF.comp p.contDiff).add hm').add hl')

/-- Continuously differentiable constraints give a continuously differentiable slack field. -/
theorem contDiff_slackField {g : ι → E → ℝ} (hg : ∀ i, ContDiff ℝ 1 (g i)) :
    ContDiff ℝ 1 (slackField (e := e) g) := by
  apply (contDiff_piLp 2).mpr
  intro i
  let p : KKTVector →L[ℝ] E := primal
  exact ((hg i).comp p.contDiff).neg

end Complementarity.KKT
