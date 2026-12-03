/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Complementarity.KKT.FischerBurmeister
import Numlib.Optimization.Constrained.VariationalInequality

/-!
# The Fischer–Burmeister merit of a KKT system
-/

open InnerProductSpace Numlib.Optimization Set

namespace Complementarity.KKT

variable {n e m : Type*} [Fintype n] [Fintype e] [Fintype m]

local notation "E" => EuclideanSpace ℝ n
local notation "M" => EuclideanSpace ℝ e
local notation "V" => EuclideanSpace ℝ m
local notation "X" => EuclideanSpace ℝ ((n ⊕ e) ⊕ m)

variable {F : EuclideanSpace ℝ n → EuclideanSpace ℝ n}
  {h : e → EuclideanSpace ℝ n → ℝ} {g : m → EuclideanSpace ℝ n → ℝ}

/-- Half the squared norm of the Fischer–Burmeister residual of a KKT system. -/
noncomputable def fischerBurmeisterMerit (F : E → E) (h : e → E → ℝ) (g : m → E → ℝ) :
    X → ℝ :=
  mixedFischerBurmeisterMerit (freeField F h g) (slackField g)

/-- Under the usual smoothness assumptions the KKT Fischer–Burmeister merit is C¹. -/
theorem contDiff_fischerBurmeisterMerit (hF : ContDiff ℝ 1 F)
    (hh : ∀ j, ContDiff ℝ 2 (h j)) (hg : ∀ i, ContDiff ℝ 2 (g i)) :
    ContDiff ℝ 1 (fischerBurmeisterMerit F h g) :=
  contDiff_mixedFischerBurmeisterMerit (contDiff_freeField hF hh hg)
    (contDiff_slackField fun i ↦ (hg i).of_le (by norm_num))

/-- Every admissible Fischer–Burmeister row model gives the adjoint expression
for the merit gradient. -/
theorem gradient_fischerBurmeisterMerit_eq_adjoint_of_model (hF : ContDiff ℝ 1 F)
    (hh : ∀ j, ContDiff ℝ 2 (h j)) (hg : ∀ i, ContDiff ℝ 2 (g i)) {z : X} {A : X →L[ℝ] X}
    (hA : A ∈ fischerBurmeisterModels (freeField F h g) (slackField g) z) :
    gradient (fischerBurmeisterMerit F h g) z = A.adjoint (fischerBurmeisterResidual F h g z) := by
  obtain ⟨w, hw, hfree, hcomp⟩ := hA
  refine gradient_mixedFischerBurmeisterMerit_eq_adjoint
    ((contDiff_freeField hF hh hg).differentiable one_ne_zero z)
    ((contDiff_slackField fun i ↦ (hg i).of_le (by norm_num)).differentiable one_ne_zero z)
    (fun _ ↦ subset_rfl) ?_
  exact ⟨fun i ↦ fischerBurmeisterLinear (w i),
    fun i ↦ fischerBurmeisterLinear_mem_clarkeJacobianWithin (hw i), hfree, hcomp⟩

/-- Every Clarke Jacobian of the KKT residual gives the adjoint expression
for the merit gradient. -/
theorem gradient_fischerBurmeisterMerit_eq_adjoint_of_clarke (hF : ContDiff ℝ 1 F)
    (hh : ∀ j, ContDiff ℝ 2 (h j)) (hg : ∀ i, ContDiff ℝ 2 (g i)) {z : X} {A : X →L[ℝ] X}
    (hA : A ∈ clarkeJacobianWithin (fischerBurmeisterResidual F h g) univ z) :
    gradient (fischerBurmeisterMerit F h g) z = A.adjoint (fischerBurmeisterResidual F h g z) :=
  gradient_fischerBurmeisterMerit_eq_adjoint_of_model hF hh hg
    (clarkeJacobianWithin_subset_fischerBurmeisterModels (contDiff_freeField hF hh hg)
      (contDiff_slackField fun i ↦ (hg i).of_le (by norm_num)) (mem_univ z) hA)

omit [Fintype n] [Fintype e] [Fintype m] in
/-- Join the three coordinate blocks of a KKT triple. -/
def triple (x : E) (μ : M) (lam : V) : X :=
  WithLp.toLp 2 (Sum.elim (Sum.elim x μ) lam)

/-- A zero of the residual is exactly a KKT triple of the original VI. -/
theorem fischerBurmeisterResidual_eq_zero_iff_isVIKKTPoint (x : E) (μ : M) (lam : V) :
    fischerBurmeisterResidual F h g (triple x μ lam) = 0 ↔
      Constrained.IsVIKKTPoint F h g x (fun j ↦ μ j) (fun i ↦ lam i) := by
  rw [Constrained.isVIKKTPoint_iff, Constrained.mem_feasible]
  constructor
  · intro hz
    have hL : Constrained.vectorLagrangian F h g x (fun j ↦ μ j) (fun i ↦ lam i) = 0 := by
      ext j
      exact congrArg (fun z : X ↦ z (Sum.inl (Sum.inl j))) hz
    have hh (j : e) : h j x = 0 := by
      have he : -h j x = 0 := congrArg (fun z : X ↦ z (Sum.inl (Sum.inr j))) hz
      exact neg_eq_zero.mp he
    have hc (i : m) : 0 ≤ lam i ∧ 0 ≤ -g i x ∧ lam i * (-g i x) = 0 :=
      fischerBurmeister_eq_zero_iff.mp (congrArg (fun z : X ↦ z (Sum.inr i)) hz)
    exact ⟨⟨hh, fun i ↦ nonpos_of_neg_nonneg (hc i).2.1⟩, hL, fun i ↦ (hc i).1,
      fun i ↦ by simpa only [mul_neg, neg_eq_zero] using (hc i).2.2⟩
  · rintro ⟨⟨hh, hg⟩, hL, hl, hc⟩
    ext i
    rcases i with (j | j) | i
    · exact congrArg (fun z : E ↦ z j) hL
    · change -h j x = 0
      rw [hh, neg_zero]
    · exact fischerBurmeister_eq_zero_iff.mpr
        ⟨hl i, neg_nonneg.mpr (hg i), by change lam i * (-g i x) = 0; rw [mul_neg, hc, neg_zero]⟩

end Complementarity.KKT
