/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.FDeriv.Bilinear

/-!
# Locally regular branches of quadratic Galerkin equations

A polynomial dependence on a real parameter gives a continuously
differentiable residual. At a nonsingular zero its Galerkin solution set
is locally the graph of a continuously differentiable function.
-/

open Filter
open scoped Topology ContDiff

namespace NonlinearGalerkin

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- A fixed affine term and a quadratic term with an affine real parameter,
as in the viscosity-normalized mixed Galerkin residual. -/
def parameterizedQuadraticResidual (A D : X →L[ℝ] Y) (B : X →L[ℝ] X →L[ℝ] Y)
    (f₀ f₁ : Y) (z : ℝ × X) : Y :=
  A z.2 + z.1 • (D z.2 + B z.2 z.2) - (f₀ + z.1 • f₁)

/-- The parameterized residual is smooth in the parameter and state. -/
theorem parameterizedQuadraticResidual_contDiff
    (A D : X →L[ℝ] Y) (B : X →L[ℝ] X →L[ℝ] Y) (f₀ f₁ : Y) :
    ContDiff ℝ ∞ (parameterizedQuadraticResidual A D B f₀ f₁) := by
  have hquad : ContDiff ℝ ∞ (fun z : ℝ × X => B z.2 z.2) :=
    (B.contDiff.comp contDiff_snd).clm_apply contDiff_snd
  exact (A.contDiff.comp contDiff_snd).add
    (contDiff_fst.smul ((D.contDiff.comp contDiff_snd).add hquad)) |>.sub
      (contDiff_const.add (contDiff_fst.smul contDiff_const))

/-- The state derivative freezes the parameter and differentiates both quadratic slots. -/
theorem parameterizedQuadraticResidual_hasFDerivAt_state
    (A D : X →L[ℝ] Y) (B : X →L[ℝ] X →L[ℝ] Y) (f₀ f₁ : Y) (r : ℝ) (x : X) :
    HasFDerivAt (fun y => parameterizedQuadraticResidual A D B f₀ f₁ (r, y))
      (A + r • (D + (B x + B.flip x))) x := by
  have hq := B.hasFDerivAt_of_bilinear (hasFDerivAt_id x) (hasFDerivAt_id x)
  have hb : HasFDerivAt (fun y => B y y) (B x + B.flip x) x := by
    have heq : B.precompR X x (ContinuousLinearMap.id ℝ X) +
        B.precompL X (ContinuousLinearMap.id ℝ X) x = B x + B.flip x := by
      ext y
      rfl
    simpa only [id_eq, heq] using hq
  simpa only [parameterizedQuadraticResidual, Prod.fst, Prod.snd, Pi.add_apply, Pi.smul_apply]
    using (A.hasFDerivAt.add ((D.hasFDerivAt.add hb).const_smul r)).sub_const (f₀ + r • f₁)

variable [CompleteSpace X] [CompleteSpace Y]

/-- At a nonsingular zero, the quadratic Galerkin residual determines a
locally unique continuously differentiable branch in the real parameter. -/
theorem parameterizedQuadraticResidual_exists_contDiff
    (A D : X →L[ℝ] Y) (B : X →L[ℝ] X →L[ℝ] Y) (f₀ f₁ : Y)
    {r : ℝ} {x : X}
    (hroot : parameterizedQuadraticResidual A D B f₀ f₁ (r, x) = 0)
    (hJ : (A + r • (D + (B x + B.flip x))).IsInvertible) :
    ∃ ψ : ℝ → X, ψ r = x ∧ ContDiffAt ℝ 1 ψ r ∧
      (∀ᶠ s in 𝓝 r, parameterizedQuadraticResidual A D B f₀ f₁ (s, ψ s) = 0) ∧
      ∀ᶠ q : ℝ × X in 𝓝 (r, x),
        parameterizedQuadraticResidual A D B f₀ f₁ q = 0 ↔ ψ q.1 = q.2 := by
  let F := parameterizedQuadraticResidual A D B f₀ f₁
  have hC : ContDiffAt ℝ 1 F (r, x) :=
    ((parameterizedQuadraticResidual_contDiff A D B f₀ f₁).of_le
      (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))).contDiffAt
  have hn : (1 : ℕ∞ω) ≠ 0 := one_ne_zero
  let inr := ContinuousLinearMap.inr ℝ ℝ X
  have hh : HasFDerivAt (fun y => F (r, y))
      ((fderiv ℝ F (r, x)).comp inr) x :=
    (hC.differentiableAt hn).hasFDerivAt.comp x (hasFDerivAt_prodMk_right r x)
  have hi : ((fderiv ℝ F (r, x)).comp inr).IsInvertible := by
    rw [hh.unique (parameterizedQuadraticResidual_hasFDerivAt_state A D B f₀ f₁ r x)]
    exact hJ
  let ψ := hC.implicitFunction hn hi
  refine ⟨ψ, hC.implicitFunction_apply_self hn hi, hC.contDiffAt_implicitFunction hn hi, ?_, ?_⟩
  · simpa only [F, ψ, hroot] using hC.eventually_apply_implicitFunction hn hi
  · simpa only [F, ψ, hroot] using hC.eventually_apply_eq_iff_implicitFunction hn hi

end NonlinearGalerkin
