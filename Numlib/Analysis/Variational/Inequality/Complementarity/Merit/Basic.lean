/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Operator.Banach
import Numlib.Analysis.Calculus.FDeriv.PiecewiseSmooth
import Numlib.Analysis.Variational.Inequality.Complementarity.Function
import Numlib.Optimization.FischerBurmeister

/-!
# Complementarity residuals and least-squares merit
-/

open Numlib.Optimization Set

namespace Complementarity

variable {ι : Type*} [Fintype ι]

local notation "E" => EuclideanSpace ℝ ι

/-- The componentwise complementarity residual, with Euclidean codomain. -/
noncomputable def euclideanResidual (ψ : ℝ × ℝ → ℝ) (F : E → E) (x : E) : E :=
  WithLp.toLp 2 (residual ψ WithLp.ofLp (fun y ↦ WithLp.ofLp (F y)) x)

omit [Fintype ι] in
@[simp]
theorem euclideanResidual_apply (ψ : ℝ × ℝ → ℝ) (F : E → E) (x : E) (i : ι) :
    euclideanResidual ψ F x i = ψ (x i, F x i) := rfl

/-- The Fischer–Burmeister residual of a nonlinear complementarity problem. -/
noncomputable def fischerBurmeisterResidual (F : E → E) (x : E) : E :=
  euclideanResidual (fun p ↦ fischerBurmeister p.1 p.2) F x

omit [Fintype ι] in
@[simp]
theorem fischerBurmeisterResidual_apply (F : E → E) (x : E) (i : ι) :
    fischerBurmeisterResidual F x i = fischerBurmeister (x i) (F x i) := rfl

/-- The unconstrained merit function associated with the Fischer–Burmeister residual. -/
noncomputable def fischerBurmeisterMerit (F : E → E) (x : E) : ℝ :=
  ‖fischerBurmeisterResidual F x‖ ^ 2 / 2

theorem fischerBurmeisterMerit_eq_sum (F : E → E) (x : E) :
    fischerBurmeisterMerit F x = ∑ i, fischerBurmeister (x i) (F x i) ^ 2 / 2 := by
  rw [fischerBurmeisterMerit, EuclideanSpace.norm_sq_eq, Finset.sum_div]
  simp only [Real.norm_eq_abs, sq_abs, fischerBurmeisterResidual_apply]

/-- The Fischer–Burmeister merit is continuously differentiable whenever the field is. -/
theorem contDiffAt_fischerBurmeisterMerit {F : E → E} {x : E} (hF : ContDiffAt ℝ 1 F x) :
    ContDiffAt ℝ 1 (fischerBurmeisterMerit F) x := by
  classical
  simp only [show fischerBurmeisterMerit F =
      fun x ↦ ∑ i, fischerBurmeister (x i) (F x i) ^ 2 / 2 from
    funext (fischerBurmeisterMerit_eq_sum F)]
  refine ContDiffAt.sum fun i _ ↦ ?_
  let L : E →L[ℝ] ℝ := EuclideanSpace.proj i
  have hL : ContDiffAt ℝ 1 L x := L.contDiff.contDiffAt
  exact ((contDiff_fischerBurmeister_sq.contDiffAt).comp x
    (hL.prodMk (L.contDiff.contDiffAt.comp x hF))).div_const 2

/-- A smooth complementarity function has zero derivative at the origin,
because it vanishes along each nonnegative coordinate axis. -/
theorem IsComplementarityFunction.fderiv_zero {ψ : ℝ × ℝ → ℝ}
    (hψ : IsComplementarityFunction ψ) (hD : DifferentiableAt ℝ ψ 0) :
    fderiv ℝ ψ 0 = 0 := by
  have h₁ : HasRightLineDerivAt ψ 0 0 (1, 0) := by
    change HasDerivWithinAt (fun t : ℝ ↦ ψ (0 + t • (1, 0))) 0 (Ici 0) 0
    have hc := hasDerivWithinAt_const (0 : ℝ) (Ici 0) (0 : ℝ)
    refine hc.congr (fun t ht ↦ ?_) ?_
    · simpa only [zero_add, Prod.smul_mk, smul_eq_mul, mul_one, mul_zero] using
        (hψ t 0).2 ⟨mem_Ici.mp ht, le_rfl, mul_zero _⟩
    · rw [zero_smul, add_zero]
      exact (hψ 0 0).2 ⟨le_rfl, le_rfl, mul_zero _⟩
  have h₂ : HasRightLineDerivAt ψ 0 0 (0, 1) := by
    change HasDerivWithinAt (fun t : ℝ ↦ ψ (0 + t • (0, 1))) 0 (Ici 0) 0
    have hc := hasDerivWithinAt_const (0 : ℝ) (Ici 0) (0 : ℝ)
    refine hc.congr (fun t ht ↦ ?_) ?_
    · simpa only [zero_add, Prod.smul_mk, smul_eq_mul, mul_one, mul_zero] using
        (hψ 0 t).2 ⟨le_rfl, mem_Ici.mp ht, zero_mul _⟩
    · rw [zero_smul, add_zero]
      exact (hψ 0 0).2 ⟨le_rfl, le_rfl, mul_zero _⟩
  have he₁ := (hD.hasFDerivAt.hasRightLineDerivAt (1, 0)).bouligandDerivative_eq
  have he₂ := (hD.hasFDerivAt.hasRightLineDerivAt (0, 1)).bouligandDerivative_eq
  rw [h₁.bouligandDerivative_eq] at he₁
  rw [h₂.bouligandDerivative_eq] at he₂
  refine ContinuousLinearMap.ext fun p ↦ ?_
  rw [show p = p.1 • ((1, 0) : ℝ × ℝ) + p.2 • ((0, 1) : ℝ × ℝ) by
    ext <;> simp [smul_eq_mul]]
  simp only [map_add, map_smul, ← he₁, ← he₂, smul_zero, add_zero,
    zero_apply]

/-- If some coordinate pair vanishes, the smooth residual has a zero
Jacobian row and its derivative is singular. -/
theorem IsComplementarityFunction.not_isUnit_fderiv_euclideanResidual
    {ψ : ℝ × ℝ → ℝ} (hψ : IsComplementarityFunction ψ)
    {F : E → E} {x : E} (hF : ContDiffAt ℝ 1 F x)
    (hψd : ContDiff ℝ 1 ψ) {i : ι} (hxi : x i = 0) (hFi : F x i = 0) :
    ¬ IsUnit (fderiv ℝ (euclideanResidual ψ F) x) := by
  let R := euclideanResidual ψ F
  let L (j : ι) : E →L[ℝ] ℝ := EuclideanSpace.proj j
  have hp (j : ι) : ContDiffAt ℝ 1 (fun y ↦ (y j, F y j)) x :=
    (L j).contDiff.contDiffAt.prodMk ((L j).contDiff.contDiffAt.comp x hF)
  have hR : ContDiffAt ℝ 1 R x := (contDiffAt_piLp 2).2 fun j ↦
    hψd.contDiffAt.comp x (hp j)
  have hr := (hR.differentiableAt one_ne_zero).hasFDerivAt
  have hi₁ := (L i).hasFDerivAt.comp x hr
  have h0 : (x i, F x i) = (0 : ℝ × ℝ) := Prod.ext hxi hFi
  have hψ0 : fderiv ℝ ψ (x i, F x i) = 0 := by
    rw [h0]
    exact hψ.fderiv_zero (hψd.differentiable one_ne_zero 0)
  have hi₂ := (hψd.differentiable one_ne_zero (x i, F x i)).hasFDerivAt.comp x
    ((hp i).differentiableAt one_ne_zero).hasFDerivAt
  have heq : (L i) ∘ R = ψ ∘ (fun y ↦ (y i, F y i)) := rfl
  have hRow := hi₁.fderiv.symm.trans (heq ▸ hi₂.fderiv)
  rw [hψ0, ContinuousLinearMap.zero_comp] at hRow
  intro hu
  classical
  obtain ⟨v, hv⟩ := (ContinuousLinearMap.isUnit_iff_bijective.mp hu).2 (PiLp.single 2 i 1)
  have hz := congrArg (fun A : E →L[ℝ] ℝ ↦ A v) hRow
  change ((fderiv ℝ R x) v) i = 0 at hz
  rw [hv, PiLp.single_eq_same] at hz
  exact one_ne_zero hz

end Complementarity
