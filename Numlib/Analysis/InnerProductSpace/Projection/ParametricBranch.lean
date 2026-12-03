/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Numlib.Analysis.InnerProductSpace.Projection.NewtonApproximation
import Numlib.Optimization.Constrained.ParametricMultiplierStability

/-!
# Smooth branches of the parametric projection equations

For a chosen active support, the stationarity and equality constraints
form a smooth implicit system in the primal point and its multiplier.
-/

open ContinuousLinearMap Filter InnerProductSpace Set
open scoped ContDiff Topology

namespace Constrained

variable {ι κ : Type*} [Fintype κ]
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
local notation "E" => EuclideanSpace ℝ κ

/-- A joint C² constraint has a joint C¹ primal gradient. -/
theorem contDiffAt_partialGradient_one {g : E × P → ℝ} {q₀ : E × P}
    (hg : ContDiffAt ℝ 2 g q₀) : ContDiffAt ℝ 1 (partialGradient g) q₀ := by
  let L := ContinuousLinearMap.inl ℝ E P
  let T := (ContinuousLinearMap.compL ℝ E (E × P) ℝ).flip L
  have hC : ContDiffAt ℝ 1 (fun q => (fderiv ℝ g q).comp L) q₀ :=
    (hg.fderiv_right (by decide : (1 : ℕ∞ω) + 1 ≤ 2)).continuousLinearMap_comp T
  refine (hC.continuousLinearMap_comp
    (toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap).congr_of_eventuallyEq ?_
  have hg₁ : ContDiffAt ℝ 1 g q₀ := hg.of_le (by decide)
  filter_upwards [hg₁.eventually (by decide)] with q hq
  have he : fderiv ℝ (fun x => g (x, q.2)) q.1 = (fderiv ℝ g q).comp L :=
    ((hq.differentiableAt (by decide)).hasFDerivAt.comp q.1
      ((hasFDerivAt_id q.1).prodMk (hasFDerivAt_const q.2 q.1))).fderiv
  change partialGradient g q = (toDual ℝ E).symm ((fderiv ℝ g q).comp L)
  rw [← he]
  rfl

/-- The stationarity and active equalities for an independent block of
projection multipliers, with input and set parameter held fixed. -/
noncomputable def parametricSupportedProjectionResidual (g : ι → E × P → ℝ) (J : Finset ι)
    (q : (E × P) × (E × EuclideanSpace ℝ J)) : E × EuclideanSpace ℝ J :=
  (q.2.1 - q.1.1 + ∑ j : J, q.2.2 j • partialGradient (g j) (q.2.1, q.1.2),
    WithLp.toLp 2 fun j : J => -g j (q.2.1, q.1.2))

private theorem contDiffAt_parametricSupportedProjectionResidual
    (g : ι → E × P → ℝ) (J : Finset ι) (q₀ : (E × P) × (E × EuclideanSpace ℝ J))
    (hg : ∀ j, ContDiffAt ℝ 2 (g j) (q₀.2.1, q₀.1.2)) :
    ContDiffAt ℝ 1 (parametricSupportedProjectionResidual g J) q₀ := by
  let q := fun w : (E × P) × (E × EuclideanSpace ℝ J) => (w.2.1, w.1.2)
  have hq : ContDiffAt ℝ 1 q q₀ :=
    (contDiffAt_fst.comp q₀ contDiffAt_snd).prodMk (contDiffAt_snd.comp q₀ contDiffAt_fst)
  have hfirst : ContDiffAt ℝ 1 (fun w : (E × P) × (E × EuclideanSpace ℝ J) =>
      w.2.1 - w.1.1 + ∑ j : J, w.2.2 j • partialGradient (g j) (q w)) q₀ := by
    refine ((contDiffAt_fst.comp q₀ contDiffAt_snd).sub
      (contDiffAt_fst.comp q₀ contDiffAt_fst)).add ?_
    apply ContDiffAt.sum
    intro j _
    have hcoeff : ContDiffAt ℝ 1
        (fun w : (E × P) × (E × EuclideanSpace ℝ J) => w.2.2 j) q₀ := by
      have hs : ContDiffAt ℝ 1
          (fun w : (E × P) × (E × EuclideanSpace ℝ J) => w.2.2) q₀ :=
        contDiffAt_snd.comp q₀ contDiffAt_snd
      exact (contDiffAt_piLp_apply 2 (i := j)).comp q₀ hs
    have hgq : ContDiffAt ℝ 1 (partialGradient (g j)) (q q₀) :=
      contDiffAt_partialGradient_one (hg j)
    have hcomp := ContDiffAt.comp q₀ (f := q) (g := partialGradient (g j)) hgq hq
    exact hcoeff.smul hcomp
  have hsecond : ContDiffAt ℝ 1 (fun w : (E × P) × (E × EuclideanSpace ℝ J) =>
      WithLp.toLp 2 fun j : J => -g j (q w)) q₀ := by
    apply contDiffAt_piLp' 2
    intro j
    exact (((hg j).of_le (by decide : (1 : ℕ∞ω) ≤ 2)).comp q₀ hq).neg
  exact hfirst.prodMk hsecond

variable [CompleteSpace P]

/-- An invertible primal–multiplier derivative yields a C¹ branch of the
chosen projection equations with locally unique primal and dual variables. -/
theorem exists_contDiffAt_parametricSupportedProjectionBranch
    (g : ι → E × P → ℝ) (J : Finset ι) (q₀ : E × P) (w₀ : E × EuclideanSpace ℝ J)
    (hg : ∀ j, ContDiffAt ℝ 2 (g j) (w₀.1, q₀.2))
    (hzero : parametricSupportedProjectionResidual g J (q₀, w₀) = 0)
    (hI : ((fderiv ℝ (parametricSupportedProjectionResidual g J) (q₀, w₀)).comp
      (ContinuousLinearMap.inr ℝ (E × P) (E × EuclideanSpace ℝ J))).IsInvertible) :
    ∃ ψ : E × P → E × EuclideanSpace ℝ J, ψ q₀ = w₀ ∧ ContDiffAt ℝ 1 ψ q₀ ∧
      (∀ᶠ q in 𝓝 q₀, parametricSupportedProjectionResidual g J (q, ψ q) = 0) ∧
      ∀ᶠ qw in 𝓝 (q₀, w₀),
        parametricSupportedProjectionResidual g J qw = 0 ↔ ψ qw.1 = qw.2 := by
  have hc := contDiffAt_parametricSupportedProjectionResidual g J (q₀, w₀) hg
  let hn : (1 : ℕ∞ω) ≠ 0 := one_ne_zero
  let ψ := hc.implicitFunction hn hI
  refine ⟨ψ, hc.implicitFunction_apply_self hn hI, hc.contDiffAt_implicitFunction hn hI, ?_, ?_⟩
  · exact (hc.eventually_apply_implicitFunction hn hI).mono fun q h => h.trans hzero
  · simpa only [hzero, ψ] using hc.eventually_apply_eq_iff_implicitFunction hn hI

omit [CompleteSpace P] in
/-- With nonnegative multipliers and an independent support, local smoothness
and convexity make the partial KKT derivative invertible. -/
theorem parametricSupportedProjectionResidual_partial_isInvertible
    (g : ι → E × P → ℝ) (J : Finset ι) (q₀ : E × P) (w₀ : E × EuclideanSpace ℝ J)
    (hg : ∀ j, ContDiffAt ℝ 2 (g j) (w₀.1, q₀.2))
    (hcv : ∀ j, ConvexOn ℝ univ (fun y => g j (y, q₀.2)))
    (hl : ∀ j, 0 ≤ w₀.2 j)
    (hI : LinearIndependent ℝ (fun j : J => partialGradient (g j) (w₀.1, q₀.2))) :
    ((fderiv ℝ (parametricSupportedProjectionResidual g J) (q₀, w₀)).comp
      (ContinuousLinearMap.inr ℝ (E × P) (E × EuclideanSpace ℝ J))).IsInvertible := by
  let ψ (i : ι) (y : E) := g i (y, q₀.2)
  have hψ (i : ι) : ContDiffAt ℝ 2 (ψ i) w₀.1 := by
    have hq : ContDiffAt ℝ 2 (fun y : E => (y, q₀.2)) w₀.1 :=
      contDiffAt_id.prodMk (contDiffAt_const (c := q₀.2))
    exact (hg i).comp w₀.1 hq
  let S := projectionSaddleOperator (J := J) (projectionNewtonMetric ψ J w₀.1 w₀.2)
    (supportedGradientMap ψ J w₀.1 : EuclideanSpace ℝ J →ₗ[ℝ] E)
  have hD : HasFDerivAt (fun w => parametricSupportedProjectionResidual g J (q₀, w)) S w₀ := by
    have hd := (projectionKKTSystem_hasFDerivAt_of_contDiffAt (g := ψ) J w₀ hψ).sub_const
      (q₀.1, (0 : EuclideanSpace ℝ J))
    have hcomp : (fun w => projectionKKTSystem ψ J w - (q₀.1, (0 : EuclideanSpace ℝ J))) =
        (fun w => parametricSupportedProjectionResidual g J (q₀, w)) := by
      funext w
      apply Prod.ext
      · change w.1 + supportedGradientMap ψ J w.1 w.2 - q₀.1 = _
        rw [supportedGradientMap_apply]
        change w.1 + (∑ j : J, w.2 j • gradient (ψ j) w.1) - q₀.1 =
          w.1 - q₀.1 + ∑ j : J, w.2 j • gradient (ψ j) w.1
        abel
      · apply PiLp.ext
        intro j
        change -ψ j w.1 - 0 = _
        rw [sub_zero]
        rfl
    exact hcomp ▸ hd
  have hD₀ := ((contDiffAt_parametricSupportedProjectionResidual g J (q₀, w₀) hg).differentiableAt
    one_ne_zero).hasFDerivAt.comp w₀ (hasFDerivAt_prodMk_right q₀ w₀)
  rw [hD₀.unique hD]
  have hi : Function.Injective S :=
    projectionSaddleOperator_injective
      ⟨1, one_pos,
        projectionNewtonMetric_isCoerciveWith_one_of_contDiffAt hcv J w₀.1 hψ w₀.2 hl⟩
      ((supportedGradientMap_injective_iff ψ J w₀.1).mpr hI)
  have hb : Function.Bijective S := ⟨hi, S.toLinearMap.injective_iff_surjective.mp hi⟩
  exact ⟨(LinearEquiv.ofBijective S.toLinearMap hb).toContinuousLinearEquiv, rfl⟩

end Constrained
