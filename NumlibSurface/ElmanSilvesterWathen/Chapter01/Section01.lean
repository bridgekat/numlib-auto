/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Calculus.CurvilinearLaplacian
import NumlibSurface.ElmanSilvesterWathen.Introduction
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Poisson reference problems

Chapter 1 of [elman2014finite] uses a square and a nonconvex L-shaped domain for its
Dirichlet reference problems. A general Poisson boundary condition combines the function
value and the outward normal derivative. The two analytic test problems in this section
use a rational harmonic function on the square and a fractional-power corner profile on
the L-shaped domain.

## Deviations from the source

* **Example 1.1.3** (reading). The continuous Dirichlet condition uses the analytic trace.
  The source uses its interpolant for the discrete problem. See
  `ElmanSilvesterWathen.Chapter01.example_1_1_3`.

## Not formalized

* Example 1.1.1 requires convergence and boundary evaluation of the sine series.
* Example 1.1.4 requires harmonicity and Sobolev regularity of the explicit corner profile.
-/

open scoped InnerProductSpace Laplacian
open Set InnerProductSpace MeasureTheory TopologicalSpace

namespace ElmanSilvesterWathen.Chapter01

/-- The strong boundary value problem of (1.1)–(1.2) in [elman2014finite] consists of the
interior Poisson equation and the boundary equation $\alpha u+\beta\partial_n u=g$.
Here `normal` is the outward normal where a normal derivative is prescribed.
The derivative is taken within the closure
of the domain. The weights can vary along the boundary. -/
def poissonBoundaryProblem {n : ℕ} (Ω : Set (FlowSpace n))
    (normal : FlowSpace n → FlowSpace n) (α β g f u : FlowSpace n → ℝ) : Prop :=
  PoissonEquation Ω u f ∧
    ∀ x ∈ frontier Ω, α x * u x + β x * fderivWithin ℝ u (closure Ω) x (normal x) = g x

/-- With weights $(1,0)$ the boundary equation is the Dirichlet condition. -/
theorem poissonBoundaryProblem_dirichlet_iff {n : ℕ} (Ω : Set (FlowSpace n))
    (normal : FlowSpace n → FlowSpace n) (g f u : FlowSpace n → ℝ) :
    poissonBoundaryProblem Ω normal 1 0 g f u ↔
      PoissonEquation Ω u f ∧ Set.EqOn u g (frontier Ω) := by
  simp [poissonBoundaryProblem, Set.EqOn]

/-- With weights $(0,1)$ the boundary equation is the Neumann condition. -/
theorem poissonBoundaryProblem_neumann_iff {n : ℕ} (Ω : Set (FlowSpace n))
    (normal : FlowSpace n → FlowSpace n) (g f u : FlowSpace n → ℝ) :
    poissonBoundaryProblem Ω normal 0 1 g f u ↔
      PoissonEquation Ω u f ∧
        ∀ x ∈ frontier Ω, fderivWithin ℝ u (closure Ω) x (normal x) = g x := by
  simp [poissonBoundaryProblem]

/-- In the pure Neumann problem of [elman2014finite], shifting the solution by
a constant preserves the interior equation and the outward normal derivative. -/
theorem neumann_add_const_iff {n : ℕ} (Ω : Set (FlowSpace n))
    (normal : FlowSpace n → FlowSpace n) (g f u : FlowSpace n → ℝ)
    (hu : ∀ x ∈ Ω, ContDiffAt ℝ 2 u x) (c : ℝ) :
    poissonBoundaryProblem Ω normal 0 1 g f (fun x => u x + c) ↔
      poissonBoundaryProblem Ω normal 0 1 g f u := by
  have hΔ (x) (hx : x ∈ Ω) : Δ (fun y => u y + c) x = Δ u x := by
    change Laplacian.laplacian (u + (fun _ : FlowSpace n => c)) x = _
    rw [(hu x hx).laplacian_add contDiffAt_const]
    simp only [laplacian_const, Pi.zero_apply, add_zero]
  simp only [poissonBoundaryProblem_neumann_iff, fderivWithin_add_const, PoissonEquation]
  exact and_congr_left' (forall₂_congr fun x hx => by rw [hΔ x hx])

/-- **Equations (1.3)–(1.4)** of [elman2014finite]. For a smooth solution of the
Neumann problem, the integral of the interior source plus the integral of the
outward normal derivative is zero. The normal derivative uses the continuous
extension of the classical derivative to the closure. -/
theorem neumannCompatibility {n : ℕ} {Ω : Opens (FlowSpace n)}
    (B : BoundaryData Ω) {u f g : FlowSpace n → ℝ}
    (hu : ContDiffOnClosure ℝ 2 u (Ω : Set (FlowSpace n)))
    {D_u : FlowSpace n → FlowSpace n →L[ℝ] ℝ}
    (hDu : ContinuousOn D_u (closure (Ω : Set (FlowSpace n))))
    (he : EqOn D_u (fderiv ℝ u) (Ω : Set (FlowSpace n)))
    (hf : PoissonEquation (Ω : Set (FlowSpace n)) u f)
    (hg : g =ᵐ[B.σ] fun x => D_u x (B.ν x)) :
    (∫ x in (Ω : Set (FlowSpace n)), f x) + ∫ x, g x ∂B.σ = 0 := by
  have h₁ : ContDiffOnClosure ℝ 1 (fun _ : FlowSpace n => (1 : ℝ)) (Ω : Set (FlowSpace n)) :=
    contDiff_const.contDiffOn.contDiffOnClosure Ω.isOpen
  have h := B.integral_laplacian_mul_add_eq hu hDu he continuousOn_const h₁
  simp only [mul_one, gradient_fun_const, inner_zero_right, integral_zero, add_zero] at h
  have hr : (∫ x in (Ω : Set (FlowSpace n)), f x) =
      ∫ x in (Ω : Set (FlowSpace n)), -Δ u x := by
    apply setIntegral_congr_fun Ω.isOpen.measurableSet
    intro x hx
    exact (hf x hx).symm
  rw [hr, integral_neg, h, integral_congr_ae hg, neg_add_cancel]

/-- On a connected domain, two smooth solutions with the same Poisson source and the same
Neumann data differ by a constant, as in the opening of [Chapter 1][elman2014finite].
The normal derivatives are evaluated with continuous extensions of the interior differentials. -/
theorem neumann_unique_up_to_constant {n : ℕ} {Ω : Opens (FlowSpace n)}
    (B : BoundaryData Ω) (hc : IsPreconnected (Ω : Set (FlowSpace n)))
    {u v f : FlowSpace n → ℝ}
    (hu : ContDiffOn ℝ 2 u (closure (Ω : Set (FlowSpace n))))
    (hv : ContDiffOn ℝ 2 v (closure (Ω : Set (FlowSpace n))))
    {D_u D_v : FlowSpace n → FlowSpace n →L[ℝ] ℝ}
    (hDu : ContinuousOn D_u (closure (Ω : Set (FlowSpace n))))
    (hDv : ContinuousOn D_v (closure (Ω : Set (FlowSpace n))))
    (heu : EqOn D_u (fderiv ℝ u) (Ω : Set (FlowSpace n)))
    (hev : EqOn D_v (fderiv ℝ v) (Ω : Set (FlowSpace n)))
    (hfu : PoissonEquation (Ω : Set (FlowSpace n)) u f)
    (hfv : PoissonEquation (Ω : Set (FlowSpace n)) v f)
    (hg : (fun x => D_u x (B.ν x)) =ᵐ[B.σ] fun x => D_v x (B.ν x)) :
    ∃ c : ℝ, EqOn u (fun x => v x + c) (Ω : Set (FlowSpace n)) := by
  let w := u - v
  let D := D_u - D_v
  have hdc : ContinuousOn D (closure (Ω : Set (FlowSpace n))) := hDu.sub hDv
  have huAt (x) (hx : x ∈ Ω) : ContDiffAt ℝ 2 u x :=
    ((hu.mono subset_closure) x hx).contDiffAt (Ω.isOpen.mem_nhds hx)
  have hvAt (x) (hx : x ∈ Ω) : ContDiffAt ℝ 2 v x :=
    ((hv.mono subset_closure) x hx).contDiffAt (Ω.isOpen.mem_nhds hx)
  have hder : EqOn D (fderiv ℝ w) (Ω : Set (FlowSpace n)) := by
    intro x hx
    simp only [D, w, Pi.sub_apply, heu hx, hev hx,
      fderiv_sub ((huAt x hx).differentiableAt (by decide))
        ((hvAt x hx).differentiableAt (by decide))]
  have hLap (x) (hx : x ∈ Ω) : Δ w x = 0 := by
    have hh := neg_injective ((hfu x hx).trans (hfv x hx).symm)
    rw [show w = u - v from rfl, (huAt x hx).laplacian_sub (hvAt x hx), hh, sub_self]
  have hw : ContDiffOn ℝ 2 w (closure (Ω : Set (FlowSpace n))) := hu.sub hv
  have hw1 : ContDiffOn ℝ 1 w (closure (Ω : Set (FlowSpace n))) := hw.of_le (by decide)
  have hgreen := B.integral_laplacian_mul_add_eq (hw.contDiffOnClosure Ω.isOpen) hdc hder
    hw.continuousOn (hw1.contDiffOnClosure Ω.isOpen)
  have hV : (∫ x in (Ω : Set (FlowSpace n)), Δ w x * w x) = 0 := by
    rw [← integral_zero]
    exact setIntegral_congr_fun Ω.isOpen.measurableSet (fun x hx => by simp [hLap x hx])
  have hS : (∫ x, D x (B.ν x) * w x ∂B.σ) = 0 := by
    rw [← integral_zero]
    exact integral_congr_ae (hg.mono fun x hx => by simp [D, hx])
  rw [hV, hS, zero_add] at hgreen
  let G := fun x => (InnerProductSpace.toDualReal (FlowSpace n)).symm (D x)
  have hGc : ContinuousOn G (closure (Ω : Set (FlowSpace n))) :=
    (InnerProductSpace.toDualReal (FlowSpace n)).symm.continuous.comp_continuousOn hdc
  have hGe : EqOn G (gradient w) (Ω : Set (FlowSpace n)) := by
    intro x hx
    change (InnerProductSpace.toDualReal (FlowSpace n)).symm (D x) = _
    rw [hder hx]
    rfl
  let e := fun x => ⟪G x, G x⟫_ℝ
  have hec : ContinuousOn e (closure (Ω : Set (FlowSpace n))) := hGc.inner hGc
  have heInt : IntegrableOn e (Ω : Set (FlowSpace n)) := B.integrableOn_of_continuousOn hec
  have heI : (∫ x in (Ω : Set (FlowSpace n)), e x) = 0 :=
    (setIntegral_congr_fun Ω.isOpen.measurableSet
      (fun x hx => by dsimp [e]; rw [hGe hx])).trans hgreen
  have heAe : e =ᵐ[volume.restrict (Ω : Set (FlowSpace n))] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun x => real_inner_self_nonneg) heInt).mp heI
  have he0 := Measure.eqOn_open_of_ae_eq heAe Ω.isOpen (hec.mono subset_closure) continuousOn_const
  refine Ω.isOpen.exists_eq_add_of_fderiv_eq hc
    ((hu.mono subset_closure).differentiableOn (by decide))
    ((hv.mono subset_closure).differentiableOn (by decide)) ?_
  intro x hx
  have hg0 : gradient w x = 0 := by
    rw [← hGe hx]
    exact inner_self_eq_zero.mp (he0 hx)
  have hDf : fderiv ℝ w x = 0 := by rw [fderiv_eq_innerSL_gradient, hg0, map_zero]
  rw [← sub_eq_zero]
  simpa [w, fderiv_sub ((huAt x hx).differentiableAt (by decide))
    ((hvAt x hx).differentiableAt (by decide))] using hDf

/-- The square reference domain in [§1.1][elman2014finite] is $(-1,1)^2$. -/
def squareDomain : Set (FlowSpace 2) :=
  {x | x 0 ∈ Ioo (-1 : ℝ) 1 ∧ x 1 ∈ Ioo (-1 : ℝ) 1}

/-- The square reference domain is open. -/
theorem isOpen_squareDomain : IsOpen squareDomain :=
  (isOpen_Ioo.preimage (EuclideanSpace.proj 0).continuous).inter
    (isOpen_Ioo.preimage (EuclideanSpace.proj 1).continuous)

/-- The L-shaped reference domain in [§1.1][elman2014finite] is obtained by
removing the closed lower-left quadrant from the open square. -/
def lShapedDomain : Set (FlowSpace 2) :=
  squareDomain \ {x | x 0 ≤ 0 ∧ x 1 ≤ 0}

/-- The L-shaped reference domain is open. -/
theorem isOpen_lShapedDomain : IsOpen lShapedDomain :=
  isOpen_squareDomain.sdiff
    ((isClosed_le (EuclideanSpace.proj 0).continuous continuous_const).inter
      (isClosed_le (EuclideanSpace.proj 1).continuous continuous_const))

/-- The corner profile (1.6) of [elman2014finite] is $r^{2/3}\sin((2\theta+\pi)/3)$,
where $r$ is distance from the reentrant corner and $\theta$ is the angle measured clockwise
from the positive vertical ray in the sector $-\pi/2\le\theta\le\pi$. -/
noncomputable def cornerProfile (r θ : ℝ) : ℝ :=
  r ^ (2 / 3 : ℝ) * Real.sin ((2 * θ + Real.pi) / 3)

/-- **Example 1.1.2** of [elman2014finite]. The test problem is the Poisson equation on the
L-shaped domain with constant unit source and homogeneous Dirichlet data. -/
def example_1_1_2 (u : FlowSpace 2 → ℝ) : Prop :=
  PoissonEquation lShapedDomain u 1 ∧ Set.EqOn u 0 (frontier lShapedDomain)

/-- The analytic square solution in (1.7) of [elman2014finite] is the rational function
$2(1+y)/((3+x)^2+(1+y)^2)$. -/
noncomputable def squareAnalyticSolution (x : FlowSpace 2) : ℝ :=
  2 * (1 + x 1) / ((3 + x 0) ^ 2 + (1 + x 1) ^ 2)

private lemma squareAnalyticSolution_eq (x : FlowSpace 2) :
    squareAnalyticSolution x =
      (-2 : ℝ) * ((Complex.orthonormalBasisOneI.repr.symm x + (3 + Complex.I))⁻¹).im := by
  norm_num [squareAnalyticSolution, Complex.orthonormalBasisOneI_repr_symm_apply,
    Complex.inv_im, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im]
  ring

/-- **Example 1.1.3** of [elman2014finite]. The rational solution is harmonic and smooth
on the half-plane $x>-3$, which contains the closed reference square. For the continuous
Dirichlet problem its boundary data are its own trace.

## Deviations from the source

* **Reading.** This is the continuous problem associated with (1.7). The text specifies
  interpolation of the analytic trace for the finite element approximation. -/
theorem example_1_1_3 :
    HarmonicOnNhd squareAnalyticSolution {x | -3 < x 0} ∧
      poissonBoundaryProblem squareDomain 0 1 0 squareAnalyticSolution 0
        squareAnalyticSolution := by
  let e := Complex.orthonormalBasisOneI.repr.symm
  let h : ℂ → ℂ := fun z => (-2 : ℂ) * (z + (3 + Complex.I))⁻¹
  have heq : squareAnalyticSolution = (fun z => (h z).im) ∘ e := by
    funext x
    rw [squareAnalyticSolution_eq]
    simp [h, e, Complex.mul_im]
  have hH : HarmonicOnNhd squareAnalyticSolution {x | -3 < x 0} := by
    intro x hx
    have hx' : (e x + (3 + Complex.I)) ≠ 0 := by
      intro hzero
      have hre := congrArg Complex.re hzero
      simp [e, Complex.orthonormalBasisOneI_repr_symm_apply, Complex.mul_re] at hre
      change -3 < x 0 at hx
      linarith
    have ha : AnalyticAt ℂ h (e x) := by
      unfold h
      exact analyticAt_const.mul ((analyticAt_id.add analyticAt_const).inv hx')
    have hh := ha.harmonicAt_im
    rw [heq]
    refine ⟨hh.1.comp x (e.contDiff.contDiffAt), ?_⟩
    have hcont : ContinuousAt e x := e.continuous.continuousAt
    filter_upwards [hcont.eventually hh.2] with y hy
    rw [e.laplacian_comp_right]
    exact hy
  refine ⟨hH, (poissonBoundaryProblem_dirichlet_iff ..).2 ⟨?_, fun _ _ => rfl⟩⟩
  intro x hx
  have hx' : x ∈ {x : FlowSpace 2 | -3 < x 0} := by
    have h0 := hx.1.1
    change -3 < x 0
    linarith
  have hl := (hH x hx').2.self_of_nhds
  change Δ squareAnalyticSolution x = 0 at hl
  simp [hl]

end ElmanSilvesterWathen.Chapter01
