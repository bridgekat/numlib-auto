/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Calculus.VectorField.CurvilinearLaplacian
import Numlib.Analysis.Fourier.Series.QuadraticSine
import NumlibSurface.Texts.ElmanSilvesterWathen.Introduction
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Elman, Silvester and Wathen, Section 1.1: Reference problems

Chapter 1 of [elman2014finite] uses a square and a nonconvex L-shaped domain for its Dirichlet
reference problems. A general Poisson boundary condition combines the function value and the outward
normal derivative. The test problems in this section include a sine series for the unit source on
the square, a rational harmonic function on the square, and a fractional-power corner profile on the
L-shaped domain.

## Deviations from the source

* **Example 1.1.3** (reading). The continuous Dirichlet condition uses the analytic trace. The
  source uses its interpolant for the discrete problem. See
  `ElmanSilvesterWathen.Chapter01.example_1_1_3`.

## Not formalized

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

private lemma squareDomain_eq_pi :
    squareDomain = (PiLp.homeomorph 2 (fun _ : Fin 2 => ℝ)) ⁻¹'
      (Set.pi univ (fun _ : Fin 2 => Ioo (-1 : ℝ) 1)) := by
  ext x
  change (x 0 ∈ Ioo (-1 : ℝ) 1 ∧ x 1 ∈ Ioo (-1 : ℝ) 1) ↔
    (fun i : Fin 2 => x i) ∈ Set.pi univ (fun _ : Fin 2 => Ioo (-1 : ℝ) 1)
  simp only [mem_pi, mem_univ, true_implies, Fin.forall_fin_two]

/-- The closure of the open reference square is the closed coordinate square. -/
theorem mem_closure_squareDomain_iff (x : FlowSpace 2) :
    x ∈ closure squareDomain ↔ x 0 ∈ Icc (-1 : ℝ) 1 ∧ x 1 ∈ Icc (-1 : ℝ) 1 := by
  rw [squareDomain_eq_pi, ← Homeomorph.preimage_closure, closure_pi_set]
  simp only [closure_Ioo (show (-1 : ℝ) ≠ 1 by norm_num)]
  change (fun i : Fin 2 => x i) ∈ Set.pi univ (fun _ : Fin 2 => Icc (-1 : ℝ) 1) ↔ _
  simp only [mem_pi, mem_univ, true_implies, Fin.forall_fin_two]

private noncomputable def squareWaveNumber (n : ℕ) : ℝ := ((n + 1 : ℕ) : ℝ) * Real.pi / 2

private theorem squareWaveNumber_pos (n : ℕ) : 0 < squareWaveNumber n := by
  unfold squareWaveNumber
  positivity

/-- The term at frequency $n+1$ of the harmonic correction in (1.5), written
using a centered hyperbolic cosine. The sine coefficient vanishes at even frequencies. -/
noncomputable def squarePoissonSeriesTerm (n : ℕ) (x : FlowSpace 2) : ℝ :=
  quadraticSineCoefficient n * Real.sin (squareWaveNumber n * (1 + x 0)) *
    (Real.cosh (squareWaveNumber n * x 1) / Real.cosh (squareWaveNumber n))

/-- The harmonic correction series in the square Dirichlet solution (1.5). -/
noncomputable def squarePoissonCorrection (x : FlowSpace 2) : ℝ :=
  ∑' n, squarePoissonSeriesTerm n x

/-- The sine–hyperbolic-sine formula of (1.5) in [elman2014finite],
with the two hyperbolic sines combined into a centered hyperbolic cosine. -/
noncomputable def squarePoissonSeriesSolution (x : FlowSpace 2) : ℝ :=
  (1 - x 0 ^ 2) / 2 - squarePoissonCorrection x

private theorem sinh_ratio_eq_cosh_ratio {a : ℝ} (ha : 0 < a) (y : ℝ) :
    (Real.sinh (a * (1 + y)) + Real.sinh (a * (1 - y))) / Real.sinh (2 * a) =
      Real.cosh (a * y) / Real.cosh a := by
  rw [show a * (1 + y) = a + a * y by ring, show a * (1 - y) = a - a * y by ring,
    Real.sinh_add, Real.sinh_sub, Real.sinh_two_mul]
  field_simp [(Real.sinh_pos_iff.mpr ha).ne', (Real.cosh_pos a).ne']
  ring

/-- Each term in the square solution has the two-sinh expression of (1.5).
Frequency $k=n+1$ contributes only when $k$ is odd. -/
theorem squarePoissonSeriesTerm_eq_sinh (n : ℕ) (x : FlowSpace 2) :
    let k := (n + 1 : ℕ)
    squarePoissonSeriesTerm n x =
      if Odd k then (16 / Real.pi ^ 3) *
        (Real.sin ((k : ℝ) * Real.pi * (1 + x 0) / 2) *
          (Real.sinh ((k : ℝ) * Real.pi * (1 + x 1) / 2) +
            Real.sinh ((k : ℝ) * Real.pi * (1 - x 1) / 2)) /
          ((k : ℝ) ^ 3 * Real.sinh ((k : ℝ) * Real.pi))) else 0 := by
  dsimp only
  unfold squarePoissonSeriesTerm quadraticSineCoefficient
  by_cases hk : Odd (n + 1)
  · simp only [ite_eq_left hk]
    let a := squareWaveNumber n
    have ha : 2 * a = ((n + 1 : ℕ) : ℝ) * Real.pi := by dsimp [a, squareWaveNumber]; ring
    rw [← sinh_ratio_eq_cosh_ratio (squareWaveNumber_pos n)]
    change _ * Real.sin (a * (1 + x 0)) *
      ((Real.sinh (a * (1 + x 1)) + Real.sinh (a * (1 - x 1))) / Real.sinh (2 * a)) = _
    have harg (t : ℝ) : ((n + 1 : ℕ) : ℝ) * Real.pi * t / 2 = a * t := by
      dsimp [a, squareWaveNumber]
      ring
    rw [harg (1 + x 0), harg (1 + x 1), harg (1 - x 1), ← ha]
    ring
  · simp only [ite_eq_right hk, zero_mul]

private theorem norm_squarePoissonSeriesTerm_le (n : ℕ) (x : FlowSpace 2)
    (hy : x 1 ∈ Icc (-1 : ℝ) 1) :
    ‖squarePoissonSeriesTerm n x‖ ≤ quadraticSineCoefficient n := by
  let a := squareWaveNumber n
  have ha : 0 < a := squareWaveNumber_pos n
  have hsin : ‖Real.sin (a * (1 + x 0))‖ ≤ 1 := by
    rw [Real.norm_eq_abs]
    exact Real.abs_sin_le_one _
  have hcosh : Real.cosh (a * x 1) ≤ Real.cosh a := by
    rw [Real.cosh_le_cosh, abs_mul, abs_of_pos ha]
    simpa only [abs_of_pos ha, mul_one] using
      (mul_le_mul_of_nonneg_left (abs_le.mpr hy) ha.le)
  have hratio : ‖Real.cosh (a * x 1) / Real.cosh a‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (by positivity)]
    exact (div_le_one (Real.cosh_pos _)).mpr hcosh
  unfold squarePoissonSeriesTerm
  rw [norm_mul, norm_mul, Real.norm_of_nonneg (quadraticSineCoefficient_nonneg n)]
  exact (mul_le_of_le_one_right
    (mul_nonneg (quadraticSineCoefficient_nonneg n) (norm_nonneg _)) hratio).trans
    (mul_le_of_le_one_right (quadraticSineCoefficient_nonneg n) hsin)

/-- The correction series converges uniformly on the closed reference square. -/
theorem tendstoUniformlyOn_squarePoissonCorrection :
    TendstoUniformlyOn (fun N x => ∑ n ∈ Finset.range N, squarePoissonSeriesTerm n x)
      squarePoissonCorrection Filter.atTop (closure squareDomain) :=
  tendstoUniformlyOn_tsum_nat quadraticSineCoefficient_summable fun n x hx =>
    norm_squarePoissonSeriesTerm_le n x ((mem_closure_squareDomain_iff x).mp hx).2

/-- The truncated solutions in (1.5) converge uniformly on the closed square. -/
theorem tendstoUniformlyOn_squarePoissonSeriesSolution :
    TendstoUniformlyOn
      (fun N (x : FlowSpace 2) => (1 - x 0 ^ 2) / 2 -
        ∑ n ∈ Finset.range N, squarePoissonSeriesTerm n x)
      squarePoissonSeriesSolution Filter.atTop (closure squareDomain) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp tendstoUniformlyOn_squarePoissonCorrection ε hε]
    with N hN x hx
  have h := hN x hx
  rw [squarePoissonSeriesSolution, Real.dist_eq]
  rw [show (1 - x 0 ^ 2) / 2 - squarePoissonCorrection x -
      ((1 - x 0 ^ 2) / 2 - ∑ n ∈ Finset.range N, squarePoissonSeriesTerm n x) =
      (∑ n ∈ Finset.range N, squarePoissonSeriesTerm n x) - squarePoissonCorrection x by ring]
  rw [abs_sub_comm]
  exact (Real.dist_eq _ _) ▸ h

/-- The square-series solution is continuous up to the boundary. -/
theorem continuousOn_squarePoissonSeriesSolution :
    ContinuousOn squarePoissonSeriesSolution (closure squareDomain) := by
  apply tendstoUniformlyOn_squarePoissonSeriesSolution.continuousOn
  refine Filter.Frequently.of_forall fun N => ?_
  have hterm (n : ℕ) : Continuous (squarePoissonSeriesTerm n) := by
    unfold squarePoissonSeriesTerm
    fun_prop
  exact (show Continuous (fun x : FlowSpace 2 => (1 - x 0 ^ 2) / 2 -
    ∑ n ∈ Finset.range N, squarePoissonSeriesTerm n x) by fun_prop).continuousOn

private theorem squarePoissonSeriesSolution_on_vertical (x : FlowSpace 2)
    (hx : x 0 = -1 ∨ x 0 = 1) : squarePoissonSeriesSolution x = 0 := by
  have hsin (n : ℕ) : Real.sin (squareWaveNumber n * (1 + x 0)) = 0 := by
    rcases hx with hx | hx
    · simp [hx]
    · rw [hx, show (1 : ℝ) + 1 = 2 by norm_num, squareWaveNumber, div_mul_cancel₀ _ two_ne_zero]
      exact Real.sin_nat_mul_pi _
  have hzero : squarePoissonCorrection x = 0 := by
    simp [squarePoissonCorrection, squarePoissonSeriesTerm, hsin]
  unfold squarePoissonSeriesSolution
  rw [hzero]
  rcases hx with hx | hx <;> norm_num [hx]

private theorem squarePoissonSeriesSolution_on_horizontal (x : FlowSpace 2)
    (hx : x 0 ∈ Icc (-1 : ℝ) 1) (hy : x 1 = -1 ∨ x 1 = 1) :
    squarePoissonSeriesSolution x = 0 := by
  let t := Real.pi * (1 + x 0) / 2
  have ht : t ∈ Icc 0 Real.pi := by
    have hxL : 0 ≤ 1 + x 0 := by linarith [hx.1]
    refine ⟨by dsimp [t]; positivity, ?_⟩
    dsimp only [t]
    nlinarith only [mul_le_mul_of_nonneg_left hx.2 Real.pi_pos.le]
  have heq (n : ℕ) :
      squarePoissonSeriesTerm n x =
        quadraticSineCoefficient n * Real.sin (((n + 1 : ℕ) : ℝ) * t) := by
    have hc : Real.cosh (squareWaveNumber n * x 1) = Real.cosh (squareWaveNumber n) := by
      rcases hy with hy | hy <;> simp [hy, Real.cosh_neg]
    rw [squarePoissonSeriesTerm, hc, div_self (Real.cosh_pos _).ne', mul_one]
    congr 2
    unfold squareWaveNumber t
    ring
  have hsum := (hasSum_quadratic_sine_series t ht).tsum_eq
  have hq : 2 * (t * (Real.pi - t)) / Real.pi ^ 2 = (1 - x 0 ^ 2) / 2 := by
    dsimp only [t]
    field_simp [Real.pi_ne_zero]
    ring
  rw [squarePoissonSeriesSolution, squarePoissonCorrection,
    show (fun n => squarePoissonSeriesTerm n x) = _ from funext heq, hsum, hq, sub_self]

/-- The solution in (1.5) has zero value on all four sides of the reference square. -/
theorem squarePoissonSeriesSolution_zero_on_frontier :
    Set.EqOn squarePoissonSeriesSolution 0 (frontier squareDomain) := by
  intro x hx
  rw [isOpen_squareDomain.frontier_eq] at hx
  obtain ⟨h₀, h₁⟩ := (mem_closure_squareDomain_iff x).mp hx.1
  by_cases h : x 0 = -1 ∨ x 0 = 1
  · exact squarePoissonSeriesSolution_on_vertical x h
  · apply squarePoissonSeriesSolution_on_horizontal x h₀
    by_contra! h'
    exact hx.2 ⟨⟨lt_of_le_of_ne h₀.1 (fun he => h (Or.inl he.symm)),
      lt_of_le_of_ne h₀.2 (fun he => h (Or.inr he))⟩,
      ⟨lt_of_le_of_ne h₁.1 (Ne.symm h'.1), lt_of_le_of_ne h₁.2 h'.2⟩⟩

/-- The square solution is the odd-frequency sine–hyperbolic-sine series (1.5). -/
theorem squarePoissonSeriesSolution_eq_series (x : FlowSpace 2) :
    squarePoissonSeriesSolution x = (1 - x 0 ^ 2) / 2 -
      (16 / Real.pi ^ 3) * ∑' n : ℕ,
        let k := (n + 1 : ℕ)
        if Odd k then
          Real.sin ((k : ℝ) * Real.pi * (1 + x 0) / 2) *
            (Real.sinh ((k : ℝ) * Real.pi * (1 + x 1) / 2) +
              Real.sinh ((k : ℝ) * Real.pi * (1 - x 1) / 2)) /
            ((k : ℝ) ^ 3 * Real.sinh ((k : ℝ) * Real.pi))
        else 0 := by
  rw [squarePoissonSeriesSolution, squarePoissonCorrection, ← tsum_mul_left]
  congr 1
  apply tsum_congr
  intro n
  rw [squarePoissonSeriesTerm_eq_sinh]
  dsimp only
  by_cases h : Odd (n + 1) <;> simp only [h, ite_true, ite_false, mul_zero]

private theorem norm_complex_sin_le_exp_abs_im (z : ℂ) :
    ‖Complex.sin z‖ ≤ Real.exp |z.im| := by
  rw [Complex.sin, norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_two]
  calc
    _ ≤ (‖Complex.exp (-z * Complex.I)‖ + ‖Complex.exp (z * Complex.I)‖) / 2 :=
      div_le_div_of_nonneg_right (norm_sub_le _ _) (by norm_num)
    _ = (Real.exp z.im + Real.exp (-z.im)) / 2 := by
      rw [Complex.norm_exp_mul_I, Complex.norm_exp_mul_I, Complex.neg_im, neg_neg]
    _ ≤ _ := by
      have h₁ := Real.exp_le_exp.mpr (le_abs_self z.im)
      have h₂ := Real.exp_le_exp.mpr (neg_le_abs z.im)
      linarith only [h₁, h₂]

private noncomputable def squareComplexTerm (n : ℕ) (z : ℂ) : ℂ :=
  (↑(quadraticSineCoefficient n / Real.cosh (squareWaveNumber n)) : ℂ) *
    Complex.sin ((squareWaveNumber n : ℂ) * (1 + z))

private theorem norm_squareComplexTerm_le (n : ℕ) {r : ℝ} {z : ℂ} (hz : |z.im| ≤ r) :
    ‖squareComplexTerm n z‖ ≤
      2 * quadraticSineCoefficient n * Real.exp (-(1 - r) * squareWaveNumber n) := by
  let a := squareWaveNumber n
  let c := quadraticSineCoefficient n
  have ha : 0 < a := squareWaveNumber_pos n
  have hc : 0 ≤ c := quadraticSineCoefficient_nonneg n
  have hcosh : Real.exp a / 2 ≤ Real.cosh a := by
    rw [Real.cosh_eq]
    linarith only [Real.exp_pos (-a)]
  have harg : ((a : ℂ) * (1 + z)).im = a * z.im := by simp [Complex.mul_im]
  have hratio : Real.exp (a * |z.im|) / Real.cosh a ≤
      2 * Real.exp (-(1 - r) * a) := by
    apply (div_le_iff₀ (Real.cosh_pos _)).mpr
    calc
      _ ≤ Real.exp (a * r) := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hz ha.le)
      _ = 2 * Real.exp (-(1 - r) * a) * (Real.exp a / 2) := by
        rw [show 2 * Real.exp (-(1 - r) * a) * (Real.exp a / 2) =
          Real.exp (-(1 - r) * a) * Real.exp a by ring, ← Real.exp_add]
        congr 1
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hcosh (by positivity)
  change ‖(↑(c / Real.cosh a) : ℂ) * Complex.sin ((a : ℂ) * (1 + z))‖ ≤ _
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg hc (Real.cosh_pos _).le)]
  have hs := norm_complex_sin_le_exp_abs_im ((a : ℂ) * (1 + z))
  rw [harg, abs_mul, abs_of_pos ha] at hs
  calc
    _ ≤ c / Real.cosh a * Real.exp (a * |z.im|) :=
      mul_le_mul_of_nonneg_left hs (div_nonneg hc (Real.cosh_pos _).le)
    _ = c * (Real.exp (a * |z.im|) / Real.cosh a) := by ring
    _ ≤ c * (2 * Real.exp (-(1 - r) * a)) := mul_le_mul_of_nonneg_left hratio hc
    _ = _ := by unfold c a; ring

private theorem summable_squareComplexMajorant {r : ℝ} (hr : r ≤ 1) :
    Summable (fun n => 2 * quadraticSineCoefficient n *
      Real.exp (-(1 - r) * squareWaveNumber n)) := by
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_)
    (quadraticSineCoefficient_summable.mul_left 2)
  · exact mul_nonneg (mul_nonneg (by norm_num) (quadraticSineCoefficient_nonneg n))
      (Real.exp_pos _).le
  · apply mul_le_of_le_one_right (mul_nonneg (by norm_num) (quadraticSineCoefficient_nonneg n))
    exact Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) (squareWaveNumber_pos n).le)

private noncomputable def squareComplexCoordinates : FlowSpace 2 ≃ₗᵢ[ℝ] ℂ :=
  Complex.orthonormalBasisOneI.repr.symm

private theorem squareComplexCoordinates_re (x : FlowSpace 2) :
    (squareComplexCoordinates x).re = x 0 := by
  simp [squareComplexCoordinates, Complex.orthonormalBasisOneI_repr_symm_apply, Complex.mul_re]

private theorem squareComplexCoordinates_im (x : FlowSpace 2) :
    (squareComplexCoordinates x).im = x 1 := by
  simp [squareComplexCoordinates, Complex.orthonormalBasisOneI_repr_symm_apply, Complex.mul_im]

private theorem squareComplexTerm_re (n : ℕ) (x : FlowSpace 2) :
    (squareComplexTerm n (squareComplexCoordinates x)).re = squarePoissonSeriesTerm n x := by
  rw [squareComplexTerm, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.sin_eq]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.one_re, Complex.one_im, zero_mul, mul_zero, sub_zero, zero_add,
    add_zero, Complex.sin_ofReal_re, Complex.sin_ofReal_im, Complex.cosh_ofReal_re,
    Complex.cosh_ofReal_im, Complex.sinh_ofReal_im, Complex.cos_ofReal_im, Complex.I_re,
    Complex.I_im, mul_one,
    squareComplexCoordinates_re, squareComplexCoordinates_im, squarePoissonSeriesTerm]
  ring

private noncomputable def squareComplexSeries (z : ℂ) : ℂ := ∑' n, squareComplexTerm n z

private theorem squareComplexSeries_analyticAt {z : ℂ} (hz : |z.im| < 1) :
    AnalyticAt ℂ squareComplexSeries z := by
  let r := (|z.im| + 1) / 2
  have hr : r ≤ 1 := by dsimp [r]; linarith
  let U : Set ℂ := {w | |w.im| < r}
  have hU : IsOpen U := isOpen_lt Complex.continuous_im.abs continuous_const
  have hzU : z ∈ U := by change |z.im| < r; dsimp [r]; linarith
  have hD : DifferentiableOn ℂ squareComplexSeries U := by
    refine Complex.differentiableOn_tsum_of_summable_norm (summable_squareComplexMajorant hr)
      (fun n => ?_) hU (fun n w hw => norm_squareComplexTerm_le n (le_of_lt hw))
    apply Differentiable.differentiableOn
    unfold squareComplexTerm
    fun_prop
  exact hD.analyticOnNhd hU z hzU

private theorem squareComplexSeries_re (x : FlowSpace 2) (hx : x ∈ squareDomain) :
    (squareComplexSeries (squareComplexCoordinates x)).re = squarePoissonCorrection x := by
  have hle : |(squareComplexCoordinates x).im| ≤ 1 := by
    rw [squareComplexCoordinates_im]
    exact abs_le.mpr ⟨hx.2.1.le, hx.2.2.le⟩
  have hs : Summable (fun n => squareComplexTerm n (squareComplexCoordinates x)) :=
    (summable_squareComplexMajorant (r := 1) le_rfl).of_norm_bounded
      (fun n => norm_squareComplexTerm_le n hle)
  have hR := (Complex.reCLM.hasSum hs.hasSum).tsum_eq
  simpa only [Complex.reCLM_apply, squareComplexTerm_re, squareComplexSeries,
    squarePoissonCorrection] using hR.symm

/-- The sine series is harmonic throughout the open reference square. -/
theorem harmonicOnNhd_squarePoissonCorrection :
    HarmonicOnNhd squarePoissonCorrection squareDomain := by
  intro x hx
  let e := squareComplexCoordinates
  let v (z : ℂ) := (squareComplexSeries z).re
  have him : |(e x).im| < 1 := by
    rw [show (e x).im = x 1 from squareComplexCoordinates_im x]
    exact abs_lt.mpr ⟨hx.2.1, hx.2.2⟩
  have hH : HarmonicAt v (e x) := (squareComplexSeries_analyticAt him).harmonicAt_re
  have heq : squarePoissonCorrection =ᶠ[nhds x] v ∘ e := by
    filter_upwards [isOpen_squareDomain.mem_nhds hx] with y hy
    exact (squareComplexSeries_re y hy).symm
  refine (harmonicAt_congr_nhds heq).mpr ⟨hH.1.comp x e.contDiff.contDiffAt, ?_⟩
  filter_upwards [e.continuous.continuousAt.eventually hH.2] with y hy
  rw [e.laplacian_comp_right]
  exact hy

private theorem laplacian_square_base (x : FlowSpace 2) :
    Δ (fun y : FlowSpace 2 => ((1 - y 0 ^ 2) / 2 : ℝ)) x = -1 := by
  let P : FlowSpace 2 →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hf (y : FlowSpace 2) :
      HasFDerivAt (fun z : FlowSpace 2 => (1 - z 0 ^ 2) / 2) (-(P y) • P) y := by
    have hp := (P.hasFDerivAt (x := y)).pow 2
    convert ((hp.const_sub 1).const_mul (1 / 2 : ℝ)) using 1
    · ext z
      change (1 - P z ^ 2) / 2 = (1 / 2) * (1 - P z ^ 2)
      ring
    · ext z
      simp
      ring
  have hD : fderiv ℝ (fun y : FlowSpace 2 => (1 - y 0 ^ 2) / 2) =
      fun y => -(P y) • P := funext fun y => (hf y).fderiv
  have hD2 : fderiv ℝ (fun y : FlowSpace 2 => -(P y) • P) x = (-P).smulRight P :=
    ((P.hasFDerivAt (x := x)).neg.smul_const P).fderiv
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ (EuclideanSpace.basisFun (Fin 2) ℝ)]
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one, hD, hD2]
  simp [Fin.sum_univ_two, P, EuclideanSpace.single]

/-- **Example 1.1.1** of [elman2014finite]. The sine–hyperbolic-sine
series (1.5) defines a continuous solution on the closed square that is $C^2$
in its interior, with source one and zero boundary values. -/
theorem example_1_1_1 :
    ContinuousOn squarePoissonSeriesSolution (closure squareDomain) ∧
      ContDiffOn ℝ 2 squarePoissonSeriesSolution squareDomain ∧
      poissonBoundaryProblem squareDomain 0 1 0 0 1 squarePoissonSeriesSolution := by
  let b (x : FlowSpace 2) := (1 - x 0 ^ 2) / 2
  have hb : ContDiff ℝ 2 b := by unfold b; fun_prop
  refine ⟨continuousOn_squarePoissonSeriesSolution,
    hb.contDiffOn.sub harmonicOnNhd_squarePoissonCorrection.contDiffOn,
    (poissonBoundaryProblem_dirichlet_iff ..).2 ⟨?_, squarePoissonSeriesSolution_zero_on_frontier⟩⟩
  intro x hx
  change -Δ (b - squarePoissonCorrection) x = 1
  have hh := harmonicOnNhd_squarePoissonCorrection x hx
  rw [hb.contDiffAt.laplacian_sub hh.1, laplacian_square_base x]
  have hzero : Δ squarePoissonCorrection x = 0 := hh.2.self_of_nhds
  simp only [hzero, sub_zero, neg_neg]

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
