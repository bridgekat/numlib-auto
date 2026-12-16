/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.PDE.Elliptic.Spectral
import Numlib.Analysis.Sobolev.WeakDeriv.Cutoff
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.Section01
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Elman, Silvester and Wathen, Section 5.1: Reference problems

The tracking problem of [elman2014finite] seeks a state $y$ close to a prescribed target
$\widehat y$ by choosing the distributed Poisson source $u$. The objective measures the
squared $L^2$ errors of the state and the control, with regularization parameter $\beta$.
The variational state equation uses the Dirichlet form of
`Numlib.Analysis.PDE.Elliptic.Dirichlet`.

## Main definitions

* Equation (5.1), `ElmanSilvesterWathen.Chapter05.equation_5_1` gives the tracking objective.
* Equation (5.2), `ElmanSilvesterWathen.Chapter05.equation_5_2` gives the weak Poisson constraint.
* Equation (5.3), `ElmanSilvesterWathen.Chapter05.equation_5_3` fixes the Dirichlet datum.
* Example 5.1.1, `ElmanSilvesterWathen.Chapter05.example_5_1_1` has a biquadratic target
  supported on one quadrant.
* Example 5.1.2, `ElmanSilvesterWathen.Chapter05.example_5_1_2` has an indicator target and zero
  Dirichlet data.
* Example 5.1.3, `ElmanSilvesterWathen.Chapter05.example_5_1_3` has a sine-product target and zero
  Dirichlet data.
* Example 5.1.4, `ElmanSilvesterWathen.Chapter05.example_5_1_4` has a Gaussian target on the
  L-shaped domain and matching Dirichlet data.

## Main results

* `ElmanSilvesterWathen.Chapter05.control_norm_tendsto_zero` gives the large-regularization
  limit for controls.
* `ElmanSilvesterWathen.Chapter05.state_tendsto_harmonic` gives convergence of the states to the
  harmonic state on bounded open sets of positive dimension.

## Conventions

* The Dirichlet datum is specified by an $H^1$ lift $G$. The boundary condition is
  $y-G\in H^1_0(\Omega)$.

## Not formalized

* The finite element degree comparison in Example 5.1.1 requires rectangular finite
  element spaces.
* The optimality verification for the explicit pair in Example 5.1.3 is pending.
* The identification of the traces of the benchmark lifts with the stated boundary
  functions is pending.
* The benchmark computation and control comparisons in Examples 5.1.1–5.1.4 are numerical.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace Topology

namespace ElmanSilvesterWathen.Chapter05

noncomputable section

/-- The space of square-integrable sources and targets on an open set $\Omega$. -/
abbrev ControlL2 {N : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin N))) :=
  Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))

variable {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}

/-- The bounded inclusion $H^1(\Omega)\to L^2(\Omega)$ used in the tracking term. -/
abbrev stateL2 (Ω : Opens (EuclideanSpace ℝ (Fin N))) :
    SobolevEuclidean N 1 2 Ω →L[ℝ] ControlL2 Ω :=
  SobolevMultiIndex.fnL ℝ (EuclideanSpace.basisFun (Fin N) ℝ).toBasis 1 2 Ω volume

/-- **Equation (5.1)** of [elman2014finite]. For $y\in H^1(\Omega)$ and $u,\widehat y\in
L^2(\Omega)$, the **tracking objective** is
$$J_\beta(y,u)=\tfrac12\|y-\widehat y\|_{L^2}^2 + \tfrac\beta2\|u\|_{L^2}^2.$$
The formula is defined for real $\beta$, and the minimization problem requires $\beta\ge 0$. -/
def equation_5_1 (β : ℝ) (target : ControlL2 Ω)
    (y : SobolevEuclidean N 1 2 Ω) (u : ControlL2 Ω) : ℝ :=
  ‖stateL2 Ω y - target‖ ^ 2 / 2 + (β / 2) * ‖u‖ ^ 2

/-- The objective with zero control is half the squared tracking error. -/
@[simp] theorem equation_5_1_zero_control (β : ℝ) (target : ControlL2 Ω)
    (y : SobolevEuclidean N 1 2 Ω) :
    equation_5_1 β target y 0 = ‖stateL2 Ω y - target‖ ^ 2 / 2 := by
  simp [equation_5_1]

/-- **Equation (5.2)** of [elman2014finite]. The state constraint $-\Delta y=u$ in $\Omega$
means $\int_\Omega \nabla y\cdot\nabla v=\int_\Omega uv$ for every $v\in H^1_0(\Omega)$. -/
def equation_5_2 (y : SobolevEuclidean N 1 2 Ω) (u : ControlL2 Ω) : Prop :=
  Elliptic.IsWeakSolution (Elliptic.dirichletForm Ω) (SobolevEuclideanZero N 1 2 Ω) y u

/-- The weak state equation is the equality of the Dirichlet form and the load on every
homogeneous test. -/
theorem equation_5_2_iff {y : SobolevEuclidean N 1 2 Ω} {u : ControlL2 Ω} :
    equation_5_2 y u ↔ ∀ v ∈ SobolevEuclideanZero N 1 2 Ω,
      Elliptic.dirichletForm Ω y v = Elliptic.load Ω u v :=
  Elliptic.isWeakSolution_iff

/-- **Equation (5.3)** of [elman2014finite]. The state $y$ has the prescribed Dirichlet datum
represented by a lift $G\in H^1(\Omega)$ if $y-G\in H^1_0(\Omega)$. -/
def equation_5_3 (G y : SobolevEuclidean N 1 2 Ω) : Prop :=
  y ∈ Elliptic.admissibleSet Ω G

/-- The state has the prescribed boundary datum precisely when its difference from the lift
lies in the homogeneous Sobolev space. -/
theorem equation_5_3_iff {G y : SobolevEuclidean N 1 2 Ω} :
    equation_5_3 G y ↔ y - G ∈ SobolevEuclideanZero N 1 2 Ω :=
  Elliptic.mem_admissibleSet_iff Ω

/-- Lifts that differ by a zero-boundary function prescribe the same Dirichlet condition. -/
theorem equation_5_3_congr {G G' y : SobolevEuclidean N 1 2 Ω}
    (h : G - G' ∈ SobolevEuclideanZero N 1 2 Ω) :
    equation_5_3 G y ↔ equation_5_3 G' y := by
  simp only [equation_5_3, Elliptic.admissibleSet_eq_of_sub_mem Ω h]

/-- A state and distributed source are feasible when they satisfy the weak Poisson equation and
the prescribed Dirichlet condition. -/
def poissonControlFeasible (G : SobolevEuclidean N 1 2 Ω) :
    Set (SobolevEuclidean N 1 2 Ω × ControlL2 Ω) :=
  {z | equation_5_2 z.1 z.2 ∧ equation_5_3 G z.1}

/-- A pair belongs to the feasible set precisely when both constraints hold. -/
@[simp] theorem mem_poissonControlFeasible {G y : SobolevEuclidean N 1 2 Ω} {u : ControlL2 Ω} :
    (y, u) ∈ poissonControlFeasible G ↔ equation_5_2 y u ∧ equation_5_3 G y :=
  Iff.rfl

/-- **Chapter 5** of [elman2014finite], equations (5.1)–(5.3). A state-control pair solves
the **distributed Poisson control problem** if $\beta\ge 0$ and it minimizes the tracking
objective among feasible pairs. -/
def distributedPoissonControl (β : ℝ) (target : ControlL2 Ω)
    (G y : SobolevEuclidean N 1 2 Ω) (u : ControlL2 Ω) : Prop :=
  0 ≤ β ∧ (y, u) ∈ poissonControlFeasible G ∧
    IsMinOn (fun z => equation_5_1 β target z.1 z.2) (poissonControlFeasible G) (y, u)

/-- A solution satisfies both constraints and has objective no larger than any feasible pair. -/
theorem distributedPoissonControl_iff {β : ℝ} {target : ControlL2 Ω}
    {G y : SobolevEuclidean N 1 2 Ω} {u : ControlL2 Ω} :
    distributedPoissonControl β target G y u ↔
      0 ≤ β ∧ equation_5_2 y u ∧ equation_5_3 G y ∧
        ∀ (z : SobolevEuclidean N 1 2 Ω) (v : ControlL2 Ω),
          equation_5_2 z v → equation_5_3 G z →
            equation_5_1 β target y u ≤ equation_5_1 β target z v := by
  rw [distributedPoissonControl, isMinOn_iff]
  constructor
  · intro ⟨hβ, ⟨hy, hg⟩, hm⟩
    refine ⟨hβ, hy, hg, fun z v hz hv => ?_⟩
    exact hm (z, v) ⟨hz, hv⟩
  · intro ⟨hβ, hy, hg, h⟩
    exact ⟨hβ, ⟨hy, hg⟩, fun ⟨z, v⟩ ⟨hz, hv⟩ => h z v hz hv⟩

/-- Comparing an optimal pair with the harmonic state having the same boundary data gives
$\beta\|u\|_{L^2}^2\le \|y_0-\widehat y\|_{L^2}^2$. -/
theorem control_norm_sq_le {β : ℝ} {target : ControlL2 Ω}
    {G y y₀ : SobolevEuclidean N 1 2 Ω} {u : ControlL2 Ω}
    (h : distributedPoissonControl β target G y u)
    (h₀ : equation_5_2 y₀ 0) (hg₀ : equation_5_3 G y₀) :
    β * ‖u‖ ^ 2 ≤ ‖stateL2 Ω y₀ - target‖ ^ 2 := by
  have hp := (distributedPoissonControl_iff.mp h).2.2.2 y₀ 0 h₀ hg₀
  rw [equation_5_1_zero_control] at hp
  change ‖stateL2 Ω y - target‖ ^ 2 / 2 + (β / 2) * ‖u‖ ^ 2 ≤ _ at hp
  nlinarith only [hp, sq_nonneg ‖stateL2 Ω y - target‖]

/-- **Chapter 5** of [elman2014finite], large regularization limit. If $y_0$ is the harmonic state
with the prescribed Dirichlet data and $(y_\beta,u_\beta)$ minimizes the tracking problem for
each $\beta>0$, then $u_\beta\to0$ in $L^2(\Omega)$ as $\beta\to+\infty$. -/
theorem control_norm_tendsto_zero {target : ControlL2 Ω}
    {G y₀ : SobolevEuclidean N 1 2 Ω}
    {y : ℝ → SobolevEuclidean N 1 2 Ω} {u : ℝ → ControlL2 Ω}
    (h₀ : equation_5_2 y₀ 0) (hg₀ : equation_5_3 G y₀)
    (h : ∀ β > 0, distributedPoissonControl β target G (y β) (u β)) :
    Tendsto u atTop (𝓝 0) := by
  let C := ‖stateL2 Ω y₀ - target‖ ^ 2
  have hC : Tendsto (fun β : ℝ => C / β) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using
      (tendsto_const_nhds (x := C)).mul tendsto_inv_atTop_zero
  have hs : Tendsto (fun β : ℝ => Real.sqrt (C / β)) atTop (𝓝 0) := by
    change Tendsto (Real.sqrt ∘ fun β : ℝ => C / β) atTop (𝓝 0)
    simpa only [Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hC
  refine squeeze_zero_norm' ?_ hs
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
  have hbound : ‖u β‖ ^ 2 ≤ C / β := (le_div_iff₀ hβ).mpr (by
    rw [mul_comm]
    exact control_norm_sq_le (h β hβ) h₀ hg₀)
  calc
    ‖u β‖ = Real.sqrt (‖u β‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt (C / β) := Real.sqrt_le_sqrt hbound

/-- On a bounded open set of positive dimension, the states of the regularized problem
converge in $H^1(\Omega)$ to the harmonic state with the same boundary data as
$\beta\to+\infty$, provided a minimizing pair is given for each $\beta>0$. -/
theorem state_tendsto_harmonic {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin (d + 1)))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))))
    {target : ControlL2 Ω} {G y₀ : SobolevEuclidean (d + 1) 1 2 Ω}
    {y : ℝ → SobolevEuclidean (d + 1) 1 2 Ω} {u : ℝ → ControlL2 Ω}
    (h₀ : equation_5_2 y₀ 0) (hg₀ : equation_5_3 G y₀)
    (h : ∀ β > 0, distributedPoissonControl β target G (y β) (u β)) :
    Tendsto y atTop (𝓝 y₀) := by
  let K := SobolevEuclideanZero (d + 1) 1 2 Ω
  let a := Elliptic.dirichletForm Ω
  have ha : (a.restrict K).IsCoercive := Elliptic.dirichletForm_restrict_isCoercive Ω hΩ
  let S := K.subtypeL.comp (Elliptic.solutionMap Ω a ha)
  have hS : Tendsto (fun β => y₀ + S (u β)) atTop (𝓝 y₀) := by
    have ht := S.continuous.tendsto 0 |>.comp (control_norm_tendsto_zero h₀ hg₀ h)
    have hsum := (tendsto_const_nhds (x := y₀)).add ht
    simpa only [Function.comp_apply, map_zero, add_zero] using hsum
  refine hS.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
  obtain ⟨_, hy, hg, _⟩ := distributedPoissonControl_iff.mp (h β hβ)
  have hd : y β - y₀ ∈ K := by
    rw [show y β - y₀ = (y β - G) - (y₀ - G) by abel]
    exact K.sub_mem (equation_5_3_iff.mp hg) (equation_5_3_iff.mp hg₀)
  have he : IsGalerkinSolution a (Elliptic.load Ω (u β)) K (y β - y₀) := by
    refine ⟨hd, fun v hv => ?_⟩
    dsimp only [a]
    rw [map_sub, sub_apply, equation_5_2_iff.mp hy v hv,
      equation_5_2_iff.mp h₀ v hv, Elliptic.load_apply_inner _ 0, inner_zero_left, sub_zero]
  have hdiff : y β - y₀ = S (u β) :=
    Elliptic.eq_solutionMap_of_isGalerkinSolution Ω a ha he
  rw [← hdiff]
  abel

/-! ### The reference data -/

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

private def closedRectangle (lo hi : Fin 2 → ℝ) : Set ℝ² :=
  (PiLp.homeomorph 2 (fun _ : Fin 2 => ℝ)) ⁻¹' (Set.univ.pi fun i => Set.Icc (lo i) (hi i))

private theorem isCompact_closedRectangle (lo hi : Fin 2 → ℝ) :
    IsCompact (closedRectangle lo hi) :=
  (PiLp.homeomorph 2 (fun _ : Fin 2 => ℝ)).isCompact_preimage.mpr
    (isCompact_univ_pi fun _ => isCompact_Icc)

private theorem mem_closedRectangle {lo hi : Fin 2 → ℝ} {x : ℝ²} :
    x ∈ closedRectangle lo hi ↔ ∀ i : Fin 2, x i ∈ Set.Icc (lo i) (hi i) := by
  change (∀ i ∈ Set.univ, x i ∈ Set.Icc (lo i) (hi i)) ↔ _
  simp only [Set.mem_univ, forall_true_left]

/-- **Section 5.1** of [elman2014finite]. The square reference domain is $(-1,1)^2$. -/
def squareControlDomain : Opens ℝ² :=
  ⟨Chapter01.squareDomain, Chapter01.isOpen_squareDomain⟩

private theorem closure_square_subset :
    closure (squareControlDomain : Set ℝ²) ⊆ closedRectangle ![-1, -1] ![1, 1] := by
  refine closure_minimal ?_ (isCompact_closedRectangle _ _).isClosed
  intro x hx
  change x 0 ∈ Set.Ioo (-1) 1 ∧ x 1 ∈ Set.Ioo (-1) 1 at hx
  rw [mem_closedRectangle]
  intro i
  fin_cases i
  · exact Ioo_subset_Icc_self hx.1
  · exact Ioo_subset_Icc_self hx.2

private theorem isCompact_closure_square :
    IsCompact (closure (squareControlDomain : Set ℝ²)) :=
  (isCompact_closedRectangle _ _).of_isClosed_subset isClosed_closure closure_square_subset

/-- **Section 5.1** of [elman2014finite]. The L-shaped reference domain is the open
square with the lower-left quadrant removed. -/
def lShapedControlDomain : Opens ℝ² :=
  ⟨Chapter01.lShapedDomain, Chapter01.isOpen_lShapedDomain⟩

private theorem isCompact_closure_lShape :
    IsCompact (closure (lShapedControlDomain : Set ℝ²)) :=
  isCompact_closure_square.of_isClosed_subset isClosed_closure
    (closure_mono Set.sdiff_subset)

/-- Data for a reference problem consist of a square-integrable target and an $H^1$ lift of
the prescribed boundary values. The regularization parameter is supplied separately. -/
structure PoissonControlData (Ω : Opens ℝ²) where
  /-- The target $\widehat y\in L^2(\Omega)$. -/
  target : ControlL2 Ω
  /-- The lift $G\in H^1(\Omega)$ of the prescribed Dirichlet data. -/
  lift : SobolevEuclidean 2 1 2 Ω

/-- The closed lower-left quadrant $[-1,0]^2$ used in Examples 5.1.1 and 5.1.2. -/
def lowerLeftQuadrant : Set ℝ² :=
  closedRectangle ![-1, -1] ![0, 0]

/-- On the closed square, the first target is $x_1^2 x_2^2$ on $[-1,0]^2$ and zero elsewhere. -/
def biquadraticTarget (x : ℝ²) : ℝ :=
  min (x 0) 0 ^ 2 * min (x 1) 0 ^ 2

private theorem contDiff_min_zero_sq : ContDiff ℝ 1 (fun x : ℝ => min x 0 ^ 2) := by
  have hd (x : ℝ) : HasDerivAt (fun t : ℝ => min t 0 ^ 2) (2 * min x 0) x := by
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · rw [min_eq_left hx.le]
      have hs : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
        simpa using (hasDerivAt_pow 2 x)
      apply hs.congr_of_eventuallyEq
      filter_upwards [isOpen_Iio.mem_nhds hx] with t ht
      exact congrArg (fun s : ℝ => s ^ 2) (min_eq_left (show t < 0 from ht).le)
    · simp only [min_self, mul_zero]
      have hl : HasDerivWithinAt (fun t : ℝ => min t 0 ^ 2) 0 (Set.Iic 0) 0 := by
        have h : HasDerivAt (fun t : ℝ => t ^ 2) 0 0 := by
          simpa using (hasDerivAt_pow 2 (0 : ℝ))
        exact h.hasDerivWithinAt.congr (fun t ht => by rw [min_eq_left (show t ≤ 0 from ht)])
          (by simp)
      have hr : HasDerivWithinAt (fun t : ℝ => min t 0 ^ 2) 0 (Set.Ici 0) 0 :=
        (hasDerivAt_const (0 : ℝ) (0 : ℝ)).hasDerivWithinAt.congr
          (fun t ht => by rw [min_eq_right (show 0 ≤ t from ht), zero_pow (by decide)]) (by simp)
      simpa [Set.Iic_union_Ici] using hl.union hr
    · rw [min_eq_right hx.le, mul_zero]
      apply (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
      filter_upwards [isOpen_Ioi.mem_nhds (show x ∈ Ioi 0 from hx)] with t ht
      rw [min_eq_right (show 0 < t from ht).le, zero_pow (by decide)]
  refine contDiff_one_iff_deriv.mpr ⟨fun x => (hd x).differentiableAt, ?_⟩
  rw [show deriv (fun x : ℝ => min x 0 ^ 2) = (fun x => 2 * min x 0) from
    funext fun x => (hd x).deriv]
  exact continuous_const.mul (continuous_id.min continuous_const)

private theorem contDiff_biquadraticTarget : ContDiff ℝ 1 biquadraticTarget :=
  (contDiff_min_zero_sq.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff).mul
    (contDiff_min_zero_sq.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff)

private theorem exists_h1_of_contDiff {Ω : Opens ℝ²} {f : ℝ² → ℝ}
    (hc : IsCompact (closure (Ω : Set ℝ²))) (hf : ContDiff ℝ 1 f) :
    ∃ G : SobolevEuclidean 2 1 2 Ω,
      SobolevMultiIndex.fn G =ᵐ[volume.restrict (Ω : Set ℝ²)] f := by
  apply MemSobolevMultiIndex.exists_sobolevMultiIndex
  apply MemSobolev.memSobolevMultiIndex
  refine ⟨hf.continuous.memLp_restrict_of_isCompact_closure hc, fun n hn => ⟨_,
    ContDiffOn.hasWeakIteratedFDerivOn hf.contDiffOn (by exact_mod_cast hn), ?_⟩⟩
  exact (hf.continuous_iteratedFDeriv (m := n) (by exact_mod_cast hn))
    |>.memLp_restrict_of_isCompact_closure hc

/-- **Example 5.1.1** of [elman2014finite]. On the square the target is
$x_1^2x_2^2$ on $[-1,0]^2$ and zero on the other quadrants. The Dirichlet datum is the
restriction of the same continuous target to the boundary. -/
def example_5_1_1 : PoissonControlData squareControlDomain :=
  let G := (exists_h1_of_contDiff isCompact_closure_square contDiff_biquadraticTarget).choose
  ⟨stateL2 squareControlDomain G, G⟩

/-- On the closed reference square, the biquadratic formula is the polynomial on the
lower-left quadrant and is zero off that quadrant. -/
theorem biquadraticTarget_eq_of_mem_closure {x : ℝ²}
    (hx : x ∈ closure (squareControlDomain : Set ℝ²)) :
    biquadraticTarget x = lowerLeftQuadrant.indicator (fun x : ℝ² => x 0 ^ 2 * x 1 ^ 2) x := by
  classical
  have hbox := mem_closedRectangle.mp (closure_square_subset hx)
  have h₀ : -1 ≤ x 0 := (hbox 0).1
  have h₁ : -1 ≤ x 1 := (hbox 1).1
  have hmem : x ∈ lowerLeftQuadrant ↔ x 0 ≤ 0 ∧ x 1 ≤ 0 := by
    simp [lowerLeftQuadrant, mem_closedRectangle, Fin.forall_fin_two, h₀, h₁]
  by_cases hx₀ : x 0 ≤ 0 <;> by_cases hx₁ : x 1 ≤ 0 <;>
    simp [biquadraticTarget, Set.indicator, hmem, hx₀, hx₁, le_of_not_ge]

/-- The lift in Example 5.1.1 represents the biquadratic target almost everywhere. -/
theorem example_5_1_1_lift_ae :
    SobolevMultiIndex.fn example_5_1_1.lift =ᵐ[volume.restrict (squareControlDomain : Set ℝ²)]
      biquadraticTarget :=
  (exists_h1_of_contDiff isCompact_closure_square contDiff_biquadraticTarget).choose_spec

/-- The second target is the indicator of $[-1,0]^2$. -/
def discontinuousTarget : ℝ² → ℝ := lowerLeftQuadrant.indicator (fun _ => 1)

private theorem memLp_discontinuousTarget :
    MemLp discontinuousTarget 2 (volume.restrict (squareControlDomain : Set ℝ²)) :=
  (Continuous.memLp_restrict_of_isCompact_closure isCompact_closure_square
    (continuous_const : Continuous (fun _ : ℝ² => (1 : ℝ)))).indicator
      (isCompact_closedRectangle _ _).isClosed.measurableSet.nullMeasurableSet

/-- **Example 5.1.2** of [elman2014finite]. On the square the target is the indicator of
$[-1,0]^2$ and the Dirichlet datum is zero. -/
def example_5_1_2 : PoissonControlData squareControlDomain :=
  ⟨memLp_discontinuousTarget.toLp discontinuousTarget, 0⟩

/-- The target class in Example 5.1.2 is represented by the quadrant indicator. -/
theorem example_5_1_2_target_ae :
    (example_5_1_2.target : ℝ² → ℝ) =ᵐ[volume.restrict (squareControlDomain : Set ℝ²)]
      discontinuousTarget :=
  memLp_discontinuousTarget.coeFn_toLp

/-- The third target is $\sin(\pi x_1)\sin(\pi x_2)$. -/
def sineTarget (x : ℝ²) : ℝ :=
  Real.sin (Real.pi * x 0) * Real.sin (Real.pi * x 1)

private theorem contDiff_sineTarget : ContDiff ℝ 2 sineTarget :=
  (Real.contDiff_sin.comp
    (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff)).mul
    (Real.contDiff_sin.comp
      (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff))

/-- **Example 5.1.3** of [elman2014finite]. On the square the target is
$\sin(\pi x_1)\sin(\pi x_2)$ and the Dirichlet datum is zero. -/
def example_5_1_3 : PoissonControlData squareControlDomain :=
  ⟨(contDiff_sineTarget.continuous.memLp_restrict_of_isCompact_closure
    isCompact_closure_square).toLp sineTarget, 0⟩

/-- The target class in Example 5.1.3 is represented by the sine product. -/
theorem example_5_1_3_target_ae :
    (example_5_1_3.target : ℝ² → ℝ) =ᵐ[volume.restrict (squareControlDomain : Set ℝ²)]
      sineTarget :=
  (contDiff_sineTarget.continuous.memLp_restrict_of_isCompact_closure
    isCompact_closure_square).coeFn_toLp

/-- The explicit state of Example 5.1.3 is $\widehat y/(1+4\beta\pi^4)$. -/
def example_5_1_3_state (β : ℝ) (x : ℝ²) : ℝ :=
  sineTarget x / (1 + 4 * β * Real.pi ^ 4)

/-- The sine-product state in Example 5.1.3 vanishes on the boundary of the square. -/
theorem example_5_1_3_state_eq_zero_on_frontier (β : ℝ) :
    EqOn (example_5_1_3_state β) 0 (frontier (squareControlDomain : Set ℝ²)) := by
  intro x hx
  have hbox := mem_closedRectangle.mp (closure_square_subset (frontier_subset_closure hx))
  have h₀ : -1 ≤ x 0 ∧ x 0 ≤ 1 := hbox 0
  have h₁ : -1 ≤ x 1 ∧ x 1 ≤ 1 := hbox 1
  rw [frontier, squareControlDomain.isOpen.interior_eq] at hx
  have hface : x 0 = -1 ∨ x 0 = 1 ∨ x 1 = -1 ∨ x 1 = 1 := by
    by_contra! h
    exact hx.2 ⟨⟨lt_of_le_of_ne h₀.1 (Ne.symm h.1), lt_of_le_of_ne h₀.2 h.2.1⟩,
      ⟨lt_of_le_of_ne h₁.1 (Ne.symm h.2.2.1), lt_of_le_of_ne h₁.2 h.2.2.2⟩⟩
  rcases hface with h | h | h | h <;>
    simp [example_5_1_3_state, sineTarget, h, Real.sin_neg, Real.sin_pi]

/-- The explicit control of Example 5.1.3 is $2\pi^2\widehat y/(1+4\beta\pi^4)$. -/
def example_5_1_3_control (β : ℝ) (x : ℝ²) : ℝ :=
  2 * Real.pi ^ 2 * sineTarget x / (1 + 4 * β * Real.pi ^ 4)

/-- The fourth target is the Gaussian $\exp(-(x_1^2+x_2^2))$. -/
def gaussianTarget (x : ℝ²) : ℝ :=
  Real.exp (-(x 0 ^ 2 + x 1 ^ 2))

private theorem contDiff_gaussianTarget : ContDiff ℝ 1 gaussianTarget :=
  Real.contDiff_exp.comp (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.pow 2).add
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.pow 2)).neg

/-- **Example 5.1.4** of [elman2014finite]. The target on the L-shaped domain is
$\exp(-(x_1^2+x_2^2))$ and its restriction to the boundary gives the Dirichlet datum. -/
def example_5_1_4 : PoissonControlData lShapedControlDomain :=
  let G := (exists_h1_of_contDiff isCompact_closure_lShape contDiff_gaussianTarget).choose
  ⟨stateL2 lShapedControlDomain G, G⟩

/-- The lift in Example 5.1.4 represents the Gaussian target almost everywhere. -/
theorem example_5_1_4_lift_ae :
    SobolevMultiIndex.fn example_5_1_4.lift =ᵐ[volume.restrict (lShapedControlDomain : Set ℝ²)]
      gaussianTarget :=
  (exists_h1_of_contDiff isCompact_closure_lShape contDiff_gaussianTarget).choose_spec

end

end ElmanSilvesterWathen.Chapter05
