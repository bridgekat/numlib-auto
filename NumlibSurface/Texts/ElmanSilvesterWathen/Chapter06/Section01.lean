/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.Section01
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.Section02
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter06.Section02
import Numlib.FiniteElement.AdvectionDiffusion
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Elman, Silvester and Wathen, Section 6.1: Reference problems

Section 6.1 of [elman2014finite] gives the scalar convection–diffusion equation, its reduced
equation and nondimensionalization, and reference problems on the square.

## Deviations from the source

* **Example 6.1.1** (typo). The exponent in (6.7) is $(y-1)/\epsilon$. It is negative inside the
  square, as required for decay away from the top.
* **Examples 6.1.3 and 6.1.4** (reading). Discontinuous boundary values are specified on the open
  faces as pointwise benchmark data.

## Not formalized

* The side-wall polynomial coefficients of Example 6.1.2 are unspecified in the text and figure.
  Characteristic and interior layer asymptotics require separate estimates.
* General existence of a stream function and local parametrization of regular level curves remain
  open. The wall jumps are pointwise data. Sobolev trace admissibility requires a separate analysis.
* The outflow derivative limit of Problem 6.1 is pending. Its outflow point is the physical endpoint
  $L$, which is $1$ in normalized coordinates.

* **Example 6.1, additional boundary-layer estimates.** Uniform estimates at the inflow corners
  require trace liftings and regularity for discontinuous or mixed boundary data.
-/

open Filter Set TopologicalSpace
open scoped InnerProductSpace Laplacian Topology

namespace ElmanSilvesterWathen.Chapter06

local notation "V" => FlowSpace 2

section Equations

variable {n : ℕ}

/-- The convection term $w\cdot\nabla u$ in the reduced equation (6.3) of
[elman2014finite]. -/
noncomputable def classicalConvection (w : FlowSpace n → FlowSpace n)
    (u : FlowSpace n → ℝ) (x : FlowSpace n) : ℝ :=
  ⟪w x, gradient u x⟫_ℝ

/-- The classical differential operator $-\epsilon\Delta+w\cdot\nabla$ in
(6.1) of [elman2014finite], using the wind and diffusion signs of §6.2. -/
noncomputable def convectionDiffusionOperator (ε : ℝ) (w : FlowSpace n → FlowSpace n)
    (u : FlowSpace n → ℝ) (x : FlowSpace n) : ℝ :=
  -ε * Δ u x + classicalConvection w u x

/-- The classical boundary value problem (6.1)–(6.2) of [elman2014finite].
The Neumann datum is the outward normal derivative, with the diffusion factor
placed in the weak load of (6.11). -/
def IsClassicalConvectionDiffusionSolution (Ω : Opens (FlowSpace n))
    (ΓD ΓN : Set (FlowSpace n)) (normal w : FlowSpace n → FlowSpace n)
    (ε : ℝ) (f gD gN u : FlowSpace n → ℝ) : Prop :=
  0 < ε ∧ ContDiffOn ℝ 2 u (Ω : Set (FlowSpace n)) ∧
    ContinuousOn u (closure (Ω : Set (FlowSpace n))) ∧
    EqOn (convectionDiffusionOperator ε w u) f Ω ∧ EqOn u gD ΓD ∧
    ∀ x ∈ ΓN, DifferentiableAt ℝ u x ∧ fderiv ℝ u x (normal x) = gN x

/-- Inflow, characteristic boundary, and outflow sets for a prescribed outward normal. -/
structure WindBoundaryParts (X : Type*) where
  inflow : Set X
  characteristic : Set X
  outflow : Set X

/-- Partition a boundary by the sign of the wind's outward normal component. -/
def windBoundaryParts (Γ : Set (FlowSpace n)) (w normal : FlowSpace n → FlowSpace n) :
    WindBoundaryParts (FlowSpace n) where
  inflow := {x ∈ Γ | ⟪w x, normal x⟫_ℝ < 0}
  characteristic := {x ∈ Γ | ⟪w x, normal x⟫_ℝ = 0}
  outflow := {x ∈ Γ | 0 < ⟪w x, normal x⟫_ℝ}

/-- Every boundary point is classified by the sign of its normal wind component. -/
theorem windBoundaryParts_union (Γ : Set (FlowSpace n)) (w normal : FlowSpace n → FlowSpace n) :
    let P := windBoundaryParts Γ w normal
    P.inflow ∪ P.characteristic ∪ P.outflow = Γ := by
  ext x
  change ((x ∈ Γ ∧ ⟪w x, normal x⟫_ℝ < 0) ∨
    (x ∈ Γ ∧ ⟪w x, normal x⟫_ℝ = 0)) ∨ (x ∈ Γ ∧ 0 < ⟪w x, normal x⟫_ℝ) ↔ x ∈ Γ
  exact ⟨fun h => h.elim (fun h₀ => h₀.elim And.left And.left) And.left,
    fun hx => (lt_trichotomy ⟪w x, normal x⟫_ℝ 0).elim
      (fun h => Or.inl (Or.inl ⟨hx, h⟩))
      (fun h => h.elim (fun he => Or.inl (Or.inr ⟨hx, he⟩)) (fun hp => Or.inr ⟨hx, hp⟩))⟩

/-- A streamline has derivative equal to the local wind at each parameter under
consideration. -/
def IsStreamline (w : FlowSpace n → FlowSpace n) (c : ℝ → FlowSpace n) (I : Set ℝ) : Prop :=
  ∀ t ∈ I, HasDerivAt c (w (c t)) t

/-- Equation (6.4) of [elman2014finite]. Along a streamline the reduced equation becomes
the scalar ODE with derivative equal to the source composed with the streamline. -/
theorem deriv_reducedAlongStreamline {w : FlowSpace n → FlowSpace n}
    {c : ℝ → FlowSpace n} {I : Set ℝ} (hc : IsStreamline w c I)
    {u f : FlowSpace n → ℝ} {t : ℝ} (ht : t ∈ I)
    (hu : DifferentiableAt ℝ u (c t)) (h : classicalConvection w u (c t) = f (c t)) :
    HasDerivAt (u ∘ c) (f (c t)) t := by
  have hd := hu.hasFDerivAt.comp_hasDerivAt t (hc t ht)
  rw [← h, classicalConvection, real_inner_comm, EuclideanSpace.inner_gradient_eq_fderiv]
  exact hd

/-- Integrating the reduced equation recovers the downstream value from the
initial value and the source along the streamline. -/
theorem reducedAlongStreamline_integral {n : ℕ} {w : FlowSpace n → FlowSpace n}
    {c : ℝ → FlowSpace n} {u f : FlowSpace n → ℝ} {a b : ℝ}
    (hc : IsStreamline w c (uIcc a b))
    (hu : ∀ t ∈ uIcc a b, DifferentiableAt ℝ u (c t))
    (hf : ∀ t ∈ uIcc a b, classicalConvection w u (c t) = f (c t))
    (hint : IntervalIntegrable (f ∘ c) MeasureTheory.volume a b) :
    u (c b) - u (c a) = ∫ t in a..b, f (c t) := by
  symm
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => deriv_reducedAlongStreamline hc ht (hu t ht) (hf t ht)) hint

end Equations


section WeakBridge

open MeasureTheory SobolevMultiIndex
open scoped ENNReal

variable {n : ℕ} {Ω : Opens (FlowSpace n)}

local notation "μ" => volume.restrict (Ω : Set (FlowSpace n))

/-- For a $C^1$ representative of a Sobolev function, the directionally differentiated
wind term of §6.2 agrees almost everywhere with the classical convection term. -/
theorem coeFn_windDerivative_of_classical
    (w : Lp (FlowSpace n) ⊤ μ) (u : SobolevEuclidean n 1 2 Ω)
    {φ : FlowSpace n → ℝ} (hφ : ContDiffOn ℝ 1 φ (Ω : Set (FlowSpace n)))
    (hu : fn u =ᵐ[μ] φ) :
    (windDerivative Ω w u : FlowSpace n → ℝ) =ᵐ[μ]
      classicalConvection (fun x => w x) φ := by
  have hgrad : gradFn u =ᵐ[μ] gradient φ := by
    have hd := fun i => Elliptic.weakDeriv_single_ae_eq_fderiv_of_contDiffOn Ω hφ hu i
    filter_upwards [ae_all_iff.mpr hd] with x hx
    ext i
    rw [SobolevMultiIndex.gradFn_apply, EuclideanSpace.gradient_apply]
    exact hx i
  filter_upwards [coeFn_windDerivative Ω w u, hgrad] with x hw hx
  rw [hw, hx]
  rfl

set_option maxHeartbeats 800000 in
-- The identity compares different presentations of the Sobolev inclusion and weak Laplacian.
/-- A classical equation with an $H^2$ representative gives the full-boundary identity
underlying (6.11) of [elman2014finite]. The boundary load is the outward normal
derivative multiplied by the diffusion coefficient. -/
theorem convectionDiffusionForm_eq_load_of_classical
    {B : BoundaryData Ω} (T : B.TraceFamily) (ε : ℝ) (w : Lp (FlowSpace n) ⊤ μ)
    (f : Lp ℝ 2 μ) (U : SobolevEuclidean n 2 2 Ω) (v : SobolevEuclidean n 1 2 Ω)
    {u : FlowSpace n → ℝ} (hu : ContDiffOn ℝ 2 u (Ω : Set (FlowSpace n)))
    (hU : fn U =ᵐ[μ] u) (hf : (f : FlowSpace n → ℝ) =ᵐ[μ]
      convectionDiffusionOperator ε (fun x => w x) u) :
    let U₁ := toLowerOrderL ℝ (EuclideanSpace.basisFun (Fin n) ℝ).toBasis 2 Ω volume
      (by decide : (1 : ℕ) ≤ 2) U
    convectionDiffusionForm Ω ε w U₁ v =
      convectionDiffusionLoad Ω ε (T.traceL 2 ENNReal.ofNat_ne_top) f
        ((T.memLp_normalTrace U).toLp (T.normalTrace U)) v := by
  let U₁ := toLowerOrderL ℝ (EuclideanSpace.basisFun (Fin n) ℝ).toBasis 2 Ω volume
    (by decide : (1 : ℕ) ≤ 2) U
  let A := sobolevLaplacianL Ω U
  let C := windDerivative Ω w U₁
  have hvol : f = ε • (-A) + C := by
    apply Lp.ext
    filter_upwards [hf, Chapter01.poissonLaplacian_ae_eq hu hU,
      coeFn_windDerivative_of_classical w U₁ (hu.of_le (by decide)) hU,
      Lp.coeFn_add (ε • (-A)) C, Lp.coeFn_smul ε (-A), Lp.coeFn_neg A]
      with x hx hΔ hc ha hm hn
    change f x = (ε • (-A) + C) x
    change A x = Δ u x at hΔ
    change C x = classicalConvection (fun y => w y) u x at hc
    simp only [convectionDiffusionOperator, hx, ha, hm, hn, Pi.add_apply, Pi.smul_apply,
      Pi.neg_apply, smul_eq_mul, hΔ, hc]
    ring
  dsimp only
  rw [convectionDiffusionForm_apply, Chapter01.greenPoisson_h2 T U v,
    Chapter01.poissonWeakLoad_apply, convectionForm_apply_inner,
    convectionDiffusionLoad_apply, hvol]
  have hv : fnL ℝ (EuclideanSpace.basisFun (Fin n) ℝ).toBasis 1 2 Ω volume v =
      weakDeriv v 0 := rfl
  simp only [hv, real_inner_smul_left, Elliptic.load_apply_inner, inner_add_left, A, C, U₁]
  ring

end WeakBridge

section Scaling

/-- The global Péclet number in (6.6) of [elman2014finite]. Its reference wind
has units length per time and its diffusion coefficient has units length squared per time. -/
noncomputable def pecletNumber (W L ε : ℝ) : ℝ := W * L / ε

/-- Changing the length and time scales by nonzero factors leaves the Péclet number invariant. -/
theorem pecletNumber_changeUnits {a b W L ε : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    pecletNumber (a / b * W) (a * L) (a ^ 2 / b * ε) = pecletNumber W L ε := by
  by_cases hε : ε = 0
  · simp [hε, pecletNumber]
  · unfold pecletNumber
    field_simp

/-- For a nonnegative reference speed the cell convention (6.24) has a factor of one half. -/
theorem pecletNumber_mesh {W L ε : ℝ} (hW : 0 ≤ W) (hL : L ≠ 0) (h : ℝ) :
    AdvectionDiffusion.localPeclet W h ε = pecletNumber W L ε / 2 * (h / L) := by
  by_cases hε : ε = 0
  · simp [hε, AdvectionDiffusion.localPeclet, pecletNumber]
  · rw [AdvectionDiffusion.localPeclet, abs_of_nonneg hW, pecletNumber]
    field_simp

private theorem laplacian_lengthScale {n : ℕ} {u : FlowSpace n → ℝ}
    (hu : ContDiff ℝ 2 u) (L : ℝ) (x : FlowSpace n) :
    Δ (fun y => u (L • y)) x = L ^ 2 * Δ u (L • x) := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _
      (EuclideanSpace.basisFun (Fin n) ℝ),
    InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _
      (EuclideanSpace.basisFun (Fin n) ℝ), iteratedFDeriv_comp_const_smul L hu, Finset.mul_sum]
  rfl

/-- Equations (6.5)–(6.6) of [elman2014finite]. At $x=L\xi$ the normalized
equation uses unit diffusion, wind $W^{-1}w(L\xi)$ and source $L^2f(L\xi)/\epsilon$.
The identity is pointwise, so it applies on the inverse image of any physical domain. -/
theorem normalizedConvectionDiffusion {n : ℕ} {u f : FlowSpace n → ℝ}
    (hu : ContDiff ℝ 2 u) (w : FlowSpace n → FlowSpace n)
    {ε W L : ℝ} (hε : 0 < ε) (hW : 0 < W) (hL : 0 < L) (ξ : FlowSpace n) :
    convectionDiffusionOperator ε w u (L • ξ) = f (L • ξ) ↔
      convectionDiffusionOperator 1 (fun y => pecletNumber W L ε • W⁻¹ • w (L • y))
        (fun y => u (L • y)) ξ = L ^ 2 / ε * f (L • ξ) := by
  have hscale :
      convectionDiffusionOperator 1 (fun y => pecletNumber W L ε • W⁻¹ • w (L • y))
        (fun y => u (L • y)) ξ =
      L ^ 2 / ε * convectionDiffusionOperator ε w u (L • ξ) := by
    have hc (v : FlowSpace n → FlowSpace n) (U : FlowSpace n → ℝ) (p : FlowSpace n) :
        classicalConvection v U p = fderiv ℝ U p (v p) := by
      rw [classicalConvection, real_inner_comm, EuclideanSpace.inner_gradient_eq_fderiv]
    simp only [convectionDiffusionOperator, hc, laplacian_lengthScale hu, fderiv_comp_smul,
      smul_apply, map_smul, smul_eq_mul, pecletNumber]
    field_simp
  rw [hscale]
  exact (mul_right_inj' (div_ne_zero (pow_ne_zero 2 hL.ne') hε.ne')).symm

/-- The numerical reference diffusion and the two standard unit-speed mesh Péclet
values for the square of side two. The dye and temperature plots use $\epsilon=1/200$. -/
theorem referencePeclet_values :
    pecletNumber 1 2 (1 / 200) = 400 ∧
    AdvectionDiffusion.localPeclet 1 (2 / 16) (1 / 200) = 25 / 2 ∧
    AdvectionDiffusion.localPeclet 1 (2 / 32) (1 / 200) = 25 / 4 := by
  norm_num [pecletNumber, AdvectionDiffusion.localPeclet]

end Scaling

section ExponentialLayer

open EuclideanSpace

/-- A homogeneous constant-wind profile with value one at the lower endpoint and
zero at the upper endpoint, when the diffusion and wind are positive. -/
noncomputable def outflowLayerProfile (ε β lo hi y : ℝ) : ℝ :=
  (1 - Real.exp ((β / ε) * (y - hi))) / (1 - Real.exp ((β / ε) * (lo - hi)))

private theorem outflowLayer_den_pos {ε β lo hi : ℝ}
    (hε : 0 < ε) (hβ : 0 < β) (h : lo < hi) :
    0 < 1 - Real.exp ((β / ε) * (lo - hi)) :=
  sub_pos.mpr (Real.exp_lt_one_iff.mpr (mul_neg_of_pos_of_neg (div_pos hβ hε) (sub_neg.mpr h)))

/-- The profile has unit lower endpoint value when the interval and the coefficients
give a nonzero normalization. -/
theorem outflowLayerProfile_lo {ε β lo hi : ℝ} (hε : 0 < ε) (hβ : 0 < β) (h : lo < hi) :
    outflowLayerProfile ε β lo hi lo = 1 :=
  div_self (outflowLayer_den_pos hε hβ h).ne'

/-- The profile vanishes at the upper endpoint. -/
@[simp] theorem outflowLayerProfile_hi (ε β lo hi : ℝ) :
    outflowLayerProfile ε β lo hi hi = 0 := by
  simp [outflowLayerProfile]

/-- The stable outflow profile is the interval solution in the coordinate
$(y-hi)/(lo-hi)$, with the signed effective wind $\beta(lo-hi)$. -/
theorem outflowLayerProfile_eq_exactSolution (ε β lo hi y : ℝ) (h : lo ≠ hi) :
    outflowLayerProfile ε β lo hi y =
      AdvectionDiffusion.exactSolution ε (β * (lo - hi)) ((y - hi) / (lo - hi)) := by
  unfold outflowLayerProfile AdvectionDiffusion.exactSolution
  have he : β * (lo - hi) * ((y - hi) / (lo - hi)) / ε = (β / ε) * (y - hi) := by
    rw [mul_assoc, mul_div_cancel₀ _ (sub_ne_zero.mpr h)]
    ring
  have hden : β * (lo - hi) / ε = (β / ε) * (lo - hi) := by ring
  rw [he, hden]
  rw [show 1 - Real.exp ((β / ε) * (y - hi)) =
      -(Real.exp ((β / ε) * (y - hi)) - 1) by ring,
    show 1 - Real.exp ((β / ε) * (lo - hi)) =
      -(Real.exp ((β / ε) * (lo - hi)) - 1) by ring, neg_div_neg_eq]

/-- The outflow profile is twice continuously differentiable under total division.
Positive coefficients ensure the prescribed endpoint values. -/
theorem contDiff_outflowLayerProfile (ε β lo hi : ℝ) :
    ContDiff ℝ 2 (outflowLayerProfile ε β lo hi) := by
  unfold outflowLayerProfile
  fun_prop

private theorem hasDerivAt_outflowLayerProfile (ε β lo hi y : ℝ) :
    HasDerivAt (outflowLayerProfile ε β lo hi)
      (-(β / ε) * Real.exp ((β / ε) * (y - hi)) /
        (1 - Real.exp ((β / ε) * (lo - hi)))) y := by
  have harg : HasDerivAt (fun t : ℝ => (β / ε) * (t - hi)) (β / ε) y := by
    simpa using ((hasDerivAt_id y).sub_const hi).const_mul (β / ε)
  have he : HasDerivAt (fun t : ℝ => Real.exp ((β / ε) * (t - hi)))
      (Real.exp ((β / ε) * (y - hi)) * (β / ε)) y :=
    (Real.hasDerivAt_exp _).comp y harg
  unfold outflowLayerProfile
  convert ((hasDerivAt_const y (1 : ℝ)).sub he).div_const
    (1 - Real.exp ((β / ε) * (lo - hi))) using 1; ring

/-- The normalized outflow profile satisfies $-\epsilon v''+\beta v'=0$. -/
theorem outflowLayerProfile_solves {ε : ℝ} (hε : ε ≠ 0) (β lo hi y : ℝ) :
    -ε * deriv (deriv (outflowLayerProfile ε β lo hi)) y +
      β * deriv (outflowLayerProfile ε β lo hi) y = 0 := by
  let D := 1 - Real.exp ((β / ε) * (lo - hi))
  have hd : deriv (outflowLayerProfile ε β lo hi) =
      fun t => -(β / ε) * Real.exp ((β / ε) * (t - hi)) / D :=
    funext fun t => (hasDerivAt_outflowLayerProfile ε β lo hi t).deriv
  rw [hd]
  have harg : HasDerivAt (fun t : ℝ => (β / ε) * (t - hi)) (β / ε) y := by
    simpa using ((hasDerivAt_id y).sub_const hi).const_mul (β / ε)
  have he : HasDerivAt (fun t : ℝ => Real.exp ((β / ε) * (t - hi)))
      (Real.exp ((β / ε) * (y - hi)) * (β / ε)) y :=
    (Real.hasDerivAt_exp _).comp y harg
  have he' : HasDerivAt (fun t => -(β / ε) * Real.exp ((β / ε) * (t - hi)) / D)
      ((-(β / ε) * (Real.exp ((β / ε) * (y - hi)) * (β / ε))) / D) y := by
    exact (he.const_mul (-(β / ε))).div_const D
  rw [he'.deriv]
  by_cases hD : D = 0
  · simp [hD]
  · field_simp
    ring

/-- For a positive tolerance $\tau$, the decaying exponential has dropped to $\tau$
or below precisely at distance at least $(\epsilon/\beta)\log(1/\tau)$ from outflow. -/
theorem exponentialLayer_level {ε β τ : ℝ} (hε : 0 < ε) (hβ : 0 < β) (hτ : 0 < τ)
    (d : ℝ) :
    Real.exp (-(β / ε) * d) ≤ τ ↔ (ε / β) * Real.log (1 / τ) ≤ d := by
  have he : Real.exp (-(β / ε) * d) ≤ τ ↔ -(β / ε) * d ≤ Real.log τ := by
    constructor
    · intro h
      exact Real.exp_le_exp.mp (h.trans_eq (Real.exp_log hτ).symm)
    · intro h
      exact (Real.exp_le_exp.mpr h).trans_eq (Real.exp_log hτ)
  rw [he, Real.log_div one_ne_zero hτ.ne', Real.log_one, zero_sub]
  have hk : 0 < β / ε := div_pos hβ hε
  have hi : (ε / β) * (β / ε) = 1 := by field_simp
  constructor
  · intro h
    have hh := mul_le_mul_of_nonneg_left (neg_le_neg h) (div_nonneg hε.le hβ.le)
    simpa [← mul_assoc, hi] using hh
  · intro h
    have hh := mul_le_mul_of_nonneg_left h hk.le
    have hj : (β / ε) * (ε / β) = 1 := by rw [mul_comm, hi]
    have : -Real.log τ ≤ β / ε * d := by simpa [← mul_assoc, hj] using hh
    rw [neg_mul]
    linarith

private noncomputable abbrev squareCoord (i : Fin 2) : V →L[ℝ] ℝ := EuclideanSpace.proj i

private theorem fderiv_separated (g : ℝ → ℝ) (hg : Differentiable ℝ g) (x : V) :
    fderiv ℝ (fun y : V => y 0 * g (y 1)) x =
      x 0 • (deriv g (x 1) • squareCoord 1) + g (x 1) • squareCoord 0 := by
  have hd := ((hg (x 1)).hasDerivAt.comp_hasFDerivAt x
    ((squareCoord 1).hasFDerivAt (x := x)))
  have hp := ((squareCoord 0).hasFDerivAt (x := x)).mul hd
  exact hp.fderiv

private theorem laplacian_separated (g : ℝ → ℝ) (hg : ContDiff ℝ 2 g) (x : V) :
    Δ (fun y : V => y 0 * g (y 1)) x = x 0 * deriv (deriv g) (x 1) := by
  have hud := hg.differentiable (by decide)
  have hf (y : V) : fderiv ℝ (fun z : V => z 0 * g (z 1)) y (EuclideanSpace.single 0 1) =
      g (y 1) := by
    rw [fderiv_separated g hud]
    simp [squareCoord, EuclideanSpace.single]
  have hF (y : V) : fderiv ℝ (fun z : V => z 0 * g (z 1)) y (EuclideanSpace.single 1 1) =
      y 0 * deriv g (y 1) := by
    rw [fderiv_separated g hud]
    simp [squareCoord, EuclideanSpace.single]
  have hc : ContDiff ℝ 2 (fun y : V => y 0 * g (y 1)) :=
    (squareCoord 0).contDiff.mul (hg.comp (squareCoord 1).contDiff)
  rw [Elliptic.laplacian_eq_sum_fderiv_fderiv (⊤ : Opens V) hc.contDiffOn (by simp),
    Fin.sum_univ_two, funext hf, funext hF,
    fderiv_separated (deriv g) hg.differentiable_deriv_two]
  have he := ((hud (x 1)).hasDerivAt.comp_hasFDerivAt x
    ((squareCoord 1).hasFDerivAt (x := x))).fderiv
  change fderiv ℝ (fun y : V => g (y 1)) x = _ at he
  rw [he]
  simp [squareCoord, EuclideanSpace.single]

/-- **Example 6.1.1**, equation (6.7) of [elman2014finite]. The exact solution on the
square is $x$ times the outflow profile for unit vertical wind. -/
noncomputable def example_6_1_1 (ε : ℝ) (x : V) : ℝ :=
  x 0 * outflowLayerProfile ε 1 (-1) 1 (x 1)

/-- For positive diffusion, (6.7) solves the homogeneous equation with upward
unit wind, has value $x$ on the bottom face, and zero on the top face. The two
remaining Dirichlet profiles are its restrictions to the vertical faces. -/
theorem example_6_1_1_solves {ε : ℝ} (hε : 0 < ε) :
    (∀ x : V, convectionDiffusionOperator ε
      (fun _ => EuclideanSpace.single 1 1) (example_6_1_1 ε) x = 0) ∧
      (∀ x : ℝ, example_6_1_1 ε (WithLp.toLp 2 ![x, -1]) = x) ∧
      (∀ x : ℝ, example_6_1_1 ε (WithLp.toLp 2 ![x, 1]) = 0) := by
  let g := outflowLayerProfile ε 1 (-1) 1
  have hg := contDiff_outflowLayerProfile ε 1 (-1) 1
  refine ⟨fun x => ?_, fun x => ?_, fun x => ?_⟩
  · have h := outflowLayerProfile_solves hε.ne' 1 (-1) 1 (x 1)
    change -ε * deriv (deriv g) (x 1) + 1 * deriv g (x 1) = 0 at h
    change convectionDiffusionOperator ε (fun _ : V => EuclideanSpace.single 1 1)
      (fun y : V => y 0 * g (y 1)) x = 0
    rw [convectionDiffusionOperator, classicalConvection, laplacian_separated g hg,
      real_inner_comm, EuclideanSpace.inner_gradient_eq_fderiv,
      fderiv_separated g (hg.differentiable (by decide))]
    simp [squareCoord, EuclideanSpace.single]
    linear_combination (x 0) * h
  · change x * outflowLayerProfile ε 1 (-1) 1 (-1) = x
    rw [outflowLayerProfile_lo hε zero_lt_one (by norm_num), mul_one]
  · change x * outflowLayerProfile ε 1 (-1) 1 1 = 0
    simp


/-- For a point above the lower wall, the difference from the reduced solution
$x$ is bounded by the decaying outflow exponential times the normalization factor. -/
theorem example_6_1_1_error_bound {ε : ℝ} (hε : 0 < ε) (p : V) (hy : -1 ≤ p 1) :
    |example_6_1_1 ε p - p 0| ≤
      |p 0| * (Real.exp ((p 1 - 1) / ε) / (1 - Real.exp (-2 / ε))) := by
  have hD := outflowLayer_den_pos hε zero_lt_one (show (-1 : ℝ) < 1 by norm_num)
  have hne : 0 < 1 - Real.exp (-2 / ε) := by
    convert hD using 3; ring
  let E := Real.exp ((p 1 - 1) / ε)
  let e := Real.exp (-2 / ε)
  have he : e ≤ E := Real.exp_le_exp.2 (div_le_div_of_nonneg_right (by linarith) hε.le)
  have hform : example_6_1_1 ε p = p 0 * ((1 - E) / (1 - e)) := by
    unfold example_6_1_1 outflowLayerProfile E e
    rw [show (1 / ε) * (p 1 - 1) = (p 1 - 1) / ε by ring,
      show (1 / ε) * (-1 - 1) = -2 / ε by ring]
  rw [hform, show p 0 * ((1 - E) / (1 - e)) - p 0 = p 0 * ((e - E) / (1 - e)) by
      field_simp [(show 1 - e ≠ 0 from hne.ne')]; ring,
    abs_mul, abs_div, abs_of_pos (show 0 < 1 - e from hne), abs_of_nonpos (sub_nonpos.mpr he)]
  exact mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (by linarith [Real.exp_pos (-2 / ε)]) hne.le) (abs_nonneg _)

/-- The analytic solution of Problem 6.1 of [elman2014finite] is the reduced linear
profile plus a homogeneous correction which cancels its value at outflow. -/
noncomputable def forcedIntervalLayer (ε β L x : ℝ) : ℝ :=
  (x + L * (outflowLayerProfile ε β 0 L x - 1)) / β

private theorem forcedIntervalLayer_derivative (ε β L : ℝ) :
    deriv (forcedIntervalLayer ε β L) =
      fun x => (1 + L * deriv (outflowLayerProfile ε β 0 L) x) / β := by
  funext x
  have h := contDiff_outflowLayerProfile ε β 0 L
  exact (((hasDerivAt_id x).add
    (((h.differentiable (by decide) x).hasDerivAt.sub_const 1).const_mul L)).div_const β).deriv

/-- For positive diffusion, wind and interval length, the forced profile has zero
endpoint values and solves $-\epsilon u''+\beta u'=1$. -/
theorem forcedIntervalLayer_solves {ε β L : ℝ} (hε : 0 < ε) (hβ : 0 < β) (hL : 0 < L) :
    forcedIntervalLayer ε β L 0 = 0 ∧ forcedIntervalLayer ε β L L = 0 ∧
      ∀ x, -ε * deriv (deriv (forcedIntervalLayer ε β L)) x +
        β * deriv (forcedIntervalLayer ε β L) x = 1 := by
  let g := outflowLayerProfile ε β 0 L
  have hg := contDiff_outflowLayerProfile ε β 0 L
  refine ⟨?_, ?_, fun x => ?_⟩
  · simp [forcedIntervalLayer, outflowLayerProfile_lo hε hβ hL]
  · simp [forcedIntervalLayer]
  rw [forcedIntervalLayer_derivative]
  have h₂ : HasDerivAt (fun t => (1 + L * deriv g t) / β)
      (L * deriv (deriv g) x / β) x :=
    (((hg.differentiable_deriv_two x).hasDerivAt.const_mul L).const_add 1).div_const β
  rw [h₂.deriv]
  have hODE := outflowLayerProfile_solves hε.ne' β 0 L x
  change -ε * deriv (deriv g) x + β * deriv g x = 0 at hODE
  field_simp
  linear_combination L * hODE

private theorem tendsto_exp_neg_div {c : ℝ} (hc : c < 0) :
    Tendsto (fun ε : ℝ => Real.exp (c / ε)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  simp only [div_eq_mul_inv]
  exact Real.tendsto_exp_atBot.comp (tendsto_inv_nhdsGT_zero.const_mul_atTop_of_neg hc)

private theorem outflowLayerProfile_tendsto_one {β lo hi y : ℝ}
    (hβ : 0 < β) (hlo : lo < hi) (hy : y < hi) :
    Tendsto (fun ε => outflowLayerProfile ε β lo hi y) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  have hy' := tendsto_exp_neg_div (mul_neg_of_pos_of_neg hβ (sub_neg.mpr hy))
  have hlo' := tendsto_exp_neg_div (mul_neg_of_pos_of_neg hβ (sub_neg.mpr hlo))
  have hconst : Tendsto (fun _ : ℝ => (1 : ℝ)) (𝓝[>] (0 : ℝ)) (𝓝 1) := tendsto_const_nhds
  have h := (hconst.sub hy').div (hconst.sub hlo') (show (1 : ℝ) - 0 ≠ 0 by norm_num)
  have he (z ε : ℝ) : β / ε * (z - hi) = β * (z - hi) / ε := by ring
  simpa only [outflowLayerProfile, he, sub_zero, div_one, Pi.div_def] using h

/-- At every fixed point below the outflow wall, the exact solution of (6.7)
converges to the reduced solution $x$ as diffusion decreases to zero. -/
theorem example_6_1_1_tendsto {p : V} (hy : p 1 < 1) :
    Tendsto (fun ε => example_6_1_1 ε p) (𝓝[>] (0 : ℝ)) (𝓝 (p 0)) := by
  have hconst : Tendsto (fun _ : ℝ => p 0) (𝓝[>] (0 : ℝ)) (𝓝 (p 0)) := tendsto_const_nhds
  simpa only [example_6_1_1, mul_one] using hconst.mul
    (outflowLayerProfile_tendsto_one zero_lt_one (show (-1 : ℝ) < 1 by norm_num) hy)

/-- Away from the downstream endpoint the forced solution of Problem 6.1
converges to the reduced linear solution $x/\beta$. -/
theorem forcedIntervalLayer_tendsto {β L x : ℝ} (hβ : 0 < β) (hL : 0 < L) (hx : x < L) :
    Tendsto (fun ε => forcedIntervalLayer ε β L x) (𝓝[>] (0 : ℝ)) (𝓝 (x / β)) := by
  have h := outflowLayerProfile_tendsto_one hβ hL hx
  have hc (z : ℝ) : Tendsto (fun _ : ℝ => z) (𝓝[>] (0 : ℝ)) (𝓝 z) := tendsto_const_nhds
  have h' := ((hc x).add ((hc L).mul (h.sub (hc 1)))).div_const β
  simpa only [forcedIntervalLayer, sub_self, mul_zero, add_zero] using h'


/-- The endpoint derivative of the forced interval solution in Problem 6.1.
The outflow endpoint is $L$, or $1$ on the normalized interval. -/
theorem forcedIntervalLayer_outflow_derivative (ε β L : ℝ) :
    deriv (forcedIntervalLayer ε β L) L =
      β⁻¹ - (L / ε) / (1 - Real.exp (-(β * L) / ε)) := by
  rw [forcedIntervalLayer_derivative]
  dsimp only
  rw [(hasDerivAt_outflowLayerProfile ε β 0 L L).deriv]
  simp only [sub_self, mul_zero, Real.exp_zero, mul_one, zero_sub]
  rw [show β / ε * -L = -(β * L) / ε by ring]
  by_cases h : β = 0
  · simp [h]
  · field_simp
    ring

/-- The steep outflow derivative in Problem 6.1 is of order $epsilon^{-1}$
with leading coefficient $-L$. -/
theorem forcedIntervalLayer_outflow_scaledDerivativeLimit {β L : ℝ}
    (hβ : 0 < β) (hL : 0 < L) :
    Tendsto (fun ε => ε * deriv (forcedIntervalLayer ε β L) L) (𝓝[>] (0 : ℝ)) (𝓝 (-L)) := by
  have hx := tendsto_exp_neg_div (neg_neg_of_pos (mul_pos hβ hL))
  have hc (x : ℝ) : Tendsto (fun _ : ℝ => x) (𝓝[>] (0 : ℝ)) (𝓝 x) := tendsto_const_nhds
  have hε : Tendsto (fun ε : ℝ => ε) (𝓝[>] (0 : ℝ)) (𝓝 0) := nhdsWithin_le_nhds
  have hinv := (hc L).div ((hc 1).sub hx) (by norm_num : (1 : ℝ) - 0 ≠ 0)
  have hlim := (hε.mul (hc β⁻¹)).sub hinv
  simp only [zero_mul, sub_zero, div_one, zero_sub] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have heps : 0 < ε := hε
  simp only [Pi.div_apply, forcedIntervalLayer_outflow_derivative]
  rw [mul_sub, div_eq_mul_inv (L / ε), ← mul_assoc, mul_div_cancel₀ _ heps.ne']
  simp only [div_eq_mul_inv]

/-- As $epsilon$ approaches zero from the right, the outflow derivative in
Problem 6.1 tends to negative infinity. -/
theorem forcedIntervalLayer_outflow_derivativeLimit {β L : ℝ} (hβ : 0 < β) (hL : 0 < L) :
    Tendsto (fun ε => deriv (forcedIntervalLayer ε β L) L) (𝓝[>] (0 : ℝ)) atBot := by
  have hlim : Tendsto (fun ε => β⁻¹ + -L * ε⁻¹) (𝓝[>] (0 : ℝ)) atBot :=
    tendsto_atBot_add_const_left _ _ (tendsto_inv_nhdsGT_zero.const_mul_atTop_of_neg
      (neg_neg_of_pos hL))
  refine tendsto_atBot_mono' _ ?_ hlim
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have heps : 0 < ε := hε
  have hD := outflowLayer_den_pos heps hβ hL
  rw [zero_sub, show β / ε * -L = -(β * L) / ε by ring] at hD
  rw [forcedIntervalLayer_outflow_derivative]
  have hle : L / ε ≤ (L / ε) / (1 - Real.exp (-(β * L) / ε)) := by
    rw [le_div_iff₀ hD]
    exact mul_le_of_le_one_right (div_nonneg hL.le heps.le)
      (sub_le_self _ (Real.exp_pos _).le)
  rw [neg_mul, ← div_eq_mul_inv, ← sub_eq_add_neg]
  exact sub_le_sub_left hle _

/-- The Laplacian in Example 6.1.1 is the vertical second derivative.
Its exponential layer has characteristic width $epsilon$. -/
theorem example_6_1_1_laplacian_eq {ε : ℝ} (hε : 0 < ε) (x : V) :
    Δ (example_6_1_1 ε) x =
      -(x 0 * Real.exp ((x 1 - 1) / ε)) / (ε ^ 2 * (1 - Real.exp (-2 / ε))) := by
  let g := outflowLayerProfile ε 1 (-1) 1
  have hg := contDiff_outflowLayerProfile ε 1 (-1) 1
  have heq := outflowLayerProfile_solves hε.ne' 1 (-1) 1 (x 1)
  change -ε * deriv (deriv g) (x 1) + 1 * deriv g (x 1) = 0 at heq
  have hder : deriv (deriv g) (x 1) = deriv g (x 1) / ε := by
    apply (eq_div_iff hε.ne').mpr
    linarith only [heq]
  have hfirst := (hasDerivAt_outflowLayerProfile ε 1 (-1) 1 (x 1)).deriv
  change Δ (fun y : V => y 0 * g (y 1)) x = _
  rw [laplacian_separated g hg, hder]
  change x 0 * (deriv (outflowLayerProfile ε 1 (-1) 1) (x 1) / ε) = _
  rw [hfirst]
  have hD := outflowLayer_den_pos hε zero_lt_one (by norm_num : (-1 : ℝ) < 1)
  rw [show 1 / ε * (x 1 - 1) = (x 1 - 1) / ε by ring,
    show 1 / ε * (-1 - 1) = -2 / ε by ring]
  rw [show 1 / ε * (-1 - 1) = -2 / ε by ring] at hD
  field_simp [hD.ne', hε.ne']

open MeasureTheory in
/-- Any cell in the square containing the indicated strip of width $\epsilon$
has a squared Laplacian norm bounded below by the strip width, the squared
tangential coordinate lower bound, and $\epsilon^{-3}$. -/
theorem example_6_1_1_laplacian_sq_lower_of_strip
    {ε a b : ℝ} (hε : 0 < ε) (ha : 0 ≤ a) (hab : a < b)
    {K : Set (ℝ × ℝ)} (hSK : Ioo a b ×ˢ Ioo (1 - ε) 1 ⊆ K)
    (hK : K ⊆ Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1) :
    (b - a) * (a * Real.exp (-1)) ^ 2 / ε ^ 3 ≤
      ∫ x in EuclideanSpace.planeMeasurableEquiv ⁻¹' K, (Δ (example_6_1_1 ε) x) ^ 2 := by
  let S := Ioo a b ×ˢ Ioo (1 - ε) 1
  let G := fun z : ℝ × ℝ =>
    -(z.1 * Real.exp ((z.2 - 1) / ε)) / (ε ^ 2 * (1 - Real.exp (-2 / ε)))
  let c := (a * Real.exp (-1)) / ε ^ 2
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hD := outflowLayer_den_pos hε zero_lt_one (by norm_num : (-1 : ℝ) < 1)
  rw [show 1 / ε * (-1 - 1) = -2 / ε by ring] at hD
  have hcon : Continuous G := by unfold G; fun_prop
  have hi : IntegrableOn (fun z => G z ^ 2) K := by
    exact ((hcon.pow 2).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
      (μ := volume)).mono_set
        (hK.trans (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self))
  have hm : MeasurableSet S := measurableSet_Ioo.prod measurableSet_Ioo
  have hvol : volume S = ENNReal.ofReal ((b - a) * ε) := by
    have hy : (1 : ℝ) - (1 - ε) = ε := by ring
    change (volume.prod volume) (Ioo a b ×ˢ Ioo (1 - ε) 1) =
      ENNReal.ofReal ((b - a) * ε)
    rw [Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo, hy,
      ENNReal.ofReal_mul (sub_nonneg.mpr hab.le)]
  have hlocal (z : ℝ × ℝ) (hz : z ∈ S) : c ^ 2 ≤ G z ^ 2 := by
    have hz0 : a ≤ z.1 := hz.1.1.le
    have he : Real.exp (-1) ≤ Real.exp ((z.2 - 1) / ε) := by
      apply Real.exp_le_exp.mpr
      rw [le_div_iff₀ hε]
      linarith [hz.2.1]
    have hd : 1 - Real.exp (-2 / ε) ≤ 1 := sub_le_self _ (Real.exp_pos _).le
    have hznum : a * Real.exp (-1) ≤ z.1 * Real.exp ((z.2 - 1) / ε) :=
      mul_le_mul hz0 he (Real.exp_pos _).le (ha.trans hz0)
    have heb : c ≤ -G z := by
      rw [show -G z = z.1 * Real.exp ((z.2 - 1) / ε) /
          (ε ^ 2 * (1 - Real.exp (-2 / ε))) by unfold G; ring]
      rw [le_div_iff₀ (mul_pos (sq_pos_of_pos hε) hD)]
      calc
        _ ≤ c * ε ^ 2 := by
          simpa only [mul_one] using mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hd (sq_nonneg ε)) hc
        _ = a * Real.exp (-1) := by
          dsimp [c]
          field_simp
        _ ≤ _ := hznum
    simpa only [neg_sq] using pow_le_pow_left₀ hc heb 2
  have htest := setIntegral_mono_on (integrableOn_const (C := c ^ 2) (by rw [hvol]; simp))
    (hi.mono_set hSK) hm hlocal
  rw [setIntegral_const, Measure.real, hvol, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
    at htest
  have hconst : (b - a) * ε * c ^ 2 = (b - a) * (a * Real.exp (-1)) ^ 2 / ε ^ 3 := by
    dsimp [c]
    field_simp
  rw [hconst] at htest
  simp_rw [example_6_1_1_laplacian_eq hε]
  change (b - a) * (a * Real.exp (-1)) ^ 2 / ε ^ 3 ≤
    ∫ x in EuclideanSpace.planeMeasurableEquiv ⁻¹' K,
      (fun z => G z ^ 2) (EuclideanSpace.planeMeasurableEquiv x)
  calc
    _ ≤ ∫ z in K, G z ^ 2 :=
      htest.trans (setIntegral_mono_set hi (.of_forall (fun _ => sq_nonneg _))
        (.of_forall hSK))
    _ = _ := (EuclideanSpace.measurePreserving_planeMeasurableEquiv.setIntegral_preimage_emb
      EuclideanSpace.planeMeasurableEquiv.measurableEmbedding (fun z => G z ^ 2) K).symm


open MeasureTheory in
/-- In particular, the squared volume Laplacian norm on the square is
bounded below by a fixed positive multiple of $\epsilon^{-3}$. -/
theorem example_6_1_1_laplacian_sq_lower {ε : ℝ} (hε : 0 < ε) (hsmall : ε < 1) :
    Real.exp (-1) ^ 2 / (8 * ε ^ 3) ≤
      ∫ x in EuclideanSpace.planeMeasurableEquiv ⁻¹' (Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1),
        (Δ (example_6_1_1 ε) x) ^ 2 := by
  have hs : Ioo (1 / 2 : ℝ) 1 ×ˢ Ioo (1 - ε) 1 ⊆ Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1 :=
    prod_mono (Ioo_subset_Ioo_left (by norm_num)) (Ioo_subset_Ioo_left (by linarith))
  have h := example_6_1_1_laplacian_sq_lower_of_strip hε
    (by norm_num : 0 ≤ (1 / 2 : ℝ)) (by norm_num : (1 / 2 : ℝ) < 1) hs subset_rfl
  convert h using 1
  ring

open MeasureTheory in
/-- **Remark 6.5** of [elman2014finite]. The squared $L^2$ norm of the
vertical second derivative diverges as the diffusion coefficient tends to zero. -/
theorem example_6_1_1_laplacian_sq_tendsto :
    Tendsto (fun ε : ℝ =>
      ∫ x in EuclideanSpace.planeMeasurableEquiv ⁻¹' (Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1),
        (Δ (example_6_1_1 ε) x) ^ 2) (𝓝[>] (0 : ℝ)) atTop := by
  have hpow := (tendsto_pow_atTop (α := ℝ) (by decide : 3 ≠ 0)).comp
    (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))
  have hc : 0 < Real.exp (-1) ^ 2 / 8 := by positivity
  have hsmall : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ε < 1 :=
    (show ∀ᶠ ε : ℝ in 𝓝 (0 : ℝ), ε < 1 from
      Iio_mem_nhds (by norm_num : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds
  exact tendsto_atTop_mono' _ (by
    filter_upwards [self_mem_nhdsWithin, hsmall] with ε hε hε'
    change (Real.exp (-1) ^ 2 / 8) * ε⁻¹ ^ 3 ≤ _
    rw [inv_pow, ← div_eq_mul_inv, div_div]
    exact example_6_1_1_laplacian_sq_lower hε hε') (hpow.const_mul_atTop hc)

end ExponentialLayer

section SquareBenchmarks

open EuclideanSpace

/-- The four open faces of the square used for the reference problems. -/
inductive ReferenceSquareFace
  | bottom | top | left | right
  deriving DecidableEq

/-- A point on a face of the reference square. The tangential parameter is in
$(-1,1)$ for an open face. -/
noncomputable def referenceSquareFacePoint : ReferenceSquareFace → ℝ → V
  | .bottom, t => WithLp.toLp 2 ![t, -1]
  | .top, t => WithLp.toLp 2 ![t, 1]
  | .left, t => WithLp.toLp 2 ![-1, t]
  | .right, t => WithLp.toLp 2 ![1, t]

/-- The outward unit normal to an open face of the reference square. -/
noncomputable def referenceSquareFaceNormal : ReferenceSquareFace → V
  | .bottom => WithLp.toLp 2 ![0, -1]
  | .top => WithLp.toLp 2 ![0, 1]
  | .left => WithLp.toLp 2 ![-1, 0]
  | .right => WithLp.toLp 2 ![1, 0]

/-- Pointwise boundary values along an open face, given as Dirichlet values
or outward normal derivatives. -/
inductive ReferenceSquareDatum
  | dirichlet (g : ℝ → ℝ)
  | neumann (g : ℝ → ℝ)

/-- A zero-source reference problem on the square with a specified wind and
boundary data on the open faces. -/
structure ReferenceSquareProblem where
  wind : V → V
  boundary : ReferenceSquareFace → ReferenceSquareDatum

/-- The source describes decreasing cubic and quadratic side profiles in
Example 6.1.2 with lower values one and upper values zero. -/
structure Example612Profiles where
  left : Polynomial ℝ
  right : Polynomial ℝ
  left_degree : left.natDegree = 3
  right_degree : right.natDegree = 2
  left_bottom : left.eval (-1) = 1
  right_bottom : right.eval (-1) = 1
  left_top : left.eval 1 = 0
  right_top : right.eval 1 = 0
  left_decreasing : AntitoneOn left.eval (Icc (-1 : ℝ) 1)
  right_decreasing : AntitoneOn right.eval (Icc (-1 : ℝ) 1)

/-- **Example 6.1.2** and Figure 6.3 of [elman2014finite]. The wind is vertical,
with bottom value one and top outward derivative zero. The prescribed side
degrees and endpoint values specify a family of wall profiles. -/
noncomputable def example_6_1_2 (p : Example612Profiles) : ReferenceSquareProblem where
  wind x := WithLp.toLp 2 ![0, 1 + (x 0 + 1) ^ 2 / 4]
  boundary
    | .bottom => .dirichlet fun _ => 1
    | .top => .neumann fun _ => 0
    | .left => .dirichlet p.left.eval
    | .right => .dirichlet p.right.eval

/-- The right-side wind in Example 6.1.2 has twice the speed of the left-side wind. -/
theorem example_6_1_2_side_winds (p : Example612Profiles) (t : ℝ) :
    (example_6_1_2 p).wind (referenceSquareFacePoint .left t) =
      WithLp.toLp 2 ![0, 1] ∧
    (example_6_1_2 p).wind (referenceSquareFacePoint .right t) =
      WithLp.toLp 2 ![0, 2] := by
  constructor <;> apply WithLp.ofLp_injective <;> funext i <;> fin_cases i <;>
    norm_num [example_6_1_2, referenceSquareFacePoint]

/-- **Example 6.1.3** and Figure 6.4 of [elman2014finite]. The constant wind is
inclined thirty degrees left of vertical. The inflow jump is at $(0,-1)$.
The datum at the jump is assigned the value zero. -/
noncomputable def example_6_1_3 : ReferenceSquareProblem where
  wind _ := WithLp.toLp 2 ![-(1 / 2), Real.sqrt 3 / 2]
  boundary
    | .top | .left => .dirichlet fun _ => 0
    | .right => .dirichlet fun _ => 1
    | .bottom => .dirichlet fun t => if 0 < t then 1 else 0

/-- The signs and numerical coefficients of the tilted unit wind in Example 6.1.3. -/
theorem example_6_1_3_wind (x : V) :
    example_6_1_3.wind x =
      WithLp.toLp 2 ![-Real.sin (Real.pi / 6), Real.cos (Real.pi / 6)] ∧
    ‖example_6_1_3.wind x‖ = 1 := by
  constructor
  · rw [Real.sin_pi_div_six, Real.cos_pi_div_six]
    rfl
  · apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    change (-(1 / 2) : ℝ) ^ 2 + (Real.sqrt 3 / 2) ^ 2 = 1 ^ 2
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num

/-- Twice the streamline coordinate in (6.8) of [elman2014finite]. -/
noncomputable def tiltedStreamlineCoordinate (x : V) : ℝ := x 1 + Real.sqrt 3 * x 0

/-- The affine parameterization follows the wind of Example 6.1.3 and preserves
the coordinate whose level curves are the streamlines. -/
theorem example_6_1_3_streamline (x : V) :
    IsStreamline example_6_1_3.wind (fun t : ℝ => x + t • example_6_1_3.wind x) univ ∧
    ∀ t : ℝ, tiltedStreamlineCoordinate (x + t • example_6_1_3.wind x) =
      tiltedStreamlineCoordinate x := by
  constructor
  · intro t _
    exact (((hasDerivAt_id t).smul_const (example_6_1_3.wind x)).const_add x).congr_deriv
      (by simp [example_6_1_3])
  · intro t
    change x 1 + t * (Real.sqrt 3 / 2) + Real.sqrt 3 * (x 0 + t * (-(1 / 2))) =
      x 1 + Real.sqrt 3 * x 0
    ring

/-- The reduced solution of Example 6.1.3 is transported from the inflow.
Its jump lies on $y+\sqrt3 x=-1$. -/
noncomputable def example_6_1_3_reduced (x : V) : ℝ :=
  if -1 < tiltedStreamlineCoordinate x then 1 else 0

/-- The transported jump profile is constant along the affine streamlines. -/
theorem example_6_1_3_reduced_streamline (x : V) (t : ℝ) :
    example_6_1_3_reduced (x + t • example_6_1_3.wind x) = example_6_1_3_reduced x := by
  simp only [example_6_1_3_reduced, (example_6_1_3_streamline x).2 t]

/-- A planar stream function generates wind by the sign convention of
(6.9) of [elman2014finite]. -/
noncomputable def streamFunctionWind (ψ : V → ℝ) (x : V) : V :=
  WithLp.toLp 2 ![-gradient ψ x 1, gradient ψ x 0]

/-- The stream function wind is tangent to the stream function's level sets. -/
theorem streamFunctionWind_tangent (ψ : V → ℝ) (x : V) :
    classicalConvection (streamFunctionWind ψ) ψ x = 0 := by
  rw [classicalConvection, EuclideanSpace.real_inner_eq_sum, Fin.sum_univ_two]
  change -gradient ψ x 1 * gradient ψ x 0 + gradient ψ x 0 * gradient ψ x 1 = 0
  ring

/-- For differentiable functions, reparametrizing a stream function gives
another function constant along its wind. -/
theorem streamFunctionWind_reduced {ψ : V → ℝ} {F : ℝ → ℝ} {x : V}
    (hψ : DifferentiableAt ℝ ψ x) (hF : DifferentiableAt ℝ F (ψ x)) :
    classicalConvection (streamFunctionWind ψ) (F ∘ ψ) x = 0 := by
  have hz := streamFunctionWind_tangent ψ x
  rw [classicalConvection, real_inner_comm, EuclideanSpace.inner_gradient_eq_fderiv] at hz
  rw [classicalConvection, real_inner_comm, EuclideanSpace.inner_gradient_eq_fderiv,
    (hF.hasFDerivAt.comp x hψ.hasFDerivAt).fderiv, ContinuousLinearMap.comp_apply, hz, map_zero]

/-- The polynomial stream function of the double-glazing problem. -/
def doubleGlazingStreamFunction (x : V) : ℝ :=
  (1 - x 0 ^ 2) * (1 - x 1 ^ 2)

/-- **Example 6.1.4** and Figure 6.5 of [elman2014finite]. The recirculating wind
has a hot right wall and the remaining walls are cold. -/
noncomputable def example_6_1_4 : ReferenceSquareProblem where
  wind := streamFunctionWind doubleGlazingStreamFunction
  boundary
    | .right => .dirichlet fun _ => 1
    | .top | .bottom | .left => .dirichlet fun _ => 0

private theorem differentiable_doubleGlazing : Differentiable ℝ doubleGlazingStreamFunction := by
  unfold doubleGlazingStreamFunction
  fun_prop

/-- The signed coordinate formula for the recirculating wind in Example 6.1.4. -/
theorem example_6_1_4_wind (x : V) :
    example_6_1_4.wind x =
      WithLp.toLp 2 ![2 * x 1 * (1 - x 0 ^ 2), -2 * x 0 * (1 - x 1 ^ 2)] := by
  have h₀ := (squareCoord 0).hasFDerivAt (x := x)
  have h₁ := (squareCoord 1).hasFDerivAt (x := x)
  have h := (((h₀.pow 2).neg).const_add 1).mul (((h₁.pow 2).neg).const_add 1)
  have hd := h.fderiv
  change fderiv ℝ doubleGlazingStreamFunction x = _ at hd
  ext i
  fin_cases i <;>
    simp [example_6_1_4, streamFunctionWind, EuclideanSpace.gradient_apply, hd,
      squareCoord, EuclideanSpace.single] <;> ring

/-- The recirculating wind has zero outward normal component on every open face. -/
theorem example_6_1_4_characteristic (face : ReferenceSquareFace) (t : ℝ) :
    ⟪example_6_1_4.wind (referenceSquareFacePoint face t),
      referenceSquareFaceNormal face⟫_ℝ = 0 := by
  rw [example_6_1_4_wind, EuclideanSpace.real_inner_eq_sum, Fin.sum_univ_two]
  cases face <;> norm_num [referenceSquareFacePoint, referenceSquareFaceNormal]

/-- The homogeneous reduced problem for Example 6.1.4 has all differentiable
functions of the stream function as solutions. The displayed two solutions
differ already at the center of the square. -/
theorem example_6_1_4_reduced_nonunique :
    (∀ (F : ℝ → ℝ), Differentiable ℝ F → ∀ x : V,
      classicalConvection example_6_1_4.wind (F ∘ doubleGlazingStreamFunction) x = 0) ∧
    (∃ u v : V → ℝ, u 0 ≠ v 0 ∧ (∀ x, classicalConvection example_6_1_4.wind u x = 0) ∧
      (∀ x, classicalConvection example_6_1_4.wind v x = 0)) := by
  have h (F : ℝ → ℝ) (hF : Differentiable ℝ F) (x : V) :
      classicalConvection example_6_1_4.wind (F ∘ doubleGlazingStreamFunction) x = 0 :=
    streamFunctionWind_reduced (differentiable_doubleGlazing x) (hF _)
  refine ⟨h, ⟨(fun _ => (0 : ℝ)) ∘ doubleGlazingStreamFunction,
    id ∘ doubleGlazingStreamFunction, ?_, h _ (differentiable_const 0),
    h id differentiable_id⟩⟩
  simp [doubleGlazingStreamFunction]

end SquareBenchmarks

end ElmanSilvesterWathen.Chapter06
