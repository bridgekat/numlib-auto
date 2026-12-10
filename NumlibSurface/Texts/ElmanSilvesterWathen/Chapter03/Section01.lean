/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.Section02
import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
import Numlib.Analysis.Calculus.VectorField.ClosedOneForm
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Numlib.Approximation.Interpolation.Nodal
import Numlib.Analysis.Calculus.VectorField.Euclidean

/-!
# Elman, Silvester and Wathen, Chapter 3 opening and Section 3.1: Stokes reference problems

The unforced Stokes equations of [elman2014finite] pair incompressibility with a balance
between viscosity and the pressure gradient. The strong boundary problem prescribes velocity
on the essential boundary and directional-derivative traction on the natural boundary.
The analytic reference flows are polynomial fields on the plane.

## Main definitions

* Equations (3.1)–(3.2), `ElmanSilvesterWathen.Chapter03.stokesBoundaryProblem`
  and `ElmanSilvesterWathen.Chapter03.IsClassicalStokesSolution`.
* The inflow, characteristic and outflow parts of the essential boundary,
  `ElmanSilvesterWathen.Chapter03.flowBoundaryParts`.

## Main results

* Equations (3.3)–(3.4), `ElmanSilvesterWathen.Chapter03.flowFluxCompatibility` and
  `ElmanSilvesterWathen.Chapter03.inflow_outflow_balance`.
* Equations (3.5)–(3.7), `ElmanSilvesterWathen.Chapter03.channelOutletPressureMean`.

* Equation (3.8), `ElmanSilvesterWathen.Chapter03.stokesVorticity_harmonic_3d`.
* Equations (3.9)–(3.10), `ElmanSilvesterWathen.Chapter03.vorticityAndStreamFunction`
  and `ElmanSilvesterWathen.Chapter03.neg_laplacian_stream_eq_vorticity`.
  A simply connected open planar domain admits a stream function for a $C^1$
  divergence-free velocity.
* Example 3.1.1, `ElmanSilvesterWathen.Chapter03.example_3_1_1`, verifies Poiseuille flow.
* Example 3.1.2, `ElmanSilvesterWathen.Chapter03.example_3_1_2`, specifies step data.
* Example 3.1.3, `ElmanSilvesterWathen.Chapter03.example_3_1_3`, specifies the three lid profiles.
* Example 3.1.4, `ElmanSilvesterWathen.Chapter03.example_3_1_4`, verifies colliding flow.

## Implementation notes

* The equation predicate uses ambient derivatives and accepts boundary measures as inputs.
  The classical predicate uses the surface measure and outward normal, asks for interior
  regularity and continuous velocity and pressure traces on the closure, and uses the
  continuous extension of the interior velocity derivative in the traction.
* The square examples use the sum of the four edge arclength measures. The essential
  part has positive length, as does the natural part when prescribed. The cavity's two
  discontinuous lid conventions give the same arclength trace and distinct nodal data
  at the top corners.

## Not formalized

* The corner singularities in the step and cavity and the cavity's pressure
  reflection symmetry are pending.
* For colliding flow, the continuous problem uses the analytic velocity trace and stream
  function. Nodal interpolation is verified at supplied nodes. The concrete grid
  interpolants for velocity and stream function, and their discrete boundary lifts, are pending.

* **Examples 3.1.2–3.1.4, corner and discrete refinements.** Corner expansions and
  symmetry on physical meshes require compatible traces and elliptic corner regularity.
-/

namespace ElmanSilvesterWathen.Chapter03

open Set MeasureTheory TopologicalSpace
open scoped ENNReal
open scoped Gradient InnerProductSpace Laplacian

variable {n : ℕ}

/-- **Equations (3.1)–(3.2)** of [elman2014finite]. Let $u$ be the velocity, $p$ the
pressure, and $\nu$ the outward normal. In the interior, $-\Delta u+\nabla p=0$
and $\operatorname{div}u=0$. On the essential and natural pieces, respectively,
$u=w$ and $D u(\nu)-p\nu=s$ hold almost everywhere for the corresponding surface
measures. The natural condition requires differentiability of the ambient velocity
at almost every point where it is imposed. -/
def stokesBoundaryProblem (Ω : Set (FlowSpace n)) (σD σN : Measure (FlowSpace n))
    (normal w s u : FlowSpace n → FlowSpace n) (p : FlowSpace n → ℝ) : Prop :=
  StokesEquations Ω u p 0 ∧
    u =ᵐ[σD] w ∧
    ∀ᵐ x ∂σN, DifferentiableAt ℝ u x ∧
      fderiv ℝ u x (normal x) - p x • normal x = s x

/-- Surface data for the classical boundary equations. `BoundaryData` supplies such
data on domains equipped with Gauss–Green. On an explicit polygon it suffices here to use
the geometric arclength and the outward unit normal along its edges. -/
structure StokesSurface (Ω : Opens (FlowSpace n)) where
  /-- Surface measure on the ambient space. -/
  σ : Measure (FlowSpace n)
  /-- Outward unit normal, defined surface-almost everywhere. -/
  ν : FlowSpace n → FlowSpace n
  /-- The surface measure is finite. -/
  finite : IsFiniteMeasure σ
  /-- The surface measure is carried by the frontier of the domain. -/
  ae_frontier : ∀ᵐ x ∂σ, x ∈ frontier (Ω : Set (FlowSpace n))
  /-- The normal is measurable up to a surface null set. -/
  normal_measurable : AEStronglyMeasurable ν σ
  /-- The normal has unit length surface-almost everywhere. -/
  ae_unit_normal : ∀ᵐ x ∂σ, ‖ν x‖ = 1

/-- The surface measure and outward normal supplied by Gauss–Green boundary data. -/
def StokesSurface.ofBoundaryData {Ω : Opens (FlowSpace n)} (B : BoundaryData Ω) :
    StokesSurface Ω :=
  ⟨B.σ, B.ν, B.isFiniteMeasure, B.ae_mem_frontier, B.aestronglyMeasurable_ν, B.ae_norm_ν⟩

/-- A classical solution of (3.1)–(3.2) with continuous traces. The velocity is
$C^2$ and the pressure $C^1$ in the interior. Their continuous representatives on the
closure give the velocity and pressure traces. Traction uses a continuous extension
of the interior derivative of velocity. The essential boundary has positive surface
measure. The natural boundary is a measurable subset of the frontier and has positive
surface measure when nonempty. -/
structure IsClassicalStokesSolution {Ω : Opens (FlowSpace n)} (S : StokesSurface Ω)
    (ΓN : Set (FlowSpace n)) (w s u : FlowSpace n → FlowSpace n) (p : FlowSpace n → ℝ) : Prop where
  /-- The piece on which traction is prescribed is measurable. -/
  natural_measurable : MeasurableSet ΓN
  /-- Traction is prescribed only on the boundary. -/
  natural_subset : ΓN ⊆ frontier (Ω : Set (FlowSpace n))
  /-- The essential part has positive area or length. -/
  essential_pos : 0 < S.σ ΓNᶜ
  /-- A natural part of positive area or length is required for a mixed problem. -/
  natural_pos : ΓN.Nonempty → 0 < S.σ ΓN
  /-- Interior velocity regularity. -/
  velocity_regular : ContDiffOn ℝ 2 u (Ω : Set (FlowSpace n))
  /-- Interior pressure regularity. -/
  pressure_regular : ContDiffOn ℝ 1 p (Ω : Set (FlowSpace n))
  /-- The boundary values of the velocity are linked to its interior values. -/
  velocity_continuous : ContinuousOn u (closure (Ω : Set (FlowSpace n)))
  /-- The boundary values of the pressure are linked to its interior values. -/
  pressure_continuous : ContinuousOn p (closure (Ω : Set (FlowSpace n)))
  /-- The unforced momentum equation and incompressibility. -/
  equations : StokesEquations (Ω : Set (FlowSpace n)) u p 0
  /-- The velocity trace equals its prescribed data on the essential part. -/
  essential : u =ᵐ[S.σ.restrict ΓNᶜ] w
  /-- The traction uses the continuous extension of the interior velocity derivative. -/
  natural : ∃ D : FlowSpace n → FlowSpace n →L[ℝ] FlowSpace n,
    ContinuousOn D (closure (Ω : Set (FlowSpace n))) ∧
    EqOn D (fderiv ℝ u) (Ω : Set (FlowSpace n)) ∧
    ∀ᵐ x ∂S.σ.restrict ΓN, D x (S.ν x) - p x • S.ν x = s x

/-- Globally smooth fields have the continuous traces required of a classical solution.
For these fields the ambient derivative is the continuous extension of the interior derivative. -/
theorem IsClassicalStokesSolution.of_contDiff {Ω : Opens (FlowSpace n)} (S : StokesSurface Ω)
    {ΓN : Set (FlowSpace n)} (hΓN : MeasurableSet ΓN)
    (hsubset : ΓN ⊆ frontier (Ω : Set (FlowSpace n)))
    (hD : 0 < S.σ ΓNᶜ) (hN : ΓN.Nonempty → 0 < S.σ ΓN)
    {w s u : FlowSpace n → FlowSpace n} {p : FlowSpace n → ℝ}
    (hu : ContDiff ℝ 2 u) (hp : ContDiff ℝ 1 p)
    (h : stokesBoundaryProblem Ω (S.σ.restrict ΓNᶜ) (S.σ.restrict ΓN) S.ν w s u p) :
    IsClassicalStokesSolution S ΓN w s u p where
  natural_measurable := hΓN
  natural_subset := hsubset
  essential_pos := hD
  natural_pos := hN
  velocity_regular := hu.contDiffOn
  pressure_regular := hp.contDiffOn
  velocity_continuous := hu.continuous.continuousOn
  pressure_continuous := hp.continuous.continuousOn
  equations := h.1
  essential := h.2.1
  natural :=
    ⟨fderiv ℝ u, (hu.continuous_fderiv (by decide)).continuousOn, fun _ _ => rfl,
      h.2.2.mono fun _ hx => hx.2⟩

/-- Continuous extensions of the interior velocity derivative agree on the closure. -/
theorem stokes_derivative_trace_unique {Ω : Opens (FlowSpace n)}
    {u : FlowSpace n → FlowSpace n} {D E : FlowSpace n → FlowSpace n →L[ℝ] FlowSpace n}
    (hD : ContinuousOn D (closure (Ω : Set (FlowSpace n))))
    (hE : ContinuousOn E (closure (Ω : Set (FlowSpace n))))
    (hDu : EqOn D (fderiv ℝ u) (Ω : Set (FlowSpace n)))
    (hEu : EqOn E (fderiv ℝ u) (Ω : Set (FlowSpace n))) :
    EqOn D E (closure (Ω : Set (FlowSpace n))) :=
  (hDu.trans hEu.symm).of_subset_closure hD hE subset_closure Subset.rfl

/-- With all-essential data there is no natural boundary condition. -/
theorem stokesBoundaryProblem_allEssential_iff
    (Ω : Set (FlowSpace n)) (σ : Measure (FlowSpace n))
    (normal w s u : FlowSpace n → FlowSpace n) (p : FlowSpace n → ℝ) :
    stokesBoundaryProblem Ω σ 0 normal w s u p ↔
      StokesEquations Ω u p 0 ∧ u =ᵐ[σ] w := by
  simp [stokesBoundaryProblem]

/-- Adding a spatial constant to the pressure preserves the all-essential Stokes problem. -/
theorem allEssential_add_pressure_const_iff
    (Ω : Set (FlowSpace n)) (σ : Measure (FlowSpace n))
    (normal w s u : FlowSpace n → FlowSpace n) (p : FlowSpace n → ℝ) (c : ℝ) :
    stokesBoundaryProblem Ω σ 0 normal w s u (fun x => p x + c) ↔
      stokesBoundaryProblem Ω σ 0 normal w s u p := by
  simp [stokesBoundaryProblem_allEssential_iff, StokesEquations, gradient, fderiv_add_const]

/-- The outflow, characteristic and inflow portions of the essential boundary $\Gamma$
are the sets where the outward component of the imposed velocity is positive, zero
and negative, respectively. A natural outflow is specified separately by its traction. -/
def flowBoundaryParts (Γ : Set (FlowSpace n)) (normal w : FlowSpace n → FlowSpace n) :
    Set (FlowSpace n) × Set (FlowSpace n) × Set (FlowSpace n) :=
  ({x ∈ Γ | 0 < ⟪w x, normal x⟫_ℝ}, {x ∈ Γ | ⟪w x, normal x⟫_ℝ = 0},
    {x ∈ Γ | ⟪w x, normal x⟫_ℝ < 0})

/-- In an enclosed flow every point of the essential boundary is characteristic. -/
theorem flowBoundaryParts_characteristic_eq_iff (Γ : Set (FlowSpace n))
    (normal w : FlowSpace n → FlowSpace n) :
    (flowBoundaryParts Γ normal w).2.1 = Γ ↔ ∀ x ∈ Γ, ⟪w x, normal x⟫_ℝ = 0 := by
  constructor
  · intro h x hx
    have hc : x ∈ (flowBoundaryParts Γ normal w).2.1 := h.symm ▸ hx
    exact hc.2
  · intro h
    exact Set.Subset.antisymm (fun _ hx => hx.1) (fun x hx => ⟨hx, h x hx⟩)

/-- **Equation (3.3)** of [elman2014finite]. For an all-essential solution with velocity
continuous on the closure and of class $C^1$ up to the boundary, the volume integral
of the divergence and the boundary fluxes of the solution and imposed data are all zero. -/
theorem flowFluxCompatibility {Ω : Opens (FlowSpace n)} (B : BoundaryData Ω)
    {w s u : FlowSpace n → FlowSpace n} {p : FlowSpace n → ℝ}
    (hu₀ : ContinuousOn u (closure (Ω : Set (FlowSpace n))))
    (hu₁ : ContDiffOnClosure ℝ 1 u (Ω : Set (FlowSpace n)))
    (h : stokesBoundaryProblem Ω B.σ 0 B.ν w s u p) :
    (∫ x in (Ω : Set (FlowSpace n)), EuclideanSpace.div u x) = 0 ∧
      (∫ x, ⟪u x, B.ν x⟫_ℝ ∂B.σ) = 0 ∧
      (∫ x, ⟪w x, B.ν x⟫_ℝ ∂B.σ) = 0 := by
  have hvol : (∫ x in (Ω : Set (FlowSpace n)), EuclideanSpace.div u x) = 0 := by
    rw [setIntegral_congr_fun Ω.isOpen.measurableSet (fun x hx => (h.1 x hx).2), integral_zero]
  have hflux := (B.integral_div_eq u hu₀ hu₁).symm.trans hvol
  refine ⟨hvol, hflux, ?_⟩
  rw [← hflux]
  exact integral_congr_ae (h.2.1.mono fun x hx => congrArg (fun z => ⟪z, B.ν x⟫_ℝ) hx.symm)

/-- Classical all-essential Stokes solutions satisfy the zero-flux compatibility condition
for the measure and outward normal of their Gauss–Green data. -/
theorem IsClassicalStokesSolution.allEssential_flux {Ω : Opens (FlowSpace n)}
    (B : BoundaryData Ω) {w s u : FlowSpace n → FlowSpace n} {p : FlowSpace n → ℝ}
    (h : IsClassicalStokesSolution (StokesSurface.ofBoundaryData B) ∅ w s u p) :
    (∫ x, ⟪w x, B.ν x⟫_ℝ ∂B.σ) = 0 := by
  have hu : ContDiffOnClosure ℝ 1 u (Ω : Set (FlowSpace n)) := by
    apply contDiffOnClosure_one_iff.mpr
    obtain ⟨D, hDc, hDu, _⟩ := h.natural
    exact ⟨h.velocity_regular.of_le (by decide), ⟨u, h.velocity_continuous, fun _ _ => rfl⟩,
      D, hDc, hDu⟩
  have he : u =ᵐ[B.σ] w := by
    simpa [StokesSurface.ofBoundaryData] using h.essential
  have hs := (stokesBoundaryProblem_allEssential_iff Ω B.σ B.ν w s u p).2
    ⟨h.equations, he⟩
  exact (flowFluxCompatibility B h.velocity_continuous hu hs).2.2

/-- **Equation (3.4)** of [elman2014finite]. For an integrable normal velocity on the
all-essential boundary, zero total flux is equivalent to the signed inflow and outflow
fluxes summing to zero. The surface measure is carried by the physical boundary. -/
theorem inflow_outflow_balance {Ω : Opens (FlowSpace n)} (B : BoundaryData Ω)
    (w : FlowSpace n → FlowSpace n) (h : Integrable (fun x => ⟪w x, B.ν x⟫_ℝ) B.σ) :
    (∫ x, ⟪w x, B.ν x⟫_ℝ ∂B.σ) = 0 ↔
      (∫ x in (flowBoundaryParts (frontier (Ω : Set (FlowSpace n))) B.ν w).2.2,
        ⟪w x, B.ν x⟫_ℝ ∂B.σ) +
      (∫ x in (flowBoundaryParts (frontier (Ω : Set (FlowSpace n))) B.ν w).1,
        ⟪w x, B.ν x⟫_ℝ ∂B.σ) = 0 := by
  let f := fun x => ⟪w x, B.ν x⟫_ℝ
  let Γ := frontier (Ω : Set (FlowSpace n))
  let neg := {x ∈ Γ | f x < 0}
  let pos := {x ∈ Γ | 0 < f x}
  have hneg : NullMeasurableSet neg B.σ :=
    isClosed_frontier.measurableSet.nullMeasurableSet.inter
      (nullMeasurableSet_lt h.aestronglyMeasurable.aemeasurable aemeasurable_const)
  have hpos : NullMeasurableSet pos B.σ :=
    isClosed_frontier.measurableSet.nullMeasurableSet.inter
      (nullMeasurableSet_lt aemeasurable_const h.aestronglyMeasurable.aemeasurable)
  have hsplit : f =ᵐ[B.σ] neg.indicator f + pos.indicator f := by
    filter_upwards [B.ae_mem_frontier] with x hx
    change x ∈ Γ at hx
    change f x = neg.indicator f x + pos.indicator f x
    rcases lt_trichotomy (f x) 0 with hn | hz | hp
    · rw [indicator_of_mem (show x ∈ neg from ⟨hx, hn⟩),
        indicator_of_notMem (show x ∉ pos from fun h => not_lt.mpr hn.le h.2), add_zero]
    · simp [neg, pos, hz]
    · rw [indicator_of_notMem (show x ∉ neg from fun h => not_lt.mpr hp.le h.2),
        indicator_of_mem (show x ∈ pos from ⟨hx, hp⟩), zero_add]
  change (∫ x, f x ∂B.σ) = 0 ↔ (∫ x in neg, f x ∂B.σ) + (∫ x in pos, f x ∂B.σ) = 0
  have hf : Integrable f B.σ := h
  have he := (integral_congr_ae hsplit).trans
    (integral_add (hf.indicator₀ hneg) (hf.indicator₀ hpos))
  rw [integral_indicator₀ hneg, integral_indicator₀ hpos] at he
  rw [he]

/-- **Equations (3.5)–(3.7)** of [elman2014finite]. On a vertical outlet of height $H$,
let $v$ be the vertical velocity, let $d_x$ be the horizontal derivative of horizontal
velocity, and let $p,s$ be the pressure and horizontal traction. The normal traction and
divergence equations are $d_x-p=s$ and $d_x+v'=0$. If $v$ vanishes at the two wall endpoints,
the integrated outlet pressure equals the negative integrated horizontal traction. -/
theorem channelOutletPressureMean {H : ℝ} (hH : 0 ≤ H)
    {v dy dx p s : ℝ → ℝ}
    (hv : ∀ y ∈ Icc 0 H, HasDerivAt v (dy y) y)
    (hdy : IntervalIntegrable dy volume 0 H) (hs : IntervalIntegrable s volume 0 H)
    (hwall₀ : v 0 = 0) (hwallH : v H = 0)
    (hdiv : ∀ y ∈ Ioo 0 H, dx y + dy y = 0)
    (htraction : ∀ y ∈ Ioo 0 H, dx y - p y = s y) :
    (∫ y in 0..H, p y) = -(∫ y in 0..H, s y) := by
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun y hy => hv y (by simpa only [uIcc_of_le hH] using hy)) hdy
  have hp : (∫ y in 0..H, p y) = ∫ y in 0..H, -(dy y + s y) := by
    apply intervalIntegral.integral_congr_ae_restrict
    exact (ae_restrict_iff' measurableSet_uIoc).2
      ((ae_iff.2 (by simp) : ∀ᵐ y : ℝ, y ≠ H).mono fun y hy hyI => by
        rw [uIoc_of_le hH] at hyI
        have hy' : y ∈ Ioo 0 H := ⟨hyI.1, lt_of_le_of_ne hyI.2 hy⟩
        linarith [hdiv y hy', htraction y hy'])
  rw [hp, intervalIntegral.integral_neg, intervalIntegral.integral_add hdy hs,
    hFTC, hwall₀, hwallH, sub_self, zero_add]

/-! ### Planar calculus -/

/-- The derivative in coordinate direction $i$ of a scalar field in the plane. -/
noncomputable def planarPartial (i : Fin 2) (f : FlowSpace 2 → ℝ) (x : FlowSpace 2) : ℝ :=
  fderiv ℝ f x (EuclideanSpace.single i 1)

/-- The planar vector with horizontal coordinate `a` and vertical coordinate `b`. -/
noncomputable def planeVector (a b : ℝ) : FlowSpace 2 :=
  a • EuclideanSpace.single 0 1 + b • EuclideanSpace.single 1 1

/-- The horizontal coordinate of the planar vector. -/
@[simp] theorem planeVector_zero_coord (a b : ℝ) : planeVector a b 0 = a := by
  simp [planeVector]

/-- The vertical coordinate of the planar vector. -/
@[simp] theorem planeVector_one_coord (a b : ℝ) : planeVector a b 1 = b := by
  simp [planeVector]

private theorem contDiff_planeVector {k : WithTop ℕ∞} {a b : FlowSpace 2 → ℝ}
    (ha : ContDiff ℝ k a) (hb : ContDiff ℝ k b) :
    ContDiff ℝ k (fun x => planeVector (a x) (b x)) :=
  (ha.smul contDiff_const).add (hb.smul contDiff_const)

@[simp] private theorem planarPartial_const (i : Fin 2) (a : ℝ) (x : FlowSpace 2) :
    planarPartial i (fun _ => a) x = 0 := by simp [planarPartial]

@[simp] private theorem planarPartial_coord (i j : Fin 2) (x : FlowSpace 2) :
    planarPartial i (fun y => y j) x = if i = j then 1 else 0 := by
  change fderiv ℝ (EuclideanSpace.proj j : FlowSpace 2 → ℝ) x _ = _
  rw [ContinuousLinearMap.fderiv]
  simp [PiLp.single_apply, eq_comm]

private theorem planarPartial_add (i : Fin 2) {f g : FlowSpace 2 → ℝ} {x : FlowSpace 2}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    planarPartial i (fun y => f y + g y) x = planarPartial i f x + planarPartial i g x := by
  simp [planarPartial, fderiv_fun_add hf hg]

private theorem planarPartial_sub (i : Fin 2) {f g : FlowSpace 2 → ℝ} {x : FlowSpace 2}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    planarPartial i (fun y => f y - g y) x = planarPartial i f x - planarPartial i g x := by
  simp [planarPartial, fderiv_fun_sub hf hg]

private theorem planarPartial_mul (i : Fin 2) {f g : FlowSpace 2 → ℝ} {x : FlowSpace 2}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    planarPartial i (fun y => f y * g y) x =
      f x * planarPartial i g x + g x * planarPartial i f x := by
  simp [planarPartial, fderiv_fun_mul hf hg]

@[simp] private theorem planarPartial_neg (i : Fin 2) (f : FlowSpace 2 → ℝ) (x : FlowSpace 2) :
    planarPartial i (fun y => -f y) x = -planarPartial i f x := by
  simp [planarPartial, fderiv_fun_neg]

private theorem planarPartial_pow (i : Fin 2) {f : FlowSpace 2 → ℝ} {x : FlowSpace 2}
    (a : ℕ) (hf : DifferentiableAt ℝ f x) :
    planarPartial i (fun y => f y ^ a) x =
      (a : ℝ) * f x ^ (a - 1) * planarPartial i f x := by
  simp [planarPartial, fderiv_fun_pow a hf, smul_eq_mul, nsmul_eq_mul, mul_assoc]

private theorem fderiv_velocity_coord {u : FlowSpace n → FlowSpace n} {x : FlowSpace n}
    (hu : DifferentiableAt ℝ u x) (v : FlowSpace n) (i : Fin n) :
    (fderiv ℝ u x v) i = fderiv ℝ (fun y => u y i) x v := by
  exact (congrArg (fun D : FlowSpace n →L[ℝ] ℝ => D v)
    ((EuclideanSpace.proj i).hasFDerivAt.comp x hu.hasFDerivAt).fderiv).symm

private theorem planar_gradient_coord (p : FlowSpace 2 → ℝ) (x : FlowSpace 2) (i : Fin 2) :
    (∇ p x) i = planarPartial i p x := by
  calc
    (∇ p x) i = ⟪∇ p x, EuclideanSpace.single i 1⟫_ℝ := by
      simp only [EuclideanSpace.inner_single_right, starRingEnd_apply, star_trivial, one_mul]
    _ = planarPartial i p x := inner_gradient_left

/-- For a differentiable planar field the divergence is the sum of the two diagonal derivatives. -/
theorem planarDivergence_eq {u : FlowSpace 2 → FlowSpace 2} {x : FlowSpace 2}
    (hu : DifferentiableAt ℝ u x) :
    EuclideanSpace.div u x =
      planarPartial 0 (fun y => u y 0) x + planarPartial 1 (fun y => u y 1) x := by
  simp [EuclideanSpace.div, Fin.sum_univ_two, planarPartial, fderiv_velocity_coord hu]

private theorem planarLaplacian_eq {f : FlowSpace 2 → ℝ} {x : FlowSpace 2}
    (hf : ContDiffAt ℝ 2 f x) :
    Δ f x = planarPartial 0 (planarPartial 0 f) x + planarPartial 1 (planarPartial 1 f) x := by
  rw [EuclideanSpace.laplacian_eq_sum_fderiv_fderiv_single, Fin.sum_univ_two]
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero
  have h (i : Fin 2) : planarPartial i (planarPartial i f) x =
      fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) := by
    change fderiv ℝ (fun y => fderiv ℝ f y (EuclideanSpace.single i 1)) x
      (EuclideanSpace.single i 1) = _
    rw [fderiv_clm_apply hd (differentiableAt_const _)]
    simp
  rw [h, h]

private theorem velocity_laplacian_coord {u : FlowSpace n → FlowSpace n}
    {x : FlowSpace n} (hu : ContDiffAt ℝ 2 u x) (i : Fin n) :
    (Δ u x) i = Δ (fun y => u y i) x :=
  (hu.laplacian_CLM_comp_left (l := EuclideanSpace.proj i)).symm

private theorem stokes_of_planar_components {Ω : Set (FlowSpace 2)}
    {u : FlowSpace 2 → FlowSpace 2} {p : FlowSpace 2 → ℝ} (hu : ContDiff ℝ 2 u)
    (hm : ∀ x ∈ Ω, ∀ i : Fin 2,
      -(planarPartial 0 (planarPartial 0 (fun y => u y i)) x +
        planarPartial 1 (planarPartial 1 (fun y => u y i)) x) + planarPartial i p x = 0)
    (hd : ∀ x ∈ Ω, planarPartial 0 (fun y => u y 0) x +
      planarPartial 1 (fun y => u y 1) x = 0) :
    StokesEquations Ω u p 0 := by
  intro x hx
  refine ⟨?_, (planarDivergence_eq (hu.differentiable (by decide) x)).trans (hd x hx)⟩
  ext i
  change -(Δ u x) i + (∇ p x) i = 0
  have hi : ContDiffAt ℝ 2 (fun y => u y i) x :=
    show ContDiffAt ℝ 2 ((EuclideanSpace.proj i) ∘ u) x from
      (EuclideanSpace.proj i).contDiff.contDiffAt.comp x hu.contDiffAt
  rw [velocity_laplacian_coord hu.contDiffAt, planar_gradient_coord, planarLaplacian_eq hi]
  exact hm x hx i

/-- **Equations (3.9)–(3.10)** of [elman2014finite]. The stream function $\psi$ gives
velocity $(\partial_y\psi,-\partial_x\psi)$ and the vorticity $\omega$ is the scalar
curl $\partial_xu_y-\partial_yu_x$. -/
def vorticityAndStreamFunction (Ω : Set (FlowSpace 2)) (u : FlowSpace 2 → FlowSpace 2)
    (ω ψ : FlowSpace 2 → ℝ) : Prop :=
  ∀ x ∈ Ω, u x 0 = planarPartial 1 ψ x ∧ u x 1 = -planarPartial 0 ψ x ∧
    ω x = planarPartial 0 (fun y => u y 1) x - planarPartial 1 (fun y => u y 0) x

private theorem exists_planarStreamFunction_of_exactness {Ω : Set (FlowSpace 2)}
    (hΩ : IsOpen Ω) {u : FlowSpace 2 → FlowSpace 2}
    (hu : ContDiffOn ℝ 1 u Ω) (hdiv : EqOn (EuclideanSpace.div u) 0 Ω)
    (hprimitive : ∀ α : FlowSpace 2 → FlowSpace 2 →L[ℝ] ℝ,
      DifferentiableOn ℝ α Ω →
      (∀ x ∈ Ω, ∀ v w, fderiv ℝ α x v w = fderiv ℝ α x w v) →
      ∃ ψ : FlowSpace 2 → ℝ, ∀ x ∈ Ω, HasFDerivAt ψ (α x) x) :
    ∃ ψ : FlowSpace 2 → ℝ, ContDiffOn ℝ 2 ψ Ω ∧
      vorticityAndStreamFunction Ω u
        (fun x => planarPartial 0 (fun y => u y 1) x -
          planarPartial 1 (fun y => u y 0) x) ψ := by
  let rot : FlowSpace 2 →L[ℝ] (FlowSpace 2 →L[ℝ] ℝ) :=
    (EuclideanSpace.proj 0).smulRight (EuclideanSpace.proj 1) -
      (EuclideanSpace.proj 1).smulRight (EuclideanSpace.proj 0)
  let α := rot ∘ u
  have hrot (a b : FlowSpace 2) : rot a b = a 0 * b 1 - a 1 * b 0 := by
    simp [rot, ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  have hα : ContDiffOn ℝ 1 α Ω := rot.contDiff.comp_contDiffOn hu
  have hsym (x : FlowSpace 2) (hx : x ∈ Ω) (v w : FlowSpace 2) :
      fderiv ℝ α x v w = fderiv ℝ α x w v := by
    have hd := hu.differentiableOn one_ne_zero x hx
    have hdu := hd.differentiableAt (hΩ.mem_nhds hx)
    have hD := (rot.hasFDerivAt.comp x hdu.hasFDerivAt).fderiv
    let D := fderiv ℝ u x
    have hdiag : D (EuclideanSpace.single 0 1) 0 + D (EuclideanSpace.single 1 1) 1 = 0 := by
      have h := hdiv hx
      simpa only [EuclideanSpace.div, Fin.sum_univ_two, Pi.zero_apply] using h
    have hexpand (a : FlowSpace 2) (i : Fin 2) :
        D a i = a 0 * D (EuclideanSpace.single 0 1) i + a 1 * D (EuclideanSpace.single 1 1) i := by
      have ha : a = planeVector (a 0) (a 1) := by
        ext j
        fin_cases j <;> simp
      conv_lhs => rw [ha]
      simp only [planeVector, map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    change fderiv ℝ (rot ∘ u) x v w = fderiv ℝ (rot ∘ u) x w v
    rw [hD]
    change rot (D v) w = rot (D w) v
    rw [hrot, hrot, hexpand v 0, hexpand v 1, hexpand w 0, hexpand w 1]
    linear_combination (v 0 * w 1 - v 1 * w 0) * hdiag
  obtain ⟨ψ, hψ⟩ := hprimitive α (hα.differentiableOn one_ne_zero) hsym
  have hderiv : EqOn (fderiv ℝ ψ) α Ω := fun x hx => (hψ x hx).fderiv
  have hψreg : ContDiffOn ℝ 2 ψ Ω := by
    apply (contDiffOn_succ_iff_fderiv_of_isOpen (n := 1) hΩ).mpr
    exact ⟨fun x hx => (hψ x hx).differentiableAt.differentiableWithinAt,
      by simp, hα.congr hderiv⟩
  refine ⟨ψ, hψreg, fun x hx => ⟨?_, ?_, rfl⟩⟩
  · rw [planarPartial, hderiv hx]
    change u x 0 = rot (u x) (EuclideanSpace.single 1 1)
    simp [hrot]
  · rw [planarPartial, hderiv hx]
    change u x 1 = -rot (u x) (EuclideanSpace.single 0 1)
    simp [hrot]

/-- On an open convex planar domain a continuously differentiable
solenoidal velocity admits a twice continuously differentiable stream
function. The rotated velocity defines a closed one-form. -/
theorem exists_planarStreamFunction_convex {Ω : Set (FlowSpace 2)}
    (hΩ : IsOpen Ω) (hconvex : Convex ℝ Ω) {u : FlowSpace 2 → FlowSpace 2}
    (hu : ContDiffOn ℝ 1 u Ω) (hdiv : EqOn (EuclideanSpace.div u) 0 Ω) :
    ∃ ψ : FlowSpace 2 → ℝ, ContDiffOn ℝ 2 ψ Ω ∧
      vorticityAndStreamFunction Ω u
        (fun x => planarPartial 0 (fun y => u y 1) x -
          planarPartial 1 (fun y => u y 0) x) ψ :=
  exists_planarStreamFunction_of_exactness hΩ hu hdiv
    fun _ => hconvex.exists_forall_hasFDerivAt_of_fderiv_symmetric hΩ

/-- **Equation (3.9)** of [elman2014finite]. A $C^1$ solenoidal planar
velocity on a simply connected open domain has a $C^2$ stream function. -/
theorem exists_planarStreamFunction {Ω : Set (FlowSpace 2)}
    (hΩ : IsOpen Ω) (hsc : IsSimplyConnected Ω) {u : FlowSpace 2 → FlowSpace 2}
    (hu : ContDiffOn ℝ 1 u Ω) (hdiv : EqOn (EuclideanSpace.div u) 0 Ω) :
    ∃ ψ : FlowSpace 2 → ℝ, ContDiffOn ℝ 2 ψ Ω ∧
      vorticityAndStreamFunction Ω u
        (fun x => planarPartial 0 (fun y => u y 1) x -
          planarPartial 1 (fun y => u y 0) x) ψ :=
  exists_planarStreamFunction_of_exactness hΩ hu hdiv
    fun _ => hΩ.exists_forall_hasFDerivAt_of_isSimplyConnected hsc

/-- Two differentiable stream functions of the same velocity on a connected
open planar domain differ by an additive constant. -/
theorem planarStreamFunction_unique_mod_constants {Ω : Set (FlowSpace 2)}
    (hΩ : IsOpen Ω) (hconn : IsPreconnected Ω) {u : FlowSpace 2 → FlowSpace 2}
    {ω ψ φ : FlowSpace 2 → ℝ} (hψ : DifferentiableOn ℝ ψ Ω)
    (hφ : DifferentiableOn ℝ φ Ω) (h₁ : vorticityAndStreamFunction Ω u ω ψ)
    (h₂ : vorticityAndStreamFunction Ω u ω φ) :
    ∃ c : ℝ, EqOn ψ (fun x => φ x + c) Ω := by
  apply hΩ.exists_eq_add_of_fderiv_eq hconn hψ hφ
  intro x hx
  have h₀ : planarPartial 0 ψ x = planarPartial 0 φ x := by
    linarith only [(h₁ x hx).2.1, (h₂ x hx).2.1]
  have h₁' : planarPartial 1 ψ x = planarPartial 1 φ x := (h₁ x hx).1.symm.trans (h₂ x hx).1
  ext v
  have hv : v = planeVector (v 0) (v 1) := by
    ext i
    fin_cases i <;> simp
  change fderiv ℝ ψ x v = fderiv ℝ φ x v
  calc
    fderiv ℝ ψ x v = fderiv ℝ ψ x (planeVector (v 0) (v 1)) :=
      congrArg (fderiv ℝ ψ x) hv
    _ = fderiv ℝ φ x (planeVector (v 0) (v 1)) := by
      simp only [planeVector, map_add, map_smul]
      change v 0 • planarPartial 0 ψ x + v 1 • planarPartial 1 ψ x =
        v 0 • planarPartial 0 φ x + v 1 • planarPartial 1 φ x
      rw [h₀, h₁']
    _ = fderiv ℝ φ x v := congrArg (fderiv ℝ φ x) hv.symm

/-! ### Reference boundary data -/

/-- The domain and boundary data for a planar Stokes reference problem. -/
structure StokesReferenceData where
  /-- The open flow region. -/
  domain : Set (FlowSpace 2)
  /-- The portion of the boundary with prescribed velocity. -/
  essentialBoundary : Set (FlowSpace 2)
  /-- The portion of the boundary with prescribed traction. -/
  naturalBoundary : Set (FlowSpace 2)
  /-- The outward normal on the natural boundary. -/
  outletNormal : FlowSpace 2 → FlowSpace 2
  /-- The prescribed velocity on the essential boundary. -/
  wallVelocity : FlowSpace 2 → FlowSpace 2
  /-- The prescribed traction on the natural boundary. -/
  traction : FlowSpace 2 → FlowSpace 2

/-- The Stokes equations and boundary identities for the reference data and a chosen measure. -/
def StokesReferenceData.SatisfiesBoundaryEquations (D : StokesReferenceData)
    (σ : Measure (FlowSpace 2)) (u : FlowSpace 2 → FlowSpace 2) (p : FlowSpace 2 → ℝ) : Prop :=
  stokesBoundaryProblem D.domain (σ.restrict D.essentialBoundary) (σ.restrict D.naturalBoundary)
    D.outletNormal D.wallVelocity D.traction u p

/-- The prescribed part of the boundary of the Poiseuille square is the inlet and the
two horizontal walls, including their endpoints. -/
def poiseuilleEssential : Set (FlowSpace 2) :=
  {x | x 0 = -1 ∧ x 1 ∈ Icc (-1 : ℝ) 1} ∪
    {x | x 0 ∈ Icc (-1 : ℝ) 1 ∧ (x 1 = -1 ∨ x 1 = 1)}

/-- The natural outlet of the Poiseuille square is the open right edge. -/
def poiseuilleOutlet : Set (FlowSpace 2) :=
  {x | x 0 = 1 ∧ x 1 ∈ Ioo (-1 : ℝ) 1}

/-- The parabolic horizontal velocity in (3.12). -/
noncomputable def poiseuilleVelocity (x : FlowSpace 2) : FlowSpace 2 :=
  planeVector (1 - x 1 ^ 2) 0

/-- The pressure in (3.12) with its additive constant fixed by zero outlet traction. -/
noncomputable def poiseuillePressure (x : FlowSpace 2) : ℝ := -2 * x 0 + 2

/-- The stream function normalized to be zero at the bottom wall. -/
noncomputable def poiseuilleStream (x : FlowSpace 2) : ℝ := 2 / 3 + x 1 - (1 / 3) * x 1 ^ 3

/-- The Poiseuille inlet and wall data, with homogeneous natural outlet traction. -/
noncomputable def poiseuilleData : StokesReferenceData where
  domain := Chapter01.squareDomain
  essentialBoundary := poiseuilleEssential
  naturalBoundary := poiseuilleOutlet
  outletNormal := fun _ => EuclideanSpace.single 0 1
  wallVelocity := fun x => if x 0 = -1 then poiseuilleVelocity x else 0
  traction := 0

/-- The backward-facing step is the open channel with the closed lower-left quadrant
removed. Its reentrant corner is at the origin. -/
def stepDomain : Set (FlowSpace 2) :=
  {x | x 0 ∈ Ioo (-1 : ℝ) 5 ∧ x 1 ∈ Ioo (-1 : ℝ) 1} \
    {x | x 0 ≤ 0 ∧ x 1 ≤ 0}

/-- The backward-facing step domain is open. -/
theorem isOpen_stepDomain : IsOpen stepDomain :=
  ((isOpen_Ioo.preimage (EuclideanSpace.proj 0).continuous).inter
    (isOpen_Ioo.preimage (EuclideanSpace.proj 1).continuous)).sdiff
    ((isClosed_le (EuclideanSpace.proj 0).continuous continuous_const).inter
      (isClosed_le (EuclideanSpace.proj 1).continuous continuous_const))

/-- **Example 3.1.2** of [elman2014finite]. The step has a parabolic inlet profile
with peak velocity $A$, stationary walls, and zero traction on the open edge $x=5$.
The source leaves the inlet amplitude unspecified. -/
noncomputable def example_3_1_2 (A : ℝ) : StokesReferenceData where
  domain := stepDomain
  naturalBoundary := {x | x 0 = 5 ∧ x 1 ∈ Ioo (-1 : ℝ) 1}
  essentialBoundary := frontier stepDomain \ {x | x 0 = 5 ∧ x 1 ∈ Ioo (-1 : ℝ) 1}
  outletNormal := fun _ => EuclideanSpace.single 0 1
  wallVelocity := fun x =>
    if x 0 = -1 ∧ x 1 ∈ Icc (0 : ℝ) 1 then planeVector (4 * A * x 1 * (1 - x 1)) 0 else 0
  traction := 0

/-- The three prescriptions for the top lid in Example 3.1.3. -/
inductive CavityLid
  | leaky
  | watertight
  | regularized

/-- The horizontal speed on the lid, extended by zero outside the lid interval. -/
noncomputable def cavityLidSpeed (lid : CavityLid) (x : ℝ) : ℝ :=
  match lid with
  | .leaky => if x ∈ Icc (-1 : ℝ) 1 then 1 else 0
  | .watertight => if x ∈ Ioo (-1 : ℝ) 1 then 1 else 0
  | .regularized => if x ∈ Icc (-1 : ℝ) 1 then 1 - x ^ 4 else 0

/-- The normal on the edges of the square. The upper and lower edges supply the
representative at their endpoints. -/
noncomputable def squareStokesNormal (x : FlowSpace 2) : FlowSpace 2 :=
  if x 1 = 1 then EuclideanSpace.single 1 1
  else if x 1 = -1 then EuclideanSpace.single 1 (-1)
  else if x 0 = 1 then EuclideanSpace.single 0 1
  else EuclideanSpace.single 0 (-1)

/-- The open square used in the Poiseuille, cavity, and colliding-flow examples. -/
def squareStokesDomain : Opens (FlowSpace 2) :=
  ⟨Chapter01.squareDomain, Chapter01.isOpen_squareDomain⟩

private theorem continuous_verticalEdge (a : ℝ) : Continuous (planeVector a) := by
  unfold planeVector
  fun_prop

private theorem continuous_horizontalEdge (b : ℝ) : Continuous (fun t => planeVector t b) := by
  unfold planeVector
  fun_prop

private theorem closure_squareDomain :
    closure Chapter01.squareDomain = {x : FlowSpace 2 | ∀ i, x i ∈ Icc (-1 : ℝ) 1} := by
  let e := PiLp.homeomorph 2 (fun _ : Fin 2 => ℝ)
  have he : e ⁻¹' (univ.pi fun _ : Fin 2 => Ioo (-1 : ℝ) 1) = Chapter01.squareDomain := by
    ext x
    simp [e, PiLp.homeomorph, Chapter01.squareDomain, Set.mem_pi, Fin.forall_fin_two]
  rw [← he, ← e.preimage_closure, closure_pi_set]
  ext x
  simp [e, PiLp.homeomorph, closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1), Pi.le_def,
    Fin.forall_fin_two]; tauto

private theorem mem_frontier_square_of_mem_edge {x : FlowSpace 2}
    (hx₀ : x 0 ∈ Icc (-1 : ℝ) 1) (hx₁ : x 1 ∈ Icc (-1 : ℝ) 1)
    (hside : x 0 = -1 ∨ x 0 = 1 ∨ x 1 = -1 ∨ x 1 = 1) :
    x ∈ frontier Chapter01.squareDomain := by
  rw [frontier, Chapter01.isOpen_squareDomain.interior_eq, closure_squareDomain]
  refine ⟨(Fin.forall_fin_two.2 ⟨hx₀, hx₁⟩), ?_⟩
  intro hx
  change x 0 ∈ Ioo (-1 : ℝ) 1 ∧ x 1 ∈ Ioo (-1 : ℝ) 1 at hx
  rcases hside with h | h | h | h <;> simp [h] at hx

private noncomputable def openEdgeArclength (edge : ℝ → FlowSpace 2) : Measure (FlowSpace 2) :=
  (volume.restrict (Ioo (-1 : ℝ) 1)).map edge

/-- Arclength on the square is the sum of Lebesgue length pushed forward along the
four open edges, each with its arc-length parameter. The four corners have zero length. -/
noncomputable def squareStokesArclength : Measure (FlowSpace 2) :=
  openEdgeArclength (planeVector (-1)) + openEdgeArclength (planeVector 1) +
    openEdgeArclength (fun t => planeVector t (-1)) + openEdgeArclength (fun t => planeVector t 1)

private theorem square_arclength_ae {P : FlowSpace 2 → Prop} (hP : MeasurableSet {x | P x})
    (hleft : ∀ t ∈ Ioo (-1 : ℝ) 1, P (planeVector (-1) t))
    (hright : ∀ t ∈ Ioo (-1 : ℝ) 1, P (planeVector 1 t))
    (hbottom : ∀ t ∈ Ioo (-1 : ℝ) 1, P (planeVector t (-1)))
    (htop : ∀ t ∈ Ioo (-1 : ℝ) 1, P (planeVector t 1)) :
    ∀ᵐ x ∂squareStokesArclength, P x := by
  have hedge {f : ℝ → FlowSpace 2} (hf : Continuous f)
      (h : ∀ t ∈ Ioo (-1 : ℝ) 1, P (f t)) : ∀ᵐ x ∂openEdgeArclength f, P x :=
    (ae_map_iff hf.measurable.aemeasurable hP).2
      ((ae_restrict_mem measurableSet_Ioo).mono h)
  exact ae_add_measure_iff.2
    ⟨ae_add_measure_iff.2
      ⟨ae_add_measure_iff.2
        ⟨hedge (continuous_verticalEdge _) hleft, hedge (continuous_verticalEdge _) hright⟩,
        hedge (continuous_horizontalEdge _) hbottom⟩,
      hedge (continuous_horizontalEdge _) htop⟩

private theorem measurable_squareStokesNormal : Measurable squareStokesNormal := by
  have hm (i : Fin 2) (a : ℝ) : MeasurableSet {x : FlowSpace 2 | x i = a} :=
    measurableSet_eq_fun (EuclideanSpace.proj i).continuous.measurable measurable_const
  unfold squareStokesNormal
  exact Measurable.ite (hm _ _) measurable_const
    (Measurable.ite (hm _ _) measurable_const
      (Measurable.ite (hm _ _) measurable_const measurable_const))

private theorem norm_squareStokesNormal (x : FlowSpace 2) : ‖squareStokesNormal x‖ = 1 := by
  unfold squareStokesNormal
  split_ifs <;> norm_num [PiLp.norm_single]

private theorem openEdgeArclength_apply {f : ℝ → FlowSpace 2} (hf : Continuous f)
    {s : Set (FlowSpace 2)} (hs : MeasurableSet s)
    (h : ∀ t ∈ Ioo (-1 : ℝ) 1, f t ∈ s) :
    openEdgeArclength f s = 2 := by
  have he : f ⁻¹' s ∩ Ioo (-1 : ℝ) 1 = Ioo (-1 : ℝ) 1 :=
    inter_eq_right.2 h
  rw [openEdgeArclength, Measure.map_apply hf.measurable hs,
    Measure.restrict_apply (hf.measurable hs), he, Real.volume_Ioo]
  norm_num

/-- The Stokes surface of the reference square, with arclength and the edge normals. -/
noncomputable def squareStokesSurface : StokesSurface squareStokesDomain where
  σ := squareStokesArclength
  ν := squareStokesNormal
  finite := ⟨by
    have hm {f : ℝ → FlowSpace 2} (hf : Continuous f) : openEdgeArclength f univ = 2 :=
      openEdgeArclength_apply hf MeasurableSet.univ (fun _ _ => mem_univ _)
    simp only [squareStokesArclength, Measure.add_apply,
      hm (continuous_verticalEdge _), hm (continuous_horizontalEdge _)]
    norm_num⟩
  ae_frontier := by
    change ∀ᵐ x ∂squareStokesArclength, x ∈ frontier Chapter01.squareDomain
    apply square_arclength_ae isClosed_frontier.measurableSet
    · intro t ht
      apply mem_frontier_square_of_mem_edge <;> simp [ht.1.le, ht.2.le]
    · intro t ht
      apply mem_frontier_square_of_mem_edge <;> simp [ht.1.le, ht.2.le]
    · intro t ht
      apply mem_frontier_square_of_mem_edge <;> simp [ht.1.le, ht.2.le]
    · intro t ht
      apply mem_frontier_square_of_mem_edge <;> simp [ht.1.le, ht.2.le]
  normal_measurable := measurable_squareStokesNormal.aestronglyMeasurable
  ae_unit_normal := Filter.Eventually.of_forall norm_squareStokesNormal

/-- **Example 3.1.3** of [elman2014finite]. The cavity is all-essential. The top
edge moves horizontally with the chosen lid speed and the other edges are stationary.
The leaky and watertight prescriptions differ only at the two lid corners. The distinction
matters for nodal finite element data. Both give the same trace almost everywhere for arclength.
The regularized lid vanishes at the corners and also changes the speed along the lid. -/
noncomputable def example_3_1_3 (lid : CavityLid) : StokesReferenceData where
  domain := Chapter01.squareDomain
  essentialBoundary := frontier Chapter01.squareDomain
  naturalBoundary := ∅
  outletNormal := squareStokesNormal
  wallVelocity := fun x => if x 1 = 1 then planeVector (cavityLidSpeed lid (x 0)) 0 else 0
  traction := 0

/-- The cavity is enclosed for all three lid profiles. -/
theorem cavity_zero_normal_velocity (lid : CavityLid) (x : FlowSpace 2) :
    ⟪(example_3_1_3 lid).wallVelocity x, squareStokesNormal x⟫_ℝ = 0 := by
  by_cases hx : x 1 = 1
  · simp [example_3_1_3, squareStokesNormal, hx, EuclideanSpace.inner_single_right]
  · simp [example_3_1_3, hx]

/-- At a top corner the leaky lid prescribes unit horizontal velocity. The watertight
and regularized lids prescribe zero there. -/
theorem cavity_lid_corner_values {a : ℝ} (ha : a = -1 ∨ a = 1) :
    (example_3_1_3 .leaky).wallVelocity (planeVector a 1) = planeVector 1 0 ∧
      (example_3_1_3 .watertight).wallVelocity (planeVector a 1) = 0 ∧
      (example_3_1_3 .regularized).wallVelocity (planeVector a 1) = 0 := by
  rcases ha with rfl | rfl <;> norm_num [example_3_1_3, cavityLidSpeed, planeVector]

/-- The leaky and watertight lid data agree almost everywhere for geometric arclength.
Their pointwise corner difference is visible to a finite element node. -/
theorem cavity_leaky_ae_eq_watertight :
    (example_3_1_3 .leaky).wallVelocity =ᵐ[squareStokesArclength]
      (example_3_1_3 .watertight).wallVelocity := by
  have hm : MeasurableSet {x : FlowSpace 2 | x 1 ≠ 1 ∨ x 0 ∈ Ioo (-1 : ℝ) 1} :=
    (measurableSet_eq_fun (EuclideanSpace.proj 1).continuous.measurable
      measurable_const).compl.union
      ((EuclideanSpace.proj 0).continuous.measurable measurableSet_Ioo)
  have h := square_arclength_ae hm
    (fun t ht => Or.inl (by simpa using ne_of_lt ht.2))
    (fun t ht => Or.inl (by simpa using ne_of_lt ht.2))
    (fun t _ => Or.inl (by norm_num))
    (fun t ht => Or.inr (by simpa using ht))
  filter_upwards [h] with x hx
  rcases hx with hnot | hin
  · simp [example_3_1_3, hnot]
  · simp [example_3_1_3, cavityLidSpeed, hin.1, hin.2, hin.1.le, hin.2.le]

/-- The colliding-flow velocity (3.14). -/
noncomputable def collidingVelocity (x : FlowSpace 2) : FlowSpace 2 :=
  planeVector (20 * x 0 * x 1 ^ 3) (5 * x 0 ^ 4 - 5 * x 1 ^ 4)

/-- The colliding-flow pressure (3.14) with an arbitrary additive constant. -/
noncomputable def collidingPressure (c : ℝ) (x : FlowSpace 2) : ℝ :=
  60 * x 0 ^ 2 * x 1 - 20 * x 1 ^ 3 + c

/-- The exact stream function in Example 3.1.4. -/
noncomputable def collidingStream (x : FlowSpace 2) : ℝ := 5 * x 0 * x 1 ^ 4 - x 0 ^ 5

/-- The continuous colliding-flow test prescribes the exact velocity trace everywhere. -/
noncomputable def collidingData : StokesReferenceData where
  domain := Chapter01.squareDomain
  essentialBoundary := frontier Chapter01.squareDomain
  naturalBoundary := ∅
  outletNormal := squareStokesNormal
  wallVelocity := collidingVelocity
  traction := 0

/-! ### Verification of the polynomial solutions -/

local macro "planar_polynomial_deriv" : tactic =>
  `(tactic|
    (norm_num <;>
      simp (config := { failIfUnchanged := false }) (disch := fun_prop) only
        [planarPartial_add, planarPartial_sub, planarPartial_mul, planarPartial_pow,
          planarPartial_neg, planarPartial_const, planarPartial_coord] <;>
      norm_num <;> ring))

private theorem poiseuilleVelocity_smooth : ContDiff ℝ 2 poiseuilleVelocity := by
  unfold poiseuilleVelocity
  apply contDiff_planeVector <;> fun_prop

private theorem poiseuilleVelocity_partial (i j : Fin 2) :
    planarPartial i (fun x => poiseuilleVelocity x j) =
      fun x => (![![0, -2 * x 1], ![0, 0]] : Fin 2 → Fin 2 → ℝ) j i := by
  funext x
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, poiseuilleVelocity,
      planeVector_zero_coord, planeVector_one_coord, planarPartial_const, neg_mul,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] <;>
    planar_polynomial_deriv

private theorem poiseuillePressure_partial (i : Fin 2) (x : FlowSpace 2) :
    planarPartial i poiseuillePressure x = (![(-2 : ℝ), 0] : Fin 2 → ℝ) i := by
  fin_cases i <;> unfold poiseuillePressure <;> planar_polynomial_deriv

/-- The fields (3.12) satisfy the Stokes equations throughout the plane. -/
theorem poiseuille_satisfies_stokes (Ω : Set (FlowSpace 2)) :
    StokesEquations Ω poiseuilleVelocity poiseuillePressure 0 := by
  apply stokes_of_planar_components poiseuilleVelocity_smooth
  · intro x _ i
    fin_cases i <;>
      simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, poiseuilleVelocity_partial, neg_mul,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        planarPartial_const, planarPartial_neg, zero_add, add_zero, neg_zero, neg_neg,
        poiseuillePressure_partial]
    planar_polynomial_deriv
  · intro x _
    simp [poiseuilleVelocity_partial]

private theorem measurableSet_poiseuilleEssential : MeasurableSet poiseuilleEssential :=
  ((measurableSet_eq_fun (EuclideanSpace.proj 0).continuous.measurable measurable_const).inter
      ((EuclideanSpace.proj 1).continuous.measurable measurableSet_Icc)).union
    (((EuclideanSpace.proj 0).continuous.measurable measurableSet_Icc).inter
      ((measurableSet_eq_fun (EuclideanSpace.proj 1).continuous.measurable measurable_const).union
        (measurableSet_eq_fun (EuclideanSpace.proj 1).continuous.measurable measurable_const)))

private theorem measurableSet_poiseuilleOutlet : MeasurableSet poiseuilleOutlet :=
  (measurableSet_eq_fun (EuclideanSpace.proj 0).continuous.measurable measurable_const).inter
    ((EuclideanSpace.proj 1).continuous.measurable measurableSet_Ioo)

/-- The Poiseuille polynomials satisfy the interior equations and the prescribed inlet,
wall and outlet identities for the restrictions of any ambient measure. -/
theorem poiseuille_satisfies_boundary_equations (σ : Measure (FlowSpace 2)) :
    poiseuilleData.SatisfiesBoundaryEquations σ poiseuilleVelocity poiseuillePressure := by
  have hu := poiseuilleVelocity_smooth.differentiable (by decide)
  refine ⟨poiseuille_satisfies_stokes _, ?_, ?_⟩
  · filter_upwards [ae_restrict_mem (μ := σ) measurableSet_poiseuilleEssential] with x hx
    change poiseuilleVelocity x = if x 0 = -1 then poiseuilleVelocity x else 0
    by_cases hleft : x 0 = -1
    · simp [hleft]
    · rw [ite_eq_right hleft]
      rcases hx with hx | hx
      · exact (hleft hx.1).elim
      · rcases hx.2 with hy | hy <;> ext i <;> fin_cases i <;>
          norm_num [poiseuilleVelocity, hy, planeVector]
  · filter_upwards [ae_restrict_mem (μ := σ) measurableSet_poiseuilleOutlet] with x hx
    refine ⟨hu x, ?_⟩
    change fderiv ℝ poiseuilleVelocity x (EuclideanSpace.single 0 1) -
      poiseuillePressure x • EuclideanSpace.single 0 1 = 0
    have hp : poiseuillePressure x = 0 := by
      have h := hx.1
      norm_num [poiseuillePressure, h]
    rw [hp, zero_smul, sub_zero]
    ext i
    rw [fderiv_velocity_coord (hu x)]
    change planarPartial 0 (fun y => poiseuilleVelocity y i) x = 0
    fin_cases i <;> simp [poiseuilleVelocity_partial]

private theorem poiseuilleOutlet_subset_frontier :
    poiseuilleOutlet ⊆ frontier Chapter01.squareDomain := by
  intro x hx
  have hx₀ := hx.1
  exact mem_frontier_square_of_mem_edge (by simp [hx₀])
    ⟨hx.2.1.le, hx.2.2.le⟩ (Or.inr (Or.inl hx₀))

/-- The outlet normal for the Poiseuille data agrees with the square's outward normal
along the open right edge. -/
theorem squareStokesNormal_eq_poiseuilleOutlet :
    EqOn squareStokesNormal poiseuilleData.outletNormal poiseuilleOutlet := by
  intro x hx
  have h₀ : x 0 = 1 := hx.1
  have h₁ : x 1 ≠ 1 := ne_of_lt hx.2.2
  have h₂ : x 1 ≠ -1 := ne_of_gt hx.2.1
  simp [squareStokesNormal, poiseuilleData, h₀, h₁, h₂]

private theorem poiseuille_boundary_restrict :
    squareStokesArclength.restrict poiseuilleOutletᶜ =
      squareStokesArclength.restrict poiseuilleEssential := by
  apply Measure.restrict_congr_set
  suffices h : ∀ᵐ x ∂squareStokesArclength, x ∈ poiseuilleOutletᶜ ↔
      x ∈ poiseuilleEssential by
    exact h.mono fun _ hx => propext hx
  have hm : MeasurableSet {x | x ∈ poiseuilleOutletᶜ ↔ x ∈ poiseuilleEssential} := by
    have h : {x | x ∈ poiseuilleOutletᶜ ↔ x ∈ poiseuilleEssential} =
        (poiseuilleOutletᶜ ∩ poiseuilleEssential) ∪
          (poiseuilleOutlet ∩ poiseuilleEssentialᶜ) := by
      ext x
      by_cases ho : x ∈ poiseuilleOutlet <;> by_cases he : x ∈ poiseuilleEssential <;>
        simp [ho, he]
    rw [h]
    exact (measurableSet_poiseuilleOutlet.compl.inter measurableSet_poiseuilleEssential).union
      (measurableSet_poiseuilleOutlet.inter measurableSet_poiseuilleEssential.compl)
  apply square_arclength_ae hm
  · intro t ht
    norm_num [poiseuilleEssential, poiseuilleOutlet, ht.1.le, ht.2.le]
  · intro t ht
    norm_num [poiseuilleEssential, poiseuilleOutlet, ht.1, ht.2, ne_of_lt ht.2, ne_of_gt ht.1]
  · intro t ht
    simp [poiseuilleEssential, poiseuilleOutlet, ht.1.le, ht.2.le]
  · intro t ht
    simp [poiseuilleEssential, poiseuilleOutlet, ht.1.le, ht.2.le]

/-- The natural outlet has positive arclength. -/
theorem poiseuille_outlet_pos : 0 < squareStokesArclength poiseuilleOutlet := by
  have h := openEdgeArclength_apply (continuous_verticalEdge 1) measurableSet_poiseuilleOutlet
    (fun t ht => show planeVector 1 t ∈ poiseuilleOutlet by simpa [poiseuilleOutlet] using ht)
  rw [squareStokesArclength, Measure.add_apply, Measure.add_apply, Measure.add_apply, h]
  positivity

/-- The square's inlet and walls have positive arclength, as the inlet alone has length two. -/
theorem poiseuille_essential_pos : 0 < squareStokesArclength poiseuilleOutletᶜ := by
  have h := openEdgeArclength_apply (continuous_verticalEdge (-1))
    measurableSet_poiseuilleOutlet.compl
      (fun t _ => show planeVector (-1) t ∈ poiseuilleOutletᶜ by norm_num [poiseuilleOutlet])
  rw [squareStokesArclength, Measure.add_apply, Measure.add_apply, Measure.add_apply, h]
  positivity

/-- **Example 3.1.1, equations (3.12)–(3.13)** of [elman2014finite]. The analytic
Poiseuille fields solve the classical problem on the square with the parabolic inlet,
no-slip walls and zero traction on the open right edge, using geometric arclength. -/
theorem example_3_1_1 :
    IsClassicalStokesSolution squareStokesSurface poiseuilleOutlet
      poiseuilleData.wallVelocity poiseuilleData.traction
      poiseuilleVelocity poiseuillePressure := by
  refine IsClassicalStokesSolution.of_contDiff squareStokesSurface measurableSet_poiseuilleOutlet
    poiseuilleOutlet_subset_frontier poiseuille_essential_pos (fun _ => poiseuille_outlet_pos)
    poiseuilleVelocity_smooth (by unfold poiseuillePressure; fun_prop) ?_
  have h := poiseuille_satisfies_boundary_equations squareStokesArclength
  refine ⟨h.1, ?_, ?_⟩
  · change poiseuilleVelocity =ᵐ[squareStokesArclength.restrict poiseuilleOutletᶜ]
      poiseuilleData.wallVelocity
    rw [poiseuille_boundary_restrict]
    exact h.2.1
  · filter_upwards [h.2.2, ae_restrict_mem (μ := squareStokesArclength)
      measurableSet_poiseuilleOutlet] with x hx hxN
    change DifferentiableAt ℝ poiseuilleVelocity x ∧
      fderiv ℝ poiseuilleVelocity x (squareStokesNormal x) -
        poiseuillePressure x • squareStokesNormal x = poiseuilleData.traction x
    rw [squareStokesNormal_eq_poiseuilleOutlet hxN]
    exact hx

/-- The Poiseuille stream (3.10) is normalized to zero at the bottom wall and has
value $4/3$ at the top wall. Its horizontal derivative at the outlet is zero. -/
theorem poiseuilleStream_properties (Ω : Set (FlowSpace 2)) :
    vorticityAndStreamFunction Ω poiseuilleVelocity (fun x => 2 * x 1) poiseuilleStream ∧
      (∀ x : FlowSpace 2, x 1 = -1 → poiseuilleStream x = 0) ∧
      (∀ x : FlowSpace 2, x 1 = 1 → poiseuilleStream x = 4 / 3) := by
  refine ⟨?_, fun x hx => ?_, fun x hx => ?_⟩
  · intro x _
    refine ⟨?_, ?_, ?_⟩
    · unfold poiseuilleStream
      simp only [poiseuilleVelocity, planeVector_zero_coord]
      planar_polynomial_deriv
    · unfold poiseuilleStream
      simp only [poiseuilleVelocity, planeVector_one_coord]
      planar_polynomial_deriv
    · simp [poiseuilleVelocity_partial]
  · norm_num [poiseuilleStream, hx]
  · norm_num [poiseuilleStream, hx]

private theorem collidingVelocity_smooth : ContDiff ℝ 2 collidingVelocity := by
  unfold collidingVelocity
  apply contDiff_planeVector <;> fun_prop

private theorem collidingVelocity_partial (i j : Fin 2) :
    planarPartial i (fun x => collidingVelocity x j) = fun x =>
      (![![20 * x 1 ^ 3, 60 * x 0 * x 1 ^ 2], ![20 * x 0 ^ 3, -20 * x 1 ^ 3]] :
        Fin 2 → Fin 2 → ℝ) j i := by
  funext x
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, collidingVelocity,
      planeVector_zero_coord, planeVector_one_coord, neg_mul,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] <;>
    planar_polynomial_deriv

private theorem collidingPressure_partial (c : ℝ) (i : Fin 2) (x : FlowSpace 2) :
    planarPartial i (collidingPressure c) x =
      (![120 * x 0 * x 1, 60 * x 0 ^ 2 - 60 * x 1 ^ 2] : Fin 2 → ℝ) i := by
  fin_cases i <;> unfold collidingPressure <;> planar_polynomial_deriv

/-- The colliding-flow polynomials (3.14) solve the Stokes equations throughout the plane. -/
theorem colliding_satisfies_stokes (Ω : Set (FlowSpace 2)) (c : ℝ) :
    StokesEquations Ω collidingVelocity (collidingPressure c) 0 := by
  apply stokes_of_planar_components collidingVelocity_smooth
  · intro x _ i
    fin_cases i <;>
      simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, collidingVelocity_partial, neg_mul,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        planarPartial_neg, neg_add_rev, neg_neg, collidingPressure_partial] <;>
      planar_polynomial_deriv
  · intro x _
    simp [collidingVelocity_partial]

/-- **Example 3.1.4, equation (3.14)** of [elman2014finite]. The polynomial velocity and
pressure solve the classical all-essential problem with the exact trace as boundary data.
The pressure constant is arbitrary. The finite element problem uses interpolated data. -/
theorem example_3_1_4 (c : ℝ) :
    IsClassicalStokesSolution squareStokesSurface ∅ collidingData.wallVelocity
      collidingData.traction collidingVelocity (collidingPressure c) := by
  have hm : 0 < squareStokesArclength univ :=
    poiseuille_essential_pos.trans_le (measure_mono (subset_univ _))
  refine IsClassicalStokesSolution.of_contDiff squareStokesSurface MeasurableSet.empty
    (empty_subset _) (by simpa [squareStokesSurface] using hm) (by simp)
    collidingVelocity_smooth (by unfold collidingPressure; fun_prop) ?_
  refine ⟨colliding_satisfies_stokes _ c, Filter.EventuallyEq.rfl, ?_⟩
  simp

/-- The exact colliding-flow stream function differentiates to the velocity in (3.14). -/
theorem collidingStream_properties (Ω : Set (FlowSpace 2)) :
    vorticityAndStreamFunction Ω collidingVelocity
      (fun x => 20 * x 0 ^ 3 - 60 * x 0 * x 1 ^ 2) collidingStream := by
  intro x _
  refine ⟨?_, ?_, ?_⟩
  · unfold collidingStream
    simp only [collidingVelocity, planeVector_zero_coord]
    planar_polynomial_deriv
  · unfold collidingStream
    simp only [collidingVelocity, planeVector_one_coord]
    planar_polynomial_deriv
  · simp [collidingVelocity_partial]

/-- **Equation (3.10)** of [elman2014finite]. On an open set, a twice continuously
differentiable stream function representing the velocity has negative Laplacian equal
to the scalar vorticity. -/
theorem neg_laplacian_stream_eq_vorticity {Ω : Set (FlowSpace 2)} (hΩ : IsOpen Ω)
    {u : FlowSpace 2 → FlowSpace 2} {ω ψ : FlowSpace 2 → ℝ}
    (hψ : ContDiffOn ℝ 2 ψ Ω) (h : vorticityAndStreamFunction Ω u ω ψ) :
    ∀ x ∈ Ω, -Δ ψ x = ω x := by
  intro x hx
  have hxΩ : ∀ᶠ y in nhds x, y ∈ Ω := hΩ.mem_nhds hx
  have h₀ : (fun y => u y 0) =ᶠ[nhds x] planarPartial 1 ψ :=
    hxΩ.mono fun y hy => (h y hy).1
  have h₁ : (fun y => u y 1) =ᶠ[nhds x] (fun y => -planarPartial 0 ψ y) :=
    hxΩ.mono fun y hy => (h y hy).2.1
  have he₀ : planarPartial 1 (fun y => u y 0) x = planarPartial 1 (planarPartial 1 ψ) x :=
    congrArg (fun D : FlowSpace 2 →L[ℝ] ℝ => D (EuclideanSpace.single 1 1))
      (h₀.fderiv_eq (𝕜 := ℝ))
  have he₁ : planarPartial 0 (fun y => u y 1) x = -planarPartial 0 (planarPartial 0 ψ) x := by
    rw [← planarPartial_neg]
    exact congrArg (fun D : FlowSpace 2 →L[ℝ] ℝ => D (EuclideanSpace.single 0 1))
      (h₁.fderiv_eq (𝕜 := ℝ))
  rw [planarLaplacian_eq (hψ.contDiffAt (hΩ.mem_nhds hx)), (h x hx).2.2, he₀, he₁]
  ring

private noncomputable def coordinatePartial (i : Fin n) (f : FlowSpace n → ℝ)
    (x : FlowSpace n) : ℝ :=
  fderiv ℝ f x (EuclideanSpace.single i 1)

private theorem coordinatePartial_congr_of_eqOn {Ω : Set (FlowSpace n)} (hΩ : IsOpen Ω)
    {f g : FlowSpace n → ℝ} (h : EqOn f g Ω) (i : Fin n) :
    EqOn (coordinatePartial i f) (coordinatePartial i g) Ω := by
  intro x hx
  have hmem : ∀ᶠ y in nhds x, y ∈ Ω := hΩ.mem_nhds hx
  have hf : f =ᶠ[nhds x] g := hmem.mono h
  exact congrArg (fun D : FlowSpace n →L[ℝ] ℝ => D (EuclideanSpace.single i 1))
    (hf.fderiv_eq (𝕜 := ℝ))

private theorem coordinatePartial_contDiffAt_one {f : FlowSpace n → ℝ} {x : FlowSpace n}
    (hf : ContDiffAt ℝ 2 f x) (i : Fin n) : ContDiffAt ℝ 1 (coordinatePartial i f) x :=
  (hf.fderiv_right (m := 1) (by decide)).clm_apply contDiffAt_const

private theorem coordinatePartial_contDiffAt_two {f : FlowSpace n → ℝ} {x : FlowSpace n}
    (hf : ContDiffAt ℝ 3 f x) (i : Fin n) : ContDiffAt ℝ 2 (coordinatePartial i f) x :=
  (hf.fderiv_right (m := 2) (by decide)).clm_apply contDiffAt_const

private theorem coordinatePartial_comm {f : FlowSpace n → ℝ} {x : FlowSpace n}
    (hf : ContDiffAt ℝ 2 f x) (i j : Fin n) :
    coordinatePartial i (coordinatePartial j f) x =
      coordinatePartial j (coordinatePartial i f) x := by
  have hd := (hf.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero
  have h (a b : Fin n) : coordinatePartial a (coordinatePartial b f) x =
      fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) := by
    change fderiv ℝ (fun y => fderiv ℝ f y (EuclideanSpace.single b 1)) x
      (EuclideanSpace.single a 1) = _
    rw [fderiv_clm_apply hd (differentiableAt_const _)]
    simp
  rw [h i j, h j i]
  exact hf.isSymmSndFDerivAt (by simp) _ _

private theorem coordinateLaplacian_eqOn {Ω : Set (FlowSpace n)} (hΩ : IsOpen Ω)
    {f : FlowSpace n → ℝ} (hf : ContDiffOn ℝ 2 f Ω) :
    EqOn (Δ f) (fun x => ∑ j : Fin n, coordinatePartial j (coordinatePartial j f) x) Ω :=
  fun _ hx => Elliptic.laplacian_eq_sum_fderiv_fderiv ⟨Ω, hΩ⟩ hf hx

private theorem coordinatePartial_laplacian_comm {Ω : Set (FlowSpace n)} (hΩ : IsOpen Ω)
    {f : FlowSpace n → ℝ} (hf : ContDiffOn ℝ 3 f Ω) (i : Fin n) :
    EqOn (Δ (coordinatePartial i f)) (coordinatePartial i (Δ f)) Ω := by
  have hF (y : FlowSpace n) (hy : y ∈ Ω) : ContDiffAt ℝ 3 f y :=
    hf.contDiffAt (hΩ.mem_nhds hy)
  have hPartial (j : Fin n) : ContDiffOn ℝ 2 (coordinatePartial j f) Ω :=
    fun y hy => (coordinatePartial_contDiffAt_two (hF y hy) j).contDiffWithinAt
  intro x hx
  have hD (j : Fin n) : DifferentiableAt ℝ (coordinatePartial j (coordinatePartial j f)) x := by
    have hj := coordinatePartial_contDiffAt_one ((hPartial j).contDiffAt (hΩ.mem_nhds hx)) j
    exact hj.differentiableAt one_ne_zero
  have hSum := coordinateLaplacian_eqOn hΩ (hf.of_le (by decide))
  rw [coordinateLaplacian_eqOn hΩ (hPartial i) hx, coordinatePartial_congr_of_eqOn hΩ hSum i hx]
  change (∑ j : Fin n, coordinatePartial j (coordinatePartial j (coordinatePartial i f)) x) =
    fderiv ℝ (fun y => ∑ j : Fin n, coordinatePartial j (coordinatePartial j f) y) x
      (EuclideanSpace.single i 1)
  rw [fderiv_fun_sum (fun j _ => hD j), sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  change coordinatePartial j (coordinatePartial j (coordinatePartial i f)) x =
    coordinatePartial i (coordinatePartial j (coordinatePartial j f)) x
  calc
    _ = coordinatePartial j (coordinatePartial i (coordinatePartial j f)) x :=
      coordinatePartial_congr_of_eqOn hΩ (fun y hy =>
        coordinatePartial_comm ((hF y hy).of_le (by decide)) j i) j hx
    _ = _ := coordinatePartial_comm ((hPartial j).contDiffAt (hΩ.mem_nhds hx)) j i

/-- **Equation (3.8)** of [elman2014finite] in two dimensions. Curling
unforced Stokes gives the harmonicity of the scalar vorticity. -/
theorem stokesPlanarVorticity_harmonic {Ω : Set (FlowSpace 2)} (hΩ : IsOpen Ω)
    {u : FlowSpace 2 → FlowSpace 2} {p ω : FlowSpace 2 → ℝ}
    (hu : ContDiffOn ℝ 3 u Ω) (hp : ContDiffOn ℝ 2 p Ω)
    (hs : StokesEquations Ω u p 0)
    (hω : EqOn ω (fun y => planarPartial 0 (fun z => u z 1) y -
      planarPartial 1 (fun z => u z 0) y) Ω) :
    EqOn (Δ ω) 0 Ω := by
  let f (i : Fin 2) := fun y => u y i
  have hF (i : Fin 2) : ContDiffOn ℝ 3 (f i) Ω :=
    show ContDiffOn ℝ 3 ((EuclideanSpace.proj i) ∘ u) Ω from
      (EuclideanSpace.proj i).contDiff.comp_contDiffOn hu
  have hEq (i : Fin 2) : EqOn (Δ (f i)) (coordinatePartial i p) Ω := by
    intro x hx
    have h := congrArg (fun v : FlowSpace 2 => v i) (hs x hx).1
    change -(Δ u x) i + (∇ p x) i = 0 at h
    rw [velocity_laplacian_coord
      ((hu.contDiffAt (hΩ.mem_nhds hx)).of_le (by decide)), planar_gradient_coord] at h
    change -Δ (f i) x + coordinatePartial i p x = 0 at h
    exact eq_of_sub_eq_zero (by linarith only [h])
  intro x hx
  have hf (i : Fin 2) : ContDiffAt ℝ 3 (f i) x := (hF i).contDiffAt (hΩ.mem_nhds hx)
  have hN : ∀ᶠ y in nhds x, y ∈ Ω := hΩ.mem_nhds hx
  have hlocal : ω =ᶠ[nhds x] (fun y => coordinatePartial 0 (f 1) y - coordinatePartial 1 (f 0) y) :=
    hN.mono hω
  have hL := (InnerProductSpace.laplacian_congr_nhds hlocal).eq_of_nhds
  rw [hL]
  change Δ (coordinatePartial 0 (f 1) - coordinatePartial 1 (f 0)) x = 0
  rw [(coordinatePartial_contDiffAt_two (hf 1) 0).laplacian_sub
      (coordinatePartial_contDiffAt_two (hf 0) 1),
    coordinatePartial_laplacian_comm hΩ (hF 1) 0 hx,
    coordinatePartial_laplacian_comm hΩ (hF 0) 1 hx,
    coordinatePartial_congr_of_eqOn hΩ (hEq 1) 0 hx,
    coordinatePartial_congr_of_eqOn hΩ (hEq 0) 1 hx,
    coordinatePartial_comm (hp.contDiffAt (hΩ.mem_nhds hx)) 0 1, sub_self]

private theorem curl_coord (u : FlowSpace 3 → FlowSpace 3) (x : FlowSpace 3) (i : Fin 3) :
    EuclideanSpace.curl u x i =
      EuclideanSpace.jacobian u x (i + 2) (i + 1) -
        EuclideanSpace.jacobian u x (i + 1) (i + 2) := by
  fin_cases i <;> rfl

/-- The curl of a $C^2$ pressure gradient vanishes in the interior by symmetry
of its mixed coordinate derivatives. -/
theorem curl_gradient_eq_zero_3d {Ω : Set (FlowSpace 3)} (hΩ : IsOpen Ω)
    {p : FlowSpace 3 → ℝ} (hp : ContDiffOn ℝ 2 p Ω) :
    EqOn (EuclideanSpace.curl (∇ p)) 0 Ω := by
  intro x hx
  have hp₂ := hp.contDiffAt (hΩ.mem_nhds hx)
  have hcoord (i : Fin 3) : (fun y => (∇ p y) i) = coordinatePartial i p :=
    funext fun y => EuclideanSpace.gradient_apply p y i
  have hgrad : DifferentiableAt ℝ (∇ p) x := by
    apply ContDiffAt.differentiableAt _ (n := 1) one_ne_zero
    apply contDiffAt_euclidean.mpr
    intro i
    rw [hcoord i]
    exact coordinatePartial_contDiffAt_one hp₂ i
  have hsymm (i j : Fin 3) :
      EuclideanSpace.jacobian (∇ p) x i j = EuclideanSpace.jacobian (∇ p) x j i := by
    simp only [EuclideanSpace.jacobian_apply, fderiv_velocity_coord hgrad, hcoord]
    exact coordinatePartial_comm hp₂ j i
  ext i
  rw [curl_coord, hsymm (i + 2) (i + 1), sub_self]
  rfl

private theorem curl_contDiffAt_two {u : FlowSpace 3 → FlowSpace 3} {x : FlowSpace 3}
    (hu : ContDiffAt ℝ 3 u x) : ContDiffAt ℝ 2 (EuclideanSpace.curl u) x := by
  have hJacobian (i j : Fin 3) :
      ContDiffAt ℝ 2 (fun y => EuclideanSpace.jacobian u y i j) x := by
    exact (EuclideanSpace.proj i).contDiff.contDiffAt.comp x
      ((hu.fderiv_right (m := 2) (by decide)).clm_apply contDiffAt_const)
  apply contDiffAt_euclidean.mpr
  intro i
  simp only [curl_coord]
  exact (hJacobian (i + 2) (i + 1)).sub (hJacobian (i + 1) (i + 2))

/-- The three-dimensional curl commutes with the componentwise Laplacian
for a $C^3$ vector field on an open set. -/
theorem curl_laplacian_comm_3d {Ω : Set (FlowSpace 3)} (hΩ : IsOpen Ω)
    {u : FlowSpace 3 → FlowSpace 3} (hu : ContDiffOn ℝ 3 u Ω) :
    EqOn (Δ (EuclideanSpace.curl u)) (EuclideanSpace.curl (Δ u)) Ω := by
  let f (i : Fin 3) := fun y => u y i
  have hf (i : Fin 3) : ContDiffOn ℝ 3 (f i) Ω := contDiffOn_euclidean.mp hu i
  have hjac (i j : Fin 3) :
      EqOn (fun y => EuclideanSpace.jacobian u y i j) (coordinatePartial j (f i)) Ω :=
    fun x hx => fderiv_velocity_coord
      (hu.differentiableOn (by decide) x hx |>.differentiableAt (hΩ.mem_nhds hx))
      (EuclideanSpace.single j 1) i
  have hLap (i : Fin 3) : EqOn (fun y => (Δ u y) i) (Δ (f i)) Ω :=
    fun x hx => velocity_laplacian_coord ((hu.contDiffAt (hΩ.mem_nhds hx)).of_le (by decide)) i
  intro x hx
  have hxΩ := hΩ.mem_nhds hx
  have hPart (i j : Fin 3) : ContDiffAt ℝ 2 (coordinatePartial j (f i)) x :=
    coordinatePartial_contDiffAt_two ((hf i).contDiffAt hxΩ) j
  have hLapDiff : DifferentiableAt ℝ (Δ u) x := by
    apply differentiableAt_euclidean.mpr
    intro i
    have h := (hLap i).eventuallyEq_of_mem hxΩ
    have hDiff : DifferentiableAt ℝ (Δ (f i)) x := by
      have hsum := coordinateLaplacian_eqOn hΩ ((hf i).of_le (by decide))
      refine DifferentiableAt.congr_of_eventuallyEq (DifferentiableAt.fun_sum fun j _ => ?_)
        (hsum.eventuallyEq_of_mem hxΩ)
      exact (coordinatePartial_contDiffAt_one (hPart i j) j).differentiableAt one_ne_zero
    exact hDiff.congr_of_eventuallyEq h
  have hComm (i j : Fin 3) :
      Δ (coordinatePartial j (f i)) x = EuclideanSpace.jacobian (Δ u) x i j := by
    rw [coordinatePartial_laplacian_comm hΩ (hf i) j hx, EuclideanSpace.jacobian_apply,
      fderiv_velocity_coord hLapDiff]
    exact (coordinatePartial_congr_of_eqOn hΩ (hLap i) j hx).symm
  have hCurl (i : Fin 3) : EqOn (fun y => EuclideanSpace.curl u y i)
      (coordinatePartial (i + 1) (f (i + 2)) - coordinatePartial (i + 2) (f (i + 1))) Ω := by
    intro y hy
    exact (curl_coord u y i).trans
      (congrArg₂ (· - ·) (hjac (i + 2) (i + 1) hy) (hjac (i + 1) (i + 2) hy))
  ext i
  rw [velocity_laplacian_coord (curl_contDiffAt_two (hu.contDiffAt hxΩ)), curl_coord,
    (InnerProductSpace.laplacian_congr_nhds ((hCurl i).eventuallyEq_of_mem hxΩ)).eq_of_nhds,
    (hPart (i + 2) (i + 1)).laplacian_sub (hPart (i + 1) (i + 2)), hComm, hComm]

/-- **Equation (3.8)** of [elman2014finite]. The three-dimensional vorticity
$\nabla \times u$ of a smooth unforced Stokes solution is harmonic in the interior. -/
theorem stokesVorticity_harmonic_3d {Ω : Set (FlowSpace 3)} (hΩ : IsOpen Ω)
    {u : FlowSpace 3 → FlowSpace 3} {p : FlowSpace 3 → ℝ}
    (hu : ContDiffOn ℝ 3 u Ω) (hp : ContDiffOn ℝ 2 p Ω)
    (hs : StokesEquations Ω u p 0) :
    EqOn (Δ (EuclideanSpace.curl u)) 0 Ω := by
  have hMomentum : EqOn (Δ u) (∇ p) Ω := by
    intro x hx
    have h : -(Δ u x) + ∇ p x = 0 := (hs x hx).1
    exact (eq_of_sub_eq_zero (by rwa [sub_eq_add_neg, add_comm])).symm
  intro x hx
  have hLocal := hMomentum.eventuallyEq_of_mem (hΩ.mem_nhds hx)
  have hCurl : EuclideanSpace.curl (Δ u) x = EuclideanSpace.curl (∇ p) x := by
    unfold EuclideanSpace.curl
    simp only [EuclideanSpace.jacobian_apply, hLocal.fderiv_eq (𝕜 := ℝ)]
  exact (curl_laplacian_comm_3d hΩ hu hx).trans (hCurl.trans (curl_gradient_eq_zero_3d hΩ hp hx))

/-- The vorticity in (3.8) is $C^2$ and its Laplacian vanishes locally at every
interior point. -/
theorem stokesVorticity_harmonicOnNhd_3d {Ω : Set (FlowSpace 3)} (hΩ : IsOpen Ω)
    {u : FlowSpace 3 → FlowSpace 3} {p : FlowSpace 3 → ℝ}
    (hu : ContDiffOn ℝ 3 u Ω) (hp : ContDiffOn ℝ 2 p Ω)
    (hs : StokesEquations Ω u p 0) :
    InnerProductSpace.HarmonicOnNhd (EuclideanSpace.curl u) Ω :=
  fun _ hx => ⟨curl_contDiffAt_two (hu.contDiffAt (hΩ.mem_nhds hx)),
    (stokesVorticity_harmonic_3d hΩ hu hp hs).eventuallyEq_of_mem (hΩ.mem_nhds hx)⟩

/-- **Equation (3.11)** of [elman2014finite]. A stream function for a
smooth interior Stokes solution solves the planar
stream-function–vorticity equations. -/
theorem stokesStreamVorticity {Ω : Set (FlowSpace 2)} (hΩ : IsOpen Ω)
    {u : FlowSpace 2 → FlowSpace 2} {p ω ψ : FlowSpace 2 → ℝ}
    (hu : ContDiffOn ℝ 3 u Ω) (hp : ContDiffOn ℝ 2 p Ω) (hψ : ContDiffOn ℝ 2 ψ Ω)
    (hs : StokesEquations Ω u p 0) (h : vorticityAndStreamFunction Ω u ω ψ) :
    ∀ x ∈ Ω, Δ ω x = 0 ∧ Δ ψ x + ω x = 0 := by
  intro x hx
  refine ⟨stokesPlanarVorticity_harmonic hΩ hu hp hs (fun y hy => (h y hy).2.2) hx, ?_⟩
  linarith only [neg_laplacian_stream_eq_vorticity hΩ hψ h x hx]

/-- On a vertical outlet with homogeneous horizontal traction, integration
from the bottom wall gives the outward derivative of the stream function.
Here `v` is vertical velocity and `dx` is the horizontal derivative of
horizontal velocity on the outlet. -/
theorem stream_outlet_of_traction {Y : ℝ} (hY : 0 ≤ Y)
    {v dy dx p : ℝ → ℝ} {normalDerivative : ℝ}
    (hv : ∀ y ∈ Icc 0 Y, HasDerivAt v (dy y) y)
    (hdy : IntervalIntegrable dy volume 0 Y) (hwall : v 0 = 0)
    (hdiv : ∀ y ∈ Ioo 0 Y, dx y + dy y = 0)
    (htraction : ∀ y ∈ Ioo 0 Y, dx y - p y = 0)
    (hstream : normalDerivative = -v Y) :
    normalDerivative = ∫ y in 0..Y, p y := by
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun y hy => hv y (by simpa only [uIcc_of_le hY] using hy)) hdy
  have hp : (∫ y in 0..Y, p y) = ∫ y in 0..Y, -dy y := by
    apply intervalIntegral.integral_congr_ae_restrict
    exact (ae_restrict_iff' measurableSet_uIoc).2
      ((ae_iff.2 (by simp) : ∀ᵐ y : ℝ, y ≠ Y).mono fun y hy hyI => by
        rw [uIoc_of_le hY] at hyI
        have hI : y ∈ Ioo 0 Y := ⟨hyI.1, lt_of_le_of_ne hyI.2 hy⟩
        linarith only [hdiv y hI, htraction y hI])
  rw [hp, intervalIntegral.integral_neg, hFTC, hwall, sub_zero, hstream]

/-- **Example 3.1.2** of [elman2014finite]. A Stokes velocity with a
$C^1$ extension across the closed outlet has zero integrated outlet pressure
under zero horizontal traction and no vertical velocity at the wall endpoints.
The outlet arclength coordinate runs from $0$ to $2$. -/
theorem step_outlet_pressureMean {u : FlowSpace 2 → FlowSpace 2} {p : FlowSpace 2 → ℝ}
    {U : Set (FlowSpace 2)} (hU : IsOpen U) (hu : ContDiffOn ℝ 1 u U)
    (houtlet : ∀ y ∈ Icc (-1 : ℝ) 1, planeVector 5 y ∈ U)
    (hs : StokesEquations stepDomain u p 0)
    (hwall₀ : u (planeVector 5 (-1)) 1 = 0) (hwall₁ : u (planeVector 5 1) 1 = 0)
    (htraction : ∀ y ∈ Ioo (-1 : ℝ) 1, planarPartial 0 (fun x => u x 0)
      (planeVector 5 y) - p (planeVector 5 y) = 0) :
    (∫ t in (0 : ℝ)..2, p (planeVector 5 (t - 1))) = 0 := by
  let e₀ : FlowSpace 2 := EuclideanSpace.single 0 1
  let e₁ : FlowSpace 2 := EuclideanSpace.single 1 1
  let P := fun t : ℝ => planeVector 5 (t - 1)
  let v := fun t => u (P t) 1
  let dx := fun t => (fderiv ℝ u (P t) e₀) 0
  let dy := fun t => (fderiv ℝ u (P t) e₁) 1
  have hU' (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 2) : P t ∈ U :=
    houtlet _ ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hP (t : ℝ) : HasDerivAt P e₁ t := by
    change HasDerivAt (fun t => (5 : ℝ) • e₀ + (t - 1) • e₁) e₁ t
    simpa only [one_smul, id_eq] using
      (((hasDerivAt_id t).sub_const (1 : ℝ)).smul_const e₁).const_add ((5 : ℝ) • e₀)
  have hD : ContinuousOn (fderiv ℝ u) U := by
    intro x hx
    have h := hu.contDiffAt (hU.mem_nhds hx)
    exact (h.fderiv_right (m := 0) (by decide)).continuousAt.continuousWithinAt
  have hdy : IntervalIntegrable dy volume 0 2 := by
    have hcont : ContinuousOn dy (Icc (0 : ℝ) 2) := by
      have hPcont : Continuous P := continuous_iff_continuousAt.mpr
        (fun t => (hP t).continuousAt)
      exact ((EuclideanSpace.proj 1).continuous.comp
        (ContinuousLinearMap.apply ℝ (FlowSpace 2) e₁).continuous).comp_continuousOn
        (hD.comp hPcont.continuousOn hU')
    exact hcont.intervalIntegrable_of_Icc (by norm_num)
  have hderiv (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 2) : HasDerivAt v (dy t) t := by
    have hd := (hu.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds (hU' t ht))
    have hh := hd.hasFDerivAt.comp_hasDerivAt t (hP t)
    exact (EuclideanSpace.proj 1).hasFDerivAt.comp_hasDerivAt t hh
  have hdiv (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 2) : dx t + dy t = 0 := by
    let W := stepDomain ∩ U
    let l := fun s : ℝ => planeVector s (t - 1)
    have hL : Continuous l := by
      change Continuous (fun s : ℝ => s • e₀ + (t - 1) • e₁)
      fun_prop
    have hpre : l ⁻¹' U ∈ nhds (5 : ℝ) :=
      hL.continuousAt.preimage_mem_nhds (hU.mem_nhds (hU' t ⟨ht.1.le, ht.2.le⟩))
    obtain ⟨d, hd, hball⟩ := Metric.mem_nhds_iff.mp hpre
    let δ := min d 1
    have hδ : 0 < δ := lt_min hd zero_lt_one
    have hMap : MapsTo l (Ioo (5 - δ) 5) W := by
      intro s h
      have hs₁ : 0 < s := by
        have hδ' : δ ≤ 1 := min_le_right _ _
        linarith [h.1]
      have hy₀ : -1 < t - 1 := by linarith [ht.1]
      have hy₁ : t - 1 < 1 := by linarith [ht.2]
      refine ⟨?_, hball ?_⟩
      · change planeVector s (t - 1) ∈ stepDomain
        simp only [stepDomain, mem_sdiff, mem_ofPred_eq, planeVector_zero_coord,
          planeVector_one_coord, mem_Ioo]
        exact ⟨⟨⟨by linarith, h.2⟩, hy₀, hy₁⟩, fun h => hs₁.not_ge h.1⟩
      · rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr h.2)]
        exact (by linarith [h.1] : -(s - 5) < δ).trans_le (min_le_left _ _)
    have hclosed : P t ∈ closure W := by
      apply closure_mono hMap.image_subset
      apply image_closure_subset_closure_image hL
      refine ⟨5, ?_, rfl⟩
      rw [closure_Ioo (ne_of_lt (by linarith : (5 : ℝ) - δ < 5))]
      exact right_mem_Icc.mpr (by linarith)
    have hdivC : ContinuousOn (EuclideanSpace.div u) U := by
      have hcomp (i : Fin 2) : ContinuousOn
          (fun x => (fderiv ℝ u x (EuclideanSpace.single i 1)) i) U := by
        let ei : FlowSpace 2 := EuclideanSpace.single i (1 : ℝ)
        have hc := (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
          (ContinuousLinearMap.apply ℝ (FlowSpace 2) ei).continuous
        exact hc.comp_continuousOn hD
      have hsum := (hcomp 0).add (hcomp 1)
      have heq : EuclideanSpace.div u =
          ((fun x => (fderiv ℝ u x (EuclideanSpace.single 0 1)) 0) +
            fun x => (fderiv ℝ u x (EuclideanSpace.single 1 1)) 1) := by
        funext x
        change (∑ i : Fin 2, (fderiv ℝ u x (EuclideanSpace.single i 1)) i) = _
        rw [Fin.sum_univ_two]
        rfl
      rw [heq]
      exact hsum
    have hzero : EqOn (EuclideanSpace.div u) 0 W := fun x hx => (hs x hx.1).2
    have he := hzero.of_subset_closure (t := closure W ∩ U)
      (hdivC.mono inter_subset_right) continuousOn_const
      (fun _ hx => ⟨subset_closure hx, hx.2⟩) inter_subset_left
      ⟨hclosed, hU' t ⟨ht.1.le, ht.2.le⟩⟩
    simpa only [EuclideanSpace.div, Fin.sum_univ_two, dx, dy, Pi.zero_apply] using he
  have htraction' (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 2) : dx t - p (P t) = 0 := by
    have hd := (hu.differentiableOn one_ne_zero).differentiableAt
      (hU.mem_nhds (hU' t ⟨ht.1.le, ht.2.le⟩))
    dsimp only [dx, e₀]
    rw [fderiv_velocity_coord hd]
    exact htraction _ ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hv₀ : v 0 = 0 := by simpa [v, P] using hwall₀
  have hv₂ : v 2 = 0 := by norm_num [v, P, hwall₁]
  simpa only [intervalIntegral.integral_zero, neg_zero] using
    channelOutletPressureMean (by norm_num : (0 : ℝ) ≤ 2) hderiv hdy
      (intervalIntegrable_const (c := 0)) hv₀ hv₂ hdiv htraction'

/-- In the analytic Poiseuille solution, the outlet derivative of the stream function
equals the integral of pressure from the bottom wall to the given outlet point. -/
theorem poiseuilleStream_outlet (y : ℝ) :
    planarPartial 0 poiseuilleStream (planeVector 1 y) =
      ∫ t in (-1 : ℝ)..y, poiseuillePressure (planeVector 1 t) := by
  have hp : (fun t : ℝ => poiseuillePressure (planeVector 1 t)) = 0 := by
    funext t
    simp [poiseuillePressure]
  rw [hp]
  change planarPartial 0 poiseuilleStream (planeVector 1 y) = ∫ t in (-1 : ℝ)..y, (0 : ℝ)
  rw [intervalIntegral.integral_zero]
  unfold poiseuilleStream
  planar_polynomial_deriv

/-- For any supplied nodal basis, the interpolant of the colliding-flow velocity takes
the exact values (3.14) at its nodes. A mesh basis and a discrete boundary lift are
needed to instantiate this as the boundary data of a finite element problem. -/
theorem collidingVelocity_nodalInterp_apply {ι : Type*} [Fintype ι]
    {node : ι → FlowSpace 2} {shape : ι → FlowSpace 2 → ℝ}
    (h : Approximation.IsNodalBasis node shape) (i : ι) :
    Approximation.nodalInterp node shape collidingVelocity (node i) = collidingVelocity (node i) :=
  h.nodalInterp_apply_node collidingVelocity i

end ElmanSilvesterWathen.Chapter03
