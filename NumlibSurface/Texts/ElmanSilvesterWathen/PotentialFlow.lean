/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Introduction
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Numlib.Analysis.Calculus.VectorField.ClosedOneForm
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Potential flow and Bernoulli's formula

On a simply connected open region the closed velocity one-form of an
irrotational field has a primitive, and its signed line integral is path
independent. The potential gradient is the negative velocity. On a convex
region, segments from the reference point give the same potential.
For smooth potential flow, the pressure formula follows from the irrotational
Euler equation, mixed time–space derivative symmetry, and a time gauge.
-/

namespace ElmanSilvesterWathen

section VelocityPotential

open Set Metric MeasureTheory EuclideanSpace Matrix
open scoped Gradient InnerProductSpace unitInterval

private theorem jacobian_isSymm_of_curl_eq_zero {u : FlowSpace 3 → FlowSpace 3} {x : FlowSpace 3}
    (h : curl u x = 0) : (jacobian u x).IsSymm := by
  have h₀ : jacobian u x 2 1 = jacobian u x 1 2 := sub_eq_zero.mp (by
    simpa [curl_apply] using congrArg (fun v : FlowSpace 3 => v 0) h)
  have h₁ : jacobian u x 0 2 = jacobian u x 2 0 := sub_eq_zero.mp (by
    simpa [curl_apply] using congrArg (fun v : FlowSpace 3 => v 1) h)
  have h₂ : jacobian u x 1 0 = jacobian u x 0 1 := sub_eq_zero.mp (by
    simpa [curl_apply] using congrArg (fun v : FlowSpace 3 => v 2) h)
  apply Matrix.IsSymm.ext_iff.mpr
  intro i j
  fin_cases i <;> fin_cases j
  all_goals first | rfl | exact h₀ | exact h₁ | exact h₂ |
    exact h₀.symm | exact h₁.symm | exact h₂.symm

private theorem velocityForm_closed {Ω : Set (FlowSpace 3)} (hΩ : IsOpen Ω)
    {u : FlowSpace 3 → FlowSpace 3} (hu : ContDiffOn ℝ 1 u Ω) (hcurl : Irrotational Ω u) :
    let ω := (innerSL ℝ (E := FlowSpace 3)) ∘ u
    DifferentiableOn ℝ ω Ω ∧
      ∀ x ∈ Ω, ∀ v w : FlowSpace 3, fderiv ℝ ω x v w = fderiv ℝ ω x w v := by
  intro ω
  have hω : DifferentiableOn ℝ ω Ω :=
    (innerSL ℝ (E := FlowSpace 3)).differentiable.comp_differentiableOn
      (hu.differentiableOn one_ne_zero)
  have hsym (x : FlowSpace 3) (hx : x ∈ Ω) (v w : FlowSpace 3) :
      fderiv ℝ ω x v w = fderiv ℝ ω x w v := by
    have hdu := hu.differentiableOn one_ne_zero x hx |>.differentiableAt (hΩ.mem_nhds hx)
    have hdd := ((innerSL ℝ (E := FlowSpace 3)).hasFDerivAt.comp x hdu.hasFDerivAt).fderiv
    change fderiv ℝ ((innerSL ℝ (E := FlowSpace 3)) ∘ u) x v w =
      fderiv ℝ ((innerSL ℝ (E := FlowSpace 3)) ∘ u) x w v
    rw [hdd]
    change ⟪fderiv ℝ u x v, w⟫_ℝ = ⟪fderiv ℝ u x w, v⟫_ℝ
    have hJ := jacobian_isSymm_of_curl_eq_zero (hcurl x hx)
    rw [real_inner_eq_sum, real_inner_eq_sum]
    simp only [fderiv_apply_eq_jacobian_mulVec]
    change (jacobian u x *ᵥ (fun i => v i)) ⬝ᵥ (fun i => w i) =
      (jacobian u x *ᵥ (fun i => w i)) ⬝ᵥ (fun i => v i)
    rw [dotProduct_comm ((jacobian u x) *ᵥ _) _, dotProduct_mulVec, ← mulVec_transpose, hJ.eq]
  exact ⟨hω, hsym⟩

/-- The signed line integral over segments on a convex open set is a
potential for a continuously differentiable irrotational velocity. -/
theorem velocity_eq_neg_gradient_flowPotential_convex {Ω : Set (FlowSpace 3)}
    (hΩ : IsOpen Ω) (hconv : Convex ℝ Ω) {u : FlowSpace 3 → FlowSpace 3}
    (hu : ContDiffOn ℝ 1 u Ω) (hcurl : Irrotational Ω u) {a : FlowSpace 3} (ha : a ∈ Ω) :
    ∀ x ∈ Ω, HasFDerivAt (fun y => flowPotential u (Path.segment a y)) (-innerSL ℝ (u x)) x ∧
      u x = -(∇ fun y => flowPotential u (Path.segment a y)) x := by
  let ω := (innerSL ℝ (E := FlowSpace 3)) ∘ u
  obtain ⟨hω, hsym⟩ := velocityForm_closed hΩ hu hcurl
  intro x hx
  have hωd (x : FlowSpace 3) (hx : x ∈ Ω) : HasFDerivWithinAt ω (fderiv ℝ ω x) Ω x :=
    ((hω x hx).differentiableAt (hΩ.mem_nhds hx)).hasFDerivAt.hasFDerivWithinAt
  have hS := hconv.hasFDerivWithinAt_curveIntegral_segment_of_hasFDerivWithinAt_symmetric
    hωd (fun x hx v _ w _ => hsym x hx v w) ha hx
  have h : HasFDerivAt (fun y => flowPotential u (Path.segment a y)) (-innerSL ℝ (u x)) x :=
    (hS.hasFDerivAt (hΩ.mem_nhds hx)).neg
  refine ⟨h, ?_⟩
  rw [gradient, h.fderiv, map_neg, neg_neg]
  exact ((InnerProductSpace.toDual ℝ (FlowSpace 3)).symm_apply_apply (u x)).symm

private theorem flowPotential_eq_sub_of_primitive_off_finset {Ω : Set (FlowSpace 3)}
    {u : FlowSpace 3 → FlowSpace 3} {φ : FlowSpace 3 → ℝ}
    (hφ : ∀ x ∈ Ω, HasFDerivAt φ (-innerSL ℝ (u x)) x)
    {a b : FlowSpace 3} (γ : Path a b)
    (hrange : MapsTo γ.extend (Icc 0 1) Ω) {T : Finset ℝ}
    (hγ : ∀ t ∈ Ioo (0 : ℝ) 1, t ∉ T → DifferentiableAt ℝ γ.extend t)
    (hint : CurveIntegrable (fun x => innerSL ℝ (u x)) γ) :
    flowPotential u γ = φ b - φ a := by
  simpa only [flowPotential, curveIntegral_fun_neg] using
    curveIntegral_eq_sub_of_hasFDerivAt_off_finset hφ γ hrange hγ hint.neg

/-- A primitive of the negative velocity one-form evaluates the signed line
integral on a differentiable path by its endpoint difference. -/
theorem flowPotential_eq_sub_of_primitive {Ω : Set (FlowSpace 3)}
    {u : FlowSpace 3 → FlowSpace 3} {φ : FlowSpace 3 → ℝ}
    (hφ : ∀ x ∈ Ω, HasFDerivAt φ (-innerSL ℝ (u x)) x)
    {a b : FlowSpace 3} (γ : Path a b)
    (hrange : MapsTo γ.extend (Icc 0 1) Ω)
    (hγ : ∀ t ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ γ.extend t)
    (hint : CurveIntegrable (fun x => innerSL ℝ (u x)) γ) :
    flowPotential u γ = φ b - φ a := by
  exact flowPotential_eq_sub_of_primitive_off_finset hφ γ hrange
    (T := ∅) (fun t ht _ => hγ t ht) hint

/-- For continuously differentiable irrotational velocity on a convex open
set the potential has the same value on any two differentiable, integrable paths
with the same endpoints in the set. -/
theorem flowPotential_path_independent_convex {Ω : Set (FlowSpace 3)} (hΩ : IsOpen Ω)
    (hconv : Convex ℝ Ω) {u : FlowSpace 3 → FlowSpace 3}
    (hu : ContDiffOn ℝ 1 u Ω) (hcurl : Irrotational Ω u) {a b : FlowSpace 3} (ha : a ∈ Ω)
    (γ η : Path a b) (hγ : MapsTo γ.extend (Icc 0 1) Ω)
    (hη : MapsTo η.extend (Icc 0 1) Ω)
    (hdγ : ∀ t ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ γ.extend t)
    (hdη : ∀ t ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ η.extend t)
    (hiγ : CurveIntegrable (fun x => innerSL ℝ (u x)) γ)
    (hiη : CurveIntegrable (fun x => innerSL ℝ (u x)) η) :
    flowPotential u γ = flowPotential u η := by
  have hφ x hx := (velocity_eq_neg_gradient_flowPotential_convex hΩ hconv hu hcurl ha x hx).1
  exact (flowPotential_eq_sub_of_primitive hφ γ hγ hdγ hiγ).trans
    (flowPotential_eq_sub_of_primitive hφ η hη hdη hiη).symm


private theorem exists_flowPotential_primitive {Ω : Set (FlowSpace 3)} (hΩ : IsOpen Ω)
    (hsc : IsSimplyConnected Ω) {u : FlowSpace 3 → FlowSpace 3}
    (hu : ContDiffOn ℝ 1 u Ω) (hcurl : Irrotational Ω u) :
    ∃ φ : FlowSpace 3 → ℝ, ∀ x ∈ Ω, HasFDerivAt φ (-innerSL ℝ (u x)) x := by
  obtain ⟨hω, hsym⟩ := velocityForm_closed hΩ hu hcurl
  obtain ⟨φ, hφ⟩ := hΩ.exists_forall_hasFDerivAt_of_isSimplyConnected hsc hω hsym
  exact ⟨-φ, fun x hx => (hφ x hx).neg⟩

/-- **Introduction, pp. 4–5** of [elman2014finite]. The signed velocity
integrals of an irrotational $C^1$ flow on a simply connected open region
agree for any two paths with the same endpoints and integrable line
integrands. Both paths may have finitely many corners. -/
theorem flowPotential_path_independent {Ω : Set (FlowSpace 3)} (hΩ : IsOpen Ω)
    (hsc : IsSimplyConnected Ω) {u : FlowSpace 3 → FlowSpace 3}
    (hu : ContDiffOn ℝ 1 u Ω) (hcurl : Irrotational Ω u)
    {a b : FlowSpace 3} (γ η : Path a b)
    (hγ : MapsTo γ.extend (Icc 0 1) Ω) (hη : MapsTo η.extend (Icc 0 1) Ω)
    {Tγ Tη : Finset ℝ}
    (hdγ : ∀ t ∈ Ioo (0 : ℝ) 1, t ∉ Tγ → DifferentiableAt ℝ γ.extend t)
    (hdη : ∀ t ∈ Ioo (0 : ℝ) 1, t ∉ Tη → DifferentiableAt ℝ η.extend t)
    (hiγ : CurveIntegrable (fun x => innerSL ℝ (u x)) γ)
    (hiη : CurveIntegrable (fun x => innerSL ℝ (u x)) η) :
    flowPotential u γ = flowPotential u η := by
  obtain ⟨φ, hφ⟩ := exists_flowPotential_primitive hΩ hsc hu hcurl
  exact (flowPotential_eq_sub_of_primitive_off_finset hφ γ hγ hdγ hiγ).trans
    (flowPotential_eq_sub_of_primitive_off_finset hφ η hη hdη hiη).symm

/-- **Introduction, pp. 4–5** of [elman2014finite]. The potential vanishing
at the reference point equals the signed line integral along each admissible
path from that point, and there is an admissible path to each point of the
domain. The gradient of the potential is the negative velocity. -/
theorem velocity_eq_neg_gradient_flowPotential {Ω : Set (FlowSpace 3)} (hΩ : IsOpen Ω)
    (hsc : IsSimplyConnected Ω) {u : FlowSpace 3 → FlowSpace 3}
    (hu : ContDiffOn ℝ 1 u Ω) (hcurl : Irrotational Ω u) {a : FlowSpace 3} (ha : a ∈ Ω) :
    ∃ φ : FlowSpace 3 → ℝ, φ a = 0 ∧
      (∀ x ∈ Ω, HasFDerivAt φ (-innerSL ℝ (u x)) x ∧ u x = -(∇ φ) x) ∧
      (∀ b ∈ Ω, ∃ (γ : Path a b) (T : Finset ℝ), MapsTo γ.extend (Icc 0 1) Ω ∧
        (∀ t ∈ Ioo (0 : ℝ) 1, t ∉ T → DifferentiableAt ℝ γ.extend t) ∧
        CurveIntegrable (fun x => innerSL ℝ (u x)) γ) ∧
      ∀ {b : FlowSpace 3} (γ : Path a b), MapsTo γ.extend (Icc 0 1) Ω →
        ∀ {T : Finset ℝ}, (∀ t ∈ Ioo (0 : ℝ) 1, t ∉ T →
          DifferentiableAt ℝ γ.extend t) →
          CurveIntegrable (fun x => innerSL ℝ (u x)) γ → φ b = flowPotential u γ := by
  obtain ⟨g, hg⟩ := exists_flowPotential_primitive hΩ hsc hu hcurl
  let φ (x : FlowSpace 3) := g x - g a
  have hφ : ∀ x ∈ Ω, HasFDerivAt φ (-innerSL ℝ (u x)) x :=
    fun x hx => (hg x hx).sub_const (g a)
  have hzero : φ a = 0 := sub_self _
  refine ⟨φ, hzero, fun x hx => ⟨hφ x hx, ?_⟩, ?_, fun γ hrange _ hd hi => ?_⟩
  · rw [gradient, (hφ x hx).fderiv, map_neg, neg_neg]
    exact ((InnerProductSpace.toDual ℝ (FlowSpace 3)).symm_apply_apply (u x)).symm
  · intro b hb
    exact hΩ.exists_curveIntegrable_path_off_finset hsc.isPathConnected
      ((innerSL ℝ (E := FlowSpace 3)).continuous.comp_continuousOn hu.continuousOn) ha hb
  · symm
    simpa only [hzero, sub_zero] using
      flowPotential_eq_sub_of_primitive_off_finset hφ γ hrange hd hi

end VelocityPotential

section Bernoulli

open Set Filter TopologicalSpace EuclideanSpace
open scoped Gradient Topology

/-- For a jointly twice continuously differentiable potential, differentiating
its negative spatial gradient in time gives the negative gradient of its
time derivative. The identity holds on the open spacetime region where the
velocity is represented by this potential. -/
theorem potential_timeDerivative_gradient {n : ℕ} {I : Set ℝ} {Ω : Set (FlowSpace n)}
    (hI : IsOpen I) (hΩ : IsOpen Ω) {φ : ℝ × FlowSpace n → ℝ}
    {u : ℝ × FlowSpace n → FlowSpace n} (hφ : ContDiffOn ℝ 2 φ (I ×ˢ Ω))
    (hu : ∀ t ∈ I, ∀ x ∈ Ω, DifferentiableAt ℝ u (t, x))
    (hpot : ∀ t ∈ I, ∀ x ∈ Ω, u (t, x) = -(∇ fun y => φ (t, y)) x) :
    ∀ t ∈ I, DifferentiableOn ℝ (fun x => deriv (fun s => φ (s, x)) t) Ω ∧
      ∀ x ∈ Ω, deriv (fun s => u (s, x)) t =
        -(∇ fun y => deriv (fun s => φ (s, y)) t) x := by
  let E := FlowSpace n
  let T := ℝ × E
  let eT : T := (1, 0)
  let e (i : Fin n) : T := (0, EuclideanSpace.single i 1)
  have hopen : IsOpen (I ×ˢ Ω) := hI.prod hΩ
  have hF (t : ℝ) (ht : t ∈ I) (x : E) (hx : x ∈ Ω) : ContDiffAt ℝ 2 φ (t, x) :=
    hφ.contDiffAt (hopen.mem_nhds ⟨ht, hx⟩)
  have htIn (t : ℝ) (x : E) : HasDerivAt (fun s : ℝ => (s, x)) eT t := by
    exact (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
  have hxIn (t : ℝ) (x : E) :
      HasFDerivAt (fun y : E => (t, y)) (ContinuousLinearMap.inr ℝ ℝ E) x :=
    (hasFDerivAt_const t x).prodMk (hasFDerivAt_id x)
  have hdt (t : ℝ) (ht : t ∈ I) (x : E) (hx : x ∈ Ω) :
      deriv (fun s => φ (s, x)) t = fderiv ℝ φ (t, x) eT :=
    (((hF t ht x hx).differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt t (htIn t x)).deriv
  have hdx (t : ℝ) (ht : t ∈ I) (x : E) (hx : x ∈ Ω) (i : Fin n) :
      (∇ fun y => φ (t, y)) x i = fderiv ℝ φ (t, x) (e i) := by
    have h : HasFDerivAt (fun y => φ (t, y))
        ((fderiv ℝ φ (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ E)) x :=
      ((hF t ht x hx).differentiableAt (by decide)).hasFDerivAt.comp x (hxIn t x)
    rw [gradient_apply, h.fderiv]
    rfl
  intro t ht
  let A := fun y => deriv (fun s => φ (s, y)) t
  have hA (x : E) (hx : x ∈ Ω) :
      HasFDerivAt A
        (((ContinuousLinearMap.apply ℝ ℝ eT).comp (fderiv ℝ (fderiv ℝ φ) (t, x))).comp
          (ContinuousLinearMap.inr ℝ ℝ E)) x := by
    have hD := ((hF t ht x hx).fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero
    have he := (ContinuousLinearMap.apply ℝ ℝ eT).hasFDerivAt.comp (t, x) hD.hasFDerivAt
    have h := he.comp x (hxIn t x)
    have hmem : ∀ᶠ y in nhds x, y ∈ Ω := hΩ.mem_nhds hx
    apply h.congr_of_eventuallyEq
    exact hmem.mono fun y hy => hdt t ht y hy
  refine ⟨fun x hx => (hA x hx).differentiableAt.differentiableWithinAt, ?_⟩
  intro x hx
  ext i
  let DD := fderiv ℝ (fderiv ℝ φ) (t, x)
  have hD := ((hF t ht x hx).fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero
  have heval := (ContinuousLinearMap.apply ℝ ℝ (e i)).hasFDerivAt.comp (t, x) hD.hasFDerivAt
  have htemp : HasDerivAt (fun s => u (s, x) i) (-(DD eT (e i))) t := by
    have hh := (heval.comp_hasDerivAt t (htIn t x)).neg
    have hmem : ∀ᶠ s in nhds t, s ∈ I := hI.mem_nhds ht
    apply hh.congr_of_eventuallyEq
    filter_upwards [hmem] with s hs
    have hp := congrArg (fun v : E => v i) (hpot s hs x hx)
    change u (s, x) i = -fderiv ℝ φ (s, x) (e i)
    simpa only [PiLp.neg_apply, hdx s hs x hx i] using hp
  have huv : HasDerivAt (fun s => u (s, x)) (fderiv ℝ u (t, x) eT) t :=
    (hu t ht x hx).hasFDerivAt.comp_hasDerivAt t (htIn t x)
  have hucomp := ((EuclideanSpace.proj i).hasFDerivAt.comp_hasDerivAt t huv)
  have hfirst : (deriv (fun s => u (s, x)) t) i = -(DD eT (e i)) := by
    rw [huv.deriv]
    exact hucomp.unique htemp
  change (deriv (fun s => u (s, x)) t) i = -((∇ A) x i)
  rw [hfirst, gradient_apply, (hA x hx).fderiv]
  have hsym := (hF t ht x hx).isSymmSndFDerivAt (by simp) eT (e i)
  exact congrArg Neg.neg hsym


open Set EuclideanSpace VectorField
open scoped Gradient InnerProductSpace

private theorem bernoulli_gradient_terms {E : Type*} [AddCommGroup E]
    {a b c d : E} (h : a + b = -c - d) : a + b + c + d = 0 := by
  rw [h]
  abel

/-- **Bernoulli's equation** for the potential convention of
[elman2014finite]. With the time derivative of velocity identified as the
negative gradient of the time derivative of the potential, the total-pressure
expression is spatially constant. -/
theorem bernoulli_spatial_constant {I : Set ℝ} {Ω : Set (FlowSpace 3)} (hΩ : IsOpen Ω)
    (hconn : IsPreconnected Ω) {ρ : ℝ} (hρ : ρ ≠ 0)
    {u f : ℝ × FlowSpace 3 → FlowSpace 3} {p Ξ φ : ℝ × FlowSpace 3 → ℝ}
    (hEuler : EulerEquations I Ω ρ u p f)
    (hu : ∀ t ∈ I, ∀ x ∈ Ω, DifferentiableAt ℝ u (t, x))
    (hω : ∀ t ∈ I, Irrotational Ω (fun x => u (t, x)))
    (hp : ∀ t ∈ I, DifferentiableOn ℝ (fun x => p (t, x)) Ω)
    (hΞ : ∀ t ∈ I, DifferentiableOn ℝ (fun x => Ξ (t, x)) Ω)
    (hf : ∀ t ∈ I, ∀ x ∈ Ω, f (t, x) = -(∇ fun y => Ξ (t, y)) x)
    (hφt : ∀ t ∈ I, DifferentiableOn ℝ (fun x => deriv (fun s => φ (s, x)) t) Ω)
    (hcomm : ∀ t ∈ I, ∀ x ∈ Ω, deriv (fun s => u (s, x)) t =
      -(∇ fun y => deriv (fun s => φ (s, y)) t) x) :
    ∀ t ∈ I, ∃ c : ℝ, ∀ x ∈ Ω,
      totalPressure ρ (u (t, x)) (p (t, x)) (Ξ (t, x)) / ρ -
        deriv (fun s => φ (s, x)) t = c := by
  intro t ht
  let U := fun x => u (t, x)
  let A := fun x => deriv (fun s => φ (s, x)) t
  let K := fun x => ⟪U x, U x⟫_ℝ
  let P := fun x => p (t, x)
  let Ξₜ := fun x => Ξ (t, x)
  let G := -A + (1 / 2 : ℝ) • K + (1 / ρ) • P + Ξₜ
  have hU (x : FlowSpace 3) (hx : x ∈ Ω) : DifferentiableAt ℝ U x := by
    have hι : DifferentiableAt ℝ (fun y : FlowSpace 3 => (t, y)) x :=
      ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id x)).differentiableAt
    exact (hu t ht x hx).comp x hι
  have hAt (x : FlowSpace 3) (hx : x ∈ Ω) : DifferentiableAt ℝ A x :=
    (hφt t ht).differentiableAt (hΩ.mem_nhds hx)
  have hKt (x : FlowSpace 3) (hx : x ∈ Ω) : DifferentiableAt ℝ K x :=
    (hU x hx).inner ℝ (hU x hx)
  have hPt (x : FlowSpace 3) (hx : x ∈ Ω) : DifferentiableAt ℝ P x :=
    (hp t ht).differentiableAt (hΩ.mem_nhds hx)
  have hΞt (x : FlowSpace 3) (hx : x ∈ Ω) : DifferentiableAt ℝ Ξₜ x :=
    (hΞ t ht).differentiableAt (hΩ.mem_nhds hx)
  have hG (x : FlowSpace 3) (hx : x ∈ Ω) : DifferentiableAt ℝ G x :=
    ((((hAt x hx).neg.add ((hKt x hx).const_smul _)).add
      ((hPt x hx).const_smul _)).add (hΞt x hx))
  have hGzero : EqOn (fderiv ℝ G) 0 Ω := by
    intro x hx
    have hadv := transportDeriv_self_eq_gradient_sub_cross_curl (hU x hx)
    rw [show curl U x = 0 from hω t ht x hx] at hadv
    have hadv' : transportDeriv U U x = (1 / 2 : ℝ) • (∇ K) x := by
      have hcross : crossProduct (fun i => U x i) (0 : Fin 3 → ℝ) = 0 := by
        ext i
        fin_cases i <;> simp [cross_apply]
      simpa only [K, PiLp.zero_apply, ← Pi.zero_def, hcross, WithLp.toLp_zero, sub_zero] using hadv
    have hM := (hEuler t ht x hx).1
    rw [convectiveDerivative, materialDeriv_eq (hu t ht x hx), hcomm t ht x hx,
      hadv', hf t ht x hx] at hM
    have hM' : -(∇ A) x + (1 / 2 : ℝ) • (∇ K) x =
        -((1 / ρ) • (∇ P) x) - (∇ Ξₜ) x := by
      rw [← neg_smul, sub_eq_add_neg]
      exact hM
    have hzero : (∇ G) x = 0 := by
      have hF : fderiv ℝ G x =
          -fderiv ℝ A x + (1 / 2 : ℝ) • fderiv ℝ K x +
            (1 / ρ) • fderiv ℝ P x + fderiv ℝ Ξₜ x := by
        dsimp only [G]
        rw [fderiv_add, fderiv_add, fderiv_add, fderiv_neg,
          fderiv_const_smul (hKt x hx), fderiv_const_smul (hPt x hx)]
        · exact (hAt x hx).neg
        · exact (hKt x hx).const_smul _
        · exact (hAt x hx).neg.add ((hKt x hx).const_smul _)
        · exact (hPt x hx).const_smul _
        · exact ((hAt x hx).neg.add ((hKt x hx).const_smul _)).add ((hPt x hx).const_smul _)
        · exact hΞt x hx
      simp only [gradient, hF, map_add, map_neg, map_smul]
      exact bernoulli_gradient_terms hM'
    exact (InnerProductSpace.toDual ℝ (FlowSpace 3)).symm.injective
      (hzero.trans (map_zero _).symm)
  obtain ⟨c, hc⟩ := hΩ.exists_is_const_of_fderiv_eq_zero hconn
    (fun x hx => (hG x hx).differentiableWithinAt) hGzero
  refine ⟨c, fun x hx => ?_⟩
  have he : totalPressure ρ (u (t, x)) (p (t, x)) (Ξ (t, x)) / ρ -
      deriv (fun s => φ (s, x)) t = G x := by
    dsimp only [G, A, K, P, U, Ξₜ, totalPressure]
    simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
    ring
  exact he.trans (hc x hx)

open MeasureTheory in
/-- Adding a time primitive of the spatial Bernoulli constant preserves the
spatial gradient, and the corrected potential has time derivative equal
to the total pressure divided by the density. -/
theorem bernoulli_timeGauge {I : Set ℝ} {Ω : Set (FlowSpace 3)} (t₀ : ℝ)
    (ρ : ℝ) (pT φ : ℝ × FlowSpace 3 → ℝ) (c : ℝ → ℝ) (hc : Continuous c)
    (hφ : ∀ t ∈ I, ∀ x ∈ Ω, DifferentiableAt ℝ (fun s => φ (s, x)) t)
    (hconst : ∀ t ∈ I, ∀ x ∈ Ω,
      pT (t, x) / ρ - deriv (fun s => φ (s, x)) t = c t) :
    let Φ := fun t : ℝ × FlowSpace 3 => φ t + ∫ s in t₀..t.1, c s
    (∀ t ∈ I, ∀ x ∈ Ω, HasDerivAt (fun s => Φ (s, x)) (pT (t, x) / ρ) t) ∧
      ∀ t, (∇ fun x => Φ (t, x)) = ∇ fun x => φ (t, x) := by
  intro Φ
  constructor
  · intro t ht x hx
    have hi := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable t₀ t)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
    have hd := (hφ t ht x hx).hasDerivAt.add hi
    have hvel : deriv (fun s => φ (s, x)) t + c t = pT (t, x) / ρ := by
      linarith only [hconst t ht x hx]
    rwa [← hvel]
  · intro t
    funext x
    change ∇ (fun y => φ (t, y) + ∫ s in t₀..t, c s) x = ∇ (fun y => φ (t, y)) x
    rw [gradient, gradient, fderiv_add_const]

/-- **Bernoulli's pressure formula** of [elman2014finite] for an irrotational
Euler flow represented by a smooth velocity potential. The reference-point
Bernoulli expression supplies the continuous time gauge. -/
theorem bernoulli {I : Set ℝ} {Ω : Set (FlowSpace 3)} (hI : IsOpen I) (hΩ : IsOpen Ω)
    (hconn : IsPreconnected Ω) {x₀ : FlowSpace 3} (hx₀ : x₀ ∈ Ω) (t₀ : ℝ)
    {ρ : ℝ} (hρ : ρ ≠ 0)
    {u f : ℝ × FlowSpace 3 → FlowSpace 3} {p Ξ φ : ℝ × FlowSpace 3 → ℝ}
    (hEuler : EulerEquations I Ω ρ u p f)
    (hu : ∀ t ∈ I, ∀ x ∈ Ω, DifferentiableAt ℝ u (t, x))
    (hω : ∀ t ∈ I, Irrotational Ω (fun x => u (t, x)))
    (hp : ∀ t ∈ I, DifferentiableOn ℝ (fun x => p (t, x)) Ω)
    (hΞ : ∀ t ∈ I, DifferentiableOn ℝ (fun x => Ξ (t, x)) Ω)
    (hf : ∀ t ∈ I, ∀ x ∈ Ω, f (t, x) = -(∇ fun y => Ξ (t, y)) x)
    (hφ : ContDiffOn ℝ 2 φ (I ×ˢ Ω))
    (hpot : ∀ t ∈ I, ∀ x ∈ Ω, u (t, x) = -(∇ fun y => φ (t, y)) x)
    (hc : Continuous (fun t =>
      totalPressure ρ (u (t, x₀)) (p (t, x₀)) (Ξ (t, x₀)) / ρ -
        deriv (fun s => φ (s, x₀)) t)) :
    ∃ Φ : ℝ × FlowSpace 3 → ℝ,
      (∀ t ∈ I, ∀ x ∈ Ω, HasDerivAt (fun s => Φ (s, x))
        (totalPressure ρ (u (t, x)) (p (t, x)) (Ξ (t, x)) / ρ) t) ∧
      ∀ t ∈ I, ∀ x ∈ Ω, u (t, x) = -(∇ fun y => Φ (t, y)) x := by
  let pT : ℝ × FlowSpace 3 → ℝ := fun a => totalPressure ρ (u a) (p a) (Ξ a)
  let c := fun t => pT (t, x₀) / ρ - deriv (fun s => φ (s, x₀)) t
  have hmixed := potential_timeDerivative_gradient hI hΩ hφ hu hpot
  have hs := bernoulli_spatial_constant hΩ hconn hρ hEuler hu hω hp hΞ hf
    (fun t ht => (hmixed t ht).1) (fun t ht => (hmixed t ht).2)
  have hconst (t : ℝ) (ht : t ∈ I) (x : FlowSpace 3) (hx : x ∈ Ω) :
      pT (t, x) / ρ - deriv (fun s => φ (s, x)) t = c t := by
    obtain ⟨d, hd⟩ := hs t ht
    exact (hd x hx).trans (hd x₀ hx₀).symm
  have hφt (t : ℝ) (ht : t ∈ I) (x : FlowSpace 3) (hx : x ∈ Ω) :
      DifferentiableAt ℝ (fun s => φ (s, x)) t := by
    have hmem : (t, x) ∈ I ×ˢ Ω := ⟨ht, hx⟩
    have hφd : DifferentiableAt ℝ φ (t, x) :=
      (hφ.contDiffAt ((hI.prod hΩ).mem_nhds hmem)).differentiableAt (by decide)
    exact (hφd.hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))).differentiableAt
  let Φ : ℝ × FlowSpace 3 → ℝ := fun a => φ a + ∫ s in t₀..a.1, c s
  obtain ⟨hed, hgrad⟩ := bernoulli_timeGauge t₀ ρ pT φ c hc hφt hconst
  refine ⟨Φ, hed, fun t ht x hx => ?_⟩
  have hG : (∇ fun y => Φ (t, y)) x = (∇ fun y => φ (t, y)) x := congrFun (hgrad t) x
  rw [hG]
  exact hpot t ht x hx

end Bernoulli

end ElmanSilvesterWathen
