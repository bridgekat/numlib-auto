/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.EMetricSpace.Lipschitz
import Numlib.Analysis.Calculus.FDeriv.LimitingJacobian.Clarke

/-!
# Smoothing families and Jacobian consistency

The smoothing family is jointly continuous and agrees with the original
map at parameter zero. Its nonzero parameter slices are continuously
differentiable. The model conditions control the linearization of the
original map using the derivatives of those slices.
-/

open Filter Set
open scoped Asymptotics Topology

section Smoothing

variable {P E F : Type*} [NormedAddCommGroup P] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {S : P → E → F} {G : E → F} {P₀ : Set P} {D : Set E} {a : E}

/-- A smoothing family has the original map at zero, jointly continuous
values on parameters and points, and smooth slices at nonzero parameters. -/
structure IsSmoothingOn (S : P → E → F) (G : E → F) (P₀ : Set P) (D : Set E) : Prop where
  zero_mem : (0 : P) ∈ P₀
  exists_nonzero_sequence : ∃ p : ℕ → P,
    (∀ k, p k ∈ P₀ ∧ p k ≠ 0) ∧ Tendsto p atTop (𝓝 0)
  contDiffOn : ∀ ⦃p⦄, p ∈ P₀ → p ≠ 0 → ContDiffOn ℝ 1 (S p) D
  jointContinuousOn : ContinuousOn (fun q : P × E ↦ S q.1 q.2) (P₀ ×ˢ D)
  zero_eqOn : EqOn (S 0) G D

/-- The smoothing values converge to the original value when parameters and points
approach a parameter-zero point through the family domain. -/
theorem IsSmoothingOn.tendsto_value (hS : IsSmoothingOn S G P₀ D) (ha : a ∈ D)
    {ι : Type*} {l : Filter ι} {p : ι → P} {x : ι → E}
    (hp : Tendsto p l (𝓝 0)) (hx : Tendsto x l (𝓝 a))
    (hpm : ∀ᶠ k in l, p k ∈ P₀) (hxm : ∀ᶠ k in l, x k ∈ D) :
    Tendsto (fun k ↦ S (p k) (x k)) l (𝓝 (G a)) := by
  have hpre : Tendsto (fun k ↦ (p k, x k)) l (𝓝[P₀ ×ˢ D] (0, a)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hp.prodMk_nhds hx, hpm.and hxm⟩
  have hval : Tendsto (fun q : P × E ↦ S q.1 q.2) (𝓝[P₀ ×ˢ D] (0, a)) (𝓝 (S 0 a)) :=
    hS.jointContinuousOn (0, a) ⟨hS.zero_mem, ha⟩
  rw [hS.zero_eqOn ha] at hval
  exact hval.comp hpre

/-- The Jacobians of the smoothing give a superlinear model with a first-order
error in the parameter. -/
def HasSuperlinearSmoothingModelAt
    (S : P → E → F) (G : E → F) (P₀ : Set P) (D : Set E) (a : E) : Prop :=
  ∃ δ₁ δ₂ : ℝ → ℝ, (∀ t, 0 ≤ δ₁ t) ∧ (∀ t, 0 ≤ δ₂ t) ∧
    Tendsto δ₁ (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
    δ₂ =O[𝓝[>] (0 : ℝ)] (fun t : ℝ ↦ t) ∧
    ∃ N ∈ 𝓝 a, N ⊆ D ∧ ∀ x ∈ N, ∀ p ∈ P₀, p ≠ 0 →
      ‖G x + fderiv ℝ (S p) x (a - x) - G a‖ ≤
        ‖x - a‖ * δ₁ ‖x - a‖ + δ₂ ‖p‖

/-- A quadratic model uses a squared point-error term and a first-order parameter error. -/
def HasQuadraticSmoothingModelAt
    (S : P → E → F) (G : E → F) (P₀ : Set P) (D : Set E) (a : E) : Prop :=
  ∃ C > (0 : ℝ), ∃ δ₂ : ℝ → ℝ, (∀ t, 0 ≤ δ₂ t) ∧
    δ₂ =O[𝓝[>] (0 : ℝ)] (fun t : ℝ ↦ t) ∧
    ∃ N ∈ 𝓝 a, N ⊆ D ∧ ∀ x ∈ N, ∀ p ∈ P₀, p ≠ 0 →
      ‖G x + fderiv ℝ (S p) x (a - x) - G a‖ ≤ C * ‖x - a‖ ^ 2 + δ₂ ‖p‖

/-- A quadratic smoothing model is superlinear. -/
theorem HasQuadraticSmoothingModelAt.hasSuperlinearSmoothingModelAt
    (h : HasQuadraticSmoothingModelAt S G P₀ D a) :
    HasSuperlinearSmoothingModelAt S G P₀ D a := by
  obtain ⟨C, hC, δ₂, hd₂, hO, N, hN, hND, hbound⟩ := h
  have hlim : Tendsto (fun t : ℝ ↦ C * |t|) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h : Continuous (fun t : ℝ ↦ C * |t|) := continuous_const.mul continuous_abs
    have ht : Tendsto (fun t : ℝ ↦ C * |t|) (𝓝[>] (0 : ℝ)) (𝓝 (C * |(0 : ℝ)|)) :=
      h.continuousWithinAt
    simpa only [abs_zero, mul_zero] using ht
  refine ⟨fun t ↦ C * |t|, δ₂, fun t ↦ mul_nonneg hC.le (abs_nonneg t), hd₂,
    hlim, hO, N, hN, hND, fun x hx p hp hne ↦ ?_⟩
  dsimp only
  rw [abs_of_nonneg (norm_nonneg (x - a)),
    show ‖x - a‖ * (C * ‖x - a‖) = C * ‖x - a‖ ^ 2 by ring]
  exact hbound x hx p hp hne

/-- Along every nonzero parameter sequence approaching zero and every point sequence
approaching the base point, a Jacobian subsequence converges and each such limit
belongs to the given generalized Jacobian set. -/
def HasSmoothingJacobianLimitsIn
    (S : P → E → F) (P₀ : Set P) (D : Set E) (a : E) (J : Set (E →L[ℝ] F)) : Prop :=
  ∀ (p : ℕ → P) (x : ℕ → E), (∀ k, p k ∈ P₀ ∧ p k ≠ 0 ∧ x k ∈ D) →
    Tendsto p atTop (𝓝 0) → Tendsto x atTop (𝓝 a) →
      (∃ A : E →L[ℝ] F, ∃ φ : ℕ → ℕ, StrictMono φ ∧
        Tendsto (fun k ↦ fderiv ℝ (S (p (φ k))) (x (φ k))) atTop (𝓝 A)) ∧
      ∀ (A : E →L[ℝ] F) (φ : ℕ → ℕ), StrictMono φ →
        Tendsto (fun k ↦ fderiv ℝ (S (p (φ k))) (x (φ k))) atTop (𝓝 A) → A ∈ J

end Smoothing

section Componentwise

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]
local notation "V" => EuclideanSpace ℝ ι

/-- The componentwise Clarke generalized Jacobian allows the rows to be
selected independently from the Clarke Jacobians of the components. -/
def componentwiseClarkeJacobianWithin (G : E → V) (D : Set E) (a : E) : Set (E →L[ℝ] V) :=
  {A | ∀ i, (EuclideanSpace.proj i).comp A ∈ clarkeJacobianWithin (fun x ↦ G x i) D a}

/-- A limiting Jacobian determines a limiting Jacobian for each component. -/
theorem limitingJacobianWithin_subset_componentwiseClarkeJacobianWithin
    {G : E → V} {D : Set E} {a : E} :
    limitingJacobianWithin G D a ⊆ componentwiseClarkeJacobianWithin G D a := by
  intro A hA i
  obtain ⟨x, hx, hlim, hderiv⟩ := hA
  apply limitingJacobianWithin_subset_clarkeJacobianWithin
  have hF (k : ℕ) : HasFDerivAt (fun t ↦ G t i)
      ((EuclideanSpace.proj i).comp (fderiv ℝ G (x k))) (x k) := by
    change HasFDerivAt ((EuclideanSpace.proj i : V →L[ℝ] ℝ) ∘ G) _ _
    exact (EuclideanSpace.proj i : V →L[ℝ] ℝ).hasFDerivAt.comp (x k) (hx k).2.hasFDerivAt
  refine ⟨x, fun k ↦ ⟨(hx k).1, (hF k).differentiableAt⟩, hlim, ?_⟩
  have hc : Continuous (fun M : E →L[ℝ] V ↦ (EuclideanSpace.proj i).comp M) :=
    continuous_id.const_clm_comp _
  simp_rw [(fun k ↦ (hF k).fderiv : ∀ k, _)]
  exact hc.continuousAt.tendsto.comp hderiv

/-- The Clarke generalized Jacobian is contained in its componentwise version. -/
theorem clarkeJacobianWithin_subset_componentwiseClarkeJacobianWithin
    {G : E → V} {D : Set E} {a : E} :
    clarkeJacobianWithin G D a ⊆ componentwiseClarkeJacobianWithin G D a := by
  apply convexHull_min limitingJacobianWithin_subset_componentwiseClarkeJacobianWithin
  intro A hA B hB r s hr hs hrs i
  have h := convex_clarkeJacobianWithin (hA i) (hB i) hr hs hrs
  simpa only [ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_smul] using h

end Componentwise
