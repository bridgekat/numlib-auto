/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Numlib.Analysis.Calculus.FDeriv.Smoothing.Basic

/-!
# Stationarity of limits of smooth merit problems

Joint continuity gives convergence of the residuals. Convergence of a
subsequence of Jacobians then passes the vanishing smooth derivatives
to a generalized Jacobian of the original residual.
-/

open Filter Set
open scoped InnerProductSpace Topology

variable {P E F : Type*} [NormedAddCommGroup P] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
variable {S : P → E → F} {G : E → F} {P₀ : Set P} {D : Set E} {a : E}

/-- The least-squares merit function of a residual. -/
noncomputable def squaredResidualMerit (G : E → F) (x : E) : ℝ :=
  (1 / 2 : ℝ) * ‖G x‖ ^ 2

/-- The merit differential associated with a residual value and a residual Jacobian. -/
noncomputable def squaredResidualMeritDifferential (A : E →L[ℝ] F) (v : F) : E →L[ℝ] ℝ :=
  (innerSL ℝ v).comp A

/-- The merit differential is continuous in the two inputs jointly. -/
theorem continuous_squaredResidualMeritDifferential :
    Continuous (fun p : (E →L[ℝ] F) × F ↦ squaredResidualMeritDifferential p.1 p.2) :=
  ((innerSL ℝ).continuous.comp continuous_snd).clm_comp continuous_fst

/-- The derivative of the least-squares merit at a differentiable residual is
the product of its Jacobian with the real inner product against the residual. -/
theorem HasFDerivAt.squaredResidualMerit {A : E →L[ℝ] F} (h : HasFDerivAt G A a) :
    HasFDerivAt (squaredResidualMerit G) (squaredResidualMeritDifferential A (G a)) a := by
  change HasFDerivAt (fun x ↦ (1 / 2 : ℝ) * ‖G x‖ ^ 2)
    (squaredResidualMeritDifferential A (G a)) a
  convert h.norm_sq.const_mul (1 / 2 : ℝ) using 1
  ext d
  simp [squaredResidualMeritDifferential, two_smul, smul_eq_mul]
  ring

/-- Each limiting residual Jacobian supplies a limiting merit differential. -/
theorem squaredResidualMeritDifferential_mem_limitingJacobianWithin
    (hG : ContinuousAt G a) {A : E →L[ℝ] F} (hA : A ∈ limitingJacobianWithin G D a) :
    squaredResidualMeritDifferential A (G a) ∈
      limitingJacobianWithin (squaredResidualMerit G) D a := by
  obtain ⟨x, hx, hlim, hderiv⟩ := hA
  have hF (k : ℕ) : HasFDerivAt (squaredResidualMerit G)
      (squaredResidualMeritDifferential (fderiv ℝ G (x k)) (G (x k))) (x k) :=
    (hx k).2.hasFDerivAt.squaredResidualMerit
  refine ⟨x, fun k ↦ ⟨(hx k).1, (hF k).differentiableAt⟩, hlim, ?_⟩
  simp_rw [(fun k ↦ (hF k).fderiv : ∀ k, _)]
  have h := (continuous_squaredResidualMeritDifferential (E := E) (F := F)).continuousAt
    (x := (A, G a)) |>.tendsto.comp
      (f := fun k ↦ (fderiv ℝ G (x k), G (x k))) (hderiv.prodMk_nhds (hG.tendsto.comp hlim))
  simpa only [Function.comp_def] using h

/-- Applying a Clarke Jacobian to the merit differential gives a Clarke merit derivative. -/
theorem squaredResidualMeritDifferential_mem_clarkeJacobianWithin
    (hG : ContinuousAt G a) {A : E →L[ℝ] F} (hA : A ∈ clarkeJacobianWithin G D a) :
    squaredResidualMeritDifferential A (G a) ∈
      clarkeJacobianWithin (squaredResidualMerit G) D a := by
  let L : (E →L[ℝ] F) →ₗ[ℝ] (E →L[ℝ] ℝ) :=
    { toFun M := squaredResidualMeritDifferential M (G a)
      map_add' B C := (innerSL ℝ (G a)).comp_add B C
      map_smul' t B := (innerSL ℝ (G a)).comp_smul t B }
  have hsub : limitingJacobianWithin G D a ⊆
      L ⁻¹' clarkeJacobianWithin (squaredResidualMerit G) D a := fun _ h ↦
    limitingJacobianWithin_subset_clarkeJacobianWithin
      (squaredResidualMeritDifferential_mem_limitingJacobianWithin hG h)
  exact convexHull_min hsub (convex_clarkeJacobianWithin.linear_preimage L) hA

/-- Vanishing smooth merit derivatives at convergent points give a zero merit
differential from the specified generalized Jacobian set. -/
theorem IsSmoothingOn.exists_squaredResidualMeritDifferential_eq_zero
    (hS : IsSmoothingOn S G P₀ D) (hD : IsOpen D) (ha : a ∈ D)
    {J : Set (E →L[ℝ] F)} (hJ : HasSmoothingJacobianLimitsIn S P₀ D a J)
    {p : ℕ → P} {x : ℕ → E} (hpx : ∀ k, p k ∈ P₀ ∧ p k ≠ 0 ∧ x k ∈ D)
    (hp : Tendsto p atTop (𝓝 0)) (hx : Tendsto x atTop (𝓝 a))
    (hmerit : Tendsto (fun k ↦ fderiv ℝ (squaredResidualMerit (S (p k))) (x k))
      atTop (𝓝 0)) :
    ∃ A ∈ J, squaredResidualMeritDifferential A (G a) = 0 := by
  obtain ⟨⟨A, φ, hφ, hA⟩, hall⟩ := hJ p x hpx hp hx
  have hvalues := hS.tendsto_value ha hp hx
    (Eventually.of_forall fun k ↦ (hpx k).1) (Eventually.of_forall fun k ↦ (hpx k).2.2)
  have he (k : ℕ) : fderiv ℝ (squaredResidualMerit (S (p k))) (x k) =
      squaredResidualMeritDifferential (fderiv ℝ (S (p k)) (x k)) (S (p k) (x k)) := by
    have h := (hS.contDiffOn (hpx k).1 (hpx k).2.1 (x k) (hpx k).2.2).contDiffAt
      (hD.mem_nhds (hpx k).2.2)
    exact h.differentiableAt_one.hasFDerivAt.squaredResidualMerit.fderiv
  have htarget := continuous_squaredResidualMeritDifferential.continuousAt.tendsto.comp
    (hA.prodMk_nhds (hvalues.comp hφ.tendsto_atTop))
  have hzero := hmerit.comp hφ.tendsto_atTop
  simp only [he] at hzero
  exact ⟨A, hall A φ hφ hA, tendsto_nhds_unique htarget hzero⟩
