/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.PDE.Elliptic.HarmonicDistribution
import NumlibSurface.ElmanSilvesterWathen.Chapter03.StokesStepWeakInterior

/-!
# Elman, Silvester and Wathen, Chapter 3: Classical interior representatives for the prescribed weak step flow

The harmonic distribution equations of Example 3.1.2 give local first-order Sobolev regularity and
smooth representatives for the full pressure and the curl of the actual weak velocity. Interior
Poisson regularity gives smooth velocity components, and the representatives satisfy the classical
Stokes equations throughout the open fluid. This material accompanies Chapter 3 of
[elman2014finite].

## Deviations from the source

* **Remark 3.10** of [elman2014finite]. These results concern open subdomains compactly contained in
  the fluid interior. Corner expansion and nonvanishing of its leading coefficient are separate.
-/

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 Elliptic MeasureTheory Set SobolevMultiIndex
open scoped ContDiff Distributions Laplacian

noncomputable section

local notation "V" => FlowSpace 2
local notation "Ω" => stokesStepOpenDomain
local notation "P" => StokesPressure Ω
local notation "U" => StokesVelocity Ω
local notation "basisE" => OrthonormalBasis.toBasis (EuclideanSpace.basisFun (Fin 2) ℝ)

private theorem harmonic_testEquation_of_stepDistribution (f : P)
    (h : stepInteriorLaplacian (stepInteriorL2Distribution f) = 0)
    (φ : 𝓓(Ω, ℝ)) : (∫ x in ((⊤ : TopologicalSpace.Opens V) : Set V),
      φ.negLaplacian x * f x) = 0 := by
  have hφ := stepInteriorLaplacianL2_apply f φ
  rw [h, zero_apply] at hφ
  rw [TopologicalSpace.Opens.coe_top, Measure.restrict_univ]
  have hs : (∫ x, φ.negLaplacian x * f x) =
      ∫ x in stepDomain, φ.negLaplacian x * f x := by
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rw [φ.negLaplacian.eq_zero_of_notMem hx, zero_mul]
  rw [hs]
  calc
    _ = ∫ x in stepDomain, -(Δ (φ : V → ℝ) x * f x) := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x ↦ by
        change φ.negLaplacian x * f x = -(Δ (φ : V → ℝ) x * f x)
        rw [testFunction_negLaplacian_eq_neg_laplacian, neg_mul]
    _ = 0 := by rw [integral_neg, ← hφ, neg_zero]

/-- A square-integrable scalar with zero distributional Laplacian on the
physical step has square-integrable weak first derivatives on every open
subdomain compactly contained in the fluid. -/
theorem stokesStep_memSobolevLoc_one_of_distributionalLaplacian_zero (f : P)
    (h : stepInteriorLaplacian (stepInteriorL2Distribution f) = 0) :
    MemSobolevMultiIndexLoc basisE (f : V → ℝ) 1 2 Ω volume :=
  memSobolevMultiIndexLoc_one_of_harmonic_testFunction (Lp.memLp f).locallyMemLpOn
    (harmonic_testEquation_of_stepDistribution f h)

/-- A square-integrable scalar with zero distributional Laplacian on the
physical step has a smooth representative throughout the open fluid. -/
theorem stokesStep_exists_smooth_of_distributionalLaplacian_zero (f : P)
    (h : stepInteriorLaplacian (stepInteriorL2Distribution f) = 0) :
    ∃ g : V → ℝ, ContDiffOn ℝ ∞ g Ω ∧ (f : V → ℝ) =ᵐ[volume.restrict stepDomain] g :=
  exists_contDiffOn_of_harmonic_testFunction (Lp.memLp f).locallyMemLpOn
    (harmonic_testEquation_of_stepDistribution f h)

/-- The full pressure and the scalar curl of the prescribed weak step solution
have actual local $H^1$ representatives. The distribution identities
select the same square-integrable fields as the weak solution. -/
theorem example_3_1_2_exists_weakSolution_with_localPressureVorticityH1 (a : ℝ) :
    ∃ (u : U) (p : P),
      (∀ i : Fin 2,
        (stokesBoundaryTrace Ω stokesStepTraceFamily
          (StokesReferenceData.essentialBoundary (example_3_1_2 a)) u i : V → ℝ)
            =ᵐ[stokesStepBoundaryData.σ.restrict
              (StokesReferenceData.essentialBoundary (example_3_1_2 a))]
          fun x ↦ (example_3_1_2 a).wallVelocity x i) ∧
      stokesDivergence Ω u = 0 ∧
      (∀ v : (stokesBoundaryTrace Ω stokesStepTraceFamily
        (StokesReferenceData.essentialBoundary (example_3_1_2 a))).ker,
          stokesVelocityForm Ω u v - stokesPressureForm Ω p v = 0) ∧
      MemSobolevMultiIndexLoc basisE (p : V → ℝ) 1 2 Ω volume ∧
      MemSobolevMultiIndexLoc basisE
        (⇑(weakDeriv (u 1) (MultiIndexLE.single 0) - weakDeriv (u 0) (MultiIndexLE.single 1)))
        1 2 Ω volume := by
  obtain ⟨u, p, htrace, hdiv, hmom, hp, hcurl, _⟩ :=
    example_3_1_2_exists_weakSolution_with_interiorEquations a
  rw [stepInteriorVorticityDistribution_eq_l2] at hcurl
  exact ⟨u, p, htrace, hdiv, hmom,
    stokesStep_memSobolevLoc_one_of_distributionalLaplacian_zero p hp,
    stokesStep_memSobolevLoc_one_of_distributionalLaplacian_zero _ hcurl⟩

set_option maxHeartbeats 800000 in
-- The weak trace-kernel equations and physical L² curl require Sobolev coercions.
/-- The prescribed weak step solution has smooth pressure and vorticity
representatives throughout the open fluid, with almost-everywhere agreement
with the full weak pressure and the weak velocity's scalar curl. -/
theorem example_3_1_2_exists_weakSolution_with_smoothPressureVorticity (a : ℝ) :
    ∃ (u : U) (p : P),
      (∀ i : Fin 2,
        (stokesBoundaryTrace Ω stokesStepTraceFamily
          (StokesReferenceData.essentialBoundary (example_3_1_2 a)) u i : V → ℝ)
            =ᵐ[stokesStepBoundaryData.σ.restrict
              (StokesReferenceData.essentialBoundary (example_3_1_2 a))]
          fun x ↦ (example_3_1_2 a).wallVelocity x i) ∧
      stokesDivergence Ω u = 0 ∧
      (∀ v : (stokesBoundaryTrace Ω stokesStepTraceFamily
        (StokesReferenceData.essentialBoundary (example_3_1_2 a))).ker,
          stokesVelocityForm Ω u v - stokesPressureForm Ω p v = 0) ∧
      ∃ p₀ zeta : V → ℝ, ContDiffOn ℝ ∞ p₀ Ω ∧ ContDiffOn ℝ ∞ zeta Ω ∧
        (p : V → ℝ) =ᵐ[volume.restrict stepDomain] p₀ ∧
        ⇑(weakDeriv (u 1) (MultiIndexLE.single 0) - weakDeriv (u 0) (MultiIndexLE.single 1))
          =ᵐ[volume.restrict stepDomain] zeta := by
  obtain ⟨u, p, htrace, hdiv, hmom, hp, hcurl, _⟩ :=
    example_3_1_2_exists_weakSolution_with_interiorEquations a
  rw [stepInteriorVorticityDistribution_eq_l2] at hcurl
  obtain ⟨p₀, hp₀, hpEq⟩ := stokesStep_exists_smooth_of_distributionalLaplacian_zero p hp
  obtain ⟨zeta, hzeta, hzetaEq⟩ := stokesStep_exists_smooth_of_distributionalLaplacian_zero _ hcurl
  exact ⟨u, p, htrace, hdiv, hmom, p₀, zeta, hp₀, hzeta, hpEq, hzetaEq⟩

private def stepTestPartial (i : Fin 2) (φ : 𝓓(Ω, ℝ)) : 𝓓(Ω, ℝ) :=
  TestFunction.lineDerivCLM ℝ (EuclideanSpace.single i 1) φ

private theorem stepTestPartial_apply (i : Fin 2) (φ : 𝓓(Ω, ℝ)) (x : V) :
    stepTestPartial i φ x = fderiv ℝ (φ : V → ℝ) x (EuclideanSpace.single i 1) := by
  rw [stepTestPartial, TestFunction.lineDerivCLM_apply_of_le (by simp)]
  exact (φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv

private theorem pressureDistribution_partial_test (p : P) (i : Fin 2) (φ : 𝓓(Ω, ℝ)) :
    stepInteriorPartial i (stepInteriorL2Distribution p) φ =
      -(∫ x in stepDomain, fderiv ℝ (φ : V → ℝ) x (EuclideanSpace.single i 1) * p x) := by
  let e : V := EuclideanSpace.single i 1
  let ψ := stepTestPartial i φ
  change (Distribution.lineDerivCLM e (Distribution.ofFun Ω (p : V → ℝ) volume ⊤)) φ = _
  rw [Distribution.lineDerivCLM_apply,
    Distribution.ofFun_apply ((Lp.memLp p).locallyIntegrableOn one_le_two)]
  congr 1
  have hs : (∫ x in stepDomain, ψ x * p x) = ∫ x, ψ x * p x := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rw [ψ.eq_zero_of_notMem hx, zero_mul]
  change (∫ x, ψ x * p x) = _
  rw [← hs]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x ↦ by
    change ψ x * p x = (fderiv ℝ (φ : V → ℝ) x) e * p x
    rw [show ψ x = (fderiv ℝ (φ : V → ℝ) x) e from stepTestPartial_apply i φ x]

set_option maxHeartbeats 900000 in
-- The physical weak velocity, its component L² class, and its two tests coerce differently.
private theorem stepVelocity_weakGradient_test {u : U} {p : P} (i : Fin 2)
    {p₀ : V → ℝ} (hp₀ : ContDiffOn ℝ ∞ p₀ Ω)
    (hp : (p : V → ℝ) =ᵐ[volume.restrict stepDomain] p₀)
    (hmom : stepInteriorLaplacian (stepInteriorVelocityDistribution u i) =
      stepInteriorPartial i (stepInteriorL2Distribution p)) (φ : 𝓓(Ω, ℝ)) :
    (∫ x in stepDomain, ∑ j : Fin 2, weakDeriv (u i) (MultiIndexLE.single j) x *
      fderiv ℝ (φ : V → ℝ) x (EuclideanSpace.single j 1)) =
        ∫ x in stepDomain, -fderiv ℝ p₀ x (EuclideanSpace.single i 1) * φ x := by
  have hl := stepInteriorLaplacianL2_apply (weakDeriv (u i) 0) φ
  change stepInteriorLaplacian (stepInteriorVelocityDistribution u i) φ =
    ∫ x in stepDomain, Δ (φ : V → ℝ) x * fn (u i) x at hl
  rw [hmom, pressureDistribution_partial_test] at hl
  have hpIBP := ((hp₀.of_le (by simp)).hasWeakIteratedLineDerivOn_single Ω i).integral_smul_eq φ
  simp only [iteratedFDeriv_one_apply, Matrix.cons_val_zero, pow_one, smul_eq_mul,
    neg_one_mul] at hpIBP
  calc
    _ = ∫ x in stepDomain, φ.negLaplacian x * fn (u i) x :=
      weakGradient_integral_eq_negLaplacian_testFunction (u i) φ
    _ = -(∫ x in stepDomain, Δ (φ : V → ℝ) x * fn (u i) x) := by
      rw [← integral_neg]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x ↦ by
        change φ.negLaplacian x * fn (u i) x = -(Δ (φ : V → ℝ) x * fn (u i) x)
        rw [testFunction_negLaplacian_eq_neg_laplacian, neg_mul]
    _ = ∫ x in stepDomain, fderiv ℝ (φ : V → ℝ) x (EuclideanSpace.single i 1) * p x := by
      rw [← hl, neg_neg]
    _ = ∫ x in stepDomain, fderiv ℝ (φ : V → ℝ) x (EuclideanSpace.single i 1) * p₀ x := by
      apply integral_congr_ae
      filter_upwards [hp] with x hx
      rw [hx]
    _ = -(∫ x in stepDomain, φ x * fderiv ℝ p₀ x (EuclideanSpace.single i 1)) := hpIBP
    _ = _ := by
      rw [← integral_neg]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x ↦ by
        change -(φ x * fderiv ℝ p₀ x (EuclideanSpace.single i 1)) =
          -fderiv ℝ p₀ x (EuclideanSpace.single i 1) * φ x
        ring

/-- Given the pressure's smooth representative, the distributional Stokes
momentum equation gives a smooth representative of the same weak velocity
component on the open physical step. -/
theorem stokesStep_exists_smooth_velocityComponent_of_pressure {u : U} {p : P}
    (i : Fin 2) {p₀ : V → ℝ} (hp₀ : ContDiffOn ℝ ∞ p₀ Ω)
    (hp : (p : V → ℝ) =ᵐ[volume.restrict stepDomain] p₀)
    (hmom : stepInteriorLaplacian (stepInteriorVelocityDistribution u i) =
      stepInteriorPartial i (stepInteriorL2Distribution p)) :
    ∃ v : V → ℝ, ContDiffOn ℝ ∞ v Ω ∧ fn (u i) =ᵐ[volume.restrict stepDomain] v := by
  let g (x : V) := -fderiv ℝ p₀ x (EuclideanSpace.single i 1)
  have hg : ContDiffOn ℝ ∞ g Ω :=
    (((hp₀.fderiv_of_isOpen (Ω).isOpen (m := ∞) (by simp)).clm_apply contDiffOn_const).neg)
  have hw (j : Fin 2) := SobolevEuclidean.hasWeakIteratedLineDerivOn_fn_single (u i) j
  apply MemSobolevMultiIndexLoc.exists_contDiffOn
  intro m
  have hgLoc : MemSobolevMultiIndexLoc basisE g m 2 Ω volume :=
    hg.memSobolevMultiIndexLoc (by simp)
  exact (regularity_interior_higher m
    (memSobolevMultiIndex (u i)).memSobolevMultiIndexLoc hw hgLoc
    (stepVelocity_weakGradient_test i hp₀ hp hmom)).mono_order (Nat.le_add_right m 2)

/-- The smooth velocity and pressure representatives satisfy the Stokes
momentum equation pointwise throughout the physical step interior. -/
theorem stokesStep_smoothMomentum_of_distributional {u : U} {p : P}
    (i : Fin 2) {v p₀ : V → ℝ} (hv : ContDiffOn ℝ ∞ v Ω)
    (hu : fn (u i) =ᵐ[volume.restrict stepDomain] v) (hp₀ : ContDiffOn ℝ ∞ p₀ Ω)
    (hp : (p : V → ℝ) =ᵐ[volume.restrict stepDomain] p₀)
    (hmom : stepInteriorLaplacian (stepInteriorVelocityDistribution u i) =
      stepInteriorPartial i (stepInteriorL2Distribution p)) :
    ∀ x ∈ stepDomain, Δ v x = fderiv ℝ p₀ x (EuclideanSpace.single i 1) := by
  let g (x : V) := fderiv ℝ p₀ x (EuclideanSpace.single i 1)
  have hg : ContinuousOn g Ω :=
    (hp₀.continuousOn_fderiv_of_isOpen (Ω).isOpen (by simp)).clm_apply continuousOn_const
  have hv₂ : ContDiffOn ℝ 2 v Ω := hv.of_le (by simp)
  have hΔ : ContinuousOn (Δ v) Ω := continuousOn_laplacian Ω hv₂
  suffices H : ∀ x ∈ stepDomain, g x - Δ v x = 0 from
    fun x hx ↦ (sub_eq_zero.mp (H x hx)).symm
  apply eqOn_zero_of_forall_integral_mul_testFunction_eq_zero (hg.sub hΔ) (Ω).isOpen (Subset.rfl)
  intro φ _
  obtain ⟨ψ, _, hψ⟩ := φ.exists_mem_sobolevMultiIndex_testFunctions
    (b := basisE) (k := 1) (p := 2) (μ := volume)
  have hI (j : Fin 2) :
      Integrable (fun x ↦ weakDeriv (u i) (MultiIndexLE.single j) x *
        fderiv ℝ (φ : V → ℝ) x (EuclideanSpace.single j 1)) (volume.restrict stepDomain) := by
    have h := ((stepTestPartial j φ).integrable_smul
      ((Lp.memLp (weakDeriv (u i) (MultiIndexLE.single j))).locallyIntegrableOn one_le_two))
    apply h.restrict.congr
    exact Filter.Eventually.of_forall fun x ↦ by
      simp only [smul_eq_mul, stepTestPartial_apply, mul_comm]
  have heq := stepVelocity_weakGradient_test i hp₀ hp hmom φ
  rw [integral_finsetSum _ (fun j _ ↦ hI j)] at heq
  have hform : dirichletForm Ω (u i) ψ =
      ∑ j : Fin 2, ∫ x in stepDomain, weakDeriv (u i) (MultiIndexLE.single j) x *
        fderiv ℝ (φ : V → ℝ) x (EuclideanSpace.single j 1) :=
    dirichletForm_apply_eq_of_ae_eq («V» := u i) (fun j ↦ Filter.EventuallyEq.refl _ _) hψ
  have hclass : dirichletForm Ω (u i) ψ = ∫ x in stepDomain, -Δ v x * φ x :=
    dirichletForm_eq_integral_neg_laplacian_mul Ω hv₂ hu hψ
  have htest := hclass.symm.trans (hform.trans heq)
  have hIntegrable {a : V → ℝ} (ha : ContinuousOn a Ω) :
      Integrable (fun x ↦ a x * φ x) (volume.restrict stepDomain) := by
    have h := φ.integrable_smul (ha.locallyIntegrableOn (μ := volume) (Ω).isOpen.measurableSet)
    exact (h.restrict (s := stepDomain)).congr
      (Filter.Eventually.of_forall fun _ ↦ by simp only [smul_eq_mul, mul_comm])
  change (∫ x in stepDomain, (g x - Δ v x) * φ x) = 0
  rw [show (fun x ↦ (g x - Δ v x) * φ x) =
      (fun x ↦ g x * φ x - Δ v x * φ x) from funext fun x ↦ sub_mul _ _ _,
    integral_sub (hIntegrable hg) (hIntegrable hΔ), sub_eq_zero]
  simpa only [g, neg_mul, integral_neg, neg_inj] using htest.symm

/-- The smooth velocity representative is pointwise divergence-free in the step. -/
theorem stokesStep_smoothDivergence_of_weak {u : U} {v : Fin 2 → V → ℝ}
    (hv : ∀ i, ContDiffOn ℝ ∞ (v i) Ω)
    (hu : ∀ i, fn (u i) =ᵐ[volume.restrict stepDomain] v i)
    (hd : stokesDivergence Ω u = 0) :
    ∀ x ∈ stepDomain, ∑ i, fderiv ℝ (v i) x (EuclideanSpace.single i 1) = 0 := by
  let g : V → ℝ := fun x ↦ ∑ i, fderiv ℝ (v i) x (EuclideanSpace.single i 1)
  have hg : ContinuousOn g Ω := continuousOn_finsetSum _ fun i _ ↦
    ((hv i).continuousOn_fderiv_of_isOpen (Ω).isOpen (by simp)).clm_apply continuousOn_const
  have hj (i : Fin 2) := weakDeriv_single_ae_eq_fderiv_of_contDiffOn Ω
    ((hv i).of_le (by simp)) (hu i) i
  rw [stokesDivergence_apply] at hd
  have hz : g =ᵐ[volume.restrict stepDomain] (0 : V → ℝ) := by
    have hs := Lp.coeFn_finsetSum Finset.univ
      fun i ↦ weakDeriv (u i) (MultiIndexLE.single i)
    rw [hd] at hs
    filter_upwards [hs, ae_all_iff.2 hj, Lp.coeFn_zero ℝ 2 (volume.restrict stepDomain)]
      with x hx hders hxzero
    rw [Finset.sum_apply] at hx
    change (0 : P) x = 0 at hxzero
    change (∑ i, fderiv ℝ (v i) x (EuclideanSpace.single i 1)) = 0
    simpa only [hders, hxzero] using hx.symm
  exact Measure.eqOn_open_of_ae_eq hz (Ω).isOpen hg continuousOn_const

/-- The actual parabolic-inlet solution of Example 3.1.2 has smooth velocity
and full pressure representatives throughout the open fluid. They agree
almost everywhere with the prescribed weak pair and satisfy the classical
Stokes equations pointwise in the physical step interior. -/
theorem example_3_1_2_exists_weakSolution_with_classicalInterior (a : ℝ) :
    ∃ (u : U) (p : P),
      (∀ i : Fin 2,
        (stokesBoundaryTrace Ω stokesStepTraceFamily
          (StokesReferenceData.essentialBoundary (example_3_1_2 a)) u i : V → ℝ)
            =ᵐ[stokesStepBoundaryData.σ.restrict
              (StokesReferenceData.essentialBoundary (example_3_1_2 a))]
          fun x ↦ (example_3_1_2 a).wallVelocity x i) ∧
      stokesDivergence Ω u = 0 ∧
      (∀ v : (stokesBoundaryTrace Ω stokesStepTraceFamily
        (StokesReferenceData.essentialBoundary (example_3_1_2 a))).ker,
          stokesVelocityForm Ω u v - stokesPressureForm Ω p v = 0) ∧
      ∃ (v : Fin 2 → V → ℝ) (p₀ : V → ℝ),
        (∀ i, ContDiffOn ℝ ∞ (v i) Ω ∧ fn (u i) =ᵐ[volume.restrict stepDomain] v i) ∧
        ContDiffOn ℝ ∞ p₀ Ω ∧ (p : V → ℝ) =ᵐ[volume.restrict stepDomain] p₀ ∧
        ∀ x ∈ stepDomain,
          (∀ i, Δ (v i) x = fderiv ℝ p₀ x (EuclideanSpace.single i 1)) ∧
          ∑ i, fderiv ℝ (v i) x (EuclideanSpace.single i 1) = 0 := by
  obtain ⟨u, p, htrace, hdiv, hmom, hph, _, _⟩ :=
    example_3_1_2_exists_weakSolution_with_interiorEquations a
  obtain ⟨p₀, hp₀, hp⟩ := stokesStep_exists_smooth_of_distributionalLaplacian_zero p hph
  have hd (i : Fin 2) := stokesStep_distributional_momentum hmom i
  choose v hv hvEq using
    fun i ↦ stokesStep_exists_smooth_velocityComponent_of_pressure i hp₀ hp (hd i)
  refine ⟨u, p, htrace, hdiv, hmom, v, p₀, fun i ↦ ⟨hv i, hvEq i⟩, hp₀, hp, ?_⟩
  exact fun x hx ↦
    ⟨fun i ↦ stokesStep_smoothMomentum_of_distributional i (hv i) (hvEq i) hp₀ hp (hd i) x hx,
      stokesStep_smoothDivergence_of_weak hv hvEq hdiv x hx⟩

end

end ElmanSilvesterWathen.Chapter03
