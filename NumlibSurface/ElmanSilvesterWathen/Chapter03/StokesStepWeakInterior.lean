/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Distribution.Distribution
import NumlibSurface.ElmanSilvesterWathen.Chapter03.StokesStepWeakSolution

/-!
# Elman, Silvester and Wathen, Chapter 3: Interior distributional equations for the prescribed weak step flow

Compact tests in the physical step give the distributional momentum and incompressibility equations
of the prescribed mixed weak solution. This material accompanies Chapter 3 of [elman2014finite].

## Deviations from the source

* **Remark 3.10** of [elman2014finite]. The full pressure and the scalar curl are harmonic
  distributions, and both velocity components are biharmonic distributions in the actual step
  interior. The passage to classical representatives and the corner expansion are separate
  regularity questions.
-/

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 ContinuousLinearMap Filter InnerProductSpace MeasureTheory Set SobolevMultiIndex
open scoped ContDiff Distributions InnerProductSpace Laplacian Topology

noncomputable section

local notation "V" => FlowSpace 2
local notation "Ω" => stokesStepOpenDomain
local notation "U" => StokesVelocity Ω
local notation "P" => StokesPressure Ω
local notation "S" => SobolevEuclidean 2 1 2 Ω
local notation "μΩ" => volume.restrict (Ω : Set V)
local notation "e" => fun i : Fin 2 ↦ (EuclideanSpace.single i (1 : ℝ) : V)
local notation "𝒟" => 𝓓(Ω, ℝ)
local notation "𝒟'" => 𝓓'(Ω, ℝ)
local notation "B" => stokesStepBoundaryData
local notation "T" => stokesStepTraceFamily
local notation "Γ[" a "]" => StokesReferenceData.essentialBoundary (example_3_1_2 a)
local notation "TD[" a "]" => stokesBoundaryTrace Ω T Γ[a]
private abbrev interiorTestKernel (a : ℝ) := (TD[a]).ker
local notation "X[" a "]" => interiorTestKernel a

private def testPartial (i : Fin 2) : 𝒟 →L[ℝ] 𝒟 :=
  TestFunction.lineDerivCLM ℝ (e i)

private theorem testPartial_apply (i : Fin 2) (φ : 𝒟) (x : V) :
    testPartial i φ x = fderiv ℝ (φ : V → ℝ) x (e i) := by
  rw [testPartial, TestFunction.lineDerivCLM_apply_of_le (by simp)]
  exact (φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv

/-- Coordinate differentiation of distributions on the actual step interior. -/
def stepInteriorPartial (i : Fin 2) : 𝒟' →L[ℝ] 𝒟' :=
  Distribution.lineDerivCLM (e i)

private theorem stepInteriorPartial_apply (i : Fin 2) (d : 𝒟') (φ : 𝒟) :
    stepInteriorPartial i d φ = -d (testPartial i φ) :=
  Distribution.lineDerivCLM_apply

/-- The distributional Cartesian Laplacian on the two-dimensional step. -/
def stepInteriorLaplacian : 𝒟' →L[ℝ] 𝒟' :=
  (stepInteriorPartial 0).comp (stepInteriorPartial 0) +
    (stepInteriorPartial 1).comp (stepInteriorPartial 1)

private theorem stepInteriorLaplacian_apply (d : 𝒟') :
    stepInteriorLaplacian d =
      stepInteriorPartial 0 (stepInteriorPartial 0 d) +
        stepInteriorPartial 1 (stepInteriorPartial 1 d) := rfl

/-- The physical volume representative of an $L^2$ scalar, viewed as a
distribution on the actual open step. -/
def stepInteriorL2Distribution (f : P) : 𝒟' :=
  Distribution.ofFun Ω (f : V → ℝ) volume ⊤

/-- The component distributions of the physical weak velocity. -/
def stepInteriorVelocityDistribution (u : U) (i : Fin 2) : 𝒟' :=
  Distribution.ofFun Ω (fn (u i)) volume ⊤

private theorem l2_distribution_apply (f : P) (φ : 𝒟) :
    stepInteriorL2Distribution f φ = ∫ x in stepDomain, φ x * f x := by
  unfold stepInteriorL2Distribution
  rw [Distribution.ofFun_apply ((Lp.memLp f).locallyIntegrableOn one_le_two)]
  simp only [smul_eq_mul]
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  rw [φ.eq_zero_of_notMem hx, zero_mul]

private theorem distribution_weakDeriv (w : S) (j : Fin 2) :
    stepInteriorPartial j (Distribution.ofFun Ω (fn w) volume ⊤) =
      stepInteriorL2Distribution (weakDeriv w (MultiIndexLE.single j)) := by
  ext φ
  have hw := SobolevEuclidean.hasWeakIteratedLineDerivOn_fn_single w j
  rw [stepInteriorPartial_apply,
    Distribution.ofFun_apply ((SobolevMultiIndex.memLp w).locallyIntegrableOn one_le_two)]
  have h := hw.integral_smul_eq' φ
  rw [l2_distribution_apply]
  have he : (∫ x in stepDomain, φ x * weakDeriv w (MultiIndexLE.single j) x) =
      ∫ x, φ x * weakDeriv w (MultiIndexLE.single j) x := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rw [φ.eq_zero_of_notMem hx, zero_mul]
  rw [he]
  simp only [iteratedFDeriv_one_apply, Matrix.cons_val_zero, pow_one, smul_eq_mul,
    neg_one_mul] at h
  simp only [testPartial_apply, smul_eq_mul]
  linarith only [h]

private theorem l2_distribution_add (p q : P) :
    stepInteriorL2Distribution (p + q) =
      stepInteriorL2Distribution p + stepInteriorL2Distribution q := by
  unfold stepInteriorL2Distribution
  rw [Distribution.ofFun_congr_ae (Lp.coeFn_add p q),
    Distribution.ofFun_add ((Lp.memLp p).locallyIntegrableOn one_le_two)
      ((Lp.memLp q).locallyIntegrableOn one_le_two)]

private theorem l2_distribution_zero : stepInteriorL2Distribution 0 = 0 := by
  unfold stepInteriorL2Distribution
  rw [Distribution.ofFun_congr_ae (Lp.coeFn_zero ℝ 2 μΩ), Distribution.ofFun_zero]

private theorem scalar_test_lift (φ : 𝒟) :
    ∃ w : S, fn w =ᵐ[μΩ] φ ∧ w ∈ SobolevEuclideanZero 2 1 2 Ω := by
  obtain ⟨w, hmem, hw⟩ := φ.exists_mem_sobolevMultiIndex_testFunctions
    (b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis) (k := 1) (p := 2) (μ := volume)
  exact ⟨w, hw, Submodule.le_topologicalClosure _ hmem⟩

private theorem scalar_test_in_kernel (a : ℝ) (i : Fin 2) {w : S}
    (hw : w ∈ SobolevEuclideanZero 2 1 2 Ω) :
    (PiLp.single 2 i w : U) ∈ X[a] := by
  have htrace := (T).traceL_eq_zero_of_mem_zero ENNReal.ofNat_ne_top hw
  change TD[a] (PiLp.single 2 i w) = 0
  apply PiLp.ext
  intro j
  rw [stokesBoundaryTrace_apply, PiLp.zero_apply]
  by_cases hji : j = i
  · subst j
    rw [PiLp.single_eq_same]
    simp [poissonBoundaryTrace, htrace]
  · rw [PiLp.single_eq_of_ne 2 hji, map_zero]

private theorem test_pairing (p : P) {φ : 𝒟} {w : S}
    (hw : fn w =ᵐ[μΩ] φ) (j : Fin 2) :
    ⟪p, weakDeriv w (MultiIndexLE.single j)⟫_ℝ =
      stepInteriorL2Distribution p (testPartial j φ) := by
  rw [l2_distribution_apply, L2.inner_eq_integral_mul]
  have hd := SobolevEuclidean.weakDeriv_single_ae_eq_fderiv w
    (φ.contDiff.of_le (by simp)) hw j
  apply integral_congr_ae
  filter_upwards [hd] with x hx
  rw [hx, testPartial_apply, mul_comm]

private theorem scalar_weak_momentum {a : ℝ} {u : U} {p : P}
    (hmom : ∀ v : X[a], stokesVelocityForm Ω u v - stokesPressureForm Ω p v = 0)
    (i : Fin 2) {w : S} (hw : w ∈ SobolevEuclideanZero 2 1 2 Ω) :
    (∑ j : Fin 2, ⟪weakDeriv (u i) (MultiIndexLE.single j),
      weakDeriv w (MultiIndexLE.single j)⟫_ℝ) -
      ⟪p, weakDeriv w (MultiIndexLE.single i)⟫_ℝ = 0 := by
  let q : U := PiLp.single 2 i w
  have hqi : q i = w := PiLp.single_eq_same (β := fun _ : Fin 2 ↦ S) 2 i w
  have hqj (j : Fin 2) (hji : j ≠ i) : q j = 0 :=
    PiLp.single_eq_of_ne (β := fun _ : Fin 2 ↦ S) 2 hji w
  have h : stokesVelocityForm Ω u q - stokesPressureForm Ω p q = 0 :=
    hmom ⟨q, scalar_test_in_kernel a i hw⟩
  have hs : stokesVelocityForm Ω u q = Elliptic.dirichletForm Ω (u i) w := by
    rw [stokesVelocityForm_apply, Finset.sum_eq_single_of_mem i (Finset.mem_univ i), hqi]
    intro j _ hji
    rw [hqj j hji, map_zero]
  have hd : stokesDivergence Ω q = weakDeriv w (MultiIndexLE.single i) := by
    rw [stokesDivergence_apply, Finset.sum_eq_single_of_mem i (Finset.mem_univ i), hqi]
    intro j _ hji
    rw [hqj j hji, ← weakDerivL_apply, map_zero]
  have hp : stokesPressureForm Ω p q = ⟪p, stokesDivergence Ω q⟫_ℝ := by
    simp only [stokesPressureForm, bilinearComp_apply, id_apply, innerSL_apply_apply]
  rw [hs, hp, hd, Elliptic.dirichletForm_apply_inner] at h
  exact h

/-- The weak step equations give the componentwise distributional Stokes
momentum equation on compactly supported tests in the actual fluid interior. -/
theorem stokesStep_distributional_momentum {a : ℝ} {u : U} {p : P}
    (hmom : ∀ v : X[a], stokesVelocityForm Ω u v - stokesPressureForm Ω p v = 0)
    (i : Fin 2) :
    stepInteriorLaplacian (stepInteriorVelocityDistribution u i) =
      stepInteriorPartial i (stepInteriorL2Distribution p) := by
  ext φ
  obtain ⟨w, hw, hzero⟩ := scalar_test_lift φ
  have hs := scalar_weak_momentum hmom i hzero
  simp only [Fin.sum_univ_two, test_pairing _ hw] at hs
  have hd (j : Fin 2) :
      stepInteriorPartial j (stepInteriorVelocityDistribution u i) =
        stepInteriorL2Distribution (weakDeriv (u i) (MultiIndexLE.single j)) :=
    distribution_weakDeriv (u i) j
  rw [stepInteriorLaplacian_apply, hd 0, hd 1, add_apply, stepInteriorPartial_apply,
    stepInteriorPartial_apply, stepInteriorPartial_apply]
  linarith only [hs]

/-- The zero weak divergence of the physical velocity is its zero
distributional divergence on interior tests. -/
theorem stokesStep_distributional_incompressibility {u : U}
    (hu : stokesDivergence Ω u = 0) :
    stepInteriorPartial 0 (stepInteriorVelocityDistribution u 0) +
      stepInteriorPartial 1 (stepInteriorVelocityDistribution u 1) = 0 := by
  rw [stokesDivergence_apply, Fin.sum_univ_two] at hu
  change stepInteriorPartial 0 (Distribution.ofFun Ω (fn (u 0)) volume ⊤) +
    stepInteriorPartial 1 (Distribution.ofFun Ω (fn (u 1)) volume ⊤) = 0
  rw [distribution_weakDeriv, distribution_weakDeriv, ← l2_distribution_add, hu,
    l2_distribution_zero]

private theorem testPartial_second_apply (k l : Fin 2) (φ : 𝒟) (x : V) :
    testPartial k (testPartial l φ) x =
      fderiv ℝ (fderiv ℝ (φ : V → ℝ)) x (e k) (e l) := by
  have hφ : ContDiffAt ℝ 2 (φ : V → ℝ) x :=
    (φ.contDiff.of_le (by simp)).contDiffAt
  have hf : DifferentiableAt ℝ (fderiv ℝ (φ : V → ℝ)) x :=
    (hφ.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  rw [testPartial_apply, show ((testPartial l φ : 𝒟) : V → ℝ) =
    (fun y ↦ fderiv ℝ (φ : V → ℝ) y (e l)) from funext (testPartial_apply l φ),
    fderiv_clm_apply hf (differentiableAt_const _)]
  simp

private theorem testPartial_comm (i j : Fin 2) (φ : 𝒟) :
    testPartial i (testPartial j φ) = testPartial j (testPartial i φ) := by
  ext x
  have hφ : ContDiffAt ℝ 2 (φ : V → ℝ) x := (φ.contDiff.of_le (by simp)).contDiffAt
  rw [testPartial_second_apply, testPartial_second_apply]
  exact hφ.isSymmSndFDerivAt (by simp) _ _

/-- Evaluating the distributional Laplacian of a physical $L^2$ scalar
amounts to moving the Cartesian Laplacian onto the compact test. -/
theorem stepInteriorLaplacianL2_apply (f : P) (φ : 𝒟) :
    stepInteriorLaplacian (stepInteriorL2Distribution f) φ =
      ∫ x in stepDomain, Δ (φ : V → ℝ) x * f x := by
  simp only [stepInteriorLaplacian_apply, add_apply, stepInteriorPartial_apply, neg_neg,
    l2_distribution_apply]
  have hI (i : Fin 2) : Integrable (fun x ↦ testPartial i (testPartial i φ) x * f x) μΩ :=
    ((testPartial i (testPartial i φ)).integrable_smul
      ((Lp.memLp f).locallyIntegrableOn one_le_two)).restrict
  change (∫ x, testPartial 0 (testPartial 0 φ) x * f x ∂μΩ) +
    (∫ x, testPartial 1 (testPartial 1 φ) x * f x ∂μΩ) =
      ∫ x, Δ (φ : V → ℝ) x * f x ∂μΩ
  rw [← integral_add (hI 0) (hI 1)]
  apply integral_congr_ae
  exact Eventually.of_forall fun x ↦ by
    change testPartial 0 (testPartial 0 φ) x * f x +
      testPartial 1 (testPartial 1 φ) x * f x = Δ (φ : V → ℝ) x * f x
    rw [EuclideanSpace.laplacian_eq_sum_fderiv_fderiv_single, Fin.sum_univ_two,
      testPartial_second_apply, testPartial_second_apply, add_mul]

/-- The Cartesian partial derivatives commute on distributions on the step. -/
theorem stepInteriorPartial_comm (i j : Fin 2) (d : 𝒟') :
    stepInteriorPartial i (stepInteriorPartial j d) =
      stepInteriorPartial j (stepInteriorPartial i d) := by
  ext φ
  simp only [stepInteriorPartial_apply, neg_neg]
  rw [testPartial_comm j i]

private theorem laplacian_partial_comm (i : Fin 2) (d : 𝒟') :
    stepInteriorLaplacian (stepInteriorPartial i d) =
      stepInteriorPartial i (stepInteriorLaplacian d) := by
  have h (j : Fin 2) :
      stepInteriorPartial j (stepInteriorPartial j (stepInteriorPartial i d)) =
        stepInteriorPartial i (stepInteriorPartial j (stepInteriorPartial j d)) := by
    rw [stepInteriorPartial_comm j i d, stepInteriorPartial_comm j i (stepInteriorPartial j d)]
  rw [stepInteriorLaplacian_apply, stepInteriorLaplacian_apply, map_add, h 0, h 1]

/-- The scalar curl of the weak planar velocity, with the convention of
the Stokes stream and vorticity equations. -/
def stepInteriorVorticityDistribution (u : U) : 𝒟' :=
  stepInteriorPartial 0 (stepInteriorVelocityDistribution u 1) -
    stepInteriorPartial 1 (stepInteriorVelocityDistribution u 0)

private theorem l2_distribution_sub (p q : P) :
    stepInteriorL2Distribution (p - q) =
      stepInteriorL2Distribution p - stepInteriorL2Distribution q := by
  have hneg : stepInteriorL2Distribution (-q) = -stepInteriorL2Distribution q := by
    unfold stepInteriorL2Distribution
    rw [Distribution.ofFun_congr_ae (Lp.coeFn_neg q), Distribution.ofFun_neg]
  rw [sub_eq_add_neg, l2_distribution_add, hneg, sub_eq_add_neg]

/-- The vorticity distribution is represented by the difference of the
two actual square-integrable weak cross derivatives. -/
theorem stepInteriorVorticityDistribution_eq_l2 (u : U) :
    stepInteriorVorticityDistribution u =
      stepInteriorL2Distribution
        (weakDeriv (u 1) (MultiIndexLE.single 0) - weakDeriv (u 0) (MultiIndexLE.single 1)) := by
  change stepInteriorPartial 0 (Distribution.ofFun Ω (fn (u 1)) volume ⊤) -
    stepInteriorPartial 1 (Distribution.ofFun Ω (fn (u 0)) volume ⊤) = _
  rw [distribution_weakDeriv, distribution_weakDeriv, l2_distribution_sub]

/-- The full weak pressure of the step is harmonic in the distributional
sense in the interior, with pressure in the full volume space. -/
theorem stokesStep_distributionalPressure_harmonic {a : ℝ} {u : U} {p : P}
    (hdiv : stokesDivergence Ω u = 0)
    (hmom : ∀ v : X[a], stokesVelocityForm Ω u v - stokesPressureForm Ω p v = 0) :
    stepInteriorLaplacian (stepInteriorL2Distribution p) = 0 := by
  have h₀ := stokesStep_distributional_momentum hmom 0
  have h₁ := stokesStep_distributional_momentum hmom 1
  change stepInteriorLaplacian (stepInteriorL2Distribution p) = _
  rw [stepInteriorLaplacian_apply, ← h₀, ← h₁, ← laplacian_partial_comm,
    ← laplacian_partial_comm, ← map_add, stokesStep_distributional_incompressibility hdiv, map_zero]

/-- Taking the distributional scalar curl removes the weak pressure and
shows that the square-integrable vorticity is harmonic. -/
theorem stokesStep_distributionalVorticity_harmonic {a : ℝ} {u : U} {p : P}
    (hmom : ∀ v : X[a], stokesVelocityForm Ω u v - stokesPressureForm Ω p v = 0) :
    stepInteriorLaplacian (stepInteriorVorticityDistribution u) = 0 := by
  unfold stepInteriorVorticityDistribution
  rw [map_sub, laplacian_partial_comm, laplacian_partial_comm,
    stokesStep_distributional_momentum hmom 0, stokesStep_distributional_momentum hmom 1,
    stepInteriorPartial_comm 0 1, sub_self]

/-- Each component of the prescribed weak velocity is biharmonic as an
interior distribution. -/
theorem stokesStep_distributionalVelocity_biharmonic {a : ℝ} {u : U} {p : P}
    (hdiv : stokesDivergence Ω u = 0)
    (hmom : ∀ v : X[a], stokesVelocityForm Ω u v - stokesPressureForm Ω p v = 0)
    (i : Fin 2) :
    stepInteriorLaplacian (stepInteriorLaplacian (stepInteriorVelocityDistribution u i)) = 0 := by
  rw [stokesStep_distributional_momentum hmom i, laplacian_partial_comm,
    stokesStep_distributionalPressure_harmonic hdiv hmom, map_zero]

/-- The actual prescribed mixed weak step solution has pressure and vorticity
harmonic in the sense of distributions, and biharmonic velocity components. -/
theorem example_3_1_2_exists_weakSolution_with_interiorEquations (a : ℝ) :
    ∃ (u : U) (p : P),
      (∀ i : Fin 2, ((TD[a] u i) : V → ℝ) =ᵐ[(B).σ.restrict Γ[a]]
        fun x ↦ (example_3_1_2 a).wallVelocity x i) ∧
      stokesDivergence Ω u = 0 ∧
      (∀ v : X[a], stokesVelocityForm Ω u v - stokesPressureForm Ω p v = 0) ∧
      stepInteriorLaplacian (stepInteriorL2Distribution p) = 0 ∧
      stepInteriorLaplacian (stepInteriorVorticityDistribution u) = 0 ∧
      ∀ i : Fin 2,
        stepInteriorLaplacian (stepInteriorLaplacian (stepInteriorVelocityDistribution u i)) =
          0 := by
  obtain ⟨⟨u, p⟩, h, _⟩ := example_3_1_2_existsUnique_weakSolution a
  exact ⟨u, p, h.1, h.2.1, h.2.2, stokesStep_distributionalPressure_harmonic h.2.1 h.2.2,
    stokesStep_distributionalVorticity_harmonic h.2.2,
    stokesStep_distributionalVelocity_biharmonic h.2.1 h.2.2⟩

end

end ElmanSilvesterWathen.Chapter03
