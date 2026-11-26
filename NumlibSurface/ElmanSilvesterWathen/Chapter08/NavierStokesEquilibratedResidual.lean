/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.StokesRectangleEquilibrationMoments
import NumlibSurface.ElmanSilvesterWathen.Chapter08.NavierStokesResidualStability
import NumlibSurface.ElmanSilvesterWathen.Chapter08.StokesHomogeneousFirstOrder

/-! # Equilibrated physical Navier–Stokes residuals with discrete convection -/

namespace ElmanSilvesterWathen.Chapter08

open Chapter01 Chapter03 EuclideanSpace Filter MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped ENNReal InnerProductSpace RealInnerProductSpace

noncomputable section

local notation "V" => FlowSpace 2

variable {D : Opens V} {I : Type*} [Fintype I] (M : StokesElementPartition D I)

local notation "U" => StokesVelocity D
local notation "P" => StokesPressure D

variable (E : NavierStokesL4Embedding D)

/-- The load for the unit-viscosity stress equilibrium incorporates the actual
comparison velocity convection. The prescribed traction is scaled with the load. -/
def navierStokesEquilibratedResidualLoad (ν : ℝ) (ℓ : U →L[ℝ] ℝ) (uh : U) :
    U →L[ℝ] ℝ :=
  ν⁻¹ • (ℓ - navierStokesConvection D E uh uh)

variable {σD : Measure (FlowSpace 2)}
  (T : StokesVelocity D →L[ℝ] StokesBoundaryValues (n := 2) σD)
  (Q : Submodule ℝ (StokesPressure D))

local notation "X" => homogeneousVelocitySpace D T


set_option maxHeartbeats 3500000 in
-- Evaluate the normalized Stokes momentum defect in the unscaled mixed weak rows.
/-- A reconstructed stress equilibrated with the discrete-convection load bounds
the actual nonlinear gauge residual. The estimator uses physical stress defect
and divergence, and the normalization is restored by $\max(\nu,1)$. -/
theorem navierStokesGaugeResidual_le_equilibratedStress
    {ν : ℝ} (ℓ : U →L[ℝ] ℝ) (uh : U) (ph : P) (S : StokesBrokenStress M) :
    0 < ν → stokesEquilibratedStress M X (navierStokesEquilibratedResidualLoad E ν ℓ uh) S →
    ‖navierStokesGaugeResidual E T Q ν ℓ uh ph‖ ≤
      max ν 1 * stokesEquilibratedIndicator M S uh (ν⁻¹ • ph) := by
  intro hν hS
  let η := stokesEquilibratedIndicator M S uh (ν⁻¹ • ph)
  let ℓ' := navierStokesEquilibratedResidualLoad E ν ℓ uh
  let res := navierStokesGaugeResidual E T Q ν ℓ uh ph
  have hη : 0 ≤ η := Real.sqrt_nonneg _
  have hm : ‖res.1‖ ≤ ν * η := by
    apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hν.le hη)
    intro v
    have hv : res.1 v = ν * (ℓ' v - stokesVelocityForm D uh v +
        stokesPressureForm D (ν⁻¹ • ph) v) := by
      change ℓ v - navierStokesConvection D E uh uh v - ν * stokesVelocityForm D uh v +
        stokesPressureForm D ph v = _
      simp only [ℓ', navierStokesEquilibratedResidualLoad, smul_apply, sub_apply, map_smul,
        smul_eq_mul]
      field_simp [hν.ne']
    rw [Real.norm_eq_abs, hv, abs_mul, abs_of_pos hν, mul_assoc]
    have hphys := stokesEquilibrated_momentum_bound M X ℓ' S hS uh (ν⁻¹ • ph) v
    exact mul_le_mul_of_nonneg_left
      (hphys.trans (mul_le_mul_of_nonneg_left (stokesVelocityGradientNorm_le (v : U)) hη)) hν.le
  have hdiv : ‖stokesDivergence D uh‖ ≤ η :=
    (Real.sqrt_sq (norm_nonneg _)).symm.le.trans
      (Real.sqrt_le_sqrt (le_add_of_nonneg_left
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
          sq_nonneg _)))
  have hp : ‖res.2‖ ≤ η := by
    apply ContinuousLinearMap.opNorm_le_bound _ hη
    intro q
    change ‖-stokesPressureForm D (q : P) uh‖ ≤ η * ‖q‖
    rw [norm_neg, Real.norm_eq_abs]
    exact (abs_real_inner_le_norm (q : P) (stokesDivergence D uh)).trans
      ((mul_le_mul_of_nonneg_left hdiv (norm_nonneg (q : P))).trans_eq (mul_comm _ _))
  rw [Prod.norm_def]
  exact max_le
    (hm.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hη))
    (hp.trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right (le_max_right ν 1) hη))

set_option maxHeartbeats 3500000 in
-- Compose the equilibrated momentum estimate with the weak Jacobian on gauged trace fibres.
/-- Exact physical equilibrium gives a reliable estimator inside the velocity
absorption radius of a nonsingular Navier–Stokes solution. The comparison pair
may have a nonzero Galerkin defect. -/
theorem navierStokes_equilibrated_reliability_of_nonsingular
    {ν : ℝ} (ℓ : U →L[ℝ] ℝ) {g : StokesBoundaryValues σD} {u : U} {p : P} :
    0 < ν → IsWeakNavierStokesForLoad D E T g ν ℓ u p →
    (navierStokesWeakJacobian D E T Q ν u).IsInvertible →
    ∃ δ > 0, ∀ (uh : U) (ph : P), T uh = g → p - ph ∈ Q → ‖u - uh‖ ≤ δ →
      ∀ S : StokesBrokenStress M,
      stokesEquilibratedStress M X (navierStokesEquilibratedResidualLoad E ν ℓ uh) S →
      stokesVelocityGradientNorm (u - uh) + ‖p - ph‖ ≤
        4 * ‖(navierStokesWeakJacobian D E T Q ν u).inverse‖ *
          (max ν 1 * stokesEquilibratedIndicator M S uh (ν⁻¹ • ph)) := by
  intro hν hu hJ
  obtain ⟨δ, hδ, hlocal⟩ := navierStokesGaugeResidual_controls_error_of_nonsingular E T Q hu hJ
  refine ⟨δ, hδ, ?_⟩
  intro uh ph ht hp hnear S hS
  let e : X := ⟨u - uh, by
    change T (u - uh) = 0
    have htu : T u = g := hu.1
    rw [map_sub, htu, ht, sub_self]⟩
  let x : X × Q := (e, ⟨p - ph, hp⟩)
  have hx := hlocal x hnear
  have h₁ : u - (x.1 : U) = uh := sub_sub_cancel _ _
  have h₂ : p - (x.2 : P) = ph := sub_sub_cancel _ _
  rw [h₁, h₂] at hx
  have hres := navierStokesGaugeResidual_le_equilibratedStress M E T Q ℓ uh ph S hν hS
  have hv := mul_le_mul_of_nonneg_left hres
    (show 0 ≤ 2 * ‖(navierStokesWeakJacobian D E T Q ν u).inverse‖ from by positivity)
  have hphys : stokesVelocityGradientNorm (u - uh) + ‖p - ph‖ ≤ ‖x‖ + ‖x‖ :=
    add_le_add ((stokesVelocityGradientNorm_le _).trans (norm_fst_le x)) (norm_snd_le x)
  linarith only [hphys, hx, hv]

section PhysicalLoad

omit [Fintype I] in
/-- An essentially bounded comparison velocity has physical square-integrable
advection. Its volume load is exactly the weak convection row. -/
theorem exists_navierStokesL2AdvectionLoad (uh : U)
    (hbounded : ∀ j, MemLp (fn (uh j)) ∞ (volume.restrict (D : Set V))) :
    ∃ f : Fin 2 → P, navierStokesLoad D f = navierStokesConvection D E uh uh := by
  let μ := volume.restrict (D : Set V)
  let a (i j : Fin 2) (x : V) := fn (uh j) x * weakDeriv (uh i) (MultiIndexLE.single j) x
  have h (i j : Fin 2) : MemLp (a i j) 2 μ :=
    (hbounded j).mul (r := 2) (Lp.memLp (weakDeriv (uh i) (MultiIndexLE.single j)))
  let z (i j : Fin 2) : P := (h i j).toLp (a i j)
  refine ⟨fun i => ∑ j, z i j, ?_⟩
  ext v
  rw [navierStokesConvection_apply]
  simp only [navierStokesLoad, sum_apply, ContinuousLinearMap.comp_apply,
    Elliptic.load_apply_inner, sum_inner]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  change ⟪z i j, weakDeriv (v i) 0⟫_ℝ = _
  rw [L2.inner_eq_integral_mul]
  exact integral_congr_ae (((h i j).coeFn_toLp).mul EventuallyEq.rfl)

omit [Fintype I] in
/-- Each conforming physical rectangular Q₁ function is essentially bounded on
the fitted mesh domain. Its continuous representative attains a bound on the closure. -/
theorem poissonRectangleQ1_memLp_top (M : PoissonRectangleQ1Mesh D I)
    (w : SobolevEuclidean 2 1 2 D) (hw : w ∈ M.q1Space) :
    MemLp (fn w) ∞ (volume.restrict (D : Set V)) := by
  obtain ⟨a, ha⟩ := hw
  change M.q1Interp a = w at ha
  subst w
  have hc : IsCompact (closure (D : Set V)) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure M.triangulation.isBounded.closure
  obtain ⟨C, hC⟩ := hc.bddAbove_image (M.continuousOn_glued a).norm
  apply memLp_top_of_bound (Lp.memLp (weakDeriv (M.q1Interp a) 0)).aestronglyMeasurable C
  filter_upwards [M.fn_q1Interp a, ae_restrict_mem D.isOpen.measurableSet] with x hx hxD
  change ‖fn (M.q1Interp a) x‖ ≤ C
  rw [hx]
  exact hC ⟨x, subset_closure hxD, rfl⟩

variable (M₁ : PoissonRectangleQ1Mesh D I) (R : PoissonRectangleSideRefinement M₁)
  (B : Finset (I × Fin 4))

local notation "λ[" e "]" => poissonRectangleSideMeasure M₁ e

set_option maxHeartbeats 3500000 in
-- The component forms and the prescribed side tractions use separate L² carriers.
private theorem normalizedRectangleLoad (ν : ℝ) (f c : Fin 2 → P)
    (n : ∀ e : I × Fin 4, Fin 2 → Lp ℝ 2 λ[e]) (uh : U)
    (hc : navierStokesLoad D c = navierStokesConvection D E uh uh) :
    navierStokesEquilibratedResidualLoad E ν (stokesRectangleMixedMomentumLoad R B f n) uh =
      stokesRectangleMixedMomentumLoad R B (fun i => ν⁻¹ • (f i - c i))
        (fun e i => ν⁻¹ • n e i) := by
  classical
  rw [navierStokesEquilibratedResidualLoad, ← hc]
  ext v
  simp only [stokesRectangleMixedMomentumLoad, navierStokesLoad, sum_apply,
    ContinuousLinearMap.comp_apply, PiLp.proj_apply, add_apply, sub_apply, smul_apply, smul_eq_mul,
    ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change ν⁻¹ * ((_ + _) - Elliptic.load D (c i) (v i)) = _
  have hf : Elliptic.load D (ν⁻¹ • (f i - c i)) (v i) =
      ν⁻¹ * (Elliptic.load D (f i) (v i) - Elliptic.load D (c i) (v i)) := by
    simp only [Elliptic.load_apply_inner, real_inner_smul_left, inner_sub_left]
  rw [hf]
  simp only [mul_sub, mul_add, Finset.mul_sum]
  rw [add_sub_right_comm]
  congr 1
  refine Finset.sum_congr rfl fun e _ => ?_
  split_ifs <;> simp


set_option maxHeartbeats 5500000 in
-- Match the viscosity-normalized body and traction loads with the local correction data.
/-- A fitted rectangular mesh with a selected essential side on each cell
admits an equilibrated Navier–Stokes estimator. The comparison velocity
is an actual assembled Q₁ field, so its advection is a physical L² force. -/
theorem navierStokes_equilibrated_rectangularQ1_reliability_of_nonsingular
    (hI : M₁.triangulation.InteriorEdgesSubset)
    (hB : ∀ e ∈ B, poissonRectangleIsBoundarySide M₁ R e)
    (a₀ : I → Fin 4) (ha : ∀ i, (i, a₀ i) ∈ B)
    (Q : Submodule ℝ P) {ν : ℝ} (hν : 0 < ν) (f : Fin 2 → P)
    (n : ∀ e : I × Fin 4, Fin 2 → Lp ℝ 2 λ[e])
    {g : StokesBoundaryValues (M₁.triangulation.boundaryData.σ.restrict (M₁.essentialSides B))}
    {u : U} {p : P} :
    let T := stokesBoundaryTrace D (M₁.triangulation.traceFamily hI) (M₁.essentialSides B)
    IsWeakNavierStokesForLoad D E T g ν (stokesRectangleMixedMomentumLoad R B f n) u p →
    (navierStokesWeakJacobian D E T Q ν u).IsInvertible →
    ∃ δ > 0, ∀ (uh : U) (ph : P), T uh = g → p - ph ∈ Q → ‖u - uh‖ ≤ δ →
      (∀ j, uh j ∈ M₁.q1Space) →
      ∃ z : ∀ i, Fin 2 → SobolevEuclidean 2 1 2 (M₁.cells i).cell,
        (∀ i j, (∫ x in ((M₁.cells i).cell : Set V), fn (z i j) x) = 0) ∧
        stokesVelocityGradientNorm (u - uh) + ‖p - ph‖ ≤
          4 * ‖(navierStokesWeakJacobian D E T Q ν u).inverse‖ *
            (max ν 1 * Real.sqrt ((∑ i, ∑ j, gradNorm (z i j) ^ 2) +
              ‖stokesDivergence D uh‖ ^ 2)) := by
  intro tr hu hJ
  let M := stokesRectangleStressPartition M₁
  let ℓ := stokesRectangleMixedMomentumLoad R B f n
  obtain ⟨δ, hδ, hlocal⟩ :=
    navierStokes_equilibrated_reliability_of_nonsingular M E tr Q ℓ hν hu hJ
  refine ⟨δ, hδ, ?_⟩
  intro uh ph ht hp hnear hQ1
  obtain ⟨adv, hadv⟩ := exists_navierStokesL2AdvectionLoad E uh
    (fun j => poissonRectangleQ1_memLp_top M₁ (uh j) (hQ1 j))
  let F (j : Fin 2) : P := ν⁻¹ • (f j - adv j)
  let N (e : I × Fin 4) (j : Fin 2) : Lp ℝ 2 λ[e] := ν⁻¹ • n e j
  have hload : navierStokesEquilibratedResidualLoad E ν ℓ uh =
      stokesRectangleMixedMomentumLoad R B F N := normalizedRectangleLoad E M₁ R B ν f adv n uh hadv
  obtain ⟨z, hz, hS⟩ := stokesRectangleEquilibratedStress_exists_of_essentialSide M₁ R B hI hB
    a₀ ha F N uh (ν⁻¹ • ph)
  refine ⟨z, hz, ?_⟩
  let S : StokesBrokenStress M := fun i k j => stokesDiscreteBrokenStress M uh (ν⁻¹ • ph) i k j +
    weakDeriv (z i k) (MultiIndexLE.single j)
  have hS' : stokesEquilibratedStress M (homogeneousVelocitySpace D tr)
      (navierStokesEquilibratedResidualLoad E ν ℓ uh) S := by
    rw [hload]
    exact hS
  have h := hlocal uh ph ht hp hnear S hS'
  have hη := stokesEquilibratedIndicator_eq_of_gradientCorrection M uh (ν⁻¹ • ph) z
  change stokesEquilibratedIndicator M S uh (ν⁻¹ • ph) = _ at hη
  rwa [hη] at h

end PhysicalLoad

end

end ElmanSilvesterWathen.Chapter08
