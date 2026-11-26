/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter06.ObliqueDirichletJumpLift
import NumlibSurface.ElmanSilvesterWathen.Chapter08.Section02

/-! # The finite-energy correction for the tilted Dirichlet-jump problem -/

namespace ElmanSilvesterWathen.Chapter06

open Chapter01 Chapter03 Chapter08 EuclideanSpace Filter InnerProductSpace MeasureTheory Set
open SobolevMultiIndex
open scoped ContDiff ENNReal InnerProductSpace Laplacian NNReal

noncomputable section

local notation "V" => FlowSpace 2
local notation "S" => squareStokesDomain
local notation "B" => squareStokesBoundaryData
local notation "T" => squareStokesTraceFamily
local notation "H" => SobolevEuclidean 2 1 2 S
local notation "μ" => volume.restrict (S : Set V)
local notation "pJump" => (4 / 3 : ℝ≥0∞)

private def tiltedWind : V := example_6_1_3.wind 0

private theorem tiltedWind_eq (x : V) : example_6_1_3.wind x = tiltedWind := rfl

/-- The wind in the tilted weak problem is the bounded constant IFISS field. -/
def example613WindLp : Lp V ⊤ μ :=
  closureWindLp B (show ContinuousOn example_6_1_3.wind (closure (S : Set V))
    from continuousOn_const)

/-- The body force for the energy correction is minus the physical
convection–diffusion operator applied to the exact singular lift. -/
def example613LiftCorrectionSource (ε : ℝ) (x : V) : ℝ :=
  ε * Δ example613BoundaryLift x - fderiv ℝ example613BoundaryLift x tiltedWind

/-- The correction cancels the exact strong residual of the singular lift. -/
theorem example613LiftCorrectionSource_eq_neg_operator (ε : ℝ) (x : V) :
    example613LiftCorrectionSource ε x =
      -convectionDiffusionOperator ε example_6_1_3.wind example613BoundaryLift x := by
  rw [example613LiftCorrectionSource, convectionDiffusionOperator, classicalConvection,
    real_inner_comm, inner_gradient_left, tiltedWind_eq]
  ring

/-- The exact correction source is in $L^{4/3}$ on the reference square. -/
theorem example613LiftCorrectionSource_memLp (ε : ℝ) :
    MemLp (example613LiftCorrectionSource ε) pJump μ := by
  let : IsFiniteMeasure μ := (B).isFiniteMeasure_volume_restrict
  have hΔcont : ContinuousOn (Δ example613BoundaryLift) (S : Set V) := by
    intro x hx
    have he := (example613BoundaryLift_contDiffOn.contDiffAt ((S).isOpen.mem_nhds hx))
    have h := (he.fderiv_right (m := 1) (by decide)).fderiv_right (m := 0) (by decide)
    rw [show Δ example613BoundaryLift = fun y => ∑ i : Fin 2,
      fderiv ℝ (fderiv ℝ example613BoundaryLift) y (EuclideanSpace.single i 1)
        (EuclideanSpace.single i 1) from
      funext (EuclideanSpace.laplacian_eq_sum_fderiv_fderiv_single _)]
    simp only [Fin.sum_univ_two]
    apply ContinuousAt.continuousWithinAt
    exact ((h.continuousAt.clm_apply continuousAt_const).clm_apply continuousAt_const).add
      ((h.continuousAt.clm_apply continuousAt_const).clm_apply continuousAt_const)
  obtain ⟨M, hM⟩ := example613BoundaryLift_laplacian_bounded
  have hl : MemLp (Δ example613BoundaryLift) pJump μ :=
    MemLp.of_bound (hΔcont.aestronglyMeasurable (S).isOpen.measurableSet) M
      ((ae_restrict_mem (S).isOpen.measurableSet).mono fun x hx => by
        rw [Real.norm_eq_abs]
        exact hM x hx)
  have hc : MemLp (fun x => fderiv ℝ example613BoundaryLift x tiltedWind) pJump μ :=
    example613BoundaryLift_fderiv_memLp.continuousLinearMap_comp
      (ContinuousLinearMap.apply ℝ ℝ tiltedWind)
  exact (hl.const_mul ε).sub hc

private instance tiltedCorrection_one_le_four : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩

private theorem tiltedCorrection_p_cast : (↑(4 / 3 : ℝ≥0) : ℝ≥0∞) = pJump := by
  rw [ENNReal.coe_div (by norm_num : (3 : ℝ≥0) ≠ 0), ENNReal.coe_ofNat, ENNReal.coe_ofNat]

private instance tiltedCorrection_one_le_p : Fact (1 ≤ pJump) := ⟨by
  have h₀ : (1 : ℝ≥0) ≤ 4 / 3 := (le_div_iff₀ (by norm_num)).2 (by norm_num)
  have h := ENNReal.coe_le_coe.mpr h₀
  simpa only [ENNReal.coe_one, tiltedCorrection_p_cast] using h⟩

private instance tiltedCorrection_holder : ENNReal.HolderConjugate pJump 4 := ⟨by
  change pJump⁻¹ + (4 : ℝ≥0∞)⁻¹ = 1⁻¹
  have h := congrArg (fun x : ℝ≥0 => (x : ℝ≥0∞))
    (show (4 / 3 : ℝ≥0)⁻¹ + 4⁻¹ = 1⁻¹ by norm_num)
  simpa only [ENNReal.coe_add, ENNReal.coe_inv (by norm_num : (4 / 3 : ℝ≥0) ≠ 0),
    ENNReal.coe_inv (by norm_num : (4 : ℝ≥0) ≠ 0),
    ENNReal.coe_inv (by norm_num : (1 : ℝ≥0) ≠ 0), tiltedCorrection_p_cast,
    ENNReal.coe_ofNat, ENNReal.coe_one] using h⟩

private def tiltedL4Embedding : NavierStokesL4Embedding S :=
  .ofExtensionTwo (squareStokes_isSobolevExtensionDomainAll.isSobolevExtensionDomain 2)

/-- The correction source acts continuously on $H^1$ by the $L^{4/3}$ and
$L^4$ pairing. -/
def example613LiftCorrectionLoad (ε : ℝ) : H →L[ℝ] ℝ :=
  ((ContinuousLinearMap.mul ℝ ℝ).lpPairing μ pJump 4
    ((example613LiftCorrectionSource_memLp ε).toLp _)).comp tiltedL4Embedding.toL4

/-- The bounded load is integration against the physical correction source. -/
theorem example613LiftCorrectionLoad_apply (ε : ℝ) (v : H) :
    example613LiftCorrectionLoad ε v =
      ∫ x, example613LiftCorrectionSource ε x * fn v x ∂μ := by
  rw [example613LiftCorrectionLoad, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.lpPairing_eq_integral]
  exact integral_congr_ae
    (((example613LiftCorrectionSource_memLp ε).coeFn_toLp).mul (tiltedL4Embedding.ae_eq v))

private theorem example613_coercive {ε : ℝ} (hε : 0 < ε) :
    ∃ c > 0, ((convectionDiffusionForm S ε example613WindLp).restrict
      (poissonBoundaryTrace T univ).ker).IsCoerciveWith c := by
  have hΩ : Convex ℝ (S : Set V) :=
    ((convex_Ioo (-1 : ℝ) 1).linear_preimage (EuclideanSpace.proj 0).toLinearMap).inter
      ((convex_Ioo (-1 : ℝ) 1).linear_preimage (EuclideanSpace.proj 1).toLinearMap)
  have hExt := squareStokes_isSobolevExtensionDomainAll.isSobolevExtensionDomain 2
  have hd := hExt.hasSmoothDensity ENNReal.ofNat_ne_top
  have hc := SobolevEuclidean.isCompactEmbedding_toLp_self_of_isSobolevExtensionDomain
    (p := (2 : ℝ≥0)) hExt (B).isBounded.measure_lt_top.ne
  rw [toLpₗ_self] at hc
  have hσ : (B).σ univ ≠ 0 := (poiseuille_essential_pos.trans_le (measure_mono (subset_univ _))).ne'
  obtain ⟨C, hC, hP⟩ := proposition_1_6 T hσ hΩ.isPreconnected hc
  have hW : ContDiff ℝ 1 example_6_1_3.wind := contDiff_const
  have hdiv : EuclideanSpace.div example_6_1_3.wind =ᵐ[μ] 0 := by
    apply Eventually.of_forall
    intro x
    rw [show example_6_1_3.wind = fun _ => tiltedWind from rfl]
    simp [EuclideanSpace.div, fderiv_fun_const]
  have hN : ∀ᵐ x ∂(B).σ.restrict (frontier (S : Set V) \ (univ : Set V)),
      0 ≤ ⟪example_6_1_3.wind x, (B).ν x⟫_ℝ := by simp
  exact ⟨ε / C ^ 2, div_pos hε (sq_pos_of_pos hC),
    convectionDiffusion_isCoerciveWith T hd _ (hW.contDiffOn.contDiffOnClosure (S).isOpen)
      hdiv MeasurableSet.univ hN hε.le hC (fun v => (hP v v.property).2)⟩

/-- **Example 6.1.3** of [elman2014finite]. With its exact discontinuous
boundary lift, the physical equation has a unique finite-energy correction
with homogeneous Dirichlet trace. The integral equation uses the full
diffusion and the actual tilted wind. -/
theorem example613_existsUnique_weakCorrection {ε : ℝ} (hε : 0 < ε) :
    ∃! u : H, poissonBoundaryTrace T univ u = 0 ∧
      ∀ v : H, poissonBoundaryTrace T univ v = 0 →
        convectionDiffusionForm S ε example613WindLp u v =
          ∫ x, example613LiftCorrectionSource ε x * fn v x ∂μ := by
  obtain ⟨c, hc, he⟩ := example613_coercive hε
  have h := existsUnique_weakConvectionDiffusionSolution_of_coercive S
    (poissonBoundaryTrace T univ) 0 _ (example613LiftCorrectionLoad ε) hc he 0 (by simp)
  simpa only [IsWeakConvectionDiffusionSolutionForForm, example613LiftCorrectionLoad_apply]
    using h

end

end ElmanSilvesterWathen.Chapter06
