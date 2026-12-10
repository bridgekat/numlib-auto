/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter06.MixedWeakComparison
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter06.ObliqueDirichletJumpLift
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter08.Section02

/-!
# Elman, Silvester and Wathen, Chapter 6: Finite-energy correction for the tilted jump problem

This module accompanies Chapter 6 of [elman2014finite]. The wind in the tilted weak problem is the
bounded constant IFISS field.
-/

namespace ElmanSilvesterWathen.Chapter06

open Chapter01 Chapter03 Chapter08 EuclideanSpace Filter InnerProductSpace MeasureTheory Set
open SobolevMultiIndex
open scoped ContDiff ENNReal InnerProductSpace Laplacian NNReal RealInnerProductSpace Topology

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

private def regularizedCorrectionSource (ε δ : ℝ) (x : V) : ℝ :=
  ε * Δ (example613RegularizedLift δ) x - fderiv ℝ (example613RegularizedLift δ) x tiltedWind

private theorem regularizedCorrectionSource_zero (ε : ℝ) :
    regularizedCorrectionSource ε 0 = example613LiftCorrectionSource ε := by
  unfold regularizedCorrectionSource example613LiftCorrectionSource
  rw [example613RegularizedLift_zero]

private theorem regularizedCorrectionSource_continuousOn (ε : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ContinuousOn (regularizedCorrectionSource ε δ) (closure (S : Set V)) := by
  intro x hx
  have h := example613RegularizedLift_contDiffAt hδ hx
  have h₁ := h.fderiv_right (m := 1) (by decide)
  have h₂ := h₁.fderiv_right (m := 0) (by decide)
  have hl : ContinuousAt (Δ (example613RegularizedLift δ)) x := by
    rw [show Δ (example613RegularizedLift δ) = fun y => ∑ i : Fin 2,
      fderiv ℝ (fderiv ℝ (example613RegularizedLift δ)) y (EuclideanSpace.single i 1)
        (EuclideanSpace.single i 1) from
      funext (EuclideanSpace.laplacian_eq_sum_fderiv_fderiv_single _)]
    simp only [Fin.sum_univ_two]
    exact
      ((h₂.continuousAt.clm_apply (continuousAt_const (y := EuclideanSpace.single 0 1))).clm_apply
        (continuousAt_const (y := EuclideanSpace.single 0 1))).add
      ((h₂.continuousAt.clm_apply (continuousAt_const (y := EuclideanSpace.single 1 1))).clm_apply
        (continuousAt_const (y := EuclideanSpace.single 1 1)))
  exact ((hl.const_mul ε).sub
    (h₁.continuousAt.clm_apply (continuousAt_const (y := tiltedWind)))).continuousWithinAt

private theorem regularizedCorrectionSource_majorant (ε : ℝ) :
    ∃ r : V → ℝ, MemLp r pJump μ ∧
      ∀ δ ∈ Icc (0 : ℝ) 1, ∀ x ∈ (S : Set V), ‖regularizedCorrectionSource ε δ x‖ ≤ ‖r x‖ := by
  let : IsFiniteMeasure μ := (B).isFiniteMeasure_volume_restrict
  obtain ⟨M, hM⟩ := example613RegularizedLift_laplacian_uniform
  obtain ⟨G, hG, hgrad⟩ := example613RegularizedLift_fderiv_majorant
  refine ⟨fun x => |ε| * M + ‖tiltedWind‖ * G x,
    (memLp_const (|ε| * M)).add (hG.const_mul ‖tiltedWind‖), ?_⟩
  intro δ hδ x hx
  have hz := (fderiv ℝ (example613RegularizedLift δ) x).le_opNorm tiltedWind
  calc
    ‖regularizedCorrectionSource ε δ x‖ ≤
        ‖ε * Δ (example613RegularizedLift δ) x‖ +
          ‖fderiv ℝ (example613RegularizedLift δ) x tiltedWind‖ := norm_sub_le _ _
    _ ≤ |ε| * M + ‖tiltedWind‖ * G x := by
      rw [norm_mul, Real.norm_eq_abs ε, Real.norm_eq_abs]
      exact add_le_add (mul_le_mul_of_nonneg_left (hM δ hδ x hx) (abs_nonneg ε))
        (hz.trans (by
          rw [mul_comm ‖tiltedWind‖]
          exact mul_le_mul_of_nonneg_right (hgrad δ hδ.1 x hx) (norm_nonneg tiltedWind)))
    _ ≤ _ := Real.le_norm_self _

private theorem regularizedCorrectionSource_memLp (ε : ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hδ' : δ ≤ 1) : MemLp (regularizedCorrectionSource ε δ) pJump μ := by
  obtain ⟨r, hr, hr'⟩ := regularizedCorrectionSource_majorant ε
  have hs := (S).isOpen.measurableSet
  exact hr.of_le (((regularizedCorrectionSource_continuousOn ε hδ).mono
    subset_closure).aestronglyMeasurable hs)
    ((ae_restrict_mem hs).mono (hr' δ ⟨hδ.le, hδ'⟩))

private theorem tendsto_Lp_of_dominated_pointwise {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {f : ℕ → V → ℝ} {g r : V → ℝ} (hf : ∀ n, MemLp (f n) p μ)
    (hg : MemLp g p μ) (hr : MemLp r p μ)
    (hbound : ∀ n, ∀ᵐ x ∂μ, ‖f n x‖ ≤ ‖r x‖ ∧ ‖g x‖ ≤ ‖r x‖)
    (hpt : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (g x))) :
    Tendsto (fun n => (hf n).toLp (f n)) atTop (𝓝 (hg.toLp g)) := by
  refine (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' f hf g hg).2 ?_
  have hp₀ : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hpR : 0 < p.toReal := ENNReal.toReal_pos hp₀ hp
  let F (n : ℕ) (x : V) := ‖f n x - g x‖ₑ ^ p.toReal
  let R (x : V) := ‖2 * r x‖ₑ ^ p.toReal
  have hR : MemLp (fun x => 2 * r x) p μ := hr.const_mul 2
  have hD : Tendsto (fun n => ∫⁻ x, F n x ∂μ) atTop (𝓝 0) := by
    rw [← (show ∫⁻ (_ : V), (0 : ℝ≥0∞) ∂μ = 0 from lintegral_zero)]
    apply tendsto_lintegral_of_dominated_convergence' R
    · intro n
      exact ENNReal.continuous_rpow_const.measurable.comp_aemeasurable
        ((hf n).sub hg).aestronglyMeasurable.aemeasurable.enorm
    · intro n
      filter_upwards [hbound n] with x hx
      apply ENNReal.rpow_le_rpow _ hpR.le
      have hle : ‖f n x - g x‖ ≤ ‖2 * r x‖ := by
        rw [norm_mul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), two_mul]
        exact (norm_sub_le _ _).trans (add_le_add hx.1 hx.2)
      change (↑‖f n x - g x‖₊ : ℝ≥0∞) ≤ ↑‖2 * r x‖₊
      exact ENNReal.coe_le_coe.mpr hle
    · exact (lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top hp₀ hp hR.eLpNorm_lt_top).ne
    · filter_upwards [hpt] with x hx
      have hv : Tendsto (fun n => f n x - g x) atTop (𝓝 (0 : ℝ)) := by
        have hc : Tendsto (fun _ : ℕ => g x) atTop (𝓝 (g x)) := tendsto_const_nhds
        simpa only [sub_self] using hx.sub hc
      have he : Tendsto (fun n => ‖f n x - g x‖ₑ) atTop (𝓝 0) := by
        simpa only [enorm_zero] using hv.enorm
      simpa only [F, ENNReal.zero_rpow_of_pos hpR] using he.ennrpow_const p.toReal
  have hEq (n : ℕ) : eLpNorm (f n - g) p μ = (∫⁻ x, F n x ∂μ) ^ (1 / p.toReal) :=
    eLpNorm_eq_lintegral_rpow_enorm_toReal hp₀ hp ((hf n).sub hg).aestronglyMeasurable
  simp_rw [hEq]
  simpa only [F, ENNReal.zero_rpow_of_pos (one_div_pos.mpr hpR)] using
    hD.ennrpow_const (1 / p.toReal)

private def jumpDisplacement (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

private theorem jumpDisplacement_pos (n : ℕ) : 0 < jumpDisplacement n :=
  one_div_pos.mpr (by positivity)

private theorem jumpDisplacement_le_one (n : ℕ) : jumpDisplacement n ≤ 1 := by
  unfold jumpDisplacement
  exact (div_le_one (by positivity)).2 (le_add_of_nonneg_left (Nat.cast_nonneg n))

private theorem jumpDisplacement_tendsto : Tendsto jumpDisplacement atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

private theorem regularizedCorrectionSource_tendsto (ε : ℝ) :
    Tendsto (fun n => (regularizedCorrectionSource_memLp ε (jumpDisplacement_pos n)
      (jumpDisplacement_le_one n)).toLp (regularizedCorrectionSource ε (jumpDisplacement n)))
      atTop (𝓝 ((example613LiftCorrectionSource_memLp ε).toLp
        (example613LiftCorrectionSource ε))) := by
  obtain ⟨r, hr, hr'⟩ := regularizedCorrectionSource_majorant ε
  have hs : ∀ᵐ x ∂μ, x ∈ (S : Set V) := ae_restrict_mem (S).isOpen.measurableSet
  refine tendsto_Lp_of_dominated_pointwise (by finiteness) _ _ hr (fun n => hs.mono ?_) (hs.mono ?_)
  · intro x hx
    rw [← regularizedCorrectionSource_zero]
    exact ⟨hr' _ ⟨(jumpDisplacement_pos n).le, jumpDisplacement_le_one n⟩ x hx,
      hr' 0 ⟨le_rfl, zero_le_one⟩ x hx⟩
  · intro x hx
    obtain ⟨_, h₁, h₂⟩ := example613RegularizedLift_tendsto hx
    exact ((h₂.comp jumpDisplacement_tendsto).const_mul ε).sub
      (((ContinuousLinearMap.apply ℝ ℝ tiltedWind).continuous.tendsto _).comp
        (h₁.comp jumpDisplacement_tendsto))

private theorem regularizedLift_boundary_bounds {δ : ℝ} (hδ : 0 < δ) {x : V}
    (hx : x ∈ frontier (S : Set V)) : example613RegularizedLift δ x ∈ Icc (0 : ℝ) 1 := by
  rw [(S).isOpen.frontier_eq] at hx
  obtain ⟨h₀, h₁⟩ := (mem_closure_squareDomain_iff x).mp hx.1
  have he : x 1 = -1 ∨ x 1 = 1 ∨ x 0 = -1 ∨ x 0 = 1 := by
    by_contra! h
    exact hx.2 ⟨⟨lt_of_le_of_ne h₀.1 h.2.2.1.symm, lt_of_le_of_ne h₀.2 h.2.2.2⟩,
      ⟨lt_of_le_of_ne h₁.1 h.1.symm, lt_of_le_of_ne h₁.2 h.2.1⟩⟩
  rcases he with hb | ht | hl | hr
  · have heq : referenceSquareFacePoint .bottom (x 0) = x := by
      ext i
      fin_cases i <;> simp [referenceSquareFacePoint, hb]
    exact heq ▸ example613RegularizedLift_boundary_mem_Icc hδ h₀ .bottom
  · have heq : referenceSquareFacePoint .top (x 0) = x := by
      ext i
      fin_cases i <;> simp [referenceSquareFacePoint, ht]
    exact heq ▸ example613RegularizedLift_boundary_mem_Icc hδ h₀ .top
  · have heq : referenceSquareFacePoint .left (x 1) = x := by
      ext i
      fin_cases i <;> simp [referenceSquareFacePoint, hl]
    exact heq ▸ example613RegularizedLift_boundary_mem_Icc hδ h₁ .left
  · have heq : referenceSquareFacePoint .right (x 1) = x := by
      ext i
      fin_cases i <;> simp [referenceSquareFacePoint, hr]
    exact heq ▸ example613RegularizedLift_boundary_mem_Icc hδ h₁ .right

private theorem squareContinuousOn_memLp {f : V → ℝ}
    (hf : ContinuousOn f (closure (S : Set V))) :
    MemLp f 2 μ := by
  let : IsFiniteMeasure μ := (B).isFiniteMeasure_volume_restrict
  have hK := (B).isBounded.isCompact_closure
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hf
  have hs := (S).isOpen.measurableSet
  exact MemLp.of_bound ((hf.mono subset_closure).aestronglyMeasurable hs) C
    ((ae_restrict_mem hs).mono fun x hx => hC x (subset_closure hx))

private theorem smoothSquare_dirichlet_form (ε : ℝ) {F : V → ℝ}
    (hF : ContDiffOnClosure ℝ 2 F (S : Set V))
    (hfc : ContinuousOn F (closure (S : Set V)))
    (hfd : ContinuousOn (fderiv ℝ F) (closure (S : Set V)))
    (hQ : ContinuousOn (fun x => -ε * Δ F x + fderiv ℝ F x tiltedWind)
      (closure (S : Set V))) :
    ∃ w : H,
      fn w =ᵐ[μ] F ∧ ((T).traceL 2 ENNReal.ofNat_ne_top w : V → ℝ) =ᵐ[(B).σ] F ∧
      ∀ v : H, poissonBoundaryTrace T univ v = 0 →
        convectionDiffusionForm S ε example613WindLp w v =
          ∫ x, (-ε * Δ F x + fderiv ℝ F x tiltedWind) * fn v x ∂μ := by
  let q : V → ℝ := fun x => -ε * Δ F x + fderiv ℝ F x tiltedWind
  let hq : MemLp q 2 μ := squareContinuousOn_memLp hQ
  have hg := ((B).memLp_of_continuousOn hfc 2).restrict (univ : Set V)
  have hW : ContinuousOn example_6_1_3.wind (closure (S : Set V)) := continuousOn_const
  have hq' : (hq.toLp q : V → ℝ) =ᵐ[μ]
      fun x => -ε * Δ F x + ⟪example_6_1_3.wind x, gradient F x⟫_ℝ := by
    refine hq.coeFn_toLp.trans (.of_forall fun x => ?_)
    change q x = -ε * Δ F x + ⟪example_6_1_3.wind x, gradient F x⟫_ℝ
    rw [tiltedWind_eq, real_inner_comm, inner_gradient_left]
  obtain ⟨w, hw, hweak⟩ := weakConvectionDiffusionOfClassical T MeasurableSet.univ
    ε hW hfc hF hfd (fun _ _ => rfl) (gD := hg.toLp F) (gN := 0) (f := hq.toLp q)
      hg.coeFn_toLp (by simp [Filter.EventuallyEq]) hq'
  refine ⟨w, hw, (T).traceL_ae_eq 2 ENNReal.ofNat_ne_top w F hw hfc, ?_⟩
  intro v hv
  have he := hweak.2 v hv
  change convectionDiffusionForm S ε example613WindLp w v =
    convectionDiffusionLoad S ε (poissonBoundaryTrace T (frontier (S : Set V) \ univ))
      (hq.toLp q) 0 v at he
  rw [he, convectionDiffusionLoad_apply, inner_zero_left, mul_zero, add_zero,
    L2.inner_eq_integral_mul]
  exact integral_congr_ae (hq.coeFn_toLp.mul (.refl _ _))

private theorem regularizedLift_dirichlet_form (ε : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ w : H, fn w =ᵐ[μ] example613RegularizedLift δ ∧
      ((T).traceL 2 ENNReal.ofNat_ne_top w : V → ℝ) =ᵐ[(B).σ] example613RegularizedLift δ ∧
      ∀ v : H, poissonBoundaryTrace T univ v = 0 →
        convectionDiffusionForm S ε example613WindLp w v =
          -(∫ x, regularizedCorrectionSource ε δ x * fn v x ∂μ) := by
  have hDc := example613RegularizedLift_contDiffOnClosure hδ
  have hF : ContinuousOn (example613RegularizedLift δ) (closure (S : Set V)) :=
    fun _ hx => (example613RegularizedLift_contDiffAt hδ hx).continuousAt.continuousWithinAt
  have hD : ContinuousOn (fderiv ℝ (example613RegularizedLift δ)) (closure (S : Set V)) :=
    fun _ hx => ((example613RegularizedLift_contDiffAt hδ hx).fderiv_right
      (m := 1) (by decide)).continuousAt.continuousWithinAt
  have hq (x : V) : -ε * Δ (example613RegularizedLift δ) x +
      fderiv ℝ (example613RegularizedLift δ) x tiltedWind = -regularizedCorrectionSource ε δ x := by
    unfold regularizedCorrectionSource
    ring
  have hQc := (regularizedCorrectionSource_continuousOn ε hδ).neg.congr (fun x _ => hq x)
  obtain ⟨w, hw, ht, he⟩ := smoothSquare_dirichlet_form ε hDc hF hD hQc
  refine ⟨w, hw, ht, fun v hv => (he v hv).trans ?_⟩
  rw [← integral_neg]
  apply integral_congr_ae
  exact .of_forall fun x =>
    (congrArg (fun r => r * fn v x) (hq x)).trans (neg_mul _ _)

private theorem constantOne_dirichlet_form (ε : ℝ) :
    ∃ one : H, fn one =ᵐ[μ] (fun _ => 1) ∧
      ((T).traceL 2 ENNReal.ofNat_ne_top one : V → ℝ) =ᵐ[(B).σ] (fun _ => 1) ∧
      ∀ v : H, poissonBoundaryTrace T univ v = 0 →
        convectionDiffusionForm S ε example613WindLp one v = 0 := by
  let one : V → ℝ := fun _ => 1
  have hD : ContDiff ℝ 2 one := contDiff_const
  have hd : fderiv ℝ one = 0 := by ext x y; simp [one]
  have hl : Δ one = 0 := by ext x; simp [one]
  obtain ⟨u, hu, ht, he⟩ := smoothSquare_dirichlet_form ε
    (hD.contDiffOn.contDiffOnClosure (S).isOpen) hD.continuous.continuousOn
    (hd ▸ continuousOn_const)
    (by rw [hd, hl]; simp only [Pi.zero_apply, mul_zero, zero_apply, add_zero]
        exact continuousOn_const)
  exact ⟨u, hu, ht, fun v hv => by
    simp only [he v hv, hd, hl, Pi.zero_apply, zero_apply, mul_zero,
      add_zero, zero_mul, integral_zero]⟩

private theorem tiltedWeakSolution_mem_Icc {ε : ℝ} (hε : 0 < ε) (u : H)
    (hΓ : ∀ᵐ x ∂(B).σ, (T).traceL 2 ENNReal.ofNat_ne_top u x ∈ Icc (0 : ℝ) 1)
    (hu : ∀ v : H, poissonBoundaryTrace T univ v = 0 →
      convectionDiffusionForm S ε example613WindLp u v = 0) :
    ∀ᵐ x ∂μ, fn u x ∈ Icc (0 : ℝ) 1 := by
  let γ := (T).traceL 2 ENNReal.ofNat_ne_top
  obtain ⟨c, hc, ha⟩ := example613_coercive hε
  have hd := (squareStokes_isSobolevExtensionDomainAll.isSobolevExtensionDomain 2).hasSmoothDensity
    ENNReal.ofNat_ne_top
  have lowerTrace : ∀ᵐ x ∂(B).σ.restrict univ, γ (-u) x ≤ 0 := by
    rw [Measure.restrict_univ]
    have hn : (γ (-u) : V → ℝ) =ᵐ[(B).σ] -⇑(γ u) := by
      rw [map_neg]
      exact Lp.coeFn_neg _
    filter_upwards [hΓ, hn] with x hx he
    exact he ▸ neg_nonpos.mpr hx.1
  have hn := convectionDiffusion_nonpos_of_weak_subsolution T hd ε _ hc ha
    (-u) lowerTrace (fun v hv _ => by rw [map_neg, neg_apply, hu v hv, neg_zero])
  obtain ⟨one, ho, ht, h1⟩ := constantOne_dirichlet_form ε
  have upperTrace : ∀ᵐ x ∂(B).σ.restrict univ, γ (u - one) x ≤ 0 := by
    rw [Measure.restrict_univ]
    have hs : (γ (u - one) : V → ℝ) =ᵐ[(B).σ] ⇑(γ u) - ⇑(γ one) := by
      rw [map_sub]
      exact Lp.coeFn_sub _ _
    filter_upwards [hΓ, ht, hs] with x hx ht' hs'
    rw [hs', Pi.sub_apply, ht']
    exact sub_nonpos.mpr hx.2
  have hp := convectionDiffusion_nonpos_of_weak_subsolution T hd ε _ hc ha
    (u - one) upperTrace (fun v hv _ => by rw [map_sub, sub_apply, hu v hv, h1 v hv, sub_self])
  filter_upwards [hn, hp, fn_neg u, fn_sub u one, ho] with x hn' hp' he₁ he₂ he₃
  rw [he₁, Pi.neg_apply] at hn'
  rw [he₂, Pi.sub_apply, he₃] at hp'
  exact ⟨neg_nonpos.mp hn', sub_nonpos.mp hp'⟩

private abbrev TiltedTraceKernel :=
  (poissonBoundaryTrace T (univ : Set V)).ker

private def tiltedCorrectionLoadMap :
    Lp ℝ pJump μ →L[ℝ] TiltedTraceKernel →L[ℝ] ℝ :=
  (ContinuousLinearMap.precomp ℝ
    (tiltedL4Embedding.toL4.comp (poissonBoundaryTrace T (univ : Set V)).ker.subtypeL)).comp
      ((ContinuousLinearMap.mul ℝ ℝ).lpPairing μ pJump 4)

private theorem tiltedCorrectionLoadMap_apply {r : V → ℝ} (hr : MemLp r pJump μ)
    (v : TiltedTraceKernel) :
    tiltedCorrectionLoadMap (hr.toLp r) v = ∫ x, r x * fn (v : H) x ∂μ := by
  change (ContinuousLinearMap.mul ℝ ℝ).lpPairing μ pJump 4 (hr.toLp r)
    (tiltedL4Embedding.toL4 (v : H)) = _
  rw [ContinuousLinearMap.lpPairing_eq_integral]
  exact integral_congr_ae (hr.coeFn_toLp.mul (tiltedL4Embedding.ae_eq _))

set_option maxHeartbeats 1000000 in
-- Coercivity is transferred through the Riesz map of the full trace kernel.
private theorem exists_continuousTiltedCorrection {ε : ℝ} (hε : 0 < ε) :
    ∃ solve : Lp ℝ pJump μ → H, Continuous solve ∧
      (∀ f, poissonBoundaryTrace T univ (solve f) = 0) ∧
      ∀ (f : Lp ℝ pJump μ) (v : TiltedTraceKernel),
        convectionDiffusionForm S ε example613WindLp (solve f) v =
          tiltedCorrectionLoadMap f v := by
  obtain ⟨c, hc, ha⟩ := example613_coercive hε
  let a := (convectionDiffusionForm S ε example613WindLp).restrict TiltedTraceKernel
  obtain ⟨e, he, -⟩ := ContinuousLinearMap.exists_equiv_of_isCoerciveWith hc
    ((a.isCoerciveWith_iff_toOperator c).mp ha)
  let repr : (TiltedTraceKernel →L[ℝ] ℝ) → TiltedTraceKernel :=
    (InnerProductSpace.toDual ℝ TiltedTraceKernel).symm
  let solve (f : Lp ℝ pJump μ) : TiltedTraceKernel := e.symm (repr (tiltedCorrectionLoadMap f))
  have hR : Continuous repr := (InnerProductSpace.toDual ℝ TiltedTraceKernel).symm.continuous
  have hs : Continuous solve := e.symm.continuous.comp
    (hR.comp tiltedCorrectionLoadMap.continuous)
  refine ⟨fun f => (solve f : H), continuous_subtype_val.comp hs,
    fun f => (solve f).property, fun f v => ?_⟩
  change a (solve f) v = _
  have hE (v : TiltedTraceKernel) : a.toOperator v = e v := DFunLike.congr_fun he.symm v
  rw [← a.inner_toOperator, hE]
  change ⟪e (e.symm (repr (tiltedCorrectionLoadMap f))), v⟫_ℝ = _
  rw [e.apply_symm_apply]
  exact SesqForm.inner_rieszRep _ _

private theorem regularizedTiltedTotal_mem_Icc {ε : ℝ} (hε : 0 < ε) {δ : ℝ}
    (hδ : 0 < δ) (u : H) (hu : poissonBoundaryTrace T univ u = 0)
    (he : ∀ v : H, poissonBoundaryTrace T univ v = 0 →
      convectionDiffusionForm S ε example613WindLp u v =
        ∫ x, regularizedCorrectionSource ε δ x * fn v x ∂μ) :
    ∀ᵐ x ∂μ, example613RegularizedLift δ x + fn u x ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨w, hw, ht, hg⟩ := regularizedLift_dirichlet_form ε hδ
  let γ := (T).traceL 2 ENNReal.ofNat_ne_top
  have hz : (γ u : V → ℝ) =ᵐ[(B).σ] 0 := by
    have hi := (poissonBoundaryTrace_ae_eq T (univ : Set V) u).symm.trans
      (Lp.eq_zero_iff_ae_eq_zero.mp hu)
    simpa only [Measure.restrict_univ] using hi
  have hsum : (γ (w + u) : V → ℝ) =ᵐ[(B).σ] ⇑(γ w) + ⇑(γ u) := by
    rw [map_add]
    exact Lp.coeFn_add _ _
  have htr : ∀ᵐ x ∂(B).σ, γ (w + u) x ∈ Icc (0 : ℝ) 1 := by
    filter_upwards [(B).ae_mem_frontier, ht, hz, hsum] with x hx ht' hz' hs
    rw [hs, Pi.add_apply, ht', hz', Pi.zero_apply, add_zero]
    exact regularizedLift_boundary_bounds hδ hx
  have hsol : ∀ v : H, poissonBoundaryTrace T univ v = 0 →
      convectionDiffusionForm S ε example613WindLp (w + u) v = 0 := by
    intro v hv
    rw [map_add, add_apply, hg v hv, he v hv, neg_add_cancel]
  filter_upwards [tiltedWeakSolution_mem_Icc hε (w + u) htr hsol, fn_add w u, hw] with x h₁ h₂ h₃
  simpa only [h₂, Pi.add_apply, h₃] using h₁

set_option maxHeartbeats 1400000 in
-- The proof passes through the fully assembled Sobolev kernel and its $L^2$ representatives.
/-- The total field with its exact singular Dirichlet lift obeys the maximum
principle, as the limit of problems with displaced boundary poles. -/
theorem example613TotalField_mem_Icc_ae {ε : ℝ} (hε : 0 < ε) {u : H}
    (hu : poissonBoundaryTrace T univ u = 0)
    (he : ∀ v : H, poissonBoundaryTrace T univ v = 0 →
      convectionDiffusionForm S ε example613WindLp u v =
        ∫ x, example613LiftCorrectionSource ε x * fn v x ∂μ) :
    ∀ᵐ x ∂μ, example613BoundaryLift x + fn u x ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨solve, hSolve, htrace, hform⟩ := exists_continuousTiltedCorrection hε
  let f (n : ℕ) := (regularizedCorrectionSource_memLp ε (jumpDisplacement_pos n)
    (jumpDisplacement_le_one n)).toLp (regularizedCorrectionSource ε (jumpDisplacement n))
  let g := (example613LiftCorrectionSource_memLp ε).toLp (example613LiftCorrectionSource ε)
  have hg : solve g = u := by
    apply (example613_existsUnique_weakCorrection hε).unique
    · refine ⟨htrace _, fun v hv => ?_⟩
      exact (hform g (⟨v, hv⟩ : TiltedTraceKernel)).trans
        (tiltedCorrectionLoadMap_apply (example613LiftCorrectionSource_memLp ε) ⟨v, hv⟩)
    · exact ⟨hu, he⟩
  let U (n : ℕ) := solve (f n)
  have hU : Tendsto U atTop (𝓝 u) := by
    rw [← hg]
    exact (hSolve.tendsto g).comp (regularizedCorrectionSource_tendsto ε)
  have huB (n : ℕ) : ∀ᵐ x ∂μ, example613RegularizedLift (jumpDisplacement n) x +
      fn (U n) x ∈ Icc (0 : ℝ) 1 := by
    refine regularizedTiltedTotal_mem_Icc hε (jumpDisplacement_pos n) (U n)
      (htrace _) (fun v hv => ?_)
    exact (hform (f n) (⟨v, hv⟩ : TiltedTraceKernel)).trans
      (tiltedCorrectionLoadMap_apply (regularizedCorrectionSource_memLp ε
        (jumpDisplacement_pos n) (jumpDisplacement_le_one n)) ⟨v, hv⟩)
  obtain ⟨seq, hseq, -, -, hconv, -⟩ := exists_subseq_tendsto_ae_ae_le_of_tendsto_eLpNorm
    (fun n => SobolevMultiIndex.memLp (U n)) (SobolevMultiIndex.memLp u)
    (SobolevMultiIndex.tendsto_eLpNorm_fn_sub hU)
  filter_upwards [hconv, ae_all_iff.mpr huB,
    ae_restrict_mem (S).isOpen.measurableSet] with x hx hxB hxS
  have hl := (example613RegularizedLift_tendsto hxS).1.comp
    (jumpDisplacement_tendsto.comp hseq.tendsto_atTop)
  exact isClosed_Icc.mem_of_tendsto (hl.add hx) (.of_forall fun n => hxB (seq n))

end

end ElmanSilvesterWathen.Chapter06
