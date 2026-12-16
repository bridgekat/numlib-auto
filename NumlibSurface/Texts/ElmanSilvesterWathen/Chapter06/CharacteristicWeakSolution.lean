/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.PoiseuilleSquareTrace
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter06.BoundaryLayerCompatibility

/-!
# Elman, Silvester and Wathen, Chapter 6: Weak solution of the characteristic boundary layer example

This module accompanies Chapter 6 of [elman2014finite]. The top is natural. The essential part
carries the inflow and both side profiles.
-/

namespace ElmanSilvesterWathen.Chapter06

open Chapter01 Chapter03 EuclideanSpace Filter MeasureTheory Set SobolevMultiIndex
open scoped ContDiff ENNReal InnerProductSpace RealInnerProductSpace

noncomputable section

local notation "V" => FlowSpace 2
local notation "S" => squareStokesDomain
local notation "B" => squareStokesBoundaryData
local notation "T" => squareStokesTraceFamily
local notation "H" => SobolevEuclidean 2 1 2 S
local notation "W" => example_6_1_2_ifiss.wind

/-- The top is natural. The essential part carries the inflow and both side profiles. -/
def example612Essential : Set V := {x | x 1 ≠ 1}

/-- A global polynomial lift of the IFISS cubic and quadratic walls and the unit inlet. -/
def example612Lift (x : V) : ℝ :=
  ((1 - x 0) / 2) * ((1 - x 1) / 2) ^ 3 +
    ((1 + x 0) / 2) * ((1 - x 1) / 2) ^ 2

/-- The lift takes the prescribed values on the three essential faces. -/
theorem example612Lift_face_values (y : ℝ) :
    example612Lift (referenceSquareFacePoint .left y) =
        example_6_1_2_coefficients.left.eval y ∧
      example612Lift (referenceSquareFacePoint .right y) =
        example_6_1_2_coefficients.right.eval y ∧
      example612Lift (referenceSquareFacePoint .bottom y) = 1 := by
  obtain ⟨hl, hr⟩ := example_6_1_2_ifiss_boundary y
  have hbase : (1 - y) / 2 = 1 - (1 + y) / 2 := by ring
  constructor
  · rw [hl, ← hbase]
    norm_num [example612Lift, referenceSquareFacePoint]
  constructor
  · rw [hr, ← hbase]
    norm_num [example612Lift, referenceSquareFacePoint]
  · simp [example612Lift, referenceSquareFacePoint]
    ring

private theorem example612Lift_contDiff : ContDiff ℝ 1 example612Lift := by
  unfold example612Lift
  fun_prop

private theorem example612Wind_eq :
    W = fun x : V => (1 + (x 0 + 1) ^ 2 / 4) • EuclideanSpace.single 1 1 := by
  funext x
  ext i
  fin_cases i <;> simp [example_6_1_2_ifiss, example_6_1_2]

private theorem example612Wind_contDiff : ContDiff ℝ 1 W := by
  rw [example612Wind_eq]
  fun_prop

/-- The vertical IFISS wind is exactly divergence-free on the whole plane. -/
theorem example612Wind_div (x : V) : EuclideanSpace.div W x = 0 := by
  let p : V →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hd := (((p.hasFDerivAt (x := x)).add_const (1 : ℝ)).pow 2).mul_const (4⁻¹ : ℝ)
  have hw := hd.const_add (1 : ℝ)
  have hu : (fun y : V => 1 + (y 0 + 1) ^ 2 / 4) = fun y => 1 + (p y + 1) ^ 2 * 4⁻¹ := by
    funext y
    rw [div_eq_mul_inv]
    rfl
  have hdiff : DifferentiableAt ℝ (fun y : V => 1 + (y 0 + 1) ^ 2 / 4) x := by
    rw [hu]; exact hw.differentiableAt
  have key := EuclideanSpace.div_const_smul_single hdiff 1
  beta_reduce at key
  rw [example612Wind_eq, key, hu, hw.fderiv]
  simp [p]

private theorem example612Essential_measurable : MeasurableSet example612Essential :=
  (measurableSet_eq_fun (EuclideanSpace.proj 1).continuous.measurable measurable_const).compl

private theorem example612Essential_ne_zero : (B).σ example612Essential ≠ 0 := by
  let line (t : ℝ) : V := planeVector t (-1)
  let μ : Measure ℝ := volume.restrict (Ioo (-1 : ℝ) 1)
  have hm : Measurable line := by
    apply Continuous.measurable
    unfold line planeVector
    fun_prop
  have hpre : line ⁻¹' example612Essential = univ := by
    ext t
    norm_num [line, example612Essential, planeVector]
  have hb : μ.map line example612Essential = 2 := by
    rw [Measure.map_apply hm example612Essential_measurable, hpre, Measure.restrict_apply_univ,
      Real.volume_Ioo]
    norm_num
  have hle : μ.map line example612Essential ≤ (B).σ example612Essential := by
    change _ ≤ squareStokesArclength _
    rw [squareStokesArclength, add_apply]
    exact (le_add_of_nonneg_left bot_le).trans (le_add_of_nonneg_right bot_le)
  rw [hb] at hle
  exact (lt_of_lt_of_le (show (0 : ℝ≥0∞) < 2 by norm_num) hle).ne'

private theorem example612Wind_inflow (x : V) (hx : ⟪W x, (B).ν x⟫_ℝ < 0) :
    x ∈ example612Essential := by
  change x 1 ≠ 1
  intro ht
  have he : (B).ν x = EuclideanSpace.single 1 1 := by
    simp [squareStokesBoundaryData, squareStokesNormal, ht]
  rw [he, example612Wind_eq, EuclideanSpace.inner_single_right] at hx
  have hp : 0 < 1 + (x 0 + 1) ^ 2 / 4 := by positivity
  simpa using (not_lt_of_ge hp.le) (by simpa using hx)

/-- The bounded wind in the physical weak form of Example 6.1.2. -/
def example612WindLp : Lp V ⊤ (volume.restrict (S : Set V)) :=
  closureWindLp B example612Wind_contDiff.continuous.continuousOn

/-- The physical wind representative agrees almost everywhere with the prescribed IFISS field. -/
theorem example612WindLp_ae_eq :
    (example612WindLp : V → V) =ᵐ[volume.restrict (S : Set V)] W :=
  coeFn_closureWindLp B example612Wind_contDiff.continuous.continuousOn

/-- The physical advection–diffusion form is coercive on the mixed test space. -/
theorem example612_convectionDiffusion_coercive {ε : ℝ} (hε : 0 < ε) :
    ∃ γ > 0, ((convectionDiffusionForm S ε example612WindLp).restrict
      (poissonBoundaryTrace T example612Essential).ker).IsCoerciveWith γ := by
  have hΩ : Convex ℝ (S : Set V) :=
    ((convex_Ioo (-1 : ℝ) 1).linear_preimage (EuclideanSpace.proj 0).toLinearMap).inter
      ((convex_Ioo (-1 : ℝ) 1).linear_preimage (EuclideanSpace.proj 1).toLinearMap)
  have hExt := squareStokes_isSobolevExtensionDomainAll.isSobolevExtensionDomain 2
  have hd := hExt.hasSmoothDensity ENNReal.ofNat_ne_top
  have hc := SobolevEuclidean.isCompactEmbedding_toLp_self_of_isSobolevExtensionDomain
    (p := (2 : NNReal)) hExt (B).isBounded.measure_lt_top.ne
  rw [toLpₗ_self] at hc
  have hW := example612Wind_contDiff.contDiffOn.contDiffOnClosure (S).isOpen
  have hN : ∀ᵐ x ∂(B).σ.restrict (frontier (S : Set V) \ example612Essential),
      0 ≤ ⟪W x, (B).ν x⟫_ℝ :=
    normalWind_nonneg_neumann_of_inflow example612Essential_measurable
      (.of_forall example612Wind_inflow)
  obtain ⟨C, hC, hP⟩ := proposition_1_6 T example612Essential_ne_zero hΩ.isPreconnected hc
  exact ⟨ε / C ^ 2, div_pos hε (sq_pos_of_pos hC),
    convectionDiffusion_isCoerciveWith T hd _ hW (.of_forall example612Wind_div)
      example612Essential_measurable hN hε.le hC (fun v => (hP v v.property).2)⟩

/-- **Example 6.1.2** of [elman2014finite]. For every positive diffusivity,
the exact IFISS wind and polynomial wall data give a unique physical weak solution.
The body source and top normal diffusive flux both vanish. -/
theorem example612_existsUnique_weak_solution {ε : ℝ} (hε : 0 < ε) :
    ∃ gD : Lp ℝ 2 ((B).σ.restrict example612Essential),
      ((gD : V → ℝ) =ᵐ[(B).σ.restrict example612Essential] example612Lift) ∧
      ∃! u : H,
        IsWeakConvectionDiffusionSolution S T example612Essential ε example612WindLp gD 0 0 u := by
  obtain ⟨γ, hγ, hc⟩ := example612_convectionDiffusion_coercive hε
  have hL := example612Lift_contDiff.contDiffOn.contDiffOnClosure (S).isOpen
  obtain ⟨lift, hlift⟩ := (hL.memSobolevMultiIndex_of_isBounded
    S (B).isBounded 2).exists_sobolevMultiIndex
  let gD := poissonBoundaryTrace T example612Essential lift
  have htrace := (T).traceL_ae_eq 2 ENNReal.ofNat_ne_top lift example612Lift hlift
    example612Lift_contDiff.continuous.continuousOn
  exact ⟨gD, (poissonBoundaryTrace_ae_eq T example612Essential lift).trans
      (ae_restrict_of_ae htrace),
    existsUnique_weakConvectionDiffusionSolution_of_coercive S
      (poissonBoundaryTrace T example612Essential) gD _ _ hγ hc lift rfl⟩

end

end ElmanSilvesterWathen.Chapter06
