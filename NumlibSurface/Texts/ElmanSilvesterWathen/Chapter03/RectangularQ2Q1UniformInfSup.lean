/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.MacroelementPressureSplit
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.RectangularQ2Q1AssembledTests
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.RectangularDiscontinuousGeneralGrid
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.ProjectionStokesStability

/-!
# Elman, Silvester and Wathen, Chapter 3: Uniform Taylor–Hood stability on fitted rectangular grids

Center and tangential midpoint tests bound the fluctuations from cell constants. The bounded-overlap
family of interior incidences can cover every cell even on meshes which do not admit a disjoint
partition into stable patches. The fitted rectangular Q₂ transfer tests the remaining cellwise
constants. This material accompanies Chapter 3 of [elman2014finite].
-/

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 EuclideanSpace MeasureTheory Matrix Set SobolevMultiIndex TopologicalSpace
open scoped Matrix

noncomputable section

local notation "V" => FlowSpace 2
local notation "μ[" T "]" => volume.restrict (T : Set V)

variable {Ω : Opens V} {I : Type*} [Fintype I] {M : PoissonRectangleQ1Mesh Ω I}
  {R : PoissonRectangleSideRefinement M}

local notation "X" => stokesRectangleQ2VelocitySpace M
local notation "E" => StokesRectangleInteriorSide M R
local notation "opp" => stokesRectangleInteriorSidePartner (M := M) (R := R)

set_option maxHeartbeats 3000000 in
-- Identify the L² restrictions of the physical pressure difference.
/-- Nodal bounds on each rectangle control the physical volume norm of the
bilinear pressure minus a cellwise constant approximation. -/
theorem stokesRectQ1Pressure_sub_cellConstant_sq_le (u : V → ℝ) (c W : I → ℝ)
    (hW : ∀ i, 0 ≤ W i)
    (h : ∀ i k, ((M.cells i).width * (M.cells i).height) *
      (u ((M.cells i).vertex k) - c i) ^ 2 ≤ W i) :
    ‖stokesRectQ1PressureOfData M u - stokesRectanglePZeroExpansion M c‖ ^ 2 ≤ ∑ i, W i := by
  let p : StokesPressure Ω := stokesRectQ1PressureOfData M u
  let g : StokesPressure Ω := stokesRectanglePZeroExpansion M c
  rw [poissonRectanglePartition_LpTwo_sq_sum M.toPoissonRectanglePartition (p - g)]
  refine Finset.sum_le_sum fun i _ => ?_
  let T := M.cells i
  let A := T.width * T.height
  let Q := Lp.monoMeasureL (Measure.restrict_mono (M.cell_le i) le_rfl) (p - g)
  have hA : 0 < A := mul_pos T.width_pos T.height_pos
  have hWa : 0 ≤ W i / A := div_nonneg (hW i) hA.le
  have hq : (Q : V → ℝ) =ᵐ[μ[T.cell]] fun x => T.interpolate u x - c i := by
    refine (Lp.coeFn_monoMeasureL _ (p - g)).trans ?_
    refine Filter.EventuallyEq.trans
      (ae_restrict_of_ae_restrict_of_subset (M.cell_le i) (Lp.coeFn_sub p g)) ?_
    exact (M.fn_q1Interp_on_cell u i).sub (stokesRectanglePZeroExpansion_ae_cell (M := M) c i)
  have hnodal (k : Fin 4) : ‖u (T.vertex k) - c i‖ ≤ Real.sqrt (W i / A) := by
    apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt hWa, Real.norm_eq_abs, sq_abs, le_div_iff₀ hA, mul_comm]
    exact h i k
  have hbound : ∀ᵐ x ∂μ[T.cell], Q x ^ 2 ≤ W i / A := by
    filter_upwards [hq, ae_restrict_mem T.cell.isOpen.measurableSet] with x hx hcell
    rw [hx, ← Real.sq_sqrt hWa, ← sq_abs (T.interpolate u x - c i)]
    exact pow_le_pow_left₀ (abs_nonneg _) (by
      simpa only [Real.norm_eq_abs] using
        poissonRectangle_interpolate_norm_sub_const_le T u (c i) hnodal hcell) 2
  change ‖Q‖ ^ 2 ≤ _
  rw [L2.norm_sq_eq_integral_sq]
  let := (stokesRectangleCellBoundaryData T).isFiniteMeasure_volume_restrict
  have hint : Integrable (fun x => Q x ^ 2) μ[T.cell] := by
    simp only [pow_two]
    exact (Lp.memLp Q).integrable_mul (Lp.memLp Q)
  calc
    _ ≤ ∫ _ : V, W i / A ∂μ[T.cell] := integral_mono_ae hint (integrable_const _) hbound
    _ = W i := by
      rw [integral_const, smul_eq_mul, poissonRectangle_measureReal_cell T]
      change A * (W i / A) = W i
      field_simp

set_option maxHeartbeats 3000000 in
-- Identify the restricted L² classes in the orthogonal-projection estimate.
private theorem pressureProjection_sq_le (u : V → ℝ) (c W : I → ℝ)
    (hW : ∀ i, 0 ≤ W i)
    (h : ∀ i k, ((M.cells i).width * (M.cells i).height) *
      (u ((M.cells i).vertex k) - c i) ^ 2 ≤ W i) :
    ‖stokesRectQ1PressureOfData M u - stokesRectanglePZeroProjection M
      (stokesRectQ1PressureOfData M u)‖ ^ 2 ≤ ∑ i, W i := by
  let p : StokesPressure Ω := stokesRectQ1PressureOfData M u
  let g : StokesPressure Ω := stokesRectanglePZeroExpansion M c
  let U := LinearMap.range (stokesRectanglePZeroExpansion M)
  have hmin : ‖p - stokesRectanglePZeroProjection M p‖ ≤ ‖p - g‖ := by
    have hg : g ∈ U := ⟨c, rfl⟩
    calc
      _ = Metric.infDist p (U : Set (StokesPressure Ω)) := by
        change ‖p - U.starProjection p‖ = _
        rw [← dist_eq_norm, Submodule.dist_starProjection_eq_infDist]
      _ ≤ ‖p - g‖ := by
        rw [← dist_eq_norm]
        exact Metric.infDist_le_dist_of_mem hg
  exact (pow_le_pow_left₀ (norm_nonneg _) hmin 2).trans
    (stokesRectQ1Pressure_sub_cellConstant_sq_le u c W hW h)

set_option maxHeartbeats 5000000 in
-- Both moment families are restricted to their supports when applying the energy bound.
/-- The assembled Taylor–Hood tests control the physical pressure fluctuation
orthogonal to the cellwise constants. Each rectangle needs one whole
interior side, and a side may be used for both adjacent cells. -/
theorem stokesRectQ2Q1_fluctuation_bound
    (hreg : interior (closure (Ω : Set V)) = (Ω : Set V))
    (hside : ∀ i : I, ∃ a : Fin 4, ¬ poissonRectangleIsBoundarySide M R (i, a))
    {ρ α : ℝ} (hρ : 1 ≤ ρ) (hα : 0 < α) (ha : ∀ i, (M.cells i).aspect ≤ ρ)
    (hcoer : ∀ v ∈ stokesZeroBoundaryVelocity Ω,
      α * ‖v‖ ^ 2 ≤ stokesVelocityForm Ω v v)
    (u : V → ℝ) :
    ‖stokesRectQ1PressureOfData M u - stokesRectanglePZeroProjection M
      (stokesRectQ1PressureOfData M u)‖ ≤ Real.sqrt (128 * ρ * (80 * ρ / α)) *
        ‖(stokesPressureForm Ω (stokesRectQ1PressureOfData M u)).comp (X).subtypeL‖ := by
  classical
  let p : StokesPressure Ω := stokesRectQ1PressureOfData M u
  let D := (stokesPressureForm Ω p).comp (X).subtypeL
  let vc (e : I × Fin 2) := stokesRectQ2Q1CenterTest M e.1 e.2
  let vs (e : E) := stokesRectQ2Q1TangentialTest hreg e
  let mc (e : I × Fin 2) := stokesPressureForm Ω p (vc e)
  let ms (e : E) := stokesPressureForm Ω p (vs e)
  let pick (i : I) : E := ⟨(i, (hside i).choose), (hside i).choose_spec⟩
  let c (i : I) := q2q1CornerAverage (fun k => u ((M.cells i).vertex k))
  let W (i : I) := 128 * ρ * (mc (i, 0) ^ 2 + mc (i, 1) ^ 2 + ms (pick i) ^ 2)
  have hρ₀ : 0 ≤ ρ := zero_le_one.trans hρ
  have hh : ∀ v : X, α * ‖v‖ ^ 2 ≤ stokesVelocityForm Ω v v :=
    fun v => hcoer v (fun a => (v.property a).2)
  let sc (i : I) : Finset (I × Fin 2) := Finset.univ.image (Prod.mk i)
  have hNc (i : I) : (sc i).card ≤ 2 := Finset.card_image_le.trans_eq (by simp)
  have hlocc (i : I) (e : I × Fin 2) (he : e ∉ sc i) (a : Fin 2) :
      poissonRectangleRestrictH1 M i ((vc e : StokesVelocity Ω) a) = 0 := by
    apply stokesRectQ2Q1CenterTest_restrict_eq_zero
    exact fun h => he (Finset.mem_image.mpr ⟨e.2, Finset.mem_univ _, Prod.ext h rfl⟩)
  have hEc (e : I × Fin 2) : stokesVelocityForm Ω (vc e) (vc e) ≤ 8 * ρ := by
    refine (stokesRectQ2Q1CenterTest_energy e.1 e.2).trans ?_
    linarith only [ha e.1, hρ₀]
  have hmc : ∑ e, mc e ^ 2 ≤ ((2 : ℝ) * (8 * ρ) / α) * ‖D‖ ^ 2 :=
    stokesRectangle_pressureMoments_sq_le X vc hα (by positivity) hh
      (fun d => stokesRectangle_patchEnergy_sum_le M sc 2 hNc
        (fun e => (vc e : StokesVelocity Ω)) hlocc _ hEc d) p
  let ss (i : I) := (Finset.univ : Finset E).filter (fun e => e.val.1 = i ∨ (opp e).val.1 = i)
  have hNs (i : I) : (ss i).card ≤ 8 := stokesRectangleInteriorSide_incident_card_le i
  have hlocs (i : I) (e : E) (he : e ∉ ss i) (a : Fin 2) :
      poissonRectangleRestrictH1 M i ((vs e : StokesVelocity Ω) a) = 0 := by
    apply stokesRectQ2Q1TangentialTest_restrict_eq_zero hreg e
    · exact fun hi => he (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hi.symm⟩)
    · exact fun hi => he (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr hi.symm⟩)
  have hEs (e : E) : stokesVelocityForm Ω (vs e) (vs e) ≤ 8 * ρ := by
    refine (stokesRectQ2Q1TangentialTest_energy hreg e).trans ?_
    linarith only [ha e.val.1, ha (opp e).val.1]
  have hms : ∑ e, ms e ^ 2 ≤ ((8 : ℝ) * (8 * ρ) / α) * ‖D‖ ^ 2 :=
    stokesRectangle_pressureMoments_sq_le X vs hα (by positivity) hh
      (fun d => stokesRectangle_patchEnergy_sum_le M ss 8 hNs
        (fun e => (vs e : StokesVelocity Ω)) hlocs _ hEs d) p
  have hloc (i k) : ((M.cells i).width * (M.cells i).height) *
      (u ((M.cells i).vertex k) - c i) ^ 2 ≤ W i := by
    let e := pick i
    have hr := q2q1CornerDeviation_sq_le (M.cells i) (M.cells (opp e).val.1)
      e.val.2 (opp e).val.2 (ha i) (fun k => u ((M.cells i).vertex k)) k
    change _ ≤ 128 * ρ * (mc (i, 0) ^ 2 + mc (i, 1) ^ 2 + ms e ^ 2)
    rw [← neg_sq (mc (i, 0)), ← neg_sq (mc (i, 1)), ← neg_sq (ms e)]
    change _ ≤ 128 * ρ *
      ((-stokesPressureForm Ω p (vc (i, 0))) ^ 2 +
       (-stokesPressureForm Ω p (vc (i, 1))) ^ 2 +
       (-stokesPressureForm Ω p (vs e)) ^ 2)
    rw [show p = stokesRectQ1PressureOfData M u from rfl]
    simp only [vc, vs, stokesRectQ2Q1CenterTest_row, stokesRectQ2Q1TangentialTest_row]
    exact hr
  have hpick : Function.Injective pick := fun _ _ h =>
    congrArg (fun e : E => e.val.1) h
  have hsideSum : ∑ i, ms (pick i) ^ 2 ≤ ∑ e, ms e ^ 2 := by
    calc
      _ = ∑ e ∈ Finset.univ.image pick, ms e ^ 2 := by rw [Finset.sum_image hpick.injOn]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by
        intro e _ _
        exact sq_nonneg (ms e))
  have hcenterSum : (∑ i, (mc (i, 0) ^ 2 + mc (i, 1) ^ 2)) = ∑ e, mc e ^ 2 := by
    rw [Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two]
  have hsum : ∑ i, W i ≤ (128 * ρ * (80 * ρ / α)) * ‖D‖ ^ 2 := by
    simp only [W, ← Finset.mul_sum, Finset.sum_add_distrib (g := fun i => ms (pick i) ^ 2)]
    rw [hcenterSum]
    calc
      _ ≤ (128 * ρ) * (((2 : ℝ) * (8 * ρ) / α) * ‖D‖ ^ 2 +
          ((8 : ℝ) * (8 * ρ) / α) * ‖D‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (add_le_add hmc (hsideSum.trans hms)) (by positivity)
      _ = _ := by ring
  have hW (i : I) : 0 ≤ W i := by dsimp only [W]; positivity
  have hp := (pressureProjection_sq_le u c W hW hloc).trans hsum
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  exact hp

private theorem test_of_dual_bound {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (F : Y →L[ℝ] ℝ) {r S : ℝ} (hr : 0 ≤ r) (hS : 0 < S) (h : r ≤ S * ‖F‖) :
    ∃ v : Y, ‖v‖ ≤ r ∧ (2 * S)⁻¹ * r ^ 2 ≤ F v := by
  rcases hr.eq_or_lt with he | hpos
  · exact ⟨0, by simp [← he]⟩
  have hF : 0 < ‖F‖ := by
    by_contra! hn
    exact hpos.not_ge (h.trans (mul_nonpos_of_nonneg_of_nonpos hS.le hn))
  have hlt : (2 * S)⁻¹ * r < ‖F‖ := by
    rw [inv_mul_eq_div, div_lt_iff₀ (by positivity : 0 < 2 * S)]
    nlinarith only [h, mul_pos hS hF]
  obtain ⟨v, hv, hm⟩ := F.exists_lt_apply_of_lt_opNorm hlt
  have hv₀ : F v ≠ 0 := by
    have hm₀ : 0 < ‖F v‖ := (by positivity : 0 < (2 * S)⁻¹ * r).trans hm
    exact norm_pos_iff.mp hm₀
  let a := r * ‖F v‖ / F v
  have ha : ‖a‖ = r := by
    dsimp only [a]
    simp only [Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg hr, abs_abs]
    exact mul_div_cancel_right₀ _ (abs_ne_zero.mpr hv₀)
  refine ⟨a • v, ?_, ?_⟩
  · rw [norm_smul, ha]
    exact mul_le_of_le_one_right hr hv.le
  · rw [map_smul, smul_eq_mul]
    change (2 * S)⁻¹ * r ^ 2 ≤ (r * ‖F v‖ / F v) * F v
    rw [div_mul_cancel₀ _ hv₀]
    nlinarith only [mul_le_mul_of_nonneg_left hm.le hr]

private theorem pressure_test_exact {Y : Submodule ℝ (StokesVelocity Ω)}
    (p : StokesPressure Ω) {K : ℝ} (v : Y)
    (hv : ‖v‖ ≤ K * ‖p‖) (hp : ‖p‖ ^ 2 ≤ stokesPressureForm Ω p v) :
    ∃ w : Y, ‖w‖ ≤ K * ‖p‖ ∧ stokesPressureForm Ω p w = ‖p‖ ^ 2 := by
  by_cases h : p = 0
  · exact ⟨0, by simp [h]⟩
  have hpos : 0 < stokesPressureForm Ω p v :=
    (sq_pos_of_pos (norm_pos_iff.mpr h)).trans_le hp
  let a := ‖p‖ ^ 2 / stokesPressureForm Ω p v
  have ha₀ : 0 ≤ a := div_nonneg (sq_nonneg _) hpos.le
  have ha₁ : a ≤ 1 := (div_le_one₀ hpos).2 hp
  refine ⟨a • v, ?_, ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg ha₀]
    exact (mul_le_of_le_one_left (norm_nonneg _) ha₁).trans hv
  · change stokesPressureForm Ω p (a • (v : StokesVelocity Ω)) = _
    rw [map_smul, smul_eq_mul]
    exact div_mul_cancel₀ _ hpos.ne'

set_option maxHeartbeats 4500000 in
-- The whole-side flux transfer controls the pressure projection in the same gauged pairing.
/-- **Section 3.4.1** of [elman2014finite]. The physical enclosed Taylor–Hood
pair on fitted whole-side rectangular grids has a mesh-uniform pressure
inf–sup constant. The fixed domain supplies a bounded continuous divergence
test and every rectangle has at least one interior side. This includes
side-connected meshes of at least two rectangles. -/
theorem stokesRectQ2Q1UniformInfSup
    (Ω : Opens V) [IsFiniteMeasure (volume.restrict (Ω : Set V))]
    (hbounded : Bornology.IsBounded (Ω : Set V))
    (hreg : interior (closure (Ω : Set V)) = (Ω : Set V))
    {ρ L : ℝ} (hρ : 1 ≤ ρ) (hL : 0 ≤ L)
    (hdiv : ∀ q : stokesMeanZeroPressure Ω, ∃ v : stokesZeroBoundaryVelocity Ω,
      ‖v‖ ≤ L * ‖q‖ ∧ ‖q‖ ^ 2 ≤ stokesPressureForm Ω (q : StokesPressure Ω) v) :
    ∃ β > 0, ∀ {I : Type*} [Fintype I] [Nonempty I]
      (M : PoissonRectangleQ1Mesh Ω I) (R : PoissonRectangleSideRefinement M)
      (_ha : ∀ i, (M.cells i).aspect ≤ ρ)
      (_hside : ∀ i : I, ∃ a : Fin 4, ¬ poissonRectangleIsBoundarySide M R (i, a))
      (p : stokesRectangleQ1MeanZero M),
      β * ‖p‖ ≤ ‖(stokesPressureForm Ω (p : StokesPressure Ω)).comp
        (stokesRectangleQ2VelocitySpace M).subtypeL‖ := by
  obtain ⟨rad, hrad, hdom⟩ := hbounded.subset_ball_lt 0 (0 : V)
  obtain ⟨α, hα, hcoer⟩ := exists_stokesZeroBoundaryVelocity_coercivity hrad.le hdom
  have hρα : 0 ≤ ρ := zero_le_one.trans hρ
  have hsqrt : 0 < Real.sqrt α := Real.sqrt_pos.2 hα
  let C := 2 * (496 * ρ / Real.sqrt α) * (L + 1)
  let S := Real.sqrt (128 * ρ * (80 * ρ / α))
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hρpos : 0 < ρ := zero_lt_one.trans_le hρ
  have hS : 0 < S := by dsimp only [S]; positivity
  obtain ⟨β, hβ, hInfSup⟩ :=
    macroelementInfSup_of_pressureSplit Ω (inv_pos.mpr (mul_pos two_pos hS)) zero_le_one hC
  refine ⟨β, hβ, ?_⟩
  intro I _ _ M R ha hside q
  let Xh := stokesRectangleQ2VelocitySpace M
  let A := LinearMap.range (stokesRectanglePZeroExpansion M)
  refine hInfSup Xh (stokesRectangleQ1MeanZero M) A ?_ ?_ q
  · intro p
    let F := (stokesPressureForm Ω (p : StokesPressure Ω)).comp Xh.subtypeL
    let f := stokesRectanglePZeroProjection M (p : StokesPressure Ω)
    have hp : ‖(p : StokesPressure Ω) - f‖ ≤ S * ‖F‖ := by
      obtain ⟨w, ⟨u, rfl⟩, hw⟩ := p.property.1
      have he : stokesRectQ1PressureOfData M u = (p : StokesPressure Ω) := hw
      simpa only [he] using stokesRectQ2Q1_fluctuation_bound hreg hside hρ hα ha hcoer u
    obtain ⟨v, hv, hm⟩ := test_of_dual_bound F (norm_nonneg _) hS hp
    refine ⟨v, ?_, hm⟩
    change ‖v‖ ≤ 1 * ‖(p : StokesPressure Ω) - f‖
    simpa only [one_mul] using hv
  · intro p
    let f := stokesRectanglePZeroProjection M (p : StokesPressure Ω)
    let f₀ : stokesRectanglePZeroMeanZero M :=
      ⟨f, stokesRectanglePZeroProjection_mem_meanZero M R p.property.2⟩
    obtain ⟨v, hv, hb⟩ := stokesRectangleQ2PZero_divergenceTest R hreg hρα hα ha hcoer hdiv f₀
    exact pressure_test_exact (K := C) f v hv hb

end
end ElmanSilvesterWathen.Chapter03
