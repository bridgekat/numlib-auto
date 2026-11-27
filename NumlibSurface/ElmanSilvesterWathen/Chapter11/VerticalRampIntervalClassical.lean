/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Sobolev.ExtensionHigher
import NumlibSurface.ElmanSilvesterWathen.Chapter11.VerticalRampIntervalGeometry

/-! # Positive-time classical temperature slices of the scalar vertical ramp -/

namespace ElmanSilvesterWathen.Chapter11

open Chapter01 Elliptic Filter MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace Laplacian

noncomputable section

local notation "Y" => FlowSpace 1
local notation "D[" H "]" => verticalCavityRampInterval H
local notation "μ[" H "]" => volume.restrict (D[H] : Set Y)
local notation "μR[" H "]" => Measure.restrict (α := ℝ) volume (Ioo 0 H)
local notation "A[" H "]" => SobolevEuclidean 1 1 2 (D[H])
local notation "A₀[" H "]" => SobolevEuclideanZero 1 1 2 (D[H])
local notation "L[" H "]" => fnL ℝ
  (OrthonormalBasis.toBasis (EuclideanSpace.basisFun (Fin 1) ℝ)) 1 2 (D[H]) volume

private def linePoint : ℝ ≃L[ℝ] Y :=
  (PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 => ℝ)).symm

private theorem linePoint_coord (y : ℝ) : (linePoint y) 0 = y := rfl

private theorem linePoint_coord_inv (x : Y) : linePoint (x 0) = x :=
  (PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 => ℝ)).symm_apply_apply x

private theorem intervalBounded (H : ℝ) : Bornology.IsBounded (D[H] : Set Y) := by
  rw [verticalCavityRampInterval_eq_ball H]
  exact Metric.isBounded_ball

set_option maxHeartbeats 2800000 in
-- Use a physical H³ extension before taking the global C² representative.
private theorem heatInterval_smoothSlice (H : ℝ) (hH : 0 < H) (g : Lp ℝ 2 μ[H])
    (s : ℝ) (hs : 0 < s) :
    ∃ f : Y → ℝ, ContDiff ℝ 2 f ∧
      (Heat.solution (D[H]) g s : Y → ℝ) =ᵐ[μ[H]] f := by
  have hΩ := verticalCavityRampInterval_smooth H hH
  have hΓ := (intervalBounded H).closure.subset frontier_subset_closure
  obtain ⟨z, _, hz⟩ := (Heat.isSolution_solution g).contDiffOnThrough_sobolev_forall hΩ hΓ 3
  obtain ⟨P, hP⟩ := IsSobolevExtensionDomainOfOrder.of_isContDiffChartDomain
    (p := 2) (k := 3) (by decide) (hΩ.of_le (by simp)) hΓ
  obtain ⟨_, _, _, _, _, hEmb⟩ := SobolevEuclidean.exists_contDiff_ae_eq_of_lt
    (N := 1) (m := 3) (k := 2) (p := 2) (Or.inr (by norm_num)) (by norm_num)
  obtain ⟨f, hf, hEq, _, _⟩ := hEmb (P (z s))
  refine ⟨f, hf, ?_⟩
  calc
    (Heat.solution (D[H]) g s : Y → ℝ) =ᵐ[μ[H]] fn (z s) := by
      rw [hz s hs]
      rfl
    _ =ᵐ[μ[H]] fn (P (z s)) := (hP (z s)).symm
    _ =ᵐ[μ[H]] f := ae_mono Measure.restrict_le_self hEq

private theorem intervalHeat_twoRepresentative (H : ℝ) {f : Y → ℝ} (hf : ContDiff ℝ 2 f) :
    ∃ u : SobolevEuclidean 1 2 2 (D[H]), fn u =ᵐ[μ[H]] f := by
  obtain ⟨c, hc, hc₁, hcK, _⟩ :=
    (intervalBounded H).isCompact_closure.exists_contDiff_eqOn_one_hasCompactSupport
      isOpen_univ (subset_univ _)
  have hcf : ContDiff ℝ 2 (c * f) := (hc.of_le (by simp)).mul hf
  have hrep : ∃ u : SobolevEuclidean 1 2 2 (D[H]), fn u =ᵐ[μ[H]] c * f :=
    hcf.exists_sobolevMultiIndex_of_hasCompactSupport' (HasCompactSupport.mul_right hcK)
  obtain ⟨u, hu⟩ := hrep
  refine ⟨u, hu.trans ?_⟩
  filter_upwards [ae_restrict_mem (D[H]).isOpen.measurableSet] with x hx
  change c x * f x = f x
  rw [hc₁ (subset_closure hx), Pi.one_apply, one_mul]

set_option maxHeartbeats 2200000 in
-- The tested derivative identity identifies its full physical volume coefficient.
private theorem intervalHeat_rate_ae_eq (H ε : ℝ) (u : A[H]) (b : Lp ℝ 2 μ[H])
    {F : Y → ℝ} (hF : ContDiff ℝ 2 F) (hrep : fn u =ᵐ[μ[H]] F)
    (hw : ∀ v : A₀[H], ⟪b, L[H] (v : A[H])⟫_ℝ + ε * dirichletForm (D[H]) u v = 0) :
    (b : Y → ℝ) =ᵐ[μ[H]] fun x => ε * Δ F x := by
  obtain ⟨U, hU⟩ := intervalHeat_twoRepresentative H hF
  let y := sobolevLaplacianL (D[H]) U
  have hrate : b = ε • y := by
    apply sub_eq_zero.mp
    apply (SobolevEuclideanZero.denseRange_fnL (N := 1) (Ω := D[H])).eq_zero_of_inner_left
      (𝕜 := ℝ)
    intro v
    have h := hw v
    rw [dirichletForm_eq_load_neg_sobolevLaplacianL U (hrep.trans hU.symm) v v.property,
      load_apply_inner, inner_neg_left] at h
    change ⟪b, L[H] (v : A[H])⟫_ℝ + ε * (-⟪y, L[H] (v : A[H])⟫_ℝ) = 0 at h
    change ⟪b - ε • y, L[H] (v : A[H])⟫_ℝ = 0
    rw [inner_sub_left, real_inner_smul_left]
    linarith only [h]
  rw [hrate]
  filter_upwards [Lp.coeFn_smul ε y, poissonLaplacian_ae_eq hF.contDiffOn hU] with x h₁ h₂
  rw [h₁, Pi.smul_apply, smul_eq_mul]
  exact congrArg (ε * ·) h₂

set_option maxHeartbeats 6300000 in
-- Transfer the explicit semigroup representative, the endpoint traces and the heat rate.
/-- The positive-time scalar heat trajectory possesses a global twice
continuously differentiable representative at each time. The two
physical endpoint temperatures and the $L^2$ time derivative are
identified with the actual boundary ramp and scalar heat operator. -/
theorem verticalCavityRampInterval_classicalSlices (H : ℝ) (hH : 0 < H) {ε rate : ℝ}
    (hε : 0 < ε) (hrate : 0 < rate) (hfrequency : √(rate / ε) * (H / 2) < Real.pi) :
    ∃ u : ℝ → Lp ℝ 2 μR[H], u 0 = 0 ∧ ContinuousOn u (Ici 0) ∧
      ∀ t : ℝ, 0 < t →
        ∃ f : ℝ → ℝ, ContDiff ℝ 2 f ∧
          f 0 = (1 - Real.exp (-rate * t)) / 2 ∧ f H = -((1 - Real.exp (-rate * t)) / 2) ∧
          (u t : ℝ → ℝ) =ᵐ[μR[H]] f ∧
          ∃ b, HasDerivAt u b t ∧
            (b : ℝ → ℝ) =ᵐ[μR[H]] fun y => ε * deriv (deriv f) y := by
  obtain ⟨φ, χ, hφ, hχ, g, _, θ, hθ0, hθcont, hpositive⟩ :=
    verticalCavityRampInterval_heat H hH hε hrate hfrequency
  let C := (verticalCavityRampInterval_L2Coordinate H).toContinuousLinearMap
  let u (t : ℝ) := C (L[H] (θ t))
  refine ⟨u, by simp [u, hθ0], C.continuous.comp_continuousOn hθcont, ?_⟩
  intro t ht
  obtain ⟨hformula, ⟨w, hw⟩, b, hderiv, hweak⟩ := hpositive t ht
  let e := Real.exp (-rate * t)
  let z := Heat.sobolevZeroLift (D[H]) (L[H] (g : A[H])) (ε * t)
  have htime : 0 < ε * t := mul_pos hε ht
  have hzL := (Heat.isSolution_solution (L[H] (g : A[H]))).fnL_sobolevZeroLift htime
  obtain ⟨k, hk, hkRep⟩ := heatInterval_smoothSlice H hH (L[H] (g : A[H])) (ε * t) htime
  have hzRep : fn (z : A[H]) =ᵐ[μ[H]] k := by
    change (L[H] (z : A[H]) : Y → ℝ) =ᵐ[μ[H]] k
    exact hzL ▸ hkRep
  let Φ (x : Y) := verticalRampAffine H (x 0)
  let Χ (x : Y) := verticalRampShifted H (√(rate / ε)) (x 0)
  let F (x : Y) := Φ x - e * Χ x + k x
  have hΦ : ContDiff ℝ 2 Φ := by dsimp [Φ, verticalRampAffine]; fun_prop
  have hΧ : ContDiff ℝ 2 Χ := by dsimp [Χ, verticalRampShifted]; fun_prop
  have hF : ContDiff ℝ 2 F := (hΦ.sub (contDiff_const.mul hΧ)).add hk
  have hFRep : fn (θ t) =ᵐ[μ[H]] F := by
    have hzSum := (SobolevMultiIndex.fn_add (φ - e • χ) (z : A[H])).trans
      (((SobolevMultiIndex.fn_sub φ (e • χ)).trans
        (hφ.sub ((SobolevMultiIndex.fn_smul e χ).trans (hχ.const_smul e)))).add hzRep)
    rw [hformula]
    exact hzSum
  let f (y : ℝ) := F (linePoint y)
  have hf : ContDiff ℝ 2 f := hF.comp linePoint.contDiff
  have hFw : fn (w : A[H]) =ᵐ[μ[H]] fun x => F x - (1 - e) * Φ x := by
    rw [hw]
    exact (SobolevMultiIndex.fn_sub _ _).trans
      (hFRep.sub ((SobolevMultiIndex.fn_smul _ _).trans (hφ.const_smul _)))
  have htrace := SobolevEuclideanZero.eqOn_frontier_of_continuousOn_closure ENNReal.ofNat_ne_top
    ((verticalCavityRampInterval_smooth H hH).of_le (by simp)) w.property hFw
    (hF.continuous.sub (hΦ.continuous.const_mul _)).continuousOn
  have hfront (y : ℝ) (hy : y = 0 ∨ y = H) : linePoint y ∈ frontier (D[H] : Set Y) := by
    exact (verticalCavityRampInterval_frontier H hH (linePoint y)).mpr
      (by simpa only [linePoint_coord] using hy)
  have hhot := htrace (hfront 0 (Or.inl rfl))
  have hcold := htrace (hfront H (Or.inr rfl))
  have hμ := (verticalCavityRampInterval_coordinateMeasure H).quasiMeasurePreserving.tendsto_ae
  have huRep : (u t : ℝ → ℝ) =ᵐ[μR[H]] f := by
    change ((Lp.compMeasurePreserving _ (verticalCavityRampInterval_coordinateMeasure H))
      (L[H] (θ t)) : ℝ → ℝ) =ᵐ[μR[H]] fun y => F (linePoint y)
    exact (Lp.coeFn_compMeasurePreserving (L[H] (θ t))
      (verticalCavityRampInterval_coordinateMeasure H)).trans (hFRep.comp_tendsto hμ)
  refine ⟨f, hf, ?_, ?_, huRep, C b, C.hasFDerivAt.comp_hasDerivAt t hderiv, ?_⟩
  · change f 0 - (1 - e) * verticalRampAffine H ((linePoint 0) 0) = 0 at hhot
    simp only [linePoint_coord, verticalRampAffine, zero_div, sub_zero] at hhot
    linarith only [hhot]
  · change f H - (1 - e) * verticalRampAffine H ((linePoint H) 0) = 0 at hcold
    simp only [linePoint_coord, verticalRampAffine, div_self hH.ne'] at hcold
    linarith only [hcold]
  · have hΔ (x : Y) (hx : x ∈ (D[H] : Set Y)) : Δ F x = deriv (deriv f) (x 0) := by
      have he : (fun y : Y => f (y 0)) = F := funext fun y => congrArg F (linePoint_coord_inv y)
      rw [← he]
      exact verticalRampInterval_laplacian H f (deriv f) (deriv (deriv f))
        (fun y => (hf.differentiable (by norm_num) y).hasDerivAt)
        (fun y => (hf.differentiable_deriv_two y).hasDerivAt)
        (by rw [he]; exact hF) x hx
    have hrate' := intervalHeat_rate_ae_eq H ε (θ t) b hF hFRep hweak
    have hrate'' : (b : Y → ℝ) =ᵐ[μ[H]] fun x => ε * deriv (deriv f) (x 0) := by
      filter_upwards [hrate', ae_restrict_mem (D[H]).isOpen.measurableSet] with x h hx
      rw [h, hΔ x hx]
    change ((Lp.compMeasurePreserving _ (verticalCavityRampInterval_coordinateMeasure H))
      b : ℝ → ℝ) =ᵐ[μR[H]] fun y => ε * deriv (deriv f) y
    apply (Lp.coeFn_compMeasurePreserving b
      (verticalCavityRampInterval_coordinateMeasure H)).trans
    filter_upwards [hrate''.comp_tendsto hμ] with y hy
    exact hy

end

end ElmanSilvesterWathen.Chapter11
