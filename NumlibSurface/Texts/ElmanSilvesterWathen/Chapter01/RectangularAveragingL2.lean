/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.RectangularAveragingGradient
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.RectangleBubbleEfficiency

/-!
# Elman, Silvester and Wathen, Chapter 1: Volume error of rectangular averaging interpolation

This module accompanies Chapter 1 of [elman2014finite]. A local averaging interpolant error is
controlled by the centered approximation error and the largest discrepancy between a nodal value and
the physical cell mean.
-/

open EuclideanSpace MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped ENNReal InnerProductSpace RealInnerProductSpace

namespace ElmanSilvesterWathen.Chapter01

noncomputable section

local notation "V" => FlowSpace 2
local notation "H[" Ω "]" => SobolevEuclidean 2 1 2 Ω
local notation "μ[" Ω "]" => (volume.restrict (Ω : Set V))

private abbrev restrictH1 {T Ω : Opens V} (h : T ≤ Ω) (u : H[Ω]) : H[T] :=
  restrictL ℝ (basisFun (Fin 2) ℝ).toBasis 1 2 volume h u

private theorem rectangleMeasure_finite (T : PoissonRectangle) : IsFiniteMeasure μ[T.cell] :=
  isFiniteMeasure_restrict.mpr
    (Metric.isBounded_closedBall.subset
      (EuclideanSpace.rect_subset_closedBall _ _ _ _)).measure_lt_top.ne

/-- A local averaging interpolant error is controlled by the centered
approximation error and the largest discrepancy between a nodal value
and the physical cell mean. -/
theorem poissonRectangle_averaging_L2_error_le
    (C : ℝ) (hP : ∀ (T : PoissonRectangle) (u : H[T.cell]),
      letI := rectangleMeasure_finite T
      Chapter06.elementResidualOscillation (weakDeriv u 0) ≤ C * T.size * gradNorm u)
    (T : PoissonRectangle) (u v : H[T.cell]) (f g : V → ℝ)
    (hu : fn u =ᵐ[μ[T.cell]] f) (hv : fn v =ᵐ[μ[T.cell]] T.interpolate g) {E : ℝ}
    (hE : 0 ≤ E) (hn : ∀ a, ‖g (T.vertex a) - poissonRectangleCellMean T f‖ ≤ E) :
    ‖weakDeriv (u - v) 0‖ ≤ T.size * (C * gradNorm u + E) := by
  let := rectangleMeasure_finite T
  let c := poissonRectangleCellMean T f
  let z := Lp.const 2 μ[T.cell] c
  have hc : Chapter06.elementResidualMean (weakDeriv u 0) = c := by
    dsimp only [c, Chapter06.elementResidualMean, poissonRectangleCellMean]
    rw [average_eq, poissonRectangle_measureReal_cell, smul_eq_mul, ← div_eq_inv_mul]
    change (∫ x, fn u x ∂μ[T.cell]) / (T.width * T.height) =
      (∫ x, f x ∂μ[T.cell]) / (T.width * T.height)
    rw [integral_congr_ae hu]
  have h₁ : ‖weakDeriv u 0 - z‖ ≤ C * T.size * gradNorm u := by
    have hp := hP T u
    unfold Chapter06.elementResidualOscillation at hp
    rw [hc] at hp
    exact hp
  have h₂ : ‖weakDeriv v 0 - z‖ ≤ T.size * E := by
    have hz : (z : V → ℝ) =ᵐ[μ[T.cell]] fun _ => c := Lp.coeFn_const 2 _ c
    have h := Lp.norm_le_of_ae_bound hE
      (f := weakDeriv v 0 - z) (by
        filter_upwards [Lp.coeFn_sub (weakDeriv v 0) z, hv, hz,
          ae_restrict_mem T.cell.isOpen.measurableSet] with x hsub hvx hzx hx
        rw [hsub, Pi.sub_apply, hzx]
        change ‖fn v x - c‖ ≤ E
        rw [hvx]
        exact poissonRectangle_interpolate_norm_sub_const_le T g c hn hx)
    have hA : (measureUnivNNReal μ[T.cell] : ℝ) = T.width * T.height := by
      rw [← poissonRectangle_measureReal_cell T, measureReal_def,
        ← coe_measureUnivNNReal μ[T.cell], ENNReal.coe_toReal]
    rw [hA, ENNReal.toReal_ofNat, show (2 : ℝ)⁻¹ = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow] at h
    exact h.trans (mul_le_mul_of_nonneg_right (poissonRectangle_sqrt_area_le_size T) hE)
  have hs : weakDeriv (u - v) 0 = (weakDeriv u 0 - z) - (weakDeriv v 0 - z) := by
    rw [show weakDeriv (u - v) 0 = weakDeriv u 0 - weakDeriv v 0 from
      (weakDerivL ℝ (basisFun (Fin 2) ℝ).toBasis 1 2 T.cell volume 0).map_sub u v]
    abel
  rw [hs]
  exact (norm_sub_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))

set_option maxHeartbeats 3000000 in
-- The cellwise estimates use both the partition and overlapping vertex patches.
/-- Bounds for the differences between nodal values and cell means give
a global volume error bound by the overlap of fitted vertex patches. -/
theorem exists_poissonRectangle_averaging_L2_error_of_patch_bound :
    ∃ C > 0, ∀ {Ω : Opens V} {I : Type*} [Fintype I] [Nonempty I]
      (M : PoissonRectangleQ1Mesh Ω I) (S : Finset (I × Fin 4))
      (u : H[Ω]) {f : V → ℝ} (_hf : ContDiff ℝ 1 f) (_hu : fn u =ᵐ[μ[Ω]] f)
      {E h : ℝ} (_hE : 0 ≤ E) (_hh : ∀ i, (M.cells i).size ≤ h)
      (_hnodal : ∀ (G : I → ℝ),
        (∀ i (a : Fin 2), Real.sqrt (∫ x in ((M.cells i).cell : Set V),
          (fderiv ℝ f x (EuclideanSpace.single a 1)) ^ 2) ≤ G i) →
        ∀ (i : I) (a : Fin 4),
          ‖poissonRectangleAveragingData M S f ((M.cells i).vertex a) -
            poissonRectangleCellMean (M.cells i) f‖ ≤
            E * Real.sqrt (∑ j ∈ poissonRectangleVertexPatch M i, G j ^ 2)),
      ‖weakDeriv (u - poissonRectangleAveragingInterpolant M S f) 0‖ ≤
        (4 * C + 4 * E) * h * gradNorm u := by
  obtain ⟨C, hC, hP⟩ := poissonRectangle_poincare_centered
  refine ⟨C, hC, ?_⟩
  intro Ω I _ _ M S u f hf hu E h hE hh hnodal
  let g := poissonRectangleAveragingData M S f
  let v := M.q1Interp g
  let G (i : I) := gradNorm (restrictH1 (M.cell_le i) u)
  let K (i : I) := Real.sqrt (∑ j ∈ poissonRectangleVertexPatch M i, G j ^ 2)
  have hG (i : I) (a : Fin 2) : Real.sqrt (∫ x in ((M.cells i).cell : Set V),
      (fderiv ℝ f x (EuclideanSpace.single a 1)) ^ 2) ≤ G i := by
    apply poissonRectangle_classicalPartial_norm_le_gradNorm _ _ hf _ a
    exact (fn_restrictL (M.cell_le i) u).trans
      (hu.filter_mono (ae_mono (Measure.restrict_mono (M.cell_le i) le_rfl)))
  have hGK (i : I) : G i ≤ K i := by
    apply (sq_le_sq₀ (gradNorm_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    have hi : i ∈ poissonRectangleVertexPatch M i := by
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ _, (0 : Fin 4), 0, rfl⟩
    exact Finset.single_le_sum (f := fun j => G j ^ 2) (fun _ _ => sq_nonneg _) hi
  have hh' : 0 ≤ h := by
    obtain ⟨i⟩ := (inferInstance : Nonempty I)
    exact ((M.cells i).width_pos.le.trans (le_max_left _ _)).trans (hh i)
  let B := C + E
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hl (i : I) : ‖weakDeriv (restrictH1 (M.cell_le i) (u - v)) 0‖ ≤ h * B * K i := by
    let T := M.cells i
    let u' := restrictH1 (M.cell_le i) u
    let v' := restrictH1 (M.cell_le i) v
    have hu' : fn u' =ᵐ[μ[T.cell]] f :=
      (fn_restrictL (M.cell_le i) u).trans
        (hu.filter_mono (ae_mono (Measure.restrict_mono (M.cell_le i) le_rfl)))
    have hv' : fn v' =ᵐ[μ[T.cell]] T.interpolate g :=
      (fn_restrictL (M.cell_le i) v).trans (M.fn_q1Interp_on_cell g i)
    have hEi : 0 ≤ E * K i := mul_nonneg hE (Real.sqrt_nonneg _)
    have hloc := poissonRectangle_averaging_L2_error_le C hP T u' v' f g hu' hv' hEi (hnodal G hG i)
    change ‖weakDeriv ((restrictL ℝ (basisFun (Fin 2) ℝ).toBasis 1 2 volume
      (M.cell_le i)) (u - v)) 0‖ ≤ _
    rw [map_sub]
    refine hloc.trans ?_
    have hSum : C * gradNorm u' + E * K i ≤
        C * K i + E * K i :=
      add_le_add (mul_le_mul_of_nonneg_left (hGK i) hC.le) le_rfl
    calc
      _ ≤ T.size * (B * K i) := by
        apply mul_le_mul_of_nonneg_left _ (T.width_pos.le.trans (le_max_left _ _))
        exact hSum.trans_eq (by dsimp only [B]; ring)
      _ ≤ (h * B) * K i :=
        (mul_le_mul_of_nonneg_right (hh i) (mul_nonneg hB (Real.sqrt_nonneg _))).trans_eq (by ring)
  change ‖weakDeriv (u - v) 0‖ ≤ _
  have hbound : 0 ≤ (4 * C + 4 * E) * h * gradNorm u :=
    mul_nonneg (mul_nonneg (by positivity) hh') (gradNorm_nonneg _)
  apply (sq_le_sq₀ (norm_nonneg _) hbound).mp
  rw [poissonRectanglePartition_L2_sq_sum M.toPoissonRectanglePartition (u - v)]
  calc
    _ ≤ ∑ i, (h * B) ^ 2 * ∑ j ∈ poissonRectangleVertexPatch M i, G j ^ 2 := by
      refine Finset.sum_le_sum fun i _ => ?_
      simpa only [K, mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] using
        (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (mul_nonneg hh' hB) (Real.sqrt_nonneg _))).mpr (hl i)
    _ = (h * B) ^ 2 * ∑ i, ∑ j ∈ poissonRectangleVertexPatch M i, G j ^ 2 := by rw [Finset.mul_sum]
    _ ≤ (h * B) ^ 2 * (16 * ∑ i, G i ^ 2) :=
      mul_le_mul_of_nonneg_left
        (poissonRectangle_vertexPatch_energy_sum_le M _ (fun _ => sq_nonneg _))
        (sq_nonneg _)
    _ = ((4 * C + 4 * E) * h * gradNorm u) ^ 2 := by
      change (h * B) ^ 2 * (16 * ∑ i, gradNorm (restrictH1 (M.cell_le i) u) ^ 2) = _
      rw [poissonRectanglePartition_gradNorm_sq_sum M.toPoissonRectanglePartition u]
      dsimp only [B]
      ring

/-- The full-Dirichlet averaging interpolant approximates smooth functions
to first order in (L^2), uniformly on aspect-ratio-bounded fitted meshes. -/
theorem exists_poissonRectangleAveragingInterpolant_L2_error_le :
    ∃ C > 0, ∀ {Ω : Opens V} {I : Type*} [Fintype I] [Nonempty I]
      (M : PoissonRectangleQ1Mesh Ω I) (R : PoissonRectangleSideRefinement M)
      (u : H[Ω]) {f : V → ℝ} (_hf : ContDiff ℝ 1 f) (_hu : fn u =ᵐ[μ[Ω]] f)
      (_hz : ∀ e ∈ poissonRectangleDirichletSides M R, Set.EqOn f 0 ((M.cells e.1).edge e.2))
      {ρ h : ℝ} (_ha : ∀ i, (M.cells i).aspect ≤ ρ) (_hh : ∀ i, (M.cells i).size ≤ h),
      ‖weakDeriv (u - poissonRectangleAveragingInterpolant M
      (poissonRectangleDirichletSides M R) f) 0‖ ≤
        (4 * C + 28 * Real.sqrt ρ) * h * gradNorm u := by
  obtain ⟨C, hC, hL⟩ := exists_poissonRectangle_averaging_L2_error_of_patch_bound
  refine ⟨C, hC, ?_⟩
  intro Ω I _ _ M R u f hf hu hz ρ h ha hh
  simpa only [show (4 : ℝ) * (7 * Real.sqrt ρ) = 28 * Real.sqrt ρ by ring] using
    hL M (poissonRectangleDirichletSides M R) u hf hu (by positivity : 0 ≤ 7 * Real.sqrt ρ)
      hh (fun G hG i a => poissonRectangleAveragingData_nodal_patch_bound M R hf hz ha G hG i a)

end
end ElmanSilvesterWathen.Chapter01
