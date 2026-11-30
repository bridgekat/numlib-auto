/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Numlib.Analysis.Sobolev.Embedding.EmbeddingDomain
import NumlibSurface.ElmanSilvesterWathen.Chapter01.Section06

/-!
# Elman, Silvester and Wathen, Chapter 1: Failure of a uniform mixed Poincaré constant on the smooth unit disk

This module accompanies Chapter 1 of [elman2014finite]. The smooth unit disk used to test the
mixed-boundary constant.
-/

open Filter MeasureTheory Metric Set SobolevMultiIndex TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace RealInnerProductSpace

namespace ElmanSilvesterWathen.Chapter01

noncomputable section

local notation "V" => FlowSpace 2
/-- The smooth unit disk used to test the mixed-boundary constant. -/
def mixedCounterexampleDisk : Opens V := ⟨Metric.ball 0 1, isOpen_ball⟩

/-- The unit disk is contained in the reference square of side length two. -/
theorem mixedCounterexampleDisk_subset_squareDomain :
    (mixedCounterexampleDisk : Set V) ⊆ squareDomain := by
  intro x hx
  have h := mem_ball_zero_iff.mp (show x ∈ Metric.ball (0 : V) 1 from hx)
  change x 0 ∈ Ioo (-1 : ℝ) 1 ∧ x 1 ∈ Ioo (-1 : ℝ) 1
  exact ⟨abs_lt.mp ((PiLp.norm_apply_le x 0).trans_lt h),
    abs_lt.mp ((PiLp.norm_apply_le x 1).trans_lt h)⟩

local notation "Ω" => mixedCounterexampleDisk

private theorem mixedCounterexampleDisk_contDiff :
    IsContDiffDomain 1 (Ω : Set V) :=
  IsContDiffDomain.of_le (by simp)
    (isContDiffDomain_ball (d := 1) (0 : V) (by norm_num : (0 : ℝ) < 1))

private theorem mixedCounterexampleDisk_bounded : Bornology.IsBounded (Ω : Set V) :=
  Metric.isBounded_ball

/-- The smooth-disk boundary data use the physical graph surface measure. -/
def mixedCounterexampleDiskBoundary : BoundaryData Ω :=
  mixedCounterexampleDisk_contDiff.boundaryData mixedCounterexampleDisk_bounded

/-- The physical Sobolev trace family of the smooth unit disk. -/
def mixedCounterexampleDiskTrace : mixedCounterexampleDiskBoundary.TraceFamily :=
  mixedCounterexampleDisk_contDiff.traceFamily mixedCounterexampleDisk_bounded

local notation "σ" => mixedCounterexampleDiskBoundary.σ
local notation "T" => mixedCounterexampleDiskTrace

private def rightMidpoint : V := EuclideanSpace.single 0 1

private theorem rightMidpoint_norm : ‖rightMidpoint‖ = 1 := by
  simp [rightMidpoint, PiLp.norm_single]

private theorem rightMidpoint_frontier : rightMidpoint ∈ frontier (Ω : Set V) := by
  change rightMidpoint ∈ frontier (Metric.ball 0 1)
  rw [frontier_ball _ one_ne_zero, mem_sphere_zero_iff_norm]
  exact rightMidpoint_norm

private theorem leftMidpoint_frontier : -rightMidpoint ∈ frontier (Ω : Set V) := by
  change -rightMidpoint ∈ frontier (Metric.ball 0 1)
  rw [frontier_ball _ one_ne_zero, mem_sphere_zero_iff_norm, norm_neg]
  exact rightMidpoint_norm

private theorem diskArclength_frontier_inter (s : Set V) (hs : MeasurableSet s) :
    σ (frontier (Ω : Set V) ∩ s) = σ s := by
  conv_rhs =>
    rw [← Measure.restrict_eq_self_of_ae_mem mixedCounterexampleDiskBoundary.ae_mem_frontier,
      Measure.restrict_apply hs, inter_comm]

private theorem diskArclength_rightBall_pos {r : ℝ} (hr : 0 < r) :
    0 < σ (Metric.ball rightMidpoint r) :=
  mixedCounterexampleDisk_contDiff.boundaryMeasure_pos_of_isOpen
    mixedCounterexampleDisk_bounded isOpen_ball
    ⟨rightMidpoint, mem_ball_self hr, rightMidpoint_frontier⟩

private theorem diskArclength_rightBall_compl_pos {r : ℝ} (hr : r ≤ 1) :
    0 < σ (Metric.ball rightMidpoint r)ᶜ := by
  have hleft : 0 < σ (Metric.ball (-rightMidpoint) (1 / 2)) :=
    mixedCounterexampleDisk_contDiff.boundaryMeasure_pos_of_isOpen
      mixedCounterexampleDisk_bounded isOpen_ball
      ⟨-rightMidpoint, mem_ball_self (by norm_num), leftMidpoint_frontier⟩
  apply hleft.trans_le (measure_mono ?_)
  intro x hx
  change x ∉ Metric.ball rightMidpoint r
  intro hy
  have hd : dist rightMidpoint (-rightMidpoint) = 2 := by
    rw [dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ, norm_smul, rightMidpoint_norm]
    norm_num
  have h := dist_triangle rightMidpoint x (-rightMidpoint)
  rw [hd, dist_comm rightMidpoint x] at h
  linarith [mem_ball.mp hx, mem_ball.mp hy]

set_option maxHeartbeats 1600000 in
-- The cut-off and both weak norms use the smooth disk volume and boundary measures.
/-- **Lemma 1.2** of [elman2014finite]. The side-length bound in the mixed
case fails as the positive Dirichlet arc shrinks. On the fixed smooth disk
no constant independent of that arc bounds the $L^2$ norm by the
gradient seminorm, even with a positive natural boundary part. -/
theorem mixedEnclosingSquareBoundCounterexample (L : ℝ) :
    ∃ (ΓD : Set V) (u : SobolevEuclidean 2 1 2 Ω),
      MeasurableSet ΓD ∧ ΓD ⊆ frontier (Ω : Set V) ∧
      0 < σ ΓD ∧ 0 < σ (frontier (Ω : Set V) \ ΓD) ∧
      poissonBoundaryTrace T ΓD u = 0 ∧
      L ^ 2 * gradNorm u ^ 2 < ‖poissonVolumeValue u‖ ^ 2 := by
  obtain ⟨C, hC₀, hC⟩ := exists_poissonMixedLogCutoff_energy_bound
  let U := Metric.ball ((-(1 / 2) : ℝ) • rightMidpoint) (1 / 4)
  have hUvol : volume.real U = Real.pi / 16 := by
    norm_num [U, Measure.real, EuclideanSpace.volume_ball_fin_two, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal Real.pi_pos.le, div_eq_mul_inv, mul_comm]
  let t := 1 + 2 * L ^ 2 * C / (Real.pi / 16)
  have ht : 1 ≤ t := by
    change 1 ≤ 1 + 2 * L ^ 2 * C / (Real.pi / 16)
    exact le_add_of_nonneg_right (by positivity)
  have ht₀ : 0 < t := zero_lt_one.trans_le ht
  have hsmall : L ^ 2 * (2 * (C / t)) < Real.pi / 16 := by
    let b := Real.pi / 16
    have hb : 0 < b := div_pos Real.pi_pos (by norm_num)
    have he : b * t = b + 2 * L ^ 2 * C := by
      dsimp [t, b]
      field_simp [Real.pi_ne_zero]
    have h : L ^ 2 * (2 * (C / t)) = (2 * L ^ 2 * C) / t := by ring
    rw [h, div_lt_iff₀ ht₀]
    change 2 * L ^ 2 * C < b * t
    rw [he]
    linarith only [hb]
  let r := Real.exp (-t)
  have hr : 0 < r := Real.exp_pos _
  have hr₁ : r ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht₀.le)
  let ΓD := frontier (Ω : Set V) ∩ Metric.ball rightMidpoint r
  have hmD : MeasurableSet ΓD := isClosed_frontier.measurableSet.inter (isOpen_ball.measurableSet)
  let f (x : V) := poissonMixedLogCutoff t (x - rightMidpoint)
  have hf : ContDiff ℝ ∞ f :=
    (poissonMixedLogCutoff_contDiff ht₀).comp (contDiff_id.sub contDiff_const)
  obtain ⟨u, hu⟩ := SobolevEuclidean.exists_fn_ae_eq_of_contDiff (k := 1) (p := 2)
    mixedCounterexampleDisk_bounded hf
  refine ⟨ΓD, u, hmD, inter_subset_left, ?_, ?_, ?_, ?_⟩
  · exact (diskArclength_frontier_inter _ (isOpen_ball.measurableSet)).symm ▸
      diskArclength_rightBall_pos hr
  · have he : frontier (Ω : Set V) \ ΓD =
        frontier (Ω : Set V) ∩ (Metric.ball rightMidpoint r)ᶜ := by
      ext x
      simp only [ΓD, Set.mem_sdiff, mem_inter_iff, mem_compl_iff]
      tauto
    rw [he, diskArclength_frontier_inter _ (isOpen_ball.measurableSet).compl]
    exact diskArclength_rightBall_compl_pos hr₁
  · apply Lp.eq_zero_iff_ae_eq_zero.mpr
    apply Filter.EventuallyEq.trans (poissonBoundaryTrace_ae_eq T ΓD u)
    have htrace := mixedCounterexampleDiskTrace.traceL_ae_eq 2 ENNReal.ofNat_ne_top
      u f hu hf.continuous.continuousOn
    refine Filter.EventuallyEq.trans (ae_restrict_of_ae htrace) ?_
    filter_upwards [ae_restrict_mem hmD] with x hx
    exact poissonMixedLogCutoff_eq_zero ht₀ (show ‖x - rightMidpoint‖ < r from mem_ball.mp hx.2).le
  · have hgrad : gradNorm u ^ 2 ≤ 2 * (C / t) := by
      have hd (x : V) : fderiv ℝ f x = fderiv ℝ (poissonMixedLogCutoff t) (x - rightMidpoint) := by
        change fderiv ℝ (poissonMixedLogCutoff t ∘ fun y => y - rightMidpoint) x = _
        have hshift : HasFDerivAt (fun y : V => y - rightMidpoint) (ContinuousLinearMap.id ℝ V) x :=
          (hasFDerivAt_id x).sub_const rightMidpoint
        have hbase := (poissonMixedLogCutoff_contDiff ht₀).differentiable
          (by simp) (x - rightMidpoint)
        rw [(hbase.hasFDerivAt.comp x hshift).fderiv, ContinuousLinearMap.comp_id]
      let E (x : V) := ‖fderiv ℝ (poissonMixedLogCutoff t) (x - rightMidpoint)‖ ^ 2
      let g (x : V) := ‖fderiv ℝ (poissonMixedLogCutoff t) x‖ ^ 2
      have hE : Integrable E volume :=
        (measurePreserving_sub_right volume rightMidpoint).integrable_comp_of_integrable (hC t ht).1
      have hEint : (∫ x, E x) ≤ C / t := by
        change (∫ x, g (x - rightMidpoint)) ≤ C / t
        rw [integral_sub_right_eq_self g rightMidpoint]
        exact (hC t ht).2
      have hp (i : Fin 2) := Elliptic.weakDeriv_single_ae_eq_fderiv_of_contDiffOn Ω
        (hf.of_le (by simp)).contDiffOn hu i
      rw [← Elliptic.dirichletForm_self_eq_gradNorm_sq, Elliptic.dirichletForm_apply]
      calc
        _ ≤ ∫ x in (Ω : Set V), 2 * E x := by
          apply integral_mono_ae
          · exact integrable_finsetSum _ fun i _ =>
              (Lp.memLp (weakDeriv u (MultiIndexLE.single i))).integrable_mul
                (Lp.memLp (weakDeriv u (MultiIndexLE.single i)))
          · exact (hE.const_mul 2).integrableOn
          · filter_upwards [ae_all_iff.mpr hp] with x hx
            have hb (i : Fin 2) : weakDeriv u (MultiIndexLE.single i) x ^ 2 ≤ E x := by
              rw [hx i, hd]
              have h := (fderiv ℝ (poissonMixedLogCutoff t) (x - rightMidpoint)).le_opNorm
                (EuclideanSpace.single i 1)
              simp only [Real.norm_eq_abs, PiLp.norm_single, norm_one, mul_one] at h
              simpa only [sq_abs] using (pow_le_pow_left₀ (abs_nonneg _) h 2)
            have hv := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 2)))
              (fun i _ => hb i)
            simpa [pow_two, Fin.sum_univ_two, two_mul] using hv
        _ ≤ 2 * (C / t) := by
          rw [integral_const_mul]
          exact mul_le_mul_of_nonneg_left
            ((setIntegral_le_integral hE (Eventually.of_forall fun _ => sq_nonneg _)).trans hEint)
            (by norm_num)
    have hval : Real.pi / 16 ≤ ‖poissonVolumeValue u‖ ^ 2 := by
      have hUsub : U ⊆ (Ω : Set V) := fun x hx =>
        (poissonMixedLogCutoff_eq_one_on_interiorBall rightMidpoint_norm ht₀ x hx).1
      have hone : f =ᵐ[volume.restrict U] fun _ => 1 :=
        (ae_restrict_mem isOpen_ball.measurableSet).mono fun x hx =>
          (poissonMixedLogCutoff_eq_one_on_interiorBall rightMidpoint_norm ht₀ x hx).2
      have hue : fn u =ᵐ[volume.restrict U] fun _ => 1 :=
        Filter.EventuallyEq.trans (ae_mono (Measure.restrict_mono hUsub le_rfl) hu) hone
      have hi : Integrable (fun x => fn u x * fn u x) (volume.restrict (Ω : Set V)) :=
        (Lp.memLp (poissonVolumeValue u)).integrable_mul (Lp.memLp (poissonVolumeValue u))
      have hmono := setIntegral_mono_set hi
        (Eventually.of_forall (fun x => mul_self_nonneg (fn u x))) (Eventually.of_forall hUsub)
      rw [← real_inner_self_eq_norm_sq, L2.inner_eq_integral_mul]
      change Real.pi / 16 ≤ ∫ x in (Ω : Set V), fn u x * fn u x
      calc
        _ = ∫ _x in U, (1 : ℝ) := by simp [hUvol]
        _ = ∫ x in U, fn u x * fn u x :=
          (integral_congr_ae (hue.mono fun x hx => by simp [hx])).symm
        _ ≤ _ := hmono
    exact ((mul_le_mul_of_nonneg_left hgrad (sq_nonneg L)).trans_lt hsmall).trans_le hval

end
end ElmanSilvesterWathen.Chapter01
