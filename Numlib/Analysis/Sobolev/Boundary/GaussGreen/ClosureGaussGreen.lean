/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Sobolev.Boundary.Trace.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Extension of Gauss–Green to fields of class C¹ up to the boundary
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace Topology

namespace EuclideanSpace

variable {N : ℕ}

local notation "V" => EuclideanSpace ℝ (Fin N)

/-- On a bounded open set with uniform smooth density, a finite boundary flux formula
for ambient C¹ fields extends to fields continuous and C¹ up to the boundary. -/
theorem integral_div_eq_of_hasUniformSmoothDensity {U : Opens V}
    (hb : Bornology.IsBounded (U : Set V))
    (hd : SobolevEuclidean.HasUniformSmoothDensity N 1 U)
    {σ : Measure V} [IsFiniteMeasure σ] {ν : V → V}
    (hσ : ∀ᵐ x ∂σ, x ∈ closure (U : Set V)) (hν : AEStronglyMeasurable ν σ)
    (hn : ∀ᵐ x ∂σ, ‖ν x‖ = 1)
    (hGreen : ∀ F : V → V, ContDiff ℝ 1 F →
      ∫ x in (U : Set V), div F x = ∫ x, ⟪F x, ν x⟫_ℝ ∂σ)
    {F : V → V} (hF₀ : ContinuousOn F (closure (U : Set V)))
    (hF₁ : ContDiffOnClosure ℝ 1 F (U : Set V)) :
    ∫ x in (U : Set V), div F x = ∫ x, ⟪F x, ν x⟫_ℝ ∂σ := by
  let μ := (volume : Measure V).restrict (U : Set V)
  have claim (f : V → ℝ) (hf₀ : ContinuousOn f (closure (U : Set V)))
      (hf₁ : ContDiffOnClosure ℝ 1 f (U : Set V)) (i : Fin N) :
      (∫ x in (U : Set V), fderiv ℝ f x (single i 1)) = ∫ x, f x * ν x i ∂σ := by
    obtain ⟨u, hu⟩ := (hf₁.memSobolevMultiIndex_of_isBounded U hb 1).exists_sobolevMultiIndex
    obtain ⟨v, hvs, _, ⟨w, hw, hwt⟩, hvu⟩ := hd u f hu hf₀
    let D := SobolevMultiIndex.weakDerivL ℝ (basisFun (Fin N) ℝ).toBasis 1 1 U volume
      (MultiIndexLE.single i)
    have hl : Tendsto (fun n ↦ ∫ x in (U : Set V), fderiv ℝ (v n) x (single i 1))
        atTop (𝓝 (∫ x in (U : Set V), fderiv ℝ f x (single i 1))) := by
      have hh : Tendsto (fun n ↦ L1.integralCLM (μ := μ) (D (w n))) atTop
          (𝓝 (L1.integralCLM (μ := μ) (D u))) :=
        (L1.integralCLM (μ := μ)).continuous.continuousAt.tendsto.comp
          (D.continuous.continuousAt.tendsto.comp hwt)
      simp only [← L1.integral_eq, L1.integral_eq_integral, D,
        SobolevMultiIndex.weakDerivL_apply, μ] at hh
      have hvol : (SobolevMultiIndex.weakDeriv u (MultiIndexLE.single i) : V → ℝ) =ᵐ[μ]
          fun x ↦ fderiv ℝ f x (single i 1) :=
        SobolevEuclidean.weakDeriv_single_ae_eq u hu
          (hf₁.contDiffOn.hasWeakIteratedLineDerivOn_single U i)
      rw [integral_congr_ae hvol] at hh
      exact hh.congr fun n ↦ integral_congr_ae
        (SobolevEuclidean.weakDeriv_single_ae_eq_fderiv (w n) ((hvs n).of_le (by simp)) (hw n) i)
    have hr : Tendsto (fun n ↦ ∫ x, v n x * ν x i ∂σ)
        atTop (𝓝 (∫ x, f x * ν x i ∂σ)) := by
      obtain ⟨C, hC⟩ := hb.isCompact_closure.exists_bound_of_continuousOn hf₀
      have hni : ∀ᵐ x ∂σ, ‖ν x i‖ ≤ 1 :=
        hn.mono fun x hx ↦ (PiLp.norm_apply_le (ν x) i).trans_eq hx
      apply tendsto_integral_filter_of_dominated_convergence (fun _ ↦ C + 1)
      · exact .of_forall fun n ↦ (hvs n).continuous.aestronglyMeasurable.mul
          ((proj (𝕜 := ℝ) i).continuous.comp_aestronglyMeasurable hν)
      · filter_upwards [Metric.tendstoUniformlyOn_iff.1 hvu 1 zero_lt_one] with n hvn
        filter_upwards [hσ, hni] with x hx hnx
        have hx' : |f x - v n x| < 1 := by
          simpa only [Real.dist_eq] using hvn x hx
        have hvx : ‖v n x‖ ≤ C + 1 := by
          have hCx := hC x hx
          rw [Real.norm_eq_abs] at hCx ⊢
          linarith only [abs_sub_abs_le_abs_sub (v n x) (f x), abs_sub_comm (v n x) (f x),
            hx', hCx]
        rw [norm_mul]
        exact (mul_le_of_le_one_right (norm_nonneg _) hnx).trans hvx
      · exact integrable_const _
      · exact hσ.mono fun x hx ↦ (hvu.tendsto_at hx).mul_const (ν x i)
    have he (n : ℕ) : (∫ x in (U : Set V), fderiv ℝ (v n) x (single i 1)) =
        ∫ x, v n x * ν x i ∂σ := by
      have h := hGreen (fun x ↦ v n x • single i 1) (((hvs n).of_le (by simp)).smul_const _)
      simp only [div_const_smul_single ((hvs n).differentiable (by simp) _),
        real_inner_smul_left, inner_single_left, conj_trivial, one_mul] at h
      exact h
    exact tendsto_nhds_unique hl (hr.congr fun n ↦ (he n).symm)
  have hcomp (i : Fin N) : ContDiffOnClosure ℝ 1 (fun x ↦ F x i) (U : Set V) :=
    hF₁.continuousLinearMap_comp U.isOpen (proj (𝕜 := ℝ) i)
  have hmeas : AEStronglyMeasurable F σ := by
    have := hF₀.aestronglyMeasurable (μ := σ) isClosed_closure.measurableSet
    rwa [Measure.restrict_eq_self_of_ae_mem hσ] at this
  obtain ⟨C, hC⟩ := hb.isCompact_closure.exists_bound_of_continuousOn hF₀
  have hbi (i : Fin N) : Integrable (fun x ↦ F x i * ν x i) σ := by
    refine Integrable.of_bound (((proj (𝕜 := ℝ) i).continuous.comp_aestronglyMeasurable
      hmeas).mul ((proj (𝕜 := ℝ) i).continuous.comp_aestronglyMeasurable hν)) C ?_
    filter_upwards [hσ, hn] with x hx hnx
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) ((PiLp.norm_apply_le _ i).trans_eq hnx)).trans
      ((PiLp.norm_apply_le _ i).trans (hC x hx))
  have hpi (i : Fin N) : Integrable (fun x ↦ fderiv ℝ (fun y ↦ F y i) x (single i 1)) μ := by
    obtain ⟨u, hu⟩ := ((hcomp i).memSobolevMultiIndex_of_isBounded U hb 1).exists_sobolevMultiIndex
    exact (L1.integrable_coeFn (SobolevMultiIndex.weakDeriv u (MultiIndexLE.single i))).congr
      (SobolevEuclidean.weakDeriv_single_ae_eq u hu
        ((hcomp i).contDiffOn.hasWeakIteratedLineDerivOn_single U i))
  have hdiv : ∀ x ∈ (U : Set V), div F x =
      ∑ i, fderiv ℝ (fun y ↦ F y i) x (single i 1) := by
    intro x hx
    unfold div
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hdF := (hF₁.contDiffOn.differentiableOn one_ne_zero).differentiableAt
      (U.isOpen.mem_nhds hx)
    have hfd : fderiv ℝ (fun y ↦ F y i) x = (proj (𝕜 := ℝ) i).comp (fderiv ℝ F x) := by
      change fderiv ℝ ((proj (𝕜 := ℝ) i) ∘ F) x = _
      rw [fderiv_comp x (proj (𝕜 := ℝ) i).differentiableAt hdF, ContinuousLinearMap.fderiv]
    rw [hfd]
    rfl
  rw [setIntegral_congr_fun U.isOpen.measurableSet hdiv,
    integral_finsetSum _ fun i _ ↦ hpi i]
  have hclaim (i : Fin N) :
      (∫ x in (U : Set V), fderiv ℝ (fun y ↦ F y i) x (single i 1)) =
        ∫ x, F x i * ν x i ∂σ :=
    claim _ ((proj (𝕜 := ℝ) i).continuous.comp_continuousOn hF₀) (hcomp i) i
  have heq :
      (∑ i : Fin N, ∫ x in (U : Set V), fderiv ℝ (fun y ↦ F y i) x (single i 1)) =
        ∑ i : Fin N, ∫ x, F x i * ν x i ∂σ :=
    Finset.sum_congr rfl fun i _ ↦ hclaim i
  rw [heq]
  rw [← integral_finsetSum _ fun i _ ↦ hbi i]
  apply integral_congr_ae
  exact .of_forall fun x ↦ by simp [PiLp.inner_apply, mul_comm]

end EuclideanSpace
