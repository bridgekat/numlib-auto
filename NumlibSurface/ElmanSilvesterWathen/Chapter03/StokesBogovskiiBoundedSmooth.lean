/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Sobolev.Divergence.Bogovskii.BoundedSmooth
import NumlibSurface.ElmanSilvesterWathen.Chapter03.StokesZeroBoundaryVelocity

/-!
# Elman, Silvester and Wathen, Chapter 3: A uniform physical Sobolev bound for compactly supported Stokes lifts

This module accompanies Chapter 3 of [elman2014finite]. A compactly supported C¹ field gives a
homogeneous velocity whose weak coordinate derivatives agree with those of the field.
-/

open MeasureTheory Set TopologicalSpace SobolevMultiIndex
open scoped ContDiff ENNReal

noncomputable section

namespace ElmanSilvesterWathen.Chapter03

variable {d : ℕ}

local notation "V" => FlowSpace (d + 2)
local notation "μ[" Ω "]" => Measure.restrict (volume : Measure V) (Ω : Set V)

/-- A compactly supported C¹ field gives a homogeneous velocity whose weak
coordinate derivatives agree with those of the field. -/
theorem exists_stokesZeroBoundaryVelocity_hasClassicalPartials {Ω : Opens V} {F : V → V}
    (hF : ContDiff ℝ 1 F) (hFc : HasCompactSupport F) (hFs : tsupport F ⊆ Ω) :
    ∃ v : stokesZeroBoundaryVelocity Ω,
      ∀ i j : Fin (d + 2),
        (⇑(weakDeriv ((v : StokesVelocity Ω) j) (MultiIndexLE.single i)) : V → ℝ) =ᵐ[μ[Ω]]
          fun x ↦ fderiv ℝ F x (EuclideanSpace.single i 1) j := by
  have hreg (j : Fin (d + 2)) : ContDiff ℝ 1 (fun x ↦ F x j) :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp hF
  have hsupp (j : Fin (d + 2)) : Function.support (fun x ↦ F x j) ⊆ Function.support F := by
    intro x hx
    by_contra hn
    apply hx
    change F x j = 0
    rw [show F x = 0 from not_not.mp hn]
    rfl
  have hex (j : Fin (d + 2)) := SobolevEuclidean.mem_zero_of_contDiff_hasCompactSupport
    (Ω := Ω) (p := 2) ENNReal.ofNat_ne_top (hreg j) (hFc.mono (hsupp j))
    ((closure_mono (hsupp j)).trans hFs)
  choose u hzero hu using hex
  let v : stokesZeroBoundaryVelocity Ω := ⟨WithLp.toLp 2 u, hzero⟩
  refine ⟨v, fun i j ↦ ?_⟩
  change (⇑(weakDeriv (u j) (MultiIndexLE.single i)) : V → ℝ) =ᵐ[μ[Ω]] _
  refine (SobolevEuclidean.weakDeriv_single_ae_eq_fderiv (u j) (hreg j) (hu j) i).trans ?_
  exact .of_forall fun x ↦ by
    let L := EuclideanSpace.proj (𝕜 := ℝ) j
    change fderiv ℝ (L ∘ F) x (EuclideanSpace.single i 1) = _
    rw [fderiv_comp x L.differentiableAt (hF.differentiable one_ne_zero x),
      ContinuousLinearMap.fderiv]
    rfl

set_option maxHeartbeats 1400000 in
-- The estimate sums coordinate bounds in the physical Sobolev norm.
/-- The Bogovskiĭ formula gives exact divergence and a full H¹ norm bound
on compactly supported C¹ pressures in a bounded domain star-shaped with
respect to a ball. The constant is fixed before choosing the pressure. -/
theorem exists_uniform_stokesDivergenceLift_of_compactSupport {Ω : Opens V}
    [IsFiniteMeasure μ[Ω]] {R : ℝ} (hR : 0 ≤ R) (hΩ : (Ω : Set V) ⊆ Metric.ball 0 R)
    {c : V} {r : ℝ} (hr : 0 < r)
    (hstar : ∀ y ∈ Metric.ball c r, StarConvex ℝ y (Ω : Set V)) :
    ∃ L > 0, ∀ (q : stokesMeanZeroPressure Ω) {f : V → ℝ},
      ContDiff ℝ 1 f → HasCompactSupport f → tsupport f ⊆ Ω →
      (⇑(q : StokesPressure Ω) : V → ℝ) =ᵐ[μ[Ω]] f →
      ∃ v : stokesZeroBoundaryVelocity Ω, stokesDivergence Ω v = q ∧ ‖v‖ ≤ L * ‖q‖ := by
  obtain ⟨η, hη, hηc, hηs, hηint⟩ := EuclideanSpace.exists_normalized_bump_ball (c := c) hr
  have hη₁ : ContDiff ℝ 1 η := hη.of_le (by simp)
  have bounds (i j : Fin (d + 2)) := EuclideanSpace.exists_bogovskii_fderiv_apply_eLpNorm_le
    hη hηc Ω.isOpen.measurableSet hR (hΩ.trans Metric.ball_subset_closedBall)
    (EuclideanSpace.single i 1) j
  choose C hC hbound using bounds
  obtain ⟨α, hα, hcoer⟩ := exists_stokesZeroBoundaryVelocity_coercivity hR hΩ
  let K := ∑ j : Fin (d + 2), ∑ i : Fin (d + 2), C i j ^ 2
  have hK : 0 ≤ K := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  refine ⟨√(K / α) + 1, by positivity, fun q {f} hf hfc hfs hq ↦ ?_⟩
  have hmean : ∫ x, f x = 0 := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx ↦ image_eq_zero_of_notMem_tsupport (fun hx' ↦ hx (hfs hx'))),
      ← integral_congr_ae hq]
    exact (mem_stokesMeanZeroPressure Ω q).mp q.property
  let F := EuclideanSpace.bogovskii η f
  have hF := EuclideanSpace.contDiff_bogovskii hη₁ hf hηc hfc
  obtain ⟨hFc, hFs⟩ := EuclideanSpace.bogovskii_hasCompactSupport_on_segments hηc hfc
    (fun y hy z hz ↦ (hstar y (hηs hy)).segment_subset (hfs hz))
  obtain ⟨v, hv⟩ := exists_stokesZeroBoundaryVelocity_hasClassicalPartials hF hFc hFs
  refine ⟨v, ?_, ?_⟩
  · apply Lp.ext
    rw [stokesDivergence_apply]
    refine (Lp.coeFn_fun_finsetSum Finset.univ _).trans ?_
    refine Filter.EventuallyEq.trans ?_ hq.symm
    filter_upwards [ae_all_iff.2 fun i ↦ hv i i] with x hx
    calc
      _ = EuclideanSpace.div F x := Finset.sum_congr rfl fun i _ ↦ hx i
      _ = f x := by
        rw [EuclideanSpace.div_bogovskii hη₁ hf hηc hfc, hηint, hmean,
          mul_one, mul_zero, sub_zero]
  · have hj (i j : Fin (d + 2)) :
        ‖weakDeriv ((v : StokesVelocity Ω) j) (MultiIndexLE.single i)‖ ≤ C i j * ‖q‖ := by
      apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (hC i j) (norm_nonneg _))).mp
      rw [ofReal_norm, Lp.enorm_def, eLpNorm_congr_ae (hv i j), ENNReal.ofReal_mul (hC i j)]
      change _ ≤ ENNReal.ofReal (C i j) * ENNReal.ofReal ‖(q : StokesPressure Ω)‖
      rw [ofReal_norm, Lp.enorm_def, eLpNorm_congr_ae hq]
      exact hbound i j hf hfc hfs
    have hen : stokesVelocityForm Ω v v ≤ K * ‖q‖ ^ 2 := by
      rw [stokesVelocityForm_apply]
      simp only [Elliptic.dirichletForm_self_eq_gradNorm_sq, Elliptic.gradNorm_eq_sqrt]
      have he (j : Fin (d + 2)) : 0 ≤
          ∑ i : Fin (d + 2), ‖weakDeriv ((v : StokesVelocity Ω) j) (MultiIndexLE.single i)‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      simp only [Real.sq_sqrt (he _)]
      unfold K
      simp only [Finset.sum_mul, ← mul_pow]
      exact Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun i _ ↦
        (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (hC i j) (norm_nonneg _))).mpr (hj i j)
    have hs : ‖v‖ ^ 2 ≤ (K / α) * ‖q‖ ^ 2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hα, mul_comm _ α]
      exact (hcoer v v.property).trans hen
    have htemp : ‖v‖ ≤ √(K / α) * ‖q‖ :=
      (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp (by
        rw [mul_pow, Real.sq_sqrt (div_nonneg hK hα.le)]
        exact hs)
    exact htemp.trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))

end ElmanSilvesterWathen.Chapter03
