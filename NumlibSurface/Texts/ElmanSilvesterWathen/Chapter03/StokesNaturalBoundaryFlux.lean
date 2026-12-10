/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Normed.Lp.SmoothApprox
import Numlib.FiniteElement.Conforming.Triangulation
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.Section02

/-!
# Elman, Silvester and Wathen, Chapter 3: A physical flux test on an exposed natural boundary region

This module accompanies Chapter 3 of [elman2014finite]. A smooth test supported in an exposed
boundary region detects a component of the physical outward normal in the surface integral.
-/

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace

noncomputable section

variable {d : ℕ} {Ω : Opens (FlowSpace d)} {B : BoundaryData Ω}
variable (T : B.TraceFamily)

local notation "V" => FlowSpace d
local notation "X" => StokesVelocity Ω

set_option maxHeartbeats 1600000 in
-- Density on the exposed patch detects a nonzero component of the physical normal.
/-- A smooth test supported in an exposed boundary region detects a component
of the physical outward normal in the surface integral. -/
theorem exists_smooth_normal_pairing_ne_zero {O : Set V} (hO : IsOpen O)
    (hσ : B.σ O ≠ 0) : ∃ (i : Fin d) (f : V → ℝ), ContDiff ℝ ∞ f ∧
      tsupport f ⊆ O ∧ (∫ x in O, B.ν x i * f x ∂B.σ) ≠ 0 := by
  let τ := B.σ.restrict O
  let hmem (i : Fin d) : MemLp (fun x => B.ν x i) 2 τ :=
    MemLp.of_bound ((B.aestronglyMeasurable_ν_apply i).mono_measure Measure.restrict_le_self)
      1 (ae_mono Measure.restrict_le_self (B.ae_abs_ν_apply_le i))
  let n (i : Fin d) : Lp ℝ 2 τ := (hmem i).toLp (fun x => B.ν x i)
  have hn : ∃ i, n i ≠ 0 := by
    by_contra! hz
    have hzero (i : Fin d) : ∀ᵐ x ∂τ, B.ν x i = 0 :=
      (hmem i).coeFn_toLp.symm.trans (Lp.eq_zero_iff_ae_eq_zero.mp (hz i))
    have hvoid : ∀ᵐ x ∂τ, False := by
      filter_upwards [ae_all_iff.2 hzero, ae_mono Measure.restrict_le_self B.ae_norm_ν]
        with x hx hunit
      have hν : B.ν x = 0 := PiLp.ext (fun i => hx i)
      simp [hν] at hunit
    apply hσ
    simpa [ae_iff, τ] using hvoid
  obtain ⟨i, hi⟩ := hn
  let F := innerSL ℝ (n i)
  have hd := Lp.dense_contDiff_tsupport_subset (F := ℝ) (μ := B.σ) (p := 2)
    hO ENNReal.ofNat_ne_top
  by_contra! h
  have hclosed : IsClosed {f : Lp ℝ 2 τ | F f = 0} :=
    isClosed_eq F.continuous continuous_const
  have hF : F (n i) = 0 := by
    apply hclosed.closure_subset_iff.2 ?_ (hd (n i))
    rintro f ⟨g, hfg, _, hgs, hgO⟩
    change ⟪n i, f⟫_ℝ = 0
    rw [L2.inner_eq_integral_mul]
    exact (integral_congr_ae ((hmem i).coeFn_toLp.mul hfg)).trans (h i g hgs hgO)
  exact hi (inner_self_eq_zero.mp hF)

set_option maxHeartbeats 2400000 in
-- The compactly supported ambient coordinate test has its exact trace on every boundary face.
/-- An open set disjoint from the essential boundary and of positive surface
measure gives a homogeneous velocity test with nonzero total outward flux. -/
theorem exists_stokesMixed_nonzero_flux_of_open {Γ O : Set V} (hΓ : MeasurableSet Γ)
    (hO : IsOpen O) (hΓO : Disjoint Γ O) (hσ : B.σ O ≠ 0) :
    ∃ w : (stokesBoundaryTrace Ω T Γ).ker,
      (∫ x in (Ω : Set V), stokesDivergence Ω w x) ≠ 0 := by
  obtain ⟨i, f, hf, hfO, hpair⟩ := exists_smooth_normal_pairing_ne_zero (B := B) hO hσ
  have hf₁ : ContDiff ℝ 1 f := hf.of_le (by simp)
  obtain ⟨u, hu⟩ : ∃ u : SobolevEuclidean d 1 2 Ω,
      fn u =ᵐ[volume.restrict (Ω : Set V)] f :=
    ((ContDiff.memSobolev_of_isBounded B.isBounded hf₁ 2).memSobolevMultiIndex
      (b := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis)).exists_sobolevMultiIndex
  let w : X := PiLp.single 2 i u
  have hwi : w i = u := by simp [w]
  have hwj {j : Fin d} (hj : j ≠ i) : w j = 0 := by simp [w, hj]
  have htrace : (T.traceL 2 ENNReal.ofNat_ne_top (w i) : V → ℝ) =ᵐ[B.σ] f := by
    rw [hwi]
    exact T.traceL_ae_eq 2 ENNReal.ofNat_ne_top u f hu hf.continuous.continuousOn
  have hw : stokesBoundaryTrace Ω T Γ w = 0 := by
    apply PiLp.ext
    intro j
    rw [stokesBoundaryTrace_apply, PiLp.zero_apply]
    change poissonBoundaryTrace T Γ (w j) = 0
    by_cases hji : j = i
    · subst j
      apply Lp.eq_zero_iff_ae_eq_zero.mpr
      have ht : (T.traceL 2 ENNReal.ofNat_ne_top (w i) : V → ℝ) =ᵐ[B.σ.restrict Γ] f :=
        ae_mono Measure.restrict_le_self htrace
      refine (poissonBoundaryTrace_ae_eq T Γ (w i)).trans (ht.trans ?_)
      filter_upwards [ae_restrict_mem hΓ] with x hx
      exact image_eq_zero_of_notMem_tsupport (fun hs => (Set.disjoint_left.mp hΓO hx (hfO hs)))
    · rw [hwj hji, map_zero]
  refine ⟨⟨w, hw⟩, ?_⟩
  change (∫ x in (Ω : Set V), stokesDivergence Ω w x) ≠ 0
  rw [stokesDivergence_integral_eq_flux Ω T, Finset.sum_eq_single i]
  · have hentry : (fun x => B.ν x i * T.traceL 2 ENNReal.ofNat_ne_top (w i) x) =ᵐ[B.σ]
        (fun x => B.ν x i * f x) := by
      filter_upwards [htrace] with x hx
      exact congrArg (B.ν x i * ·) hx
    have hfull : (∫ x in O, B.ν x i * f x ∂B.σ) = ∫ x, B.ν x i * f x ∂B.σ := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      have hz : f x = 0 := image_eq_zero_of_notMem_tsupport (fun ht => hx (hfO ht))
      rw [hz, mul_zero]
    rw [integral_congr_ae hentry, ← hfull]
    exact hpair
  · intro j _ hj
    rw [hwj hj, map_zero]
    apply integral_eq_zero_of_ae
    filter_upwards [Lp.coeFn_zero ℝ 2 B.σ] with x hx
    change B.ν x j * (0 : Lp ℝ 2 B.σ) x = 0
    rw [hx, Pi.zero_apply, mul_zero]
  · simp

end
end ElmanSilvesterWathen.Chapter03
