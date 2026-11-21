/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter10.Section02

/-! # Weak normal data and outflow energy for the lifted heat equation -/

open Filter MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped ENNReal InnerProductSpace RealInnerProductSpace

namespace ElmanSilvesterWathen.Chapter10

open Chapter01 Chapter06

noncomputable section

set_option maxHeartbeats 1200000 in
-- The weak inner product uses a separate restricted measure for each boundary component.
/-- A classical homogeneous natural condition annihilates the weak
normal-trace pairing against every zero-Dirichlet test. -/
theorem mixedHeat_normalTrace_pairing {d : ℕ} {Ω : Opens (FlowSpace d)}
    {B : BoundaryData Ω} (T : B.TraceFamily) {ΓD : Set (FlowSpace d)}
    (hΓD : MeasurableSet ΓD) (U : SobolevEuclidean d 2 2 Ω)
    {u : FlowSpace d → ℝ} (hu : ContDiffOn ℝ 1 u (Ω : Set (FlowSpace d)))
    (hU : fn U =ᵐ[volume.restrict (Ω : Set (FlowSpace d))] u)
    {D : FlowSpace d → FlowSpace d →L[ℝ] ℝ}
    (hD : ContinuousOn D (closure (Ω : Set (FlowSpace d))))
    (hDu : EqOn D (fderiv ℝ u) (Ω : Set (FlowSpace d)))
    (hN : ∀ᵐ x ∂B.σ.restrict (frontier (Ω : Set (FlowSpace d)) \ ΓD), D x (B.ν x) = 0)
    (v : poissonHomogeneousTraceSpace Ω (poissonBoundaryTrace T ΓD)) :
    ⟪(T.memLp_normalTrace U).toLp (T.normalTrace U),
      T.traceL 2 ENNReal.ofNat_ne_top v⟫_ℝ = 0 := by
  let nU : Lp ℝ 2 B.σ := (T.memLp_normalTrace U).toLp (T.normalTrace U)
  let tv : Lp ℝ 2 B.σ := T.traceL 2 ENNReal.ofNat_ne_top (v : SobolevEuclidean d 1 2 Ω)
  have hNormal : T.normalTrace U =ᵐ[B.σ] fun x => D x (B.ν x) :=
    Chapter01.poissonNormalTrace_ae_eq (n := d) (Ω := Ω) (B := B) T
      (u := u) hu (w := U) hU (D := D) hD hDu
  have hLp := (T.memLp_normalTrace U).coeFn_toLp
  have hU' : (nU : FlowSpace d → ℝ) =ᵐ[B.σ] fun x => D x (B.ν x) := by
    exact Filter.EventuallyEq.trans hLp hNormal
  have hv : (tv : FlowSpace d → ℝ) =ᵐ[B.σ.restrict ΓD] 0 := by
    have hz := poissonBoundaryTrace_ae_eq (n := d) T ΓD (v : SobolevEuclidean d 1 2 Ω)
    exact Filter.EventuallyEq.trans hz.symm (Lp.eq_zero_iff_ae_eq_zero.mp v.property)
  have hN' := (ae_restrict_iff' (isClosed_frontier.measurableSet.diff hΓD)).mp hN
  have hv' := (ae_restrict_iff' hΓD).mp hv
  change ⟪nU, tv⟫_ℝ = 0
  rw [L2.inner_eq_integral_mul, ← integral_zero (μ := B.σ) (α := (FlowSpace d)) (G := ℝ)]
  apply integral_congr_ae
  filter_upwards [hU', hv', hN', B.ae_mem_frontier] with x hx hvx hnx hfront
  by_cases h : x ∈ ΓD
  · simp [show tv x = 0 from hvx h]
  · simp [hx, hnx ⟨hfront, h⟩]

set_option maxHeartbeats 1000000 in
-- The volume, boundary, and Sobolev orders are independent in the two identities.
/-- **Equations (10.14)–(10.15)** of [elman2014finite]. The mixed boundary
conditions give the weak equation, and solenoidal wind with nonnegative
normal outflow contributes the exact nonnegative diagonal flux. -/
theorem rampedLift_mixed_boundary_and_flux {d : ℕ} {Ω : Opens (FlowSpace d)}
    {B : BoundaryData Ω} (T : B.TraceFamily)
    (hd : SobolevEuclidean.HasSmoothDensity d 2 Ω) {ΓD : Set (FlowSpace d)} (hΓD : MeasurableSet ΓD)
    {W : FlowSpace d → (FlowSpace d)} (hW₀ : ContinuousOn W (closure (Ω : Set (FlowSpace d))))
    (hW : ContDiffOnClosure ℝ 1 W (Ω : Set (FlowSpace d)))
    (hdiv : EuclideanSpace.div W =ᵐ[volume.restrict (Ω : Set (FlowSpace d))] 0)
    (hflow : ∀ᵐ x ∂B.σ.restrict (frontier (Ω : Set (FlowSpace d)) \ ΓD), 0 ≤ ⟪W x, B.ν x⟫_ℝ)
    (ε : ℝ) (f a : poissonL2 Ω) (U : SobolevEuclidean d 2 2 Ω)
    {u : FlowSpace d → ℝ} (hu : ContDiffOn ℝ 2 u (Ω : Set (FlowSpace d)))
    (hU : fn U =ᵐ[volume.restrict (Ω : Set (FlowSpace d))] u)
    {D : FlowSpace d → FlowSpace d →L[ℝ] ℝ}
    (hD : ContinuousOn D (closure (Ω : Set (FlowSpace d))))
    (hDu : EqOn D (fderiv ℝ u) (Ω : Set (FlowSpace d)))
    (hN : ∀ᵐ x ∂B.σ.restrict (frontier (Ω : Set (FlowSpace d)) \ ΓD), D x (B.ν x) = 0)
    (hf : ((f - a : poissonL2 Ω) : FlowSpace d → ℝ) =ᵐ[volume.restrict (Ω : Set (FlowSpace d))]
      convectionDiffusionOperator ε (fun x => closureWindLp B hW₀ x) u) :
    let w := closureWindLp B hW₀
    let U₁ := toLowerOrderL ℝ (EuclideanSpace.basisFun (Fin d) ℝ).toBasis 2 Ω volume
      (by decide : (1 : ℕ) ≤ 2) U
    ∀ v : poissonHomogeneousTraceSpace Ω (poissonBoundaryTrace T ΓD),
      Elliptic.load Ω a v + convectionDiffusionForm Ω ε w U₁ v = Elliptic.load Ω f v ∧
      ∃ flux : ℝ, convectionForm Ω w v v = flux ∧ 0 ≤ flux ∧
        flux = (∫ x in frontier (Ω : Set (FlowSpace d)) \ ΓD,
          (T.traceL 2 ENNReal.ofNat_ne_top v : FlowSpace d → ℝ) x ^ 2 *
            ⟪W x, B.ν x⟫_ℝ ∂B.σ) / 2 := by
  intro w U₁ v
  refine ⟨equation_10_14 T ΓD ε w f a U hu hU hf
    (mixedHeat_normalTrace_pairing T hΓD U (hu.of_le (by decide)) hU hD hDu hN) v, ?_⟩
  let flux := (∫ x in frontier (Ω : Set (FlowSpace d)) \ ΓD,
    (T.traceL 2 ENNReal.ofNat_ne_top v : FlowSpace d → ℝ) x ^ 2 * ⟪W x, B.ν x⟫_ℝ ∂B.σ) / 2
  refine ⟨flux, ?_, ?_, rfl⟩
  · have h := convectionForm_symm T hd hW₀ hW hdiv hΓD
      (v : SobolevEuclidean d 1 2 Ω) v v.property
    dsimp [flux, w]
    simp only [pow_two]
    linarith only [h]
  · exact div_nonneg (integral_nonneg_of_ae
      (hflow.mono fun x hx => mul_nonneg (sq_nonneg _) hx)) (by norm_num)

end
end ElmanSilvesterWathen.Chapter10
