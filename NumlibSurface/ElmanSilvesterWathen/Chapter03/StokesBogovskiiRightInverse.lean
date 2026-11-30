/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Normed.Lp.SmoothApprox
import Numlib.Analysis.Normed.Operator.Unbounded.Basic
import Numlib.Analysis.Normed.Operator.HilbertRightInverse
import Numlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import NumlibSurface.ElmanSilvesterWathen.Chapter03.EnclosedContinuousStokes
import NumlibSurface.ElmanSilvesterWathen.Chapter03.StokesBogovskiiBoundedSmooth

/-!
# Elman, Silvester and Wathen, Chapter 3: Physical divergence lifts on domains star-shaped with respect to a ball

A normalized bump gives a continuous correction from the dense compactly supported smooth pressures
to the mean-zero pressure space. The compactly supported Bogovskiĭ lift is uniformly bounded on this
dense class. Successive lifts of approximated residuals converge in the closed homogeneous velocity
space, giving an exact lift for arbitrary L² data. This material accompanies Chapter 3 of
[elman2014finite].
-/

open MeasureTheory Set TopologicalSpace SobolevMultiIndex
open scoped ContDiff ENNReal InnerProductSpace

noncomputable section

namespace ElmanSilvesterWathen.Chapter03

variable {d : ℕ}

local notation "V" => FlowSpace (d + 2)
local notation "μ[" Ω "]" => Measure.restrict (volume : Measure V) (Ω : Set V)

/-- Homogeneous Sobolev velocities have mean-zero divergence, by testing on
the dense compactly supported class and passing to the limit. -/
theorem stokesDivergence_mem_meanZero_of_zeroBoundary {Ω : Opens V}
    [IsFiniteMeasure μ[Ω]] (v : stokesZeroBoundaryVelocity Ω) :
    stokesDivergence Ω v ∈ stokesMeanZeroPressure Ω := by
  let X := stokesZeroBoundaryVelocity Ω
  let b := (innerSL ℝ (stokesConstantPressure Ω)).comp ((stokesDivergence Ω).comp X.subtypeL)
  have hclosed : IsClosed {w : X | b w = 0} := isClosed_eq b.continuous continuous_const
  apply hclosed.closure_subset_iff.mpr ?_ (dense_stokesSmoothZeroBoundaryVelocities Ω v)
  rintro w ⟨φ, hφ⟩
  change ⟪stokesConstantPressure Ω, stokesDivergence Ω w⟫_ℝ = 0
  rw [stokesDivergence_apply, inner_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  let f : V → ℝ := φ i
  have hf : ContDiff ℝ 1 f := (φ i).contDiff.of_le (by simp)
  have hd := SobolevEuclidean.weakDeriv_single_ae_eq_fderiv
    ((w : StokesVelocity Ω) i) hf (hφ i) i
  rw [stokesConstantPressure_inner, integral_congr_ae hd]
  have hD : tsupport (fun x ↦ fderiv ℝ f x (EuclideanSpace.single i 1)) ⊆ (Ω : Set V) :=
    (tsupport_fderiv_apply_subset ℝ _).trans (φ i).tsupport_subset
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun x hx ↦ image_eq_zero_of_notMem_tsupport (fun hx' ↦ hx (hD hx')))]
  exact integral_fderiv_apply_eq_zero_of_contDiff hf (φ i).hasCompactSupport _


/-- The physical divergence as a bounded map from homogeneous velocities
to mean-zero pressures. -/
def stokesZeroBoundaryDivergence (Ω : Opens V) [IsFiniteMeasure μ[Ω]] :
    stokesZeroBoundaryVelocity Ω →L[ℝ] stokesMeanZeroPressure Ω :=
  ((stokesDivergence Ω).comp (stokesZeroBoundaryVelocity Ω).subtypeL).codRestrict
    (stokesMeanZeroPressure Ω) stokesDivergence_mem_meanZero_of_zeroBoundary

/-- Forgetting the zero-mean constraint recovers the original weak divergence. -/
@[simp]
theorem stokesZeroBoundaryDivergence_coe_apply {Ω : Opens V} [IsFiniteMeasure μ[Ω]]
    (v : stokesZeroBoundaryVelocity Ω) :
    (↑(stokesZeroBoundaryDivergence Ω v) : StokesPressure Ω) = stokesDivergence Ω v := rfl

private theorem dense_stokesMeanZero_compactSupport {Ω : Opens V}
    [IsFiniteMeasure μ[Ω]] {η : V → ℝ} (hη : ContDiff ℝ ∞ η)
    (hηc : HasCompactSupport η) (hηs : tsupport η ⊆ Ω) (hηint : ∫ x, η x = 1) :
    Dense {q : stokesMeanZeroPressure Ω | ∃ f : V → ℝ,
      (⇑(q : StokesPressure Ω) : V → ℝ) =ᵐ[μ[Ω]] f ∧
      HasCompactSupport f ∧ ContDiff ℝ ∞ f ∧ tsupport f ⊆ Ω} := by
  let P := StokesPressure Ω
  let Q := stokesMeanZeroPressure Ω
  let m := innerSL ℝ (stokesConstantPressure Ω)
  have hηLp : MemLp η 2 μ[Ω] := hη.continuous.memLp_of_hasCompactSupport hηc
  let a : P := hηLp.toLp η
  have ha : m a = 1 := by
    change ⟪stokesConstantPressure Ω, a⟫_ℝ = 1
    rw [stokesConstantPressure_inner, integral_congr_ae hηLp.coeFn_toLp]
    rwa [setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx ↦ image_eq_zero_of_notMem_tsupport (fun hx' ↦ hx (hηs hx')))]
  let N : P →L[ℝ] P := ContinuousLinearMap.id ℝ P - m.smulRight a
  have hN (p : P) : N p ∈ Q := by
    change m (p - m p • a) = 0
    rw [map_sub, map_smul, ha, smul_eq_mul, mul_one, sub_self]
  let Qproj := N.codRestrict Q hN
  have hP : Function.Surjective Qproj := by
    intro q
    refine ⟨q, Subtype.ext ?_⟩
    have hq : m q = 0 := q.property
    change (q : P) - m q • a = q
    rw [hq, zero_smul, sub_zero]
  have hsource :=
    Lp.dense_contDiff_tsupport_subset (F := ℝ) (μ := volume) (p := 2)
      Ω.isOpen ENNReal.ofNat_ne_top
  refine (hP.denseRange.dense_image Qproj.continuous hsource).mono ?_
  rintro _ ⟨p, ⟨f, hpf, hfc, hf, hfs⟩, rfl⟩
  let θ (x : V) := m p • η x
  let f₀ := f - θ
  have hθs : tsupport θ ⊆ tsupport η := by
    apply closure_mono
    intro x hx
    by_contra hn
    exact hx (by change m p • η x = 0; rw [show η x = 0 from not_not.mp hn, smul_zero])
  have hθc : HasCompactSupport θ := hηc.of_isClosed_subset (isClosed_tsupport _) hθs
  have hθ : ContDiff ℝ ∞ θ := hη.const_smul (m p)
  have hs : tsupport f₀ ⊆ (Ω : Set V) :=
    (tsupport_sub f θ).trans (union_subset hfs (hθs.trans hηs))
  refine ⟨f₀, ?_, hfc.sub hθc, hf.sub hθ, hs⟩
  change (⇑(p - m p • a) : V → ℝ) =ᵐ[μ[Ω]] _
  refine (Lp.coeFn_sub p (m p • a)).trans ?_
  have hae := (Lp.coeFn_smul (m p) a).trans (hηLp.coeFn_toLp.const_smul (m p))
  exact hpf.sub hae

set_option maxHeartbeats 2400000 in
-- Construct the dense residual approximants in the two Sobolev subtypes.
/-- A bounded domain star-shaped with respect to a ball admits exact
physical divergence lifts in the homogeneous Sobolev space for every
mean-zero L² pressure. -/
theorem exists_uniform_stokesDivergenceLift_starShapedBall {Ω : Opens V}
    [IsFiniteMeasure μ[Ω]] (hbounded : Bornology.IsBounded (Ω : Set V))
    {c : V} {r : ℝ} (hr : 0 < r) (hball : Metric.ball c r ⊆ (Ω : Set V))
    (hstar : ∀ y ∈ Metric.ball c r, StarConvex ℝ y (Ω : Set V)) :
    ∃ L > 0, ∀ q : stokesMeanZeroPressure Ω,
      ∃ v : stokesZeroBoundaryVelocity Ω, stokesDivergence Ω v = q ∧ ‖v‖ ≤ L * ‖q‖ := by
  obtain ⟨R, hR, hΩ⟩ := hbounded.subset_ball_lt 0 (0 : V)
  obtain ⟨C, hC, hlift⟩ := exists_uniform_stokesDivergenceLift_of_compactSupport hR.le hΩ hr hstar
  obtain ⟨η, hη, hηc, hηs, hηint⟩ := EuclideanSpace.exists_normalized_bump_ball (c := c) hr
  have hd := dense_stokesMeanZero_compactSupport hη hηc (hηs.trans hball) hηint
  let X := stokesZeroBoundaryVelocity Ω
  let Q := stokesMeanZeroPressure Ω
  let D := stokesZeroBoundaryDivergence Ω
  let : CompleteSpace X := (isClosed_stokesZeroBoundaryVelocity Ω).completeSpace_coe
  have happrox (q : Q) : ∃ v : X, dist (D v) q ≤ 1 / 2 * ‖q‖ ∧ ‖v‖ ≤ (2 * C) * ‖q‖ := by
    by_cases hq : q = 0
    · subst q
      exact ⟨0, by simp⟩
    have hqpos := norm_pos_iff.mpr hq
    obtain ⟨p, hpball, hp⟩ := Metric.dense_iff.mp hd q (‖q‖ / 2) (half_pos hqpos)
    obtain ⟨f, hpf, hfc, hf, hfs⟩ := hp
    have hpdist := Metric.mem_ball.mp hpball
    obtain ⟨v, hv, hn⟩ := hlift p (hf.of_le (by simp)) hfc hfs hpf
    have hv' : D v = p := Subtype.ext hv
    refine ⟨v, ?_, ?_⟩
    · rw [hv']
      exact hpdist.le.trans_eq (by ring)
    · have hp : ‖p‖ ≤ 2 * ‖q‖ := by
        have hdiff : ‖p - q‖ < ‖q‖ / 2 := by simpa only [dist_eq_norm] using hpdist
        calc
          _ = ‖(p - q) + q‖ := by rw [sub_add_cancel]
          _ ≤ ‖p - q‖ + ‖q‖ := norm_add_le _ _
          _ ≤ _ := by linarith only [hdiff, norm_nonneg q]
      exact hn.trans ((mul_le_mul_of_nonneg_left hp hC.le).trans_eq (by ring))
  refine ⟨2 * (2 * C), by positivity, fun q ↦ ?_⟩
  obtain ⟨v, hv, hn⟩ := D.exists_preimage_norm_le_of_approx happrox q
  exact ⟨v, congrArg Subtype.val hv, hn⟩


set_option maxHeartbeats 2400000 in
-- The right inverse uses the Hilbert structure on the homogeneous Sobolev subtype.
/-- A bounded domain star-shaped with respect to a ball has a bounded
linear right inverse of the physical divergence on mean-zero L² pressures. -/
theorem exists_stokesDivergenceRightInverse_starShapedBall {Ω : Opens V}
    [IsFiniteMeasure μ[Ω]] (hbounded : Bornology.IsBounded (Ω : Set V))
    {c : V} {r : ℝ} (hr : 0 < r) (hball : Metric.ball c r ⊆ (Ω : Set V))
    (hstar : ∀ y ∈ Metric.ball c r, StarConvex ℝ y (Ω : Set V)) :
    ∃ L > 0, ∃ G : stokesMeanZeroPressure Ω →L[ℝ] stokesZeroBoundaryVelocity Ω,
      ‖G‖ ≤ L ∧ Function.RightInverse G (stokesZeroBoundaryDivergence Ω) := by
  obtain ⟨L, hL, hlift⟩ :=
    exists_uniform_stokesDivergenceLift_starShapedBall hbounded hr hball hstar
  let D := stokesZeroBoundaryDivergence Ω
  let : CompleteSpace (stokesZeroBoundaryVelocity Ω) :=
    (isClosed_stokesZeroBoundaryVelocity Ω).completeSpace_coe
  have hpre (q : stokesMeanZeroPressure Ω) :
      ∃ v : stokesZeroBoundaryVelocity Ω, D v = q ∧ ‖v‖ ≤ L * ‖q‖ := by
    obtain ⟨v, hv, hn⟩ := hlift q
    exact ⟨v, Subtype.ext hv, hn⟩
  obtain ⟨G, hG, hn⟩ := D.exists_rightInverse_norm_le_of_preimages hL.le hpre
  exact ⟨L, hL, G, hn, hG⟩

/-- **Equation (3.28)** for enclosed flow on a bounded domain star-shaped
with respect to a ball, using the physical boundary trace. -/
theorem continuousStokesInfSup_starShapedBall {Ω : Opens V} {B : BoundaryData Ω}
    (T : B.TraceFamily) {c : V} {r : ℝ} (hr : 0 < r)
    (hball : Metric.ball c r ⊆ (Ω : Set V))
    (hstar : ∀ y ∈ Metric.ball c r, StarConvex ℝ y (Ω : Set V)) :
    letI := B.isFiniteMeasure_volume_restrict
    ∃ γ > 0, continuousStokesInfSup Ω (stokesBoundaryTrace Ω T univ)
      (stokesMeanZeroPressure Ω) γ := by
  let := B.isFiniteMeasure_volume_restrict
  obtain ⟨L, hL, hlift⟩ :=
    exists_uniform_stokesDivergenceLift_starShapedBall B.isBounded hr hball hstar
  refine ⟨1 / L, one_div_pos.mpr hL,
    continuousStokesInfSup_of_divergenceLift Ω _ _ hL (fun q ↦ ?_)⟩
  obtain ⟨v, hv, hn⟩ := hlift q
  exact ⟨⟨v, stokesZeroBoundaryVelocity_le_ker_trace Ω T univ v.property⟩, hv, hn⟩

end ElmanSilvesterWathen.Chapter03
