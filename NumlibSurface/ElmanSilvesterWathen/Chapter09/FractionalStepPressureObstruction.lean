/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.InnerProductSpace.WeakCompactness
import NumlibSurface.ElmanSilvesterWathen.Chapter09.FractionalStepDiscreteProjection
import NumlibSurface.ElmanSilvesterWathen.Chapter09.FractionalStepProjectionBoundary
import NumlibSurface.ElmanSilvesterWathen.Chapter08.PerturbationEnergy

/-! # The boundary condition for uniform energy control of pressure corrections -/

namespace ElmanSilvesterWathen.Chapter09

open Chapter03 Chapter10 ContinuousLinearMap Filter Matrix MeasureTheory Module Set
  SobolevMultiIndex TopologicalSpace
open scoped InnerProductSpace Topology

noncomputable section

private theorem mem_ker_of_bounded_convergence
    {H Y Z : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
    (G : H →L[ℝ] Y) (hG : Function.Injective G) (T : H →L[ℝ] Z)
    (u : ℕ → H) (g : H) (hu : ∀ j, T (u j) = 0)
    (hlim : Tendsto (fun j => G (u j)) atTop (𝓝 (G g)))
    {C : ℝ} (hC : ∀ j, ‖u j‖ ≤ C) : T g = 0 := by
  obtain ⟨ι, w, hι, hw⟩ := exists_subseq_weak_tendsto (𝕜 := ℝ) hC
  have hGw : G w = G g := by
    apply ext_inner_right ℝ
    intro y
    have h₁ := hw (G.adjoint y)
    simp only [adjoint_inner_right] at h₁
    have hc : Continuous (fun v : Y => ⟪v, y⟫_ℝ) := continuous_id.inner continuous_const
    have h₂ := (hc.tendsto (G g)).comp (hlim.comp hι.tendsto_atTop)
    exact tendsto_nhds_unique h₁ h₂
  rw [← hG hGw]
  apply ext_inner_right ℝ
  intro z
  have h := hw (T.adjoint z)
  simp only [adjoint_inner_right, hu, inner_zero_left] at h
  simpa only [inner_zero_left] using (tendsto_nhds_unique h tendsto_const_nhds)

variable {d : ℕ} {Ω : Opens (FlowSpace d)} {BD : BoundaryData Ω}
local notation "U" => StokesVelocity Ω
local notation "𝔟" => OrthonormalBasis.toBasis (EuclideanSpace.basisFun (Fin d) ℝ)
local notation "lower" => toLowerOrderL ℝ 𝔟 2 Ω volume (by decide : 1 ≤ 2)

set_option maxHeartbeats 1300000 in
-- Each mass component is the first weak derivative of the pressure.
/-- The physical pressure gradient pairing is the velocity mass pairing
with the Sobolev gradient when the pressure has two weak derivatives. -/
theorem fractionalStepPressureGradient_massPairing
    (p : SobolevEuclidean d 2 2 Ω) (w : U) :
    pressureGradientForm Ω (lower p) w =
      ⟪velocityToL2 Ω (fractionalStepPressureGradient Ω p), velocityToL2 Ω w⟫_ℝ := by
  rw [pressureGradientForm_apply, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  change ⟪weakDeriv (lower p) (MultiIndexLE.single i), fnL ℝ 𝔟 1 2 Ω volume (w i)⟫_ℝ =
    ⟪fnL ℝ 𝔟 1 2 Ω volume (partialDerivL ℝ 𝔟 2 Ω volume i p),
      fnL ℝ 𝔟 1 2 Ω volume (w i)⟫_ℝ
  rw [fnL_partialDerivL, weakDeriv_toLowerOrderL_single]

/-- A strong spatial mass limit of uniformly energy-bounded homogeneous
velocity approximations has homogeneous physical trace. A pressure gradient
with nonzero trace therefore cannot be approximated in mass by no-slip
corrections with a common Sobolev bound. -/
theorem fractionalStepPressureGradient_no_uniformBound
    (T : BD.TraceFamily) (p : SobolevEuclidean d 2 2 Ω)
    (hp : stokesBoundaryTrace Ω T univ (fractionalStepPressureGradient Ω p) ≠ 0)
    (u : ℕ → U) (hu : ∀ j, stokesBoundaryTrace Ω T univ (u j) = 0)
    (hlim : Tendsto (fun j => velocityToL2 Ω (u j)) atTop
      (𝓝 (velocityToL2 Ω (fractionalStepPressureGradient Ω p)))) :
    ¬∃ C : ℝ, ∀ j, ‖u j‖ ≤ C := by
  rintro ⟨C, hC⟩
  exact hp (mem_ker_of_bounded_convergence (velocityToL2 Ω) (Chapter08.velocityToL2_injective Ω)
    (stokesBoundaryTrace Ω T univ) u (fractionalStepPressureGradient Ω p) hu hlim hC)

set_option maxHeartbeats 1900000 in
-- The physical mass correction is tested against the difference of two discrete velocities.
/-- The actual split pressure correction is the best physical mass
approximation of the weak gradient in an impermeable discrete velocity
space. -/
theorem fractionalStepMassCorrection_bestApprox
    {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n]
    {X : Submodule ℝ U} {Y : Submodule ℝ (StokesPressure Ω)}
    (T : BD.TraceFamily) (φ : Basis n ℝ X) (ψ : Basis m ℝ Y) (p : m → ℝ)
    (q : SobolevEuclidean d 2 2 Ω)
    (hp : weakDeriv (lower q) 0 = (ψ.equivFun.symm p : StokesPressure Ω))
    (hN : ∀ w : X, pressureGradientNormalTrace T univ w = 0) :
    let Q := unsteadyVelocityMass Ω φ
    let B := (stokesMatrixForms Ω φ ψ 0).divergence
    let z := φ.equivFun.symm (Q⁻¹ *ᵥ (Bᵀ *ᵥ p))
    let g := velocityToL2 Ω (fractionalStepPressureGradient Ω q)
    ∀ w : X, ‖g - velocityToL2 Ω z‖ ≤ ‖g - velocityToL2 Ω w‖ := by
  intro Q B z g w
  let I := velocityToL2 Ω
  have ho (r : X) : ⟪g - I z, I r⟫_ℝ = 0 := by
    have h := fractionalStepMassCorrection_projectedGradient T φ ψ p (lower q) hp hN r
    change unsteadyVelocityMassForm Ω z r = pressureGradientForm Ω (lower q) r at h
    rw [unsteadyVelocityMassForm_eq_pairing, velocityMassPairing,
      fractionalStepPressureGradient_massPairing] at h
    change ⟪I z, I r⟫_ℝ = ⟪g, I r⟫_ℝ at h
    rw [inner_sub_left, h, sub_self]
  have hz : I (↑(w - z) : U) = I w - I z := (I).map_sub _ _
  have hortho := ho (w - z)
  rw [hz] at hortho
  have hw : g - I w = (g - I z) - (I w - I z) := by abel
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  change ‖g - I z‖ ^ 2 ≤ ‖g - I w‖ ^ 2
  conv_rhs => rw [hw, norm_sub_sq_real, hortho, mul_zero, sub_zero]
  exact le_add_of_nonneg_right (sq_nonneg _)

set_option maxHeartbeats 3300000 in
-- Reconstruct the mass correction on each grid and use the physical trace in the weak limit.
/-- If enclosed trial spaces approximate the gradient in mass, the actual
pressure corrections cannot have a uniform Sobolev bound when the
limiting pressure gradient has nonzero physical trace. -/
theorem fractionalStepMassCorrection_no_uniformBound
    {n m : ℕ → Type*} [∀ j, Fintype (n j)] [∀ j, Fintype (m j)] [∀ j, DecidableEq (n j)]
    (T : BD.TraceFamily) (X : ℕ → Submodule ℝ U) (Y : ℕ → Submodule ℝ (StokesPressure Ω))
    (φ : ∀ j, Basis (n j) ℝ (X j)) (ψ : ∀ j, Basis (m j) ℝ (Y j))
    (p : ∀ j, m j → ℝ) (q : SobolevEuclidean d 2 2 Ω)
    (hp : ∀ j, weakDeriv (lower q) 0 = ((ψ j).equivFun.symm (p j) : StokesPressure Ω))
    (htrace : stokesBoundaryTrace Ω T univ (fractionalStepPressureGradient Ω q) ≠ 0)
    (hX : ∀ (j : ℕ) (w : X j), stokesBoundaryTrace Ω T univ w = 0)
    (hApprox : ∀ δ > 0, ∀ᶠ j in atTop, ∃ w : X j,
      ‖velocityToL2 Ω (fractionalStepPressureGradient Ω q) - velocityToL2 Ω w‖ < δ) :
    let Q (j : ℕ) := unsteadyVelocityMass Ω (φ j)
    let B (j : ℕ) := (stokesMatrixForms Ω (φ j) (ψ j) 0).divergence
    let z (j : ℕ) : U := (φ j).equivFun.symm ((Q j)⁻¹ *ᵥ ((B j)ᵀ *ᵥ p j))
    ¬∃ C : ℝ, ∀ j, ‖z j‖ ≤ C := by
  intro Q B z
  have hN (j : ℕ) (w : X j) : pressureGradientNormalTrace T univ w = 0 := by
    apply pressureGradientNormalTrace_eq_zero_of_components
    intro i
    exact congrArg (fun t : StokesBoundaryValues (BD.σ.restrict univ) => t i) (hX j w)
  have hlim : Tendsto (fun j => velocityToL2 Ω (z j)) atTop
      (𝓝 (velocityToL2 Ω (fractionalStepPressureGradient Ω q))) := by
    rw [Metric.tendsto_nhds]
    intro δ hδ
    filter_upwards [hApprox δ hδ] with j hj
    obtain ⟨w, hw⟩ := hj
    rw [dist_eq_norm, norm_sub_rev]
    exact (fractionalStepMassCorrection_bestApprox T (φ j) (ψ j) (p j) q
      (hp j) (hN j) w).trans_lt hw
  exact fractionalStepPressureGradient_no_uniformBound T q htrace z
    (fun j => hX j ((φ j).equivFun.symm ((Q j)⁻¹ *ᵥ ((B j)ᵀ *ᵥ p j)))) hlim

set_option maxHeartbeats 2000000 in
-- An affine potential has a constant nonzero trace in its corresponding velocity component.
/-- Even an affine physical pressure can have a nonzero gradient trace.
A constant pressure gauge shift leaves this example unchanged. -/
theorem fractionalStepAffinePressure_gradient_trace_ne_zero
    (T : BD.TraceFamily) (hσ : BD.σ ≠ 0) (a : Fin d) (c : ℝ) :
    ∃ p : SobolevEuclidean d 2 2 Ω,
      fn p =ᵐ[volume.restrict (Ω : Set (FlowSpace d))] (fun x => x a - c) ∧
      stokesBoundaryTrace Ω T univ (fractionalStepPressureGradient Ω p) ≠ 0 := by
  let V := FlowSpace d
  let L : V →L[ℝ] ℝ := EuclideanSpace.proj a
  let f (x : V) := L x - c
  have hf : ContDiff ℝ 2 f := L.contDiff.sub contDiff_const
  have hm : MemSobolev f 2 2 Ω volume := hf.memSobolev_of_isBounded BD.isBounded 2
  obtain ⟨p, hp⟩ := (hm.memSobolevMultiIndex (b := 𝔟)).exists_sobolevMultiIndex
  refine ⟨p, hp, ?_⟩
  let u := fractionalStepPressureGradient Ω p
  have hp₁ : fn (lower p) =ᵐ[volume.restrict (Ω : Set V)] f :=
    (EventuallyEq.of_eq (fn_toLowerOrder (by decide : 1 ≤ 2) p)).trans hp
  have hdiff : ∀ x : V, fderiv ℝ f x = L := fun x =>
    (L.hasFDerivAt.sub_const c).fderiv
  have hgrad : fn (u a) =ᵐ[volume.restrict (Ω : Set V)] fun _ => 1 := by
    change (fnL ℝ 𝔟 1 2 Ω volume (partialDerivL ℝ 𝔟 2 Ω volume a p) : V → ℝ) =ᵐ[_] _
    rw [fnL_partialDerivL, ← weakDeriv_toLowerOrderL_single a p]
    have hd : ContDiffOn ℝ 1 f (Ω : Set V) := (hf.of_le (by norm_num)).contDiffOn
    have hh := Elliptic.weakDeriv_single_ae_eq_fderiv_of_contDiffOn Ω hd hp₁ a
    filter_upwards [hh] with x hx
    rw [hx, hdiff]
    simp [L]
  intro hu
  have ha : Chapter01.poissonBoundaryTrace T univ (u a) = 0 :=
    congrArg (fun t : StokesBoundaryValues (BD.σ.restrict univ) => t a) hu
  have hz : (T.traceL 2 ENNReal.ofNat_ne_top (u a) : V → ℝ) =ᵐ[BD.σ] 0 := by
    have h := (Chapter01.poissonBoundaryTrace_ae_eq T univ (u a)).symm.trans
      (Lp.eq_zero_iff_ae_eq_zero.mp ha)
    simpa only [Measure.restrict_univ] using h
  have ht := T.traceL_ae_eq 2 ENNReal.ofNat_ne_top (u a) (fun _ => 1) hgrad continuousOn_const
  have hfalse : ∀ᵐ _x ∂BD.σ, False :=
    (ht.symm.trans hz).mono fun _ hx => one_ne_zero hx
  apply hσ
  apply Measure.measure_univ_eq_zero.mp
  simpa only [not_false_eq_true, Set.ofPred_true] using ae_iff.mp hfalse

end

end ElmanSilvesterWathen.Chapter09
