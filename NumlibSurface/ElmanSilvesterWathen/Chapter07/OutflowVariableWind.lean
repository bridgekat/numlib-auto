/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter07.OutflowCoerciveVolume
import NumlibSurface.ElmanSilvesterWathen.Chapter07.OutflowHessianRegularity

/-! # A variable solenoidal wind on the physical coordinate outflow rectangle

Solenoidal perturbations of the constant horizontal wind preserve primal
and adjoint H² regularity on the same three-wall homogeneous trace space.
The perturbing wind is tangent to the natural boundary.
-/

open MeasureTheory SobolevMultiIndex TopologicalSpace
open scoped InnerProductSpace ENNReal

namespace ElmanSilvesterWathen.Chapter07

open Chapter01 Chapter06 Chapter11 EuclideanSpace Set

noncomputable section

local notation "V" => FlowSpace 2
local notation "D" => rectangularCavity (1 / 2) 1
local notation "μ" => volume.restrict (D : Set V)
private theorem width_pos : (0 : ℝ) < 1 / 2 := by norm_num

local notation "hL" => width_pos
local notation "K" => rectangularOutflowSpace hL zero_lt_one
local notation "T" => rectangularCavity_traceFamily hL zero_lt_one
local notation "B" => rectangularCavityBoundaryData hL zero_lt_one
local notation "Γ" => rectangularOutflowEssential (1 / 2) 1
local notation "H₁" => SobolevEuclidean 2 1 2 D
local notation "H₂" => SobolevEuclidean 2 2 2 D
local notation "F" => poissonL2 D
local notation "V₂" => poissonVolumeValue

private def lowerOrder : H₂ →L[ℝ] H₁ :=
  toLowerOrderL ℝ (basisFun (Fin 2) ℝ).toBasis 2 D volume (by decide)

private def volumeLoad : F →L[ℝ] H₁ →L[ℝ] ℝ :=
  (innerSL ℝ).bilinearComp (ContinuousLinearMap.id ℝ F) (V₂ : H₁ →L[ℝ] F)

private theorem volumeLoad_apply (f : F) (v : H₁) : volumeLoad f v = ⟪f, V₂ v⟫_ℝ := rfl

private theorem halfSquare_hess_le_norm (u : H₂) :
    Real.sqrt (poissonHessianSq u) ≤ ‖u‖ := by
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) (norm_nonneg _)).1
  have h : 0 ≤ poissonHessianSq u := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [Real.sq_sqrt h, definition_1_8]
  exact le_add_of_nonneg_left (sq_nonneg _)

private theorem windDerivative_add_local (s t : Lp V ⊤ μ) (u : H₁) :
    windDerivative D (s + t) u = windDerivative D s u + windDerivative D t u := by
  apply Lp.ext
  filter_upwards [coeFn_windDerivative D (s + t) u, coeFn_windDerivative D s u,
    coeFn_windDerivative D t u, Lp.coeFn_add s t,
    Lp.coeFn_add (windDerivative D s u) (windDerivative D t u)] with x h₀ h₁ h₂ hsum hadd
  rw [h₀, hsum, Pi.add_apply, inner_add_left, hadd, Pi.add_apply, h₁, h₂]

private theorem convectionDiffusion_wind_add_local (ε : ℝ) (s t : Lp V ⊤ μ) (u v : H₁) :
    convectionDiffusionForm D ε (s + t) u v =
      convectionDiffusionForm D ε s u v + convectionForm D t u v := by
  simp only [convectionDiffusionForm_apply, convectionForm_apply_inner, windDerivative_add_local,
    inner_add_left, add_assoc]

private theorem tangentPerturbation_skew {W : V → V} (hW : ContDiff ℝ 1 W)
    (hdiv : EuclideanSpace.div W =ᵐ[μ] 0)
    (htan : ∀ᵐ x ∂(B).σ.restrict (frontier (D : Set V) \ Γ), ⟪W x, (B).ν x⟫_ℝ = 0)
    (u v : H₁) (hv : v ∈ K) :
    convectionForm D (closureWindLp B hW.continuous.continuousOn) u v =
      -convectionForm D (closureWindLp B hW.continuous.continuousOn) v u := by
  have him := convectionForm_symm T (rectangularCavity_hasSmoothDensity hL zero_lt_one)
    hW.continuous.continuousOn (hW.contDiffOn.contDiffOnClosure (D).isOpen)
    hdiv (measurableSet_rectangularOutflowEssential _ _) u v hv
  have hzero : (∫ x in frontier (D : Set V) \ Γ,
      ((T).traceL 2 ENNReal.ofNat_ne_top u : V → ℝ) x *
        ((T).traceL 2 ENNReal.ofNat_ne_top v : V → ℝ) x * ⟪W x, (B).ν x⟫_ℝ ∂(B).σ) = 0 := by
    calc
      _ = ∫ x in frontier (D : Set V) \ Γ, (0 : ℝ) ∂(B).σ :=
        integral_congr_ae (htan.mono fun _ hx => by rw [hx, mul_zero])
      _ = 0 := by simp
  exact eq_neg_of_add_eq_zero_left (him.trans hzero)


set_option maxHeartbeats 4200000 in
-- The two volume perturbations have opposite signs on the common trace space.
/-- The half-square primal and adjoint outflow forms remain H²-regular
after adding a smooth divergence-free wind tangent to the outlet.
The bound may depend on the perturbing transport norm, with no
smallness threshold. -/
theorem convectionDiffusionOutflowHessianRegularity_tangentVariableWind {ε speed : ℝ}
    (hε : 0 < ε) (hs : 0 ≤ speed) {W : V → V} (hW : ContDiff ℝ 1 W)
    (hdiv : EuclideanSpace.div W =ᵐ[μ] 0)
    (htan : ∀ᵐ x ∂(B).σ.restrict (frontier (D : Set V) \ Γ), ⟪W x, (B).ν x⟫_ℝ = 0) :
    let t := closureWindLp B hW.continuous.continuousOn
    ∃ Cp Ca : ℝ, 0 ≤ Cp ∧ 0 ≤ Ca ∧ GalerkinHessianRegularity
      (ContinuousLinearMap.toLinearMap₁₂
        (convectionDiffusionForm D ε (rectangularOutflowWind hL zero_lt_one speed + t)))
      K Cp Ca := by
  let t := closureWindLp B hW.continuous.continuousOn
  let w := rectangularOutflowWind hL zero_lt_one speed
  let A := convectionDiffusionForm D ε w
  let J := lowerOrder
  let R := windDerivative D t
  let C := convectionForm D t
  let : CompleteSpace K := (rectangularOutflowSpace_isClosed hL zero_lt_one).completeSpace_coe
  obtain ⟨L, hL', hP⟩ := rectangularOutflow_poincare hL zero_lt_one
  let α := ε / L ^ 2
  have hα : 0 < α := by dsimp [α]; positivity
  have hA (u : H₁) (hu : u ∈ K) : α * ‖u‖ ^ 2 ≤ A u u := by
    have h := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg u) (hP u hu) 2) hα.le
    have he : α * (L * gradNorm u) ^ 2 = ε * gradNorm u ^ 2 := by
      dsimp [α]
      field_simp
    rw [he] at h
    exact h.trans (rectangularOutflow_coercive hL zero_lt_one hs ε u hu)
  have hdiag (u : H₁) (hu : u ∈ K) : C u u = 0 := by
    change convectionForm D t u u = 0
    have h := tangentPerturbation_skew hW hdiv htan u u hu
    linarith
  have hRp (u : H₁) (_hu : u ∈ K) (v : H₁) (_hv : v ∈ K) :
      C u v = volumeLoad (R u) v := rfl
  have hRa (u : H₁) (hu : u ∈ K) (v : H₁) (_hv : v ∈ K) :
      C.flip u v = volumeLoad ((-R) u) v := by
    change convectionForm D t v u = _
    rw [tangentPerturbation_skew hW hdiv htan v u hu, volumeLoad_apply, neg_apply, inner_neg_left]
    rfl
  obtain ⟨Cp, hCp, hp⟩ := outflowHalfSquare_convectionH2_primal hε hs
  obtain ⟨Ca, hCa, ha⟩ := outflowHalfSquare_convectionH2_adjoint hε hs
  obtain ⟨P, hP', hsolP⟩ := exists_weakRegularity_of_diagonalZeroVolumePerturbation
    J K A C volumeLoad R hα hCp hA hdiag hRp (fun f => by
      obtain ⟨u, hu, _, he, hb⟩ := hp f
      exact ⟨u, hu, he, hb⟩)
  obtain ⟨S, hS, hsolS⟩ := exists_weakRegularity_of_diagonalZeroVolumePerturbation
    J K A.flip C.flip volumeLoad (-R) hα hCa hA hdiag hRa (fun f => by
      obtain ⟨u, hu, _, he, hb⟩ := ha f
      exact ⟨u, hu, he, hb⟩)
  refine ⟨P, S, hP', hS, ⟨?_, ?_⟩⟩
  · intro f
    obtain ⟨u, hu, he, hbound⟩ := hsolP f
    refine ⟨u, hu, ?_, (halfSquare_hess_le_norm u).trans hbound⟩
    intro v hv
    change convectionDiffusionForm D ε (w + t) (J u) v = volumeLoad f v
    rw [convectionDiffusion_wind_add_local]
    exact he v hv
  · intro f
    obtain ⟨u, hu, he, hbound⟩ := hsolS f
    refine ⟨u, hu, ?_, (halfSquare_hess_le_norm u).trans hbound⟩
    intro v hv
    change convectionDiffusionForm D ε (w + t) v (J u) = volumeLoad f v
    rw [convectionDiffusion_wind_add_local]
    exact he v hv

end

end ElmanSilvesterWathen.Chapter07
