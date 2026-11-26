/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter07.GalerkinVolumeApproximation
import NumlibSurface.ElmanSilvesterWathen.Chapter07.SquarePoissonRegularity
import NumlibSurface.ElmanSilvesterWathen.Chapter11.CavitySteadyEnergy

/-! # Reduction to Poisson regularity for full Dirichlet convection–diffusion -/

open Filter MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped ENNReal InnerProductSpace

namespace ElmanSilvesterWathen.Chapter07

open Chapter01 Chapter06 Chapter11

noncomputable section

local notation "V" => FlowSpace 2
local notation "H₁[" Ω "]" => SobolevEuclidean 2 1 2 Ω
local notation "H₂[" Ω "]" => SobolevEuclidean 2 2 2 Ω
local notation "V₂" => poissonVolumeValue

variable {Ω : Opens V}

set_option maxHeartbeats 850000 in
-- The signed weak problems share the same coercivity and Poisson regularity estimate.
private theorem convectionHessian_of_poisson {K : Submodule ℝ H₁[Ω]} [CompleteSpace K]
    {ε L R : ℝ} (hε : 0 < ε) (hL : 0 < L) (hR : 0 ≤ R)
    (w : Lp V ⊤ (volume.restrict (Ω : Set V))) (s : ℝ) (hs : |s| ≤ 1)
    (hP : ∀ v : K, ‖v.val‖ ≤ L * gradNorm v.val)
    (hskew : ∀ v : K, convectionForm Ω w v.val v.val = 0)
    (hPois : ∀ g : poissonL2 Ω, ∃ u : H₂[Ω], poissonH2ToH1 u ∈ K ∧
      (∀ v ∈ K, Elliptic.dirichletForm Ω (poissonH2ToH1 u) v = ⟪g, V₂ v⟫_ℝ) ∧
      Real.sqrt (poissonHessianSq u) ≤ R * ‖g‖)
    (f : poissonL2 Ω) :
    ∃ u : H₂[Ω], poissonH2ToH1 u ∈ K ∧
      (∀ v ∈ K, ε * Elliptic.dirichletForm Ω (poissonH2ToH1 u) v +
        s * convectionForm Ω w (poissonH2ToH1 u) v = ⟪f, V₂ v⟫_ℝ) ∧
      Real.sqrt (poissonHessianSq u) ≤
        (R / ε * (1 + ‖windDerivative Ω w‖ * (L ^ 2 / ε))) * ‖f‖ := by
  let A : SesqForm ℝ K :=
    (ε • Elliptic.dirichletForm Ω + s • convectionForm Ω w).restrict K
  let c := ε / L ^ 2
  have hc : 0 < c := by dsimp [c]; positivity
  have hA (u : K) : A u u = ε * gradNorm u.val ^ 2 := by
    change ε * Elliptic.dirichletForm Ω u.val u.val + s * convectionForm Ω w u.val u.val = _
    rw [Elliptic.dirichletForm_self_eq_gradNorm_sq, hskew u, mul_zero, add_zero]
  have hcoer : A.IsCoerciveWith c := by
    apply (A.isCoerciveWith_real_iff c).2
    intro u
    rw [hA]
    have h := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg u.val) (hP u) 2) hc.le
    refine h.trans_eq ?_
    dsimp [c]
    field_simp [hL.ne']
  let ℓ := (Elliptic.load Ω f).comp K.subtypeL
  obtain ⟨u, hu, _⟩ := A.laxMilgram ℓ hc hcoer
  have hweak (v : K) : ε * Elliptic.dirichletForm Ω u.val v.val +
      s * convectionForm Ω w u.val v.val = ⟪f, V₂ v.val⟫_ℝ := hu v
  have hnorm : ‖u.val‖ ≤ (L ^ 2 / ε) * ‖f‖ := by
    by_cases hz : ‖u.val‖ = 0
    · rw [hz]
      positivity
    · have hp := lt_of_le_of_ne (norm_nonneg u.val) (Ne.symm hz)
      have h := calc
        c * ‖u.val‖ ^ 2 ≤ A u u := (A.isCoerciveWith_real_iff c).1 hcoer u
        _ = ⟪f, V₂ u.val⟫_ℝ := hu u
        _ ≤ ‖f‖ * ‖V₂ u.val‖ := real_inner_le_norm _ _
        _ ≤ ‖f‖ * ‖u.val‖ := mul_le_mul_of_nonneg_left (norm_fnL_apply_le _) (norm_nonneg _)
      have h' : (‖u.val‖ * c) * ‖u.val‖ ≤ ‖f‖ * ‖u.val‖ := by
        convert h using 1; ring
      have h'' := (le_div_iff₀ hc).2 (le_of_mul_le_mul_right h' hp)
      refine h''.trans_eq ?_
      dsimp [c]
      field_simp [hε.ne', hL.ne']
  let D := windDerivative Ω w
  let g := ε⁻¹ • (f - s • D u.val)
  have hpoisson (v : K) : Elliptic.dirichletForm Ω u.val v.val = ⟪g, V₂ v.val⟫_ℝ := by
    have h := hweak v
    rw [convectionForm_apply_inner] at h
    change _ = ⟪ε⁻¹ • (f - s • D u.val), V₂ v.val⟫_ℝ
    rw [real_inner_smul_left, inner_sub_left, real_inner_smul_left, ← h]
    field_simp [hε.ne']
    ring
  have hg : ‖g‖ ≤ (1 / ε * (1 + ‖D‖ * (L ^ 2 / ε))) * ‖f‖ := by
    rw [show g = ε⁻¹ • (f - s • D u.val) from rfl, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr hε.le)]
    calc
      _ ≤ ε⁻¹ * (‖f‖ + ‖s • D u.val‖) :=
        mul_le_mul_of_nonneg_left (norm_sub_le _ _) (inv_nonneg.mpr hε.le)
      _ ≤ ε⁻¹ * (‖f‖ + ‖D‖ * ((L ^ 2 / ε) * ‖f‖)) := by
        gcongr
        rw [norm_smul, Real.norm_eq_abs]
        calc
          _ ≤ 1 * ‖D u.val‖ := mul_le_mul_of_nonneg_right hs (norm_nonneg _)
          _ ≤ ‖D‖ * ‖u.val‖ := by simpa only [one_mul] using D.le_opNorm u.val
          _ ≤ _ := mul_le_mul_of_nonneg_left hnorm (norm_nonneg _)
      _ = _ := by ring
  obtain ⟨z, hz, hzw, hzHess⟩ := hPois g
  let d := poissonH2ToH1 z - u.val
  have hd : d ∈ K := K.sub_mem hz u.property
  have he : Elliptic.dirichletForm Ω d d = 0 := by
    let Q := Elliptic.dirichletForm Ω
    change Q (poissonH2ToH1 z - u.val) d = 0
    rw [map_sub Q, sub_apply]
    exact sub_eq_zero.mpr ((hzw d hd).trans (hpoisson ⟨d, hd⟩).symm)
  rw [Elliptic.dirichletForm_self_eq_gradNorm_sq, sq_eq_zero_iff] at he
  have hnormd := hP ⟨d, hd⟩
  change ‖d‖ ≤ L * gradNorm d at hnormd
  rw [he, mul_zero, norm_le_zero_iff] at hnormd
  have hzu : poissonH2ToH1 z = u.val := sub_eq_zero.mp hnormd
  refine ⟨z, hz, fun v hv => ?_, ?_⟩
  · rw [hzu]
    exact hweak ⟨v, hv⟩
  · exact hzHess.trans ((mul_le_mul_of_nonneg_left hg hR).trans_eq (by ring))

set_option maxHeartbeats 850000 in
-- Both transposed forms use the same directional derivative bound.
/-- Skew convection preserves homogeneous full Dirichlet Hessian regularity
for both forms if the Poisson operator on the same trace space is regular. -/
theorem galerkinHessianRegularity_of_skew_convection {K : Submodule ℝ H₁[Ω]}
    [CompleteSpace K] {ε L R : ℝ} (hε : 0 < ε) (hL : 0 < L) (hR : 0 ≤ R)
    (w : Lp V ⊤ (volume.restrict (Ω : Set V)))
    (hP : ∀ v : K, ‖v.val‖ ≤ L * gradNorm v.val)
    (hskew : ∀ u v : K, convectionForm Ω w u.val v.val = -convectionForm Ω w v.val u.val)
    (hPois : ∀ g : poissonL2 Ω, ∃ u : H₂[Ω], poissonH2ToH1 u ∈ K ∧
      (∀ v ∈ K, Elliptic.dirichletForm Ω (poissonH2ToH1 u) v = ⟪g, V₂ v⟫_ℝ) ∧
      Real.sqrt (poissonHessianSq u) ≤ R * ‖g‖) :
    let C := R / ε * (1 + ‖windDerivative Ω w‖ * (L ^ 2 / ε))
    GalerkinHessianRegularity
      (ContinuousLinearMap.toLinearMap₁₂ (convectionDiffusionForm Ω ε w)) K C C := by
  intro C
  have hd (v : K) : convectionForm Ω w v.val v.val = 0 := by linarith [hskew v v]
  constructor
  · intro f
    obtain ⟨u, hu, huw, hU⟩ :=
      convectionHessian_of_poisson hε hL hR w 1 (by norm_num) hP hd hPois f
    refine ⟨u, hu, fun v hv => ?_, hU⟩
    rw [ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply, convectionDiffusionForm_apply]
    simpa only [one_mul] using huw v hv
  · intro f
    obtain ⟨u, hu, huw, hU⟩ :=
      convectionHessian_of_poisson hε hL hR w (-1) (by norm_num) hP hd hPois f
    refine ⟨u, hu, fun v hv => ?_, hU⟩
    have hs : Elliptic.dirichletForm Ω v (poissonH2ToH1 u) =
        Elliptic.dirichletForm Ω (poissonH2ToH1 u) v := by
      simpa only [starRingEnd_apply, star_trivial] using
        Elliptic.dirichletForm_isHermitian Ω v (poissonH2ToH1 u)
    rw [ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply, convectionDiffusionForm_apply, hs]
    have hc : convectionForm Ω w v (poissonH2ToH1 u) =
        -convectionForm Ω w (poissonH2ToH1 u) v := hskew ⟨v, hv⟩ ⟨_, hu⟩
    rw [hc]
    simpa only [neg_one_mul] using huw v hv

section UnitSquare

local notation "G" => rectangularCavity 1 1
local notation "B" => rectangularCavityBoundaryData zero_lt_one zero_lt_one
local notation "T" => rectangularCavity_traceFamily zero_lt_one zero_lt_one
local notation "tr" => BoundaryData.TraceFamily.traceL T 2 ENNReal.ofNat_ne_top

set_option maxHeartbeats 1000000 in
-- The continuous square trace is the one used in the Fourier Poisson theorem.
/-- A smooth divergence-free wind on the fully Dirichlet unit square has the
continuous primal and adjoint Hessian estimates used in the physical Galerkin
inverse approximation. This includes nonzero winds. -/
theorem poissonUnitSquare_galerkinHessianRegularity {W : V → V}
    (hW₀ : ContinuousOn W (closure (G : Set V))) (hW : ContDiffOnClosure ℝ 1 W (G : Set V))
    (hdiv : EuclideanSpace.div W =ᵐ[volume.restrict (G : Set V)] 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧
      GalerkinHessianRegularity (ContinuousLinearMap.toLinearMap₁₂
        (convectionDiffusionForm G ε (closureWindLp B hW₀))) (tr).ker C C := by
  let K := (tr).ker
  let : CompleteSpace K := (tr).isClosed_ker.completeSpace_coe
  obtain ⟨L, hL, _, hP⟩ := rectangularCavity_H1Poincare zero_lt_one zero_lt_one .lateral
  have htrace (v : K) (Γ : Set V) : poissonBoundaryTrace T Γ v.val = 0 := by
    change Lp.monoMeasureL Measure.restrict_le_self (tr v.val) = 0
    rw [show tr v.val = 0 from v.property, map_zero]
  have hP' (v : K) : ‖v.val‖ ≤ L * gradNorm v.val := by
    have h := hP v.val (htrace v _)
    rw [Elliptic.dirichletForm_self_eq_gradNorm_sq, Real.sqrt_sq (gradNorm_nonneg _)] at h
    exact h
  let w := closureWindLp B hW₀
  have hskew (u v : K) :
      convectionForm G w u.val v.val = -convectionForm G w v.val u.val :=
    convectionForm_skew T (rectangularCavity_hasSmoothDensity zero_lt_one zero_lt_one)
      hW₀ hW hdiv u.val v.val (htrace v _)
  let R := Real.sqrt (Fintype.card (MultiIndexLE (Fin 2) 2))
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  have hPois (g : poissonL2 G) :
      ∃ u : H₂[G], poissonH2ToH1 u ∈ K ∧
        (∀ v ∈ K, Elliptic.dirichletForm G (poissonH2ToH1 u) v = ⟪g, V₂ v⟫_ℝ) ∧
        Real.sqrt (poissonHessianSq u) ≤ R * ‖g‖ := by
    obtain ⟨u, hu, hweak, hnorm⟩ := poissonUnitSquare_shiftedDirichletH2 (τ := 0) le_rfl g
    refine ⟨u, hu, fun v hv => ?_, ?_⟩
    · have hw := hweak ⟨v, hv⟩
      rw [zero_mul, add_zero, Elliptic.load_apply_inner] at hw
      exact hw
    · refine le_trans ?_ hnorm
      apply (sq_le_sq₀ (Real.sqrt_nonneg _) (norm_nonneg _)).1
      have hn : 0 ≤ poissonHessianSq u := Finset.sum_nonneg fun _ _ => sq_nonneg _
      rw [Real.sq_sqrt hn, definition_1_8]
      exact le_add_of_nonneg_left (sq_nonneg _)
  let C := R / ε * (1 + ‖windDerivative G w‖ * (L ^ 2 / ε))
  exact ⟨C, by dsimp [C]; positivity,
    galerkinHessianRegularity_of_skew_convection hε hL hR w hP' hskew hPois⟩

end UnitSquare

end

end ElmanSilvesterWathen.Chapter07
