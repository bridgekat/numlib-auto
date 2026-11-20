/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter08.IdealNavierStokesApproximation
import NumlibSurface.ElmanSilvesterWathen.Chapter08.StokesHomogeneousFirstOrder

/-! # Physical first-order velocity and pressure estimates -/

open Filter MeasureTheory Module SobolevMultiIndex TopologicalSpace
open scoped ENNReal Topology

namespace ElmanSilvesterWathen.Chapter08

open Chapter01 Chapter03
open scoped Chapter08
local instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩

noncomputable section

variable {Ω : Opens (FlowSpace 2)}
  [IsFiniteMeasure (volume.restrict (Ω : Set (FlowSpace 2)))]

local notation "U" => StokesVelocity Ω
local notation "P" => StokesPressure Ω
local notation "Q" => stokesMeanZeroPressure Ω
local notation "Pair" => StokesDiscretePair Ω

set_option synthInstance.maxHeartbeats 210000 in
set_option maxHeartbeats 12500000 in
-- Both Sobolev regularity and the normalization by viscosity are used in the mixed norm.
/-- The physical norm estimate from **Proposition 8.8**, on a stable
conforming rectangular family with admissible interpolation and dense
velocity and macroelement pressure approximation. -/
theorem navierStokesIdealGalerkin_firstOrder
    (E : NavierStokesL4Embedding Ω) {X : Submodule ℝ U}
    [CompleteSpace X] [CompleteSpace Q]
    {σ : Measure (FlowSpace 2)} {trD : U →L[ℝ] StokesBoundaryValues σ}
    (hX : X ≤ homogeneousVelocitySpace Ω trD)
    (ℓ : U →L[ℝ] ℝ) {ν : ℝ} (hν : 0 < ν)
    (u : Fin 2 → SobolevEuclidean 2 2 2 Ω) (hu : stokesVelocityOfH2 Ω u ∈ X)
    (p : SobolevEuclidean 2 1 2 Ω) (hp : weakDeriv p 0 ∈ Q)
    (hexact : IsWeakNavierStokesForLoad Ω E trD 0 ν ℓ (stokesVelocityOfH2 Ω u) (weakDeriv p 0))
    (hE : IsCompactOperator E.toL4)
    (hStokes : (stokesDiscreteMixedForm Ω X Q).IsInvertible)
    (hNewton : (scaledNavierStokesMixedJacobian Ω E X Q ν (stokesVelocityOfH2 Ω u)).IsInvertible)
    {I J : ℕ → Type*} [∀ n, Fintype (I n)] [∀ n, Fintype (J n)] [∀ n, Nonempty (I n)]
    (M : ∀ n, PoissonRectangleQ1Mesh Ω (I n)) (R : ∀ n, PoissonRectangleSideRefinement (M n))
    (A : ∀ n, StokesRectangleMacroelementPartition (J := J n) (M n) (R n))
    (G : ∀ n, StokesRectangleMacroelementGeometry (A n))
    (hcard : ∀ n j, (stokesRectangleMacroelementCells (A n) j).card ≤ 4)
    (Xh : ℕ → Submodule ℝ U) [∀ n, FiniteDimensional ℝ (Xh n)]
    (hsub : ∀ n, Xh n ≤ X)
    (hU : ∀ v : X, Tendsto (fun n => Metric.infDist v
      (Set.range (Submodule.inclusion (hsub n)))) atTop (𝓝 0))
    (hP : ∀ q : Q, Tendsto (fun n => Metric.infDist q (Set.range (Submodule.inclusion
      (show stokesRectangleCoarseMeanZero (A n) ≤ Q from inf_le_right)))) atTop (𝓝 0))
    {γ : ℝ} (hγ : 0 < γ)
    (hB : ∀ n (z : Pair (Xh n) (stokesRectanglePZeroMeanZero (M n))),
      γ * ‖z‖ ≤ ‖(stokesDiscreteMixedForm Ω (Xh n) (stokesRectanglePZeroMeanZero (M n)) -
        scaledIdealNavierStokesPressurePenalty Ω (Xh n) (stokesRectanglePZeroMeanZero (M n)) (A n)) z‖)
    {ρ : ℝ} (hρ : 1 ≤ ρ) (ha : ∀ n i, ((M n).cells i).aspect ≤ ρ)
    (hh : ∀ n, (M n).meshSize ≤ 1)
    (f : Fin 2 → FlowSpace 2 → ℝ)
    (hf : ∀ a, fn (u a) =ᵐ[volume.restrict (Ω : Set (FlowSpace 2))] f a)
    (hcont : ∀ a, ContinuousOn (f a) (closure (Ω : Set (FlowSpace 2))))
    (hI : ∀ n, stokesRectangleQ1VelocityInterpolant (M n) f ∈ Xh n) :
    ∃ C > 0, ∀ᶠ n in atTop, ∃ y : Pair (Xh n) (stokesRectanglePZeroMeanZero (M n)),
      IsIdeallyStabilizedNavierStokes Ω E (Xh n) (stokesRectanglePZeroMeanZero (M n)) (A n)
        ν 0 ℓ y.fst (ν • y.snd) ∧
      stokesVelocityGradientNorm (stokesVelocityOfH2 Ω u - y.fst.val) +
        ‖weakDeriv p 0 - ν • (y.snd : P)‖ ≤ C * (M n).meshSize *
          (Real.sqrt (∑ a : Fin 2, poissonHessianSq (u a)) + gradNorm p) := by
  let s := ν⁻¹ • p
  have hs : weakDeriv s 0 = ν⁻¹ • weakDeriv p 0 := weakDeriv_smul ..
  have hsq : weakDeriv s 0 ∈ Q := hs ▸ (stokesMeanZeroPressure Ω).smul_mem _ hp
  have hνs : ν • weakDeriv s 0 = weakDeriv p 0 := by
    rw [hs, smul_smul, mul_inv_cancel₀ hν.ne', one_smul]
  let x : Pair X Q := WithLp.toLp 1 (⟨stokesVelocityOfH2 Ω u, hu⟩, ⟨weakDeriv s 0, hsq⟩)
  have hxU : (x.fst : U) = stokesVelocityOfH2 Ω u := rfl
  have hxP : (x.snd : P) = weakDeriv s 0 := rfl
  have hex : IsWeakNavierStokesForLoad Ω E trD 0 ν ℓ (0 + (x.fst : U)) (ν • (x.snd : P)) := by
    rw [zero_add, hxU, hxP, hνs]
    exact hexact
  have hn : (scaledNavierStokesMixedJacobian Ω E X Q ν (0 + (x.fst : U))).IsInvertible := by
    rw [zero_add, hxU]
    exact hNewton
  obtain ⟨K, hK, r, hr, hfin⟩ := navierStokesIdealGalerkin_fixedReynolds E hX ℓ hν 0 x hex hE
    hStokes hn M R A Xh hsub hU hP hγ hB
  obtain ⟨Cv, hCv, hvv⟩ := exists_stokesRectangleVelocity_inclusion_infDist_le
  obtain ⟨Cp, hCp, hpp⟩ := exists_stokesRectangleMacroelementProjection_fine_error_le
  let D := Real.sqrt (∑ a : Fin 2, poissonHessianSq (u a))
  let c := max (Cv * ρ) (Cp * ν⁻¹)
  let w := max 1 ν
  have hc : 0 < c :=
    (mul_pos hCv (zero_lt_one.trans_le hρ)).trans_le (le_max_left _ _)
  have hw : 0 < w := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨w * K * c, by positivity, ?_⟩
  filter_upwards [hfin] with n hn
  obtain ⟨y, hy, hbest, _, _⟩ := hn
  have hv : Metric.infDist x.fst (Set.range (Submodule.inclusion (hsub n))) ≤
      Cv * ρ * (M n).meshSize * D :=
    hvv (M n) (hsub n) u hu f (hI n) hf hcont hρ (hh n) (ha n)
  have hq := (stokesRectangleCoarseMeanZero_infDist_le (A n) x.snd).trans (hpp (A n) (G n) (hcard n) s)
  have hsG : gradNorm s = ν⁻¹ * gradNorm p := by
    dsimp only [s]
    rw [gradNorm_smul, abs_of_pos (inv_pos.mpr hν)]
  rw [hsG] at hq
  have hsize : 0 ≤ (M n).meshSize := by
    obtain ⟨i⟩ := (inferInstance : Nonempty (I n))
    exact (((M n).cells i).width_pos.le.trans (le_max_left _ _)).trans ((M n).size_le_meshSize i)
  have hsum : Cv * ρ * (M n).meshSize * D + Cp * (M n).meshSize * (ν⁻¹ * gradNorm p) ≤
      c * (M n).meshSize * (D + gradNorm p) := by
    rw [mul_add, show Cp * (M n).meshSize * (ν⁻¹ * gradNorm p) =
      (Cp * ν⁻¹) * (M n).meshSize * gradNorm p by ring]
    exact add_le_add
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hsize)
        (Real.sqrt_nonneg _))
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hsize)
        (gradNorm_nonneg p))
  have herr := hbest.trans (mul_le_mul_of_nonneg_left ((add_le_add hv hq).trans hsum) hK.le)
  rw [WithLp.prod_norm_eq_of_L1, WithLp.sub_fst, WithLp.sub_snd] at herr
  change ‖(y.fst : U) - (x.fst : U)‖ + ‖(y.snd : P) - (x.snd : P)‖ ≤ _ at herr
  rw [hxU, hxP, norm_sub_rev (y.fst : U), norm_sub_rev (y.snd : P)] at herr
  refine ⟨y, hy, ?_⟩
  rw [← hνs, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hν]
  calc
    _ ≤ w * (‖stokesVelocityOfH2 Ω u - y.fst.val‖ + ‖weakDeriv s 0 - (y.snd : P)‖) := by
      rw [mul_add]
      exact add_le_add
        ((stokesVelocityGradientNorm_le _).trans
          (le_mul_of_one_le_left (norm_nonneg _) (le_max_left _ _)))
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
    _ ≤ w * (K * (c * (M n).meshSize * (D + gradNorm p))) :=
      mul_le_mul_of_nonneg_left herr hw.le
    _ = _ := by ring

end
end ElmanSilvesterWathen.Chapter08
