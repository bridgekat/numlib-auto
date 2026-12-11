/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.RectangularAveragingH1
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.StokesZeroBoundaryVelocity

/-!
# Elman, Silvester and Wathen, Chapter 3: The enclosed weak discrete pressure test

This module accompanies Chapter 3 of [elman2014finite]. When the velocity components have zero
boundary trace, the pressure coupling can be estimated with the volume values of the velocity and
the gradient of the pressure.
-/

open ContinuousLinearMap EuclideanSpace MeasureTheory SobolevMultiIndex TopologicalSpace
open scoped ENNReal InnerProductSpace RealInnerProductSpace

namespace ElmanSilvesterWathen.Chapter03

open Chapter01

noncomputable section

local notation "V" => FlowSpace 2

variable {Ω : Opens V}

local notation "H" => SobolevEuclidean 2 1 2 Ω
local notation "U" => StokesVelocity Ω
local notation "P" => StokesPressure Ω
local notation "X" => stokesZeroBoundaryVelocity Ω

/-- When the velocity components have zero boundary trace, the pressure
coupling can be estimated with the volume values of the velocity and
the gradient of the pressure. -/
theorem stokesPressureForm_le_volume_error {B : BoundaryData Ω}
    (tr : B.TraceFamily) (p : H) (v : X) :
    ‖stokesPressureForm Ω (weakDeriv p 0) (v : U)‖ ≤
      (∑ a : Fin 2, ‖weakDeriv ((v : U) a) 0‖) * gradNorm p := by
  have h (a : Fin 2) : ⟪weakDeriv p 0, weakDeriv ((v : U) a) (MultiIndexLE.single a)⟫_ℝ =
      -⟪weakDeriv p (MultiIndexLE.single a), weakDeriv ((v : U) a) 0⟫_ℝ := by
    have hg := tr.green 2 2 ENNReal.ofNat_ne_top ENNReal.ofNat_ne_top p ((v : U) a) a
    rw [tr.traceL_eq_zero_of_mem_zero ENNReal.ofNat_ne_top (v.property a)] at hg
    have hz : (∫ x, (tr.traceL 2 ENNReal.ofNat_ne_top p : V → ℝ) x *
        (0 : Lp ℝ 2 B.σ) x * B.ν x a ∂B.σ) = 0 := by
      calc
        _ = ∫ _x : V, (0 : ℝ) ∂B.σ := by
          apply integral_congr_ae
          filter_upwards [Lp.coeFn_zero ℝ 2 B.σ] with x hx
          simp only [hx, Pi.zero_apply, mul_zero, zero_mul]
        _ = 0 := integral_zero _ _
    rw [hz] at hg
    rw [L2.inner_eq_integral_mul, L2.inner_eq_integral_mul]
    change (∫ x in (Ω : Set V), fn p x * weakDeriv ((v : U) a) (MultiIndexLE.single a) x) =
      -(∫ x in (Ω : Set V), weakDeriv p (MultiIndexLE.single a) x * fn ((v : U) a) x)
    linarith only [hg]
  change ‖⟪weakDeriv p 0, stokesDivergence Ω (v : U)⟫_ℝ‖ ≤ _
  rw [stokesDivergence_apply, inner_sum]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [h a, norm_neg]
  exact (norm_inner_le_norm _ _).trans
    ((mul_le_mul_of_nonneg_right (norm_weakDeriv_single_le_gradNorm p a) (norm_nonneg _)).trans_eq
      (mul_comm _ _))

set_option synthInstance.maxHeartbeats 160000 in
-- The scalar averaging estimates are combined in the two-component Sobolev norm.
set_option maxHeartbeats 1200000 in
/-- **Lemma 3.15**, in the dual norm for homogeneous enclosed rectangular
flow. The nodal averaging test has a uniform Sobolev bound and its
volume approximation error is first order in the maximum cell size. -/
theorem exists_lemma_3_15_dual_norm_uniform (ρ L : ℝ) (hρ : 1 ≤ ρ) (hL : 0 ≤ L) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ {D : Opens V} [IsFiniteMeasure (volume.restrict (D : Set V))]
      {I : Type*} [Fintype I] [Nonempty I]
      (M : PoissonRectangleQ1Mesh D I) (R : PoissonRectangleSideRefinement M)
      (Xh : Submodule ℝ (StokesVelocity D)) (_hX : Xh ≤ stokesZeroBoundaryVelocity D)
      {B : BoundaryData D} (tr : B.TraceFamily)
      (_hmem : ∀ v : StokesVelocity D,
        (∀ a, v a ∈ M.q1TestSpace tr (poissonRectangleDirichletSides M R)) → v ∈ Xh)
      (_ha : ∀ i, (M.cells i).aspect ≤ ρ) (_hh : M.meshSize ≤ 1)
      (_hdiv : ∀ q : stokesMeanZeroPressure D, ∃ u : stokesZeroBoundaryVelocity D,
        ‖u‖ ≤ L * ‖q‖ ∧ ‖q‖ ^ 2 ≤ stokesPressureForm D (q : StokesPressure D) u)
      (p : SobolevEuclidean 2 1 2 D), weakDeriv p 0 ∈ stokesMeanZeroPressure D →
      c₁ * ‖weakDeriv p 0‖ - c₂ * M.meshSize * gradNorm p ≤
        ‖(stokesPressureForm D (weakDeriv p 0)).comp Xh.subtypeL‖ := by
  obtain ⟨C, hC, hA⟩ := exists_poissonRectangleAveragingInterpolant_L2_error_le
  obtain ⟨K, hK, hN⟩ := exists_poissonRectangleAveragingInterpolant_H1_norm_le
    ρ 1 (zero_le_one.trans hρ) zero_le_one
  let A := 4 * C + 28 * Real.sqrt ρ
  have hApos : 0 < A := by dsimp only [A]; positivity
  let c₁ := 1 / (2 * K * (L + 1))
  let c₂ := 2 * A / K
  have h₁ : 0 < c₁ := by dsimp only [c₁]; positivity
  have h₂ : 0 < c₂ := by dsimp only [c₂]; positivity
  refine ⟨c₁, h₁, c₂, h₂, ?_⟩
  intro Ω _ I _ _ M R Xh hX B tr hmem ha hh hdiv p hp
  let S := poissonRectangleDirichletSides M R
  let q : stokesMeanZeroPressure Ω := ⟨weakDeriv p 0, hp⟩
  let F :=
    (stokesPressureForm Ω (q : StokesPressure Ω)).comp (stokesZeroBoundaryVelocity Ω).subtypeL
  let G := (stokesPressureForm Ω (q : StokesPressure Ω)).comp Xh.subtypeL
  have hmesh : 0 ≤ M.meshSize := by
    obtain ⟨i⟩ := (inferInstance : Nonempty I)
    exact ((M.cells i).width_pos.le.trans (le_max_left _ _)).trans (M.size_le_meshSize i)
  change c₁ * ‖q‖ - c₂ * M.meshSize * gradNorm p ≤ ‖G‖
  by_cases hq : q = 0
  · rw [hq, norm_zero, mul_zero, zero_sub]
    exact (neg_nonpos.mpr (mul_nonneg (mul_nonneg h₂.le hmesh) (gradNorm_nonneg p))).trans
      (norm_nonneg _)
  have hq0 : 0 < ‖q‖ := norm_pos_iff.mpr hq
  obtain ⟨u, hu, hFu⟩ := hdiv q
  let ε := min ‖q‖ (‖q‖ ^ 2 / (2 * (‖F‖ + 1)))
  have hε : 0 < ε := lt_min hq0 (div_pos (sq_pos_of_pos hq0) (by positivity))
  obtain ⟨w, hw, hwD⟩ := Metric.dense_iff.mp (dense_stokesSmoothZeroBoundaryVelocities Ω) u ε hε
  have hclose : ‖w - u‖ ≤ ε := (by simpa only [dist_eq_norm] using (Metric.mem_ball.mp hw).le)
  have hwN : ‖w‖ ≤ (L + 1) * ‖q‖ := by
    calc
      _ = ‖u + (w - u)‖ := congrArg norm (by abel)
      _ ≤ ‖u‖ + ‖w - u‖ := norm_add_le _ _
      _ ≤ L * ‖q‖ + ‖q‖ := add_le_add hu (hclose.trans (min_le_left _ _))
      _ = _ := by ring
  have hFw : ‖q‖ ^ 2 / 2 ≤ F w := by
    have hloss : F u - F w ≤ ‖q‖ ^ 2 / 2 := by
      rw [← map_sub]
      calc
        _ ≤ ‖F (u - w)‖ := le_abs_self _
        _ ≤ ‖F‖ * ‖u - w‖ := F.le_opNorm _
        _ ≤ (‖F‖ + 1) * ε := by
          rw [norm_sub_rev]
          exact mul_le_mul (le_add_of_nonneg_right zero_le_one) hclose
            (norm_nonneg _) (by positivity)
        _ ≤ (‖F‖ + 1) * (‖q‖ ^ 2 / (2 * (‖F‖ + 1))) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
        _ = _ := by
          have hn : 0 < ‖F‖ + 1 := by positivity
          field_simp [hn.ne']
    change ‖q‖ ^ 2 ≤ F u at hFu
    linarith only [hFu, hloss]
  obtain ⟨f, hf, hrep, hzero⟩ := stokesSmoothZeroBoundaryVelocities_hasRepresentative Ω w hwD
  have hD : PoissonRectangleEssentialBoundary M R S := by
    intro e he
    simpa only [S, poissonRectangleDirichletSides, Finset.mem_filter, Finset.mem_univ, true_and]
      using he
  have hf₀ (a : Fin 2) : ∀ e ∈ S, Set.EqOn (f a) 0 ((M.cells e.1).edge e.2) := by
    intro e he x hx
    exact hzero a (poissonRectangleEssentialSides_subset_frontier M R S hD
      (Set.mem_iUnion₂.mpr ⟨e, he, hx⟩))
  let Vh : StokesVelocity Ω := WithLp.toLp 2 fun a => poissonRectangleAveragingInterpolant M S (f a)
  let v : Xh :=
    ⟨Vh, hmem Vh (fun a => poissonRectangleAveragingInterpolant_mem_testSpace M tr S (f a))⟩
  have hvN : ‖v‖ ≤ K * ‖w‖ := by
    change ‖Vh‖ ≤ K * ‖(w : StokesVelocity Ω)‖
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _)
      (hN M R ((w : StokesVelocity Ω) a) (hf a) (hrep a) (hf₀ a) ha
        (fun i => (M.size_le_meshSize i).trans hh)) 2
  let d : stokesZeroBoundaryVelocity Ω := w - Submodule.inclusion hX v
  have hd (a : Fin 2) : ‖weakDeriv ((d : StokesVelocity Ω) a) 0‖ ≤ A * M.meshSize * ‖w‖ :=
    (hA M R ((w : StokesVelocity Ω) a) (hf a) (hrep a) (hf₀ a) ha M.size_le_meshSize).trans
      (mul_le_mul_of_nonneg_left
        ((gradNorm_le_norm _).trans (PiLp.norm_apply_le (w : StokesVelocity Ω) a))
        (mul_nonneg hApos.le hmesh))
  have hpair : F w - G v ≤ (2 * A) * M.meshSize * gradNorm p * ‖w‖ := by
    have he : F w - G v = F d := by
      rw [show G v = F (Submodule.inclusion hX v) from rfl]
      exact (F.map_sub _ _).symm
    rw [he]
    refine (le_abs_self (F d)).trans ((stokesPressureForm_le_volume_error tr p d).trans ?_)
    calc
      _ ≤ (∑ _a : Fin 2, A * M.meshSize * ‖w‖) * gradNorm p :=
        mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun a _ => hd a) (gradNorm_nonneg _)
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_ofNat]; ring
  have hGv : G v ≤ ‖G‖ * K * ‖w‖ := calc
    _ ≤ ‖G v‖ := le_abs_self _
    _ ≤ ‖G‖ * ‖v‖ := G.le_opNorm _
    _ ≤ ‖G‖ * (K * ‖w‖) := mul_le_mul_of_nonneg_left hvN (norm_nonneg _)
    _ = _ := by ring
  have hbnd : ‖q‖ ^ 2 / 2 ≤
      (‖G‖ * K + (2 * A) * M.meshSize * gradNorm p) * ((L + 1) * ‖q‖) := by
    refine hFw.trans ?_
    calc
      _ ≤ (‖G‖ * K + (2 * A) * M.meshSize * gradNorm p) * ‖w‖ := by
        rw [add_mul]
        linarith only [hpair, hGv]
      _ ≤ _ := mul_le_mul_of_nonneg_left hwN
        (add_nonneg (mul_nonneg (norm_nonneg _) hK.le)
          (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hApos.le) hmesh) (gradNorm_nonneg p)))
  have hbnd' : ‖q‖ / 2 ≤ (‖G‖ * K + (2 * A) * M.meshSize * gradNorm p) * (L + 1) := by
    apply le_of_mul_le_mul_right _ hq0
    convert hbnd using 1 <;> ring
  dsimp only [c₁, c₂]
  have hL1 : 0 < L + 1 := by positivity
  apply (mul_le_mul_iff_left₀ (mul_pos hK hL1)).mp
  rw [show (1 / (2 * K * (L + 1)) * ‖q‖ - 2 * A / K * M.meshSize * gradNorm p) *
      (K * (L + 1)) = ‖q‖ / 2 - ((2 * A) * M.meshSize * gradNorm p) * (L + 1) by
        field_simp [hK.ne', hL1.ne']]
  linarith only [hbnd']

end
end ElmanSilvesterWathen.Chapter03
