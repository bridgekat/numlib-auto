/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.RectangularClement
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.EnclosedQ1Velocity
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.Section04

/-!
# Elman, Silvester and Wathen, Chapter 3: The locally weighted pressure test for fitted rectangles

For the homogeneous enclosed space, the Clément estimate (1.102) of [elman2014finite] gives a weak
pressure test with the gradient defect weighted by the longest edge of each cell. The fitted mesh
and its whole-side triangular refinement supply the short vertex chains and bounded overlap.
-/

open ContinuousLinearMap EuclideanSpace MeasureTheory SobolevMultiIndex TopologicalSpace
open scoped ENNReal InnerProductSpace RealInnerProductSpace

namespace ElmanSilvesterWathen.Chapter03

open Chapter01

noncomputable section

local notation "V" => FlowSpace 2
local notation "H[" Ω "]" => SobolevEuclidean 2 1 2 Ω

variable {Ω : Opens V} {I : Type*} [Fintype I] (M : PoissonRectangleQ1Mesh Ω I)

local notation "U[" Ω "]" => StokesVelocity Ω
local notation "X[" Ω "]" => stokesZeroBoundaryVelocity Ω

/-- The defect in the graded rectangular version of (3.137), formed from the
physical weak gradient with the longest edge of each cell as its weight. -/
def stokesRectangleWeightedPressureGradient (p : H[Ω]) : ℝ :=
  Real.sqrt (∑ i, ((M.cells i).size * gradNorm (poissonRectangleRestrictH1 M i p)) ^ 2)

/-- The cellwise pressure-gradient defect is bounded by the longest
physical edge times the global weak gradient norm. -/
theorem stokesRectangleWeightedPressureGradient_le_meshSize_mul [Nonempty I] (p : H[Ω]) :
    stokesRectangleWeightedPressureGradient M p ≤ M.meshSize * gradNorm p := by
  have hh : 0 ≤ M.meshSize := by
    obtain ⟨i⟩ := (inferInstance : Nonempty I)
    exact ((M.cells i).width_pos.le.trans (le_max_left _ _)).trans (M.size_le_meshSize i)
  unfold stokesRectangleWeightedPressureGradient
  rw [← Real.sqrt_sq (mul_nonneg hh (gradNorm_nonneg p))]
  apply Real.sqrt_le_sqrt
  calc
    _ ≤ ∑ i, (M.meshSize * gradNorm (poissonRectangleRestrictH1 M i p)) ^ 2 := by
      refine Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (mul_nonneg
        (le_trans (M.cells i).width_pos.le (le_max_left _ _)) (gradNorm_nonneg _))
        (mul_le_mul_of_nonneg_right (M.size_le_meshSize i) (gradNorm_nonneg _)) 2
    _ = M.meshSize ^ 2 * ∑ i, gradNorm (poissonRectangleRestrictH1 M i p) ^ 2 := by
      simp_rw [mul_pow, Finset.mul_sum]
    _ = _ := by
      rw [mul_pow]
      congr 1
      exact poissonRectanglePartition_gradNorm_sq_sum M.toPoissonRectanglePartition p

/-- The divergence pairing for zero-boundary velocity equals minus the sum
of the cellwise weak pressure gradients paired against velocity values. -/
theorem stokesPressureForm_eq_neg_sum_rectangle_gradient {B : BoundaryData Ω}
    (tr : B.TraceFamily) (p : H[Ω]) (v : X[Ω]) :
    stokesPressureForm Ω (weakDeriv p 0) (v : U[Ω]) =
      -(∑ a : Fin 2, ∑ i,
        ⟪weakDeriv (poissonRectangleRestrictH1 M i p) (MultiIndexLE.single a),
          weakDeriv (poissonRectangleRestrictH1 M i ((v : U[Ω]) a)) 0⟫_ℝ) := by
  let P : StokesElementPartition Ω I :=
    ⟨fun i => (M.cells i).cell, M.cell_le, M.ae_union, M.pairwise_disjoint.aedisjoint⟩
  have h (a : Fin 2) :
      ⟪weakDeriv p 0, weakDeriv ((v : U[Ω]) a) (MultiIndexLE.single a)⟫_ℝ =
      -(∑ i, ⟪weakDeriv (poissonRectangleRestrictH1 M i p) (MultiIndexLE.single a),
        weakDeriv (poissonRectangleRestrictH1 M i ((v : U[Ω]) a)) 0⟫_ℝ) := by
    have hg := tr.green 2 2 ENNReal.ofNat_ne_top ENNReal.ofNat_ne_top p ((v : U[Ω]) a) a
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
    rw [L2.inner_eq_integral_mul]
    change (∫ x in (Ω : Set V), fn p x * weakDeriv ((v : U[Ω]) a) (MultiIndexLE.single a) x) = _
    have hs :
        (∫ x in (Ω : Set V), weakDeriv p (MultiIndexLE.single a) x * fn ((v : U[Ω]) a) x) =
        ∑ i, ⟪weakDeriv (poissonRectangleRestrictH1 M i p) (MultiIndexLE.single a),
          weakDeriv (poissonRectangleRestrictH1 M i ((v : U[Ω]) a)) 0⟫_ℝ := by
      let dp := weakDeriv p (MultiIndexLE.single a)
      let va := weakDeriv ((v : U[Ω]) a) 0
      change (∫ x in (Ω : Set V), dp x * va x) = _
      rw [P.integral_mul_eq_sum dp va]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [L2.inner_eq_integral_mul]
      have hp := weakDeriv_restrictL (M.cell_le i) p (MultiIndexLE.single a)
      have hv := weakDeriv_restrictL (M.cell_le i) ((v : U[Ω]) a) 0
      exact integral_congr_ae (hp.symm.mul hv.symm)
    linarith only [hg, hs]
  change ⟪weakDeriv p 0, stokesDivergence Ω (v : U[Ω])⟫_ℝ = _
  rw [stokesDivergence_apply, inner_sum]
  simp only [h, Finset.sum_neg_distrib]

private def vertexPatchGradient (u : H[Ω]) (i : I) : ℝ :=
  Real.sqrt (∑ j ∈ poissonRectangleVertexPatch M i,
    gradNorm (poissonRectangleRestrictH1 M j u) ^ 2)

private theorem vertexPatchGradient_sq_sum (u : H[Ω]) :
    (∑ i, vertexPatchGradient M u i ^ 2) ≤ 16 * gradNorm u ^ 2 := by
  have h (i : I) : vertexPatchGradient M u i ^ 2 =
      ∑ j ∈ poissonRectangleVertexPatch M i, gradNorm (poissonRectangleRestrictH1 M j u) ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  simp_rw [h]
  rw [← poissonRectanglePartition_gradNorm_sq_sum M.toPoissonRectanglePartition u]
  exact poissonRectangle_vertexPatch_energy_sum_le M _ (fun _ => sq_nonneg _)

private theorem vertexPatchGradient_sum_bound (u : H[Ω]) :
    Real.sqrt (∑ i, vertexPatchGradient M u i ^ 2) ≤ 4 * gradNorm u := by
  have h := Real.sqrt_le_sqrt (vertexPatchGradient_sq_sum M u)
  have hs : Real.sqrt (16 : ℝ) = 4 := by
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 16), Real.sqrt_sq (gradNorm_nonneg _), hs] at h
  exact h

private theorem cellGradient_pairing_bound (p u e : H[Ω]) (a : Fin 2) {C : ℝ} (hC : 0 ≤ C)
    (he : ∀ i, ‖weakDeriv (poissonRectangleRestrictH1 M i e) 0‖ ≤
      C * (M.cells i).size * vertexPatchGradient M u i) :
    |∑ i, ⟪weakDeriv (poissonRectangleRestrictH1 M i p) (MultiIndexLE.single a),
        weakDeriv (poissonRectangleRestrictH1 M i e) 0⟫_ℝ| ≤
      4 * C * stokesRectangleWeightedPressureGradient M p * gradNorm u := by
  let W (i : I) := (M.cells i).size * gradNorm (poissonRectangleRestrictH1 M i p)
  let K := vertexPatchGradient M u
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i, C * (W i * K i) := by
      refine Finset.sum_le_sum fun i _ => (abs_real_inner_le_norm _ _).trans ?_
      refine (mul_le_mul (norm_weakDeriv_single_le_gradNorm _ _) (he i) (norm_nonneg _)
        (gradNorm_nonneg _)).trans_eq ?_
      dsimp only [W, K]
      ring
    _ = C * ∑ i, W i * K i := (Finset.mul_sum _ _ _).symm
    _ ≤ C * (stokesRectangleWeightedPressureGradient M p * (4 * gradNorm u)) := by
      apply mul_le_mul_of_nonneg_left _ hC
      exact (Real.sum_mul_le_sqrt_mul_sqrt Finset.univ W K).trans
        (mul_le_mul_of_nonneg_left (vertexPatchGradient_sum_bound M u) (Real.sqrt_nonneg _))
    _ = _ := by ring

variable (R : PoissonRectangleSideRefinement M)

local notation "D" => poissonRectangleDirichletSides M R

set_option maxHeartbeats 2500000 in
-- The scalar local inverse bound is summed over the overlapping vertex patches.
private theorem weakAveraging_gradNorm_le
    (hI : M.triangulation.InteriorEdgesSubset) (u : H[Ω])
    (hu : poissonBoundaryTrace (M.triangulation.traceFamily hI) (M.essentialSides D) u = 0)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (ha : ∀ i, (M.cells i).aspect ≤ ρ) :
    gradNorm (poissonRectangleAveragingInterpolant M D (fn u)) ≤ 112 * ρ * gradNorm u := by
  let g := poissonRectangleAveragingData M D (fn u)
  let w := M.q1Interp g
  let K := vertexPatchGradient M u
  have hlocal (i : I) : gradNorm (poissonRectangleRestrictH1 M i w) ≤ 28 * ρ * K i := by
    let E := 7 * Real.sqrt ρ * K i
    have hE : 0 ≤ E := mul_nonneg (by positivity) (Real.sqrt_nonneg _)
    obtain ⟨v, hv, hgrad⟩ := exists_poissonRectangle_interpolate_sub_const_gradNorm_le (M.cells i)
      g (poissonRectangleCellMean (M.cells i) (fn u)) hE
      (fun a => poissonRectangleAveragingData_nodal_patch_bound_weak M R hI u hu i a
        (fun j _ => ha j))
    rw [poissonRectangle_restrict_q1_gradNorm_eq_of_centered M i g _ v hv]
    have hs : Real.sqrt ((2 / 3) * (M.cells i).aspect) ≤ Real.sqrt ρ := by
      apply Real.sqrt_le_sqrt
      have hp := (M.cells i).one_le_aspect
      linarith only [ha i, hp]
    refine hgrad.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs
      (by norm_num)) hE).trans_eq ?_)
    dsimp only [E]
    rw [show 4 * Real.sqrt ρ * (7 * Real.sqrt ρ * K i) =
      28 * Real.sqrt ρ ^ 2 * K i by ring, Real.sq_sqrt hρ]
  have hb : 0 ≤ 112 * ρ * gradNorm u :=
    mul_nonneg (mul_nonneg (by norm_num) hρ) (gradNorm_nonneg _)
  change gradNorm w ≤ _
  apply (sq_le_sq₀ (gradNorm_nonneg _) hb).mp
  rw [← poissonRectanglePartition_gradNorm_sq_sum M.toPoissonRectanglePartition w]
  calc
    _ ≤ ∑ i, (28 * ρ) ^ 2 * K i ^ 2 := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← mul_pow]
      exact pow_le_pow_left₀ (gradNorm_nonneg _) (hlocal i) 2
    _ = (28 * ρ) ^ 2 * ∑ i, K i ^ 2 := (Finset.mul_sum _ _ _).symm
    _ ≤ (28 * ρ) ^ 2 * (16 * gradNorm u ^ 2) :=
      mul_le_mul_of_nonneg_left (vertexPatchGradient_sq_sum M u) (sq_nonneg _)
    _ = _ := by ring

set_option maxHeartbeats 4500000 in
-- The Clément estimates are applied to both components and summed in the physical norm.
/-- The enclosed fitted Q₁ velocity test preserves a uniform Sobolev bound
and incurs only the locally weighted pressure-gradient error. -/
theorem exists_stokesRectangleWeightedPressureTest (ρ r : ℝ) (hρ : 0 ≤ ρ) (hr : 0 ≤ r) :
    ∃ K > 0, ∃ C > 0, ∀ {Ω : Opens V} {I : Type*} [Fintype I]
      (M : PoissonRectangleQ1Mesh Ω I) (R : PoissonRectangleSideRefinement M)
      (hI : M.triangulation.InteriorEdgesSubset),
      (frontier (Ω : Set V) ⊆ M.essentialSides (poissonRectangleDirichletSides M R)) →
      (∀ i, (M.cells i).aspect ≤ ρ) → (Ω : Set V) ⊆ Metric.ball 0 r →
      ∀ (p : H[Ω]) (u : stokesZeroBoundaryVelocity Ω),
        ∃ v : stokesRectangleQ1VelocityTestSpace M R hI, ‖v‖ ≤ K * ‖u‖ ∧
          |stokesPressureForm Ω (weakDeriv p 0) (u : StokesVelocity Ω) -
            stokesPressureForm Ω (weakDeriv p 0) (v : StokesVelocity Ω)| ≤
            C * stokesRectangleWeightedPressureGradient M p * ‖u‖ := by
  obtain ⟨A, _, hA, _, hCl⟩ := lemma_1_26_rectangular_fullDirichlet ρ hρ
  let K := 1 + 112 * ρ * Real.sqrt (1 + (2 * r) ^ 2)
  refine ⟨K, by dsimp [K]; positivity, 8 * A, by positivity, ?_⟩
  intro Ω I _ M R hI hcover ha hΩ p u
  let tr := M.triangulation.traceFamily hI
  let sides := poissonRectangleDirichletSides M R
  have hu (a : Fin 2) : poissonBoundaryTrace tr (M.essentialSides sides) ((u : U[Ω]) a) = 0 := by
    rw [poissonBoundaryTrace, comp_apply,
      tr.traceL_eq_zero_of_mem_zero ENNReal.ofNat_ne_top (u.property a), map_zero]
  let w (a : Fin 2) := poissonRectangleAveragingInterpolant M sides (fn ((u : U[Ω]) a))
  let v : stokesRectangleQ1VelocityTestSpace M R hI := ⟨WithLp.toLp 2 w,
    fun a => poissonRectangleAveragingInterpolant_mem_testSpace M tr sides (fn ((u : U[Ω]) a))⟩
  have hv0 := stokesRectangleQ1VelocityTestSpace_le_zeroBoundary M R hI hcover v.property
  have hw (a : Fin 2) : ‖w a‖ ≤ K * ‖(u : U[Ω]) a‖ := by
    let z : SobolevEuclideanZero 2 1 2 Ω := ⟨w a, hv0 a⟩
    have hz := SobolevEuclideanZero.norm_le_gradNorm (p := 2) (d := 1)
      ENNReal.ofNat_ne_top hr hΩ z
    rw [ENNReal.toReal_ofNat, Real.rpow_two, ← Real.sqrt_eq_rpow] at hz
    change ‖w a‖ ≤ _ at hz
    have hgrad := weakAveraging_gradNorm_le M R hI ((u : U[Ω]) a) (hu a) hρ ha
    calc
      _ ≤ Real.sqrt (1 + (2 * r) ^ 2) * gradNorm (w a) := hz
      _ ≤ Real.sqrt (1 + (2 * r) ^ 2) * (112 * ρ * ‖(u : U[Ω]) a‖) :=
        mul_le_mul_of_nonneg_left (hgrad.trans
          (mul_le_mul_of_nonneg_left (gradNorm_le_norm _) (by positivity))) (Real.sqrt_nonneg _)
      _ ≤ K * ‖(u : U[Ω]) a‖ := by
        dsimp only [K]
        rw [add_mul, one_mul]
        nlinarith only [norm_nonneg ((u : U[Ω]) a)]
  refine ⟨v, ?_, ?_⟩
  · change ‖(v : U[Ω])‖ ≤ K * ‖(u : U[Ω])‖
    apply (sq_le_sq₀ (norm_nonneg _) (by dsimp [K]; positivity)).mp
    rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hw a) 2
  · let d : X[Ω] := u - ⟨(v : U[Ω]), hv0⟩
    change |stokesPressureForm Ω (weakDeriv p 0) (u : U[Ω]) -
      stokesPressureForm Ω (weakDeriv p 0) (v : U[Ω])| ≤ _
    rw [← map_sub]
    change |stokesPressureForm Ω (weakDeriv p 0) (d : U[Ω])| ≤ _
    rw [stokesPressureForm_eq_neg_sum_rectangle_gradient M tr, abs_neg]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hcomp (a : Fin 2) :
        |∑ i, ⟪weakDeriv (poissonRectangleRestrictH1 M i p) (MultiIndexLE.single a),
          weakDeriv (poissonRectangleRestrictH1 M i ((d : U[Ω]) a)) 0⟫_ℝ| ≤
        4 * A * stokesRectangleWeightedPressureGradient M p * ‖u‖ := by
      have hloc := (hCl M R hI ha ((u : U[Ω]) a) (hu a)).2.1
      refine (cellGradient_pairing_bound M p ((u : U[Ω]) a) ((d : U[Ω]) a) a hA.le hloc).trans ?_
      exact mul_le_mul_of_nonneg_left
        ((gradNorm_le_norm _).trans (PiLp.norm_apply_le (u : U[Ω]) a))
        (mul_nonneg (by positivity) (Real.sqrt_nonneg _))
    exact (Finset.sum_le_sum fun a _ => hcomp a).trans_eq (by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
      ring)

set_option maxHeartbeats 4200000 in
-- The enclosed test annihilates constants in the full weak pressure pairing.
/-- The locally weighted bound of Lemma 3.15 controls the volume
mean-free pressure using an enclosed subspace of the velocity tests. -/
theorem exists_lemma_3_15_meanFree_dual_norm_locally_weighted (ρ L r : ℝ)
    (hρ : 0 ≤ ρ) (hL : 0 ≤ L) (hr : 0 ≤ r) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ {Ω : Opens V} [IsFiniteMeasure (volume.restrict (Ω : Set V))]
      {I : Type*} [Fintype I]
      (M : PoissonRectangleQ1Mesh Ω I) (R : PoissonRectangleSideRefinement M)
      (hI : M.triangulation.InteriorEdgesSubset)
      (Xh : Submodule ℝ (StokesVelocity Ω)),
      stokesRectangleQ1VelocityTestSpace M R hI ≤ Xh →
      (frontier (Ω : Set V) ⊆ M.essentialSides (poissonRectangleDirichletSides M R)) →
      (∀ i, (M.cells i).aspect ≤ ρ) → (Ω : Set V) ⊆ Metric.ball 0 r →
      (∀ q : stokesMeanZeroPressure Ω, ∃ u : stokesZeroBoundaryVelocity Ω,
        ‖u‖ ≤ L * ‖q‖ ∧ ‖q‖ ^ 2 ≤ stokesPressureForm Ω (q : StokesPressure Ω) u) →
      ∀ p : H[Ω],
        c₁ * ‖stokesPressureMeanZeroProjection Ω (weakDeriv p 0)‖ -
          c₂ * stokesRectangleWeightedPressureGradient M p ≤
            ‖(stokesPressureForm Ω (weakDeriv p 0)).comp Xh.subtypeL‖ := by
  obtain ⟨K, hK, C, hC, htest⟩ := exists_stokesRectangleWeightedPressureTest ρ r hρ hr
  let c₁ := (K * (L + 1))⁻¹
  let c₂ := C / K
  have hL₁ : 0 < L + 1 := by positivity
  have hc₁ : 0 < c₁ := inv_pos.mpr (mul_pos hK hL₁)
  have hc₂ : 0 < c₂ := div_pos hC hK
  refine ⟨c₁, hc₁, c₂, hc₂, ?_⟩
  intro Ω _ I _ M R hI Xh hY hcover ha hΩ hdiv p
  let q : stokesMeanZeroPressure Ω := ⟨stokesPressureMeanZeroProjection Ω (weakDeriv p 0),
    stokesPressureMeanZeroProjection_mem Ω _⟩
  let G := (stokesPressureForm Ω (weakDeriv p 0)).comp Xh.subtypeL
  let W := stokesRectangleWeightedPressureGradient M p
  have hW : 0 ≤ W := Real.sqrt_nonneg _
  change c₁ * ‖q‖ - c₂ * W ≤ ‖G‖
  by_cases hq : q = 0
  · rw [hq, norm_zero, mul_zero, zero_sub]
    exact (neg_nonpos.mpr (mul_nonneg hc₂.le hW)).trans (norm_nonneg _)
  have hqpos : 0 < ‖q‖ := norm_pos_iff.mpr hq
  obtain ⟨u, hu, hFu⟩ := hdiv q
  obtain ⟨w, hw, herr⟩ := htest M R hI hcover ha hΩ p u
  let v : Xh := Submodule.inclusion hY w
  have hv : G v ≤ (‖G‖ * K) * ‖u‖ := calc
    _ ≤ ‖G v‖ := le_abs_self _
    _ ≤ ‖G‖ * ‖v‖ := G.le_opNorm _
    _ ≤ ‖G‖ * (K * ‖u‖) := mul_le_mul_of_nonneg_left hw (norm_nonneg _)
    _ = _ := by ring
  let tr := M.triangulation.traceFamily hI
  have hu_trace (a : Fin 2) :
      tr.traceL 2 ENNReal.ofNat_ne_top ((u : U[Ω]) a) = 0 :=
    tr.traceL_eq_zero_of_mem_zero ENNReal.ofNat_ne_top (u.property a)
  have hflux := stokesDivergence_integral_eq_zero_of_fullTrace Ω tr
    ((stokesFullTrace_eq_zero_iff Ω tr (u : U[Ω])).2 hu_trace)
  have hpair_eq : stokesPressureForm Ω (q : StokesPressure Ω) (u : U[Ω]) =
      stokesPressureForm Ω (weakDeriv p 0) (u : U[Ω]) :=
    stokesPressureForm_meanZeroProjection_eq Ω _ hflux
  rw [hpair_eq] at hFu
  have hpair := (le_abs_self _).trans herr
  change stokesPressureForm Ω (weakDeriv p 0) (u : U[Ω]) - G v ≤ C * W * ‖u‖ at hpair
  have hcoef : 0 ≤ ‖G‖ * K + C * W := by positivity
  have hb : ‖q‖ ^ 2 ≤ (‖G‖ * K + C * W) * ((L + 1) * ‖q‖) := by
    refine hFu.trans (le_trans ?_ (mul_le_mul_of_nonneg_left (hu.trans ?_) hcoef))
    · rw [add_mul]
      linarith only [hv, hpair]
    · rw [add_mul, one_mul]
      exact le_add_of_nonneg_right (norm_nonneg _)
  have hb' : ‖q‖ ≤ (‖G‖ * K + C * W) * (L + 1) := by
    apply le_of_mul_le_mul_right _ hqpos
    simpa only [pow_two, mul_assoc] using hb
  apply (mul_le_mul_iff_left₀ (mul_pos hK hL₁)).mp
  have hfactor : (c₁ * ‖q‖ - c₂ * W) * (K * (L + 1)) =
      ‖q‖ - C * W * (L + 1) := by
    dsimp only [c₁, c₂]
    field_simp [hK.ne', hL₁.ne']
  rw [hfactor]
  linarith only [hb', show (‖G‖ * K + C * W) * (L + 1) =
    ‖G‖ * (K * (L + 1)) + C * W * (L + 1) by ring]

set_option maxHeartbeats 2200000 in
-- Specialization elaborates the pressure projection and the dependent velocity spaces.
/-- The enclosed form of Lemma 3.15 with the cellwise pressure-gradient
defect for pressures already in the volume-mean-zero space. -/
theorem exists_lemma_3_15_dual_norm_locally_weighted (ρ L r : ℝ)
    (hρ : 0 ≤ ρ) (hL : 0 ≤ L) (hr : 0 ≤ r) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ {Ω : Opens V} [IsFiniteMeasure (volume.restrict (Ω : Set V))]
      {I : Type*} [Fintype I]
      (M : PoissonRectangleQ1Mesh Ω I) (R : PoissonRectangleSideRefinement M)
      (hI : M.triangulation.InteriorEdgesSubset)
      (Xh : Submodule ℝ (StokesVelocity Ω)),
      stokesRectangleQ1VelocityTestSpace M R hI ≤ Xh →
      (frontier (Ω : Set V) ⊆ M.essentialSides (poissonRectangleDirichletSides M R)) →
      (∀ i, (M.cells i).aspect ≤ ρ) → (Ω : Set V) ⊆ Metric.ball 0 r →
      (∀ q : stokesMeanZeroPressure Ω, ∃ u : stokesZeroBoundaryVelocity Ω,
        ‖u‖ ≤ L * ‖q‖ ∧ ‖q‖ ^ 2 ≤ stokesPressureForm Ω (q : StokesPressure Ω) u) →
      ∀ p : H[Ω], weakDeriv p 0 ∈ stokesMeanZeroPressure Ω →
        c₁ * ‖weakDeriv p 0‖ - c₂ * stokesRectangleWeightedPressureGradient M p ≤
          ‖(stokesPressureForm Ω (weakDeriv p 0)).comp Xh.subtypeL‖ := by
  obtain ⟨a, ha, d, hd, h⟩ := exists_lemma_3_15_meanFree_dual_norm_locally_weighted ρ L r hρ hL hr
  refine ⟨a, ha, d, hd, ?_⟩
  intro Ω _ I _ M R hI Xh hY hcover hshape hΩ hdiv p hp
  have hproj : stokesPressureMeanZeroProjection Ω (weakDeriv p 0) = weakDeriv p 0 := by
    dsimp only [stokesPressureMeanZeroProjection]
    rw [(mem_stokesMeanZeroPressure_iff_inner Ω _).mp hp, zero_div, zero_smul, sub_zero]
  simpa only [hproj] using h M R hI Xh hY hcover hshape hΩ hdiv p

end
end ElmanSilvesterWathen.Chapter03
