/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.ProjectionIteration.Asymmetric
import Numlib.Analysis.Variational.Inequality.ProjectionIteration.SplitRate

/-!
# Asymmetric projection convergence

The error bound transfers by comparing the original natural residual
directly to the displacement of the asymmetric step.
-/

open ConvexAnalysis Filter Metric Set
open scoped InnerProductSpace Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {K : Set E} {F : E → E} {D : E →L[ℝ] E} {u : ℕ → E} {σ : ℝ}

/-- The linear change of coordinates transforms an asymmetric projection
trajectory into an exact splitting trajectory. -/
theorem IsAsymmetricProjectionIteration.resolvent_mem
    (hiter : IsAsymmetricProjectionIteration K F D u) (T : E ≃L[ℝ] E)
    [CompleteSpace E] (k : ℕ) :
    let C := normalizedSkewPart T D
    let H := fun z ↦ linearChangeVIField T F z - C z
    (T (u k) - H (T (u k)), T (u (k + 1))) ∈
      resolventRel (normalFieldRel (T '' K) (fun z ↦ C z)) 1 :=
  (asymmetricProjectionStep_iff_resolventRel T).mpr (hiter.2 k)

private theorem image_viSolutions_linearChange (T : E ≃L[ℝ] E) [CompleteSpace E] :
    T '' {x | IsVariationalInequalitySolution F 0 0 K x} =
      {y | IsVariationalInequalitySolution (linearChangeVIField T F) 0 0 (T '' K) y} := by
  ext y
  obtain ⟨x, rfl⟩ := T.surjective y
  change (∃ z, IsVariationalInequalitySolution F 0 0 K z ∧ T z = T x) ↔
    IsVariationalInequalitySolution (linearChangeVIField T F) 0 0 (T '' K) (T x)
  rw [isVariationalInequalitySolution_linearChange_iff]
  exact ⟨fun ⟨z, hz, he⟩ ↦ T.injective he ▸ hz, fun hx ↦ ⟨x, hx, rfl⟩⟩

private theorem dist_clm_le (T : E →L[ℝ] E) (x y : E) :
    dist (T x) (T y) ≤ ‖T‖ * dist x y := by
  rw [dist_eq_norm, dist_eq_norm, ← T.map_sub]
  exact T.le_opNorm (x - y)

variable [FiniteDimensional ℝ E]

/-- An asymmetric projection trajectory converges whenever the VI has a
solution and the transformed forward field is sufficiently cocoercive. -/
theorem IsAsymmetricProjectionIteration.exists_tendsto_solution
    (hiter : IsAsymmetricProjectionIteration K F D u)
    (hcl : IsClosed K) (hK : Convex ℝ K) (T : E ≃L[ℝ] E)
    [CompleteSpace E] (hmetric : ∀ z, inner ℝ (D z) z = ‖T z‖ ^ 2)
    (hH : IsCocoerciveOnWith (fun z ↦ linearChangeVIField T F z - normalizedSkewPart T D z)
      (T '' K) σ) (hσ : 1 / 2 < σ)
    (hne : {a | IsVariationalInequalitySolution F 0 0 K a}.Nonempty) :
    ∃ a, IsVariationalInequalitySolution F 0 0 K a ∧ Tendsto u atTop (𝓝 a) := by
  let C := normalizedSkewPart T D
  let H := fun z ↦ linearChangeVIField T F z - C z
  let Y := T '' K
  let A := normalFieldRel Y (fun z ↦ C z)
  have hYcl : IsClosed Y := T.toHomeomorph.isClosedMap _ hcl
  have hY : Convex ℝ Y := hK.linear_image T.toLinearEquiv.toLinearMap
  have hneY : Y.Nonempty := ⟨T (u 0), mem_image_of_mem T hiter.1⟩
  have hC : IsMonotoneOperatorOn (fun z ↦ C z) Y :=
    isMonotoneOperatorOn_iff.mpr fun x _ y _ ↦ by
      rw [← C.map_sub]
      exact (inner_normalizedSkewPart_self_eq_zero T hmetric (x - y)).ge
  have hA : IsMaximalMonotoneRel (innerₗ E) A :=
    isMaximalMonotoneRel_normalFieldRel hneY hYcl hY C.continuous.continuousOn hC
  have hdom : Prod.fst '' (A : Set (E × E)) = Y := image_fst_normalFieldRel
  have hrun : IsInexactForwardBackwardRun A H (fun _ ↦ 1) 0 (fun k ↦ T (u k))
      (fun k ↦ T (u (k + 1))) := by
    constructor
    · rw [hdom]
      intro k
      apply mem_image_of_mem
      cases k with
      | zero => exact hiter.1
      | succ k => exact (isVariationalInequalitySolution_zero_zero_iff.mp (hiter.2 k)).1
    · intro k
      simpa only [one_smul] using hiter.resolvent_mem T k
    · simp
  have hsum : (fun z ↦ C z + H z) = linearChangeVIField T F := by
    funext z
    dsimp only [H]
    abel
  have hsol (y : E) : (y, 0) ∈ addOperatorRel A H ↔
      IsVariationalInequalitySolution (linearChangeVIField T F) 0 0 Y y := by
    change (y, 0) ∈ addOperatorRel (normalFieldRel Y (fun z ↦ C z)) H ↔ _
    rw [addOperatorRel_normalFieldRel, hsum]
    exact zero_mem_normalFieldRel_iff
  have hne' : {y | (y, 0) ∈ addOperatorRel A H}.Nonempty := by
    obtain ⟨a, ha⟩ := hne
    exact ⟨T a, (hsol _).mpr ((isVariationalInequalitySolution_linearChange_iff T).mpr ha)⟩
  obtain ⟨b, hb, hlim⟩ := hrun.tendsto_mem_zero (m := 1) (M := 1) hA
    (by rwa [hdom]) one_pos (by linarith only [hσ]) (by simp) summable_zero hne'
  obtain ⟨a, rfl⟩ := T.surjective b
  refine ⟨a, (isVariationalInequalitySolution_linearChange_iff T).mp ((hsol _).mp hb), ?_⟩
  simpa only [Function.comp_def, T.symm_apply_apply] using
    T.symm.continuous.continuousAt.tendsto.comp hlim

set_option maxHeartbeats 1000000 in
-- The proof converts both set distances and residuals across the coordinate map.
/-- A natural-residual error bound for the original VI gives R-linear
convergence of the asymmetric projection trajectories. -/
theorem IsAsymmetricProjectionIteration.exists_rLinear_solution
    (hiter : IsAsymmetricProjectionIteration K F D u)
    (hcl : IsClosed K) (hK : Convex ℝ K) (T : E ≃L[ℝ] E)
    [CompleteSpace E] (hmetric : ∀ z, inner ℝ (D z) z = ‖T z‖ ^ 2)
    (hH : IsCocoerciveOnWith (fun z ↦ linearChangeVIField T F z - normalizedSkewPart T D z)
      (T '' K) σ) (hσ : 1 / 2 < σ)
    (hne : {a | IsVariationalInequalitySolution F 0 0 K a}.Nonempty)
    (herror : HasFeasibleNaturalResidualErrorBound K F) :
    ∃ a, IsVariationalInequalitySolution F 0 0 K a ∧ IsRLinearConvergence u a := by
  let C := normalizedSkewPart T D
  let H := fun z ↦ linearChangeVIField T F z - C z
  let Y := T '' K
  let S := {a | IsVariationalInequalitySolution F 0 0 K a}
  let S' := {a | IsVariationalInequalitySolution (fun z ↦ C z + H z) 0 0 Y a}
  have hYcl : IsClosed Y := T.toHomeomorph.isClosedMap _ hcl
  have hY : Convex ℝ Y := hK.linear_image T.toLinearEquiv.toLinearMap
  have hC : IsMonotoneOperatorOn (fun z ↦ C z) Y :=
    isMonotoneOperatorOn_iff.mpr fun x _ y _ ↦ by
      rw [← C.map_sub]
      exact (inner_normalizedSkewPart_self_eq_zero T hmetric (x - y)).ge
  have hsum : (fun z ↦ C z + H z) = linearChangeVIField T F := by
    funext z
    dsimp only [H]
    abel
  have hS' : S' = T '' S := by
    dsimp only [S', Y, S]
    rw [hsum, image_viSolutions_linearChange]
  have hdistS (x : E) : infDist (T x) S' ≤ ‖(T : E →L[ℝ] E)‖ * infDist x S := by
    obtain ⟨a, ha, he⟩ := exists_mem_closure_infDist_eq_dist hne x
    have hTa : T a ∈ closure (T '' S) :=
      image_closure_subset_closure_image T.continuous (mem_image_of_mem T ha)
    rw [hS', he, ← infDist_closure]
    exact (infDist_le_dist_of_mem hTa).trans (dist_clm_le (T : E →L[ℝ] E) x a)
  let B := (1 + ‖ContinuousLinearMap.id ℝ E - D‖) * (1 + ‖(T.symm : E →L[ℝ] E)‖)
  have hB : 0 < B := by dsimp only [B]; positivity
  obtain ⟨M, hM, ε, hε, herror⟩ := herror
  let N := (1 + ‖(T : E →L[ℝ] E)‖) * M * B
  have hN : 0 < N := by dsimp only [N]; positivity
  have hlocal : ∃ A > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ y ∈ Y, ∀ w,
      (y - (1 : ℝ) • H y, w) ∈ resolventRel (normalFieldRel Y (fun z ↦ C z)) 1 →
        dist y w ≤ δ → infDist y S' ≤ A * dist y w := by
    refine ⟨N, hN, ε / B, div_pos hε hB, ?_⟩
    intro y hy w hw hsmall
    obtain ⟨x, hx, rfl⟩ := hy
    obtain ⟨p, rfl⟩ := T.surjective w
    have hstep : IsVariationalInequalitySolution (fun z ↦ F x + D (z - x)) 0 0 K p :=
      (asymmetricProjectionStep_iff_resolventRel T).mp (by simpa only [one_smul] using hw)
    have hd : dist x p ≤ (1 + ‖(T.symm : E →L[ℝ] E)‖) * dist (T x) (T p) := by
      have he := dist_clm_le (T.symm : E →L[ℝ] E) (T x) (T p)
      simpa only [ContinuousLinearEquiv.coe_coe, T.symm_apply_apply] using
        he.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) dist_nonneg)
    have hr : ‖variationalInequalityNaturalMap K F x‖ ≤ B * dist (T x) (T p) :=
      (norm_naturalMap_le_asymmetric_step hcl hK hstep).trans
        ((mul_le_mul_of_nonneg_left hd (by positivity)).trans_eq (by dsimp only [B]; ring))
    have hsmall' : B * dist (T x) (T p) ≤ ε := by
      rw [mul_comm]
      exact (le_div_iff₀ hB).mp hsmall
    have hb := (herror x hx (hr.trans hsmall')).trans (mul_le_mul_of_nonneg_left hr hM.le)
    exact (hdistS x).trans
      ((mul_le_mul_of_nonneg_left hb (norm_nonneg _)).trans
        ((mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one)
          (mul_nonneg hM.le (mul_nonneg hB.le dist_nonneg))).trans_eq (by dsimp only [N]; ring)))
  obtain ⟨b, hb, hrate⟩ := exists_rLinear_solution_splitStep_of_local_bound hYcl hY hC
    C.continuous.continuousOn hH one_pos (by linarith only [hσ])
    (show S'.Nonempty from hS' ▸ hne.image T) (show T (u 0) ∈ Y from mem_image_of_mem T hiter.1)
    (fun k ↦ by simpa only [one_smul] using hiter.resolvent_mem T k) hlocal
  obtain ⟨a, rfl⟩ := T.surjective b
  have ha : IsVariationalInequalitySolution F 0 0 K a := by
    rw [hsum] at hb
    exact (isVariationalInequalitySolution_linearChange_iff T).mp hb
  obtain ⟨P, hP, q, hq, hrate⟩ := hrate
  let R := 1 + ‖(T.symm : E →L[ℝ] E)‖
  refine ⟨a, ha, R * P, by dsimp only [R]; positivity, q, hq, ?_⟩
  filter_upwards [hrate] with k hk
  have he := dist_clm_le (T.symm : E →L[ℝ] E) (T (u (k + 1))) (T a)
  simp only [ContinuousLinearEquiv.coe_coe, T.symm_apply_apply] at he
  exact he.trans ((mul_le_mul_of_nonneg_left hk (norm_nonneg _)).trans
    ((mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one)
      (mul_nonneg hP.le (pow_nonneg hq.1.le _))).trans_eq (by dsimp only [R]; ring)))
