/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Product.LocalShiftExistence
import Numlib.Analysis.Variational.Inequality.Product.Regularization
import Numlib.Analysis.Variational.Inequality.Regularization.Trajectory
import Numlib.Analysis.Variational.Inequality.Sensitivity.RadialPerturbation

/-!
# Tikhonov trajectories of product variational inequalities
-/

open Bornology Filter Metric Set Topology

namespace ProductVI

variable {ι : Type*} [Fintype ι] {E : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
  [∀ i, FiniteDimensional ℝ (E i)]

local notation "V" => PiLp 2 E

/-- A continuous P₀ field on a nonempty closed convex product has a
Tikhonov trajectory. -/
theorem IsPZeroOn.exists_tikhonovTrajectory {K : ∀ i, Set (E i)} {F : V → V}
    (hP : IsPZeroOn F (feasible K)) (hne : (feasible K).Nonempty)
    (hcl : ∀ i, IsClosed (K i)) (hc : ∀ i, Convex ℝ (K i))
    (hF : ContinuousOn F (feasible K)) :
    ∃ u, IsVariationalInequalityRegularizationTrajectory (feasible K) F id u := by
  classical
  have hex (t : ℝ) (ht : 0 < t) := hP.existsUnique_solution_regularization ht hne hcl hc hF
  refine ⟨fun t => if ht : 0 < t then (hex t ht).exists.choose else 0, fun t ht => ?_⟩
  simpa only [dite_eq_left ht, id_eq] using (hex t ht).exists.choose_spec

/-- A Tikhonov trajectory for a P₀ field is bounded over every parameter
half-line with a positive lower endpoint. -/
theorem IsPZeroOn.isBounded_tikhonovTrajectory_image_Ici
    {K : ∀ i, Set (E i)} {F : V → V} {u : ℝ → V} {δ : ℝ}
    (hP : IsPZeroOn F (feasible K)) (hδ : 0 < δ) (hne : (feasible K).Nonempty)
    (hcl : ∀ i, IsClosed (K i)) (hc : ∀ i, Convex ℝ (K i))
    (hF : ContinuousOn F (feasible K))
    (hu : IsVariationalInequalityRegularizationTrajectory (feasible K) F id u) :
    IsBounded (u '' Ici δ) := by
  let (i : ι) : CompleteSpace (E i) := FiniteDimensional.completeSpace ℝ (E i)
  have hblock (i : ι) : (K i).Nonempty := by
    obtain ⟨a, ha⟩ := hne
    exact ⟨a i, ha i⟩
  let a : V := WithLp.toLp 2 fun i => bestApprox (K i) 0
  have ha : a ∈ feasible K := fun i => bestApprox_mem (hblock i) (hcl i) (hc i) 0
  refine (hP.isBounded_weakRadialSublevel_regularization hδ hcl hF ha).subset ?_
  rintro _ ⟨t, ht, rfl⟩
  have ht0 : 0 < t := hδ.trans_le ht
  have htVI := solution_mem_weakRadialSublevel ha (hu t ht0)
  refine ⟨htVI.1, fun i => ?_⟩
  have hproj := inner_sub_bestApprox_le_zero (hblock i) (hcl i) (hc i) (0 : E i)
    (u t i) (htVI.1 i)
  change inner ℝ (0 - a i) (u t i - a i) ≤ 0 at hproj
  rw [zero_sub, inner_neg_left, neg_nonpos] at hproj
  have hp : 0 ≤ inner ℝ (u t i) (u t i - a i) := by
    have he : inner ℝ (u t i) (u t i - a i) =
        inner ℝ (u t i - a i) (u t i - a i) + inner ℝ (a i) (u t i - a i) := by
      rw [← inner_add_left, sub_add_cancel]
    rw [he]
    exact add_nonneg real_inner_self_nonneg hproj
  have hrad := htVI.2 i
  simp only [PiLp.add_apply, PiLp.smul_apply, inner_add_left, real_inner_smul_left, id_eq] at hrad ⊢
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_right ht hp)).trans hrad

/-- The Tikhonov trajectory of a continuous P₀ field on a closed convex
product is continuous at every positive parameter. -/
theorem IsPZeroOn.continuousOn_tikhonovTrajectory
    {K : ∀ i, Set (E i)} {F : V → V} {u : ℝ → V}
    (hP : IsPZeroOn F (feasible K)) (hne : (feasible K).Nonempty)
    (hcl : ∀ i, IsClosed (K i)) (hc : ∀ i, Convex ℝ (K i))
    (hF : ContinuousOn F (feasible K))
    (hu : IsVariationalInequalityRegularizationTrajectory (feasible K) F id u) :
    ContinuousOn u (Ioi 0) := by
  intro t ht
  have ht0 : 0 < t := ht
  let δ := t / 2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδt : δ < t := by dsimp [δ]; linarith
  have hb := hP.isBounded_tikhonovTrajectory_image_Ici hδ hne hcl hc hF hu
  have hlocParam : ∀ᶠ s in 𝓝[Ioi 0] t, δ ≤ s := nhdsWithin_le_nhds (le_mem_nhds hδt)
  have hloc : ∀ᶠ s in 𝓝[Ioi 0] t, u s ∈ closure (u '' Ici δ) :=
    hlocParam.mono fun s hs => subset_closure ⟨s, hs, rfl⟩
  refine hb.isCompact_closure.tendsto_nhds_of_unique_mapClusterPt hloc fun y _ hy => ?_
  have hyVI := hu.solution_of_mapClusterPt (isClosed_feasible hcl) hF continuousOn_id
    nhdsWithin_le_nhds (self_mem_nhdsWithin (a := t) (s := Ioi 0)) hy
  exact (hP.isPOn_regularization ht0).subsingleton_solutions hyVI (hu t ht0)

omit [∀ i, FiniteDimensional ℝ (E i)] in
/-- Every positively regularized solution of a P* field has bounded norm
in terms of any solution to the unregularized VI. -/
theorem IsPStarOnWith.sq_norm_tikhonov_le_of_solution
    {K : ∀ i, Set (E i)} {F : V → V} {u : ℝ → V} {σ t : ℝ} {a : V}
    (hP : IsPStarOnWith F (feasible K) σ) (ht : 0 < t)
    (hu : IsVariationalInequalityRegularizationTrajectory (feasible K) F id u)
    (ha : IsVariationalInequalitySolution F 0 0 (feasible K) a) :
    ‖u t‖ ^ 2 ≤ (1 + σ) * ‖a‖ ^ 2 := by
  let x := u t
  have haK : a ∈ feasible K := (isVariationalInequalitySolution_zero_zero_iff.mp ha).1
  have hxK : x ∈ feasible K := hu.mem ht
  have hleft : a ∈ weakRadialSublevel K F x := solution_mem_weakRadialSublevel hxK ha
  have hright : x ∈ weakRadialSublevel K (fun v => F v + t • id v) a :=
    solution_mem_weakRadialSublevel haK (hu t ht)
  let p i := blockPairing F x a i
  let b i := inner ℝ (x i) (x i - a i)
  have hblock (i : ι) : p i + t * b i ≤ 0 := by
    have hl := hleft.2 i
    have hr := hright.2 i
    rw [show a i - x i = -(x i - a i) by abel, inner_neg_right, neg_nonpos] at hl
    simp only [PiLp.add_apply, PiLp.smul_apply, id_eq, inner_add_left, real_inner_smul_left] at hr
    dsimp only [p, b]
    rw [blockPairing, inner_sub_left]
    linarith only [hl, hr]
  have hbound (i : ι) : max 0 (p i) ≤ t * (‖a i‖ ^ 2 / 2) := by
    have hc := real_inner_le_norm (x i) (a i)
    have hb : -(b i) ≤ ‖a i‖ ^ 2 / 2 := by
      dsimp only [b]
      rw [inner_sub_right, real_inner_self_eq_norm_sq]
      nlinarith only [hc, sq_nonneg (‖x i‖ - ‖a i‖), sq_nonneg ‖x i‖]
    refine max_le (by positivity) ?_
    exact (show p i ≤ t * (-(b i)) by linarith only [hblock i]).trans
      (mul_le_mul_of_nonneg_left hb ht.le)
  have hsum : (∑ i, max 0 (p i)) ≤ t * (‖a‖ ^ 2 / 2) := by
    have hs := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hbound i)
    rwa [← Finset.mul_sum, ← Finset.sum_div, ← PiLp.norm_sq_eq_of_L2] at hs
  have htot := Finset.sum_nonpos (fun i (_ : i ∈ Finset.univ) => hblock i)
  have hbSum : (∑ i, b i) = inner ℝ x (x - a) := by
    simp only [b, PiLp.inner_apply, PiLp.sub_apply]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hbSum, show (∑ i, p i) =
    inner ℝ (F x - F a) (x - a) from sum_blockPairing F x a] at htot
  have hP' := hP.2 hxK haK
  change -σ * (∑ i, max 0 (p i)) ≤ inner ℝ (F x - F a) (x - a) at hP'
  have ha' := mul_le_mul_of_nonneg_left hsum hP.1.le
  have hin : inner ℝ x (x - a) ≤ σ * (‖a‖ ^ 2 / 2) := by
    apply (mul_le_mul_iff_left₀ ht).mp
    nlinarith only [htot, hP', ha']
  rw [inner_sub_right, real_inner_self_eq_norm_sq] at hin
  nlinarith only [hin, real_inner_le_norm x a, sq_nonneg (‖x‖ - ‖a‖)]

/-- For a continuous P* field on a closed convex product, the Tikhonov
trajectory is bounded near zero exactly when the original VI is solvable. -/
theorem IsPStarOnWith.isBoundedAtZero_tikhonovTrajectory_iff
    {K : ∀ i, Set (E i)} {F : V → V} {u : ℝ → V} {σ : ℝ}
    (hP : IsPStarOnWith F (feasible K) σ) (hcl : ∀ i, IsClosed (K i))
    (hF : ContinuousOn F (feasible K))
    (hu : IsVariationalInequalityRegularizationTrajectory (feasible K) F id u) :
    limsup (fun t => ((‖u t‖ : ℝ) : EReal)) (𝓝[>] (0 : ℝ)) < ⊤ ↔
      {a | IsVariationalInequalitySolution F 0 0 (feasible K) a}.Nonempty := by
  refine ⟨hu.nonempty_solutions_of_limsup_norm_lt_top (isClosed_feasible hcl) hF
    continuousOn_id, ?_⟩
  rintro ⟨a, ha⟩
  apply IsVariationalInequalityRegularizationTrajectory.limsup_norm_lt_top_iff.mpr
  refine ⟨Real.sqrt ((1 + σ) * ‖a‖ ^ 2),
    (eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)).mono fun t ht => ?_⟩
  exact (Real.le_sqrt (norm_nonneg _) (by have := hP.1; positivity)).mpr
    (hP.sq_norm_tikhonov_le_of_solution ht hu ha)

/-- A continuous P₀ field with nonempty bounded solutions has a Tikhonov
trajectory bounded near zero. The anchored radial homotopy confines the
unique regularized solutions in a fixed bounded open neighborhood. -/
theorem IsPZeroOn.isBoundedAtZero_tikhonovTrajectory_of_isBounded
    {K : ∀ i, Set (E i)} {F : V → V} {u : ℝ → V}
    (hP : IsPZeroOn F (feasible K)) (hcl : ∀ i, IsClosed (K i))
    (hc : ∀ i, Convex ℝ (K i)) (hF : ContinuousOn F (feasible K))
    (hu : IsVariationalInequalityRegularizationTrajectory (feasible K) F id u)
    (hne : {a | IsVariationalInequalitySolution F 0 0 (feasible K) a}.Nonempty)
    (hb : IsBounded {a | IsVariationalInequalitySolution F 0 0 (feasible K) a}) :
    limsup (fun t => ((‖u t‖ : ℝ) : EReal)) (𝓝[>] (0 : ℝ)) < ⊤ := by
  obtain ⟨a, ha⟩ := hne
  have haK := (isVariationalInequalitySolution_zero_zero_iff.mp ha).1
  obtain ⟨r, hr, hrsub⟩ := hb.subset_ball_lt 0 a
  let U := ball a r
  have haU : a ∈ U := mem_ball_self hr
  have hUo : IsOpen U := isOpen_ball
  let H (t : ℝ) (x : V) := t • F x + (1 - t) • (x - a)
  have havoid (x : V) (hx : x ∈ frontier U) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ¬ IsVariationalInequalitySolution (H t) 0 0 (feasible K) x := by
    intro hsol
    have hxU : x ∈ U := by
      by_cases ht1 : t = 1
      · apply hrsub
        simpa only [H, ht1, one_smul, sub_self, zero_smul, add_zero, mem_ofPred_eq] using hsol
      · have haH : IsVariationalInequalitySolution (H t) 0 0 (feasible K) a := by
          refine isVariationalInequalitySolution_zero_zero_iff.mpr ⟨haK, fun y hy => ?_⟩
          simpa only [H, sub_self, smul_zero, add_zero, real_inner_smul_left] using
            mul_nonneg ht.1 ((isVariationalInequalitySolution_zero_zero_iff.mp ha).2 y hy)
        have hP' := hP.isPOn_radialHomotopy t ⟨ht.1, lt_of_le_of_ne ht.2 ht1⟩ a
        have he := hP'.subsingleton_solutions hsol haH
        exact he ▸ haU
    exact hx.2 (hUo.interior_eq.symm ▸ hxU)
  obtain ⟨ε, hε, hpert⟩ :=
    exists_pos_forall_exists_variationalInequalitySolution_of_radialHomotopy_frontier
      (isClosed_feasible hcl) (convex_feasible hc) hF isOpen_ball isBounded_ball haK haU havoid
  have hUb : IsBounded (closure U) := isBounded_ball.closure
  obtain ⟨R, hR, hRsub⟩ := hUb.exists_pos_norm_le
  apply IsVariationalInequalityRegularizationTrajectory.limsup_norm_lt_top_iff.mpr
  have hsmall : 0 < ε / R := div_pos hε hR
  have hloc : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo 0 (ε / R) := Ioo_mem_nhdsGT hsmall
  refine ⟨R, hloc.mono fun t ht => ?_⟩
  let Ft (x : V) := F x + t • x
  have hFt : ContinuousOn Ft (feasible K) := hF.add (continuous_id.const_smul t).continuousOn
  have hclose (x : V) (hx : x ∈ feasible K ∩ closure U) : ‖Ft x - F x‖ < ε := by
    dsimp only [Ft]
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1.le]
    exact (mul_le_mul_of_nonneg_left (hRsub x hx.2) ht.1.le).trans_lt
      ((lt_div_iff₀ hR).mp ht.2)
  obtain ⟨z, hzU, hz⟩ := hpert Ft hFt hclose
  rw [(hP.isPOn_regularization ht.1).subsingleton_solutions (hu t ht.1) hz]
  exact hRsub z (subset_closure hzU)

end ProductVI
