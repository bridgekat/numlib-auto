/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Product.Tikhonov
import Mathlib.Topology.Sequences
import Numlib.Topology.WeakUnivalence

/-!
# Inexact Tikhonov iterates

The trial points need not be feasible. Ambient P₀ gives an open embedding for
each positively regularized natural map and lets its small fibers be localized.
-/

open Bornology Filter Metric Set Topology

namespace ProductVI

variable {ι : Type*} [Fintype ι] {E : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
  [∀ i, FiniteDimensional ℝ (E i)]

local notation "V" => PiLp 2 E

omit [Fintype ι] [∀ i, FiniteDimensional ℝ (E i)] in
/-- An infinite inexact Tikhonov run obeys the residual test of each
regularized problem and never triggers the exact stopping condition. -/
structure IsInexactTikhonovRun (K : Set V) (F : V → V)
    (ε ρ : ℕ → ℝ) (u : ℕ → V) : Prop where
  parameter_pos : ∀ k, 0 < ε k
  parameter_antitone : Antitone ε
  parameter_tendsto : Tendsto ε atTop (𝓝 0)
  tolerance_nonneg : ∀ k, 0 ≤ ρ k
  tolerance_antitone : Antitone ρ
  tolerance_tendsto : Tendsto ρ atTop (𝓝 0)
  nonterminal : ∀ k, ¬ IsVariationalInequalitySolution F 0 0 K (u k)
  residual : ∀ k, ‖variationalInequalityNaturalMap K (fun x => F x + ε k • x)
    (u (k + 1))‖ ≤ ρ k

/-- Each inexact residual test has a feasible witness, since it accepts
the exact solution of the positively regularized VI. -/
theorem exists_inexactTikhonovStep {K : ∀ i, Set (E i)} {F : V → V} {ε ρ : ℝ}
    (hP : IsPZeroOn F (feasible K)) (hne : (feasible K).Nonempty)
    (hcl : ∀ i, IsClosed (K i)) (hc : ∀ i, Convex ℝ (K i))
    (hF : ContinuousOn F (feasible K)) (hε : 0 < ε) (hρ : 0 ≤ ρ) :
    ∃ x ∈ feasible K,
      ‖variationalInequalityNaturalMap (feasible K) (fun y => F y + ε • y) x‖ ≤ ρ := by
  let _ := FiniteDimensional.completeSpace ℝ V
  obtain ⟨x, hx, _⟩ := hP.existsUnique_solution_regularization hε hne hcl hc hF
  refine ⟨x, (isVariationalInequalitySolution_zero_zero_iff.mp hx).1, ?_⟩
  simpa only [(isVariationalInequalitySolution_iff_naturalMap_eq_zero hne
    (isClosed_feasible hcl) (convex_feasible hc)).mp hx, norm_zero] using hρ

/-- Every infinite inexact Tikhonov run is bounded, and its cluster points
solve the original VI, for a continuous ambient P₀ field with a nonempty
bounded solution set. -/
theorem IsInexactTikhonovRun.isBounded_and_solution_clusters
    {K : ∀ i, Set (E i)} {F : V → V} {ε ρ : ℕ → ℝ} {u : ℕ → V}
    (h : IsInexactTikhonovRun (feasible K) F ε ρ u)
    (hP : IsPZeroOn F univ) (hF : Continuous F)
    (hcl : ∀ i, IsClosed (K i)) (hc : ∀ i, Convex ℝ (K i))
    (hne : {x | IsVariationalInequalitySolution F 0 0 (feasible K) x}.Nonempty)
    (hb : IsBounded {x | IsVariationalInequalitySolution F 0 0 (feasible K) x}) :
    IsBounded (range u) ∧
      ∀ z, MapClusterPt z atTop u → IsVariationalInequalitySolution F 0 0 (feasible K) z := by
  let _ := FiniteDimensional.completeSpace ℝ V
  obtain ⟨a, ha⟩ := hne
  have hKne : (feasible K).Nonempty := ⟨a, (isVariationalInequalitySolution_zero_zero_iff.mp ha).1⟩
  have hKcl := isClosed_feasible hcl
  have hKcv := convex_feasible hc
  let f := variationalInequalityNaturalMap (feasible K) F
  let G (k : ℕ) := variationalInequalityNaturalMap (feasible K) (fun x => F x + ε k • x)
  have hf : Continuous f := continuous_naturalMap hKne hKcl hKcv hF
  have hG (k : ℕ) : IsOpenEmbedding (G k) :=
    (hP.isPOn_regularization (h.parameter_pos k)).isOpenEmbedding_naturalMap
      (hF.add (continuous_id.const_smul (ε k))) hKne hcl hc
  have hzero : f ⁻¹' {0} = {x | IsVariationalInequalitySolution F 0 0 (feasible K) x} := by
    ext x
    exact (isVariationalInequalitySolution_iff_naturalMap_eq_zero hKne hKcl hKcv).symm
  obtain ⟨U, hUo, hUb, hsub, r, hr, hbd⟩ :=
    exists_ball_clearance_zeroSet hf (hzero.symm ▸ hb)
  have ha0 : f a = 0 :=
    (isVariationalInequalitySolution_iff_naturalMap_eq_zero hKne hKcl hKcv).mp ha
  have haU : a ∈ U := hsub ha0
  have hdiff (k : ℕ) (x : V) : dist (G k x) (f x) ≤ ε k * ‖x‖ := by
    refine (dist_naturalMap_le hKne hKcl hKcv x).trans_eq ?_
    change dist (F x + ε k • x) (F x) = _
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (h.parameter_pos k).le]
  obtain ⟨R, hR, hRsub⟩ := hUb.closure.exists_pos_norm_le
  have hεR : Tendsto (fun k => ε k * R) atTop (𝓝 0) := by
    simpa only [zero_mul] using h.parameter_tendsto.mul_const R
  have hloc : ∀ᶠ k in atTop, u (k + 1) ∈ U := by
    filter_upwards [hεR.eventually (gt_mem_nhds hr),
      h.tolerance_tendsto.eventually (gt_mem_nhds hr)] with k hk hρ
    have hbound (x : V) (hx : x ∈ closure U) : dist (G k x) (f x) < r :=
      (hdiff k x).trans_lt
        ((mul_le_mul_of_nonneg_left (hRsub x hx) (h.parameter_pos k).le).trans_lt hk)
    have haG : ‖G k a‖ < r := by
      simpa only [ha0, dist_zero_right] using hbound a (subset_closure haU)
    have hbdG (x : V) (hx : x ∈ frontier U) : 3 * r ≤ ‖G k x‖ := by
      have htri := dist_triangle (f x) (G k x) 0
      rw [dist_zero_right, dist_zero_right, dist_comm (f x) (G k x)] at htri
      linarith only [htri, hbd x hx, hbound x (frontier_subset_closure hx)]
    have hunif (S : Set V) : TendstoUniformlyOn (fun _ : ℕ => G k) (G k) atTop S :=
      Metric.tendstoUniformlyOn_iff.mpr fun δ hδ =>
        Eventually.of_forall fun _ _ _ => by simpa only [dist_self] using hδ
    have hnear := ball_subset_image_and_preimage_subset_of_openEmbedding_approximation
      (hG k).continuous (fun _ => hG k) (fun S _ => hunif S) hUo hUb haU hr haG hbdG
    exact hnear.2 (mem_ball_zero_iff.mpr ((h.residual k).trans_lt hρ))
  obtain ⟨N, hN⟩ := eventually_atTop.mp hloc
  have hbounded : IsBounded (range u) := by
    refine (hUb.union ((finite_Icc 0 N).image u).isBounded).subset ?_
    rintro _ ⟨k, rfl⟩
    by_cases hk : k ≤ N
    · exact Or.inr ⟨k, ⟨Nat.zero_le _, hk⟩, rfl⟩
    · have he : k - 1 + 1 = k := by omega
      exact Or.inl (he ▸ hN (k - 1) (by omega))
  refine ⟨hbounded, fun z hz => ?_⟩
  obtain ⟨M, hM, hMsub⟩ := hbounded.exists_pos_norm_le
  have hεM : Tendsto (fun k => ε k * M) atTop (𝓝 0) := by
    simpa only [zero_mul] using h.parameter_tendsto.mul_const M
  have hlimnorm : Tendsto (fun k => ‖f (u k)‖) atTop (𝓝 0) := by
    apply (tendsto_add_atTop_iff_nat 1).mp
    have hlim := hεM.add h.tolerance_tendsto
    rw [add_zero] at hlim
    refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_) hlim
    have hbound := hdiff k (u (k + 1))
    have hnorm := hMsub (u (k + 1)) (mem_range_self (k + 1))
    have htri := dist_triangle (f (u (k + 1))) (G k (u (k + 1))) 0
    rw [dist_zero_right, dist_zero_right, dist_comm (f (u (k + 1))) (G k (u (k + 1)))] at htri
    exact htri.trans (add_le_add
      (hbound.trans (mul_le_mul_of_nonneg_left hnorm (h.parameter_pos k).le)) (h.residual k))
  have hlim := tendsto_zero_iff_norm_tendsto_zero.mpr hlimnorm
  have hz0 : f z = 0 := by
    obtain ⟨k, hk, hzu⟩ := hz.tendsto_subseq
    exact tendsto_nhds_unique (hf.continuousAt.tendsto.comp hzu)
      (hlim.comp hk.tendsto_atTop)
  exact (isVariationalInequalitySolution_iff_naturalMap_eq_zero hKne hKcl hKcv).mpr hz0

end ProductVI
