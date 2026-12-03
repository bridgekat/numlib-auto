/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Analytic.SubanalyticProjection
import Numlib.Analysis.Analytic.TrajectoryGraph
import NumlibSurface.FacchineiPang.Chapter12.Section02.CurveSelection

/-!
# Subanalytic Tikhonov trajectory convergence
-/

open Bornology Filter Metric RealAnalyticGeometry Set Topology
open scoped Topology

namespace FacchineiPang.Chapter12

variable {N : ℕ} {d : Fin N → ℕ}
local notation "Blocks" => (fun i : Fin N => EuclideanSpace ℝ (Fin (d i)))
local notation "Profile" => PiLp 2 Blocks

private theorem isSubanalytic_product {K : ∀ i, Set (Blocks i)}
    (hK : ∀ i, IsSubanalytic (K i)) : IsSubanalytic (equation_12_2_1 K) := by
  classical
  have hpre (i : Fin N) : IsSubanalytic ((fun x : Profile => x i) ⁻¹' K i) :=
    (hK i).preimage ((PiLp.proj (𝕜 := ℝ) 2 Blocks i).analyticOnNhd univ)
  have he : equation_12_2_1 K = ⋂ i, ((fun x : Profile => x i) ⁻¹' K i) := by
    ext x
    simp [equation_12_2_1, Chapter03.equation_3_5_1, ProductVI.feasible]
  rw [he]
  exact IsSubanalytic.iInter_finite hpre

/-- **Theorem 12.2.8** of [facchinei2003finite] from bounded subanalytic
complementation and planar curve selection. Curve selection is applied to the
squared distance to a cluster point, so the ambient dimension for that step is two. -/
theorem theorem_12_2_8_of_bounded_complement_and_planar_curve_selection
    {K : ∀ i, Set (Blocks i)} {F : Profile → Profile} {u : ℝ → Profile}
    (hcl : ∀ i, IsClosed (K i)) (hc : ∀ i, Convex ℝ (K i))
    (hK : ∀ i x, x ∈ K i → IsSubanalyticAt (K i) x)
    (hF : Continuous F) (hFg : ∀ p ∈ range (fun x => (x, F x)),
      IsSubanalyticAt (range (fun x => (x, F x))) p)
    (hP : ProductVI.IsPZeroOn F (equation_12_2_1 K))
    (hu : IsVariationalInequalityRegularizationTrajectory (equation_12_2_1 K) F id u)
    (hcomp : ∀ Q : Set (Profile × Profile), IsBounded Q → IsSubanalytic Q → IsSubanalytic Qᶜ)
    (hcurve : ∀ Q : Set (ℝ × ℝ), IsBounded Q → IsSubanalytic Q → (0, 0) ∈ closure Q →
      (0, 0) ∉ Q → ∃ γ : ℝ → ℝ × ℝ, ContinuousOn γ (Icc 0 1) ∧
        γ 0 = (0, 0) ∧ MapsTo γ (Ioc 0 1) Q) :
    let S := {z | IsVariationalInequalitySolution F 0 0 (equation_12_2_1 K) z}
    let B := limsup (fun t => ((‖u t‖ : ℝ) : EReal)) (𝓝[>] (0 : ℝ)) < ⊤
    (B ↔ ∃ z, Tendsto u (𝓝[>] (0 : ℝ)) (𝓝 z)) ∧
      (S.Nonempty → IsBounded S → ∃ z ∈ S, Tendsto u (𝓝[>] (0 : ℝ)) (𝓝 z)) := by
  dsimp only
  let C := equation_12_2_1 K
  have hCne : C.Nonempty := ⟨u 1, hu.mem one_pos⟩
  have hCcl : IsClosed C := ProductVI.isClosed_feasible hcl
  have hCcv : Convex ℝ C := ProductVI.convex_feasible hc
  have hCs : IsSubanalytic C := isSubanalytic_product fun i =>
    (hcl i).isSubanalytic_iff.mpr (hK i)
  have hgraph : (range fun x => (x, F x)) = F.graph := by
    ext ⟨x, y⟩
    constructor
    · rintro ⟨z, hz⟩
      have hx : z = x := congrArg Prod.fst hz
      subst z
      exact congrArg Prod.snd hz
    · intro hy
      exact ⟨x, Prod.ext rfl hy⟩
  have hFcl : IsClosed (range fun x => (x, F x)) := by rw [hgraph]; exact hF.isClosed_graph
  have hFs : IsSubanalytic (range fun x => (x, F x)) := hFcl.isSubanalytic_iff.mpr hFg
  have hPs := isSubanalytic_graph_bestApprox_of_bounded_complement hCne hCcl hCcv hCs hcomp
  have hfixed (t : ℝ) (ht : 0 < t) (x : Profile) :
      bestApprox C (x - (F x + t • x)) = x ↔ x = u t := by
    have hs := (hP.isPOn_regularization ht).subsingleton_solutions
    have he : IsVariationalInequalitySolution (fun y => F y + t • y) 0 0 C x ↔
        bestApprox C (x - (F x + t • x)) = x := by
      rw [isVariationalInequalitySolution_iff_naturalMap_eq_zero hCne hCcl hCcv,
        variationalInequalityNaturalMap, sub_eq_zero, eq_comm]
    refine ⟨fun hp => hs (he.mpr hp) (hu t ht), ?_⟩
    rintro rfl
    exact he.mp (hu t ht)
  have hbounded (hb : limsup (fun t => ((‖u t‖ : ℝ) : EReal)) (𝓝[>] (0 : ℝ)) < ⊤) :
      ∃ z, IsVariationalInequalitySolution F 0 0 C z ∧
        Tendsto u (𝓝[>] (0 : ℝ)) (𝓝 z) := by
    obtain ⟨R, hR⟩ := IsVariationalInequalityRegularizationTrajectory.limsup_norm_lt_top_iff.mp hb
    have hball : ∀ᶠ t in 𝓝[>] (0 : ℝ), u t ∈ closedBall 0 R := by
      simpa only [mem_closedBall, dist_zero_right] using hR
    obtain ⟨z, hzR, hz⟩ := (isCompact_closedBall (0 : Profile) R).exists_mapClusterPt_of_frequently
      hball.frequently
    let s (t : ℝ) := ‖u t - z‖ ^ 2
    let S := (fun t => (t, s t)) '' {t ∈ Ioo (0 : ℝ) 1 | u t ∈ closedBall 0 R}
    have hS : IsSubanalytic S := isSubanalytic_truncated_squaredDistanceGraph
      hF hFs hPs hfixed R z
    have hbS : IsBounded S := by
      apply ((isBounded_Ioo (a := (0 : ℝ)) (b := 1)).prod
        (isBounded_Icc (a := (0 : ℝ)) (b := (R + R) ^ 2))).subset
      rintro p ⟨t, ⟨ht, htu⟩, rfl⟩
      have htu' := mem_closedBall_zero_iff.mp htu
      have hzR' := mem_closedBall_zero_iff.mp hzR
      exact ⟨ht, sq_nonneg _,
        pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (add_le_add htu' hzR')) 2⟩
    have h0cl : (0, 0) ∈ closure S := by
      apply Metric.mem_closure_iff.mpr
      intro ε hε
      have hpar : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo 0 (min ε 1) :=
        Ioo_mem_nhdsGT (lt_min hε zero_lt_one)
      have hd := hz.frequently (ball_mem_nhds z (Real.sqrt_pos.2 hε))
      obtain ⟨t, htD, ht, htB⟩ := (hd.and_eventually (hpar.and hball)).exists
      have hsε : s t < ε := by
        have hn : ‖u t - z‖ < √ε := by simpa only [mem_ball, dist_eq_norm] using htD
        rw [← Real.sq_sqrt hε.le]
        exact (sq_lt_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mpr hn
      refine ⟨(t, s t), ⟨t, ⟨⟨ht.1, ht.2.trans_le (min_le_right _ _)⟩, htB⟩, rfl⟩, ?_⟩
      rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, zero_sub, abs_neg,
        abs_of_nonneg ht.1.le, Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg (sq_nonneg _)]
      exact ⟨ht.2.trans_le (min_le_left _ _), hsε⟩
    have h0 : (0, 0) ∉ S := by
      rintro ⟨t, ht, he⟩
      have he' : t = 0 := congrArg Prod.fst he
      exact ht.1.1.ne' he'
    obtain ⟨γ, hγ, hγ0, hγS⟩ := hcurve S hbS hS h0cl h0
    have hslim : Tendsto s (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      tendsto_of_positive_graph_arc hγ hγ0 (hγS.mono_right
        (image_mono fun _ ht => ht.1.1))
    have hzlim : Tendsto u (𝓝[>] (0 : ℝ)) (𝓝 z) := by
      apply Metric.tendsto_nhds.mpr
      intro ε hε
      filter_upwards [Metric.tendsto_nhds.mp hslim (ε ^ 2) (sq_pos_of_pos hε)] with t ht
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at ht
      rw [dist_eq_norm]
      exact (sq_lt_sq₀ (norm_nonneg _) hε.le).mp ht
    exact ⟨z, hu.solution_of_mapClusterPt_zero hCcl hF.continuousOn continuousOn_id hz, hzlim⟩
  refine ⟨⟨fun hb => ?_, fun ⟨z, hz⟩ => ?_⟩, fun hne hb => ?_⟩
  · obtain ⟨z, _, hz⟩ := hbounded hb
    exact ⟨z, hz⟩
  · exact IsVariationalInequalityRegularizationTrajectory.limsup_norm_lt_top_of_tendsto hz
  · exact hbounded (theorem_12_2_7 hcl hc hF.continuousOn hP hu hne hb)

end FacchineiPang.Chapter12
