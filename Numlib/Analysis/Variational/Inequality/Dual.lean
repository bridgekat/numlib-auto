/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Convex.Duality.Polar
import Numlib.Analysis.Convex.Recession.Cone
import Numlib.Analysis.InnerProductSpace.Monotonicity
import Numlib.Analysis.Variational.Inequality.Coercivity

/-!
# The Minty inequality and the dual gap

For a continuous pseudomonotone field, a variational inequality on a convex feasible set is
equivalent to the Minty inequality, which evaluates the field at the test points. This
gives a convex solution set and a dual gap formulation. An interior-dual condition on
one field value gives compactness and existence.
-/

open Set Filter Bornology
open scoped Topology
open ConvexAnalysis

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {K : Set V} {F : V → V} {x : V}

/-- A continuous pseudomonotone field on a convex set satisfies the standard variational
inequality at a feasible point exactly when it satisfies the Minty test inequalities there. -/
theorem isVariationalInequalitySolution_iff_minty_of_pseudoMonotone
    (hK : Convex ℝ K) (hF : ContinuousOn F K) (hP : IsPseudoMonotoneOn F K) :
    IsVariationalInequalitySolution F 0 0 K x ↔
      x ∈ K ∧ ∀ y ∈ K, 0 ≤ inner ℝ (F y) (y - x) := by
  rw [isVariationalInequalitySolution_zero_zero_iff]
  constructor
  · rintro ⟨hx, h⟩
    exact ⟨hx, fun y hy => hP hy hx (h y hy)⟩
  · rintro ⟨hx, h⟩
    refine ⟨hx, fun y hy => ?_⟩
    let z (t : ℝ) := x + t • (y - x)
    have htend : Tendsto z (𝓝[Set.Icc 0 1] (0 : ℝ)) (𝓝[K] x) := by
      apply tendsto_nhdsWithin_iff.2
      refine ⟨?_, eventually_mem_nhdsWithin.mono fun t ht => hK.add_smul_sub_mem hx hy ht⟩
      have hz : Continuous z := by dsimp [z]; fun_prop
      simpa only [ContinuousWithinAt, z, zero_smul, add_zero] using
        (hz.continuousAt (x := (0 : ℝ))).continuousWithinAt (s := Icc 0 1)
    have hlim : Tendsto (fun t => inner ℝ (F (z t)) (y - x))
        (𝓝[>] (0 : ℝ)) (𝓝 (inner ℝ (F x) (y - x))) := by
      have hioo : Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT zero_lt_one
      have hI : 𝓝[>] (0 : ℝ) ≤ 𝓝[Icc 0 1] (0 : ℝ) :=
        le_inf nhdsWithin_le_nhds (le_principal_iff.mpr (mem_of_superset hioo Ioo_subset_Icc_self))
      exact (((hF x hx).tendsto.comp htend).inner tendsto_const_nhds).mono_left hI
    refine ge_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
    have H := h (z t) (hK.add_smul_sub_mem hx hy (Ioo_subset_Icc_self ht))
    rw [show z t - x = t • (y - x) by simp only [z, add_sub_cancel_left],
      real_inner_smul_right] at H
    exact (mul_nonneg_iff_of_pos_left ht.1).1 H

/-- The solution set of a variational inequality for a continuous pseudomonotone field
on a convex set is convex. -/
theorem convex_setOf_isVariationalInequalitySolution_of_pseudoMonotone
    (hK : Convex ℝ K) (hF : ContinuousOn F K) (hP : IsPseudoMonotoneOn F K) :
    Convex ℝ {x | IsVariationalInequalitySolution F 0 0 K x} := by
  have hset : {x | IsVariationalInequalitySolution F 0 0 K x} =
      K ∩ ⋂ (y : V) (_ : y ∈ K), {x : V | inner ℝ (F y) x ≤ inner ℝ (F y) y} := by
    ext u
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter,
      isVariationalInequalitySolution_iff_minty_of_pseudoMonotone hK hF hP, inner_sub_right,
      sub_nonneg]
  rw [hset]
  exact hK.inter (convex_iInter fun y => convex_iInter fun _ =>
    convex_halfSpace_le (innerSL ℝ (F y)).toLinearMap.isLinear (inner ℝ (F y) y))

/-- A pseudomonotone variational inequality has a nonempty compact solution set if the field
at a feasible point lies in the interior of the dual of the recession cone. -/
theorem compact_nonempty_setOf_isVariationalInequalitySolution_of_mem_interior_dual
    [FiniteDimensional ℝ V] (hcl : IsClosed K) (hK : Convex ℝ K)
    (hF : ContinuousOn F K) (hP : IsPseudoMonotoneOn F K) {u : V} (hu : u ∈ K)
    (hd : F u ∈ interior (PointedCone.dual (innerₗ V) (recessionCone K) : Set V)) :
    {x | IsVariationalInequalitySolution F 0 0 K x}.Nonempty ∧
      IsCompact {x | IsVariationalInequalitySolution F 0 0 K x} := by
  let H := K ∩ {z : V | inner ℝ (F u) z ≤ inner ℝ (F u) u}
  have hHu : u ∈ H := ⟨hu, show inner ℝ (F u) u ≤ inner ℝ (F u) u from le_rfl⟩
  have hH : Convex ℝ H := hK.inter
    (convex_halfSpace_le (innerSL ℝ (F u)).toLinearMap.isLinear _)
  have hHcl : IsClosed H := hcl.inter (isClosed_le
    (continuous_const.inner continuous_id) continuous_const)
  have hHb : IsBounded H := by
    by_contra hnb
    obtain ⟨v, hv, hv₀⟩ := exists_ne_zero_mem_recessionCone_of_not_isBounded hH hHcl ⟨u, hHu⟩ hnb
    have hvK : v ∈ recessionCone K :=
      mem_recessionCone_of_exists_ray hK hcl ⟨u, fun t ht => (hv u hHu t ht).1⟩
    have hstep : inner ℝ (F u) (u + (1 : ℝ) • v) ≤ inner ℝ (F u) u :=
      (hv u hHu 1 zero_le_one).2
    have hnonpos : inner ℝ (F u) v ≤ 0 := by
      rw [one_smul, inner_add_right] at hstep
      linarith
    obtain ⟨ε, hε, he⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hd)
    let t : ℝ := ε / (2 * ‖v‖)
    have hnorm : 0 < ‖v‖ := norm_pos_iff.mpr hv₀
    have ht : 0 < t := by dsimp [t]; positivity
    have hball : F u - t • v ∈ Metric.ball (F u) ε := by
      rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
        abs_of_pos ht]
      dsimp [t]
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith [mul_pos hε hnorm]
    have hdual := PointedCone.mem_dual.mp (he hball) hvK
    rw [innerₗ_apply_apply, inner_sub_right, real_inner_smul_right,
      real_inner_comm (F u) v] at hdual
    nlinarith [mul_pos ht (real_inner_self_pos.2 hv₀)]
  apply compact_nonempty_setOf_isVariationalInequalitySolution_of_isBounded_radial_nonpos
    hcl hK hF hu
  apply hHb.subset
  rintro z ⟨hz, hp⟩
  have hsign : 0 ≤ inner ℝ (F z) (u - z) := by
    rwa [← neg_sub z u, inner_neg_right, neg_nonneg]
  have h := hP hu hz hsign
  rw [inner_sub_right, sub_nonneg] at h
  exact ⟨hz, h⟩

/-- The dual gap is the extended-real infimum of $\langle F(y), y-x\rangle$ over feasible test
points $y$. -/
noncomputable def variationalInequalityDualGap (K : Set V) (F : V → V) (x : V) : EReal :=
  ⨅ y ∈ K, (inner ℝ (F y) (y - x) : EReal)

/-- For a continuous pseudomonotone field, the solutions are the feasible maximizers of
the dual gap whose objective value is zero. -/
theorem isVariationalInequalitySolution_iff_isMaxOn_dualGap
    (hK : Convex ℝ K) (hF : ContinuousOn F K) (hP : IsPseudoMonotoneOn F K) :
    IsVariationalInequalitySolution F 0 0 K x ↔
      x ∈ K ∧ IsMaxOn (variationalInequalityDualGap K F) K x ∧
        variationalInequalityDualGap K F x = 0 := by
  have hn (y : V) (hy : y ∈ K) : variationalInequalityDualGap K F y ≤ 0 :=
    iInf₂_le_of_le y hy (by simp)
  rw [isVariationalInequalitySolution_iff_minty_of_pseudoMonotone hK hF hP]
  constructor
  · rintro ⟨hx, h⟩
    have hzero : variationalInequalityDualGap K F x = 0 :=
      le_antisymm (hn x hx) (le_iInf₂ fun y hy => by
        rw [← EReal.coe_zero, EReal.coe_le_coe_iff]
        exact h y hy)
    exact ⟨hx, isMaxOn_iff.mpr (fun z hz => hzero ▸ hn z hz), hzero⟩
  · rintro ⟨hx, _, hzero⟩
    refine ⟨hx, fun y hy => ?_⟩
    have hh : variationalInequalityDualGap K F x ≤ (inner ℝ (F y) (y - x) : EReal) :=
      iInf₂_le_of_le y hy le_rfl
    rwa [hzero, ← EReal.coe_zero, EReal.coe_le_coe_iff] at hh
