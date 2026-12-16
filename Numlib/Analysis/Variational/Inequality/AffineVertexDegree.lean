/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Convex.Polyhedral.Tangent
import Numlib.Analysis.Variational.Inequality.AffineDomainDegree
import Numlib.Analysis.Variational.Inequality.AffineInterior
import Numlib.Analysis.Variational.Inequality.AffineSharp

/-!
# Natural-map degree at an extreme point

At an extreme point of a polyhedron the tangent cone is closed and salient.
An interior vector of its dual furnishes a shift for which a copositive
affine problem has the extreme point as its unique solution. Near that point
the natural map is the identity minus the point.
-/

open Set ConvexAnalysis Filter Metric Bornology
open scoped Topology

namespace AffineVI

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {K : Set V} {A : V →ₗ[ℝ] V}

private theorem coneHull_displacements_eq_tangent (hK : Polyhedral K) {c : V} (hc : c ∈ K) :
    let C := (PointedCone.hull ℝ ((fun y => y - c) '' K) : Set V)
    C = posTangentConeAt K c ∧ IsClosed C := by
  let C : PointedCone ℝ V := PointedCone.hull ℝ ((fun y => y - c) '' K)
  obtain ⟨m, a, b, hrep⟩ := hK.exists_inner_halfspaces
  have hc' : ∀ i, inner ℝ c (a i) ≤ b i := by simpa only [hrep, mem_ofPred_eq] using hc
  have ht : posTangentConeAt K c = (activeHalfspaceCone a b c : Set V) := by
    rw [hrep, posTangentConeAt_halfspaces hc']
  have hCT : (C : Set V) ⊆ posTangentConeAt K c := by
    rw [ht]
    change C ≤ activeHalfspaceCone a b c
    apply Submodule.span_le.mpr
    rintro _ ⟨y, hy, rfl⟩ i hi
    have hy' : ∀ i, inner ℝ y (a i) ≤ b i := by simpa only [hrep, mem_ofPred_eq] using hy
    change inner ℝ (y - c) (a i) ≤ 0
    rw [inner_sub_left, hi, sub_nonpos]
    exact hy' i
  have hTC : posTangentConeAt K c ⊆ (C : Set V) := by
    intro v hv
    have he := (hK.mem_posTangentConeAt_iff_eventually_ray hc).mp hv
    obtain ⟨t, htK, ht⟩ := (he.and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
    have ht₀ : 0 < t := ht
    have htv : t • v ∈ C := by
      apply PointedCone.subset_hull
      exact ⟨c + t • v, htK, add_sub_cancel_left c (t • v)⟩
    have := C.smul_mem (inv_pos.mpr ht₀).le htv
    change v ∈ C
    simpa only [inv_smul_smul₀ ht₀.ne'] using this
  have he := subset_antisymm hCT hTC
  exact ⟨he, by rw [he, ht]; exact isClosed_activeHalfspaceCone a b c⟩

private theorem displacementCone_salient (hK : Polyhedral K) {c : V}
    (hc : c ∈ K.extremePoints ℝ) :
    (PointedCone.hull ℝ ((fun y => y - c) '' K) : ConvexCone ℝ V).Salient := by
  obtain ⟨he, -⟩ := coneHull_displacements_eq_tangent hK hc.1
  intro v hv hvn hnv
  change v ∈ (PointedCone.hull ℝ ((fun y => y - c) '' K) : Set V) at hv
  change -v ∈ (PointedCone.hull ℝ ((fun y => y - c) '' K) : Set V) at hnv
  rw [he] at hv hnv
  have hp := (hK.mem_posTangentConeAt_iff_eventually_ray hc.1).mp hv
  have hm := (hK.mem_posTangentConeAt_iff_eventually_ray hc.1).mp hnv
  obtain ⟨t, ⟨htp, htm⟩, ht⟩ := ((hp.and hm).and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  have ht₀ : 0 < t := ht
  have hcseg : c ∈ openSegment ℝ (c + t • v) (c + t • (-v)) :=
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by module⟩
  have hx := (mem_extremePoints_iff_left.mp hc).2 _ htp _ htm hcseg
  have htv : t • v = 0 := add_left_cancel (hx.trans (add_zero c).symm)
  exact hvn ((smul_eq_zero.mp htv).resolve_left ht₀.ne')

/-- Copositivity on the displacement cone at a polyhedral extreme point gives
a solid kernel dual and a shift with nonzero natural-map degree. -/
theorem exists_nonzero_natural_degree_of_extremePoint (degree : BrouwerDegree V)
    (hK : Polyhedral K) {c : V} (hc : c ∈ K.extremePoints ℝ)
    (hA : A.IsCopositiveOn (PointedCone.hull ℝ ((fun y => y - c) '' K) : Set V)) :
    (interior (PointedCone.dual (innerₗ V) (kernel K A) : Set V)).Nonempty ∧
      HasNonzeroNaturalDegree degree K A := by
  have := FiniteDimensional.completeSpace ℝ V
  have hne : K.Nonempty := ⟨c, hc.1⟩
  have hI := kernelDual_interior_nonempty_conditions hK.convex hK.isClosed A
  refine ⟨hI.2.2.2 (hI.2.2.1 (hI.2.1.mp (hI.1 ⟨c, hc⟩))), ?_⟩
  let C : PointedCone ℝ V := PointedCone.hull ℝ ((fun y => y - c) '' K)
  let D := (PointedCone.dual (innerₗ V) (C : Set V) : Set V)
  have hC : IsClosed (C : Set V) := (coneHull_displacements_eq_tangent hK hc.1).2
  obtain ⟨d, hd⟩ := (PointedCone.salient_iff_interior_nonempty_innerDual C hC).mp
    (displacementCone_salient hK hc)
  let q := d - A c
  let S := {x : V | IsVariationalInequalitySolution (fun y => q + A y) 0 0 K x}
  let F := variationalInequalityNaturalMap K (fun y => q + A y)
  have hsub (y : V) (hy : y ∈ K) : y - c ∈ C := PointedCone.subset_hull ⟨y, hy, rfl⟩
  have hd₀ (y : V) (hy : y ∈ K) : 0 ≤ inner ℝ d (y - c) := by
    rw [real_inner_comm]
    exact PointedCone.mem_dual.mp (interior_subset hd) (hsub y hy)
  have hcSol : c ∈ S := by
    apply isVariationalInequalitySolution_zero_zero_iff.mpr
    refine ⟨hc.1, ?_⟩
    simpa only [q, sub_add_cancel] using hd₀
  have hS : S = {c} := by
    apply subset_antisymm _ (singleton_subset_iff.mpr hcSol)
    intro x hx
    rw [mem_singleton_iff]
    by_contra hxc
    change IsVariationalInequalitySolution (fun y => q + A y) 0 0 K x at hx
    obtain ⟨hxK, hxVI⟩ := isVariationalInequalitySolution_zero_zero_iff.mp hx
    have ht := hxVI c hc.1
    have hEq : q + A x = d + A (x - c) := by rw [map_sub]; dsimp only [q]; abel
    have hneg : inner ℝ (q + A x) (x - c) ≤ 0 := by
      rwa [← neg_sub x c, inner_neg_right, neg_nonneg] at ht
    rw [hEq, inner_add_left] at hneg
    have hpos := inner_pos_of_mem_interior_dual hd (hsub x hxK) (sub_ne_zero.mpr hxc)
    have hcop := hA (x - c) (hsub x hxK)
    linarith only [hneg, hpos, hcop]
  have hArg : Tendsto (fun x => c - (x - (q + A x))) (𝓝 c) (𝓝 d) := by
    have hAcont := A.continuous_of_finiteDimensional
    have hcont : Continuous (fun x => c - (x - (q + A x))) := by fun_prop
    have hval : c - (c - (q + A c)) = d := by
      rw [sub_sub_cancel]
      exact sub_add_cancel d (A c)
    simpa only [hval] using hcont.tendsto c
  have hEvent : ∀ᶠ x in 𝓝 c, c - (x - (q + A x)) ∈ D :=
    hArg.eventually (mem_interior_iff_mem_nhds.mp hd)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hEvent
  let U := ball c (r / 2)
  have hU : c ∈ U := mem_ball_self (half_pos hr)
  have hUcl : closure U ⊆ ball c r :=
    (closure_minimal ball_subset_closedBall isClosed_closedBall).trans
      (closedBall_subset_ball (half_lt_self hr))
  have hSame : EqOn F (fun x => x - c) (closure U) := by
    intro x hx
    change x - bestApprox K (x - (q + A x)) = x - c
    have hp := hball (hUcl hx)
    have hProj : bestApprox K (x - (q + A x)) = c := by
      refine (bestApprox_eq_iff hne hK.isClosed hK.convex).mpr ⟨hc.1, fun y hy => ?_⟩
      have hh := PointedCone.mem_dual.mp hp (hsub y hy)
      rw [← neg_sub c (x - (q + A x)), inner_neg_left, neg_nonpos, real_inner_comm]
      exact hh
    rw [hProj]
  have hAd : BrouwerDegree.Admissible id U c := by
    refine ⟨isOpen_ball, isBounded_ball, continuousOn_id, ?_⟩
    rintro ⟨x, hx, rfl⟩
    exact disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr isOpen_ball) hx hU
  have hShift : BrouwerDegree.Admissible (fun x : V => x - c) U 0 := by
    refine ⟨isOpen_ball, isBounded_ball, (continuous_id.sub continuous_const).continuousOn, ?_⟩
    rintro ⟨x, hx, hx₀⟩
    rw [sub_eq_zero] at hx₀
    exact disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr isOpen_ball) hx (hx₀.symm ▸ hU)
  have hAdF : BrouwerDegree.Admissible F U 0 := by
    refine ⟨isOpen_ball, isBounded_ball, hShift.2.2.1.congr hSame, ?_⟩
    rintro ⟨x, hx, hx₀⟩
    exact hShift.2.2.2 ⟨x, hx, (hSame (frontier_subset_closure hx)).symm.trans hx₀⟩
  refine ⟨q, ⟨c, hcSol⟩, ?_, U, ?_, hAdF, ?_⟩
  · change IsBounded S
    rw [hS]
    exact isBounded_singleton
  · change S ⊆ U
    simpa only [hS, singleton_subset_iff] using hU
  · change degree.value F U 0 ≠ 0
    have hShiftDeg := degree.value_sub_target hAd
    change degree.value id U c = degree.value (fun x : V => x - c) U 0 at hShiftDeg
    rw [degree.congr hAdF hShift hSame, ← hShiftDeg,
      degree.normalization isOpen_ball isBounded_ball hU]
    exact one_ne_zero

end AffineVI
