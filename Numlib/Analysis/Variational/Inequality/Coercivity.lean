/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Topology.UrysohnsLemma
import Numlib.Analysis.Variational.Inequality.Existence

/-!
# Boundary signs and coercivity for variational inequalities

A nonnegative radial component of a continuous field along the boundary of a bounded
open neighborhood gives a solution of the standard variational inequality. A bounded
radial nonpositive sublevel set suffices for compactness of the entire solution set.

## Main results

* `exists_isVariationalInequalitySolution_of_frontier` gives existence from the boundary sign.
* `exists_bounded_open_radial_nonneg_of_isBounded_radial_neg` gives the boundary condition from
  a bounded strict radial sublevel set.
* `compact_nonempty_setOf_isVariationalInequalitySolution_of_isBounded_radial_nonpos`
  gives nonempty compactness from a bounded weak radial sublevel set.

## Proof outline

Interpolate the field with the radial field based at the reference point. Before the
interpolation reaches the given field, the radial term rules out boundary solutions. If the
given field has no solution in the closed neighborhood, the interpolated solutions in that
neighborhood project onto a compact subset of its interior. An Urysohn function selects the
original field on that compact set and the radial field outside the neighborhood. Compact
variational inequality existence applied to this modified field produces a solution.
-/

open Bornology Metric Set

section Boundary

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private theorem eq_of_radial_nonneg {x u v : V} {t : ℝ}
    (ht : 0 ≤ t) (ht' : t < 1) (hv : 0 ≤ inner ℝ v (x - u))
    (h : 0 ≤ inner ℝ (t • v + (1 - t) • (x - u)) (u - x)) : x = u := by
  rw [show u - x = -(x - u) by abel, inner_neg_right, inner_add_left, real_inner_smul_left,
    real_inner_smul_left] at h
  have hsq : (1 - t) * inner ℝ (x - u) (x - u) ≤ 0 := by
    linarith only [h, mul_nonneg ht hv]
  have hinner := nonpos_of_mul_nonpos_right hsq (sub_pos.mpr ht')
  exact sub_eq_zero.mp (real_inner_self_nonpos.mp hinner)

/-- Suppose no solution of the preterminal radial homotopy lies on the frontier of
a bounded open neighborhood of the reference point. Then the standard variational
inequality has a solution in that neighborhood's closure. -/
theorem exists_isVariationalInequalitySolution_of_no_radialHomotopy_frontier
    [FiniteDimensional ℝ V] {K Ω : Set V} {F : V → V} {u : V}
    (hclosed : IsClosed K) (hK : Convex ℝ K) (hF : ContinuousOn F K)
    (hΩ : IsOpen Ω) (hΩb : IsBounded Ω) (hu : u ∈ K) (huΩ : u ∈ Ω)
    (hfront : ∀ x ∈ frontier Ω, ∀ t ∈ Ico (0 : ℝ) 1,
      ¬IsVariationalInequalitySolution (fun y => t • F y + (1 - t) • (y - u)) 0 0 K x) :
    ∃ x ∈ closure Ω, IsVariationalInequalitySolution F 0 0 K x := by
  let _ := FiniteDimensional.completeSpace ℝ V
  obtain ⟨r, hr, hball⟩ := hΩb.closure.subset_ball_lt 0 u
  let D := K ∩ closedBall u r
  have huD : u ∈ D := ⟨hu, mem_closedBall_self hr.le⟩
  have hDc : IsCompact D := (isCompact_closedBall u r).inter_left hclosed
  have hDv : Convex ℝ D := hK.inter (convex_closedBall u r)
  have hDne : D.Nonempty := ⟨u, huD⟩
  have hΩint (x : V) (hx : x ∈ closure Ω) : x ∈ interior (closedBall u r) :=
    ball_subset_interior_closedBall (hball hx)
  let H : V × ℝ → V := fun p => p.2 • F p.1 + (1 - p.2) • (p.1 - u)
  have hFK : MapsTo Prod.fst (K ×ˢ (univ : Set ℝ)) K := fun _ hp => hp.1
  have hFfst := hF.comp continuousOn_fst hFK
  have hH : ContinuousOn H (K ×ˢ (univ : Set ℝ)) :=
    (continuousOn_snd.smul hFfst).add
      ((continuousOn_const.sub continuousOn_snd).smul
        (continuousOn_fst.sub continuousOn_const))
  let Q := (K ∩ closure Ω) ×ˢ Icc (0 : ℝ) 1
  have hQ : IsCompact Q := (hΩb.isCompact_closure.inter_left hclosed).prod isCompact_Icc
  let R : V × ℝ → V := fun p => variationalInequalityNaturalMap D (fun x => H (x, p.2)) p.1
  have hR : ContinuousOn R Q := by
    have hHQ : ContinuousOn H Q := hH.mono fun _ hp => ⟨hp.1.1, mem_univ _⟩
    exact continuousOn_fst.sub
      ((lipschitzWith_bestApprox hDne hDc.isClosed hDv).continuous.comp_continuousOn
        (continuousOn_fst.sub hHQ))
  let P := Prod.fst '' (Q ∩ R ⁻¹' {0})
  have hP : IsCompact P :=
    (hQ.of_isClosed_subset (hR.preimage_isClosed_of_isClosed hQ.isClosed isClosed_singleton)
      inter_subset_left).image continuous_fst
  by_contra! hnone
  have hPΩ : P ⊆ Ω := by
    rintro _ ⟨⟨x, t⟩, ⟨⟨⟨_, hxΩ⟩, ht⟩, hR₀⟩, rfl⟩
    by_contra hx
    have hxFront : x ∈ frontier Ω := ⟨hxΩ, fun h => hx (interior_subset h)⟩
    have hVI : IsVariationalInequalitySolution (fun y => H (y, t)) 0 0 D x :=
      (isVariationalInequalitySolution_iff_naturalMap_eq_zero hDne hDc.isClosed hDv).mpr hR₀
    rcases ht.2.lt_or_eq with ht' | rfl
    · exact hfront x hxFront t ⟨ht.1, ht'⟩
        (hVI.of_inter_of_mem_interior hK (hΩint x hxΩ))
    · have hVI' : IsVariationalInequalitySolution F 0 0 D x := by
        simpa only [H, one_smul, sub_self, zero_smul, add_zero] using hVI
      exact hnone x hxΩ (hVI'.of_inter_of_mem_interior hK (hΩint x hxΩ))
  obtain ⟨φ, hφ₀, hφ₁, hφI⟩ :=
    exists_continuous_zero_one_of_isClosed hΩ.isClosed_compl hP.isClosed
      (disjoint_left.mpr fun _ hx h => hx (hPΩ h))
  let G : V → V := fun x => H (x, φ x)
  have hG : ContinuousOn G D :=
    hH.comp (continuous_id.prodMk φ.continuous).continuousOn
      (fun _ hx => ⟨hx.1, mem_univ _⟩)
  obtain ⟨x, hx⟩ := (compact_nonempty_setOf_isVariationalInequalitySolution hDne hDc hDv hG).1
  have hxVI : IsVariationalInequalitySolution G 0 0 D x := hx
  have hxD := (isVariationalInequalitySolution_zero_zero_iff.mp hxVI).1
  have hxΩ : x ∈ Ω := by
    by_contra h
    have hval : φ x = 0 := hφ₀ h
    have ht := (isVariationalInequalitySolution_zero_zero_iff.mp hxVI).2 u huD
    rw [show u - x = -(x - u) by abel] at ht
    simp only [G, H, hval, zero_smul, sub_zero, one_smul, zero_add, inner_neg_right,
      neg_nonneg] at ht
    exact h ((sub_eq_zero.mp (real_inner_self_nonpos.mp ht)).symm ▸ huΩ)
  have hxP : x ∈ P := by
    refine ⟨(x, φ x), ⟨⟨⟨hxD.1, subset_closure hxΩ⟩, hφI x⟩, ?_⟩, rfl⟩
    exact (isVariationalInequalitySolution_iff_naturalMap_eq_zero hDne hDc.isClosed hDv).mp
      (by
        rw [isVariationalInequalitySolution_zero_zero_iff] at hxVI ⊢
        exact hxVI)
  have hxφ : φ x = 1 := hφ₁ hxP
  have hVI : IsVariationalInequalitySolution F 0 0 D x := by
    rw [isVariationalInequalitySolution_zero_zero_iff] at hxVI ⊢
    simpa only [G, H, hxφ, one_smul, sub_self, zero_smul, add_zero] using hxVI
  exact hnone x (subset_closure hxΩ)
    (hVI.of_inter_of_mem_interior hK (hΩint x (subset_closure hxΩ)))

/-- Let $K$ be a closed convex subset of a finite-dimensional real inner product space,
let $F$ be continuous on $K$, and let $u\in K\cap\Omega$ for a bounded open set $\Omega$.
If $\langle F(x),x-u\rangle\ge 0$ for each $x\in K$ on the frontier of $\Omega$, then
the standard variational inequality for $F$ on $K$ has a solution in $\overline\Omega$. -/
theorem exists_isVariationalInequalitySolution_of_frontier
    [FiniteDimensional ℝ V] {K Ω : Set V} {F : V → V} {u : V}
    (hclosed : IsClosed K) (hK : Convex ℝ K) (hF : ContinuousOn F K)
    (hΩ : IsOpen Ω) (hΩb : IsBounded Ω) (hu : u ∈ K) (huΩ : u ∈ Ω)
    (hRad : ∀ x ∈ K, x ∈ frontier Ω → 0 ≤ inner ℝ (F x) (x - u)) :
    ∃ x ∈ closure Ω, IsVariationalInequalitySolution F 0 0 K x := by
  refine exists_isVariationalInequalitySolution_of_no_radialHomotopy_frontier
    hclosed hK hF hΩ hΩb hu huΩ (fun x hx t ht hVI => ?_)
  have hv := isVariationalInequalitySolution_zero_zero_iff.mp hVI
  have hxEq := eq_of_radial_nonneg ht.1 ht.2 (hRad x hv.1 hx) (hv.2 u hu)
  exact hx.2 (hxEq.symm ▸ hΩ.interior_eq.symm ▸ huΩ)

omit [InnerProductSpace ℝ V] in
/-- If the strictly negative radial sublevel set about $u\in K$ is bounded, a bounded
open neighborhood of $u$ has a frontier where the radial functional is nonnegative
on $K$. -/
theorem exists_bounded_open_radial_nonneg_of_isBounded_radial_neg
    {K : Set V} {f : V → ℝ} {u : V} (hu : u ∈ K)
    (h : IsBounded {x ∈ K | f x < 0}) :
    ∃ Ω : Set V, IsOpen Ω ∧ IsBounded Ω ∧ u ∈ K ∩ Ω ∧
      ∀ x ∈ K, x ∈ frontier Ω → 0 ≤ f x := by
  obtain ⟨r, hr, hBall⟩ := h.subset_ball_lt 0 u
  refine ⟨ball u r, isOpen_ball, isBounded_ball, ⟨hu, mem_ball_self hr⟩, fun x hx hbd => ?_⟩
  by_contra! hf
  have hi : interior (ball u r) = ball u r := isOpen_ball.interior_eq
  exact hbd.2 (hi.symm ▸ hBall ⟨hx, hf⟩)

/-- Let $K$ be closed convex in finite-dimensional real inner product space, let $F$ be
continuous on $K$, and let $u\in K$. If the set of $x\in K$ where
$\langle F(x),x-u\rangle\le 0$ is bounded, the solution set is nonempty and compact. -/
theorem compact_nonempty_setOf_isVariationalInequalitySolution_of_isBounded_radial_nonpos
    [FiniteDimensional ℝ V] {K : Set V} {F : V → V} {u : V} (hclosed : IsClosed K)
    (hK : Convex ℝ K) (hF : ContinuousOn F K) (hu : u ∈ K)
    (hB : IsBounded {x ∈ K | inner ℝ (F x) (x - u) ≤ 0}) :
    {x | IsVariationalInequalitySolution F 0 0 K x}.Nonempty ∧
      IsCompact {x | IsVariationalInequalitySolution F 0 0 K x} := by
  have hneg : IsBounded {x ∈ K | inner ℝ (F x) (x - u) < 0} :=
    hB.subset fun _ hx => ⟨hx.1, hx.2.le⟩
  obtain ⟨Ω, hΩ, hΩb, huΩ, hRad⟩ :=
    exists_bounded_open_radial_nonneg_of_isBounded_radial_neg hu hneg
  obtain ⟨x, -, hx⟩ := exists_isVariationalInequalitySolution_of_frontier
    hclosed hK hF hΩ hΩb hu huΩ.2 hRad
  refine ⟨⟨x, hx⟩, isCompact_of_isClosed_isBounded
    (isClosed_setOf_isVariationalInequalitySolution_zero_zero hclosed hF) (hB.subset ?_)⟩
  intro y hy
  have hy' := isVariationalInequalitySolution_zero_zero_iff.mp hy
  refine ⟨hy'.1, ?_⟩
  have htest := hy'.2 u hu
  rwa [show u - y = -(y - u) by abel, inner_neg_right, neg_nonneg] at htest

end Boundary
