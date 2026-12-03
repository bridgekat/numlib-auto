/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Convex.Polyhedral.ErrorBound
import Numlib.Analysis.Convex.Polyhedral.Piecewise

/-!
# Upper Lipschitz estimates for polyhedral multifunctions
-/

open Bornology Filter InnerProductSpace Metric Set
open scoped Topology BigOperators

namespace ConvexAnalysis

/-- A multifunction is polyhedral when its graph is a finite union of polyhedra. -/
def IsPolyhedralMultifunction
    {E V : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup V] [Module ℝ V]
    (Φ : E → Set V) : Prop :=
  PiecewisePolyhedral {p : E × V | p.2 ∈ Φ p.1}

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private theorem exists_eventually_fiber_bound {P : Set (E × V)} (hP : Polyhedral P) (q : E) :
    ∃ C > (0 : ℝ), ∀ᶠ q' in 𝓝 q, ∀ x : V, (q', x) ∈ P →
      ∃ y : V, (q, y) ∈ P ∧ dist x y ≤ C * dist q' q := by
  classical
  let S := {y : V | (q, y) ∈ P}
  by_cases hne : S.Nonempty
  · obtain ⟨u, hu⟩ := hP
    let A (i : u) := (i.1.1.comp (LinearMap.inl ℝ E V)).toContinuousLinearMap
    let B (i : u) := (i.1.1.comp (LinearMap.inr ℝ E V)).toContinuousLinearMap
    let a (i : u) := (toDual ℝ V).symm (B i)
    let b (p : E) (i : u) := i.1.2 - A i p
    let L := 1 + ∑ i : u, ‖A i‖
    have hL : 0 < L := add_pos_of_pos_of_nonneg zero_lt_one
      (Finset.sum_nonneg fun i _ => norm_nonneg (A i))
    have hAL (i : u) : ‖A i‖ ≤ L := by
      have hs : ‖A i‖ ≤ ∑ j : u, ‖A j‖ :=
        Finset.single_le_sum (fun j _ => norm_nonneg (A j)) (Finset.mem_univ i)
      dsimp only [L]
      linarith only [hs]
    have hA (i : u) (p : E) (x : V) : i.1.1 (p, x) = A i p + inner ℝ x (a i) := by
      have hB : inner ℝ (a i) x = B i x := by
        change inner ℝ ((toDual ℝ V).symm (B i)) x = B i x
        rw [← toDual_apply_apply, LinearIsometryEquiv.apply_symm_apply]
      rw [real_inner_comm (a i) x, hB]
      change i.1.1 (p, x) = i.1.1 (p, 0) + i.1.1 (0, x)
      rw [← map_add]
      simp
    have hp (p : E) (x : V) : (p, x) ∈ P ↔ ∀ i : u, inner ℝ x (a i) ≤ b p i := by
      rw [hu]
      constructor
      · intro hx i
        have hh := hx i.1 i.2
        rw [hA i p x] at hh
        exact le_sub_iff_add_le.mpr (by linarith only [hh])
      · intro hx v hv
        have hh := hx ⟨v, hv⟩
        change (⟨v, hv⟩ : u).1.1 (p, x) ≤ _
        rw [hA]
        dsimp only [b] at hh
        linarith only [hh]
    have heq : S = {y : V | ∀ i : u, inner ℝ y (a i) ≤ b q i} :=
      Set.ext fun y => hp q y
    obtain ⟨C, hC, hbound⟩ := exists_pos_infDist_halfspaces_le a
    refine ⟨2 * (C * L), by positivity, Eventually.of_forall fun q' x hx => ?_⟩
    by_cases hqq : q' = q
    · subst q'
      exact ⟨x, hx, by simp⟩
    have hR (i : u) : inner ℝ x (a i) - b q i ≤ L * dist q' q := by
      have hineq := (hp q' x).mp hx i
      have he : b q' i - b q i = A i (q - q') := by
        simp only [b, map_sub]
        ring
      calc
        inner ℝ x (a i) - b q i ≤ b q' i - b q i := sub_le_sub_right hineq _
        _ = A i (q - q') := he
        _ ≤ ‖A i (q - q')‖ := le_abs_self _
        _ ≤ ‖A i‖ * ‖q - q'‖ := (A i).le_opNorm _
        _ ≤ L * dist q' q := by
          rw [dist_comm q' q, dist_eq_norm]
          exact mul_le_mul_of_nonneg_right (hAL i) (norm_nonneg _)
    have hd : infDist x S ≤ C * (L * dist q' q) := by
      rw [heq]
      exact hbound (b q) (heq ▸ hne) x (L * dist q' q)
        (mul_nonneg hL.le dist_nonneg) hR
    have hlt : infDist x S < 2 * (C * L) * dist q' q := by
      have hp := mul_pos (mul_pos hC hL) (dist_pos.mpr hqq)
      rw [mul_assoc]
      exact hd.trans_lt (by nlinarith only [hp])
    obtain ⟨y, hy, hy'⟩ := (infDist_lt_iff hne).mp hlt
    exact ⟨y, hy, hy'.le⟩
  · have hclosed : IsClosed ((LinearMap.fst ℝ E V) '' P) :=
      (hP.image (LinearMap.fst ℝ E V)).isClosed
    have hq : q ∉ (LinearMap.fst ℝ E V) '' P := by
      rintro ⟨⟨p, x⟩, hp, he⟩
      refine hne ⟨x, ?_⟩
      change (q, x) ∈ P
      rwa [← (show p = q from he)]
    have hev : ∀ᶠ p in 𝓝 q, p ∉ (LinearMap.fst ℝ E V) '' P :=
      hclosed.isOpen_compl.mem_nhds hq
    refine ⟨1, zero_lt_one, hev.mono fun p hp x hx => ?_⟩
    exact (hp ⟨(p, x), hx, rfl⟩).elim

/-- A polyhedral multifunction has a linear upper bound near each parameter.
Each value at a nearby parameter has a close counterpart in the reference fiber. -/
theorem IsPolyhedralMultifunction.exists_local_upper_bound
    {Φ : E → Set V} (hΦ : IsPolyhedralMultifunction Φ) (q : E) :
    ∃ C > (0 : ℝ), ∃ ε > (0 : ℝ), ∀ q', dist q' q < ε → ∀ x ∈ Φ q',
      ∃ y ∈ Φ q, dist x y ≤ C * dist q' q := by
  obtain ⟨n, P, hP, hgraph⟩ := hΦ
  choose D hD hlocal using fun i => exists_eventually_fiber_bound (hP i) q
  have hall := eventually_all.mpr hlocal
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff_ball.mp hall
  let C := 1 + ∑ i, D i
  have hC : 0 < C := by
    dsimp only [C]
    exact add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun i _ => (hD i).le)
  refine ⟨C, hC, ε, hε, fun q' hq' x hx => ?_⟩
  have hxg : (q', x) ∈ ⋃ i, P i := hgraph ▸ hx
  obtain ⟨i, hi⟩ := mem_iUnion.mp hxg
  obtain ⟨y, hy, hbound⟩ := hb q' (mem_ball.mpr hq') i x hi
  have hyF : y ∈ Φ q := by
    change (q, y) ∈ {p : E × V | p.2 ∈ Φ p.1}
    rw [hgraph]
    exact mem_iUnion.mpr ⟨i, hy⟩
  have hiC : D i ≤ C := by
    have hh : D i ≤ ∑ j, D j :=
      Finset.single_le_sum (fun j _ => (hD j).le) (Finset.mem_univ i)
    dsimp only [C]
    linarith only [hh]
  exact ⟨y, hyF, hbound.trans (mul_le_mul_of_nonneg_right hiC dist_nonneg)⟩

end ConvexAnalysis
