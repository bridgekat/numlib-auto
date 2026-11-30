/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Sobolev.Domain.Chart

/-!
# Regular openness of Lipschitz graph domains
-/

open EuclideanSpace Metric Set TopologicalSpace

/-- A Lipschitz graph domain equals the interior of its closure. At each
boundary point the strict subgraph contains points arbitrarily close to the
boundary and is locally disjoint from the closure of the domain. -/
theorem IsLipschitzDomain.interior_closure_eq {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))} (hΩ : IsLipschitzDomain Ω) :
    interior (closure Ω) = Ω := by
  refine Subset.antisymm ?_ (interior_maximal subset_closure hΩ.isOpen)
  intro x hx
  by_contra hxΩ
  have hxF : x ∈ frontier Ω := ⟨interior_subset hx, fun h => hxΩ (interior_subset h)⟩
  obtain ⟨r, hr, T, g, ⟨K, hK⟩, hgraph⟩ := hΩ.isBoundaryOfClass x hxF
  have ht := IsBoundaryGraphAt.last_eq_of_mem_frontier hK.continuous hΩ.isOpen hxF hr hgraph
  obtain ⟨s, hs, hsx⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
  let a := min r s / 2
  have ha : 0 < a := half_pos (lt_min hr hs)
  have har : a < r := (half_lt_self (lt_min hr hs)).trans_le (min_le_left r s)
  have has : a < s := (half_lt_self (lt_min hr hs)).trans_le (min_le_right r s)
  let y := T.symm (snocLast (init (T x)) (T x (Fin.last d) - a))
  have hyT : T y = snocLast (init (T x)) (T x (Fin.last d) - a) :=
    T.apply_symm_apply _
  have hyd : dist y x = a := by
    rw [← T.dist_map, hyT, dist_eq_norm]
    have hcoord : T x = snocLast (init (T x)) (T x (Fin.last d)) :=
      (snocLast_init_last (T x)).symm
    conv_lhs => enter [1, 2]; rw [hcoord]
    rw [norm_snocLast_sub_snocLast, sub_sub_cancel_left, abs_neg, abs_of_pos ha]
  let W := ball x r ∩ {z | T z (Fin.last d) < g (init (T z))}
  have hW : IsOpen W := isOpen_ball.inter
    (isOpen_lt ((EuclideanSpace.proj (Fin.last d)).continuous.comp T.continuous)
      (hK.continuous.comp (continuous_init.comp T.continuous)))
  have hyW : y ∈ W := by
    refine ⟨mem_ball.mpr (hyd ▸ har), ?_⟩
    change T y (Fin.last d) < g (init (T y))
    rw [hyT, snocLast_apply_last, init_snocLast, ← ht]
    exact sub_lt_self _ ha
  have hΩW : Ω ⊆ Wᶜ := by
    intro z hz hzw
    have hz' : z ∈ Ω ∩ ball x r := ⟨hz, hzw.1⟩
    rw [hgraph] at hz'
    exact hz'.2.not_gt hzw.2
  exact (closure_minimal hΩW hW.isClosed_compl (interior_subset
    (hsx (mem_ball.mpr (hyd ▸ has))))) hyW
