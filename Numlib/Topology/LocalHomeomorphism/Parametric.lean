/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Topology.LocalHomeomorphism

/-!
# Inverse Lipschitz bounds for maps with parameters
-/

open Metric Set
open scoped NNReal

/-- A joint Lipschitz estimate and a uniform inverse Lipschitz estimate in the
state variable give a bi-Lipschitz chart after adjoining the parameter. -/
theorem isLocallyLipschitzHomeomorphAtOn_prod_of_uniform_slice_inverse_bound
    {X Y : Type*} [MetricSpace X] [MetricSpace Y] {f : X × Y → X} {a : X} {b : Y}
    {U : Set (X × Y)} {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hU : ball a r ×ˢ ball b s ⊆ U) {K L : ℝ≥0}
    (hLip : LipschitzOnWith K (fun q => (f q, q.2)) (ball a r ×ˢ ball b s))
    (hInv : ∀ p ∈ ball b s, ∀ x ∈ ball a r, ∀ y ∈ ball a r,
      dist x y ≤ (L : ℝ) * dist (f (x, p)) (f (y, p))) :
    IsLocallyLipschitzHomeomorphAtOn U (fun q => (f q, q.2)) (a, b) := by
  let V := ball a r ×ˢ ball b s
  let G (q : X × Y) := (f q, q.2)
  let C : ℝ≥0 := max 1 (L * (1 + K))
  refine ⟨V, hU, isOpen_ball.prod isOpen_ball, ⟨mem_ball_self hr, mem_ball_self hs⟩,
    K, C, hLip, AntilipschitzWith.of_le_mul_dist ?_⟩
  rintro ⟨⟨x, p⟩, hp⟩ ⟨⟨y, q⟩, hq⟩
  change dist ((x, p) : X × Y) (y, q) ≤ (C : ℝ) * dist (G (x, p)) (G (y, q))
  have hpq : dist p q ≤ dist (G (x, p)) (G (y, q)) := by
    rw [Prod.dist_eq]
    exact le_max_right _ _
  have hxy : dist (f (x, p)) (f (y, q)) ≤ dist (G (x, p)) (G (y, q)) := by
    rw [Prod.dist_eq]
    exact le_max_left _ _
  have hp' : (y, p) ∈ V := ⟨hq.1, hp.2⟩
  have hparameter : dist (f (y, p)) (f (y, q)) ≤ (K : ℝ) * dist p q := by
    have hd : dist (f (y, p)) (f (y, q)) ≤ dist (G (y, p)) (G (y, q)) := by
      rw [Prod.dist_eq]
      exact le_max_left _ _
    apply hd.trans
    simpa only [Prod.dist_eq, dist_self, max_eq_right dist_nonneg] using
      hLip.dist_le_mul (y, p) hp' (y, q) hq
  have hstate : dist x y ≤ (L : ℝ) * ((1 + K : ℝ) * dist (G (x, p)) (G (y, q))) := by
    apply (hInv p hp.2 x hp.1 y hq.1).trans
    apply mul_le_mul_of_nonneg_left _ L.coe_nonneg
    calc
      _ ≤ dist (f (x, p)) (f (y, q)) + dist (f (y, p)) (f (y, q)) := dist_triangle_right _ _ _
      _ ≤ dist (G (x, p)) (G (y, q)) + (K : ℝ) * dist (G (x, p)) (G (y, q)) :=
        add_le_add hxy (hparameter.trans (mul_le_mul_of_nonneg_left hpq K.coe_nonneg))
      _ = _ := by ring
  rw [Prod.dist_eq, max_le_iff]
  constructor
  · refine hstate.trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (show ((L * (1 + K) : ℝ≥0) : ℝ) ≤ (C : ℝ) from
      NNReal.coe_le_coe.mpr (le_max_right _ _)) dist_nonneg
  · have hC : (1 : ℝ) ≤ (C : ℝ) := by exact_mod_cast (show 1 ≤ C from le_max_left _ _)
    exact hpq.trans (le_mul_of_one_le_left dist_nonneg hC)
