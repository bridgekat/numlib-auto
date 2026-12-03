/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Topology.Degree.LocalHomeomorphism

/-!
# The local index of a map that preserves its parameter
-/

open Bornology ContinuousLinearMap Filter Metric Set
open scoped NNReal Topology

namespace BrouwerDegree

variable {V E P : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- In coordinates (E × P), lift a map by retaining its parameter. -/
def parametricLift (e : V ≃L[ℝ] E × P) (F : E × P → E) (w : V) : V :=
  e.symm (F (e w), (e w).2)

/-- Freezing the first component's parameter argument preserves the local
index of the lift. Along the homotopy, every preimage of the base target has
parameter equal to the base parameter. -/
theorem index_parametricLift_eq_fixed_slice (d : BrouwerDegree V) (e : V ≃L[ℝ] E × P)
    (F : E × P → E) (z₀ : E) (p₀ : P) {U : Set V}
    (hmove : ContinuousOn (parametricLift e F) (closure U))
    (hfix : IsIsolatingNeighborhood (parametricLift e (fun w => F (w.1, p₀)))
      (e.symm (z₀, p₀)) U) :
    d.index (parametricLift e F) (e.symm (z₀, p₀)) =
      d.index (parametricLift e (fun w => F (w.1, p₀))) (e.symm (z₀, p₀)) := by
  let a := e.symm (z₀, p₀)
  let f := parametricLift e F
  let g := parametricLift e (fun w => F (w.1, p₀))
  let p : V →L[ℝ] P := (snd ℝ E P).comp e.toContinuousLinearMap
  let H (q : ℝ × V) := (1 - q.1) • f q.2 + q.1 • g q.2
  have hfa : f a = g a := by simp [f, g, parametricLift, a]
  have hpa : p (f a) = p₀ := by simp [a, p, f, parametricLift]
  have hpf (w : V) : p (f w) = p w := by simp [f, p, parametricLift]
  have hpg (w : V) : p (g w) = p w := by simp [g, p, parametricLift]
  have hHc : ContinuousOn H (Icc 0 1 ×ˢ closure U) := by
    have hOn : MapsTo Prod.snd (Icc (0 : ℝ) 1 ×ˢ closure U) (closure U) :=
      fun _ hw => hw.2
    have h₁ := hmove.comp continuousOn_snd hOn
    have h₂ := hfix.1.2.2.1.comp continuousOn_snd hOn
    exact ((continuousOn_const.sub continuousOn_fst).smul h₁).add (continuousOn_fst.smul h₂)
  have hroot (t : ℝ) {w : V} (hw : w ∈ closure U) (he : H (t, w) = f a) : w = a := by
    have hh := congrArg p he
    change p ((1 - t) • f w + t • g w) = p (f a) at hh
    rw [map_add, map_smul, map_smul, hpf, hpg, ← add_smul, sub_add_cancel, one_smul, hpa] at hh
    have hfg : f w = g w := by
      change (e w).2 = p₀ at hh
      change e.symm (F (e w), (e w).2) = e.symm (F ((e w).1, p₀), (e w).2)
      rw [← hh]
    have hgr : g w = g a := by
      change (1 - t) • f w + t • g w = f a at he
      rwa [hfg, ← add_smul, sub_add_cancel, one_smul, hfa] at he
    by_cases hwu : w ∈ U
    · exact hfix.2.2 w hwu hgr
    · exact (hfix.1.2.2.2 ⟨w, by rw [frontier, hfix.1.1.interior_eq]; exact ⟨hw, hwu⟩, hgr⟩).elim
  have hfront (t : ℝ) (_ : t ∈ Icc (0 : ℝ) 1) (w : V) (hw : w ∈ frontier U) :
      H (t, w) ≠ f a := by
    intro he
    exact hw.2 (hfix.1.1.interior_eq.symm ▸ (hroot t hw.1 he).symm ▸ hfix.2.1)
  have hAdm : Admissible f U (f a) := by
    refine ⟨hfix.1.1, hfix.1.2.1, hmove, ?_⟩
    rintro ⟨w, hw, he⟩
    apply hfront 0 (by simp) w hw
    simpa only [H, sub_zero, one_smul, zero_smul, add_zero] using he
  have hIso : IsIsolatingNeighborhood f a U := by
    refine ⟨hAdm, hfix.2.1, fun w hw he => hroot 0 (subset_closure hw) ?_⟩
    simpa only [H, sub_zero, one_smul, zero_smul, add_zero] using he
  have he := d.homotopy_invariance hfix.1.1 hfix.1.2.1 hHc
    (continuousOn_const (c := f a)) hfront 0 (by simp) 1 (by simp)
  rw [d.index_eq_value hIso, d.index_eq_value hfix]
  simpa only [H, sub_zero, sub_self, zero_smul, one_smul, add_zero, zero_add, hfa] using he

variable {κ : Type*} [Fintype κ]
local notation "X" => EuclideanSpace ℝ κ

/-- A bi-Lipschitz fixed-slice lift gives the moving lift a unit local
index. Continuity of the moving lift suffices for the index transfer. -/
theorem index_parametricLift_eq_one_or_neg_one_of_bilipschitz_fixed_slice
    (d : BrouwerDegree X) (e : X ≃L[ℝ] E × P) (F : E × P → E) (z₀ : E) (p₀ : P)
    {U : Set X} (hU : IsOpen U) (ha : e.symm (z₀, p₀) ∈ U)
    (hmove : ContinuousOn (parametricLift e F) U) {K L : ℝ≥0}
    (hLip : LipschitzOnWith K (parametricLift e (fun w => F (w.1, p₀))) U)
    (hInv : AntilipschitzWith L
      (fun w : U => parametricLift e (fun w => F (w.1, p₀)) w)) :
    d.index (parametricLift e F) (e.symm (z₀, p₀)) = 1 ∨
      d.index (parametricLift e F) (e.symm (z₀, p₀)) = -1 := by
  let a := e.symm (z₀, p₀)
  let g := parametricLift e (fun w => F (w.1, p₀))
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU a ha
  let B := ball a (r / 2)
  have hBU : closure B ⊆ U := closure_ball_subset_closedBall.trans
    ((closedBall_subset_ball (half_lt_self hr)).trans hball)
  have hi : InjOn g U := fun v hv w hw he =>
    congrArg Subtype.val (hInv.injective (show g (⟨v, hv⟩ : U) = g (⟨w, hw⟩ : U) from he))
  have hIso : IsIsolatingNeighborhood g a B := by
    refine ⟨⟨isOpen_ball, isBounded_ball, hLip.continuousOn.mono hBU, ?_⟩,
      mem_ball_self (half_pos hr), fun x hx he => hi (hBU (subset_closure hx)) ha he⟩
    rintro ⟨w, hw, he⟩
    have hw' := hi (hBU hw.1) ha he
    have hwB : w ∈ B := hw'.symm ▸ mem_ball_self (half_pos hr)
    have hoB : IsOpen B := isOpen_ball
    exact hw.2 (hoB.interior_eq.symm ▸ hwB)
  rw [index_parametricLift_eq_fixed_slice d e F z₀ p₀ (hmove.mono hBU) hIso]
  exact d.index_eq_one_or_neg_one_of_bilipschitz hU ha hLip hInv

/-- A bi-Lipschitz estimate on the fixed first component suffices for
the moving lift to have unit local index. -/
theorem index_parametricLift_eq_one_or_neg_one_of_bilipschitz_slice
    (d : BrouwerDegree X) (e : X ≃L[ℝ] E × P) (F : E × P → E) (z₀ : E) (p₀ : P)
    {U : Set X} (hU : IsOpen U) (ha : e.symm (z₀, p₀) ∈ U)
    (hmove : ContinuousOn (parametricLift e F) U)
    {S : Set E} (hS : IsOpen S) (hz : z₀ ∈ S) {K L : ℝ≥0}
    (hLip : LipschitzOnWith K (fun y : E => F (y, p₀)) S)
    (hInv : AntilipschitzWith L (fun y : S => F (y, p₀))) :
    d.index (parametricLift e F) (e.symm (z₀, p₀)) = 1 ∨
      d.index (parametricLift e F) (e.symm (z₀, p₀)) = -1 := by
  let W := U ∩ e ⁻¹' (S ×ˢ (univ : Set P))
  let F₀ (y : E) := F (y, p₀)
  let G (w : E × P) := (F₀ w.1, w.2)
  let A := max K 1
  let B := max L 1
  have hW : IsOpen W := hU.inter ((hS.prod isOpen_univ).preimage e.continuous)
  have haW : e.symm (z₀, p₀) ∈ W := ⟨ha, by simpa only [mem_preimage, e.apply_symm_apply]
    using (show (z₀, p₀) ∈ S ×ˢ (univ : Set P) from ⟨hz, mem_univ _⟩)⟩
  have hG₁ (u v : E × P) (hu : u.1 ∈ S) (hv : v.1 ∈ S) :
      dist (G u) (G v) ≤ (A : ℝ) * dist u v := by
    rw [Prod.dist_eq, max_le_iff]
    have hKA : (K : ℝ) ≤ A := by exact_mod_cast le_max_left K (1 : ℝ≥0)
    have hA₁ : (1 : ℝ) ≤ A := by exact_mod_cast le_max_right K (1 : ℝ≥0)
    have hn : 0 ≤ max (dist u.1 v.1) (dist u.2 v.2) := dist_nonneg.trans (le_max_right _ _)
    exact ⟨(hLip.dist_le_mul _ hu _ hv).trans
      (mul_le_mul_of_nonneg hKA (le_max_left _ _) K.coe_nonneg dist_nonneg),
      (le_max_right _ _).trans (le_mul_of_one_le_left hn hA₁)⟩
  have hG₂ (u v : E × P) (hu : u.1 ∈ S) (hv : v.1 ∈ S) :
      dist u v ≤ (B : ℝ) * dist (G u) (G v) := by
    rw [Prod.dist_eq, max_le_iff]
    have hLB : (L : ℝ) ≤ B := by exact_mod_cast le_max_left L (1 : ℝ≥0)
    have hB₁ : (1 : ℝ) ≤ B := by exact_mod_cast le_max_right L (1 : ℝ≥0)
    have hn : 0 ≤ max (dist (G u).1 (G v).1) (dist (G u).2 (G v).2) :=
      dist_nonneg.trans (le_max_right _ _)
    have h := hInv.le_mul_dist (⟨u.1, hu⟩ : S) (⟨v.1, hv⟩ : S)
    exact ⟨h.trans (mul_le_mul_of_nonneg hLB (le_max_left _ _) L.coe_nonneg dist_nonneg),
      (le_max_right _ _).trans (le_mul_of_one_le_left hn hB₁)⟩
  let C := ‖e.toContinuousLinearMap‖₊
  let D := ‖e.symm.toContinuousLinearMap‖₊
  have h₁ : LipschitzOnWith (D * A * C) (parametricLift e (fun w => F (w.1, p₀))) W := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    change dist (e.symm (G (e x))) (e.symm (G (e y))) ≤ _
    have h := (e.symm.lipschitzWith.dist_le_mul (G (e x)) (G (e y))).trans
      (mul_le_mul_of_nonneg_left (hG₁ (e x) (e y) hx.2.1 hy.2.1) D.coe_nonneg)
    calc
      _ ≤ (D : ℝ) * ((A : ℝ) * dist (e x) (e y)) := h
      _ ≤ (D : ℝ) * ((A : ℝ) * ((C : ℝ) * dist x y)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (e.lipschitzWith.dist_le_mul x y) A.coe_nonneg) D.coe_nonneg
      _ = _ := by push_cast; ring
  have h₂ : AntilipschitzWith (D * B * C)
      (fun w : W => parametricLift e (fun w => F (w.1, p₀)) w) := by
    apply AntilipschitzWith.of_le_mul_dist
    intro x y
    change dist (x : X) y ≤ ((D * B * C : ℝ≥0) : ℝ) *
      dist (e.symm (G (e x))) (e.symm (G (e y)))
    have h := e.symm.lipschitzWith.dist_le_mul (e x) (e y)
    rw [e.symm_apply_apply, e.symm_apply_apply] at h
    have h' := e.lipschitzWith.dist_le_mul (e.symm (G (e x))) (e.symm (G (e y)))
    rw [e.apply_symm_apply, e.apply_symm_apply] at h'
    calc
      _ ≤ (D : ℝ) * dist (e x) (e y) := h
      _ ≤ (D : ℝ) * ((B : ℝ) * dist (G (e x)) (G (e y))) :=
        mul_le_mul_of_nonneg_left (hG₂ (e x) (e y) x.2.2.1 y.2.2.1) D.coe_nonneg
      _ ≤ (D : ℝ) * ((B : ℝ) * ((C : ℝ) * dist (e.symm (G (e x))) (e.symm (G (e y))))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h' B.coe_nonneg) D.coe_nonneg
      _ = _ := by push_cast; ring
  exact index_parametricLift_eq_one_or_neg_one_of_bilipschitz_fixed_slice
    d e F z₀ p₀ hW haW (hmove.mono inter_subset_left) h₁ h₂

end BrouwerDegree
