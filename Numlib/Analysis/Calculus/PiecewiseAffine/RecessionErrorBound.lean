/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Calculus.PiecewiseAffine.Polyhedral
import Numlib.Analysis.Convex.Polyhedral.Excess
import Numlib.Analysis.Convex.Polyhedral.FiberErrorBound

/-!
# Piecewise affine error bounds via constant-value rays

In each cell, decompose an input into a bounded base point and a recession
direction. Hoffman corrects the direction to the kernel of that cell's
linear part. Its ray is constant and the hypothesis realizes its direction
from a uniformly bounded base point in the zero fiber.
-/

open AffineSpace Bornology ConvexAnalysis Metric Set
open scoped Pointwise

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  {f : E → H}

/-- If every direction of a constant-value ray is an asymptotic direction of the
zero fiber, the distance to the zero fiber is bounded affinely by the residual norm. -/
theorem IsPiecewiseAffine.exists_pos_infDist_le_mul_add_of_constant_rays
    (hf : IsPiecewiseAffine f)
    (hzero : ∀ b d : E, (∀ t : ℝ, 0 ≤ t → f (b + t • d) = f b) →
      d ∈ asymptoticCone ℝ (f ⁻¹' {0})) :
    ∃ L > (0 : ℝ), ∃ D ≥ (0 : ℝ), ∀ x, infDist x (f ⁻¹' {0}) ≤ L * ‖f x‖ + D := by
  let S := f ⁻¹' ({0} : Set H)
  have hS := hf.piecewisePolyhedral_preimage_singleton 0
  obtain ⟨R, hR, -, hRays⟩ := hS.exists_bounded_base_asymptoticCone
  obtain ⟨P, T, hP, hpieces⟩ := (isPiecewiseAffine_iff_exists_polyhedralSubdivision hf.1).mp hf
  have hcell (C : P) : ∃ L > (0 : ℝ), ∃ D ≥ (0 : ℝ), ∀ x ∈ C.1,
      infDist x S ≤ L * ‖f x‖ + D := by
    obtain ⟨g, _, hg⟩ := hpieces C.1 C.2
    obtain ⟨hC, hCi⟩ := hP.2.1 C.1 C.2
    have hne := hCi.mono interior_subset
    obtain ⟨B, hB, hBne, hBe⟩ := hC.exists_isCompact_add_recessionCone hne
    obtain ⟨Rb, hRb⟩ := isBounded_iff_forall_norm_le.mp hB.isBounded
    obtain ⟨Rf, hRf⟩ := isBounded_iff_forall_norm_le.mp (hB.image hf.1).isBounded
    have hBnonneg : 0 ≤ Rb ∧ 0 ≤ Rf := by
      obtain ⟨b, hb⟩ := hBne
      exact ⟨(norm_nonneg _).trans (hRb b hb), (norm_nonneg _).trans (hRf (f b) ⟨b, hb, rfl⟩)⟩
    obtain ⟨hRb₀, hRf₀⟩ := hBnonneg
    let A := g.contLinear
    let K := recessionCone C.1
    have hK : Polyhedral K := (hC.polyhedralCone_recessionCone hne).polyhedral
    obtain ⟨L, hL, hhoff⟩ := hK.exists_pos_exists_mem_fiber_dist_le A
    have hK₀ : ({d ∈ K | A d = 0}).Nonempty := ⟨0, zero_mem_recessionCone _, map_zero _⟩
    refine ⟨L, hL, Rb + R + L * Rf, by positivity, fun x hx => ?_⟩
    obtain ⟨b, hb, d, hd, rfl⟩ := Set.mem_add.mp (hBe ▸ hx)
    have hbC : b ∈ C.1 := hBe.symm ▸ Set.mem_add.mpr
      ⟨b, hb, 0, zero_mem_recessionCone _, add_zero _⟩
    have hdec (u : E) (hu : u ∈ C.1) : f u = A u + g 0 :=
      (hg hu).trans (congrFun g.decomp u)
    obtain ⟨e, he, heA, hde⟩ := hhoff 0 hK₀ d hd
    have heRay (t : ℝ) (ht : 0 ≤ t) : f (b + t • e) = f b := by
      rw [hdec _ (add_smul_mem_of_mem_recessionCone he hbC ht), hdec b hbC,
        map_add, map_smul, heA, smul_zero, add_zero]
    obtain ⟨v, hv, hve⟩ := hRays e (hzero b e heRay)
    have hvS : v + e ∈ S := by simpa only [one_smul] using hve 1 zero_le_one
    have hAd : A d = f (b + d) - f b := by
      rw [hdec (b + d) hx, hdec b hbC, map_add]
      abel
    have hde' : ‖d - e‖ ≤ L * (‖f (b + d)‖ + Rf) := by
      rw [dist_eq_norm, sub_zero, hAd] at hde
      exact hde.trans (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
        (add_le_add le_rfl (hRf (f b) ⟨b, hb, rfl⟩))) hL.le)
    calc
      infDist (b + d) S ≤ dist (b + d) (v + e) := infDist_le_dist_of_mem hvS
      _ ≤ (‖b‖ + ‖v‖) + ‖d - e‖ := by
        rw [dist_eq_norm, show b + d - (v + e) = (b - v) + (d - e) by abel]
        exact (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
      _ ≤ (Rb + R) + L * (‖f (b + d)‖ + Rf) := add_le_add (add_le_add (hRb b hb) hv) hde'
      _ = _ := by ring
  choose L hL D hD hb using hcell
  let L₀ := 1 + ∑ C : P, L C
  let D₀ := ∑ C : P, D C
  refine ⟨L₀, add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun C _ => (hL C).le),
    D₀, Finset.sum_nonneg fun C _ => hD C, fun x => ?_⟩
  obtain ⟨C, hC, hx⟩ := hP.1 x
  let i : P := ⟨C, hC⟩
  have hLi : L i ≤ L₀ := by
    have h := Finset.single_le_sum (fun j _ => (hL j).le) (Finset.mem_univ i)
    dsimp only [L₀]
    linarith only [h]
  have hDi : D i ≤ D₀ := Finset.single_le_sum (fun j _ => hD j) (Finset.mem_univ i)
  exact (hb i x hx).trans (add_le_add (mul_le_mul_of_nonneg_right hLi (norm_nonneg _)) hDi)
