/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.Bounded

/-!
# Uniform continuity from a set of centers
-/

open Bornology Metric Set
open scoped NNReal

section Metric

variable {X Y Z : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] [PseudoMetricSpace Z]

/-- A function is uniformly continuous near a set of centers if one radius
controls its change from every center to any point within that radius. -/
def UniformlyContinuousNearSet (f : X → Y) (S : Set X) : Prop :=
  ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ x ∈ S, ∀ y, dist y x ≤ δ → dist (f y) (f x) ≤ ε

theorem UniformlyContinuousNearSet.id (S : Set X) : UniformlyContinuousNearSet id S :=
  fun ε hε ↦ ⟨ε, hε, fun _ _ _ h ↦ h⟩

theorem UniformlyContinuousNearSet.comp_lipschitzWith
    {f : X → Y} {g : Y → Z} {S : Set X} {K : ℝ≥0}
    (hf : UniformlyContinuousNearSet f S) (hg : LipschitzWith K g) :
    UniformlyContinuousNearSet (g ∘ f) S := by
  intro ε hε
  let c := ε / ((K : ℝ) + 1)
  have hc : 0 < c := div_pos hε (by positivity)
  obtain ⟨δ, hδ, hb⟩ := hf c hc
  refine ⟨δ, hδ, fun x hx y hy ↦ (hg.dist_le_mul (f y) (f x)).trans ?_⟩
  have hprod : ((K : ℝ) + 1) * c = ε := by dsimp only [c]; field_simp
  have hh := mul_le_mul_of_nonneg_left (hb x hx y hy) K.2
  change (K : ℝ) * dist (f y) (f x) ≤ ε
  rw [← hprod]
  exact hh.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hc.le)

theorem UniformlyContinuousNearSet.prodMk {f : X → Y} {g : X → Z} {S : Set X}
    (hf : UniformlyContinuousNearSet f S) (hg : UniformlyContinuousNearSet g S) :
    UniformlyContinuousNearSet (fun x ↦ (f x, g x)) S := by
  intro ε hε
  obtain ⟨r, hr, hfr⟩ := hf ε hε
  obtain ⟨s, hs, hgs⟩ := hg ε hε
  refine ⟨min r s, lt_min hr hs, fun x hx y hy ↦ ?_⟩
  rw [Prod.dist_eq]
  exact max_le (hfr x hx y (hy.trans (min_le_left _ _)))
    (hgs x hx y (hy.trans (min_le_right _ _)))

end Metric

section Normed

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {S : Set E}

/-- Uniform continuity of the derivative from the centers, together with
bounded derivatives there, gives uniform continuity of the function
from the same centers. -/
theorem UniformlyContinuousNearSet.of_fderiv (hf : Differentiable ℝ f)
    (hD : UniformlyContinuousNearSet (fderiv ℝ f) S)
    (hB : IsBounded (fderiv ℝ f '' S)) : UniformlyContinuousNearSet f S := by
  obtain ⟨M, hM, hMB⟩ := hB.exists_pos_norm_le
  obtain ⟨r, hr, hDr⟩ := hD 1 zero_lt_one
  intro ε hε
  let δ := min r (ε / (M + 1))
  have hδ : 0 < δ := lt_min hr (div_pos hε (by positivity))
  refine ⟨δ, hδ, fun x hx y hy ↦ ?_⟩
  have hor (z : E) (hz : z ∈ closedBall x r) : ‖fderiv ℝ f z‖ ≤ M + 1 := by
    have h₁ := hMB (fderiv ℝ f x) (mem_image_of_mem _ hx)
    have h₂ := hDr x hx z (mem_closedBall.mp hz)
    rw [dist_eq_norm] at h₂
    calc
      _ = ‖(fderiv ℝ f z - fderiv ℝ f x) + fderiv ℝ f x‖ := by rw [sub_add_cancel]
      _ ≤ _ := norm_add_le _ _
      _ ≤ M + 1 := by linarith only [h₁, h₂]
  have hmean := (convex_closedBall x r).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ ↦ hf z) hor (mem_closedBall_self hr.le)
      (mem_closedBall.mpr (hy.trans (min_le_left _ _)))
  rw [dist_eq_norm]
  have hdist : ‖y - x‖ ≤ ε / (M + 1) := by
    rw [← dist_eq_norm]
    exact hy.trans (min_le_right _ _)
  have hsmall := (le_div_iff₀ (by positivity : 0 < M + 1)).mp hdist
  exact hmean.trans (by simpa only [mul_comm (M + 1)] using hsmall)

end Normed

section LinearOperations

variable {X E F G : Type*} [PseudoMetricSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {S : Set X}

omit [NormedSpace ℝ E] in
theorem UniformlyContinuousNearSet.add {f g : X → E}
    (hf : UniformlyContinuousNearSet f S) (hg : UniformlyContinuousNearSet g S) :
    UniformlyContinuousNearSet (fun x ↦ f x + g x) S := by
  intro ε hε
  obtain ⟨r, hr, hfr⟩ := hf (ε / 2) (half_pos hε)
  obtain ⟨s, hs, hgs⟩ := hg (ε / 2) (half_pos hε)
  refine ⟨min r s, lt_min hr hs, fun x hx y hy ↦ ?_⟩
  have hf' := hfr x hx y (hy.trans (min_le_left _ _))
  have hg' := hgs x hx y (hy.trans (min_le_right _ _))
  simp only [dist_eq_norm] at *
  rw [add_sub_add_comm]
  exact (norm_add_le _ _).trans ((add_le_add hf' hg').trans_eq (add_halves _))

/-- Uniform continuity near centers is preserved by composition of operator
values, provided that both sequences of center values are bounded. -/
theorem UniformlyContinuousNearSet.clm_comp {A : X → E →L[ℝ] F} {B : X → F →L[ℝ] G}
    (hA : UniformlyContinuousNearSet A S) (hB : UniformlyContinuousNearSet B S)
    (ha : IsBounded (A '' S)) (hb : IsBounded (B '' S)) :
    UniformlyContinuousNearSet (fun x ↦ (B x).comp (A x)) S := by
  obtain ⟨a, hapos, hab⟩ := ha.exists_pos_norm_le
  obtain ⟨b, hbpos, hbb⟩ := hb.exists_pos_norm_le
  intro ε hε
  let e := ε / (a + b + 1)
  have he : 0 < e := div_pos hε (by positivity)
  obtain ⟨r, hr, hra⟩ := hA e he
  obtain ⟨s, hs, hrs⟩ := hB (min e 1) (lt_min he zero_lt_one)
  refine ⟨min r s, lt_min hr hs, fun x hx y hy ↦ ?_⟩
  have ha' := hra x hx y (hy.trans (min_le_left _ _))
  have hb' := hrs x hx y (hy.trans (min_le_right _ _))
  simp only [dist_eq_norm] at ha' hb' ⊢
  have hbY : ‖B y‖ ≤ b + 1 := by
    have h := norm_add_le (B y - B x) (B x)
    rw [sub_add_cancel] at h
    exact h.trans (add_le_add (hb'.trans (min_le_right _ _)) (hbb _ ⟨x, hx, rfl⟩))
      |>.trans_eq (add_comm _ _)
  have hsplit : (B y).comp (A y) - (B x).comp (A x) =
      (B y - B x).comp (A x) + (B y).comp (A y - A x) := by
    ext v
    simp only [sub_apply, add_apply, ContinuousLinearMap.comp_apply, map_sub]
    abel
  rw [hsplit]
  calc
    _ ≤ ‖(B y - B x).comp (A x)‖ + ‖(B y).comp (A y - A x)‖ := norm_add_le _ _
    _ ≤ ‖B y - B x‖ * ‖A x‖ + ‖B y‖ * ‖A y - A x‖ :=
      add_le_add (ContinuousLinearMap.opNorm_comp_le _ _) (ContinuousLinearMap.opNorm_comp_le _ _)
    _ ≤ e * a + (b + 1) * e := add_le_add
      (mul_le_mul (hb'.trans (min_le_left _ _)) (hab _ ⟨x, hx, rfl⟩) (norm_nonneg _) he.le)
      (mul_le_mul hbY ha' (norm_nonneg _) (by positivity))
    _ = ε := by
      calc
        _ = e * (a + b + 1) := by ring
        _ = _ := div_mul_cancel₀ _ (by positivity)

end LinearOperations
