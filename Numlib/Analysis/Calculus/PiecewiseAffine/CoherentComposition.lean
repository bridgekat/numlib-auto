/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Calculus.PiecewiseAffine.Orientation

/-!
# Composition of coherently oriented maps
-/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The composition of two coherently oriented piecewise-affine maps is
coherently oriented. The sign of the composite is the product of the two
signs. -/
theorem IsCoherentlyOriented.comp {f g : E → E}
    (hg : IsCoherentlyOriented g) (hf : IsCoherentlyOriented f) :
    IsCoherentlyOriented (g ∘ f) := by
  classical
  obtain ⟨hfc, P, hP, hsP⟩ := hf
  obtain ⟨hgc, Q, hQ, hsQ⟩ := hg
  let S := (Q ×ˢ P).image fun p => p.1.comp p.2
  refine ⟨hgc.comp hfc, S, fun x => ?_, ?_⟩
  · obtain ⟨p, hp, he⟩ := hP x
    obtain ⟨q, hq, he'⟩ := hQ (f x)
    exact ⟨q.comp p, Finset.mem_image.mpr ⟨(q, p), Finset.mem_product.mpr ⟨hq, hp⟩, rfl⟩,
      he'.trans (congrArg q he)⟩
  have hd (q p : E →ᴬ[ℝ] E) :
      (q.comp p).toAffineMap.linear.det = q.toAffineMap.linear.det * p.toAffineMap.linear.det := by
    change (q.comp p).contLinear.toLinearMap.det = _
    rw [ContinuousAffineMap.comp_contLinear]
    exact LinearMap.det_comp _ _
  have hS (s : E →ᴬ[ℝ] E) (hs : s ∈ S) :
      ∃ q ∈ Q, ∃ p ∈ P, s = q.comp p := by
    obtain ⟨⟨q, p⟩, hpq, rfl⟩ := Finset.mem_image.mp hs
    exact ⟨q, (Finset.mem_product.mp hpq).1, p, (Finset.mem_product.mp hpq).2, rfl⟩
  rcases hsQ with hQ | hQ <;> rcases hsP with hP | hP
  · left
    intro s hs
    obtain ⟨q, hq, p, hp, rfl⟩ := hS s hs
    rw [hd]
    exact mul_pos (hQ q hq) (hP p hp)
  · right
    intro s hs
    obtain ⟨q, hq, p, hp, rfl⟩ := hS s hs
    rw [hd]
    exact mul_neg_of_pos_of_neg (hQ q hq) (hP p hp)
  · right
    intro s hs
    obtain ⟨q, hq, p, hp, rfl⟩ := hS s hs
    rw [hd]
    exact mul_neg_of_neg_of_pos (hQ q hq) (hP p hp)
  · left
    intro s hs
    obtain ⟨q, hq, p, hp, rfl⟩ := hS s hs
    rw [hd]
    exact mul_pos_of_neg_of_neg (hQ q hq) (hP p hp)
