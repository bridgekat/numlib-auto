/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.Algebra.ContinuousAffineMap

/-!
# Piecewise affine functions

A continuous function is piecewise affine if at each input it agrees with one of a fixed finite
family of continuous affine functions. The same definition with linear pieces gives piecewise
linearity. Piecewise affine functions are closed under composition, addition, and subtraction.
-/

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- A function is **piecewise affine** if it is continuous and its value at each point agrees
with one of a fixed finite family of continuous affine maps. -/
def IsPiecewiseAffine (f : E → F) : Prop :=
  Continuous f ∧ ∃ S : Finset (E →ᴬ[ℝ] F), ∀ x, ∃ p ∈ S, f x = p x

/-- A function is **piecewise linear** if it is continuous and its value at each point agrees
with one of a fixed finite family of continuous linear maps. -/
def IsPiecewiseLinear (f : E → F) : Prop :=
  Continuous f ∧ ∃ S : Finset (E →L[ℝ] F), ∀ x, ∃ p ∈ S, f x = p x

/-- A continuous affine map is piecewise affine with one piece. -/
theorem ContinuousAffineMap.isPiecewiseAffine (f : E →ᴬ[ℝ] F) : IsPiecewiseAffine f :=
  ⟨f.cont, {f}, fun _ ↦ ⟨f, Finset.mem_singleton_self f, rfl⟩⟩

/-- Composing two piecewise affine functions yields a piecewise affine function. -/
theorem IsPiecewiseAffine.comp {f : E → F} {g : F → G} (hg : IsPiecewiseAffine g)
    (hf : IsPiecewiseAffine f) : IsPiecewiseAffine (g ∘ f) := by
  classical
  obtain ⟨S, hS⟩ := hf.2
  obtain ⟨T, hT⟩ := hg.2
  refine ⟨hg.1.comp hf.1, (T.product S).image (fun p ↦ p.1.comp p.2), fun x ↦ ?_⟩
  obtain ⟨p, hp, he⟩ := hS x
  obtain ⟨q, hq, he'⟩ := hT (f x)
  refine ⟨q.comp p, Finset.mem_image.2 ⟨(q, p), Finset.mem_product.2 ⟨hq, hp⟩, rfl⟩, ?_⟩
  change g (f x) = q (p x)
  rw [← he, he']

/-- The sum of two piecewise affine functions is piecewise affine. -/
theorem IsPiecewiseAffine.add {f g : E → F} (hf : IsPiecewiseAffine f)
    (hg : IsPiecewiseAffine g) : IsPiecewiseAffine (f + g) := by
  classical
  obtain ⟨S, hS⟩ := hf.2
  obtain ⟨T, hT⟩ := hg.2
  refine ⟨hf.1.add hg.1, (S.product T).image (fun p ↦ p.1 + p.2), fun x ↦ ?_⟩
  obtain ⟨p, hp, he⟩ := hS x
  obtain ⟨q, hq, he'⟩ := hT x
  refine ⟨p + q, Finset.mem_image.2 ⟨(p, q), Finset.mem_product.2 ⟨hp, hq⟩, rfl⟩, ?_⟩
  change f x + g x = p x + q x
  rw [← he, ← he']

/-- The difference of two piecewise affine functions is piecewise affine. -/
theorem IsPiecewiseAffine.sub {f g : E → F} (hf : IsPiecewiseAffine f)
    (hg : IsPiecewiseAffine g) : IsPiecewiseAffine (f - g) := by
  classical
  obtain ⟨S, hS⟩ := hf.2
  obtain ⟨T, hT⟩ := hg.2
  refine ⟨hf.1.sub hg.1, (S.product T).image (fun p ↦ p.1 - p.2), fun x ↦ ?_⟩
  obtain ⟨p, hp, he⟩ := hS x
  obtain ⟨q, hq, he'⟩ := hT x
  refine ⟨p - q, Finset.mem_image.2 ⟨(p, q), Finset.mem_product.2 ⟨hp, hq⟩, rfl⟩, ?_⟩
  change f x - g x = p x - q x
  rw [← he, ← he']
