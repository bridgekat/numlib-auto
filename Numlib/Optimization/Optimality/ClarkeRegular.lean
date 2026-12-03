/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Numlib.Optimization.Optimality.Clarke

/-!
# Clarke regularity

At a regular point, the derivative from the right along each ray exists and
equals the corresponding Clarke directional derivative.
-/

open Set

namespace Optimization

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A locally Lipschitz function is Clarke regular at `x` if its right directional
derivatives at `x` agree with its Clarke directional derivative in every direction. -/
def IsClarkeRegularAt (f : E → ℝ) (x : E) : Prop :=
  ∀ d, HasDerivWithinAt (fun t : ℝ => f (x + t • d)) (clarkeDerivative f x d) (Ici 0) 0

/-- Translate the scalar parameter of a ray to read the right derivative at any point
on the ray. -/
theorem IsClarkeRegularAt.hasDerivWithinAt_ray {f : E → ℝ} {t : ℝ} {d : E}
    (h : IsClarkeRegularAt f (t • d)) :
    HasDerivWithinAt (fun s : ℝ => f (s • d)) (clarkeDerivative f (t • d) d) (Ici t) t := by
  have hsub : HasDerivAt (fun s : ℝ => s - t) 1 t := (hasDerivAt_id t).sub_const t
  have hmaps : MapsTo (fun s : ℝ => s - t) (Ici t) (Ici 0) :=
    fun s hs => mem_Ici.mpr (sub_nonneg.mpr hs)
  have hcomp := (h d).scomp_of_eq t hsub.hasDerivWithinAt hmaps (sub_self t).symm
  have hfun : (fun s : ℝ => f (t • d + s • d)) ∘ (fun s => s - t) = fun s : ℝ => f (s • d) := by
    ext s
    simp only [Function.comp_apply, ← add_smul]
    rw [show t + (s - t) = s by ring]
  rw [hfun, one_smul] at hcomp
  exact hcomp

end Optimization
