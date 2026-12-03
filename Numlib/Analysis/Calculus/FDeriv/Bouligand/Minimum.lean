/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Calculus.FDeriv.Bouligand.Operations

/-!
# The active branches of a scalar minimum
-/

open Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f g Df Dg : E → ℝ} {a : E}

/-- The directional model of a pointwise minimum takes the smaller
base branch and uses both directional models at a tie. -/
noncomputable def minimumDirectionalModel (f g Df Dg : E → ℝ) (a d : E) : ℝ :=
  if f a < g a then Df d else if g a < f a then Dg d else min (Df d) (Dg d)

/-- The active-branch directional model is the Bouligand derivative
of a minimum of two Bouligand differentiable functions. -/
theorem HasBouligandDerivativeAt.minimum (hf : HasBouligandDerivativeAt f Df a)
    (hg : HasBouligandDerivativeAt g Dg a) :
    HasBouligandDerivativeAt (fun y => min (f y) (g y))
      (minimumDirectionalModel f g Df Dg a) a := by
  obtain ⟨Kf, Uf, hUf, hLf⟩ := hf.1
  obtain ⟨Kg, Ug, hUg, hLg⟩ := hg.1
  have hfc := hLf.continuousOn.continuousAt hUf
  have hgc := hLg.continuousOn.continuousAt hUg
  rcases lt_trichotomy (f a) (g a) with hfg | heq | hgf
  · have hm : minimumDirectionalModel f g Df Dg a = Df :=
      funext fun d => by simp [minimumDirectionalModel, hfg]
    rw [hm]
    apply hf.congr_of_eventuallyEq
    exact (hfc.eventually_lt hgc hfg).mono fun _ h => min_eq_left h.le
  · have hm : minimumDirectionalModel f g Df Dg a = fun d => min (Df d) (Dg d) :=
      funext fun d => by simp [minimumDirectionalModel, heq]
    rw [hm]
    have houter : HasBouligandDerivativeAt (fun p : ℝ × ℝ => min p.1 p.2)
        (fun p : ℝ × ℝ => min p.1 p.2) (f a, g a) := by
      rw [heq]
      exact (hasStrongBouligandDerivativeAt_min_diag (g a)).1
    exact HasBouligandDerivativeAt.comp (f := fun y : E => (f y, g y)) (x := a)
      houter (hf.prodMk hg)
  · have hm : minimumDirectionalModel f g Df Dg a = Dg :=
      funext fun d => by simp [minimumDirectionalModel, hgf, hgf.not_gt]
    rw [hm]
    apply hg.congr_of_eventuallyEq
    exact (hgc.eventually_lt hfc hgf).mono fun _ h => min_eq_right h.le

omit [NormedSpace ℝ E] in
/-- The active-branch formula is exact near the base point for locally
affine scalar branches. -/
theorem eventually_min_eq_add_minimumDirectionalModel
    (hfc : ContinuousAt f a) (hgc : ContinuousAt g a)
    (hf : ∀ᶠ y in 𝓝 a, f y = f a + Df (y - a))
    (hg : ∀ᶠ y in 𝓝 a, g y = g a + Dg (y - a)) :
    ∀ᶠ y in 𝓝 a, min (f y) (g y) =
      min (f a) (g a) + minimumDirectionalModel f g Df Dg a (y - a) := by
  rcases lt_trichotomy (f a) (g a) with hfg | heq | hgf
  · filter_upwards [hf, hfc.eventually_lt hgc hfg] with y hy hy'
    rw [min_eq_left hy'.le, min_eq_left hfg.le, minimumDirectionalModel, ite_eq_left hfg, hy]
  · filter_upwards [hf, hg] with y hy hz
    rw [hy, hz, minimumDirectionalModel, heq]
    simp [min_add_add_left]
  · filter_upwards [hg, hgc.eventually_lt hfc hgf] with y hy hy'
    rw [min_eq_right hy'.le, min_eq_right hgf.le, minimumDirectionalModel, ite_eq_right hgf.not_gt,
      ite_eq_left hgf, hy]
