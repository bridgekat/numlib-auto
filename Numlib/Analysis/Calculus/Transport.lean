/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add

/-!
# Spatial transport and material differentiation

The spatial transport derivative applies the differential to the value of the transporting
field. For a time-dependent field, the material derivative also advances time at unit speed.
It gives the derivative of the field along a particle path whose velocity is the transporting
field.
-/

namespace VectorField

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The derivative $Dq(x)[w(x)]$ of $q$ in the direction of the vector field $w$. -/
noncomputable def transportDeriv (w : E → E) (q : E → F) (x : E) : F :=
  fderiv ℝ q x (w x)

/-- The material derivative of $q$ transported by $w$ is $Dq(t,x)[(1,w(t,x))]$. -/
noncomputable def materialDeriv (w : ℝ × E → E) (q : ℝ × E → F) (t : ℝ) (x : E) : F :=
  fderiv ℝ q (t, x) (1, w (t, x))

/-- For a jointly differentiable spacetime field, the material derivative is the sum
of the partial time derivative and the spatial transport derivative. -/
theorem materialDeriv_eq {w : ℝ × E → E} {q : ℝ × E → F} {t : ℝ} {x : E}
    (hq : DifferentiableAt ℝ q (t, x)) :
    materialDeriv w q t x =
      deriv (fun s : ℝ => q (s, x)) t +
        transportDeriv (fun y => w (t, y)) (fun y => q (t, y)) x := by
  have ht : HasDerivAt (fun s : ℝ => (s, x)) (1, 0) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
  have hx : HasFDerivAt (fun y : E => (t, y)) (ContinuousLinearMap.inr ℝ ℝ E) x :=
    (hasFDerivAt_const t x).prodMk (hasFDerivAt_id x)
  have ht' : deriv (fun s => q (s, x)) t = fderiv ℝ q (t, x) (1, 0) :=
    (hq.hasFDerivAt.comp_hasDerivAt t ht).deriv
  have hx' : fderiv ℝ (fun y => q (t, y)) x =
      (fderiv ℝ q (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ E) :=
    (hq.hasFDerivAt.comp x hx).fderiv
  rw [materialDeriv, transportDeriv, ht', hx']
  change fderiv ℝ q (t, x) (1, w (t, x)) =
    fderiv ℝ q (t, x) (1, 0) + fderiv ℝ q (t, x) (0, w (t, x))
  rw [← map_add]
  simp

/-- The material derivative of a time-independent field is its spatial derivative
along the transport field at the specified time. -/
theorem materialDeriv_time_independent {w : ℝ × E → E} {q : E → F} {t : ℝ} {x : E}
    (hq : DifferentiableAt ℝ q x) :
    materialDeriv w (fun p => q p.2) t x = transportDeriv (fun y => w (t, y)) q x := by
  have h := hq.hasFDerivAt.comp (t, x) (hasFDerivAt_snd (𝕜 := ℝ))
  have hd : fderiv ℝ (fun p : ℝ × E => q p.2) (t, x) =
      (fderiv ℝ q x).comp (ContinuousLinearMap.snd ℝ ℝ E) :=
    h.fderiv
  rw [materialDeriv, transportDeriv, hd]
  rfl

/-- Along a path $x(t)$ with instantaneous velocity $w(t,x(t))$, a jointly differentiable
spacetime field has derivative given by its material derivative. -/
theorem hasDerivAt_along_of_hasFDerivAt {w : ℝ × E → E} {q : ℝ × E → F}
    {x : ℝ → E} {t : ℝ} (hx : HasDerivAt x (w (t, x t)) t)
    (hq : DifferentiableAt ℝ q (t, x t)) :
    HasDerivAt (fun s => q (s, x s)) (materialDeriv w q t (x t)) t :=
  hq.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk hx)

end VectorField
