/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Optimization.InteriorPoint.DirectionBounds

/-!
# Ye, Section 7.2: Superlinear convergence: LP

In [ye1997interior], the scaled affine predictor direction satisfies an energy bound in terms of the
complementarity gap. The same estimate holds for monotone linear complementarity.

## Main results

* Lemma 7.2, `Ye.lemma_7_2`, bounds the sum of the squared norms of the scaled affine directions.
-/

namespace Ye

/-- **Lemma 7.2** of [ye1997interior]. If $Xd_s+Sd_x=-Xs$ and $d_x^T d_s\ge 0$, then
$\|D^{-1}d_x\|^2+\|Dd_s\|^2\le x^Ts$, where $D$ has diagonal entries
$\sqrt{x_i/s_i}$. -/
theorem lemma_7_2 {ι : Type*} [Fintype ι] (x s dx ds : ι → ℝ)
    (hx : ∀ i, 0 < x i) (hs : ∀ i, 0 < s i)
    (hdir : ∀ i, x i * ds i + s i * dx i = -(x i * s i))
    (hmono : 0 ≤ ∑ i, dx i * ds i) :
    ‖WithLp.toLp 2 (fun i => Real.sqrt (s i / x i) * dx i)‖ ^ 2 +
        ‖WithLp.toLp 2 (fun i => Real.sqrt (x i / s i) * ds i)‖ ^ 2 ≤ ∑ i, x i * s i :=
  InteriorPoint.scaled_affine_direction_norm_sq_le x s dx ds hx hs hdir hmono

end Ye
