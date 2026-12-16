/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Optimization.InteriorPoint.GradientLowerBound

/-!
# Ye, Section 4.4: Symmetric primal-dual Newton potential reduction

The weighted residual that determines the simultaneous primal-dual Newton direction has
a dimension-independent lower bound under the standard choice of the potential
parameter [ye1997interior].

## Main results

* Lemma 4.12, `Ye.lemma_4_12`: a positive lower bound for the scaled potential gradient.
-/

namespace Ye

variable {n : Type*} [Fintype n] [Nonempty n]

/-- **Lemma 4.12** of [ye1997interior]. If $v$ is a nonempty positive vector and
$\rho\ge\sqrt n$, then
$$\sqrt{\min_i v_i}\left\|\left(\frac{1-(n+\rho)v_i/\sum_jv_j}{\sqrt{v_i}}\right)_i
  \right\|_2\ge\sqrt{3/4}.$$ -/
theorem lemma_4_12 (v : n → ℝ) (hv : ∀ i, 0 < v i)
    {ρ : ℝ} (hρ : Real.sqrt (Fintype.card n : ℝ) ≤ ρ) :
    Real.sqrt (3 / 4) ≤ Real.sqrt (Finset.univ.inf' Finset.univ_nonempty v) *
      ‖(WithLp.toLp 2 (fun i => (1 - (Fintype.card n + ρ) / (∑ j, v j) * v i) /
        Real.sqrt (v i)) : EuclideanSpace ℝ n)‖ := by
  obtain ⟨i₀, hi₀, hmin⟩ := Finset.univ.exists_min_image v Finset.univ_nonempty
  have he : Finset.univ.inf' Finset.univ_nonempty v = v i₀ :=
    le_antisymm (Finset.inf'_le v hi₀) (Finset.le_inf' _ _ hmin)
  rw [he]
  exact InteriorPoint.scaledGradient_norm_ge_sqrt_three_quarters v hv i₀
    (fun i => hmin i (Finset.mem_univ i)) hρ

end Ye
