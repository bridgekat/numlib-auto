/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter09.Section04.Descent

/-!
# Ye, Section 9.4.1: Positivity of the interior objective gap

A negative-curvature direction in the constraint kernel prevents an
interior point from minimizing the quadratic program. This gives a
strict gap even when the potential uses the exact minimum as its bound.
-/

open Matrix Set WithLp

namespace Ye

variable {m n : Type*} [Fintype n]

/-- **§9.4** of [ye1997interior]. If the quadratic form has a negative
direction in the constraint kernel, every strictly feasible point has
another strictly feasible point of smaller objective. -/
theorem indefiniteQp_exists_lower_interiorTrial
    {Q : Matrix n n ℝ} (hQ : Q.IsSymm) {A : Matrix m n ℝ} {b : m → ℝ} {c x v : n → ℝ}
    (hx : x ∈ quadraticProgramFeasible A b) (hpos : ∀ j, 0 < x j)
    (hv : A *ᵥ v = 0) (hneg : v ⬝ᵥ (Q *ᵥ v) < 0) :
    ∃ y ∈ quadraticProgramFeasible A b, (∀ j, 0 < y j) ∧
      quadraticProgramObjective Q c y < quadraticProgramObjective Q c x := by
  classical
  let u : n → ℝ := fun j ↦ v j / x j
  let U := ‖(toLp 2 u : EuclideanSpace ℝ n)‖
  let t := 1 / (2 * (1 + U))
  let H := indefiniteQpScaledHessian Q x
  let g := indefiniteQpScaledGradient Q c x 0 1
  let q := quadraticProgramObjective Q c
  have hU : 0 ≤ U := norm_nonneg _
  have htden : 0 < 2 * (1 + U) := by positivity
  have ht : 0 < t := by positivity
  have hnorm : t * U ≤ 1 / 2 := by
    dsimp only [t]
    rw [div_mul_eq_mul_div, one_mul]
    apply (div_le_iff₀ htden).mpr
    linarith
  have hD : diagonal x *ᵥ u = v := by
    funext j
    simp only [mulVec_diagonal, u]
    field_simp [(hpos j).ne']
  have hker : (A * diagonal x) *ᵥ u = 0 := by rw [← mulVec_mulVec, hD, hv]
  have hquad : u ⬝ᵥ (H *ᵥ u) = v ⬝ᵥ (Q *ᵥ v) := by
    change u ⬝ᵥ ((diagonal x * Q * diagonal x) *ᵥ u) = _
    rw [← mulVec_mulVec, ← mulVec_mulVec, hD, dotProduct_mulVec, ← mulVec_transpose,
      diagonal_transpose, hD]
  have hfeas (s : ℝ) (hs : |s| = t) :
      s • u ∈ indefiniteQpScaledFeasible (A * diagonal x) (1 / 2) := by
    refine ⟨by rw [mulVec_smul, hker, smul_zero], ?_⟩
    rw [toLp_smul, norm_smul, Real.norm_eq_abs, hs]
    exact hnorm
  have hmodel (s : ℝ) : q (indefiniteQpTrial x (s • u)) - q x =
      (s ^ 2 / 2) * (v ⬝ᵥ (Q *ᵥ v)) + s * (g ⬝ᵥ u) := by
    have h := indefiniteQpScaledObjective_eq Q hQ c x (s • u) 0 1
    simp only [zero_div, zero_mul, sub_zero] at h
    change quadraticProgramObjective H g (s • u) = _ at h
    rw [← h]
    simp only [quadraticProgramObjective, mulVec_smul, dotProduct_smul, smul_dotProduct,
      smul_eq_mul, hquad]
    ring
  by_cases hplus : q (indefiniteQpTrial x (t • u)) < q x
  · have h := indefiniteQpTrial_feasible hx hpos (by norm_num) (hfeas t (abs_of_pos ht))
    exact ⟨_, h.1, h.2, hplus⟩
  · have hminus : q (indefiniteQpTrial x ((-t) • u)) < q x := by
      have hh := mul_neg_of_pos_of_neg (pow_pos ht 2) hneg
      linarith only [hmodel t, hmodel (-t), hh, le_of_not_gt hplus]
    have h := indefiniteQpTrial_feasible hx hpos (by norm_num)
      (hfeas (-t) (by rw [abs_neg, abs_of_pos ht]))
    exact ⟨_, h.1, h.2, hminus⟩

/-- **§9.4.1** of [ye1997interior]. The standing negative-curvature
condition gives a positive gap at each strictly feasible iterate. -/
theorem indefiniteQp_gap_pos_of_negative_curvature
    {Q : Matrix n n ℝ} (hQ : Q.IsSymm) {A : Matrix m n ℝ} {b : m → ℝ} {c x v : n → ℝ}
    (hbd : Bornology.IsBounded (quadraticProgramFeasible A b))
    (hx : x ∈ quadraticProgramFeasible A b) (hpos : ∀ j, 0 < x j)
    (hv : A *ᵥ v = 0) (hneg : v ⬝ᵥ (Q *ᵥ v) < 0) {z : ℝ}
    (hz : z ≤ quadraticProgramMinValue Q A b c) :
    0 < quadraticProgramObjective Q c x - z := by
  obtain ⟨y, hy, _, hlt⟩ := indefiniteQp_exists_lower_interiorTrial hQ (c := c) hx hpos hv hneg
  obtain ⟨⟨_, _, hmin, hval⟩, _⟩ := quadraticProgram_min_and_max ⟨x, hx⟩ hbd Q c
  have hmy : quadraticProgramMinValue Q A b c ≤ quadraticProgramObjective Q c y :=
    hval ▸ isMinOn_iff.mp hmin y hy
  exact sub_pos.mpr ((hz.trans hmy).trans_lt hlt)

end Ye
