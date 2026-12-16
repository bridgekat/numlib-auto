/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter09.Section04.ApproximateBall

/-!
# Ye, Section 9.4.3: Curvature at a limit of small-residual steps

A feasible direction on the limiting active face can be expressed in
the scaled coordinates as long as each nonzero coordinate of the
direction has a positive limiting scale. The curvature inequality
passes to the limit as the shifts vanish.
-/

open Filter Matrix Set WithLp
open scoped Topology

namespace Ye

variable {m n : Type*} [Fintype n]

/-- **§9.4.3**, after Theorem 9.28, of [ye1997interior]. Along
small-residual exits, the nonnegative shifts tend to zero as the
tolerance tends to zero and objective gaps stay bounded above. -/
theorem indefiniteQpShift_tendsto_zero [Nonempty n]
    {ε Δ μ : ℕ → ℝ} {D α : ℝ} (hα : 0 < α)
    (hε : ∀ k, 0 < ε k) (hεlim : Tendsto ε atTop (𝓝 0))
    (hΔ : ∀ k, Δ k ≤ D) (hμ : ∀ k, 0 ≤ μ k)
    (hsmall : ∀ k, μ k * α ≤ Δ k / indefiniteQpWeight n (ε k)) :
    Tendsto μ atTop (𝓝 0) := by
  let N : ℝ := Fintype.card n
  let W := 2 * N ^ 2 * (N + Real.sqrt N)
  have hW : 0 < W := by positivity
  have hub (k : ℕ) : μ k ≤ ε k * (D / (W * α)) := by
    have hs := hsmall k
    change μ k * α ≤ Δ k / (W / ε k) at hs
    rw [div_div_eq_mul_div] at hs
    have hh := (le_div_iff₀ hW).mp hs
    apply le_of_mul_le_mul_right ?_ (mul_pos hW hα)
    have hh' := mul_le_mul_of_nonneg_right (hΔ k) (hε k).le
    have he : (ε k * (D / (W * α))) * (W * α) = D * ε k := by
      field_simp
    rw [he]
    nlinarith only [hh, hh']
  have hUB : Tendsto (fun k ↦ ε k * (D / (W * α))) atTop (𝓝 0) := by
    simpa only [zero_mul] using hεlim.mul (tendsto_const_nhds (x := D / (W * α)))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hUB hμ hub

/-- **§9.4.3**, after Theorem 9.28, of [ye1997interior]. The shifted
curvature certificates imply nonnegative curvature on the null space
of the limiting active constraints. The comparison uses a diagonal
congruence on tangent directions. -/
theorem indefiniteQpLimit_activeCurvature [DecidableEq n]
    {Q : Matrix n n ℝ} {A : Matrix m n ℝ} {x : ℕ → n → ℝ} {xlim : n → ℝ}
    {μ : ℕ → ℝ} (hpos : ∀ k j, 0 < x k j)
    (hlim : Tendsto x atTop (𝓝 xlim)) (hμ : Tendsto μ atTop (𝓝 0))
    (hshift : ∀ k d, (A * diagonal (x k)) *ᵥ d = 0 → 0 ≤
      d ⬝ᵥ ((indefiniteQpScaledHessian Q (x k) + μ k • (1 : Matrix n n ℝ)) *ᵥ d)) :
    ∀ v : n → ℝ, A *ᵥ v = 0 → (∀ j, xlim j = 0 → v j = 0) → 0 ≤ v ⬝ᵥ (Q *ᵥ v) := by
  intro v hv hsupp
  let u (k : ℕ) : n → ℝ := fun j ↦ v j / x k j
  let ulim : n → ℝ := fun j ↦ v j / xlim j
  have hD (k : ℕ) : diagonal (x k) *ᵥ u k = v := by
    funext j
    simp only [mulVec_diagonal, u]
    field_simp [(hpos k j).ne']
  have hker (k : ℕ) : (A * diagonal (x k)) *ᵥ u k = 0 := by
    rw [← mulVec_mulVec, hD, hv]
  have hquad (k : ℕ) :
      u k ⬝ᵥ (indefiniteQpScaledHessian Q (x k) *ᵥ u k) = v ⬝ᵥ (Q *ᵥ v) := by
    unfold indefiniteQpScaledHessian
    rw [← mulVec_mulVec, ← mulVec_mulVec, hD, dotProduct_mulVec, ← mulVec_transpose,
      diagonal_transpose, hD]
  have hineq (k : ℕ) : 0 ≤ v ⬝ᵥ (Q *ᵥ v) +
      μ k * ‖(toLp 2 (u k) : EuclideanSpace ℝ n)‖ ^ 2 := by
    have h := hshift k (u k) (hker k)
    simpa only [add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul,
      smul_eq_mul, hquad, dotProduct_self_eq_norm_sq] using h
  have hu : Tendsto u atTop (𝓝 ulim) := by
    apply tendsto_pi_nhds.mpr
    intro j
    by_cases hz : xlim j = 0
    · simp only [u, ulim, hsupp j hz, zero_div]
      exact tendsto_const_nhds
    · exact tendsto_const_nhds.div ((tendsto_pi_nhds.mp hlim) j) hz
  have hunorm := (continuous_norm.comp (PiLp.continuous_toLp 2 _)).continuousAt.tendsto.comp hu
  have hp := hμ.mul (hunorm.pow 2)
  have hf : Tendsto (fun k ↦ v ⬝ᵥ (Q *ᵥ v) + μ k *
      ‖(toLp 2 (u k) : EuclideanSpace ℝ n)‖ ^ 2) atTop (𝓝 (v ⬝ᵥ (Q *ᵥ v))) := by
    simpa only [zero_mul, add_zero, Function.comp_apply] using tendsto_const_nhds.add hp
  exact le_of_tendsto_of_tendsto' tendsto_const_nhds hf hineq

end Ye
