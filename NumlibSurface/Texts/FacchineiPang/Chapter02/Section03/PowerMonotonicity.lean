/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.PowerMonotonicity
import NumlibSurface.Texts.FacchineiPang.Chapter02.Section03.Monotonicity

/-!
# Power monotonicity and the natural residual

Theorem 2.3.3(b,c) of [facchinei2003finite] proves existence and uniqueness for a
power-monotone variational inequality and gives a global error bound on any superset
where the defining map is Lipschitz and power-monotone.

## Deviations from the source

* Both parts assume that the feasible set is nonempty. The printed hypotheses allow the
  empty set, which has no variational inequality solution.
* The existential bound in part (c) holds with constant $((L+1)/c)^{1/(\xi-1)}$.
  The proof in the source omits an inner product involving the projection residual.
  Its stated choice $(L/c)^{1/(\xi-1)}$ can fail when $K=\mathbb R$ and $F(x)=cx$
  with $0<c<1$, since the natural residual is then $cx$.
-/

open Set FacchineiPang.Chapter01

namespace FacchineiPang.Chapter02

variable {n : ℕ}

local notation "Rⁿ" => EuclideanSpace ℝ (Fin n)

/-- **Theorem 2.3.3(b)** of [facchinei2003finite]. A continuous power-monotone field on a
nonempty closed convex set has a unique variational inequality solution. -/
theorem theorem_2_3_3_b {K : Set Rⁿ} {F : Rⁿ → Rⁿ} {ξ : ℝ}
    (hne : K.Nonempty) (hclosed : IsClosed K) (hK : Convex ℝ K) (hF : ContinuousOn F K)
    (hm : definition_2_3_1_d K F ξ) :
    ∃! x, x ∈ solutionSet K F :=
  existsUnique_isVariationalInequalitySolution_of_isPowerMonotoneOn hne hclosed hK hF hm

/-- **Theorem 2.3.3(c)** of [facchinei2003finite]. If the field is Lipschitz and power-monotone
on a set containing the nonempty closed convex feasible set, the distance to the unique
solution is bounded on that superset by a positive constant times the natural residual norm
raised to the power $1/(\xi-1)$. -/
theorem theorem_2_3_3_c {K Ω : Set Rⁿ} {F : Rⁿ → Rⁿ} {ξ : ℝ}
    (hne : K.Nonempty) (hclosed : IsClosed K) (hK : Convex ℝ K) (hsub : K ⊆ Ω)
    {L : NNReal} (hL : LipschitzOnWith L F Ω) (hm : definition_2_3_1_d Ω F ξ) :
    ∃ u ∈ solutionSet K F, (∀ y ∈ solutionSet K F, y = u) ∧ ∃ C : ℝ, 0 < C ∧
      ∀ x ∈ Ω, ‖x - u‖ ≤ C * ‖variationalInequalityNaturalMap K F x‖ ^ (1 / (ξ - 1)) := by
  obtain ⟨hξ, c, hc, hmono⟩ := hm
  have hmK : definition_2_3_1_d K F ξ :=
    ⟨hξ, c, hc, fun _ hx _ hy => hmono (hsub hx) (hsub hy)⟩
  obtain ⟨u, hu, huniq⟩ := theorem_2_3_3_b hne hclosed hK (hL.continuousOn.mono hsub) hmK
  have huK := (isVariationalInequalitySolution_zero_zero_iff.mp hu).1
  refine ⟨u, hu, huniq, (((L : ℝ) + 1) / c) ^ (ξ - 1)⁻¹, Real.rpow_pos_of_pos (by positivity) _, ?_⟩
  intro x hx
  have hLxu : ‖F x - F u‖ ≤ (L : ℝ) * ‖x - u‖ := by
    simpa only [dist_eq_norm] using hL.dist_le_mul x hx u (hsub huK)
  rw [one_div]
  exact IsVariationalInequalitySolution.norm_sub_le_rpow_naturalMap hu hclosed hK hξ hc
    (hmono hx (hsub huK)) hLxu

end FacchineiPang.Chapter02
