/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter02.Section05

/-!
# Ye, Section 2.5: The primal and dual LP logarithmic barriers

Section 2.5.1 of [ye1997interior] obtains the LP central equations from
either logarithmic barrier problem. The dual objective uses the scalar
$b^T y$ from (LD). A central pair minimizes the primal barrier
objective and maximizes the dual barrier objective. The primal optimizer
and the dual optimizer's slack are unique.
-/

open Matrix Set
open scoped Matrix

namespace Ye

variable {m n : Type*} [Fintype m] [Fintype n]

/-- **Section 2.5.1** of [ye1997interior]. The minimization objective in
the primal LP logarithmic barrier problem at parameter $mu$. -/
noncomputable def lpPrimalBarrier (P : LinearProgram m n) (μ : ℝ) (x : n → ℝ) : ℝ :=
  P.primalObjective x - μ * dualAnalyticPotential x

/-- **Section 2.5.1** of [ye1997interior]. The maximization objective in
the dual LP logarithmic barrier problem at parameter $mu$. The linear
term is the scalar objective of (LD). -/
noncomputable def lpDualBarrier (P : LinearProgram m n) (μ : ℝ)
    (ys : (m → ℝ) × (n → ℝ)) : ℝ :=
  P.dualObjective ys + μ * dualAnalyticPotential ys.2

omit [Fintype m] in
private theorem mul_log_difference_lt_dotProduct_difference {u v w : n → ℝ} {μ : ℝ} (hμ : 0 < μ)
    (hu : ∀ j, 0 < u j) (hv : ∀ j, 0 < v j) (hc : ∀ j, u j * w j = μ) (hne : v ≠ u) :
    μ * (dualAnalyticPotential v - dualAnalyticPotential u) < v ⬝ᵥ w - u ⬝ᵥ w := by
  have hlog := mul_lt_mul_of_pos_left (Real.sum_log_sub_sum_log_lt_sum_div_sub_one hu hv hne) hμ
  change μ * (dualAnalyticPotential v - dualAnalyticPotential u) <
    μ * ∑ j, (v j / u j - 1) at hlog
  have h (j : n) : μ * (v j / u j - 1) = v j * w j - u j * w j := by
    rw [← hc j]
    field_simp [(hu j).ne']
  rw [Finset.mul_sum, Finset.sum_congr rfl (fun j _ ↦ h j), Finset.sum_sub_distrib] at hlog
  exact hlog

/-- A primal central point strictly improves the primal logarithmic
barrier objective over any other strictly feasible point. -/
theorem IsLPCentralPoint.primal_barrier_lt
    {P : LinearProgram m n} {μ : ℝ} {x z : n → ℝ} {ys : (m → ℝ) × (n → ℝ)}
    (h : IsLPCentralPoint P μ x ys) (hz : z ∈ P.primalInterior) (hne : z ≠ x) :
    lpPrimalBarrier P μ x < lpPrimalBarrier P μ z := by
  have hlog := mul_log_difference_lt_dotProduct_difference h.2.2.1 h.1.2 hz.2 h.2.2.2 hne
  rw [← LinearProgram.dualityGap_eq_dotProduct hz.1 h.dualFeasible,
    ← LinearProgram.dualityGap_eq_dotProduct h.primalFeasible h.dualFeasible] at hlog
  unfold lpPrimalBarrier LinearProgram.dualityGap at *
  linarith only [hlog]

/-- A dual central point strictly improves the dual logarithmic barrier
objective over every strictly feasible dual point with different slack. -/
theorem IsLPCentralPoint.dual_barrier_lt
    {P : LinearProgram m n} {μ : ℝ} {x : n → ℝ} {ys zs : (m → ℝ) × (n → ℝ)}
    (h : IsLPCentralPoint P μ x ys) (hz : zs ∈ P.dualInterior) (hne : zs.2 ≠ ys.2) :
    lpDualBarrier P μ zs < lpDualBarrier P μ ys := by
  have hprod (j : n) : ys.2 j * x j = μ := (mul_comm _ _).trans (h.2.2.2 j)
  have hlog := mul_log_difference_lt_dotProduct_difference h.2.2.1 h.2.1.2 hz.2 hprod hne
  rw [dotProduct_comm zs.2 x, dotProduct_comm ys.2 x,
    ← LinearProgram.dualityGap_eq_dotProduct h.primalFeasible hz.1,
    ← LinearProgram.dualityGap_eq_dotProduct h.primalFeasible h.dualFeasible] at hlog
  unfold lpDualBarrier LinearProgram.dualityGap at *
  linarith only [hlog]

private theorem dualObjective_eq_of_slack_eq {P : LinearProgram m n}
    {x : n → ℝ} (hx : x ∈ P.primalFeasible) {ys zs : (m → ℝ) × (n → ℝ)}
    (hy : ys ∈ P.dualFeasible) (hz : zs ∈ P.dualFeasible) (he : ys.2 = zs.2) :
    P.dualObjective ys = P.dualObjective zs := by
  have hgap := LinearProgram.dualityGap_eq_dotProduct hx hy
  rw [he, ← LinearProgram.dualityGap_eq_dotProduct hx hz] at hgap
  unfold LinearProgram.dualityGap at hgap
  exact sub_right_injective hgap

/-- **Section 2.5.1** of [ye1997interior]. Under strict feasibility, a
strictly feasible primal point minimizes its logarithmic barrier problem
exactly when it belongs to the central path at that parameter. -/
theorem lpPrimalBarrier_isMinOn_iff {P : LinearProgram m n} {μ : ℝ}
    (hμ : 0 < μ) (hd : P.dualInterior.Nonempty) {x : n → ℝ} (hx : x ∈ P.primalInterior) :
    IsMinOn (lpPrimalBarrier P μ) P.primalInterior x ↔ ∃ ys, IsLPCentralPoint P μ x ys := by
  constructor
  · intro hmin
    obtain ⟨z, zs, hz⟩ := exists_isLPCentralPoint hμ ⟨x, hx⟩ hd
    have he : x = z := by
      by_contra hn
      exact (hz.primal_barrier_lt hx hn).not_ge (isMinOn_iff.mp hmin z hz.1)
    exact ⟨zs, he.symm ▸ hz⟩
  · rintro ⟨ys, h⟩
    refine isMinOn_iff.mpr fun z hz ↦ ?_
    rcases eq_or_ne z x with rfl | hne
    · rfl
    · exact (h.primal_barrier_lt hz hne).le

/-- **Section 2.5.1** of [ye1997interior]. Under strict feasibility, a
strictly feasible dual pair maximizes its logarithmic barrier problem
exactly when it belongs to the central path at that parameter. -/
theorem lpDualBarrier_isMaxOn_iff {P : LinearProgram m n} {μ : ℝ}
    (hμ : 0 < μ) (hp : P.primalInterior.Nonempty) {ys : (m → ℝ) × (n → ℝ)}
    (hy : ys ∈ P.dualInterior) :
    IsMaxOn (lpDualBarrier P μ) P.dualInterior ys ↔ ∃ x, IsLPCentralPoint P μ x ys := by
  constructor
  · intro hmax
    obtain ⟨x, zs, hx⟩ := exists_isLPCentralPoint hμ hp ⟨ys, hy⟩
    have he : ys.2 = zs.2 := by
      by_contra hn
      exact (hx.dual_barrier_lt hy hn).not_ge (isMaxOn_iff.mp hmax zs hx.2.1)
    exact ⟨x, hx.1, hy, hμ, fun j ↦ by rw [he]; exact hx.2.2.2 j⟩
  · rintro ⟨x, h⟩
    refine isMaxOn_iff.mpr fun zs hz ↦ ?_
    by_cases he : zs.2 = ys.2
    · unfold lpDualBarrier
      rw [dualObjective_eq_of_slack_eq h.primalFeasible hz.1 h.dualFeasible he, he]
    · exact (h.dual_barrier_lt hz he).le

end Ye
