/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Nonlinear.Order
import NumlibSurface.Texts.Ye.Chapter07.Section03.Support

/-!
# Ye, Section 7.3.3: A monotone LCP without superlinear convergence

Proposition 7.13 of [ye1997interior] uses the scalar LCP with $M=1$ and $q=0$, which has no
strictly complementary solution. At a centered pair $x=s=u$ the predictor direction is
$-(u/2,u/2)$, so a step of length at most one keeps $x=s\ge u/2$, and the gap decreases at
most linearly.

## Main results

* `Ye.scalarLcp_predictor_corrector`: one predictor step of length $\theta\le1$ followed by a
  corrector gives $x=s=(1-\theta/2)u$.
* Proposition 7.13, `Ye.proposition_7_13`: the gap of such a scalar orbit does not converge
  superlinearly.

## Deviations from the source

* **Proposition 7.13** (reading). The algorithm on the instance is represented by the scalar
  recurrence $u_{k+1}=(1-\theta_k/2)u_k$ with $\theta_k\in[0,1]$. See `Ye.proposition_7_13`.
-/

open Filter Matrix Set
open scoped Matrix Topology

namespace Ye

/-- The scalar instance $M=1$, $q=0$ is monotone. -/
theorem scalarLcp_monotone (x : Unit → ℝ) :
    0 ≤ x ⬝ᵥ (1 : Matrix Unit Unit ℝ) *ᵥ x := by
  rw [one_mulVec, dotProduct, Fintype.sum_unique]
  exact mul_self_nonneg _

/-- The scalar instance has only the zero solution, so Assumption 7.1 fails. -/
theorem scalarLcp_not_assumption_7_1 : ¬ assumption_7_1 (1 : Matrix Unit Unit ℝ) 0 := by
  rintro ⟨x, s, h⟩
  have he := h.1.1.1
  rw [one_mulVec, add_zero] at he
  have hx := h.1.2 ()
  rw [he] at hx
  have hz := (mul_eq_zero.mp hx).elim id id
  have hne := h.2 ()
  rw [he, hz, zero_add] at hne
  exact (lt_irrefl 0) hne

/-- The scalar Newton direction has identical primal and slack displacements.
Its predictor halves the state at a full step, and its corrector vanishes at
the centered target. -/
theorem scalarLcp_direction_eq {u t : ℝ} (hu : 0 < u)
    {d : PrimalDualAnalyticNewtonDirections PEmpty Unit}
    (h : IsLCPNewtonDirection (1 : Matrix Unit Unit ℝ) (fun _ ↦ u) (fun _ ↦ u) t d) :
    d.primal () = (t - u ^ 2) / (2 * u) ∧ d.slack () = (t - u ^ 2) / (2 * u) := by
  have he : d.primal = d.slack := by simpa only [one_mulVec] using h.affine
  have hc := h.complementarity ()
  rw [← he] at hc
  refine ⟨(eq_div_iff (by positivity : 2 * u ≠ 0)).mpr ?_, ?_⟩
  · nlinarith only [hc]
  · rw [← he]
    exact (eq_div_iff (by positivity : 2 * u ≠ 0)).mpr (by nlinarith only [hc])

/-- Every strictly feasible scalar pair is perfectly centered. Along any
allowed predictor step in the scalar instance, the gap remains at least
one quarter of the preceding gap, and the corrector at the new mean does
not move. -/
theorem scalarLcp_predictor_corrector {u θ : ℝ} (hu : 0 < u) (hθ : θ ∈ Icc (0 : ℝ) 1)
    {d : PrimalDualAnalyticNewtonDirections PEmpty Unit}
    (hd : IsLCPNewtonDirection (1 : Matrix Unit Unit ℝ) (fun _ ↦ u) (fun _ ↦ u) 0 d) :
    let v := u + θ * d.primal ()
    let w := u + θ * d.slack ()
    0 < v ∧ v = w ∧ v = (1 - θ / 2) * u ∧ u / 2 ≤ v ∧
      pathFollowingMean (fun _ : Unit ↦ v) (fun _ ↦ w) = v ^ 2 ∧
      pathFollowingResidual (fun _ : Unit ↦ v) (fun _ ↦ w) = 0 ∧
      ∀ e : PrimalDualAnalyticNewtonDirections PEmpty Unit,
        IsLCPNewtonDirection (1 : Matrix Unit Unit ℝ) (fun _ ↦ v) (fun _ ↦ w) (v ^ 2) e →
        e.primal () = 0 ∧ e.slack () = 0 := by
  intro v w
  have hdiv : (0 - u ^ 2) / (2 * u) = -u / 2 := by
    field_simp [hu.ne']
    ring
  obtain ⟨hp, hs⟩ := scalarLcp_direction_eq hu hd
  rw [hdiv] at hp hs
  have hl : u / 2 ≤ v := by
    dsimp only [v]
    rw [hp]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hθ.2) hu.le]
  have hv : 0 < v := (by positivity : 0 < u / 2).trans_le hl
  have he : v = w := by dsimp only [v, w]; rw [hp, hs]
  have hm : pathFollowingMean (fun _ : Unit ↦ v) (fun _ ↦ w) = v ^ 2 := by
    rw [← he]
    simp [pathFollowingMean, dotProduct, pow_two]
  have hstep : v = (1 - θ / 2) * u := by
    dsimp only [v]
    rw [hp]
    ring
  refine ⟨hv, he, hstep, hl, hm, ?_, fun e hd' ↦ ?_⟩
  · funext j
    change v * w - pathFollowingMean (fun _ : Unit ↦ v) (fun _ ↦ w) = 0
    rw [hm, ← he, pow_two, sub_self]
  · rw [← he] at hd'
    simpa only [sub_self, zero_div] using scalarLcp_direction_eq hv hd'

/-- **Proposition 7.13** of [ye1997interior]. In the scalar monotone instance
without strict complementarity, a positive scalar orbit obtained by predictor
steps of length at most one does not converge Q-superlinearly in gap. The
same recurrence applies with a corrector because it is zero at each scalar
state.

**Reading.** The source states that the predictor–corrector or affine scaling algorithm has
no superlinear convergence on this instance. The statement represents the algorithm by its
recurrence $u_{k+1}=(1-\theta_k/2)u_k$ with $\theta_k\in[0,1]$, where $x=s=u_k$, which
`Ye.scalarLcp_predictor_corrector` derives from the Newton equations; the gap is $u_k^2$. -/
theorem proposition_7_13 (u θ : ℕ → ℝ) (hu : 0 < u 0)
    (hθ : ∀ k, θ k ∈ Icc (0 : ℝ) 1)
    (hstep : ∀ k, u (k + 1) = (1 - θ k / 2) * u k) :
    (∀ x, 0 ≤ x ⬝ᵥ (1 : Matrix Unit Unit ℝ) *ᵥ x) ∧
      ¬ assumption_7_1 (1 : Matrix Unit Unit ℝ) 0 ∧
      ¬ ConvergesSuperlinearly (fun k ↦ u k ^ 2) 0 := by
  refine ⟨scalarLcp_monotone, scalarLcp_not_assumption_7_1, ?_⟩
  have hf (k : ℕ) : (1 / 2 : ℝ) ≤ 1 - θ k / 2 := by linarith only [(hθ k).2]
  have hp (k : ℕ) : 0 < u k := by
    induction k with
    | zero => exact hu
    | succ k ih => rw [hstep]; exact mul_pos (by linarith only [hf k]) ih
  have hh (k : ℕ) : (1 / 4 : ℝ) * u k ^ 2 ≤ u (k + 1) ^ 2 := by
    have hh' := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (hf k) 2
    rw [hstep, mul_pow]
    simpa only [show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num] using
      mul_le_mul_of_nonneg_right hh' (sq_nonneg (u k))
  rintro ⟨c, hc, hc'⟩
  have hge (k : ℕ) : (1 / 4 : ℝ) ≤ c k := by
    have h := hc' k
    simp only [sub_zero, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (u (k + 1))),
      abs_of_nonneg (sq_nonneg (u k))] at h
    exact le_of_mul_le_mul_right ((hh k).trans h) (sq_pos_of_pos (hp k))
  have he := hc.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))
  obtain ⟨k, hk⟩ := he.exists
  exact hk.not_ge (hge k)

end Ye
