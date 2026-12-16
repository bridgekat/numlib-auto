/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.Calculus
import Numlib.Analysis.InnerProductSpace.Monotonicity
import Numlib.Analysis.Variational.Inequality.Complementarity
import NumlibSurface.Texts.Ye.Chapter01.Section03

/-!
# Ye, Section 1.3.10: Nonlinear complementarity feasibility and gap

A nonlinear complementarity solution has zero pairing among nonnegative points of the
field graph. Monotonicity gives a nonnegative quadratic form for the Jacobian where it
exists. A strictly feasible monotone problem can have only degenerate complementary
solutions.
This is §1.3.10 of [ye1997interior].

## Main definitions

* `Ye.ncpFeasibleSet` is the set of nonnegative pairs on the field graph.
* `Ye.ncpGap` is the objective given by the pairing of the two vectors.

## Main results

* `Ye.nonlinearComplementaritySolution_iff_feasible_gap_zero` characterizes the solutions
  by feasibility and zero gap.
* `Ye.monotone_ncp_jacobian_quadratic_nonneg` gives the Jacobian quadratic-form bound.
* `Ye.monotone_ncp_strictlyFeasible_can_lack_strictComplementarity` gives the scalar example.

## Deviations from the source

* **§1.3.10, problem (MCP)** (typo). The printed display has lost its constraints. The library
  uses the graph and nonnegativity constraints. See `Ye.ncpFeasibleSet`.
* **§1.3.10, Jacobian** (reading). The claim assumes differentiability at the point and refers to
  the quadratic form of the Jacobian. See `Ye.monotone_ncp_jacobian_quadratic_nonneg`.
-/

open Complementarity Filter Matrix Set
open scoped BigOperators Matrix Topology

namespace Ye

section Optimization

variable {n : Type*}

/-- **Section 1.3.10** of [ye1997interior], feasibility. A feasible pair for the nonlinear
complementarity problem consists of nonnegative vectors $x$ and $s$ with $s=f(x)$.

**Typo.** The printed optimization display (MCP) has lost its constraints. They are the graph
equation and the coordinatewise nonnegativity of the preceding definition. -/
def ncpFeasibleSet (f : (n → ℝ) → n → ℝ) : Set ((n → ℝ) × (n → ℝ)) :=
  {p | p.2 = f p.1 ∧ 0 ≤ p.1 ∧ 0 ≤ p.2}

/-- Feasibility for the nonlinear complementarity problem is graph membership and
coordinatewise nonnegativity. -/
@[simp]
theorem mem_ncpFeasibleSet {f : (n → ℝ) → n → ℝ} {x s : n → ℝ} :
    (x, s) ∈ ncpFeasibleSet f ↔ s = f x ∧ 0 ≤ x ∧ 0 ≤ s :=
  Iff.rfl

variable [Fintype n]

/-- The objective of the optimization form of nonlinear complementarity is the pairing
$x^T s$ of the primal and slack vectors. -/
noncomputable def ncpGap (p : (n → ℝ) × (n → ℝ)) : ℝ :=
  p.1 ⬝ᵥ p.2

/-- The objective in the optimization form of nonlinear complementarity is nonnegative
on all feasible pairs. -/
theorem ncpGap_nonneg {f : (n → ℝ) → n → ℝ} {p : (n → ℝ) × (n → ℝ)}
    (hp : p ∈ ncpFeasibleSet f) : 0 ≤ ncpGap p :=
  Finset.sum_nonneg fun i _ ↦ mul_nonneg (hp.2.1 i) (hp.2.2 i)

/-- **Section 1.3.10** of [ye1997interior], optimization form. A pair solves the nonlinear
complementarity problem if and only if it is feasible and its objective $x^T s$ is zero. -/
theorem nonlinearComplementaritySolution_iff_feasible_gap_zero
    {f : (n → ℝ) → n → ℝ} {x s : n → ℝ} :
    NonlinearComplementaritySolution f x s ↔ (x, s) ∈ ncpFeasibleSet f ∧ ncpGap (x, s) = 0 := by
  constructor
  · rintro ⟨hs, hx, hslack, hprod⟩
    exact ⟨⟨hs, hx, hslack⟩, Finset.sum_eq_zero fun i _ ↦ hprod i⟩
  · rintro ⟨⟨hs, hx, hslack⟩, hgap⟩
    exact ⟨hs, hx, hslack, fun i ↦
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ mul_nonneg (hx j) (hslack j))).mp
        hgap i (Finset.mem_univ i)⟩

/-- **Section 1.3.10** of [ye1997interior], optimization form. When the complementarity
problem has a solution, its solutions are exactly the feasible global minimizers of $x^T s$. -/
theorem nonlinearComplementaritySolution_iff_isMinOn
    {f : (n → ℝ) → n → ℝ} {x s : n → ℝ}
    (hex : ∃ x' s', NonlinearComplementaritySolution f x' s') :
    NonlinearComplementaritySolution f x s ↔ (x, s) ∈ ncpFeasibleSet f ∧
      IsMinOn ncpGap (ncpFeasibleSet f) (x, s) := by
  rw [nonlinearComplementaritySolution_iff_feasible_gap_zero, isMinOn_iff]
  refine and_congr_right fun hp ↦ ⟨fun hzero _ hq ↦ ?_, fun hmin ↦ ?_⟩
  · rw [hzero]
    exact ncpGap_nonneg hq
  · obtain ⟨x', s', hsol⟩ := hex
    obtain ⟨hp', hzero⟩ := nonlinearComplementaritySolution_iff_feasible_gap_zero.mp hsol
    exact le_antisymm ((hmin (x', s') hp').trans_eq hzero) (ncpGap_nonneg hp)

end Optimization

/-- **Section 1.3.10** of [ye1997interior], Jacobian of a monotone field. If a field on
Euclidean space is monotone on the nonnegative orthant and differentiable at an orthant
point $x$, its derivative at $x$ has nonnegative quadratic form in every direction.
This includes boundary points where the derivative exists.

**Reading.** The field is assumed differentiable at the point in question. The
positive-semidefinite condition in the source means a nonnegative quadratic form,
as the Jacobian of a monotone field can be nonsymmetric. -/
theorem monotone_ncp_jacobian_quadratic_nonneg {n : Type*} [Fintype n]
    {F : EuclideanSpace ℝ n → EuclideanSpace ℝ n} {x : EuclideanSpace ℝ n}
    (hM : IsMonotoneOperatorOn F (nonnegOrthant n)) (hx : x ∈ nonnegOrthant n)
    (hd : DifferentiableAt ℝ F x) (v : EuclideanSpace ℝ n) :
    0 ≤ inner ℝ (fderiv ℝ F x v) v := by
  let p : EuclideanSpace ℝ n := WithLp.toLp 2 fun i ↦ max (v i) 0
  let q : EuclideanSpace ℝ n := WithLp.toLp 2 fun i ↦ max (-v i) 0
  have hpq : p - q = v := by
    ext i
    change max (v i) 0 - max (-v i) 0 = v i
    by_cases h : 0 ≤ v i
    · simp [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
    · have hn := le_of_not_ge h
      simp [max_eq_right hn, max_eq_left (neg_nonneg.mpr hn)]
  let X (t : ℝ) := x + t • p
  let Y (t : ℝ) := x + t • q
  have hDX : HasDerivAt X p 0 := by
    simpa only [X, id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const p).const_add x
  have hDY : HasDerivAt Y q 0 := by
    simpa only [Y, id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const q).const_add x
  have hx0 : X 0 = x := by simp [X]
  have hy0 : Y 0 = x := by simp [Y]
  have hFX : HasDerivAt (fun t ↦ F (X t)) (fderiv ℝ F x p) 0 :=
    (show HasFDerivAt F (fderiv ℝ F x) (X 0) from hx0.symm ▸ hd.hasFDerivAt).comp_hasDerivAt
      0 hDX
  have hFY : HasDerivAt (fun t ↦ F (Y t)) (fderiv ℝ F x q) 0 :=
    (show HasFDerivAt F (fderiv ℝ F x) (Y 0) from hy0.symm ▸ hd.hasFDerivAt).comp_hasDerivAt
      0 hDY
  let L : EuclideanSpace ℝ n →L[ℝ] ℝ := innerSL ℝ v
  have hG : HasDerivAt (fun t ↦ F (X t) - F (Y t)) (fderiv ℝ F x v) 0 := by
    have hdiff := hFX.sub hFY
    rw [← map_sub, hpq] at hdiff
    exact hdiff
  have hD := L.hasFDerivAt.comp_hasDerivAt 0 hG
  have hbound : 0 ≤ L (fderiv ℝ F x v) := by
    apply ge_of_tendsto hD.tendsto_slope_zero_right
    filter_upwards [eventually_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht
    have ht0 : 0 < t := ht
    have hX : X t ∈ nonnegOrthant n := fun i ↦ add_nonneg (hx i)
      (mul_nonneg ht0.le (le_max_right (v i) 0))
    have hY : Y t ∈ nonnegOrthant n := fun i ↦ add_nonneg (hx i)
      (mul_nonneg ht0.le (le_max_right (-v i) 0))
    have hdiff : X t - Y t = t • v := by
      dsimp only [X, Y]
      rw [add_sub_add_left_eq_sub, ← smul_sub, hpq]
    have hm := isMonotoneOperatorOn_iff.mp hM hX hY
    rw [hdiff, real_inner_smul_right] at hm
    have hv : 0 ≤ inner ℝ (F (X t) - F (Y t)) v := nonneg_of_mul_nonneg_right hm ht0
    simp only [Function.comp_apply, zero_add, hx0, hy0, sub_self, map_zero, sub_zero, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr ht0.le) (by simpa [L, real_inner_comm] using hv)
  simpa [L, real_inner_comm] using hbound


/-- **Section 1.3.10** of [ye1997interior], after Theorem 1.22. Strict feasibility
does not guarantee strict complementarity. The identity field in dimension one is continuous,
monotone and strictly feasible at $x=1$. Its only complementary pair is $(0,0)$. -/
theorem monotone_ncp_strictlyFeasible_can_lack_strictComplementarity :
    ∃ f : (Fin 1 → ℝ) → Fin 1 → ℝ,
      Continuous f ∧ (∀ x z, 0 ≤ x → 0 ≤ z → 0 ≤ (f x - f z) ⬝ᵥ (x - z)) ∧
        (∃ x, (∀ j, 0 < x j) ∧ ∀ j, 0 < f x j) ∧
        ¬ ∃ x s, NonlinearComplementaritySolution f x s ∧ ∀ j, 0 < x j + s j := by
  refine ⟨id, continuous_id, ?_, ⟨fun _ ↦ 1, fun _ ↦ one_pos, fun _ ↦ one_pos⟩, ?_⟩
  · intro x z _ _
    exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (x i - z i)
  · rintro ⟨x, s, ⟨hEq, _, _, hprod⟩, hpos⟩
    have hs : s = x := hEq
    have hz : x 0 = 0 := by
      have h := hprod (0 : Fin 1)
      rw [hs, ← pow_two] at h
      exact sq_eq_zero_iff.mp h
    simpa [hs, hz] using hpos (0 : Fin 1)

end Ye
