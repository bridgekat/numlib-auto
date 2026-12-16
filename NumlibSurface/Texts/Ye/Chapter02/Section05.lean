/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Matrix.Order
import Mathlib.Topology.Ultrafilter
import Numlib.Analysis.Convex.Function.WeightedLogPotential
import Numlib.Analysis.Variational.Inequality.Complementarity.InteriorPoint.ResidualRange
import NumlibSurface.Texts.Ye.Chapter01.Section03.Complementarity
import NumlibSurface.Texts.Ye.Chapter02.Section03

/-!
# Ye, Section 2.5: Central paths

Central points have common positive coordinate products on a strictly feasible pair. In LP,
feasibility relates the sum of the cross-complementarity gaps of any two central points to
their parameters, yielding a bounded path on each bounded parameter interval [ye1997interior].

## Main definitions

* `Ye.IsLPCentralPoint` specifies central points for linear programming.
* `Ye.lpCentralPathNeighborhood` defines a neighborhood of the LP central path.
* `Ye.IsLCPCentralPoint` specifies central points for linear complementarity.
* `Ye.IsMaximalLCPSolution` from Section 1.3.7 specifies solutions with maximal primal
  and slack supports.
* `Ye.IsPSPCentralPoint` specifies central points for semidefinite programming.

## Main results

* Theorem 2.16, `Ye.theorem_2_16`. Strict primal and dual feasibility give a unique central triple
  at each positive parameter when $A$ has full row rank.
* Theorem 2.17(i), `Ye.theorem_2_17_i`. The complementarity pairs are bounded on bounded
  parameter intervals.
* Theorem 2.17(ii), `Ye.theorem_2_17_ii`. The primal and dual objectives improve monotonically
  as the parameter decreases.
* Theorem 2.18(i), `Ye.theorem_2_18_i`. The neighborhoods are bounded at bounded gap.
* Theorem 2.18(ii), `Ye.theorem_2_18_ii_optimality` and `Ye.theorem_2_18_ii_coordinates`.
  Their limit points at zero gap are optimal, and each neighborhood point satisfies the
  coordinate lower bounds.
* Corollary 2.19, `Ye.corollary_2_19_existsUnique`, `Ye.corollary_2_19_i`, and
  `Ye.corollary_2_19_ii`. The monotone affine LCP central path exists, is unique and bounded
  on bounded parameter intervals, and converges to a maximal complementarity solution.
* `Ye.pspCentralPoint_iff_symmetric` gives the equivalent symmetric equation for semidefinite
  central points.

* `Ye.theorem_2_17_iii` proves convergence to the analytic centers of the LP optimal faces.
* `Ye.corollary_2_20_existsUnique` and `Ye.corollary_2_20_iii` give existence, uniqueness,
  and convergence for the semidefinite central path.

## Deviations from the source

* **Theorems 2.16 and 2.18(i)** (reading). The statements assume that $A$ has full row rank, for
  the uniqueness and boundedness of $y$. See `Ye.theorem_2_16` and `Ye.theorem_2_18_i`.
* **Theorem 2.17(ii)** (correction). The source prints strict monotonicity, which fails for a
  constant objective (`Ye.theorem_2_17_ii_counterexample`). The library proves non-strict
  monotonicity. See `Ye.theorem_2_17_ii`.
* **Theorem 2.18(ii)** (correction). The source allows any norm in $\mathcal N(\eta)$. The
  library assumes a residual measure that dominates negative coordinates; no counterexample is
  formalized. See `Ye.theorem_2_18_ii_coordinates`.
-/

open Filter Matrix Set
open scoped BigOperators Matrix MatrixOrder Topology

namespace Ye

variable {m n : Type*} [Fintype m] [Fintype n]

/-- **Equation (2.18)** of [ye1997interior]. The pair $(x,(y,s))$ is a **central point**
of the linear program $P$ at parameter $\mu$ if it is strictly feasible, $\mu>0$, and
$x_j s_j=\mu$ for every coordinate. -/
def IsLPCentralPoint (P : LinearProgram m n) (μ : ℝ) (x : n → ℝ)
    (ys : (m → ℝ) × (n → ℝ)) : Prop :=
  x ∈ P.primalInterior ∧ ys ∈ P.dualInterior ∧ 0 < μ ∧ ∀ j, x j * ys.2 j = μ

/-- The primal vector of an LP central point is feasible. -/
theorem IsLPCentralPoint.primalFeasible {P : LinearProgram m n} {μ : ℝ} {x : n → ℝ}
    {ys : (m → ℝ) × (n → ℝ)} (h : IsLPCentralPoint P μ x ys) : x ∈ P.primalFeasible :=
  h.1.1

/-- The dual pair of an LP central point is feasible. -/
theorem IsLPCentralPoint.dualFeasible {P : LinearProgram m n} {μ : ℝ} {x : n → ℝ}
    {ys : (m → ℝ) × (n → ℝ)} (h : IsLPCentralPoint P μ x ys) : ys ∈ P.dualFeasible :=
  h.2.1.1

/-- The complementarity gap of a central pair at $\mu$ is $n\mu$. -/
theorem IsLPCentralPoint.dotProduct_eq {P : LinearProgram m n} {μ : ℝ} {x : n → ℝ}
    {ys : (m → ℝ) × (n → ℝ)} (h : IsLPCentralPoint P μ x ys) :
    x ⬝ᵥ ys.2 = Fintype.card n * μ := by
  simp only [dotProduct, h.2.2.2, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- **Section 2.5.1** of [ye1997interior]. The LP **central-path neighborhood**
at radius $\eta$ consists of all strictly feasible triples with
$\|Xs-\mu e\|\leq\eta\mu$, where $\mu=(x^T s)/n$. This definition lets $\nu$ specify
the norm or the one-sided norm used to measure the residual. -/
noncomputable def lpCentralPathNeighborhood (P : LinearProgram m n) (η : ℝ)
    (ν : (n → ℝ) → ℝ) : Set ((n → ℝ) × ((m → ℝ) × (n → ℝ))) :=
  {p | p.1 ∈ P.primalInterior ∧ p.2 ∈ P.dualInterior ∧
    let μ : ℝ := (p.1 ⬝ᵥ p.2.2) / Fintype.card n
    ν (fun j ↦ p.1 j * p.2.2 j - μ) ≤ η * μ}

private theorem cross_dotProduct_eq {P : LinearProgram m n} {x x₀ : n → ℝ}
    {ys ys₀ : (m → ℝ) × (n → ℝ)} (hx : x ∈ P.primalFeasible)
    (hx₀ : x₀ ∈ P.primalFeasible) (hy : ys ∈ P.dualFeasible) (hy₀ : ys₀ ∈ P.dualFeasible) :
    x ⬝ᵥ ys₀.2 + x₀ ⬝ᵥ ys.2 = x ⬝ᵥ ys.2 + x₀ ⬝ᵥ ys₀.2 := by
  rw [← LinearProgram.dualityGap_eq_dotProduct hx hy₀,
    ← LinearProgram.dualityGap_eq_dotProduct hx₀ hy,
    ← LinearProgram.dualityGap_eq_dotProduct hx hy,
    ← LinearProgram.dualityGap_eq_dotProduct hx₀ hy₀]
  unfold LinearProgram.dualityGap
  ring

omit [Fintype m] in
/-- The primal feasible set of a linear program is closed. -/
theorem primalFeasible_isClosed (P : LinearProgram m n) : IsClosed P.primalFeasible := by
  have hA : Continuous (fun x : n → ℝ ↦ P.A *ᵥ x) := by
    apply continuous_pi
    intro i
    change Continuous (fun x : n → ℝ ↦ ∑ j, P.A i j * x j)
    fun_prop
  have hEq : IsClosed {x : n → ℝ | P.A *ᵥ x = P.b} := isClosed_eq hA continuous_const
  have hOrth : IsClosed {x : n → ℝ | 0 ≤ x} :=
    isClosed_le continuous_const continuous_id
  exact hEq.inter hOrth

omit [Fintype m] in
private theorem lp_primal_stationary {P : LinearProgram m n} {a x : n → ℝ}
    (hx : x ∈ P.primalInterior) (hmax : IsMaxOn (Real.weightedLogPotential a) P.primalInterior x)
    {d : n → ℝ} (hd : P.A *ᵥ d = 0) :
    (∑ j, (d j / x j - a j * d j)) = 0 := by
  obtain ⟨hAx, hxpos⟩ := P.mem_primalInterior.mp hx
  let g : ℝ → n → ℝ := fun t ↦ x + t • d
  have hpos : ∀ᶠ t : ℝ in 𝓝 0, ∀ j, 0 < g t j := by
    rw [eventually_all]
    intro j
    have hg : ContinuousAt (fun t : ℝ ↦ x j + t * d j) 0 := by fun_prop
    exact hg (Ioi_mem_nhds (by simpa using hxpos j))
  have hlocal : IsLocalMax (fun t ↦ Real.weightedLogPotential a (g t)) 0 := by
    filter_upwards [hpos] with t ht
    have hgt : g t ∈ P.primalInterior := P.mem_primalInterior.mpr
      ⟨by simp [g, mulVec_add, mulVec_smul, hAx, hd], ht⟩
    simpa [g] using hmax hgt
  have hderiv (j : n) : HasDerivAt
      (fun t ↦ Real.log (g t j) - a j * g t j) (d j / x j - a j * d j) 0 := by
    have hlin : HasDerivAt (fun t ↦ g t j) (d j) 0 := by
      simpa [g] using ((hasDerivAt_id (0 : ℝ)).mul_const (d j)).const_add (x j)
    have hg₀ : g 0 j ≠ 0 := by simpa [g] using (hxpos j).ne'
    have hg₀' : g 0 j = x j := by simp [g]
    change HasDerivAt ((fun t ↦ Real.log (g t j)) - fun t ↦ a j * g t j)
      (d j / x j - a j * d j) 0
    simpa only [hg₀'] using (hlin.log hg₀).sub (hlin.const_mul (a j))
  exact hlocal.hasDerivAt_eq_zero
    (HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦ hderiv j)

/-- Strict primal and dual feasibility give a central point at every positive
parameter, including for a constraint system with redundant rows. -/
theorem exists_isLPCentralPoint {P : LinearProgram m n} {μ : ℝ} (hμ : 0 < μ)
    (hp : P.primalInterior.Nonempty) (hd : P.dualInterior.Nonempty) :
    ∃ x ys, IsLPCentralPoint P μ x ys := by
  obtain ⟨x₀, hx₀⟩ := hp
  obtain ⟨ys₀, hys₀⟩ := hd
  obtain ⟨hdual, hs₀⟩ := P.mem_dualInterior.mp hys₀
  let a : n → ℝ := fun j ↦ ys₀.2 j / μ
  have ha (j : n) : 0 < a j := div_pos (hs₀ j) hμ
  have hS : ∀ x ∈ P.primalFeasible, ∀ j, 0 ≤ x j := fun _ hx ↦ (P.mem_primalFeasible.mp hx).2
  have hset : P.primalFeasible ∩ {x | ∀ j, 0 < x j} = P.primalInterior := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, P.mem_primalFeasible, P.mem_primalInterior]
    exact ⟨fun ⟨⟨hAx, _⟩, hpos⟩ ↦ ⟨hAx, hpos⟩,
      fun ⟨hAx, hpos⟩ ↦ ⟨⟨hAx, fun j ↦ (hpos j).le⟩, hpos⟩⟩
  obtain ⟨x, hx, hmax⟩ := Real.exists_isMaxOn_weightedLogPotential (primalFeasible_isClosed P)
    hS a ha hx₀.1 (P.mem_primalInterior.mp hx₀).2
  rw [hset] at hx hmax
  have hxpos := (P.mem_primalInterior.mp hx).2
  let s : n → ℝ := fun j ↦ μ / x j
  have hs (j : n) : 0 < s j := div_pos hμ (hxpos j)
  have horth (d : n → ℝ) (hAd : P.A *ᵥ d = 0) : (P.c - s) ⬝ᵥ d = 0 := by
    have hc : P.c ⬝ᵥ d = ys₀.2 ⬝ᵥ d := by
      rw [← hdual, add_dotProduct, dotProduct_comm (P.Aᵀ *ᵥ ys₀.1) d,
        dotProduct_transpose_mulVec, hAd, dotProduct_zero, zero_add]
    have hstat := lp_primal_stationary hx hmax hAd
    have hterm (j : n) :
        μ * (d j / x j - a j * d j) = s j * d j - ys₀.2 j * d j := by
      simp only [a, s]
      field_simp [hμ.ne', (hxpos j).ne']
    have hzero := congrArg (μ * ·) hstat
    rw [Finset.mul_sum, mul_zero, Finset.sum_congr rfl (fun j _ ↦ hterm j),
      Finset.sum_sub_distrib] at hzero
    rw [sub_dotProduct, hc]
    exact (sub_eq_zero.mp hzero).symm |> sub_eq_zero.mpr
  obtain ⟨y, hy⟩ := (linear_system_iff_theorem_1_8 P.Aᵀ (P.c - s)).mpr
    (fun d hd ↦ horth d (by simpa using hd))
  refine ⟨x, (y, s), hx, P.mem_dualInterior.mpr ⟨?_, hs⟩, hμ, fun j ↦ ?_⟩
  · exact (eq_sub_iff_add_eq.mp hy)
  · change x j * (μ / x j) = μ
    field_simp [(hxpos j).ne']

private theorem IsLPCentralPoint.eq_at_same_parameter {P : LinearProgram m n} {μ : ℝ}
    {x z : n → ℝ} {ys zs : (m → ℝ) × (n → ℝ)}
    (h : IsLPCentralPoint P μ x ys) (h' : IsLPCentralPoint P μ z zs)
    (hinj : Function.Injective (P.Aᵀ.mulVec)) : (x, ys) = (z, zs) := by
  classical
  have hx := (P.mem_primalInterior.mp h.1).2
  have hz := (P.mem_primalInterior.mp h'.1).2
  have hμ := h.2.2.1
  have hcross := cross_dotProduct_eq h.primalFeasible h'.primalFeasible
    h.dualFeasible h'.dualFeasible
  have hgap : (∑ j, (x j * zs.2 j + z j * ys.2 j - 2 * μ)) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    change x ⬝ᵥ zs.2 + z ⬝ᵥ ys.2 - _ = 0
    rw [hcross, h.dotProduct_eq, h'.dotProduct_eq]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  have hterm (j : n) : x j * zs.2 j + z j * ys.2 j - 2 * μ =
      μ * (x j - z j) ^ 2 / (x j * z j) := by
    have hs : ys.2 j = μ / x j := (eq_div_iff (hx j).ne').mpr (by
      rw [mul_comm]
      exact h.2.2.2 j)
    have hs' : zs.2 j = μ / z j := (eq_div_iff (hz j).ne').mpr (by
      rw [mul_comm]
      exact h'.2.2.2 j)
    rw [hs, hs']
    field_simp [(hx j).ne', (hz j).ne']
    ring
  rw [Finset.sum_congr rfl (fun j _ ↦ hterm j)] at hgap
  have hab : x = z := by
    ext j
    have hsingle := (Finset.sum_eq_zero_iff_of_nonneg (fun i (_ : i ∈ Finset.univ) ↦
      div_nonneg (mul_nonneg hμ.le (sq_nonneg _)) (mul_nonneg (hx i).le (hz i).le))).mp
        hgap j (Finset.mem_univ j)
    have hzero : (x j - z j) ^ 2 = 0 := by
      exact (mul_eq_zero.mp ((div_eq_zero_iff.mp hsingle).resolve_right
        (mul_ne_zero (hx j).ne' (hz j).ne'))).resolve_left hμ.ne'
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hzero)
  subst z
  have hs : ys.2 = zs.2 := by
    ext j
    have he := (h.2.2.2 j).trans (h'.2.2.2 j).symm
    exact (mul_right_inj' (hx j).ne').mp he
  have hm : P.Aᵀ *ᵥ ys.1 = P.Aᵀ *ᵥ zs.1 := by
    have hy := (P.mem_dualInterior.mp h.2.1).1
    have hz' := (P.mem_dualInterior.mp h'.2.1).1
    apply add_right_cancel (b := zs.2)
    rw [← hs] at hz'
    rw [← hs, hy, hz']
  exact Prod.ext rfl (Prod.ext (hinj hm) hs)

/-- **Theorem 2.16** of [ye1997interior]. A standard-form linear program with a strictly
feasible primal vector and a strictly feasible dual pair has a unique central triple
$(x,y,s)$ for every $\mu>0$ when $A$ has full row rank.

**Reading.** The source does not assume full row rank in the statement. Uniqueness of $y$
needs it, because adding a vector of $\ker A^T$ preserves the central equations; the statement
uses the full row rank assumption of the source's LP theory (Theorem 1.15).

The full row rank hypothesis is expressed by injectivity of $y\mapsto A^T y$. The primal barrier
minimizer and its dual slack exist for dependent rows. -/
theorem theorem_2_16 {P : LinearProgram m n} (hA : Function.Injective (P.Aᵀ.mulVec))
    (hp : P.primalInterior.Nonempty) (hd : P.dualInterior.Nonempty) {μ : ℝ} (hμ : 0 < μ) :
    ∃! p : (n → ℝ) × ((m → ℝ) × (n → ℝ)), IsLPCentralPoint P μ p.1 p.2 := by
  obtain ⟨x, ys, h⟩ := exists_isLPCentralPoint hμ hp hd
  exact ⟨(x, ys), h, fun p hp' ↦ hp'.eq_at_same_parameter h hA⟩

/-- **Theorem 2.17(i)** of [ye1997interior]. If the LP has a central point at $\mu_0>0$,
then all pairs $(x,s)$ coming from central points at parameters $0<\mu\leq\mu_0$ form a
bounded set. -/
theorem theorem_2_17_i {P : LinearProgram m n} {μ₀ : ℝ} {x₀ : n → ℝ}
    {ys₀ : (m → ℝ) × (n → ℝ)} (h₀ : IsLPCentralPoint P μ₀ x₀ ys₀) :
    Bornology.IsBounded {p : (n → ℝ) × (n → ℝ) |
      ∃ μ ≤ μ₀, ∃ y : m → ℝ, IsLPCentralPoint P μ p.1 (y, p.2)} := by
  classical
  let C : ℝ := 2 * Fintype.card n * μ₀
  let R : ℝ := (∑ j, C / ys₀.2 j) + ∑ j, C / x₀ j
  have hC : 0 ≤ C := by dsimp [C]; positivity [h₀.2.2.1]
  have hx₀ := (P.mem_primalInterior.mp h₀.1).2
  have hs₀ := (P.mem_dualInterior.mp h₀.2.1).2
  have hR : 0 ≤ R := add_nonneg (Finset.sum_nonneg fun j _ ↦ div_nonneg hC (hs₀ j).le)
    (Finset.sum_nonneg fun j _ ↦ div_nonneg hC (hx₀ j).le)
  refine (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨R, ?_⟩
  rintro ⟨x, s⟩ ⟨μ, hμ, y, h⟩
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff]
  have hx := (P.mem_primalInterior.mp h.1).2
  have hs := (P.mem_dualInterior.mp h.2.1).2
  have hcross := cross_dotProduct_eq h.primalFeasible h₀.primalFeasible
    h.dualFeasible h₀.dualFeasible
  simp only [h.dotProduct_eq, h₀.dotProduct_eq] at hcross
  have hgap : x ⬝ᵥ ys₀.2 + x₀ ⬝ᵥ s ≤ C := by
    rw [hcross]
    dsimp [C]
    nlinarith only [mul_le_mul_of_nonneg_left hμ (Nat.cast_nonneg' (α := ℝ) (Fintype.card n))]
  have nonneg₁ (j : n) : 0 ≤ x j * ys₀.2 j := mul_nonneg (hx j).le (hs₀ j).le
  have nonneg₂ (j : n) : 0 ≤ x₀ j * s j := mul_nonneg (hx₀ j).le (hs j).le
  constructor
  · refine (pi_norm_le_iff_of_nonneg hR).mpr fun j ↦ ?_
    rw [Real.norm_eq_abs, abs_of_pos (hx j)]
    have hle : x j * ys₀.2 j ≤ C :=
      (Finset.single_le_sum (fun k _ ↦ nonneg₁ k) (Finset.mem_univ j)).trans
        ((le_add_of_nonneg_right (Finset.sum_nonneg fun k _ ↦ nonneg₂ k)).trans hgap)
    exact ((le_div_iff₀ (hs₀ j)).mpr hle).trans
      ((Finset.single_le_sum (fun k _ ↦ div_nonneg hC (hs₀ k).le) (Finset.mem_univ j)).trans
        (le_add_of_nonneg_right (Finset.sum_nonneg fun k _ ↦ div_nonneg hC (hx₀ k).le)))
  · refine (pi_norm_le_iff_of_nonneg hR).mpr fun j ↦ ?_
    rw [Real.norm_eq_abs, abs_of_pos (hs j)]
    have hle : s j * x₀ j ≤ C := by
      rw [mul_comm]
      exact (Finset.single_le_sum (fun k _ ↦ nonneg₂ k) (Finset.mem_univ j)).trans
        ((le_add_of_nonneg_left (Finset.sum_nonneg fun k _ ↦ nonneg₁ k)).trans hgap)
    exact ((le_div_iff₀ (hx₀ j)).mpr hle).trans
      ((Finset.single_le_sum (fun k _ ↦ div_nonneg hC (hx₀ k).le) (Finset.mem_univ j)).trans
        (le_add_of_nonneg_left (Finset.sum_nonneg fun k _ ↦ div_nonneg hC (hs₀ k).le)))

private theorem IsLPCentralPoint.primal_potential_difference
    {P : LinearProgram m n} {μ : ℝ}
    {x z : n → ℝ} {ys : (m → ℝ) × (n → ℝ)} (h : IsLPCentralPoint P μ x ys)
    (hz : z ∈ P.primalInterior) :
    dualAnalyticPotential z - dualAnalyticPotential x ≤
      (P.primalObjective z - P.primalObjective x) / μ := by
  have hx := (P.mem_primalInterior.mp h.1).2
  have hz' := (P.mem_primalInterior.mp hz).2
  have ht (j : n) : z j / x j - 1 = (z j * ys.2 j - x j * ys.2 j) / μ := by
    rw [← h.2.2.2 j]
    have hs := (P.mem_dualInterior.mp h.2.1).2 j
    field_simp [(hx j).ne', hs.ne']
  have hobj : z ⬝ᵥ ys.2 - x ⬝ᵥ ys.2 = P.primalObjective z - P.primalObjective x := by
    rw [← LinearProgram.dualityGap_eq_dotProduct hz.1 h.dualFeasible,
      ← LinearProgram.dualityGap_eq_dotProduct h.primalFeasible h.dualFeasible]
    unfold LinearProgram.dualityGap
    ring
  have hsum : (∑ j, (z j / x j - 1)) =
      (P.primalObjective z - P.primalObjective x) / μ := by
    rw [Finset.sum_congr rfl (fun j _ ↦ ht j), ← Finset.sum_div, Finset.sum_sub_distrib]
    rw [← hobj]
    rfl
  exact (Real.sum_log_sub_sum_log_le_sum_div_sub_one hx hz').trans_eq hsum

private theorem IsLPCentralPoint.dual_potential_difference
    {P : LinearProgram m n} {μ : ℝ}
    {x : n → ℝ} {ys zs : (m → ℝ) × (n → ℝ)} (h : IsLPCentralPoint P μ x ys)
    (hz : zs ∈ P.dualInterior) :
    dualAnalyticPotential zs.2 - dualAnalyticPotential ys.2 ≤
      (P.dualObjective ys - P.dualObjective zs) / μ := by
  have hx := (P.mem_primalInterior.mp h.1).2
  have hs := (P.mem_dualInterior.mp h.2.1).2
  have hz' := (P.mem_dualInterior.mp hz).2
  have ht (j : n) : zs.2 j / ys.2 j - 1 = (x j * zs.2 j - x j * ys.2 j) / μ := by
    rw [← h.2.2.2 j]
    field_simp [(hx j).ne', (hs j).ne']
  have hobj : x ⬝ᵥ zs.2 - x ⬝ᵥ ys.2 = P.dualObjective ys - P.dualObjective zs := by
    rw [← LinearProgram.dualityGap_eq_dotProduct h.primalFeasible hz.1,
      ← LinearProgram.dualityGap_eq_dotProduct h.primalFeasible h.dualFeasible]
    unfold LinearProgram.dualityGap
    ring
  have hsum : (∑ j, (zs.2 j / ys.2 j - 1)) =
      (P.dualObjective ys - P.dualObjective zs) / μ := by
    rw [Finset.sum_congr rfl (fun j _ ↦ ht j), ← Finset.sum_div, Finset.sum_sub_distrib]
    rw [← hobj]
    rfl
  exact (Real.sum_log_sub_sum_log_le_sum_div_sub_one hs hz').trans_eq hsum

private theorem objective_order_of_potential_comparison {a A δ μ₁ μ₂ : ℝ}
    (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (hμ : μ₁ < μ₂)
    (h₁ : δ ≤ (A - a) / μ₁) (h₂ : -δ ≤ (a - A) / μ₂) : a ≤ A := by
  have h₁' := (le_div_iff₀ hμ₁).mp h₁
  have h₂' := (le_div_iff₀ hμ₂).mp h₂
  have hδ : 0 ≤ δ := by
    by_contra! hδ
    have := mul_pos_of_neg_of_neg hδ (sub_neg.mpr hμ)
    nlinarith only [h₁', h₂', this]
  have := mul_nonneg hδ hμ₁.le
  linarith

/-- **Theorem 2.17(ii)** of [ye1997interior]. Along the LP central path, as the parameter
decreases, the primal objective is nonincreasing and the dual objective is nondecreasing.

**Correction.** The source prints strict inequalities and leaves the proof as an exercise.
The statement has non-strict inequalities. Strictness needs an extra condition: the objective
can be constant on the primal feasible set, as for $A=(1)$, $b=1$ and $c=0$, see
`Ye.theorem_2_17_ii_counterexample`. -/
theorem theorem_2_17_ii {P : LinearProgram m n} {μ₁ μ₂ : ℝ} {x₁ x₂ : n → ℝ}
    {ys₁ ys₂ : (m → ℝ) × (n → ℝ)} (h₁ : IsLPCentralPoint P μ₁ x₁ ys₁)
    (h₂ : IsLPCentralPoint P μ₂ x₂ ys₂) (hμ : μ₁ < μ₂) :
    P.primalObjective x₁ ≤ P.primalObjective x₂ ∧
      P.dualObjective ys₂ ≤ P.dualObjective ys₁ := by
  have hμ₁ := h₁.2.2.1
  have hμ₂ := h₂.2.2.1
  refine ⟨objective_order_of_potential_comparison hμ₁ hμ₂ hμ
    (h₁.primal_potential_difference h₂.1) ?_,
    objective_order_of_potential_comparison hμ₁ hμ₂ hμ
      (h₁.dual_potential_difference h₂.2.1) ?_⟩
  · rw [neg_sub]
    exact h₂.primal_potential_difference h₁.1
  · rw [neg_sub]
    exact h₂.dual_potential_difference h₁.2.1

omit [Fintype m] in
/-- A bound on the dot product with a positive vector controls the norm of a nonnegative vector. -/
theorem norm_le_sum_div_of_dotProduct_le {u v : n → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hu : 0 ≤ u) (hv : ∀ j, 0 < v j) (hgap : u ⬝ᵥ v ≤ C) :
    ‖u‖ ≤ ∑ j, C / v j := by
  have hnonneg (j : n) : 0 ≤ C / v j := div_nonneg hC (hv j).le
  refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun j _ ↦ hnonneg j)).mpr fun j ↦ ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (hu j)]
  have hprod : u j * v j ≤ C :=
    (Finset.single_le_sum (fun i _ ↦ mul_nonneg (hu i) (hv i).le) (Finset.mem_univ j)).trans hgap
  exact ((le_div_iff₀ (hv j)).mpr hprod).trans
    (Finset.single_le_sum (fun i _ ↦ hnonneg i) (Finset.mem_univ j))

/-- A strictly feasible linear program with independent rows has bounded feasible gap sublevels. -/
theorem isBounded_lpGapSublevel {P : LinearProgram m n} {x₀ : n → ℝ}
    {ys₀ : (m → ℝ) × (n → ℝ)} (hx₀ : x₀ ∈ P.primalInterior) (hy₀ : ys₀ ∈ P.dualInterior)
    (hA : Function.Injective (P.Aᵀ.mulVec)) (D : ℝ) :
    Bornology.IsBounded {p : (n → ℝ) × ((m → ℝ) × (n → ℝ)) |
      p.1 ∈ P.primalFeasible ∧ p.2 ∈ P.dualFeasible ∧ p.1 ⬝ᵥ p.2.2 ≤ D} := by
  let C := max 0 (D + x₀ ⬝ᵥ ys₀.2)
  let Rx := ∑ j, C / ys₀.2 j
  let Rs := ∑ j, C / x₀ j
  have hC : 0 ≤ C := le_max_left _ _
  let L : (m → ℝ) →ₗ[ℝ] (n → ℝ) := P.Aᵀ.mulVecLin
  obtain ⟨K, -, hK⟩ := L.injective_iff_antilipschitz.mp hA
  let Ry : ℝ := K * (‖P.c‖ + Rs)
  refine (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨max Rx (max Ry Rs), ?_⟩
  rintro ⟨x, ys⟩ ⟨hx, hy, hgap⟩
  have hbound : x ⬝ᵥ ys₀.2 + x₀ ⬝ᵥ ys.2 ≤ C := by
    rw [cross_dotProduct_eq hx hx₀.1 hy hy₀.1]
    exact (add_le_add hgap (le_refl (x₀ ⬝ᵥ ys₀.2))).trans (le_max_right _ _)
  have hxnn := (P.mem_primalFeasible.mp hx).2
  have hsnn := (P.mem_dualFeasible.mp hy).2
  have hx₀pos := (P.mem_primalInterior.mp hx₀).2
  have hs₀pos := (P.mem_dualInterior.mp hy₀).2
  have hxgap : x ⬝ᵥ ys₀.2 ≤ C :=
    (le_add_of_nonneg_right (dotProduct_nonneg_of_nonneg (fun j ↦ (hx₀pos j).le) hsnn)).trans hbound
  have hsgap : ys.2 ⬝ᵥ x₀ ≤ C := by
    rw [dotProduct_comm]
    exact (le_add_of_nonneg_left
      (dotProduct_nonneg_of_nonneg hxnn (fun j ↦ (hs₀pos j).le))).trans hbound
  have hxle : ‖x‖ ≤ Rx := norm_le_sum_div_of_dotProduct_le hC hxnn hs₀pos hxgap
  have hsle : ‖ys.2‖ ≤ Rs := norm_le_sum_div_of_dotProduct_le hC hsnn hx₀pos hsgap
  have hyEq : L ys.1 = P.c - ys.2 := eq_sub_iff_add_eq.mpr (P.mem_dualFeasible.mp hy).1
  have hyle : ‖ys.1‖ ≤ Ry := by
    calc
      ‖ys.1‖ ≤ (K : ℝ) * ‖L ys.1‖ := ZeroHomClass.bound_of_antilipschitz L hK ys.1
      _ = (K : ℝ) * ‖P.c - ys.2‖ := by rw [hyEq]
      _ ≤ Ry := mul_le_mul_of_nonneg_left
        ((norm_sub_le _ _).trans (add_le_add (le_refl ‖P.c‖) hsle)) K.coe_nonneg
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Prod.norm_def]
  exact max_le_max hxle (max_le_max hyle hsle)

/-- **Theorem 2.18(i)** of [ye1997interior]. If a linear program has strictly feasible primal
and dual points and $A$ has full row rank, the part of its central-path neighborhood with
$x^T s\leq n\mu_0$ is bounded for any finite $\mu_0$.

**Reading.** The full row rank hypothesis is the standing assumption of the source's LP theory.
Without it, translations of $y$ along $\ker A^T$ make the set unbounded.

The bound holds for the entire feasible set at bounded gap. -/
theorem theorem_2_18_i {P : LinearProgram m n} (hA : Function.Injective (P.Aᵀ.mulVec))
    (hp : P.primalInterior.Nonempty) (hd : P.dualInterior.Nonempty)
    (η μ₀ : ℝ) (ν : (n → ℝ) → ℝ) :
    Bornology.IsBounded (lpCentralPathNeighborhood P η ν ∩
      {p | p.1 ⬝ᵥ p.2.2 ≤ Fintype.card n * μ₀}) := by
  obtain ⟨x₀, hx₀⟩ := hp
  obtain ⟨ys₀, hy₀⟩ := hd
  exact (isBounded_lpGapSublevel hx₀ hy₀ hA _).subset
    (fun _ hp' ↦ ⟨hp'.1.1.1, hp'.1.2.1.1, hp'.2⟩)

omit [Fintype n] in
/-- The dual feasible set of a linear program is closed. -/
theorem dualFeasible_isClosed (P : LinearProgram m n) : IsClosed P.dualFeasible := by
  have hA : Continuous (fun y : m → ℝ ↦ P.Aᵀ *ᵥ y) := by
    apply continuous_pi
    intro j
    change Continuous (fun y : m → ℝ ↦ ∑ i, P.A i j * y i)
    fun_prop
  exact (isClosed_eq ((hA.comp continuous_fst).add continuous_snd) continuous_const).inter
    (isClosed_le continuous_const continuous_snd)

/-- **Theorem 2.18(ii)** of [ye1997interior], optimality. A limit point of the central-path
neighborhood with zero complementarity gap is primal and dual optimal.

The closure and zero-gap condition describe in particular limits of convergent sequences in
the neighborhood whose complementarity parameter tends to zero. -/
theorem theorem_2_18_ii_optimality {P : LinearProgram m n} {η : ℝ} {ν : (n → ℝ) → ℝ}
    {x : n → ℝ} {ys : (m → ℝ) × (n → ℝ)}
    (hxys : (x, ys) ∈ closure (lpCentralPathNeighborhood P η ν)) (hgap : x ⬝ᵥ ys.2 = 0) :
    x ∈ P.primalOptimal ∧ ys ∈ P.dualOptimal := by
  have hsub : lpCentralPathNeighborhood P η ν ⊆ P.primalFeasible ×ˢ P.dualFeasible :=
    fun _ h ↦ ⟨h.1.1, h.2.1.1⟩
  obtain ⟨hx, hy⟩ :=
    ((primalFeasible_isClosed P).prod (dualFeasible_isClosed P)).closure_subset
      (closure_mono hsub hxys)
  have heq : P.primalObjective x = P.dualObjective ys := sub_eq_zero.mp
    ((LinearProgram.dualityGap_eq_dotProduct hx hy).trans hgap)
  exact ⟨(LinearProgram.strong_duality_theorem_1_12 x).mpr ⟨hx, ys, hy, heq⟩,
    ⟨hy, isMaxOn_iff.mpr fun z hz ↦ heq ▸ LinearProgram.weak_duality_theorem_1_11 hx hz⟩⟩

private theorem scaled_lower_of_gap_bound {N μ η u v uopt : ℝ}
    (hN : 0 < N) (hμ : 0 < μ) (hu : 0 ≤ u) (huopt : 0 ≤ uopt)
    (hcenter : (1 - η) * μ ≤ u * v) (hcross : uopt * v ≤ N * μ) :
    (1 - η) * uopt / N ≤ u := by
  rw [div_le_iff₀ hN]
  apply le_of_mul_le_mul_right _ hμ
  calc
    (1 - η) * uopt * μ = uopt * ((1 - η) * μ) := by ring
    _ ≤ uopt * (u * v) := mul_le_mul_of_nonneg_left hcenter huopt
    _ = u * (uopt * v) := by ring
    _ ≤ u * (N * μ) := mul_le_mul_of_nonneg_left hcross hu
    _ = u * N * μ := by ring

/-- **Theorem 2.18(ii)** of [ye1997interior], coordinate bounds. In positive dimension,
if the residual measure controls negative coordinates and the neighborhood parameter
satisfies $0<\eta<1$, then at any neighborhood point $(x,y,s)$ and any optimal pair
$(x^*,y^*,s^*)$,
$$x_j\geq(1-\eta)x_j^*/n,\qquad s_j\geq(1-\eta)s_j^*/n.$$
This gives the source's bounds on the respective supports of the optimal faces.

**Correction.** The source allows the neighborhood $\mathcal N(\eta)$ to be defined with any
norm. The statement assumes that the residual measure $\nu$ satisfies $-v_j \le \nu(v)$ for all
$v$ and $j$. This holds for every $p$-norm and for the source's one-sided measure
$\|v\|_{-\infty}$, but not for a small multiple of a norm. The printed proof does not establish
the bounds for an arbitrary norm; no counterexample is formalized. -/
theorem theorem_2_18_ii_coordinates [Nonempty n] {P : LinearProgram m n} {η : ℝ}
    {ν : (n → ℝ) → ℝ} (_hη : η ∈ Set.Ioo 0 1) (hν : ∀ v j, -v j ≤ ν v)
    {x xopt : n → ℝ} {ys ysopt : (m → ℝ) × (n → ℝ)}
    (hpoint : (x, ys) ∈ lpCentralPathNeighborhood P η ν)
    (hxopt : xopt ∈ P.primalOptimal) (hyopt : ysopt ∈ P.dualOptimal) (j : n) :
    (1 - η) * xopt j / Fintype.card n ≤ x j ∧
      (1 - η) * ysopt.2 j / Fintype.card n ≤ ys.2 j := by
  let N : ℝ := Fintype.card n
  let μ : ℝ := (x ⬝ᵥ ys.2) / N
  have hN : 0 < N := by
    change 0 < (Fintype.card n : ℝ)
    positivity
  obtain ⟨hx, hy, hprox⟩ := hpoint
  have hxpos := (P.mem_primalInterior.mp hx).2
  have hspos := (P.mem_dualInterior.mp hy).2
  have hμ : 0 < μ := div_pos
    (Finset.sum_pos (fun i _ ↦ mul_pos (hxpos i) (hspos i)) Finset.univ_nonempty) hN
  have hμEq : x ⬝ᵥ ys.2 = N * μ := by simp [μ, mul_div_cancel₀ _ hN.ne']
  have hc (i : n) : (1 - η) * μ ≤ x i * ys.2 i := by
    have := (hν (fun k ↦ x k * ys.2 k - μ) i).trans hprox
    linarith only [this]
  obtain ⟨z, hz, hzys, hzy, heq⟩ := LinearProgram.lp_duality_theorem_1_13
    (P := P) ⟨x, hx.1⟩ ⟨ys, hy.1⟩
  have hpri : P.primalObjective xopt = P.primalObjective z := le_antisymm
    (isMinOn_iff.mp hxopt.2 _ hz.1) (isMinOn_iff.mp hz.2 _ hxopt.1)
  have hdual : P.dualObjective ysopt = P.dualObjective hzys := le_antisymm
    (isMaxOn_iff.mp hzy.2 _ hyopt.1) (isMaxOn_iff.mp hyopt.2 _ hzy.1)
  have hoptGap : xopt ⬝ᵥ ysopt.2 = 0 := by
    rw [← LinearProgram.dualityGap_eq_dotProduct hxopt.1 hyopt.1, LinearProgram.dualityGap,
      hpri, hdual, heq, sub_self]
  have hcross := cross_dotProduct_eq hx.1 hxopt.1 hy.1 hyopt.1
  rw [hoptGap, add_zero, hμEq] at hcross
  have hxoptnn := (P.mem_primalFeasible.mp hxopt.1).2
  have hsoptnn := (P.mem_dualFeasible.mp hyopt.1).2
  have hleft (i : n) : 0 ≤ x i * ysopt.2 i := mul_nonneg (hxpos i).le (hsoptnn i)
  have hright (i : n) : 0 ≤ xopt i * ys.2 i := mul_nonneg (hxoptnn i) (hspos i).le
  have hb₁ : xopt j * ys.2 j ≤ N * μ :=
    (Finset.single_le_sum (fun i _ ↦ hright i) (Finset.mem_univ j)).trans
      ((le_add_of_nonneg_left (Finset.sum_nonneg fun i _ ↦ hleft i)).trans_eq hcross)
  have hb₂ : ysopt.2 j * x j ≤ N * μ := by
    rw [mul_comm]
    exact (Finset.single_le_sum (fun i _ ↦ hleft i) (Finset.mem_univ j)).trans
      ((le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦ hright i)).trans_eq hcross)
  exact ⟨scaled_lower_of_gap_bound hN hμ (hxpos j).le (hxoptnn j) (hc j) hb₁,
    scaled_lower_of_gap_bound hN hμ (hspos j).le (hsoptnn j) (by simpa [mul_comm] using hc j) hb₂⟩

omit [Fintype m] in
/-- **Section 2.5.2** of [ye1997interior]. A **central point** for linear complementarity
data $(M,q)$ at parameter $\mu$ is a strictly positive feasible pair satisfying
$x_j s_j=\mu$ for every coordinate, with $\mu>0$. -/
def IsLCPCentralPoint (M : Matrix n n ℝ) (q : n → ℝ) (μ : ℝ) (x s : n → ℝ) : Prop :=
  LinearComplementarityFeasible M q x s ∧ (∀ j, 0 < x j) ∧ (∀ j, 0 < s j) ∧
    0 < μ ∧ ∀ j, x j * s j = μ

open Complementarity Complementarity.InteriorPoint in
omit [Fintype m] in
/-- **Corollary 2.19** of [ye1997interior], existence and uniqueness. Let $M$ be a real
square matrix with $d^TMd\geq0$ for every $d$, and suppose the system $s=Mx+q$ has a feasible
pair with $x>0$ and $s>0$. Then at each $\mu>0$ there is a unique central pair
$(x,s)$ satisfying at every coordinate $x_j s_j=\mu$. -/
theorem corollary_2_19_existsUnique {M : Matrix n n ℝ} {q : n → ℝ}
    (hM : ∀ d, 0 ≤ d ⬝ᵥ M *ᵥ d)
    (hfeas : ∃ x₀ s₀, LinearComplementarityFeasible M q x₀ s₀ ∧
      (∀ j, 0 < x₀ j) ∧ ∀ j, 0 < s₀ j) {μ : ℝ} (hμ : 0 < μ) :
    ∃! p : (n → ℝ) × (n → ℝ), IsLCPCentralPoint M q μ p.1 p.2 := by
  let e := EuclideanSpace.equiv (𝕜 := ℝ) (ι := n)
  let f : EuclideanSpace ℝ n → EuclideanSpace ℝ n := fun x ↦ e.symm (M *ᵥ e x + q)
  let c : EuclideanSpace ℝ n := e.symm (fun _ ↦ μ)
  obtain ⟨x₀, s₀, hfeas, hx₀, hs₀⟩ := hfeas
  have hcont : Continuous f := by
    have hlin : Continuous (fun x : n → ℝ ↦ M *ᵥ x + q) := by
      apply continuous_pi
      intro j
      change Continuous (fun x : n → ℝ ↦ (∑ i, M j i * x i) + q j)
      fun_prop
    exact e.symm.continuous.comp (hlin.comp e.continuous)
  have hmono (x y : EuclideanSpace ℝ n) :
      0 ≤ inner ℝ (x - y) (f x - f y) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    exact lcpAffine_monotone q hM (e x) (e y)
  have hc : c ∈ interior (nonnegOrthant n) :=
    mem_interior_nonnegOrthant_iff.mpr fun _ ↦ hμ
  have hp₀ : (e.symm x₀, e.symm s₀) ∈ positivePairs n :=
    ⟨mem_interior_nonnegOrthant_iff.mpr hx₀, mem_interior_nonnegOrthant_iff.mpr hs₀⟩
  have hr₀ : (e.symm s₀) - f (e.symm x₀) = 0 := by
    change e.symm s₀ - e.symm (M *ᵥ e (e.symm x₀) + q) = 0
    rw [e.apply_symm_apply, ← hfeas.1, sub_self]
  have hrange : (c, (0 : EuclideanSpace ℝ n)) ∈ residualMap f '' positivePairs n := by
    rw [image_residualMap_eq hcont.continuousOn (fun x _ y _ ↦ hmono x y)]
    exact ⟨hc, (e.symm x₀, e.symm s₀), hp₀, hr₀⟩
  obtain ⟨⟨x, s⟩, hpos, he⟩ := hrange
  have hx := mem_interior_nonnegOrthant_iff.mp hpos.1
  have hs := mem_interior_nonnegOrthant_iff.mp hpos.2
  have hprod : coordProduct x s = c := congrArg Prod.fst he
  have hg : s = f x := sub_eq_zero.mp (congrArg Prod.snd he)
  have hsf : e s = M *ᵥ e x + q := by
    rw [hg]
    exact e.apply_symm_apply _
  refine ⟨(e x, e s), ⟨⟨hsf, fun j ↦ (hx j).le, fun j ↦ (hs j).le⟩, hx, hs, hμ,
    fun j ↦ congrArg (fun a : EuclideanSpace ℝ n ↦ a j) hprod⟩, ?_⟩
  rintro ⟨z, t⟩ ⟨⟨ht, _, _⟩, hz, htpos, _, hzc⟩
  have hpos' : (e.symm z, e.symm t) ∈ positivePairs n :=
    ⟨mem_interior_nonnegOrthant_iff.mpr hz, mem_interior_nonnegOrthant_iff.mpr htpos⟩
  have hprod' : coordProduct (e.symm z) (e.symm t) = c := PiLp.ext hzc
  have hteq : f (e.symm z) = e.symm t := by
    change t = M *ᵥ z + q at ht
    change e.symm (M *ᵥ e (e.symm z) + q) = e.symm t
    rw [e.apply_symm_apply, ht]
  have hpair := hmono (e.symm z) x
  rw [hteq, ← hg] at hpair
  obtain ⟨hzEq, htEq⟩ := eq_of_coordProduct_eq_of_nonneg_inner_sub hpos' hpos
    (hprod'.trans hprod.symm) hpair
  exact Prod.ext (by rw [← hzEq, e.apply_symm_apply]) (by rw [← htEq, e.apply_symm_apply])

omit [Fintype m] in
/-- **Corollary 2.19(i)** of [ye1997interior]. Under monotonicity and strict feasibility, all
central pairs of the linear complementarity problem at parameters $0<\mu\leq\mu_0$ are bounded. -/
theorem corollary_2_19_i {M : Matrix n n ℝ} {q : n → ℝ}
    (hM : ∀ d, 0 ≤ d ⬝ᵥ M *ᵥ d) {x₀ s₀ : n → ℝ}
    (hfeas : LinearComplementarityFeasible M q x₀ s₀)
    (hx₀ : ∀ j, 0 < x₀ j) (hs₀ : ∀ j, 0 < s₀ j) (μ₀ : ℝ) :
    Bornology.IsBounded {p : (n → ℝ) × (n → ℝ) |
      ∃ μ ≤ μ₀, IsLCPCentralPoint M q μ p.1 p.2} := by
  let C : ℝ := max 0 (x₀ ⬝ᵥ s₀ + Fintype.card n * μ₀)
  have hC : 0 ≤ C := le_max_left _ _
  let Rx := ∑ j, C / s₀ j
  let Rs := ∑ j, C / x₀ j
  refine (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨max Rx Rs, ?_⟩
  rintro ⟨x, s⟩ ⟨μ, hμ, h⟩
  obtain ⟨⟨he, hxnn, hsnn⟩, hx, hs, hμpos, hc⟩ := h
  have hsum : x ⬝ᵥ s = Fintype.card n * μ := by
    simp only [dotProduct, hc, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hm := lcp_cross_dotProduct_le hM (show LinearComplementarityFeasible M q x s from
    ⟨he, hxnn, hsnn⟩) hfeas
  rw [hsum] at hm
  have hcross : x ⬝ᵥ s₀ + x₀ ⬝ᵥ s ≤ C := by
    have hle := mul_le_mul_of_nonneg_left hμ (Nat.cast_nonneg' (α := ℝ) (Fintype.card n))
    exact (by linarith only [hm, hle] :
      x ⬝ᵥ s₀ + x₀ ⬝ᵥ s ≤ x₀ ⬝ᵥ s₀ + Fintype.card n * μ₀).trans (le_max_right _ _)
  have hxgap := (le_add_of_nonneg_right
    (dotProduct_nonneg_of_nonneg (fun j ↦ (hx₀ j).le) hsnn)).trans hcross
  have hsgap : s ⬝ᵥ x₀ ≤ C := by
    rw [dotProduct_comm]
    exact (le_add_of_nonneg_left
      (dotProduct_nonneg_of_nonneg hxnn (fun j ↦ (hs₀ j).le))).trans hcross
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
  exact max_le_max (norm_le_sum_div_of_dotProduct_le hC hxnn hs₀ hxgap)
    (norm_le_sum_div_of_dotProduct_le hC hsnn hx₀ hsgap)

omit [Fintype m] in
private theorem lcpSolution_coords_le_of_central {M : Matrix n n ℝ} {q x s z t : n → ℝ}
    (hM : ∀ d, 0 ≤ d ⬝ᵥ M *ᵥ d) {μ : ℝ}
    (h : IsLCPCentralPoint M q μ x s) (h' : LinearComplementaritySolution M q z t)
    (j : n) : z j ≤ Fintype.card n * x j ∧ t j ≤ Fintype.card n * s j := by
  have hsum : x ⬝ᵥ s = Fintype.card n * μ := by
    simp only [dotProduct, h.2.2.2.2, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcross := lcp_cross_dotProduct_le hM h.1 h'.1
  rw [hsum, lcpSolution_dotProduct_eq_zero h', add_zero] at hcross
  have hleft (i : n) : 0 ≤ x i * t i := mul_nonneg (h.2.1 i).le (h'.1.2.2 i)
  have hright (i : n) : 0 ≤ z i * s i := mul_nonneg (h'.1.2.1 i) (h.2.2.1 i).le
  have hz : z j * s j ≤ Fintype.card n * μ :=
    (Finset.single_le_sum (fun i _ ↦ hright i) (Finset.mem_univ j)).trans
      ((le_add_of_nonneg_left (Finset.sum_nonneg fun i _ ↦ hleft i)).trans hcross)
  have ht : x j * t j ≤ Fintype.card n * μ :=
    (Finset.single_le_sum (fun i _ ↦ hleft i) (Finset.mem_univ j)).trans
      ((le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦ hright i)).trans hcross)
  rw [← h.2.2.2.2 j, ← mul_assoc] at hz
  rw [← h.2.2.2.2 j, mul_left_comm] at ht
  exact ⟨le_of_mul_le_mul_right hz (h.2.2.1 j), le_of_mul_le_mul_left ht (h.2.1 j)⟩

omit [Fintype m] [Fintype n] in
private theorem lcpCentralPath_frequently_positive :
    ∀ᶠ μ : ℝ in 𝓝[>] (0 : ℝ), 0 < μ := self_mem_nhdsWithin

omit [Fintype m] in
private theorem lcpCentralPath_cluster_maximal {M : Matrix n n ℝ} {q : n → ℝ}
    (hM : ∀ d, 0 ≤ d ⬝ᵥ M *ᵥ d) {p : ℝ → (n → ℝ) × (n → ℝ)}
    (hp : ∀ μ > 0, IsLCPCentralPoint M q μ (p μ).1 (p μ).2)
    {a : (n → ℝ) × (n → ℝ)} (ha : MapClusterPt a (𝓝[>] (0 : ℝ)) p) :
    IsMaximalLCPSolution M q a.1 a.2 := by
  obtain ⟨U, hU, hlim⟩ := mapClusterPt_iff_ultrafilter.mp ha
  have hcent : ∀ᶠ μ : ℝ in (U : Filter ℝ), IsLCPCentralPoint M q μ (p μ).1 (p μ).2 :=
    hU (lcpCentralPath_frequently_positive.mono hp)
  have hμlim : Tendsto (fun μ : ℝ ↦ μ) (U : Filter ℝ) (𝓝 0) :=
    (tendsto_id.mono_left hU).mono_right nhdsWithin_le_nhds
  have hlin : Continuous (fun x : n → ℝ ↦ M *ᵥ x + q) := by
    apply continuous_pi
    intro j
    change Continuous (fun x : n → ℝ ↦ (∑ i, M j i * x i) + q j)
    fun_prop
  have hlimx : Tendsto (fun μ ↦ (p μ).1) (U : Filter ℝ) (𝓝 a.1) :=
    continuousAt_fst.tendsto.comp hlim
  have hlims : Tendsto (fun μ ↦ (p μ).2) (U : Filter ℝ) (𝓝 a.2) :=
    continuousAt_snd.tendsto.comp hlim
  have hgraph : a.2 = M *ᵥ a.1 + q :=
    tendsto_nhds_unique_of_eventuallyEq hlims (hlin.continuousAt.tendsto.comp hlimx)
      (hcent.mono fun μ h ↦ h.1.1)
  have hxc (j : n) : Tendsto (fun μ ↦ (p μ).1 j) (U : Filter ℝ) (𝓝 (a.1 j)) :=
    (continuous_apply j).continuousAt.tendsto.comp hlimx
  have hsc (j : n) : Tendsto (fun μ ↦ (p μ).2 j) (U : Filter ℝ) (𝓝 (a.2 j)) :=
    (continuous_apply j).continuousAt.tendsto.comp hlims
  refine ⟨⟨⟨hgraph, fun j ↦ ?_, fun j ↦ ?_⟩, fun j ↦ ?_⟩, fun z t h ↦ ?_⟩
  · exact ge_of_tendsto (hxc j) (hcent.mono fun μ h ↦ (h.2.1 j).le)
  · exact ge_of_tendsto (hsc j) (hcent.mono fun μ h ↦ (h.2.2.1 j).le)
  · exact tendsto_nhds_unique_of_eventuallyEq ((hxc j).mul (hsc j)) hμlim
      (hcent.mono fun μ h ↦ h.2.2.2.2 j)
  · constructor
    · intro j hj
      have hh := ge_of_tendsto ((hxc j).const_mul (Fintype.card n : ℝ))
        (hcent.mono fun _ hμ ↦ (lcpSolution_coords_le_of_central hM hμ h j).1)
      exact pos_of_mul_pos_right (hj.trans_le hh) (Nat.cast_nonneg _)
    · intro j hj
      have hh := ge_of_tendsto ((hsc j).const_mul (Fintype.card n : ℝ))
        (hcent.mono fun _ hμ ↦ (lcpSolution_coords_le_of_central hM hμ h j).2)
      exact pos_of_mul_pos_right (hj.trans_le hh) (Nat.cast_nonneg _)

omit [Fintype m] in
private theorem lcpSolution_sub_sum_eq_zero {M : Matrix n n ℝ} {q : n → ℝ}
    (hM : ∀ d, 0 ≤ d ⬝ᵥ M *ᵥ d) {a b : (n → ℝ) × (n → ℝ)}
    (ha : LinearComplementaritySolution M q a.1 a.2)
    (hb : LinearComplementaritySolution M q b.1 b.2) {x s : n → ℝ}
    (h : LinearComplementarityFeasible M q x s) :
    (a.1 - b.1) ⬝ᵥ s + x ⬝ᵥ (a.2 - b.2) = 0 := by
  obtain ⟨hz₁, hz₂⟩ := lcpSolution_cross_zero hM ha hb
  let d := a.1 - b.1
  have hd : M *ᵥ d = a.2 - b.2 := by
    dsimp only [d]
    rw [mulVec_sub, ha.1.1, hb.1.1, add_sub_add_right_eq_sub]
  have hquad : d ⬝ᵥ M *ᵥ d = 0 := by
    rw [hd]
    dsimp only [d]
    rw [sub_dotProduct, dotProduct_sub, dotProduct_sub,
      lcpSolution_dotProduct_eq_zero ha, lcpSolution_dotProduct_eq_zero hb, hz₁, hz₂]
    ring
  have hsymm (u : n → ℝ) : u ⬝ᵥ (M + Mᵀ) *ᵥ u = 2 * (u ⬝ᵥ M *ᵥ u) := by
    rw [add_mulVec, dotProduct_add, dotProduct_transpose_mulVec]
    ring
  have hP : (M + Mᵀ).PosSemidef := Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (by simp [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, add_comm])
    (fun u ↦ by
      rw [star_trivial, hsymm]
      positivity [hM u])
  have hker : (M + Mᵀ) *ᵥ d = 0 :=
    hP.dotProduct_mulVec_zero_iff.mp (by rw [star_trivial, hsymm, hquad, mul_zero])
  have hv (u : n → ℝ) : d ⬝ᵥ M *ᵥ u + u ⬝ᵥ (a.2 - b.2) = 0 := by
    rw [← hd, ← dotProduct_transpose_mulVec M u d, ← dotProduct_add,
      add_comm (Mᵀ *ᵥ d) (M *ᵥ d), ← add_mulVec, hker, dotProduct_zero]
  have hq : d ⬝ᵥ q = 0 := by
    have hzero : d ⬝ᵥ a.2 + a.1 ⬝ᵥ (a.2 - b.2) = 0 := by
      dsimp only [d]
      rw [sub_dotProduct, dotProduct_sub, lcpSolution_dotProduct_eq_zero ha, hz₁, hz₂]
      ring
    have hdot : d ⬝ᵥ a.2 = d ⬝ᵥ M *ᵥ a.1 + d ⬝ᵥ q := by rw [ha.1.1, dotProduct_add]
    rw [hdot] at hzero
    linarith only [hzero, hv a.1]
  change d ⬝ᵥ s + _ = _
  rw [h.1, dotProduct_add, hq, add_zero]
  exact hv x

omit [Fintype m] in
private theorem tendsto_finset_sum_diff_div {α : Type*} {l : Filter α} {X : α → n → ℝ}
    {a b z : n → ℝ} (hX : Tendsto X l (𝓝 z))
    (hz : ∀ j, a j ≠ b j → z j ≠ 0) :
    Tendsto (fun t ↦ ∑ j, (a j - b j) / X t j) l (𝓝 (∑ j, (a j - b j) / z j)) := by
  refine tendsto_finsetSum Finset.univ fun j _ ↦ ?_
  by_cases he : a j = b j
  · simpa only [he, sub_self, zero_div] using
      (tendsto_const_nhds : Tendsto (fun _ : α ↦ (0 : ℝ)) l (𝓝 0))
  · exact tendsto_const_nhds.div ((continuous_apply j).continuousAt.tendsto.comp hX) (hz j he)

omit [Fintype m] in
private theorem lcpCentralPath_cluster_unique {M : Matrix n n ℝ} {q : n → ℝ}
    (hM : ∀ d, 0 ≤ d ⬝ᵥ M *ᵥ d) {p : ℝ → (n → ℝ) × (n → ℝ)}
    (hp : ∀ μ > 0, IsLCPCentralPoint M q μ (p μ).1 (p μ).2)
    {a b : (n → ℝ) × (n → ℝ)}
    (ha : MapClusterPt a (𝓝[>] (0 : ℝ)) p) (hb : MapClusterPt b (𝓝[>] (0 : ℝ)) p) :
    a = b := by
  have haMax := lcpCentralPath_cluster_maximal hM hp ha
  have hbMax := lcpCentralPath_cluster_maximal hM hp hb
  have hpos {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (h₁ : 0 < u → 0 < v)
      (h₂ : 0 < v → 0 < u) (hne : u ≠ v) : 0 < u ∧ 0 < v := by
    rcases lt_or_gt_of_ne hne with huv | hvu
    · exact ⟨h₂ (hu.trans_lt huv), hu.trans_lt huv⟩
    · exact ⟨hv.trans_lt hvu, h₁ (hv.trans_lt hvu)⟩
  have hxpos (j : n) (hj : a.1 j ≠ b.1 j) : 0 < a.1 j ∧ 0 < b.1 j :=
    hpos (haMax.1.1.2.1 j) (hbMax.1.1.2.1 j)
      ((hbMax.2 _ _ haMax.1).1 j) ((haMax.2 _ _ hbMax.1).1 j) hj
  have hspos (j : n) (hj : a.2 j ≠ b.2 j) : 0 < a.2 j ∧ 0 < b.2 j :=
    hpos (haMax.1.1.2.2 j) (hbMax.1.1.2.2 j)
      ((hbMax.2 _ _ haMax.1).2 j) ((haMax.2 _ _ hbMax.1).2 j) hj
  let G : (n → ℝ) × (n → ℝ) → ℝ := fun z ↦
    (∑ j, (a.1 j - b.1 j) / z.1 j) + ∑ j, (a.2 j - b.2 j) / z.2 j
  have hsum (μ : ℝ) (hμ : 0 < μ) : G (p μ) = 0 := by
    have hcent := hp μ hμ
    have hterm₁ (j : n) : μ * ((a.1 j - b.1 j) / (p μ).1 j) =
        (a.1 j - b.1 j) * (p μ).2 j := by
      calc
        _ = ((p μ).1 j * (p μ).2 j) * ((a.1 j - b.1 j) / (p μ).1 j) := by
          rw [hcent.2.2.2.2 j]
        _ = _ := by field_simp [(hcent.2.1 j).ne']
    have hterm₂ (j : n) : μ * ((a.2 j - b.2 j) / (p μ).2 j) =
        (p μ).1 j * (a.2 j - b.2 j) := by
      calc
        _ = ((p μ).1 j * (p μ).2 j) * ((a.2 j - b.2 j) / (p μ).2 j) := by
          rw [hcent.2.2.2.2 j]
        _ = _ := by field_simp [(hcent.2.2.1 j).ne']
    have hzero : μ * G (p μ) = 0 := by
      dsimp only [G]
      rw [mul_add, Finset.mul_sum, Finset.mul_sum,
        Finset.sum_congr rfl (fun j _ ↦ hterm₁ j), Finset.sum_congr rfl (fun j _ ↦ hterm₂ j)]
      exact lcpSolution_sub_sum_eq_zero hM haMax.1 hbMax.1 hcent.1
    exact (mul_eq_zero.mp hzero).resolve_left hμ.ne'
  have hpass {z : (n → ℝ) × (n → ℝ)} (hz : MapClusterPt z (𝓝[>] (0 : ℝ)) p)
      (hz₁ : ∀ j, a.1 j ≠ b.1 j → z.1 j ≠ 0) (hz₂ : ∀ j, a.2 j ≠ b.2 j → z.2 j ≠ 0) :
      G z = 0 := by
    obtain ⟨U, hU, hlim⟩ := mapClusterPt_iff_ultrafilter.mp hz
    have hlimx : Tendsto (fun μ ↦ (p μ).1) (U : Filter ℝ) (𝓝 z.1) :=
      continuousAt_fst.tendsto.comp hlim
    have hlims : Tendsto (fun μ ↦ (p μ).2) (U : Filter ℝ) (𝓝 z.2) :=
      continuousAt_snd.tendsto.comp hlim
    have htend : Tendsto (G ∘ p) (U : Filter ℝ) (𝓝 (G z)) :=
      (tendsto_finset_sum_diff_div hlimx hz₁).add (tendsto_finset_sum_diff_div hlims hz₂)
    exact tendsto_nhds_unique_of_eventuallyEq htend tendsto_const_nhds
      (hU (lcpCentralPath_frequently_positive.mono hsum))
  have hGa := hpass ha (fun j h ↦ (hxpos j h).1.ne') (fun j h ↦ (hspos j h).1.ne')
  have hGb := hpass hb (fun j h ↦ (hxpos j h).2.ne') (fun j h ↦ (hspos j h).2.ne')
  have hterm {u v : ℝ} (h : u ≠ v → 0 < u ∧ 0 < v) :
      (u - v) / v - (u - v) / u = (u - v) ^ 2 / (u * v) := by
    by_cases he : u = v
    · simp [he]
    · field_simp [(h he).1.ne', (h he).2.ne']
  have htot :
      (∑ j, (a.1 j - b.1 j) ^ 2 / (a.1 j * b.1 j)) +
        ∑ j, (a.2 j - b.2 j) ^ 2 / (a.2 j * b.2 j) = 0 := by
    dsimp only [G] at hGa hGb
    rw [Finset.sum_congr rfl (fun j _ ↦ (hterm (hxpos j)).symm),
      Finset.sum_congr rfl (fun j _ ↦ (hterm (hspos j)).symm),
      Finset.sum_sub_distrib, Finset.sum_sub_distrib]
    linarith only [hGa, hGb]
  have hadd (u v : n → ℝ) (h : ∀ j, u j ≠ v j → 0 < u j ∧ 0 < v j)
      (hz : (∑ j, (u j - v j) ^ 2 / (u j * v j)) = 0) : u = v := by
    ext j
    by_contra hne
    have hf (i : n) : 0 ≤ (u i - v i) ^ 2 / (u i * v i) := by
      by_cases he : u i = v i
      · simp [he]
      · exact div_nonneg (sq_nonneg _) (mul_pos (h i he).1 (h i he).2).le
    have hj := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ hf i)).mp hz j (Finset.mem_univ j)
    have hpj := div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hne)) (mul_pos (h j hne).1 (h j hne).2)
    exact hpj.ne' hj
  have hn₁ : 0 ≤ ∑ j, (a.1 j - b.1 j) ^ 2 / (a.1 j * b.1 j) :=
    Finset.sum_nonneg fun j _ ↦ div_nonneg (sq_nonneg _)
      (mul_nonneg (haMax.1.1.2.1 j) (hbMax.1.1.2.1 j))
  have hn₂ : 0 ≤ ∑ j, (a.2 j - b.2 j) ^ 2 / (a.2 j * b.2 j) :=
    Finset.sum_nonneg fun j _ ↦ div_nonneg (sq_nonneg _)
      (mul_nonneg (haMax.1.1.2.2 j) (hbMax.1.1.2.2 j))
  obtain ⟨h₁, h₂⟩ := (add_eq_zero_iff_of_nonneg hn₁ hn₂).mp htot
  exact Prod.ext (hadd _ _ hxpos h₁) (hadd _ _ hspos h₂)

omit [Fintype m] in
/-- **Corollary 2.19(ii)** of [ye1997interior]. For a monotone affine complementarity problem
the central pairs tend as $\mu\downarrow 0$ to a maximal complementarity solution. A central
family is guaranteed to exist under strict feasibility by `Ye.corollary_2_19_existsUnique`. -/
theorem corollary_2_19_ii {M : Matrix n n ℝ} {q : n → ℝ}
    (hM : ∀ d, 0 ≤ d ⬝ᵥ M *ᵥ d) {p : ℝ → (n → ℝ) × (n → ℝ)}
    (hp : ∀ μ > 0, IsLCPCentralPoint M q μ (p μ).1 (p μ).2) :
    ∃ a, IsMaximalLCPSolution M q a.1 a.2 ∧ Tendsto p (𝓝[>] (0 : ℝ)) (𝓝 a) := by
  let S : Set ((n → ℝ) × (n → ℝ)) := {a | ∃ μ ≤ (1 : ℝ), IsLCPCentralPoint M q μ a.1 a.2}
  let p₀ := p 1
  have h₀ : IsLCPCentralPoint M q 1 p₀.1 p₀.2 := hp 1 zero_lt_one
  have hS : IsCompact (closure S) :=
    (corollary_2_19_i hM h₀.1 h₀.2.1 h₀.2.2.1 1).isCompact_closure
  have hm : ∀ᶠ μ : ℝ in 𝓝[>] (0 : ℝ), p μ ∈ closure S := by
    have hu : ∀ᶠ μ : ℝ in 𝓝[>] (0 : ℝ), μ < 1 :=
      nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)
    filter_upwards [lcpCentralPath_frequently_positive, hu] with μ hμ hμ'
    exact subset_closure ⟨μ, hμ'.le, hp μ hμ⟩
  obtain ⟨a, _, ha⟩ := hS.exists_mapClusterPt (Filter.le_principal_iff.mpr (Filter.mem_map.mpr hm))
  exact ⟨a, lcpCentralPath_cluster_maximal hM hp ha,
    hS.tendsto_nhds_of_unique_mapClusterPt hm
      (fun b _ hb ↦ lcpCentralPath_cluster_unique hM hp hb ha)⟩

/-- **Section 2.5.3** of [ye1997interior]. A **central point** for semidefinite
programming at parameter $\mu>0$ is a strictly feasible triple $(X,y,S)$ with $XS=\mu I$. -/
def IsPSPCentralPoint [DecidableEq n] (P : SemidefiniteProgram m n) (μ : ℝ)
    (X : Matrix n n ℝ) (ys : (m → ℝ) × Matrix n n ℝ) : Prop :=
  X ∈ P.primalInterior ∧ ys ∈ P.dualInterior ∧ 0 < μ ∧ X * ys.2 = μ • 1

/-- **Section 2.5.3** of [ye1997interior]. For positive definite $X$ and arbitrary $S$, the
central equation $XS=\mu I$ is equivalent to $X^{1/2}SX^{1/2}=\mu I$. -/
theorem pspCentralPoint_iff_symmetric [DecidableEq n] {X S : Matrix n n ℝ} (hX : X.PosDef)
    (μ : ℝ) : X * S = μ • 1 ↔ CFC.sqrt X * S * CFC.sqrt X = μ • 1 := by
  let Q := CFC.sqrt X
  have hXnonneg := hX.posSemidef.nonneg
  have hQsquare : Q * Q = X := CFC.sqrt_mul_sqrt_self X hXnonneg
  have hQunit : IsUnit Q := (CFC.isUnit_sqrt_iff X hXnonneg).mpr hX.isUnit
  have hcomm : (μ • (1 : Matrix n n ℝ)) * Q = Q * (μ • 1) := by
    simp
  change X * S = μ • 1 ↔ Q * S * Q = μ • 1
  have heq : Q * (Q * S * Q) = (X * S) * Q := by
    rw [← hQsquare]
    simp only [mul_assoc]
  constructor
  · intro h
    apply hQunit.mul_right_inj.mp
    rw [heq, h, hcomm]
  · intro h
    apply hQunit.mul_left_inj.mp
    rw [← heq, h, hcomm]

/-- **Theorem 2.17(ii)** of [ye1997interior], as printed, for one constraint and one variable:
along the LP central path, as the parameter decreases strictly, the primal objective decreases
strictly and the dual objective increases strictly. -/
def theorem_2_17_ii_printed : Prop :=
  ∀ (P : LinearProgram Unit Unit) (μ₁ μ₂ : ℝ) (x₁ x₂ : Unit → ℝ)
    (ys₁ ys₂ : (Unit → ℝ) × (Unit → ℝ)), IsLPCentralPoint P μ₁ x₁ ys₁ →
    IsLPCentralPoint P μ₂ x₂ ys₂ → μ₁ < μ₂ →
    P.primalObjective x₁ < P.primalObjective x₂ ∧ P.dualObjective ys₂ < P.dualObjective ys₁

/-- The printed strict form of Theorem 2.17(ii) is false: for $A = (1)$, $b = 1$ and $c = 0$ the
central point at $\mu$ is $x = 1$, $y = -\mu$, $s = \mu$, and the primal objective is
identically $0$. The non-strict statement is `Ye.theorem_2_17_ii`. -/
theorem theorem_2_17_ii_counterexample : ¬ theorem_2_17_ii_printed := by
  intro h
  let P : LinearProgram Unit Unit := ⟨1, 1, 0⟩
  have hc (μ : ℝ) (hμ : 0 < μ) : IsLPCentralPoint P μ 1 (fun _ ↦ -μ, fun _ ↦ μ) := by
    refine ⟨?_, ?_, hμ, fun _ ↦ by simp⟩
    · rw [LinearProgram.mem_primalInterior]
      refine ⟨by ext; simp [P], fun _ ↦ one_pos⟩
    · refine ⟨⟨by ext; simp [P], fun _ ↦ hμ.le⟩, fun _ ↦ hμ⟩
  have := (h P 1 2 1 1 _ _ (hc 1 one_pos) (hc 2 two_pos) one_lt_two).1
  simp [P, LinearProgram.primalObjective] at this

end Ye
