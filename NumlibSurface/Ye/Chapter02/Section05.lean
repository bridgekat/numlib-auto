import NumlibSurface.Ye.Chapter01.Section03
import NumlibSurface.Ye.Chapter02.Section03

/-!
# Ye, Section 2.5: Central paths

Central points have common positive coordinate products on a strictly feasible pair. In LP,
feasibility relates the sum of the cross-complementarity gaps of any two central points to
their parameters, yielding a bounded path on each bounded parameter interval [ye1997interior].

## Main definitions

* `Ye.IsLPCentralPoint` specifies central points for linear programming.
* `Ye.lpCentralPathNeighborhood` defines a neighborhood of the LP central path.
* `Ye.IsLCPCentralPoint` specifies central points for linear complementarity.
* `Ye.IsPSPCentralPoint` specifies central points for semidefinite programming.

## Main results

* Theorem 2.17(i), `Ye.theorem_2_17_i`. The complementarity pairs are bounded on bounded
  parameter intervals.
* Theorem 2.17(ii), `Ye.theorem_2_17_ii`. The primal and dual objectives improve monotonically
  as the parameter decreases.

## Deviations from the source

* **Theorem 2.17(ii)** (correction). The monotonicity is non-strict, because the objective may
  be constant along the central path. See `Ye.theorem_2_17_ii`.

## Not formalized

* Theorems 2.16 and 2.17(iii) require existence and convergence of the LP central path.
* Theorem 2.18 requires the corresponding bounds and optimality for its neighborhoods.
* Corollaries 2.19 and 2.20 require analogous results for complementarity and semidefinite programs.
-/

open Matrix
open scoped BigOperators Matrix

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

**Correction.** The printed strict inequalities require additional conditions. A constant
objective on a primal feasible domain, for example, cannot decrease strictly. Consider
$A=(1)$, $b=1$, and $c=0$. Its unique primal feasible point has objective $0$ at all path
parameters, and its central pair at $\mu>0$ satisfies $s=\mu$, $y=-\mu$. -/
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
/-- **Section 2.5.2** of [ye1997interior]. A **central point** for linear complementarity
data $(M,q)$ at parameter $\mu$ is a strictly positive feasible pair satisfying
$x_j s_j=\mu$ for every coordinate, with $\mu>0$. -/
def IsLCPCentralPoint (M : Matrix n n ℝ) (q : n → ℝ) (μ : ℝ) (x s : n → ℝ) : Prop :=
  LinearComplementarityFeasible M q x s ∧ (∀ j, 0 < x j) ∧ (∀ j, 0 < s j) ∧
    0 < μ ∧ ∀ j, x j * s j = μ

/-- **Section 2.5.3** of [ye1997interior]. A **central point** for semidefinite
programming at parameter $\mu>0$ is a strictly feasible triple $(X,y,S)$ with $XS=\mu I$. -/
def IsPSPCentralPoint [DecidableEq n] (P : SemidefiniteProgram m n) (μ : ℝ)
    (X : Matrix n n ℝ) (ys : (m → ℝ) × Matrix n n ℝ) : Prop :=
  X ∈ P.primalInterior ∧ ys ∈ P.dualInterior ∧ 0 < μ ∧ X * ys.2 = μ • 1

end Ye
