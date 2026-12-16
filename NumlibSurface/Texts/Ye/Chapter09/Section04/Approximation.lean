/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Topology.MetricSpace.Bounded
import NumlibSurface.Texts.Ye.Chapter01.Section03.QuadraticProgram

/-!
# Ye, Section 9.4: Relative solution criteria for indefinite quadratic programs

The relative criteria normalize both the primal objective gap and the
complementarity gap by the objective range on the feasible polytope.

## Deviations from the source

* **Equation (9.33)** (correction). An $\epsilon$-minimizer need not be an $\epsilon$-KKT point, see
  `Ye.approxQuadraticMinimizer_not_approxKKT_counterexample`; only the first conclusion is stated.
  See `Ye.indefiniteQpPotential_barrierBudget`.
-/

open Matrix Set
open scoped BigOperators

namespace Ye

variable {m n : Type*} [Fintype n]

/-- **§9.4** of [ye1997interior]. The infimum of the primal quadratic objective. -/
noncomputable def quadraticProgramMinValue (Q : Matrix n n ℝ) (A : Matrix m n ℝ)
    (b : m → ℝ) (c : n → ℝ) : ℝ :=
  sInf (quadraticProgramObjective Q c '' quadraticProgramFeasible A b)

/-- **§9.4** of [ye1997interior]. The supremum of the primal quadratic objective. -/
noncomputable def quadraticProgramMaxValue (Q : Matrix n n ℝ) (A : Matrix m n ℝ)
    (b : m → ℝ) (c : n → ℝ) : ℝ :=
  sSup (quadraticProgramObjective Q c '' quadraticProgramFeasible A b)

/-- **§9.4** of [ye1997interior]. The quadratic objective ranges from its
minimum to its maximum on a nonempty bounded feasible set. -/
theorem quadraticProgram_min_and_max {A : Matrix m n ℝ} {b : m → ℝ}
    (hne : (quadraticProgramFeasible A b).Nonempty)
    (hbd : Bornology.IsBounded (quadraticProgramFeasible A b))
    (Q : Matrix n n ℝ) (c : n → ℝ) :
    (∃ x ∈ quadraticProgramFeasible A b,
      IsMinOn (quadraticProgramObjective Q c) (quadraticProgramFeasible A b) x ∧
        quadraticProgramObjective Q c x = quadraticProgramMinValue Q A b c) ∧
    (∃ x ∈ quadraticProgramFeasible A b,
      IsMaxOn (quadraticProgramObjective Q c) (quadraticProgramFeasible A b) x ∧
        quadraticProgramObjective Q c x = quadraticProgramMaxValue Q A b c) := by
  have hA : Continuous (fun x : n → ℝ ↦ A *ᵥ x) := by
    apply continuous_pi
    intro i
    change Continuous (fun x : n → ℝ ↦ ∑ j, A i j * x j)
    fun_prop
  have hclosed : IsClosed (quadraticProgramFeasible A b) := by
    change IsClosed ({x : n → ℝ | A *ᵥ x = b} ∩ Ici 0)
    exact (isClosed_eq hA continuous_const).inter isClosed_Ici
  have hcompact := Metric.isCompact_of_isClosed_isBounded hclosed hbd
  have hq : Continuous (quadraticProgramObjective Q c) := by
    change Continuous (fun x : n → ℝ ↦
      (1 / 2) * (∑ i, x i * ∑ j, Q i j * x j) + ∑ j, c j * x j)
    fun_prop
  obtain ⟨x, hx, hmin⟩ := hcompact.exists_isMinOn hne hq.continuousOn
  obtain ⟨y, hy, hmax⟩ := hcompact.exists_isMaxOn hne hq.continuousOn
  refine ⟨⟨x, hx, hmin, ?_⟩, y, hy, hmax, ?_⟩
  · apply Eq.symm
    refine IsLeast.csInf_eq ⟨⟨x, hx, rfl⟩, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    exact isMinOn_iff.mp hmin z hz
  · apply Eq.symm
    refine IsGreatest.csSup_eq ⟨⟨y, hy, rfl⟩, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    exact isMaxOn_iff.mp hmax z hz

/-- **§9.4** of [ye1997interior]. A feasible point is an $ε$-minimizer
when its relative objective gap is at most $ε$. The ratio uses a strictly
positive objective range. -/
noncomputable def IsApproxQuadraticMinimizer (Q : Matrix n n ℝ) (A : Matrix m n ℝ)
    (b : m → ℝ) (c x : n → ℝ) (ε : ℝ) : Prop :=
  let z := quadraticProgramMinValue Q A b c
  let Z := quadraticProgramMaxValue Q A b c
  x ∈ quadraticProgramFeasible A b ∧ z < Z ∧
    (quadraticProgramObjective Q c x - z) / (Z - z) ≤ ε

/-- **§9.4** of [ye1997interior]. A feasible primal-dual triple is
$ε$-KKT when its complementarity gap divided by the positive objective
range is at most $ε$. -/
noncomputable def IsApproxQuadraticKKTPoint [Fintype m] (Q : Matrix n n ℝ)
    (A : Matrix m n ℝ) (b : m → ℝ) (c x : n → ℝ) (y : m → ℝ) (s : n → ℝ) (ε : ℝ) : Prop :=
  let z := quadraticProgramMinValue Q A b c
  let Z := quadraticProgramMaxValue Q A b c
  x ∈ quadraticProgramFeasible A b ∧ QuadraticProgramDualFeasible Q A c x y s ∧ z < Z ∧
    (x ⬝ᵥ s) / (Z - z) ≤ ε

/-- **§9.4** of [ye1997interior]. In a primal-dual feasible triple, either
the dual objective gap or the complementarity product gives the same
approximate KKT test. -/
theorem isApproxQuadraticKKTPoint_iff_gap [Fintype m] {Q : Matrix n n ℝ}
    {A : Matrix m n ℝ} {b y : m → ℝ} {c x s : n → ℝ} {ε : ℝ}
    (hx : x ∈ quadraticProgramFeasible A b) (hd : QuadraticProgramDualFeasible Q A c x y s) :
    IsApproxQuadraticKKTPoint Q A b c x y s ε ↔
      quadraticProgramMinValue Q A b c < quadraticProgramMaxValue Q A b c ∧
      (quadraticProgramObjective Q c x - quadraticProgramDualObjective Q b y x) /
        (quadraticProgramMaxValue Q A b c - quadraticProgramMinValue Q A b c) ≤ ε := by
  simp [IsApproxQuadraticKKTPoint, hx, hd, quadraticProgram_gap_eq_dotProduct hx hd]

/-- **§9.4.1** of [ye1997interior]. The indefinite quadratic potential
uses a fixed objective lower bound and the orthant logarithmic barrier. -/
noncomputable def indefiniteQpPotential (Q : Matrix n n ℝ) (c x : n → ℝ) (ν z : ℝ) : ℝ :=
  ν * Real.log (quadraticProgramObjective Q c x - z) - ∑ j, Real.log (x j)

/-- **Equation (9.32)** of [ye1997interior]. The coordinate upper bounds
from the outer ellipsoid give a lower bound on the barrier change. -/
theorem indefiniteQpBarrier_lower {x₀ x : n → ℝ} (hx₀ : ∀ j, 0 < x₀ j)
    (hx : ∀ j, 0 < x j) (hbound : ∀ j, x j ≤ ((Fintype.card n : ℝ) + 1) * x₀ j) :
    -(Fintype.card n : ℝ) * Real.log ((Fintype.card n : ℝ) + 1) ≤
      ∑ j, Real.log (x₀ j / x j) := by
  have hpoint (j : n) : -Real.log ((Fintype.card n : ℝ) + 1) ≤ Real.log (x₀ j / x j) := by
    have hle := Real.log_le_log (hx j) (hbound j)
    rw [Real.log_mul (by positivity : (Fintype.card n : ℝ) + 1 ≠ 0) (hx₀ j).ne'] at hle
    rw [Real.log_div (hx₀ j).ne' (hx j).ne']
    linarith only [hle]
  simpa [mul_neg] using Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ hpoint j

/-- **Equations (9.33) and (9.34)** of [ye1997interior]. The potential threshold gives the relative
primal objective guarantee under the coordinate upper bound from the outer ellipsoid.

**Correction.** After (9.33) the source concludes that $x^k$ is an $\epsilon$-minimizer "and,
thereby, an $\epsilon$-KKT point". The second implication is false:
`Ye.approxQuadraticMinimizer_not_approxKKT_counterexample` gives a $1/3$-minimizer with no $1/3$-KKT
multipliers. The declaration concludes only that $x$ is an $\epsilon$-minimizer. -/
theorem indefiniteQpPotential_barrierBudget {Q : Matrix n n ℝ} {A : Matrix m n ℝ}
    {b : m → ℝ} {c x₀ x : n → ℝ} {ν z ε : ℝ}
    (hbd : Bornology.IsBounded (quadraticProgramFeasible A b))
    (hx₀ : x₀ ∈ quadraticProgramFeasible A b) (hx : x ∈ quadraticProgramFeasible A b)
    (hpos₀ : ∀ j, 0 < x₀ j) (hpos : ∀ j, 0 < x j)
    (hν : 0 < ν) (hε : 0 < ε) (hε' : ε ≤ 1)
    (hz : z ≤ quadraticProgramMinValue Q A b c)
    (hrange : quadraticProgramMinValue Q A b c < quadraticProgramMaxValue Q A b c)
    (hgap₀ : 0 < quadraticProgramObjective Q c x₀ - z)
    (hgap : 0 < quadraticProgramObjective Q c x - z)
    (hbound : ∀ j, x j ≤ ((Fintype.card n : ℝ) + 1) * x₀ j)
    (hpot : indefiniteQpPotential Q c x ν z - indefiniteQpPotential Q c x₀ ν z ≤
      ν * Real.log ε - (Fintype.card n : ℝ) * Real.log ((Fintype.card n : ℝ) + 1)) :
    IsApproxQuadraticMinimizer Q A b c x ε := by
  have hbarrier := indefiniteQpBarrier_lower hpos₀ hpos hbound
  simp_rw [Real.log_div (hpos₀ _).ne' (hpos _).ne'] at hbarrier
  rw [Finset.sum_sub_distrib] at hbarrier
  unfold indefiniteQpPotential at hpot
  have hlog : Real.log (quadraticProgramObjective Q c x - z) -
      Real.log (quadraticProgramObjective Q c x₀ - z) ≤ Real.log ε := by
    by_contra! he
    nlinarith only [hbarrier, hpot, mul_pos hν (sub_pos.mpr he)]
  rw [← Real.log_div hgap.ne' hgap₀.ne'] at hlog
  have hquot := (Real.log_le_log_iff (div_pos hgap hgap₀) hε).mp hlog
  have hgapLe := (div_le_iff₀ hgap₀).mp hquot
  obtain ⟨_, Y, _, hmax, hval⟩ := quadraticProgram_min_and_max ⟨x₀, hx₀⟩ hbd Q c
  have hmax₀ : quadraticProgramObjective Q c x₀ ≤ quadraticProgramMaxValue Q A b c :=
    hval ▸ isMaxOn_iff.mp hmax x₀ hx₀
  refine ⟨hx, hrange, (div_le_iff₀ (sub_pos.mpr hrange)).mpr ?_⟩
  nlinarith only [hgapLe, mul_nonneg (sub_nonneg.mpr hε') (sub_nonneg.mpr hz),
    mul_nonneg hε.le (sub_nonneg.mpr hmax₀)]

/-- Counterexample to the implication stated after **Equation (9.33)** of [ye1997interior]. There
is a bounded quadratic program with $n = 4$ and $m = 2$, a surjective constraint matrix and a
matrix $Q$ that is not positive semidefinite on the null space, with a positive $1/3$-minimizer
$x$ that admits no multipliers $(y, s)$ making it a $1/3$-KKT point. -/
theorem approxQuadraticMinimizer_not_approxKKT_counterexample :
    ∃ (Q : Matrix (Fin 4) (Fin 4) ℝ) (A : Matrix (Fin 2) (Fin 4) ℝ)
      (b : Fin 2 → ℝ) (c x : Fin 4 → ℝ), Q.IsSymm ∧ Function.Surjective A.mulVec ∧
      (∃ d, A *ᵥ d = 0 ∧ d ⬝ᵥ (Q *ᵥ d) < 0) ∧ (∀ j, 0 < x j) ∧
      Bornology.IsBounded (quadraticProgramFeasible A b) ∧
      IsApproxQuadraticMinimizer Q A b c x (1 / 3) ∧
        ¬ ∃ y s, IsApproxQuadraticKKTPoint Q A b c x y s (1 / 3) := by
  let Q : Matrix (Fin 4) (Fin 4) ℝ := !![2, 0, 0, 0; 0, 0, 0, 0; 0, 0, -(1 / 2), 0; 0, 0, 0, 0]
  let A : Matrix (Fin 2) (Fin 4) ℝ := !![1, 1, 0, 0; 0, 0, 1, 1]
  let b : Fin 2 → ℝ := 1
  let c : Fin 4 → ℝ := ![0, 0, 1 / 4, 0]
  let x : Fin 4 → ℝ := fun _ ↦ 1 / 2
  have hQ : Q.IsSymm := by
    apply Matrix.IsSymm.ext
    intro i j
    fin_cases i <;> fin_cases j <;> rfl
  have hA : Function.Surjective A.mulVec := by
    intro v
    refine ⟨![v 0, 0, v 1, 0], ?_⟩
    funext i
    fin_cases i <;> simp [A, mulVec, dotProduct, Fin.sum_univ_four]
  have hneg : ∃ d, A *ᵥ d = 0 ∧ d ⬝ᵥ (Q *ᵥ d) < 0 := by
    refine ⟨![0, 0, 1, -1], ?_, ?_⟩
    · funext i
      fin_cases i <;> norm_num [A, mulVec, dotProduct, Fin.sum_univ_four]
    · norm_num [Q, mulVec, dotProduct, Fin.sum_univ_four]
  have hcoords {u : Fin 4 → ℝ} (hu : u ∈ quadraticProgramFeasible A b) :
      u 0 + u 1 = 1 ∧ u 2 + u 3 = 1 := by
    constructor
    · simpa [A, b, mulVec, dotProduct, Fin.sum_univ_four] using congrFun hu.1 (0 : Fin 2)
    · simpa [A, b, mulVec, dotProduct, Fin.sum_univ_four] using congrFun hu.1 (1 : Fin 2)
  have hbox {u : Fin 4 → ℝ} (hu : u ∈ quadraticProgramFeasible A b) : u ∈ Icc 0 1 := by
    refine ⟨hu.2, ?_⟩
    intro j
    obtain ⟨h₀, h₁⟩ := hcoords hu
    have hn (i : Fin 4) : 0 ≤ u i := hu.2 i
    fin_cases j
    · change u 0 ≤ 1; linarith only [h₀, hn 1]
    · change u 1 ≤ 1; linarith only [h₀, hn 0]
    · change u 2 ≤ 1; linarith only [h₁, hn 3]
    · change u 3 ≤ 1; linarith only [h₁, hn 2]
  have hbd : Bornology.IsBounded (quadraticProgramFeasible A b) :=
    (isCompact_Icc (a := (0 : Fin 4 → ℝ)) (b := 1)).isBounded.subset fun _ h ↦ hbox h
  have hq (u : Fin 4 → ℝ) : quadraticProgramObjective Q c u =
      u 0 ^ 2 - (u 2 ^ 2) / 4 + u 2 / 4 := by
    simp [quadraticProgramObjective, Q, c, mulVec, dotProduct, Fin.sum_univ_four]
    ring
  have hbelow (u : Fin 4 → ℝ) (hu : u ∈ quadraticProgramFeasible A b) :
      0 ≤ quadraticProgramObjective Q c u := by
    rw [hq]
    have h := hbox hu
    have h₂lo : 0 ≤ u 2 := h.1 2
    have h₂hi : u 2 ≤ 1 := h.2 2
    nlinarith only [sq_nonneg (u 0), mul_nonneg h₂lo (sub_nonneg.mpr h₂hi)]
  have habove (u : Fin 4 → ℝ) (hu : u ∈ quadraticProgramFeasible A b) :
      quadraticProgramObjective Q c u ≤ 17 / 16 := by
    rw [hq]
    have h := hbox hu
    have hn : 0 ≤ u 0 := h.1 0
    have hm : u 0 ≤ 1 := h.2 0
    nlinarith only [sq_nonneg (u 2 - 1 / 2),
      mul_nonneg (sub_nonneg.mpr hm) (show 0 ≤ 1 + u 0 by linarith)]
  have hf (r t : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
      ![r, 1 - r, t, 1 - t] ∈ quadraticProgramFeasible A b := by
    refine ⟨?_, ?_⟩
    · funext i
      fin_cases i <;> simp [A, b, mulVec, dotProduct, Fin.sum_univ_four]
    · intro i
      fin_cases i
      · exact hr.1
      · exact sub_nonneg.mpr hr.2
      · exact ht.1
      · exact sub_nonneg.mpr ht.2
  have hmin : quadraticProgramMinValue Q A b c = 0 := by
    refine IsLeast.csInf_eq ⟨⟨![0, 1, 0, 1], ?_, ?_⟩, ?_⟩
    · simpa using hf 0 0 (by norm_num) (by norm_num)
    · norm_num [hq]
    · rintro _ ⟨u, hu, rfl⟩
      exact hbelow u hu
  have hmax : quadraticProgramMaxValue Q A b c = 17 / 16 := by
    refine IsGreatest.csSup_eq ⟨⟨![1, 1 - 1, 1 / 2, 1 - 1 / 2], ?_, ?_⟩, ?_⟩
    · exact hf 1 (1 / 2) (by norm_num) (by norm_num)
    · norm_num [hq]
    · rintro _ ⟨u, hu, rfl⟩
      exact habove u hu
  have hx : x ∈ quadraticProgramFeasible A b := by
    have hx₀ : x = ![1 / 2, 1 - 1 / 2, 1 / 2, 1 - 1 / 2] := by
      funext i
      fin_cases i <;> norm_num [x]
    rw [hx₀]
    exact hf _ _ (by norm_num) (by norm_num)
  refine ⟨Q, A, b, c, x, hQ, hA, hneg, fun _ ↦ by norm_num [x], hbd, ?_, ?_⟩
  · exact ⟨hx, by rw [hmin, hmax]; norm_num, by rw [hmin, hmax, hq]; norm_num [x]⟩
  · rintro ⟨y, s, _, hd, _, hgap⟩
    have hs₀ := congrFun hd.1 (0 : Fin 4)
    have hs₁ := congrFun hd.1 (1 : Fin 4)
    have he₀ : y 0 + s 0 = 1 := by
      simpa [A, Q, c, x, mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_four] using hs₀
    have he₁ : y 0 + s 1 = 0 := by
      simpa [A, Q, c, x, mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_four] using hs₁
    have hnn (i : Fin 4) : 0 ≤ s i := hd.2.2 i
    have hcomp : 1 / 2 ≤ x ⬝ᵥ s := by
      simp [x, dotProduct, Fin.sum_univ_four]
      linarith only [he₀, he₁, hnn 1, hnn 2, hnn 3]
    rw [hmin, hmax] at hgap
    have h := (div_le_iff₀ (by norm_num : 0 < (17 / 16 : ℝ) - 0)).mp hgap
    norm_num at h
    linarith only [h, hcomp]

end Ye
