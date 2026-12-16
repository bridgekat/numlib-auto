/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.LinearAlgebra.Matrix.Notation
import NumlibSurface.Texts.Ye.Chapter02.Section02

/-!
# Ye, Section 2.2.1: Dependence of analytic centers on the inequality representation

Duplicating an inequality changes the slack product and can move the center. On
Karmarkar's canonical set the all-ones vector is a center whenever it is feasible.
This is §2.2.1 of [ye1997interior].
-/

namespace Ye

open Matrix Set

/-- **Example 2.1** of [ye1997interior]. Duplicating the lower bound of $[-1,1]$
leaves the feasible interval unchanged and halves the slack product at $-1/2$. -/
theorem example_2_1 :
    let A : Matrix (Fin 1) (Fin 2) ℝ := !![1, -1]
    let A' : Matrix (Fin 1) (Fin 3) ℝ := !![1, -1, -1]
    let y : Fin 1 → ℝ := fun _ ↦ -1 / 2
    analyticPolytope A 1 = {z : Fin 1 → ℝ | z 0 ∈ Icc (-1) 1} ∧
    analyticPolytope A' 1 = {z : Fin 1 → ℝ | z 0 ∈ Icc (-1) 1} ∧
    slackProduct (polytopeSlack A 1 y) = 3 / 4 ∧
    slackProduct (polytopeSlack A' 1 y) = 3 / 8 ∧
    dualAnalyticPotential (polytopeSlack A 1 y) = Real.log (3 / 4) ∧
    dualAnalyticPotential (polytopeSlack A' 1 y) = Real.log (3 / 8) := by
  let A : Matrix (Fin 1) (Fin 2) ℝ := !![1, -1]
  let A' : Matrix (Fin 1) (Fin 3) ℝ := !![1, -1, -1]
  let y : Fin 1 → ℝ := fun _ ↦ -1 / 2
  have hprod : slackProduct (polytopeSlack A 1 y) = 3 / 4 := by
    norm_num [A, y, slackProduct, polytopeSlack, Matrix.mulVec, dotProduct, Fin.prod_univ_succ]
  have hprod' : slackProduct (polytopeSlack A' 1 y) = 3 / 8 := by
    norm_num [A', y, slackProduct, polytopeSlack, Matrix.mulVec, dotProduct, Fin.prod_univ_succ]
  have hpos : ∀ j, 0 < polytopeSlack A 1 y j := by
    intro j
    fin_cases j <;> norm_num [A, y, polytopeSlack, Matrix.mulVec, dotProduct]
  have hpos' : ∀ j, 0 < polytopeSlack A' 1 y j := by
    intro j
    fin_cases j <;> norm_num [A', y, polytopeSlack, Matrix.mulVec, dotProduct]
  have hcomm (z : Fin 1 → ℝ) : z 0 ≤ 1 → (0 ≤ 1 + z 0 ↔ 0 ≤ z 0 + 1) := by
    intro _
    rw [add_comm 1 (z 0)]
  refine ⟨?_, ?_, hprod, hprod', ?_, ?_⟩
  · ext z
    simpa [polytopeSlack, Matrix.mulVec, dotProduct, Fin.forall_fin_succ, and_comm,
      sub_nonneg, neg_le_iff_add_nonneg] using hcomm z
  · ext z
    simpa [polytopeSlack, Matrix.mulVec, dotProduct, Fin.forall_fin_succ, and_comm,
      sub_nonneg, neg_le_iff_add_nonneg] using hcomm z
  · rw [← Real.log_exp (dualAnalyticPotential (polytopeSlack A 1 y)),
      exp_dualAnalyticPotential hpos, hprod]
  · rw [← Real.log_exp (dualAnalyticPotential (polytopeSlack A' 1 y)),
      exp_dualAnalyticPotential hpos', hprod']

private def repeatedLowerBounds (n : ℕ) : Matrix (Fin 1) (Fin (n + 1)) ℝ :=
  Matrix.of fun _ ↦ Fin.cons 1 (fun _ ↦ -1)

private def repeatedLowerRhs (n : ℕ) : Fin (n + 1) → ℝ :=
  Fin.cons 1 (fun _ ↦ 0)

private theorem repeatedLowerSlack_zero (n : ℕ) (y : Fin 1 → ℝ) :
    polytopeSlack (repeatedLowerBounds n) (repeatedLowerRhs n) y 0 = 1 - y 0 := by
  simp [polytopeSlack, repeatedLowerBounds, repeatedLowerRhs, Matrix.mulVec, dotProduct,
    Function.swap]

private theorem repeatedLowerSlack_succ (n : ℕ) (y : Fin 1 → ℝ) (j : Fin n) :
    polytopeSlack (repeatedLowerBounds n) (repeatedLowerRhs n) y j.succ = y 0 := by
  simp [polytopeSlack, repeatedLowerBounds, repeatedLowerRhs, Matrix.mulVec, dotProduct,
    Function.swap]

/-- **Example 2.2** of [ye1997interior]. With $n>0$ copies of the lower bound $-y\le 0$
and one upper bound $y\le 1$, the feasible interval is $[0,1]$ and the analytic center is
$n/(n+1)$. The reciprocal upper slack is $n+1$ and the other reciprocal slacks are $(n+1)/n$. -/
theorem example_2_2 (n : ℕ) (hn : 0 < n) :
    let A : Matrix (Fin 1) (Fin (n + 1)) ℝ := Matrix.of fun _ ↦ Fin.cons 1 (fun _ ↦ -1)
    let c : Fin (n + 1) → ℝ := Fin.cons 1 (fun _ ↦ 0)
    let y : Fin 1 → ℝ := fun _ ↦ (n : ℝ) / (n + 1)
    analyticPolytope A c = {z : Fin 1 → ℝ | z 0 ∈ Icc 0 1} ∧
    (∀ z, IsDualAnalyticCenter A c z ↔ z = y) ∧
    (polytopeSlack A c y 0)⁻¹ = (n : ℝ) + 1 ∧
    ∀ j : Fin n, (polytopeSlack A c y j.succ)⁻¹ = ((n : ℝ) + 1) / n := by
  let A := repeatedLowerBounds n
  let c := repeatedLowerRhs n
  let y : Fin 1 → ℝ := fun _ ↦ (n : ℝ) / (n + 1)
  change analyticPolytope A c = _ ∧ (∀ z, IsDualAnalyticCenter A c z ↔ z = y) ∧
    (polytopeSlack A c y 0)⁻¹ = (n : ℝ) + 1 ∧
    ∀ j : Fin n, (polytopeSlack A c y j.succ)⁻¹ = ((n : ℝ) + 1) / n
  have hN : 0 < (n : ℝ) := by exact_mod_cast hn
  have hN1 : 0 < (n : ℝ) + 1 := by positivity
  let j₀ : Fin n := ⟨0, hn⟩
  have hupper (z : Fin 1 → ℝ) : polytopeSlack A c z 0 = 1 - z 0 :=
    repeatedLowerSlack_zero n z
  have hlower (z : Fin 1 → ℝ) (j : Fin n) : polytopeSlack A c z j.succ = z 0 :=
    repeatedLowerSlack_succ n z j
  have hstat (z : Fin 1 → ℝ) (i : Fin 1) :
      (A *ᵥ (fun j ↦ (polytopeSlack A c z j)⁻¹)) i = (1 - z 0)⁻¹ - n * (z 0)⁻¹ := by
    have hA₀ : A i 0 = 1 := rfl
    have hA₁ (j : Fin n) : A i j.succ = -1 := rfl
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, hA₀, hA₁,
      hupper, hlower, sub_eq_add_neg, nsmul_eq_mul]
  have hfirst : 1 - y 0 = ((n : ℝ) + 1)⁻¹ := by
    dsimp [y]
    field_simp
    ring
  have hpos (j : Fin (n + 1)) : 0 < polytopeSlack A c y j := by
    refine Fin.cases ?_ (fun k ↦ ?_) j
    · rw [hupper, hfirst]
      exact inv_pos.mpr hN1
    · rw [hlower]
      exact div_pos hN hN1
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext z
    change (∀ j, 0 ≤ polytopeSlack A c z j) ↔ 0 ≤ z 0 ∧ z 0 ≤ 1
    constructor
    · intro h
      exact ⟨hlower z j₀ ▸ h j₀.succ, sub_nonneg.mp (hupper z ▸ h 0)⟩
    · rintro ⟨hz, hz'⟩ j
      refine Fin.cases ?_ (fun k ↦ ?_) j
      · rw [hupper]
        exact sub_nonneg.mpr hz'
      · rwa [hlower]
  · intro z
    constructor
    · intro hz
      have hz₀ : 0 < z 0 := hlower z j₀ ▸ hz.positive_slack j₀.succ
      have hz₁ : 0 < 1 - z 0 := hupper z ▸ hz.positive_slack 0
      have h := congrFun ((isDualAnalyticCenter_iff_mulVec_inv_eq_zero hz.positive_slack).mp hz) 0
      change (A *ᵥ fun j ↦ (polytopeSlack A c z j)⁻¹) 0 = 0 at h
      rw [hstat] at h
      field_simp at h
      funext i
      rw [Subsingleton.elim i 0]
      change z 0 = (n : ℝ) / (n + 1)
      apply (eq_div_iff hN1.ne').mpr
      linarith only [h]
    · rintro rfl
      apply (isDualAnalyticCenter_iff_mulVec_inv_eq_zero hpos).mpr
      funext i
      rw [hstat, hfirst, inv_inv]
      change ((n : ℝ) + 1) - n * ((n : ℝ) / (n + 1))⁻¹ = 0
      field_simp
      ring
  · rw [hupper, hfirst, inv_inv]
  · intro j
    rw [hlower]
    exact inv_div _ _

/-- **Example 2.3** of [ye1997interior]. The Karmarkar canonical set is the intersection
of the coordinate simplex $\sum_j x_j=n$, $x_j\ge 0$, and the null space of $A$. -/
def karmarkarSet {m n : Type*} [Fintype n] (A : Matrix m n ℝ) : Set (n → ℝ) :=
  {x | A *ᵥ x = 0 ∧ ∑ j, x j = (Fintype.card n : ℝ) ∧ 0 ≤ x}

/-- **Example 2.3** of [ye1997interior]. If the all-ones vector is feasible for Karmarkar's
canonical set, it maximizes the log potential of the positive coordinates and the coordinate
product over the full set. -/
theorem example_2_3 {m n : Type*} [Fintype n] (A : Matrix m n ℝ)
    (he : (1 : n → ℝ) ∈ karmarkarSet A) :
    (1 : n → ℝ) ∈ {x ∈ karmarkarSet A | ∀ j, 0 < x j} ∧
    IsMaxOn dualAnalyticPotential {x ∈ karmarkarSet A | ∀ j, 0 < x j} 1 ∧
    IsMaxOn slackProduct (karmarkarSet A) 1 := by
  classical
  have hlog (x : n → ℝ) (hx : x ∈ karmarkarSet A) (hp : ∀ j, 0 < x j) :
      dualAnalyticPotential x ≤ dualAnalyticPotential (1 : n → ℝ) := by
    have hsum : ∑ j, x j = (Fintype.card n : ℝ) := hx.2.1
    have h := Real.sum_log_sub_sum_log_le_sum_div_sub_one (fun _ : n ↦ zero_lt_one) hp
    simpa [dualAnalyticPotential, Finset.sum_sub_distrib, hsum] using h
  refine ⟨⟨he, fun _ ↦ zero_lt_one⟩, isMaxOn_iff.mpr fun x hx ↦ hlog x hx.1 hx.2,
    isMaxOn_iff.mpr fun x hx ↦ ?_⟩
  by_cases hp : ∀ j, 0 < x j
  · have hOne : ∀ j : n, 0 < (1 : n → ℝ) j := fun _ ↦ zero_lt_one
    rw [← exp_dualAnalyticPotential hp, ← exp_dualAnalyticPotential hOne]
    exact Real.exp_le_exp.mpr (hlog x hx hp)
  · push Not at hp
    obtain ⟨j, hj⟩ := hp
    have hzero : x j = 0 := le_antisymm hj (hx.2.2 j)
    rw [slackProduct, Finset.prod_eq_zero (Finset.mem_univ j) hzero]
    simp [slackProduct]

end Ye
