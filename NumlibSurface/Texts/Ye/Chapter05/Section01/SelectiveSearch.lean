/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter05.Section01.SelectiveDescent

/-!
# Ye, Section 5.1: The dual line search in Algorithm 5.1

Step 2 of Algorithm 5.1 of [ye1997interior] minimizes the primal–dual potential over the strictly
feasible dual trials $(y(z), s(z))$ of Equation (5.2). This module defines the set of admissible
lower bounds $z$ and the accepted dual update, and proves that the search either finds a trial whose
gap is at most a given tolerance or attains its minimum. After an accepted update the selective
residual is large enough for the primal step to reduce the potential.

## Main definitions

* `Ye.selectivePotentialSearchDomain`: the lower bounds $z$ with strictly feasible dual trial.
* `Ye.IsSelectiveDualPotentialSearchUpdate`: the dual update of Step 2.

## Main results

* `Ye.exists_selectivePotentialSearch_gap_le_or_update`: the search returns a tolerance point or an
  accepted dual pair.
* `Ye.IsSelectiveDualPotentialSearchUpdate.residual_large`: after an accepted update the residual
  exceeds the threshold of Lemma 4.8.
-/

open Matrix Set
open scoped BigOperators Matrix

namespace Ye

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

private abbrev l2 {ι : Type*} (u : ι → ℝ) : EuclideanSpace ℝ ι := WithLp.toLp 2 u

omit [Fintype m] [DecidableEq n] in
private theorem selectivePotential_one_products (ρ : ℝ) (x s : n → ℝ) :
    lpPrimalDualPotential ρ (fun _ => 1) (fun i => x i * s i) =
      lpPrimalDualPotential ρ x s := by
  simp only [lpPrimalDualPotential, dotProduct, one_mul]

/-- The admissible selective dual search parameters give strictly feasible dual trials. -/
def selectivePotentialSearchDomain (P : LinearProgram m n) (x d : n → ℝ)
    (K : Matrix m m ℝ) (ρ : ℝ) : Set ℝ :=
  {z | selectivePotentialDualTrial P x d K z ρ ∈ P.dualInterior}

/-- A dual trial satisfies the dual affine equations by construction. -/
theorem mem_selectivePotentialSearchDomain_iff (P : LinearProgram m n)
    (x d : n → ℝ) (K : Matrix m m ℝ) (z ρ : ℝ) :
    z ∈ selectivePotentialSearchDomain P x d K ρ ↔
      ∀ i, 0 < (selectivePotentialDualTrial P x d K z ρ).2 i := by
  change _ ∈ P.dualInterior ↔ _
  rw [LinearProgram.mem_dualInterior]
  exact and_iff_right (add_sub_cancel _ _)

/-- A nonempty selective dual search finds a tolerance point or attains a minimum. -/
theorem exists_selectivePotentialSearch_gap_le_or_isMinOn [Nonempty n] (P : LinearProgram m n)
    {x : n → ℝ} (hx : ∀ i, 0 < x i) (d : n → ℝ) (K : Matrix m m ℝ)
    {ρ ε : ℝ} (hρ : 0 < ρ) (hε : 0 < ε) :
    let D := selectivePotentialSearchDomain P x d K ρ
    let f := fun z => lpPrimalDualPotential ρ x (selectivePotentialDualTrial P x d K z ρ).2
    D.Nonempty →
      (∃ z ∈ D, x ⬝ᵥ (selectivePotentialDualTrial P x d K z ρ).2 ≤ ε) ∨ ∃ z ∈ D, IsMinOn f D z := by
  let D := selectivePotentialSearchDomain P x d K ρ
  let f := fun z => lpPrimalDualPotential ρ x (selectivePotentialDualTrial P x d K z ρ).2
  let Dscale := diagonal d
  let B := P.A * Dscale * Dscale
  let β : ℝ := Fintype.card n + ρ
  let y₁ := K *ᵥ (B *ᵥ fun i ↦ (x i)⁻¹)
  let y₂ := K *ᵥ (B *ᵥ P.c)
  let y₀ := y₂ - (P.primalObjective x / β) • y₁
  let s₀ := P.c - P.Aᵀ *ᵥ y₀
  let dy := P.Aᵀ *ᵥ y₁
  let a : n → ℝ := fun i => x i * s₀ i
  let b : n → ℝ := fun i => -(x i * dy i) / β
  let w : ℝ → n → ℝ := fun t i => a i + t * b i
  let S : Set ℝ := {t ∈ (Set.univ : Set ℝ) | ∀ i, 0 < w t i}
  change D.Nonempty → (∃ z ∈ D, x ⬝ᵥ (selectivePotentialDualTrial P x d K z ρ).2 ≤ ε) ∨
    ∃ z ∈ D, IsMinOn f D z
  intro hne
  have hy (z : ℝ) : (selectivePotentialDualTrial P x d K z ρ).1 = y₀ + (z / β) • y₁ := by
    change y₂ - ((P.primalObjective x - z) / β) • y₁ = _
    ext i
    simp only [y₀, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, sub_div]
    ring
  have hprod (z : ℝ) (i : n) : w z i = x i * (selectivePotentialDualTrial P x d K z ρ).2 i := by
    let y := (selectivePotentialDualTrial P x d K z ρ).1
    change a i + z * b i = x i * (P.c - P.Aᵀ *ᵥ y) i
    have hj : y = y₀ + (z / β) • y₁ := hy z
    rw [hj, mulVec_add, mulVec_smul]
    simp only [a, b, s₀, dy, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hS (t : ℝ) : t ∈ S ↔ t ∈ D := by
    change (t ∈ (Set.univ : Set ℝ) ∧ ∀ i, 0 < w t i) ↔ t ∈ D
    simp only [mem_univ, true_and, D, mem_selectivePotentialSearchDomain_iff, hprod]
    exact ⟨fun h i => pos_of_mul_pos_right (h i) (hx i).le, fun h i => mul_pos (hx i) (h i)⟩
  have hS₀ : S.Nonempty := by
    obtain ⟨t, ht⟩ := hne
    exact ⟨t, (hS t).mpr ht⟩
  have hg (z : ℝ) : (∑ i, w z i) = x ⬝ᵥ (selectivePotentialDualTrial P x d K z ρ).2 := by
    simp only [hprod, dotProduct]
  have hpot (z : ℝ) : lpPrimalDualPotential ρ (fun _ => 1) (w z) = f z := by
    have hw : w z = fun i => x i * (selectivePotentialDualTrial P x d K z ρ).2 i := funext (hprod z)
    rw [hw, selectivePotential_one_products]
  rcases exists_gap_le_or_isMinOn_affineProductPotential isClosed_univ a b hρ hε hS₀ with
    ⟨t, ht, htol⟩ | ⟨t, ht, hmin⟩
  · left
    exact ⟨t, (hS t).mp ht, (hg t) ▸ htol⟩
  · right
    refine ⟨t, (hS t).mp ht, isMinOn_iff.mpr fun u hu => ?_⟩
    rw [← hpot t, ← hpot u]
    exact isMinOn_iff.mp hmin u ((hS u).mpr hu)

/-- The accepted dual state is the old pair if no strictly feasible trial
improves it, or a strictly improving minimizer of the selective dual family. -/
def IsSelectiveDualPotentialSearchUpdate (P : LinearProgram m n) (ρ : ℝ)
    (q : PrimalDualPotentialState P) (d : n → ℝ) (K : Matrix m m ℝ)
    (ys : (m → ℝ) × (n → ℝ)) : Prop :=
  let D := selectivePotentialSearchDomain P q.x d K ρ
  let f := fun z ↦ lpPrimalDualPotential ρ q.x (selectivePotentialDualTrial P q.x d K z ρ).2
  (ys = q.ys ∧ ∀ z ∈ D, q.potential ρ ≤ f z) ∨
    ∃ z ∈ D, ys = selectivePotentialDualTrial P q.x d K z ρ ∧ IsMinOn f D z ∧ f z < q.potential ρ

/-- The accepted dual solution is no worse than the incumbent or any
strictly feasible member of the selective family. -/
theorem IsSelectiveDualPotentialSearchUpdate.potential_le
    {P : LinearProgram m n} {ρ : ℝ} {q : PrimalDualPotentialState P}
    {d : n → ℝ} {K : Matrix m m ℝ} {ys : (m → ℝ) × (n → ℝ)}
    (h : IsSelectiveDualPotentialSearchUpdate P ρ q d K ys) :
    let D := selectivePotentialSearchDomain P q.x d K ρ
    let f := fun z ↦ lpPrimalDualPotential ρ q.x (selectivePotentialDualTrial P q.x d K z ρ).2
    lpPrimalDualPotential ρ q.x ys.2 ≤ q.potential ρ ∧
      ∀ z ∈ D, lpPrimalDualPotential ρ q.x ys.2 ≤ f z := by
  rcases h with ⟨rfl, hbest⟩ | ⟨z, _, rfl, hmin, hbetter⟩
  · exact ⟨le_rfl, hbest⟩
  · exact ⟨hbetter.le, isMinOn_iff.mp hmin⟩

/-- The selective dual search returns a tolerance point or an accepted dual
pair, including when no strictly feasible member of the family exists. -/
theorem exists_selectivePotentialSearch_gap_le_or_update [Nonempty n]
    (P : LinearProgram m n) (q : PrimalDualPotentialState P) (d : n → ℝ) (K : Matrix m m ℝ)
    {ρ ε : ℝ} (hρ : 0 < ρ) (hε : 0 < ε) :
    (∃ z ∈ selectivePotentialSearchDomain P q.x d K ρ,
      P.dualityGap q.x (selectivePotentialDualTrial P q.x d K z ρ) ≤ ε) ∨
    ∃ ys ∈ P.dualInterior, IsSelectiveDualPotentialSearchUpdate P ρ q d K ys := by
  let D := selectivePotentialSearchDomain P q.x d K ρ
  let f := fun z ↦ lpPrimalDualPotential ρ q.x (selectivePotentialDualTrial P q.x d K z ρ).2
  by_cases hD : D.Nonempty
  · rcases exists_selectivePotentialSearch_gap_le_or_isMinOn P q.primalInterior.2 d K hρ hε hD with
      ⟨z, hz, htol⟩ | ⟨z, hz, hmin⟩
    · left
      refine ⟨z, hz, ?_⟩
      rw [LinearProgram.dualityGap_eq_dotProduct q.primalInterior.1
        (show selectivePotentialDualTrial P q.x d K z ρ ∈ P.dualInterior from hz).1]
      exact htol
    · right
      by_cases hbetter : f z < q.potential ρ
      · exact ⟨selectivePotentialDualTrial P q.x d K z ρ, hz,
          Or.inr ⟨z, hz, rfl, hmin, hbetter⟩⟩
      · exact ⟨q.ys, q.dualInterior, Or.inl ⟨rfl, fun t ht ↦
          (le_of_not_gt hbetter).trans (isMinOn_iff.mp hmin t ht)⟩⟩
  · exact Or.inr ⟨q.ys, q.dualInterior, Or.inl ⟨rfl, fun z hz ↦ (hD ⟨z, hz⟩).elim⟩⟩

/-- The fixed primal step follows a sufficiently large residual. A small
residual at the accepted objective would yield a feasible selective dual
trial with strictly lower potential, contradicting the dual search. -/
theorem IsSelectiveDualPotentialSearchUpdate.residual_large [Nonempty n]
    {P : LinearProgram m n} {q : PrimalDualPotentialState P} {d : n → ℝ}
    {K : Matrix m m ℝ} {ys : (m → ℝ) × (n → ℝ)}
    (h : IsSelectiveDualPotentialSearchUpdate P (Real.sqrt (Fintype.card n : ℝ)) q d K ys)
    (hys : ys ∈ P.dualInterior) :
    selectivePotentialResidualThreshold (Fintype.card n) ≤
      ‖l2 (selectivePotentialResidual P q.x d K (P.dualObjective ys)
        (Real.sqrt (Fintype.card n : ℝ)))‖ := by
  by_contra! hsmall
  let mid : PrimalDualPotentialState P := ⟨q.x, ys, q.primalInterior, hys⟩
  obtain ⟨htrial, hdec⟩ := selectivePotentialDualTrial_decreases mid d K hsmall
  have hb := h.potential_le.2 (P.dualObjective ys) htrial
  have hm : mid.potential (Real.sqrt (Fintype.card n : ℝ)) =
      lpPrimalDualPotential (Real.sqrt (Fintype.card n : ℝ)) q.x ys.2 := rfl
  rw [hm] at hdec
  linarith only [hb, hdec]

end Ye
