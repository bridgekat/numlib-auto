/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter10.Section05.BasisPerturbation

/-!
# Ye, Section 10.5.2: Failure with an incorrect complementarity partition

This module refutes Theorem 10.3 of [ye1997interior] for an arbitrary guess of the partition. For
the LP minimizing $x_2$ subject to $x_1 + x_2 = 1$, $x \ge 0$, whose unique optimal basis is
$\{1\}$, the guess $\{2\}$ makes $\{2\}$ an optimal basis of the perturbed problem (10.18) at
interior iterates with arbitrarily small gap.

## Main results

* `Ye.theorem_10_3_wrongPartition_counterexample`: the counterexample.
-/

namespace Ye

open Matrix Set LinearProgram

/-- Counterexample to **Theorem 10.3** of [ye1997interior] for an arbitrary partition guess. For
every $\delta > 0$ there are an LP, a strictly feasible primal $x$ and dual $(y, s)$ with $x^T s \le
\delta$, and a basis $B$ that is optimal for the perturbed problem (10.18) built from the guess $B$
but not optimal for the original LP. -/
theorem theorem_10_3_wrongPartition_counterexample (δ : ℝ) (hδ : 0 < δ) :
    ∃ (P : LinearProgram Unit (Fin 2)) (x : Fin 2 → ℝ)
      (ys : (Unit → ℝ) × (Fin 2 → ℝ)) (B : Set (Fin 2)),
      x ∈ P.primalInterior ∧ ys ∈ P.dualInterior ∧ x ⬝ᵥ ys.2 ≤ δ ∧
      (basisIdentificationPerturbation P B x ys).IsOptimalBasis B ∧ ¬ P.IsOptimalBasis B := by
  let t := min (δ / 4) (1 / 4)
  have ht : 0 < t := lt_min (by positivity) (by norm_num)
  have htδ : t ≤ δ / 4 := min_le_left _ _
  have ht₁ : t ≤ 1 / 4 := min_le_right _ _
  let A : Matrix Unit (Fin 2) ℝ := fun _ _ ↦ 1
  let c : Fin 2 → ℝ := ![0, 1]
  let P : LinearProgram Unit (Fin 2) := ⟨A, fun _ ↦ 1, c⟩
  let x : Fin 2 → ℝ := ![1 - t, t]
  let ys : (Unit → ℝ) × (Fin 2 → ℝ) := (fun _ ↦ -t, ![t, 1 + t])
  let B : Set (Fin 2) := {1}
  have hxpos (i : Fin 2) : 0 < x i := by
    fin_cases i <;> simp [x] <;> linarith only [ht, ht₁]
  have hspos (i : Fin 2) : 0 < ys.2 i := by
    fin_cases i <;> simp [ys] <;> linarith only [ht]
  have hpr : x ∈ P.primalInterior := by
    refine P.mem_primalInterior.mpr ⟨?_, hxpos⟩
    funext i
    simp [P, A, x, mulVec, dotProduct, Fin.sum_univ_two]
  have hdu : ys ∈ P.dualInterior := by
    refine P.mem_dualInterior.mpr ⟨?_, hspos⟩
    funext i
    fin_cases i <;> simp [P, A, c, ys, mulVec, dotProduct, Matrix.transpose]
  have hgap : x ⬝ᵥ ys.2 ≤ δ := by
    change (∑ i, x i * ys.2 i) ≤ δ
    rw [Fin.sum_univ_two]
    simp only [x, ys, Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith only [htδ, hδ]
  have hB : P.IsColumnBasis B := by
    constructor
    · apply LinearIndepOn.singleton
      change (fun _ : Unit ↦ (1 : ℝ)) ≠ 0
      exact fun he ↦ one_ne_zero (congrFun he ())
    · apply top_unique
      intro u _
      have hu : P.Aᵀ 1 ∈ Submodule.span ℝ (P.Aᵀ '' B) :=
        Submodule.subset_span ⟨1, by simp [B], rfl⟩
      have he : u () • P.Aᵀ 1 = u := by
        funext i
        cases i
        simp [P, A, Matrix.transpose]
      exact he ▸ Submodule.smul_mem _ (u ()) hu
  have hbad := basisIdentificationPerturbation_strictlyComplementary P B hxpos hspos
  refine ⟨P, x, ys, B, hpr, hdu, hgap, ?_, ?_⟩
  · refine ⟨B.indicator x, ⟨hB, hbad.1, fun i hi ↦ by simp [hi]⟩,
      (ys.1, Bᶜ.indicator ys.2), hbad.2.1, fun i hi ↦ by simp [hi]⟩
  · rintro ⟨_, _, ⟨y, s⟩, hfeas, hz⟩
    have he := (P.mem_dualFeasible.mp hfeas).1
    have hs₀ := (P.mem_dualFeasible.mp hfeas).2 0
    have hs₁ := hz 1 (by simp [B])
    have hy₀ := congrFun he 0
    have hy₁ := congrFun he 1
    simp [P, A, c, mulVec, dotProduct, Matrix.transpose] at hy₀ hy₁
    change 0 ≤ s 0 at hs₀
    change s 1 = 0 at hs₁
    linarith only [hy₀, hy₁, hs₀, hs₁]

end Ye
