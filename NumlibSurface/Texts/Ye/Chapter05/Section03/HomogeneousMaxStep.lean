/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter05.Section03.NewtonRay

/-!
# Ye, Section 5.3.2: A predictor ray with no maximal interior step

Equation (5.16) of [ye1997interior] takes the largest predictor step that stays in the neighborhood
$\mathcal{N}(2\eta)$. Since the neighborhood requires strict positivity, the set of admissible steps
can be open. This module gives a one-variable example whose admissible steps form $[0, 1)$.

## Main results

* `Ye.homogeneousMaxPredictorStep_counterexample`: the admissible steps of a predictor ray are
  exactly $[0, 1)$.
-/

open Matrix Set

namespace Ye

/-- **Equation (5.16)** of [ye1997interior], counterexample to the existence of the maximal
step. For the one-variable LP with no equality constraints and $c = 0$, the all-ones homogeneous
point lies in $\mathcal{N}(1/4)$, and its predictor direction admits exactly the steps
$t \in [0, 1)$ in $\mathcal{N}(1/2)$. -/
theorem homogeneousMaxPredictorStep_counterexample :
    ∃ (P : LinearProgram PEmpty Unit) (d : HomogeneousSelfDualPoint PEmpty Unit),
      LinearIndependent ℝ P.A ∧
      let o := homogeneousSelfDualOffsets P 1 0 1
      let q : HomogeneousSelfDualPoint PEmpty Unit := ⟨0, 1, 1, 1, 1, 1⟩
      q ∈ homogeneousCentralNeighborhood P o (1 / 4) ∧
      homogeneousSelfDualNewtonSystem P o q 0 (homogeneousSelfDualMean q) d ∧
      {t : ℝ | 0 ≤ t ∧ homogeneousSelfDualRay q d t ∈ homogeneousCentralNeighborhood P o (1 / 2)} =
        Set.Ico 0 1 := by
  let P : LinearProgram PEmpty Unit := ⟨0, 0, 0⟩
  let q : HomogeneousSelfDualPoint PEmpty Unit := ⟨0, 1, 1, 1, 1, 1⟩
  let d : HomogeneousSelfDualPoint PEmpty Unit := ⟨0, 0, 0, -1, -1, -1⟩
  let o := homogeneousSelfDualOffsets P 1 0 1
  have hd : homogeneousSelfDualNewtonSystem P o q 0 (homogeneousSelfDualMean q) d := by
    norm_num [homogeneousSelfDualNewtonSystem, homogeneousSelfDualAffine, o, P, q, d,
      homogeneousSelfDualOffsets, dotProduct]
  have hray (t : ℝ) : homogeneousSelfDualRay q d t ∈ homogeneousCentralNeighborhood P o (1 / 2) ↔
      t < 1 := by
    constructor
    · intro h
      have hκ := h.1.2.2.2.2
      simpa only [homogeneousSelfDualRay, q, d, mul_neg, mul_one, ← sub_eq_add_neg,
        sub_pos] using hκ
    · intro ht
      have h : 0 < 1 - t := sub_pos.mpr ht
      refine ⟨⟨homogeneousSelfDualRay_affine (homogeneousSelfDualStart_affine P 1 0 1) hd.1 t,
        ?_, ?_, ?_, ?_⟩, ?_⟩
      · intro i
        norm_num [homogeneousSelfDualRay, q, d]
      · norm_num [homogeneousSelfDualRay, q, d]
      · intro i
        simpa [homogeneousSelfDualRay, q, d, sub_eq_add_neg] using h
      · simpa [homogeneousSelfDualRay, q, d, sub_eq_add_neg] using h
      · have hmean : homogeneousSelfDualMean (homogeneousSelfDualRay q d t) = 1 - t := by
          unfold homogeneousSelfDualMean
          norm_num [homogeneousSelfDualRay, q, d, dotProduct]
          ring
        rw [hmean]
        norm_num [homogeneousSelfDualRay, q, d]
        nlinarith only [sq_nonneg (1 - t)]
  refine ⟨P, d, linearIndependent_empty_type, ?_, hd, ?_⟩
  · refine ⟨homogeneousSelfDualStart_mem_interior P 1 0 1 (by simp) (by simp), ?_⟩
    norm_num [homogeneousSelfDualMean, dotProduct, q]
  · ext t
    exact and_congr_right (fun _ ↦ hray t)

/-- The interval $[0, 1)$ of admissible steps in
`Ye.homogeneousMaxPredictorStep_counterexample` has no greatest element. -/
theorem homogeneousAdmissibleInterval_no_maximum : ¬ ∃ t : ℝ, IsGreatest (Set.Ico 0 1) t := by
  rintro ⟨t, ht, hu⟩
  have hs : (t + 1) / 2 ∈ Set.Ico (0 : ℝ) 1 := by
    exact ⟨by linarith only [ht.1], by linarith only [ht.2]⟩
  have h := hu hs
  linarith only [h, ht.2]

end Ye
