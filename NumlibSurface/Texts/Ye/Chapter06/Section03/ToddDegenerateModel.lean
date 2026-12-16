/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter06.Section02.GaussianGeneralPosition
import NumlibSurface.Texts.Ye.Chapter06.Section03.Threshold

/-!
# Ye, Section 6.3.2: Todd's planted degenerate linear program

This module defines Todd's degenerate random LP model of [ye1997interior] and proves the corrected
Proposition 6.20. The matrix $A$ has independent standard Gaussian entries, and the data are
$b = A\hat x$ and $c = \hat s + A^T\hat\pi$ for planted vectors $\hat x = (|u|, 0)$ and
$\hat s = (0, |v|)$ with standard Gaussian $u$ and $v$. Normalizing the planted pair gives a
strictly self-complementary solution of (HSDP), whose minimal positive magnitude is computed with
the quantities $\hat\xi$ and $\hat\rho$ of (6.27).

## Main definitions

* `Ye.toddDegenerateProgram`: the LP determined by the planted pair.
* `Ye.toddDegenerateModel`: the joint law of the data.
* Equation (6.27), `Ye.toddPlantedSum` and `Ye.toddPlantedMinimum`: the quantities $\hat\rho$ and
  $\hat\xi$.

## Main results

* Proposition 6.20, `Ye.proposition_6_20`: the planted point is a strictly self-complementary
  solution with $\xi_h^* = \frac{n+1}{\hat\rho}\min(1, \hat\xi)$.
* `Ye.proposition_6_20_printed_bound`: the printed bound $\xi_h^* \ge \hat\xi/\hat\rho$ when
  $\hat\xi \le n + 1$.

## Deviations from the source

* **Proposition 6.20** (correction). The source prints $\xi_h^* \ge \hat\xi/\hat\rho$, which ignores
  the homogenizing coordinate; the value is $\frac{n+1}{\hat\rho}\min(1, \hat\xi)$. See
  `Ye.proposition_6_20_counterexample`.
-/

open Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped Matrix

namespace Ye

section Planting

variable {m p z : Type*} [Fintype m] [Fintype p] [Fintype z]

/-- The planted primal variable uses the first block of columns. -/
def toddPlantedPrimal (u : p → ℝ) : p ⊕ z → ℝ := Sum.elim (fun i ↦ |u i|) 0

/-- The planted dual slack uses the second block of columns. -/
def toddPlantedSlack (v : z → ℝ) : p ⊕ z → ℝ := Sum.elim 0 (fun i ↦ |v i|)

/-- The equations of Todd's model determine `b` and `c` from the planted values. -/
def toddDegenerateProgram (A : Matrix m (p ⊕ z) ℝ) (u : p → ℝ) (v : z → ℝ)
    (π : m → ℝ) : LinearProgram m (p ⊕ z) :=
  ⟨A, A *ᵥ toddPlantedPrimal u, toddPlantedSlack v + Aᵀ *ᵥ π⟩

/-- The joint law samples independent standard Gaussian matrix entries and
support coordinates. Taking absolute values in the planted vectors produces
the half-normal law. The multiplier coordinates have the common law `ν`,
which can be a point mass at zero. -/
noncomputable def toddDegenerateModel (m p z : Type*) [Fintype m] [Fintype p] [Fintype z]
    (ν : Measure ℝ) : Measure (Matrix m (p ⊕ z) ℝ × ((p → ℝ) × (z → ℝ)) × (m → ℝ)) :=
  (gaussianColumnMatrixLaw m (p ⊕ z)).prod
    (((Measure.pi fun _ : p ↦ gaussianReal 0 1).prod
      (Measure.pi fun _ : z ↦ gaussianReal 0 1)).prod (Measure.pi fun _ : m ↦ ν))

/-- The Todd input product is a probability law when the scalar multiplier law is. -/
instance toddDegenerateModel_probability (m p z : Type*) [Fintype m] [Fintype p] [Fintype z]
    (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (toddDegenerateModel m p z ν) := by
  unfold toddDegenerateModel
  infer_instance

/-- Equation (6.27), the sum used to normalize the planted homogeneous point. -/
def toddPlantedSum (x s : p ⊕ z → ℝ) : ℝ := 1 + (1 : p ⊕ z → ℝ) ⬝ᵥ x + (1 : p ⊕ z → ℝ) ⬝ᵥ s

/-- Equation (6.27), the smallest planted positive coordinate. -/
noncomputable def toddPlantedMinimum [Nonempty (p ⊕ z)] (x s : p ⊕ z → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun i ↦ x i + s i)

/-- Todd's normalized point has zero artificial coordinate and scalar slack. -/
noncomputable def toddHomogeneousPoint (x s : p ⊕ z → ℝ) (π : m → ℝ) :
    HomogeneousSelfDualPoint m (p ⊕ z) :=
  let a := ((Fintype.card (p ⊕ z) : ℝ) + 1) / toddPlantedSum x s
  ⟨a • π, a • x, a, 0, a • s, 0⟩

/-- In the planted instance the primal and dual solutions are feasible with zero gap. -/
theorem toddDegenerateProgram_planted_pair (A : Matrix m (p ⊕ z) ℝ)
    (u : p → ℝ) (v : z → ℝ) (π : m → ℝ) :
    let P := toddDegenerateProgram A u v π
    let x := toddPlantedPrimal (z := z) u
    let s := toddPlantedSlack (p := p) v
    x ∈ P.primalFeasible ∧ (π, s) ∈ P.dualFeasible ∧ P.c ⬝ᵥ x = P.b ⬝ᵥ π := by
  intro P x s
  have hx : 0 ≤ x := fun i ↦ by cases i <;> simp [x, toddPlantedPrimal]
  have hs : 0 ≤ s := fun i ↦ by cases i <;> simp [s, toddPlantedSlack]
  have hxs : s ⬝ᵥ x = 0 := by
    unfold dotProduct
    exact Finset.sum_eq_zero (fun i _ ↦ by
      cases i <;> simp [x, s, toddPlantedPrimal, toddPlantedSlack])
  refine ⟨⟨rfl, hx⟩, ⟨add_comm _ _, hs⟩, ?_⟩
  change (s + Aᵀ *ᵥ π) ⬝ᵥ x = (A *ᵥ x) ⬝ᵥ π
  rw [add_dotProduct, hxs, zero_add, dotProduct_comm (Aᵀ *ᵥ π),
    dotProduct_transpose_mulVec, dotProduct_comm π]

private theorem toddPlantedSum_pos {x s : p ⊕ z → ℝ} (hx : 0 ≤ x) (hs : 0 ≤ s) :
    0 < toddPlantedSum x s := by
  have h₁ := dotProduct_nonneg_of_nonneg (show 0 ≤ (1 : p ⊕ z → ℝ) by exact fun _ ↦ zero_le_one) hx
  have h₂ := dotProduct_nonneg_of_nonneg (show 0 ≤ (1 : p ⊕ z → ℝ) by exact fun _ ↦ zero_le_one) hs
  unfold toddPlantedSum
  linarith

/-- The planted point solves the normalized homogeneous embedding. -/
theorem toddHomogeneousPoint_strict (A : Matrix m (p ⊕ z) ℝ)
    (u : p → ℝ) (v : z → ℝ) (π : m → ℝ) (hu : ∀ i, u i ≠ 0) (hv : ∀ i, v i ≠ 0) :
    IsHomogeneousTerminationSolution (toddDegenerateProgram A u v π)
      (toddHomogeneousPoint (toddPlantedPrimal u) (toddPlantedSlack v) π) := by
  let P := toddDegenerateProgram A u v π
  let x := toddPlantedPrimal (z := z) u
  let s := toddPlantedSlack (p := p) v
  let N := (Fintype.card (p ⊕ z) : ℝ) + 1
  let a := N / toddPlantedSum x s
  let q := toddHomogeneousPoint x s π
  let o := homogeneousSelfDualOffsets P 1 0 1
  obtain ⟨⟨hA, hx⟩, ⟨hS, hs⟩, hzero⟩ := toddDegenerateProgram_planted_pair A u v π
  have ha : 0 < a := div_pos (by dsimp [N]; positivity) (toddPlantedSum_pos hx hs)
  let r := -(o.b ⬝ᵥ q.y) + o.c ⬝ᵥ q.x - o.z * q.tau
  have hq : homogeneousSelfDualAffine P o q r := by
    unfold homogeneousSelfDualAffine
    change P.A *ᵥ (a • x) - a • P.b + (0 : ℝ) • o.b = 0 ∧
      -(P.Aᵀ *ᵥ (a • π)) + a • P.c - (0 : ℝ) • o.c = a • s ∧
      P.b ⬝ᵥ (a • π) - P.c ⬝ᵥ (a • x) + o.z * 0 = 0 ∧ _
    refine ⟨?_, ?_, ?_, rfl⟩
    · rw [mulVec_smul, hA, sub_self, zero_smul, add_zero]
    · rw [mulVec_smul, zero_smul, sub_zero, ← smul_neg, ← smul_add, ← hS]
      congr 1
      abel
    · rw [dotProduct_smul, dotProduct_smul, hzero, sub_self, mul_zero, add_zero]
  have hn := homogeneousSelfDualAffine_pairing (homogeneousSelfDualStart_affine P 1 0 1) hq
  change (1 : p ⊕ z → ℝ) ⬝ᵥ (a • s) + (a • x) ⬝ᵥ (1 : p ⊕ z → ℝ) +
    1 * 0 + a * 1 + 1 * r + 0 * -o.gap = 0 at hn
  rw [dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, dotProduct_comm x] at hn
  have hnorm : a * toddPlantedSum x s = N :=
    div_mul_cancel₀ _ (toddPlantedSum_pos hx hs).ne'
  have hr : r = -o.gap := by
    change r = - (homogeneousSelfDualOffsets P 1 0 1).gap
    rw [homogeneousSelfDualOffsets_unitStart]
    change r = -N
    unfold toddPlantedSum at hnorm
    linarith only [hn, hnorm, mul_add a 1 ((1 : p ⊕ z → ℝ) ⬝ᵥ x),
      mul_add a (1 + (1 : p ⊕ z → ℝ) ⬝ᵥ x) ((1 : p ⊕ z → ℝ) ⬝ᵥ s)]
  rw [hr] at hq
  refine ⟨⟨hq, smul_nonneg ha.le hx, ha.le, smul_nonneg ha.le hs, le_rfl⟩, rfl, ?_⟩
  rintro (i | i)
  · cases i with
    | inl i =>
      change 0 < a * |u i| + a * 0
      rw [mul_zero, add_zero]
      exact mul_pos ha (abs_pos.mpr (hu i))
    | inr i =>
      change 0 < a * 0 + a * |v i|
      rw [mul_zero, zero_add]
      exact mul_pos ha (abs_pos.mpr (hv i))
  · exact add_pos_of_pos_of_nonneg ha (le_refl 0)

/-- **Proposition 6.20** of [ye1997interior]. Consider an instance of Todd's degenerate model with
planted values $u$ and $v$ whose coordinates are nonzero, and let $\hat x$, $\hat s$ be the planted
optimal pair. Then the normalized point built from $(\hat x, \hat s, \hat\pi)$ is a strictly
self-complementary solution of (HSDP), and its minimal positive magnitude is
$$\xi_h^* = \frac{n+1}{\hat\rho}\min(1, \hat\xi),$$
with $\hat\rho$ and $\hat\xi$ as in (6.27).

**Correction.** The source states that some strictly self-complementary solution has
$\xi_h^* \ge \hat\xi/\hat\rho$. The homogenizing coordinate $\tau^* = (n+1)/\hat\rho$ also enters
the minimum, and the printed bound fails when $\hat\xi$ is large: see
`Ye.proposition_6_20_counterexample`. The printed bound holds when $\hat\xi \le n + 1$, by
`Ye.proposition_6_20_printed_bound`. -/
theorem proposition_6_20 [Nonempty (p ⊕ z)] (A : Matrix m (p ⊕ z) ℝ)
    (u : p → ℝ) (v : z → ℝ) (π : m → ℝ) (hu : ∀ i, u i ≠ 0) (hv : ∀ i, v i ≠ 0) :
    let x := toddPlantedPrimal (z := z) u
    let s := toddPlantedSlack (p := p) v
    let q := toddHomogeneousPoint x s π
    IsHomogeneousTerminationSolution (toddDegenerateProgram A u v π) q ∧
      homogeneousTerminationSize q =
        (((Fintype.card (p ⊕ z) : ℝ) + 1) / toddPlantedSum x s) *
          min 1 (toddPlantedMinimum x s) := by
  intro x s q
  refine ⟨toddHomogeneousPoint_strict A u v π hu hv, ?_⟩
  obtain ⟨⟨_, hx⟩, ⟨_, hs⟩, _⟩ := toddDegenerateProgram_planted_pair A u v π
  let a := ((Fintype.card (p ⊕ z) : ℝ) + 1) / toddPlantedSum x s
  have ha : 0 < a := div_pos (by positivity) (toddPlantedSum_pos hx hs)
  let f (j : (p ⊕ z) ⊕ Unit) := homogeneousTerminationPrimal q j + homogeneousSelfDualSkewSlack q j
  have hf (i : p ⊕ z) : f (Sum.inl i) = a * (x i + s i) := by
    change a * x i + a * s i = _
    ring
  have hg : f (Sum.inr ()) = a := add_zero _
  change Finset.univ.inf' Finset.univ_nonempty f = a * min 1 (toddPlantedMinimum x s)
  apply le_antisymm
  · have h₁ : Finset.univ.inf' Finset.univ_nonempty f ≤ a := by
      rw [← hg]
      exact Finset.inf'_le _ (Finset.mem_univ _)
    obtain ⟨i, hi, hξ⟩ := Finset.exists_mem_eq_inf' (f := fun i ↦ x i + s i) Finset.univ_nonempty
    have h₂ : Finset.univ.inf' Finset.univ_nonempty f ≤ a * toddPlantedMinimum x s := by
      rw [toddPlantedMinimum, hξ, ← hf i]
      exact Finset.inf'_le _ (Finset.mem_univ _)
    rcases le_total 1 (toddPlantedMinimum x s) with h | h
    · rw [min_eq_left h, mul_one]
      exact h₁
    · rw [min_eq_right h]
      exact h₂
  · apply Finset.le_inf'
    intro j _
    rcases j with i | ⟨⟩
    · rw [hf]
      exact mul_le_mul_of_nonneg_left
        ((min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ i))) ha.le
    · rw [hg]
      simpa using mul_le_mul_of_nonneg_left (min_le_left (1 : ℝ) (toddPlantedMinimum x s)) ha.le

/-- The bound printed in **Proposition 6.20** of [ye1997interior] under an extra hypothesis. If the
planted values have nonzero coordinates and $\hat\xi \le n + 1$, the planted normalized point is a
strictly self-complementary solution of (HSDP) with $\xi_h^* \ge \hat\xi/\hat\rho$. -/
theorem proposition_6_20_printed_bound [Nonempty (p ⊕ z)]
    (A : Matrix m (p ⊕ z) ℝ) (u : p → ℝ) (v : z → ℝ) (π : m → ℝ)
    (hu : ∀ i, u i ≠ 0) (hv : ∀ i, v i ≠ 0)
    (hξ : toddPlantedMinimum (toddPlantedPrimal u) (toddPlantedSlack v) ≤
      (Fintype.card (p ⊕ z) : ℝ) + 1) :
    let x := toddPlantedPrimal (z := z) u
    let s := toddPlantedSlack (p := p) v
    IsHomogeneousTerminationSolution (toddDegenerateProgram A u v π) (toddHomogeneousPoint x s π) ∧
      toddPlantedMinimum x s / toddPlantedSum x s ≤
        homogeneousTerminationSize (toddHomogeneousPoint x s π) := by
  intro x s
  let ξ := toddPlantedMinimum x s
  let N := (Fintype.card (p ⊕ z) : ℝ) + 1
  obtain ⟨⟨_, hx⟩, ⟨_, hs⟩, _⟩ := toddDegenerateProgram_planted_pair A u v π
  have hρ := toddPlantedSum_pos hx hs
  have hn : 1 ≤ N := by dsimp [N]; linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card (p ⊕ z))]
  have hξ₀ : 0 ≤ ξ := by
    apply Finset.le_inf'
    exact fun i _ ↦ add_nonneg (hx i) (hs i)
  have hcomp : ξ ≤ N * min 1 ξ := by
    rcases le_total ξ 1 with hlo | hhi
    · rw [min_eq_right hlo]
      exact le_mul_of_one_le_left hξ₀ hn
    · rw [min_eq_left hhi, mul_one]
      exact hξ
  obtain ⟨hstrict, hsize⟩ := proposition_6_20 A u v π hu hv
  refine ⟨hstrict, ?_⟩
  rw [hsize, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right hcomp hρ.le

private theorem stdGaussian_scalarProduct_ae_all_ne_zero (ι : Type*) [Fintype ι] :
    ∀ᵐ u ∂Measure.pi (fun _ : ι ↦ gaussianReal 0 1), ∀ i, u i ≠ 0 := by
  let : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have h : ∀ᵐ x ∂gaussianReal 0 1, x ≠ 0 := by
    rw [ae_iff]
    simp
  exact Filter.eventually_all.2 (fun i ↦
    (measurePreserving_eval (fun _ : ι ↦ gaussianReal 0 1) i).quasiMeasurePreserving.ae h)

/-- The two Gaussian support samples have nonzero coordinates almost surely. -/
theorem toddDegenerateModel_ae_support_ne_zero (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    ∀ᵐ a ∂toddDegenerateModel m p z ν, (∀ i, a.2.1.1 i ≠ 0) ∧ (∀ i, a.2.1.2 i ≠ 0) := by
  let μA := gaussianColumnMatrixLaw m (p ⊕ z)
  let μp := Measure.pi (fun _ : p ↦ gaussianReal 0 1)
  let μz := Measure.pi (fun _ : z ↦ gaussianReal 0 1)
  let μπ := Measure.pi (fun _ : m ↦ ν)
  have hpair : MeasurePreserving (fun a : Matrix m (p ⊕ z) ℝ × ((p → ℝ) × (z → ℝ)) ×
      (m → ℝ) ↦ a.2.1) (toddDegenerateModel m p z ν) (μp.prod μz) :=
    (measurePreserving_fst (μ := μp.prod μz) (ν := μπ)).comp
      (measurePreserving_snd (μ := μA) (ν := (μp.prod μz).prod μπ))
  have hp := ((measurePreserving_fst (μ := μp) (ν := μz)).comp hpair).quasiMeasurePreserving.ae
    (stdGaussian_scalarProduct_ae_all_ne_zero p)
  have hz := ((measurePreserving_snd (μ := μp) (ν := μz)).comp hpair).quasiMeasurePreserving.ae
    (stdGaussian_scalarProduct_ae_all_ne_zero z)
  exact hp.and hz

/-- Almost every Todd sample gives the normalized strictly self-complementary point
constructed from the pair of planted optimal solutions. -/
theorem toddDegenerateModel_ae_strict (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    ∀ᵐ a ∂toddDegenerateModel m p z ν,
      IsHomogeneousTerminationSolution (toddDegenerateProgram a.1 a.2.1.1 a.2.1.2 a.2.2)
        (toddHomogeneousPoint (toddPlantedPrimal a.2.1.1) (toddPlantedSlack a.2.1.2) a.2.2) :=
  (toddDegenerateModel_ae_support_ne_zero ν).mono (fun _ h ↦
    toddHomogeneousPoint_strict _ _ _ _ h.1 h.2)

end Planting

end Ye
