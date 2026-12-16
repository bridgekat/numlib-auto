/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter05.Section03.Optimum

/-!
# Ye, Section 5.3.2: Uniqueness on the homogeneous central path

Theorem 5.9(i) of [ye1997interior], uniqueness. For two feasible points of (HSDP) with $Xs = \mu e$
and $\tau\kappa = \mu$, the skew pairing gives
$(x - x')^T(s - s') + (\tau - \tau')(\kappa - \kappa') = 0$, while each product of differences is
nonpositive, so the positive blocks agree. Independent rows of $A$ then determine $y$.

## Main definitions

* `Ye.IsHomogeneousSelfDualCentralPoint`: a strictly feasible point with all products equal to
  $\mu$.

## Main results

* Theorem 5.9(i), `Ye.homogeneousSelfDualCentralPoint_unique`: the central point is unique.
* `Ye.homogeneousSelfDualUnitStart_centralPoint`: the all-ones start is the central point at
  $\mu = 1$.

## Deviations from the source

* **Theorem 5.9(i)** (correction). Uniqueness assumes independent rows of $A$; no counterexample has
  been formalized. See `Ye.homogeneousSelfDualCentralPoint_unique`.
-/

namespace Ye

open Matrix Set

variable {m n : Type*} [Fintype m] [Fintype n]

/-- A strictly feasible embedded point with all products equal to the
prescribed central-path parameter. -/
def IsHomogeneousSelfDualCentralPoint (P : LinearProgram m n)
    (o : HomogeneousSelfDualOffsets m n) (μ : ℝ) (q : HomogeneousSelfDualPoint m n) : Prop :=
  q ∈ homogeneousSelfDualInterior P o ∧
    (∀ i, q.x i * q.s i = μ) ∧ q.tau * q.kappa = μ

private theorem sub_mul_sub_eq_of_products {x s y t μ : ℝ}
    (hx : x ≠ 0) (hy : y ≠ 0) (hxs : x * s = μ) (hyt : y * t = μ) :
    (x - y) * (s - t) = -(μ / (x * y)) * (x - y) ^ 2 := by
  have hs : s = μ / x := (eq_div_iff hx).mpr (by simpa only [mul_comm s x] using hxs)
  have ht : t = μ / y := (eq_div_iff hy).mpr (by simpa only [mul_comm t y] using hyt)
  rw [hs, ht]
  field_simp [hx, hy]
  ring

/-- **Theorem 5.9(i)** of [ye1997interior], uniqueness. Independent original
constraint rows determine the free multipliers once the positive blocks
agree. The initial normalization gap is positive.

**Correction.** The source asserts uniqueness of the central point in part (i) with no
assumption on $A$. Its proof gives uniqueness of $(x, \tau, s, \kappa)$, but the free
multiplier $y$ is determined only up to $\ker A^T$. Here uniqueness assumes independent rows
of $A$. The printed form is not established here, and no counterexample has been
formalized. -/
theorem homogeneousSelfDualCentralPoint_unique {P : LinearProgram m n}
    (hA : LinearIndependent ℝ P.A) {o : HomogeneousSelfDualOffsets m n} (ho : 0 < o.gap)
    {μ : ℝ} (hμ : 0 < μ) {q r : HomogeneousSelfDualPoint m n}
    (hq : IsHomogeneousSelfDualCentralPoint P o μ q)
    (hr : IsHomogeneousSelfDualCentralPoint P o μ r) : q = r := by
  have hqg := homogeneousSelfDual_gap hq.1.1
  have hrg := homogeneousSelfDual_gap hr.1.1
  have hm := homogeneousSelfDualAffine_pairing hq.1.1 hr.1.1
  have hdiff : (q.x - r.x) ⬝ᵥ (q.s - r.s) +
      (q.tau - r.tau) * (q.kappa - r.kappa) = 0 := by
    rw [sub_dotProduct, dotProduct_sub, dotProduct_sub]
    unfold homogeneousSelfDualObjective at hqg hrg
    linear_combination hqg + hrg - hm
  have hformula (i : n) : (q.x i - r.x i) * (q.s i - r.s i) =
      -(μ / (q.x i * r.x i)) * (q.x i - r.x i) ^ 2 :=
    sub_mul_sub_eq_of_products (hq.1.2.1 i).ne' (hr.1.2.1 i).ne' (hq.2.1 i) (hr.2.1 i)
  have hτformula : (q.tau - r.tau) * (q.kappa - r.kappa) =
      -(μ / (q.tau * r.tau)) * (q.tau - r.tau) ^ 2 :=
    sub_mul_sub_eq_of_products hq.1.2.2.1.ne' hr.1.2.2.1.ne' hq.2.2 hr.2.2
  have hn (i : n) : (q.x i - r.x i) * (q.s i - r.s i) ≤ 0 := by
    rw [hformula]
    exact mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (div_nonneg hμ.le (mul_nonneg (hq.1.2.1 i).le (hr.1.2.1 i).le)))
      (sq_nonneg _)
  have hnτ : (q.tau - r.tau) * (q.kappa - r.kappa) ≤ 0 := by
    rw [hτformula]
    exact mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (div_nonneg hμ.le (mul_nonneg hq.1.2.2.1.le hr.1.2.2.1.le)))
      (sq_nonneg _)
  have hsum : (q.x - r.x) ⬝ᵥ (q.s - r.s) ≤ 0 := Finset.sum_nonpos fun i _ ↦ hn i
  have hsum₀ : (q.x - r.x) ⬝ᵥ (q.s - r.s) = 0 := le_antisymm hsum
    (by linarith only [hdiff, hnτ])
  have hsum' : ∑ i, -((q.x i - r.x i) * (q.s i - r.s i)) = 0 := by
    rw [Finset.sum_neg_distrib]
    exact neg_eq_zero.mpr hsum₀
  have hon (i : n) : (q.x i - r.x i) * (q.s i - r.s i) = 0 := by
    have h := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ neg_nonneg.mpr (hn i))).mp hsum'
      i (Finset.mem_univ i)
    exact neg_eq_zero.mp h
  have heqX : q.x = r.x := by
    funext i
    have h := hon i
    rw [hformula] at h
    have hne : -(μ / (q.x i * r.x i)) ≠ 0 :=
      (neg_neg_of_pos (div_pos hμ (mul_pos (hq.1.2.1 i) (hr.1.2.1 i)))).ne
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp h).resolve_left hne))
  have heqτ : q.tau = r.tau := by
    have h : (q.tau - r.tau) * (q.kappa - r.kappa) = 0 := by linarith only [hdiff, hsum₀]
    rw [hτformula] at h
    have hne : -(μ / (q.tau * r.tau)) ≠ 0 :=
      (neg_neg_of_pos (div_pos hμ (mul_pos hq.1.2.2.1 hr.1.2.2.1))).ne
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp h).resolve_left hne))
  have heqS : q.s = r.s := by
    funext i
    apply mul_left_cancel₀ (hr.1.2.1 i).ne'
    rw [← show q.x i = r.x i from congrFun heqX i, hq.2.1]
    rw [heqX, hr.2.1]
  have heqκ : q.kappa = r.kappa := by
    apply mul_left_cancel₀ hr.1.2.2.1.ne'
    exact (heqτ ▸ hq.2.2).trans hr.2.2.symm
  have heqθ : q.theta = r.theta := by
    rw [heqX, heqS, heqτ, heqκ, hrg] at hqg
    exact mul_left_cancel₀ ho.ne' hqg.symm
  have heqAt : P.Aᵀ *ᵥ q.y = P.Aᵀ *ᵥ r.y := by
    have hqS := hq.1.1.2.1
    have hrS := hr.1.1.2.1
    rw [heqτ, heqθ, heqS, ← hrS] at hqS
    exact neg_injective (add_right_cancel (sub_left_inj.mp hqS))
  have heqY : q.y = r.y := by
    rw [← vecMul_transpose, transpose_transpose, ← vecMul_transpose, transpose_transpose] at heqAt
    exact (Matrix.vecMul_injective_iff.mpr hA) heqAt
  cases q
  cases r
  simp only [HomogeneousSelfDualPoint.mk.injEq]
  exact ⟨heqY, heqX, heqτ, heqθ, heqS, heqκ⟩


/-- The prescribed central parameter equals the mean complementarity. -/
theorem IsHomogeneousSelfDualCentralPoint.mean_eq {P : LinearProgram m n}
    {o : HomogeneousSelfDualOffsets m n} {μ : ℝ} {q : HomogeneousSelfDualPoint m n}
    (h : IsHomogeneousSelfDualCentralPoint P o μ q) : homogeneousSelfDualMean q = μ := by
  have hsum : q.x ⬝ᵥ q.s = (Fintype.card n : ℝ) * μ := by
    simp [dotProduct, h.2.1, nsmul_eq_mul]
  unfold homogeneousSelfDualMean
  rw [hsum, h.2.2]
  rw [show (Fintype.card n : ℝ) * μ + μ = (Fintype.card n + 1) * μ by ring]
  exact mul_div_cancel_left₀ _ (by positivity)

/-- Positive central points are exactly the points of the homogeneous
central path, with the mean supplying the path parameter. -/
theorem mem_homogeneousCentralPath_iff_exists {P : LinearProgram m n}
    {o : HomogeneousSelfDualOffsets m n} {q : HomogeneousSelfDualPoint m n} :
    q ∈ homogeneousCentralPath P o ↔ ∃ μ > 0, IsHomogeneousSelfDualCentralPoint P o μ q := by
  constructor
  · intro h
    have hx : 0 ≤ q.x := fun i ↦ (h.1.2.1 i).le
    have hs : 0 ≤ q.s := fun i ↦ (h.1.2.2.2.1 i).le
    have hμ : 0 < homogeneousSelfDualMean q := div_pos
      (add_pos_of_nonneg_of_pos (dotProduct_nonneg_of_nonneg hx hs)
        (mul_pos h.1.2.2.1 h.1.2.2.2.2)) (by positivity)
    exact ⟨_, hμ, h⟩
  · rintro ⟨μ, _, h⟩
    exact ⟨h.1, fun i ↦ (h.2.1 i).trans h.mean_eq.symm, h.2.2.trans h.mean_eq.symm⟩

/-- The prescribed all-ones initialization lies at parameter one of the
homogeneous central path. -/
theorem homogeneousSelfDualUnitStart_centralPoint (P : LinearProgram m n) :
    IsHomogeneousSelfDualCentralPoint P (homogeneousSelfDualOffsets P 1 0 1) 1
      ⟨0, 1, 1, 1, 1, 1⟩ := by
  refine ⟨homogeneousSelfDualStart_mem_interior P 1 0 1 (fun _ ↦ one_pos) (fun _ ↦ one_pos),
    fun i ↦ ?_, one_mul 1⟩
  change (1 : ℝ) * 1 = 1
  exact one_mul _

end Ye
