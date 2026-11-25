/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter02.AlgebraicMultigrid

/-! # Algebraically smooth error and direct AMG interpolation

The full row sum printed in §2.5.3 can give arbitrarily poor approximation of
an algebraically smooth error. Off-diagonal normalization gives exact
interpolation after a fine-only sweep when all fine couplings go to strong
coarse neighbors.
-/

namespace ElmanSilvesterWathen.Chapter02

open Matrix

open scoped Matrix

noncomputable section

local notation "L" => Matrix.toEuclideanLin
local notation "V₂" => EuclideanSpace ℝ (Fin 2)

/-- A single graph edge with a scalar reaction term on each node. -/
def amgTwoNodeShift (δ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1 + δ, -1; -1, 1 + δ]

/-- Positive reaction makes the two-node graph operator positive definite. -/
theorem amgTwoNodeShift_posDef {δ : ℝ} (hδ : 0 < δ) : (amgTwoNodeShift δ).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_iff_isSymm.mpr ?_, fun x hx => ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> rfl
  · have hnonzero : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra! hn
      apply hx
      funext i
      fin_cases i
      · exact hn.1
      · exact hn.2
    have hs : 0 < x 0 ^ 2 + x 1 ^ 2 := by
      rcases hnonzero with h | h
      · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg _)
      · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h)
    rw [show star x ⬝ᵥ (amgTwoNodeShift δ *ᵥ x) =
        (x 0 - x 1) ^ 2 + δ * (x 0 ^ 2 + x 1 ^ 2) by
      norm_num [dotProduct, mulVec, Fin.sum_univ_two, Pi.star_apply, amgTwoNodeShift]
      ring]
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hδ hs)

/-- The two-node reaction–diffusion family belongs to the symmetric
M-matrix class used by the AMG strength heuristic. -/
theorem amgTwoNodeShift_isStieltjes {δ : ℝ} (hδ : 0 < δ) : (amgTwoNodeShift δ).IsStieltjes := by
  refine ⟨amgTwoNodeShift_posDef hδ, fun i j hij => ?_⟩
  fin_cases i <;> fin_cases j <;> simp_all [amgTwoNodeShift]

/-- Index zero is the coarse variable in the two-node example. -/
def amgTwoNodeCoarse : Finset (Fin 2) := {0}

private def twoNodeOne : V₂ := WithLp.toLp 2 (fun _ : Fin 2 => (1 : ℝ))

/-- The two-node damped Jacobi error operator with weight $1/2$. -/
def amgTwoNodeDampedJacobi (δ : ℝ) : Module.End ℝ V₂ :=
  L (1 - (2 * (1 + δ))⁻¹ • amgTwoNodeShift δ)

private abbrev twoNodeStrong (δ : ℝ) := amgStrongConnections (amgTwoNodeShift δ) (1 / 4)

/-- Printed direct interpolation at strength threshold $1/4$ on the two-node splitting. -/
abbrev amgTwoNodePrintedInterpolation (δ : ℝ) :=
  amgDirectInterpolation (amgTwoNodeShift δ) (twoNodeStrong δ) amgTwoNodeCoarse

private def twoNodeCoarseIndex : ↥amgTwoNodeCoarse := ⟨0, by simp [amgTwoNodeCoarse]⟩

private theorem twoNodeStrong_fine (δ : ℝ) :
    (0 : Fin 2) ∈ twoNodeStrong δ 1 := by
  have hn : amgTwoNodeShift δ 1 0 ≠ 0 := by norm_num [amgTwoNodeShift]
  obtain ⟨j, hj, hmax⟩ := amgOffDiagonalMax_attains (amgTwoNodeShift δ)
    (show (0 : Fin 2) ≠ 1 by decide) hn
  have hj₀ : j = 0 := by fin_cases j <;> simp_all
  subst j
  rw [amgStrongConnections_mem, hmax]
  norm_num [amgTwoNodeShift]

private theorem twoNodeCoarse_inter_strong (δ : ℝ) :
    amgTwoNodeCoarse ∩ twoNodeStrong δ 1 = amgTwoNodeCoarse := by
  apply Finset.inter_eq_left.mpr
  intro j hj
  have hj₀ : j = 0 := by simpa [amgTwoNodeCoarse] using hj
  exact hj₀ ▸ twoNodeStrong_fine δ

/-- The printed transfer in the example satisfies its diagonal and strong
coarse-neighbor denominator preconditions. -/
theorem amgTwoNodePrintedInterpolation_admissible {δ : ℝ} (hδ : 0 < δ) :
    amgDirectInterpolationAdmissible (amgTwoNodeShift δ)
      (amgStrongConnections (amgTwoNodeShift δ) (1 / 4)) amgTwoNodeCoarse := by
  intro i hi
  have hi₁ : i = 1 := by fin_cases i <;> simp_all [amgTwoNodeCoarse]
  subst i
  refine ⟨(show 0 < 1 + δ by positivity).ne', ?_⟩
  rw [amgInterpolationDenominator, twoNodeCoarse_inter_strong]
  norm_num [amgTwoNodeCoarse, amgTwoNodeShift]

private theorem twoNodePrinted_fine (δ : ℝ) (y : ↥amgTwoNodeCoarse → ℝ) :
    (amgTwoNodePrintedInterpolation δ *ᵥ y) 1 = -(δ / (1 + δ)) * y twoNodeCoarseIndex := by
  have hs : amgInterpolationScale (amgTwoNodeShift δ) (twoNodeStrong δ)
      amgTwoNodeCoarse 1 = -δ := by
    rw [amgInterpolationScale, amgInterpolationDenominator, twoNodeCoarse_inter_strong]
    norm_num [Fin.sum_univ_two, amgTwoNodeCoarse, amgTwoNodeShift, div_neg]
  have hunique (j : ↥amgTwoNodeCoarse) : j = twoNodeCoarseIndex := by
    apply Subtype.ext
    simpa [amgTwoNodeCoarse, twoNodeCoarseIndex] using j.property
  rw [Matrix.mulVec, dotProduct, Fintype.sum_eq_single twoNodeCoarseIndex]
  · have hf : (1 : Fin 2) ∉ amgTwoNodeCoarse := by decide
    have hc : twoNodeCoarseIndex.val ∈ twoNodeStrong δ 1 := twoNodeStrong_fine δ
    simp only [amgTwoNodePrintedInterpolation, amgDirectInterpolation, ite_eq_right hf,
      ite_eq_left hc, hs]
    change -(-δ) * (-1 / (1 + δ)) * y twoNodeCoarseIndex = _
    ring
  · intro j hj
    exact (hj (hunique j)).elim

private theorem twoNodeOne_apply (i : Fin 2) : twoNodeOne i = 1 := rfl

private theorem twoNodeOne_nonzero : twoNodeOne ≠ 0 := by
  intro h
  have he := congrArg (fun x : V₂ => x 0) h
  norm_num [twoNodeOne_apply] at he

private theorem twoNodeShift_apply_one (δ : ℝ) :
    L (amgTwoNodeShift δ) twoNodeOne = δ • twoNodeOne := by
  ext i
  fin_cases i <;>
    norm_num [Matrix.toEuclideanLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      amgTwoNodeShift, twoNodeOne, PiLp.smul_apply, smul_eq_mul]

private theorem twoNodeOne_is_smooth {δ ρ : ℝ} (hδ : 0 < δ) (hρ : δ ≤ 1 - ρ) :
    twoNodeOne ∈ amgAlgebraicallySmoothError (amgTwoNodeDampedJacobi δ) ρ := by
  let t := 1 - δ / (2 * (1 + δ))
  have hd : 1 ≤ 2 * (1 + δ) := by linarith
  have ht : ρ ≤ t := by
    dsimp only [t]
    linarith [div_le_self hδ.le hd]
  refine amgAlgebraicallySmoothError_mem_of_eigenmode _ (ht.trans (le_abs_self t)) ?_
  rw [amgTwoNodeDampedJacobi, map_sub, map_smul, Matrix.toEuclideanLin_one, LinearMap.sub_apply,
    LinearMap.id_apply, LinearMap.smul_apply, twoNodeShift_apply_one, smul_smul]
  nth_rw 1 [← one_smul ℝ twoNodeOne]
  rw [← sub_smul]
  dsimp only [t]
  rw [div_eq_mul_inv, mul_comm δ]

private theorem twoNodePrinted_error {δ : ℝ} (hδ : 0 < δ) (y : ↥amgTwoNodeCoarse → ℝ) :
    1 ≤ ‖twoNodeOne - WithLp.toLp 2 (amgTwoNodePrintedInterpolation δ *ᵥ y)‖ := by
  let w : V₂ := twoNodeOne - WithLp.toLp 2 (amgTwoNodePrintedInterpolation δ *ᵥ y)
  by_cases hy : 0 ≤ y twoNodeCoarseIndex
  · have he : w 1 = 1 + δ / (1 + δ) * y twoNodeCoarseIndex := by
      change 1 - (amgTwoNodePrintedInterpolation δ *ᵥ y) 1 = _
      rw [twoNodePrinted_fine]
      ring
    have hw : 1 ≤ w 1 := by
      rw [he]
      exact le_add_of_nonneg_right (mul_nonneg (div_nonneg hδ.le (by positivity)) hy)
    exact hw.trans ((le_abs_self _).trans (by
      simpa only [Real.norm_eq_abs] using (PiLp.norm_apply_le w (1 : Fin 2))))
  · have he : w 0 = 1 - y twoNodeCoarseIndex := by
      change 1 - (amgTwoNodePrintedInterpolation δ *ᵥ y) twoNodeCoarseIndex.val = _
      rw [amgDirectInterpolation_mulVec_coarse]
    have hw : 1 ≤ w 0 := by rw [he]; linarith
    exact hw.trans ((le_abs_self _).trans (by
      simpa only [Real.norm_eq_abs] using (PiLp.norm_apply_le w (0 : Fin 2))))

/-- **Section 2.5.3** of [elman2014finite]. For any retained-amplitude cutoff
below one, this positive-definite family has a smooth mode with arbitrarily
small residual and Euclidean distance at least one from the interpolated
coarse space under the printed full-row normalization. -/
theorem amgDirectInterpolation_smooth_counterexample {ρ τ : ℝ} (hρ : ρ < 1) (hτ : 0 < τ) :
    ∃ (δ : ℝ) (e : V₂), 0 < δ ∧ (amgTwoNodeShift δ).PosDef ∧
      e ∈ amgAlgebraicallySmoothError (amgTwoNodeDampedJacobi δ) ρ ∧
      ‖L (amgTwoNodeShift δ) e‖ < τ ∧
      ∀ y : ↥amgTwoNodeCoarse → ℝ,
        1 ≤ ‖e - WithLp.toLp 2 (amgTwoNodePrintedInterpolation δ *ᵥ y)‖ := by
  have hn : 0 < ‖twoNodeOne‖ := norm_pos_iff.mpr twoNodeOne_nonzero
  let δ := min (1 - ρ) (τ / (2 * ‖twoNodeOne‖))
  have hδ : 0 < δ := lt_min (by linarith) (div_pos hτ (by positivity))
  refine ⟨δ, twoNodeOne, hδ, amgTwoNodeShift_posDef hδ,
    twoNodeOne_is_smooth hδ (min_le_left _ _), ?_, twoNodePrinted_error hδ⟩
  rw [twoNodeShift_apply_one, norm_smul, Real.norm_eq_abs, abs_of_pos hδ]
  have hle : δ * (2 * ‖twoNodeOne‖) ≤ τ :=
    (le_div_iff₀ (by positivity : 0 < 2 * ‖twoNodeOne‖)).mp (min_le_right _ _)
  nlinarith only [hτ, hle]

/-- The printed direct interpolation admits no uniform residual-based
approximation constant on the algebraically smooth modes of this family. -/
theorem amgDirectInterpolation_no_uniform_smooth_approximation {ρ : ℝ} (hρ : ρ < 1) :
    ¬ ∃ K : ℝ, 0 ≤ K ∧ ∀ δ : ℝ, 0 < δ → ∀ e : V₂,
      e ∈ amgAlgebraicallySmoothError (amgTwoNodeDampedJacobi δ) ρ →
      ∃ y : ↥amgTwoNodeCoarse → ℝ,
        ‖e - WithLp.toLp 2 (amgTwoNodePrintedInterpolation δ *ᵥ y)‖ ≤
          K * ‖L (amgTwoNodeShift δ) e‖ := by
  rintro ⟨K, hK, happrox⟩
  have hK' : 0 < K + 1 := by linarith
  obtain ⟨δ, e, hδ, _, hsmooth, hres, herr⟩ :=
    amgDirectInterpolation_smooth_counterexample hρ (one_div_pos.mpr hK')
  obtain ⟨y, hy⟩ := happrox δ hδ e hsmooth
  have hnorm := norm_nonneg (L (amgTwoNodeShift δ) e)
  have hr : (K + 1) * ‖L (amgTwoNodeShift δ) e‖ < 1 := by
    rw [mul_comm]
    exact (lt_div_iff₀ hK').mp hres
  linarith [herr y]

section OffDiagonalNormalization

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Replace the printed numerator by the off-diagonal row sum while retaining
the coarse injection and the strong coarse-neighbor denominator. -/
def amgOffDiagonalDirectInterpolation (A : Matrix ι ι ℝ) (strong : ι → Finset ι)
    (C : Finset ι) : Matrix ι (↥C) ℝ :=
  fun i j =>
    if i ∈ C then
      if i = j.val then 1 else 0
    else if j.val ∈ strong i then
      -((∑ q ∈ Finset.univ.erase i, A i q) / amgInterpolationDenominator A strong C i) *
        (A i j.val / A i i)
    else 0

/-- The off-diagonal normalization leaves the coarse injection unchanged. -/
@[simp] theorem amgOffDiagonalDirectInterpolation_mulVec_coarse (A : Matrix ι ι ℝ)
    (strong : ι → Finset ι) (C : Finset ι) (z : ↥C → ℝ) (i : ↥C) :
    (amgOffDiagonalDirectInterpolation A strong C *ᵥ z) i.val = z i := by
  rw [← amgDirectInterpolation_mulVec_coarse A strong C z i]
  simp only [Matrix.mulVec, dotProduct, amgOffDiagonalDirectInterpolation,
    amgDirectInterpolation, ite_eq_left i.property]

/-- Fine-only Jacobi leaves a coarse variable fixed and divides the fine
residual by its own diagonal. -/
def amgFineJacobi (A : Matrix ι ι ℝ) (C : Finset ι) : Matrix ι ι ℝ :=
  Matrix.diagonal fun i => if i ∈ C then 0 else (A i i)⁻¹

private theorem amgOffDiagonalDirectInterpolation_mulVec_fine (A : Matrix ι ι ℝ)
    (strong : ι → Finset ι) (C : Finset ι) (ha : amgDirectInterpolationAdmissible A strong C)
    {i : ι} (hi : i ∉ C) (hrow : ∀ j ≠ i, A i j ≠ 0 → j ∈ C ∩ strong i) (e : ι → ℝ) :
    (amgOffDiagonalDirectInterpolation A strong C *ᵥ fun j : ↥C => e j.val) i =
      -(∑ j ∈ Finset.univ.erase i, A i j * e j) / A i i := by
  have hsub : C ∩ strong i ⊆ Finset.univ.erase i := by
    intro j hj
    have hne : j ≠ i := fun h => hi (h ▸ (Finset.mem_inter.mp hj).1)
    exact Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩
  have hsum (v : ι → ℝ) :
      (∑ j ∈ C ∩ strong i, A i j * v j) = ∑ j ∈ Finset.univ.erase i, A i j * v j := by
    refine Finset.sum_subset hsub fun j hj hnot => ?_
    have hz : A i j = 0 := by
      by_contra hn
      exact hnot (hrow j (Finset.mem_erase.mp hj).1 hn)
    rw [hz, zero_mul]
  have hoff : (∑ j ∈ Finset.univ.erase i, A i j) = amgInterpolationDenominator A strong C i := by
    simpa only [mul_one, amgInterpolationDenominator] using (hsum (fun _ => 1)).symm
  have hcoe :
      (∑ j : ↥C with j.val ∈ strong i, A i j.val * e j.val) =
        ∑ j ∈ C ∩ strong i, A i j * e j := by
    rw [Finset.sum_filter]
    change (∑ j : ↥C, (fun k : ι => if k ∈ strong i then A i k * e k else 0) j.val) = _
    refine (Finset.sum_coe_sort C (fun k : ι => if k ∈ strong i then A i k * e k else 0)).trans ?_
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter]
  calc
    _ = ∑ j : ↥C with j.val ∈ strong i, (-1 / A i i) * (A i j.val * e j.val) := by
      simp only [Matrix.mulVec, dotProduct, amgOffDiagonalDirectInterpolation, ite_eq_right hi,
        hoff, div_self (ha i hi).2, Finset.sum_filter, ite_mul, zero_mul]
      apply Finset.sum_congr rfl
      intro j _
      split_ifs <;> ring
    _ = _ := by
      rw [← Finset.mul_sum, hcoe, hsum e]
      ring

/-- If each fine row couples only to strong coarse neighbors, its exact
fine-only Jacobi update is off-diagonal direct interpolation of the
retained coarse data. -/
theorem amgOffDiagonalDirectInterpolation_fineSweep (A : Matrix ι ι ℝ)
    (strong : ι → Finset ι) (C : Finset ι) (ha : amgDirectInterpolationAdmissible A strong C)
    (hrow : ∀ i ∉ C, ∀ j ≠ i, A i j ≠ 0 → j ∈ C ∩ strong i) (e : ι → ℝ) :
    (1 - amgFineJacobi A C * A) *ᵥ e =
      amgOffDiagonalDirectInterpolation A strong C *ᵥ fun j : ↥C => e j.val := by
  funext i
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec]
  simp only [amgFineJacobi, Pi.sub_apply, mulVec_diagonal]
  by_cases hi : i ∈ C
  · rw [ite_eq_left hi, zero_mul, sub_zero]
    exact (amgOffDiagonalDirectInterpolation_mulVec_coarse A strong C
      (fun j : ↥C => e j.val) ⟨i, hi⟩).symm
  · rw [ite_eq_right hi, amgOffDiagonalDirectInterpolation_mulVec_fine A strong C ha hi
      (hrow i hi)]
    have hs : (A *ᵥ e) i = (∑ j ∈ Finset.univ.erase i, A i j * e j) + A i i * e i :=
      (Finset.sum_erase_add Finset.univ (fun j => A i j * e j) (Finset.mem_univ i)).symm
    rw [hs]
    field_simp [(ha i hi).1]
    ring

/-- Under the fine-row support condition, one fine-only presweep followed by
the exact Galerkin correction solves the SPD system, with any postsweep count. -/
theorem amgOffDiagonalDirectInterpolation_twoGrid_exact (A : Matrix ι ι ℝ)
    (hA : A.PosDef) (strong : ι → Finset ι) (C : Finset ι)
    (ha : amgDirectInterpolationAdmissible A strong C)
    (hrow : ∀ i ∉ C, ∀ j ≠ i, A i j ≠ 0 → j ∈ C ∩ strong i)
    (s : ℕ) {b u : ι → ℝ} (hu : A *ᵥ u = b) (x : ι → ℝ) :
    algorithm_2_6 A (amgFineJacobi A C) (amgOffDiagonalDirectInterpolation A strong C)
      1 s b x = u := by
  let P := amgOffDiagonalDirectInterpolation A strong C
  have hP : Function.Injective P.mulVec := by
    intro z w h
    funext i
    simpa only [P, amgOffDiagonalDirectInterpolation_mulVec_coarse] using congrFun h i.val
  have hC := (poissonCoarseMatrix_posDef hA hP).isUnit
  have hkill (z : ↥C → ℝ) : poissonCoarseCorrection A P *ᵥ (P *ᵥ z) = 0 := by
    have hz : WithLp.toLp 2 (P *ᵥ z) ∈ LinearMap.ker (L (poissonCoarseCorrection A P)) := by
      rw [poissonCoarseCorrection_ker A P hA hC]
      exact ⟨WithLp.toLp 2 z, rfl⟩
    exact congrArg WithLp.ofLp (LinearMap.mem_ker.mp hz)
  apply (sub_eq_zero.mp ?_).symm
  rw [algorithm_2_6_error A (amgFineJacobi A C) P 1 s hu x, pow_one,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    amgOffDiagonalDirectInterpolation_fineSweep A strong C ha hrow]
  change _ *ᵥ (poissonCoarseCorrection A P *ᵥ (P *ᵥ _)) = _
  rw [hkill, Matrix.mulVec_zero]

end OffDiagonalNormalization

/-- On the same two-node family, off-diagonal normalization and fine-only
Jacobi give exact solution in one Galerkin two-grid cycle. -/
theorem amgTwoNode_corrected_twoGrid_exact {δ : ℝ} (hδ : 0 < δ) (s : ℕ)
    {b u : Fin 2 → ℝ} (hu : amgTwoNodeShift δ *ᵥ u = b) (x : Fin 2 → ℝ) :
    algorithm_2_6 (amgTwoNodeShift δ) (amgFineJacobi (amgTwoNodeShift δ) amgTwoNodeCoarse)
      (amgOffDiagonalDirectInterpolation (amgTwoNodeShift δ)
        (amgStrongConnections (amgTwoNodeShift δ) (1 / 4)) amgTwoNodeCoarse)
      1 s b x = u := by
  refine amgOffDiagonalDirectInterpolation_twoGrid_exact _ (amgTwoNodeShift_posDef hδ)
    _ _ (amgTwoNodePrintedInterpolation_admissible hδ) ?_ s hu x
  intro i hi j hji _
  have hi₁ : i = 1 := by fin_cases i <;> simp_all [amgTwoNodeCoarse]
  subst i
  have hj₀ : j = 0 := by fin_cases j <;> simp_all
  subst j
  exact Finset.mem_inter.mpr ⟨by simp [amgTwoNodeCoarse], twoNodeStrong_fine δ⟩

end

end ElmanSilvesterWathen.Chapter02
