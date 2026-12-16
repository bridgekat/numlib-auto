/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter05.Section02.DenseCompatibleLSE
import NumlibSurface.Texts.Ye.Chapter05.Section02.FiniteSelectiveBinary

/-!
# Ye, Section 5.2.2: Counted face projection with dependent rows

The projection of Section 5.2.2 of [ye1997interior] with solvers that need no rank assumption on
$A_P$, as in Exercise 5.3. On a full-row-rank LP the two minimizers are unique, so the counted test
agrees with the reference test, at cubic cost.

## Main results

* `Ye.lpDenseCompatibleTryExactTermination_eq_some`: the counted test returns the reference result.
* Theorem 5.4, `Ye.theorem_5_4_finite_selective_compatible_arithmetic`: the finite selective
  algorithm followed by one counted projection reaches an exact optimum within
  $396 n^3(\max(B/\sqrt n, 0) + 1)$ operations, where $B$ is its iteration budget.
-/

open Matrix Set WithLp
open scoped Matrix

namespace Ye

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- Use a compatible minimum-norm solve for the primal correction and
compatible augmented elimination for the dual correction. -/
noncomputable def lpDenseCompatibleFaceProjection {P : LinearProgram m n}
    (q : PrimalDualPotentialState P) (I : Finset n) :
    Option (LPOptimalFaceDisplacement (m := m) I) × ℕ := by
  classical
  let B := lpColumnBlock P.A I
  let C := lpColumnBlock P.A Iᶜ
  let Q := B * diagonal (fun i : I ↦ q.x i)
  let T := diagonal (fun j : ↥(Iᶜ) ↦ (q.ys.2 j)⁻¹) * Cᵀ
  let u := denseCompatibleMinNormSolve Q (C *ᵥ (fun j : ↥(Iᶜ) ↦ q.x j))
  let v := denseCompatibleLeastSquares T Bᵀ 0 (fun j : I ↦ q.ys.2 j)
  exact ((u.1.bind fun d ↦ v.1.map (fun y ↦ ⟨d, y⟩)),
    u.2 + v.2 + 4 * Fintype.card m * Fintype.card n + Fintype.card n)

/-- Every feasible pair of projection subproblems is solved, even when
the columns of the guessed primal block do not span the row space. -/
theorem lpDenseCompatibleFaceProjection_exists {P : LinearProgram m n}
    (q : PrimalDualPotentialState P) (I : Finset n)
    (h : ∃ d, IsLPOptimalFaceProjection q I d) :
    ∃ d, (lpDenseCompatibleFaceProjection q I).1 = some d ∧
      IsLPOptimalFaceProjection q I d := by
  classical
  let B := lpColumnBlock P.A I
  let C := lpColumnBlock P.A Iᶜ
  let Q := B * diagonal (fun i : I ↦ q.x i)
  let T := diagonal (fun j : ↥(Iᶜ) ↦ (q.ys.2 j)⁻¹) * Cᵀ
  let b := C *ᵥ fun j : ↥(Iᶜ) ↦ q.x j
  let d : I → ℝ := fun j ↦ q.ys.2 j
  obtain ⟨v, hv⟩ := h
  have hvP : Q *ᵥ v.primal = b := congrArg ofLp hv.1.feasible
  have hvD : Bᵀ *ᵥ v.multiplier = d := congrArg ofLp hv.2.feasible
  have hpp := denseCompatibleMinNormSolve_eq Q b ⟨v.primal, hvP⟩
  obtain ⟨y, hy, hysy⟩ := denseCompatibleLeastSquares_exists T Bᵀ 0 ⟨v.multiplier, hvD⟩
  let z := Q.pinv *ᵥ b
  refine ⟨⟨z, y⟩, ?_, ?_⟩
  · change Option.bind (denseCompatibleMinNormSolve Q b).1
      (fun w ↦ (denseCompatibleLeastSquares T Bᵀ 0 d).1.map
        (fun y ↦ LPOptimalFaceDisplacement.mk w y)) = _
    rw [hpp, hy]
    rfl
  · refine ⟨?_, ?_⟩
    · change IsLSESolution (1 : Matrix I I ℝ) 0 Q (toLp 2 b) (toLp 2 z)
      have hz : Q *ᵥ z = b := by
        rw [← hvP, show z = Q.pinv *ᵥ (Q *ᵥ v.primal) by rw [hvP],
          mulVec_mulVec, mulVec_mulVec, mul_pinv_mul_self]
      refine ⟨by rw [toEuclideanLin_toLp, hz], fun w hw ↦ ?_⟩
      simp only [toEuclideanLin_one_apply, sub_zero]
      have hLS : IsLeastSquaresSolution Q (toLp 2 b) w := by
        intro v
        rw [hw, sub_self, norm_zero]
        exact norm_nonneg _
      exact (isMinNormLeastSquaresSolution_pinv Q (toLp 2 b)).2 w hLS
    · simpa only [WithLp.toLp_zero] using hysy

/-- On a full-row-rank original LP, the relative primal and multiplier
least-squares minimizers are unique for every feasible guessed support. -/
theorem lpOptimalFaceProjection_unique {P : LinearProgram m n}
    (q : PrimalDualPotentialState P) (I : Finset n) (hA : Function.Injective P.Aᵀ.mulVec)
    {d d' : LPOptimalFaceDisplacement (m := m) I}
    (hd : IsLPOptimalFaceProjection q I d) (hd' : IsLPOptimalFaceProjection q I d') :
    d' = d := by
  classical
  have hpr : d'.primal = d.primal := hd'.primal_eq_pinv.trans hd.primal_eq_pinv.symm
  let B := lpColumnBlock P.A I
  let C := lpColumnBlock P.A Iᶜ
  let W := diagonal (fun j : ↥(Iᶜ) ↦ (q.ys.2 j)⁻¹)
  have hk : LinearMap.ker (W * Cᵀ).mulVecLin ⊓ LinearMap.ker Bᵀ.mulVecLin = ⊥ := by
    apply (Submodule.eq_bot_iff _).mpr
    intro w hw
    have hB : Bᵀ *ᵥ w = 0 := LinearMap.mem_ker.mp hw.2
    have hCw : W *ᵥ (Cᵀ *ᵥ w) = 0 := by
      rw [mulVec_mulVec]
      exact LinearMap.mem_ker.mp hw.1
    have hC : Cᵀ *ᵥ w = 0 := by
      funext j
      have h := congrFun hCw j
      unfold W at h
      rw [mulVec_diagonal, Pi.zero_apply] at h
      exact (mul_eq_zero.mp h).resolve_left (inv_ne_zero (q.dualInterior.2 j).ne')
    apply hA
    rw [mulVec_zero]
    rw [show B = lpColumnBlock P.A I from rfl, lpColumnBlock_transpose_mulVec] at hB
    rw [show C = lpColumnBlock P.A Iᶜ from rfl, lpColumnBlock_transpose_mulVec] at hC
    funext i
    by_cases hi : i ∈ I
    · exact congrFun hB ⟨i, hi⟩
    · exact congrFun hC ⟨i, Finset.mem_compl.mpr hi⟩
  have hdu : d'.multiplier = d.multiplier := congrArg ofLp
    (hd.2.eq_of_ker_inf_ker_eq_bot hd'.2 hk)
  cases d
  cases d'
  simp_all

/-- The counted test with compatible solves and exact acceptance. -/
noncomputable def lpDenseCompatibleTryExactTermination {P : LinearProgram m n}
    (q : PrimalDualPotentialState P) :
    Option ((n → ℝ) × ((m → ℝ) × (n → ℝ))) × ℕ := by
  classical
  let out := lpDenseCompatibleFaceProjection q (lpDominantPrimalSupport q.x q.ys.2)
  let result := out.1.bind fun d ↦
    if P.strictlyComplementary (d.primalPoint q) (d.dualPoint q) then
      some (d.primalPoint q, d.dualPoint q) else none
  exact (result, out.2 + 4 * Fintype.card m * Fintype.card n +
    12 * Fintype.card n + 2 * Fintype.card m)

/-- A successful reference test gives the same output in the counted
compatible implementation. Original full row rank suffices. -/
theorem lpDenseCompatibleTryExactTermination_eq_some {P : LinearProgram m n}
    (q : PrimalDualPotentialState P) (hA : Function.Injective P.Aᵀ.mulVec)
    {p : (n → ℝ) × ((m → ℝ) × (n → ℝ))} (hp : lpTryExactTermination q = some p) :
    (lpDenseCompatibleTryExactTermination q).1 = some p := by
  classical
  let I := lpDominantPrimalSupport q.x q.ys.2
  unfold lpTryExactTermination at hp
  change (projectOntoOptimalFace q I).bind _ = some p at hp
  cases he : projectOntoOptimalFace q I with
  | none => simp [he] at hp
  | some d =>
    have hd : IsLPOptimalFaceProjection q I d := by
      unfold projectOntoOptimalFace at he
      split at he
      next hv => exact Option.some.inj he ▸ Classical.choose_spec hv
      next => simp at he
    obtain ⟨d', hd', hs⟩ := lpDenseCompatibleFaceProjection_exists q I ⟨d, hd⟩
    have hev := lpOptimalFaceProjection_unique q I hA hd hs
    change (lpDenseCompatibleFaceProjection q I).1.bind _ = some p
    rw [hd', hev]
    simpa only [he] using hp

/-- Both exact compatible solves and the acceptance test cost cubic work
in the original column dimension. -/
theorem lpDenseCompatibleTryExactTermination_operations_le {P : LinearProgram m n}
    (q : PrimalDualPotentialState P) (hm : Fintype.card m ≤ Fintype.card n)
    (hn : 1 ≤ Fintype.card n) :
    (lpDenseCompatibleTryExactTermination q).2 ≤ 260 * (Fintype.card n) ^ 3 := by
  classical
  let I := lpDominantPrimalSupport q.x q.ys.2
  let B := lpColumnBlock P.A I
  let C := lpColumnBlock P.A Iᶜ
  let Q := B * diagonal (fun i : I ↦ q.x i)
  let T := diagonal (fun j : ↥(Iᶜ) ↦ (q.ys.2 j)⁻¹) * Cᵀ
  let b := C *ᵥ fun j : ↥(Iᶜ) ↦ q.x j
  let d : I → ℝ := fun j ↦ q.ys.2 j
  let M := Fintype.card m
  let N := Fintype.card n
  have hI : Fintype.card I ≤ N := Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  have hpart : Fintype.card (↥(Iᶜ)) + Fintype.card I = N := by
    simp [N, Nat.sub_add_cancel (Finset.card_le_univ I)]
  have hp := denseCompatibleMinNormSolve_operations_le Q b hm hI hn
  have hd := denseCompatibleLeastSquares_operations_le T Bᵀ 0 d
    (D := 2 * N) (by omega) (by omega)
  have hMN : M * N ≤ N ^ 2 := by simpa [pow_two] using Nat.mul_le_mul_right N hm
  have hNN : N ≤ N ^ 2 := by simpa [pow_two] using Nat.mul_le_mul_right N hn
  have hNc : N ^ 2 ≤ N ^ 3 := by
    rw [pow_succ _ 2]
    simpa [N] using Nat.mul_le_mul_left (N ^ 2) hn
  unfold lpDenseCompatibleTryExactTermination lpDenseCompatibleFaceProjection
  dsimp only
  change (denseCompatibleMinNormSolve Q b).2 + (denseCompatibleLeastSquares T Bᵀ 0 d).2 +
    4 * M * N + N + 4 * M * N + 12 * N + 2 * M ≤ 260 * N ^ 3
  nlinarith only [hp, hd, hMN, hNN, hNc, hm]


variable [DecidableEq m] [Nonempty n]

/-- **Theorem 5.4** of [ye1997interior], the finite selective algorithm
followed by one counted projection on the saved pair. The two projected
subproblems are solved even when the optimal primal block loses row rank. -/
theorem theorem_5_4_finite_selective_compatible_arithmetic
    (P : LinearProgram m n) (hA : LinearIndependent ℝ P.A)
    (hm : Fintype.card m ≤ Fintype.card n) (hb : P.b ≠ 0) (q₀ : PrimalDualPotentialState P)
    (hq₀ : ∀ i, selectiveTrialBalance n * q₀.gap ≤ q₀.x i * q₀.ys.2 i)
    {smin : ℝ} (hmin : 0 < smin) (hs : ∀ i, smin ≤ q₀.ys.2 i)
    {x : n → ℝ} {ys : (m → ℝ) × (n → ℝ)} (h : P.strictlyComplementary x ys)
    (I : Finset n) (hI : (↑I : Set n) = {i | 0 < x i})
    {ε : ℝ} (hε : 0 < ε) (hεbound : ε ≤ finiteSelectiveProjectionTolerance I q₀ smin) :
    let N : ℝ := Fintype.card n
    let B := rankOnePotentialIterationBudget q₀ ε / (9 / 250 : ℝ)
    let r := finiteSelectiveRun hA ε q₀
    ∃ k ≤ ⌈B⌉₊, (r k).1.point.gap ≤ ε ∧ (∀ j < k, ε < (r j).1.point.gap) ∧
      let updates := ∑ j ∈ Finset.range k, ((selectivePotentialResetIndices
        (r j).1 (r (j + 1)).1.point).card : ℝ)
      rankOnePotentialArithmeticCharge (Fintype.card m) (Fintype.card n) k updates 0 +
        (lpDenseCompatibleTryExactTermination (r k).2).2 ≤
          396 * N ^ 3 * (max (B / Real.sqrt N) 0 + 1) ∧
      ∃ p, (lpDenseCompatibleTryExactTermination (r k).2).1 = some p ∧
        p.1 ∈ P.primalOptimal ∧ p.2 ∈ P.dualOptimal ∧ P.dualityGap p.1 p.2 = 0 ∧
        (↑I : Set n) = {i | 0 < p.1 i} := by
  intro N B r
  have hinj : Function.Injective P.Aᵀ.mulVec := by
    change Function.Injective (fun z : m → ℝ ↦ P.Aᵀ *ᵥ z)
    simpa only [mulVec_transpose] using Matrix.vecMul_injective_of_linearIndependent hA
  obtain ⟨k, hk, hg, hfirst, p, hp, _, hsupport⟩ :=
    theorem_5_4_finite_selective hA hb q₀ hq₀ hmin hs h I hI hε hεbound
  have hcap := finiteSelectiveRun_arithmetic_le hA hm ε q₀ k
  have hcost : ((lpDenseCompatibleTryExactTermination (r k).2).2 : ℝ) ≤ 260 * N ^ 3 := by
    dsimp only [N]
    exact_mod_cast lpDenseCompatibleTryExactTermination_operations_le (r k).2 hm Fintype.card_pos
  let u := Real.sqrt N
  have hN : 1 ≤ N := by
    dsimp only [N]
    exact_mod_cast Fintype.card_pos (α := n)
  have hu : 0 < u := Real.sqrt_pos.mpr (zero_lt_one.trans_le hN)
  have huN : u ≤ N := Real.sqrt_le_self_iff.mpr (Or.inr hN)
  have hu₂ : u * u = N := Real.mul_self_sqrt (zero_le_one.trans hN)
  have hB : B ≤ u * max (B / u) 0 := by
    calc
      B = u * (B / u) := (mul_div_cancel₀ _ hu.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_left _ _) hu.le
  have hK : (k : ℝ) ≤ u * max (B / u) 0 + 1 := by
    have h0 : 0 ≤ u * max (B / u) 0 := mul_nonneg hu.le (le_max_right _ _)
    have hh : (k : ℝ) ≤ (⌈u * max (B / u) 0⌉₊ : ℝ) := by
      exact_mod_cast hk.trans (Nat.ceil_le_ceil hB)
    exact hh.trans (Nat.ceil_lt_add_one h0).le
  refine ⟨k, hk, hg, hfirst, ?_, p, lpDenseCompatibleTryExactTermination_eq_some _ hinj hp,
    (lpTryExactTermination_optimal hp).1, (lpTryExactTermination_optimal hp).2.1,
    (lpTryExactTermination_optimal hp).2.2, hsupport⟩
  have hk' := mul_le_mul_of_nonneg_left hK (show 0 ≤ 124 * N ^ 2 * u by positivity)
  have hu' := mul_le_mul_of_nonneg_left huN (show 0 ≤ 124 * N ^ 2 by positivity)
  have he : 124 * N ^ 2 * u * (u * max (B / u) 0 + 1) =
      124 * N ^ 3 * max (B / u) 0 + 124 * N ^ 2 * u := by
    rw [mul_add, mul_one]
    rw [show 124 * N ^ 2 * u * (u * max (B / u) 0) =
      124 * N ^ 2 * (u * u) * max (B / u) 0 by ring, hu₂]
    ring
  rw [he] at hk'
  dsimp only at hcap
  nlinarith only [hcap, hcost, hk', hu', mul_nonneg (show 0 ≤ N ^ 3 by positivity)
    (le_max_right (B / u) 0)]

end Ye
