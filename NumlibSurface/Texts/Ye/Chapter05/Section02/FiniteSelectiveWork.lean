/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter05.Section02.FiniteSelectiveTermination
import NumlibSurface.Texts.Ye.Chapter05.Section02.DenseTermination

/-!
# Ye, Section 5.2.2: Cubic arithmetic for finite selective termination

The arithmetic bound $O(n^3(\log(R\zeta/\xi^2) + \log n))$ of Theorem 5.4 of [ye1997interior] for
the finite selective variant of Algorithm 5.1. The dual trial is evaluated with three matrix–vector
products and the cached inverse, so an iteration costs $O(mn)$ besides the amortized rank-one
updates.

## Main results

* Theorem 5.4, `Ye.theorem_5_4_finite_selective_arithmetic`: the run followed by one counted
  projection reaches an exact optimum within $196n^3(\max(B/\sqrt n, 0) + 1)$ operations, when the
  optimal block $A_{P^*}$ has full row rank.
-/

open Matrix Set
open scoped BigOperators Matrix

namespace Ye

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- The selective dual trial can be evaluated with column scalings and
three matrix-vector products, reusing the cached inverse. -/
noncomputable def selectivePotentialDualTrialFused (P : LinearProgram m n)
    (x d : n → ℝ) (K : Matrix m m ℝ) (z ρ : ℝ) : (m → ℝ) × (n → ℝ) :=
  let t := (P.primalObjective x - z) / ((Fintype.card n : ℝ) + ρ)
  let w (i : n) := d i ^ 2 * (P.c i - t * (x i)⁻¹)
  let y := K *ᵥ (P.A *ᵥ w)
  (y, P.c - P.Aᵀ *ᵥ y)

/-- The fused evaluation is exactly the selective trial in the algorithm. -/
theorem selectivePotentialDualTrialFused_eq (P : LinearProgram m n)
    (x d : n → ℝ) (K : Matrix m m ℝ) (z ρ : ℝ) :
    selectivePotentialDualTrialFused P x d K z ρ =
      selectivePotentialDualTrial P x d K z ρ := by
  let t := (P.primalObjective x - z) / ((Fintype.card n : ℝ) + ρ)
  let D := diagonal d
  let B := P.A * D * D
  let e (i : n) := (x i)⁻¹
  let w (i : n) := d i ^ 2 * (P.c i - t * e i)
  have hw : D *ᵥ (D *ᵥ (P.c - t • e)) = w := by
    funext i
    simp only [D, mulVec_diagonal, w, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, pow_two, mul_assoc]
  have hy : K *ᵥ (P.A *ᵥ w) =
      K *ᵥ (B *ᵥ P.c) - t • (K *ᵥ (B *ᵥ e)) := by
    rw [← mulVec_smul K, ← mulVec_sub K, ← mulVec_smul B, ← mulVec_sub B]
    congr 1
    unfold B
    rw [← mulVec_mulVec, ← mulVec_mulVec, hw]
  unfold selectivePotentialDualTrialFused selectivePotentialDualTrial
  exact congrArg (fun y ↦ (y, P.c - P.Aᵀ *ᵥ y)) hy

/-- Scalar operations for the gap, fused dual trial, residual test,
fixed primal trial, and scan for retained coordinates.
The dense matrix products cost $4mn+2m^2$; the remaining operations are
bounded by the stated linear term. -/
def finiteSelectiveCoreArithmetic (m n : ℕ) : ℕ :=
  4 * m * n + 2 * m ^ 2 + 2 * m + 23 * n + 15

/-- The original dense iteration allowance covers the finite trial and
its scan with no line-search charge. -/
theorem finiteSelectiveCoreArithmetic_le {m n : ℕ} (hm : m ≤ n) (hn : 1 ≤ n) :
    finiteSelectiveCoreArithmetic m n ≤ 40 * (m * n + n) := by
  have h := Nat.mul_le_mul_left m hm
  unfold finiteSelectiveCoreArithmetic
  nlinarith only [h, hm, hn, Nat.zero_le (m * n)]

variable [DecidableEq m] [Nonempty n]

/-- The selective update charge with no line search, after amortizing the
rank-one inverse updates over all finite trials. -/
theorem finiteSelectiveRun_arithmetic_le {P : LinearProgram m n}
    (hA : LinearIndependent ℝ P.A) (hmn : Fintype.card m ≤ Fintype.card n)
    (ε : ℝ) (q₀ : PrimalDualPotentialState P) (k : ℕ) :
    let r := finiteSelectiveRun hA ε q₀
    let updates := ∑ j ∈ Finset.range k, ((selectivePotentialResetIndices
      (r j).1 (r (j + 1)).1.point).card : ℝ)
    let N := (Fintype.card n : ℝ)
    rankOnePotentialArithmeticCharge (Fintype.card m) (Fintype.card n) k updates 0 ≤
      12 * N ^ 3 + 124 * N ^ 2 * Real.sqrt N * k := by
  intro r updates N
  let M := (Fintype.card m : ℝ)
  let u := Real.sqrt N
  let K : ℝ := k
  have hM : 0 ≤ M := Nat.cast_nonneg _
  have hMN : M ≤ N := by
    dsimp only [M, N]
    exact_mod_cast hmn
  have hN : 1 ≤ N := by
    dsimp only [N]
    exact_mod_cast Fintype.card_pos (α := n)
  have hN₀ : 0 ≤ N := zero_le_one.trans hN
  have hu : 0 ≤ u := Real.sqrt_nonneg _
  have hu₁ : 1 ≤ u := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hN
  have hM₂ : M ^ 2 ≤ N ^ 2 := pow_le_pow_left₀ hM hMN 2
  have hK : 0 ≤ K := Nat.cast_nonneg _
  have hU₀ : 0 ≤ updates := Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have hU := finiteSelectiveRun_updateCount_le hA ε q₀ k
  change updates ≤ (11 / 4 : ℝ) * K * u at hU
  have hinit := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hM₂ (by norm_num : (0 : ℝ) ≤ 12)) hN₀
  have hcore : M * N + N ≤ 2 * N ^ 2 := by
    have h := mul_le_mul_of_nonneg_right hMN hN₀
    have h' := mul_le_mul_of_nonneg_right hN hN₀
    nlinarith only [h, h']
  have hsteps := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hcore (by norm_num : (0 : ℝ) ≤ 40)) hK
  have hprev : 40 * (2 * N ^ 2) * K ≤ 80 * N ^ 2 * u * K := by
    have h := mul_le_mul_of_nonneg_left hu₁ (show 0 ≤ 80 * N ^ 2 by positivity)
    simpa only [mul_one, ← mul_assoc, show (40 : ℝ) * 2 = 80 by norm_num] using
      mul_le_mul_of_nonneg_right h hK
  have hupdates := mul_le_mul (mul_le_mul_of_nonneg_left hM₂ (by norm_num : (0 : ℝ) ≤ 16))
    hU hU₀ (by positivity : 0 ≤ 16 * N ^ 2)
  change 12 * M ^ 2 * N + 40 * (M * N + N) * K + 16 * M ^ 2 * updates + 0 ≤
    12 * N ^ 3 + 124 * N ^ 2 * u * K
  linarith only [hinit, hsteps, hprev, hupdates]

/-- **Theorem 5.4** of [ye1997interior], a finite selective algorithm
with a single counted dense projection at the exit. The dense face
solver here uses a full-row-rank primal optimal block. -/
theorem theorem_5_4_finite_selective_arithmetic {M : ℕ}
    (P : LinearProgram (Fin M) n) (hA : LinearIndependent ℝ P.A)
    (hm : M ≤ Fintype.card n) (hb : P.b ≠ 0) (q₀ : PrimalDualPotentialState P)
    (hq₀ : ∀ i, selectiveTrialBalance n * q₀.gap ≤ q₀.x i * q₀.ys.2 i)
    {smin : ℝ} (hmin : 0 < smin) (hs : ∀ i, smin ≤ q₀.ys.2 i)
    {x : n → ℝ} {ys : (Fin M → ℝ) × (n → ℝ)} (h : P.strictlyComplementary x ys)
    (I : Finset n) (hI : (↑I : Set n) = {i | 0 < x i})
    (hBI : LinearIndependent ℝ (lpColumnBlock P.A I))
    {ε : ℝ} (hε : 0 < ε) (hεbound : ε ≤ finiteSelectiveProjectionTolerance I q₀ smin) :
    let N : ℝ := Fintype.card n
    let B := rankOnePotentialIterationBudget q₀ ε / (9 / 250 : ℝ)
    let r := finiteSelectiveRun hA ε q₀
    ∃ k ≤ ⌈B⌉₊, (r k).1.point.gap ≤ ε ∧ (∀ j < k, ε < (r j).1.point.gap) ∧
      let updates := ∑ j ∈ Finset.range k, ((selectivePotentialResetIndices
        (r j).1 (r (j + 1)).1.point).card : ℝ)
      rankOnePotentialArithmeticCharge M (Fintype.card n) k updates 0 +
        (lpDenseTryExactTermination (r k).2).2 ≤
          196 * N ^ 3 * (max (B / Real.sqrt N) 0 + 1) ∧
      ∃ p, (lpDenseTryExactTermination (r k).2).1 = some p ∧
        p.1 ∈ P.primalOptimal ∧ p.2 ∈ P.dualOptimal ∧ P.dualityGap p.1 p.2 = 0 ∧
        (↑I : Set n) = {i | 0 < p.1 i} := by
  intro N B r
  obtain ⟨k, hk, hg, hfirst, p, hp, _, hsupport⟩ :=
    theorem_5_4_finite_selective hA hb q₀ hq₀ hmin hs h I hI hε hεbound
  have hcap := finiteSelectiveRun_arithmetic_le hA (by simpa using hm) ε q₀ k
  have hcost : ((lpDenseTryExactTermination (r k).2).2 : ℝ) ≤ 60 * N ^ 3 := by
    dsimp only [N]
    exact_mod_cast lpDenseTryExactTermination_operations_le (r k).2 hm Fintype.card_pos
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
  refine ⟨k, hk, hg, hfirst, ?_, p, (lpDenseTryExactTermination_eq _ h I hI hBI).trans hp,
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
  rw [Fintype.card_fin] at hcap
  nlinarith only [hcap, hcost, hk', hu', mul_nonneg (show 0 ≤ N ^ 3 by positivity)
    (le_max_right (B / u) 0)]

end Ye
