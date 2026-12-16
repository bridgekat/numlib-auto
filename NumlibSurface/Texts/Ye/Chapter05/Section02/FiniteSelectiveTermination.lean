/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter05.Section01.FiniteSelectiveRun
import NumlibSurface.Texts.Ye.Chapter05.Section02.Termination

/-!
# Ye, Section 5.2.2: Exact termination of the finite selective run

The termination procedure of Section 5.2.2 of [ye1997interior] applied to the finite selective
variant of Algorithm 5.1. The run saves the most recent pair with balanced products, and one
projection of that pair after the first exit recovers a strictly complementary optimum. The stopping
tolerance accounts for the difference between the current and the saved gap.

## Main results

* Theorem 5.4, `Ye.theorem_5_4_finite_selective`: one projection of the saved pair recovers the
  optimal face after the first exit.
-/

open Matrix Set
open scoped BigOperators Matrix

namespace Ye

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] [Nonempty n]

omit [DecidableEq m] [DecidableEq n] [Nonempty n] in
/-- The gap cap supplied by monotonicity of the potential. -/
noncomputable def finiteSelectiveGapCap {P : LinearProgram m n}
    (q₀ : PrimalDualPotentialState P) : ℝ :=
  let N := (Fintype.card n : ℝ)
  let ρ := Real.sqrt N
  Real.exp ((q₀.potential ρ - N * Real.log N) / ρ)

/-- An upper bound on the primal coordinates from the initial strictly
feasible dual slack and the cap on the current gap. -/
noncomputable def finiteSelectiveCoordinateCap {P : LinearProgram m n}
    (q₀ : PrimalDualPotentialState P) (smin : ℝ) : ℝ :=
  (finiteSelectiveGapCap q₀ + q₀.gap) / smin

/-- Every iterate of the finite trial rule is within the global gap cap. -/
theorem finiteSelectiveRun_gap_le_cap {P : LinearProgram m n}
    (hA : LinearIndependent ℝ P.A) (ε : ℝ) (q₀ : PrimalDualPotentialState P) (k : ℕ) :
    (finiteSelectiveRun hA ε q₀ k).1.point.gap ≤ finiteSelectiveGapCap q₀ := by
  let q := (finiteSelectiveRun hA ε q₀ k).1.point
  let N := (Fintype.card n : ℝ)
  let ρ := Real.sqrt N
  have hρ : 0 < ρ := by dsimp [ρ, N]; positivity
  have hmono := finiteSelectiveRun_potential_mono hA ε q₀ (Nat.zero_le k)
  change q.potential ρ ≤ q₀.potential ρ at hmono
  change q.gap ≤ Real.exp ((q₀.potential ρ - N * Real.log N) / ρ)
  apply (Real.log_le_iff_le_exp q.gap_pos).mp
  apply (le_div_iff₀ hρ).mpr
  have he := q.potential_eq_barrierExcess_add_log_gap ρ
  have hb := q.barrierExcess_nonneg
  linarith only [hmono, he, hb]

/-- The initial dual slack controls the primal coordinate cap at every
iteration, without requiring the current pair to be balanced. -/
theorem finiteSelectiveRun_coordinate_le_cap {P : LinearProgram m n}
    (hA : LinearIndependent ℝ P.A) (ε : ℝ) (q₀ : PrimalDualPotentialState P)
    {smin : ℝ} (hsmin : 0 < smin) (hs : ∀ i, smin ≤ q₀.ys.2 i) (k : ℕ) (j : n) :
    (finiteSelectiveRun hA ε q₀ k).1.point.x j ≤ finiteSelectiveCoordinateCap q₀ smin := by
  let q := (finiteSelectiveRun hA ε q₀ k).1.point
  have hprod : q.x j * smin ≤ q.x ⬝ᵥ q₀.ys.2 := by
    refine (mul_le_mul_of_nonneg_left (hs j) (q.primalInterior.2 j).le).trans ?_
    exact Finset.single_le_sum (fun i _ ↦ mul_nonneg (q.primalInterior.2 i).le
      (q₀.dualInterior.2 i).le) (Finset.mem_univ j)
  have hgap : q.x ⬝ᵥ q₀.ys.2 ≤ q.gap + q₀.gap := by
    rw [P.dualityGap_eq_dotProduct q.primalInterior.1 q₀.dualInterior.1 |>.symm]
    have hdual := P.weak_duality_theorem_1_11 q₀.primalInterior.1 q.dualInterior.1
    change P.primalObjective q.x - P.dualObjective q₀.ys ≤
      (P.primalObjective q.x - P.dualObjective q.ys) +
        (P.primalObjective q₀.x - P.dualObjective q₀.ys)
    linarith only [hdual]
  exact (le_div_iff₀ hsmin).mpr (hprod.trans (hgap.trans
    (add_le_add (finiteSelectiveRun_gap_le_cap hA ε q₀ k) le_rfl)))

omit [DecidableEq m] [DecidableEq n] in
/-- A balanced saved pair sharing the current slack has its gap bounded
by the current gap multiplied by the coordinate cap divided by the
positive complementarity margin. -/
theorem finiteSelective_savedGap_transfer {P : LinearProgram m n}
    (q saved : PrimalDualPotentialState P) (hy : saved.ys = q.ys)
    (hA : Function.Injective P.Aᵀ.mulVec) (hb : P.b ≠ 0)
    {x : n → ℝ} {ys : (m → ℝ) × (n → ℝ)} (h : P.strictlyComplementary x ys)
    {U : ℝ} (hU : ∀ j, saved.x j ≤ U)
    (hbalanced : ∀ j, selectiveTrialBalance n * saved.gap ≤ saved.x j * saved.ys.2 j) :
    selectiveTrialBalance n * strictComplementaritySize P * saved.gap ≤ U * q.gap := by
  let ξ := strictComplementaritySize P
  let β := selectiveTrialBalance n
  have hξ := (strictComplementaritySize_spec q hA h).1
  have hex : ∃ j, 0 < x j := by
    by_contra! hn
    have hx : x = 0 := funext fun j ↦ (hn j).antisymm ((P.mem_primalFeasible.mp h.1).2 j)
    exact hb ((P.mem_primalFeasible.mp h.1).1.symm.trans (by rw [hx, mulVec_zero]))
  obtain ⟨j, hj⟩ := hex
  obtain ⟨u, hu, huj⟩ := (strictComplementaritySize_spec q hA h).2.1 j hj
  have hsl : ξ * q.ys.2 j ≤ q.gap := by
    refine (mul_le_mul_of_nonneg_right huj (q.dualInterior.2 j).le).trans ?_
    calc
      u j * q.ys.2 j ≤ u ⬝ᵥ q.ys.2 :=
        Finset.single_le_sum (fun i _ ↦ mul_nonneg (hu.1.2 i) (q.dualInterior.2 i).le)
          (Finset.mem_univ j)
      _ = P.dualityGap u q.ys := (P.dualityGap_eq_dotProduct hu.1 q.dualInterior.1).symm
      _ ≤ q.gap := sub_le_sub_right (hu.2 q.primalInterior.1) _
  have hbal := hbalanced j
  rw [hy] at hbal
  calc
    β * ξ * saved.gap = ξ * (β * saved.gap) := by ring
    _ ≤ ξ * (saved.x j * q.ys.2 j) := mul_le_mul_of_nonneg_left hbal hξ.le
    _ = saved.x j * (ξ * q.ys.2 j) := by ring
    _ ≤ U * q.gap := mul_le_mul (hU j) hsl
      (mul_nonneg hξ.le (q.dualInterior.2 j).le) ((saved.primalInterior.2 j).le.trans (hU j))

omit [DecidableEq m] [DecidableEq n] [Nonempty n] in
/-- When the right-hand side vanishes, the zero primal vector and every
strictly feasible dual pair are already strictly complementary and optimal. -/
theorem strictlyComplementary_zero_of_rhs_zero {P : LinearProgram m n}
    (hb : P.b = 0) {ys : (m → ℝ) × (n → ℝ)} (hys : ys ∈ P.dualInterior) :
    P.strictlyComplementary 0 ys := by
  refine ⟨⟨by rw [mulVec_zero, hb], le_rfl⟩, hys.1, fun i ↦ zero_mul _, fun i ↦ ?_⟩
  simpa only [Pi.zero_apply, zero_add] using hys.2 i

/-- The stopping tolerance compensates for the maximal discrepancy
between the current and saved balanced gaps. -/
noncomputable def finiteSelectiveProjectionTolerance {P : LinearProgram m n}
    (I : Finset n) (q₀ : PrimalDualPotentialState P) (smin : ℝ) : ℝ :=
  selectiveTrialBalance n * strictComplementaritySize P *
    lpProjectionTolerance P I (selectiveTrialBalance n) / finiteSelectiveCoordinateCap q₀ smin

/-- **Theorem 5.4** of [ye1997interior], finite selective variant. A single
projection on the saved balanced pair recovers a strictly complementary
optimum after the first tolerance exit. The actual projection only uses
the saved pair, while the tolerance uses the theoretical condition bounds. -/
theorem theorem_5_4_finite_selective {P : LinearProgram m n}
    (hA : LinearIndependent ℝ P.A) (hb : P.b ≠ 0)
    (q₀ : PrimalDualPotentialState P)
    (hq₀ : ∀ i, selectiveTrialBalance n * q₀.gap ≤ q₀.x i * q₀.ys.2 i)
    {smin : ℝ} (hmin : 0 < smin) (hs : ∀ i, smin ≤ q₀.ys.2 i)
    {x : n → ℝ} {ys : (m → ℝ) × (n → ℝ)} (h : P.strictlyComplementary x ys)
    (I : Finset n) (hI : (↑I : Set n) = {i | 0 < x i})
    {ε : ℝ} (hε : 0 < ε) (hεbound : ε ≤ finiteSelectiveProjectionTolerance I q₀ smin) :
    let r := finiteSelectiveRun hA ε q₀
    ∃ k ≤ ⌈rankOnePotentialIterationBudget q₀ ε / (9 / 250 : ℝ)⌉₊,
      (r k).1.point.gap ≤ ε ∧ (∀ j < k, ε < (r j).1.point.gap) ∧
      ∃ p, lpTryExactTermination (r k).2 = some p ∧ P.strictlyComplementary p.1 p.2 ∧
        (↑I : Set n) = {i | 0 < p.1 i} := by
  intro r
  have hinj : Function.Injective P.Aᵀ.mulVec := by
    change Function.Injective (fun v : m → ℝ ↦ P.Aᵀ *ᵥ v)
    simpa only [mulVec_transpose] using Matrix.vecMul_injective_of_linearIndependent hA
  let β := selectiveTrialBalance n
  let ξ := strictComplementaritySize P
  let U := finiteSelectiveCoordinateCap q₀ smin
  have hβ : 0 < β := by unfold β selectiveTrialBalance; positivity
  have hξ := (strictComplementaritySize_spec q₀ hinj h).1
  have hU : 0 < U := div_pos (add_pos (Real.exp_pos _) q₀.gap_pos) hmin
  obtain ⟨k, hk, hg, hfirst⟩ := finiteSelectiveRun_firstExit hA hε q₀
  obtain ⟨hy, hprod, j, _, hj⟩ := finiteSelectiveRun_savedPair hA ε q₀ hq₀ k
  have hcap (i : n) : (r k).2.x i ≤ U := by
    rw [hj]
    exact finiteSelectiveRun_coordinate_le_cap hA ε q₀ hmin hs j i
  have hsave : (r k).2.gap ≤ lpProjectionTolerance P I β := by
    apply (mul_le_mul_iff_right₀ (mul_pos hβ hξ)).mp
    calc
      β * ξ * (r k).2.gap ≤ U * (r k).1.point.gap :=
        finiteSelective_savedGap_transfer _ _ hy hinj hb h hcap hprod
      _ ≤ U * ε := mul_le_mul_of_nonneg_left hg hU.le
      _ ≤ β * ξ * lpProjectionTolerance P I β := by
        have he := (le_div_iff₀ hU).mp hεbound
        simpa only [mul_comm U ε] using he
  exact ⟨k, hk, hg, hfirst, lpTryExactTermination_success _ hinj h I hI hβ hprod hsave⟩

end Ye
