/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter05.Section02.Projection

/-!
# Ye, Section 5.2.2: Exact termination and Theorem 5.4

The termination procedure of Section 5.2.2 of [ye1997interior] projects the current iterate onto the
guessed optimal face and accepts the result when it is strictly complementary. Theorem 5.4 states
that the procedure succeeds after $O(\sqrt n(\log(R\zeta/\xi^2) + \log n))$ iterations. This module
defines the test, proves that an accepted pair is optimal with zero gap, and proves that the test
succeeds once the gap of a product-balanced iterate is below an explicit tolerance proportional to
$\xi^2/(\zeta\sqrt n)$.

## Main definitions

* §5.2.2, `Ye.lpTryExactTermination`: the projection test at the current iterate.
* `Ye.lpProjectionTolerance`: the gap tolerance that guarantees success.

## Main results

* §5.2.2, `Ye.lpTryExactTermination_optimal`: an accepted pair is optimal with zero gap.
* Theorem 5.4, `Ye.lpTryExactTermination_success`: the test succeeds below the tolerance.
* Theorem 5.4, `Ye.theorem_5_4`: a product-balanced run succeeds within its count at the tolerance.
* Theorem 5.4, `Ye.theorem_5_4_predictorCorrector`: the bound for the predictor–corrector algorithm.

## Deviations from the source

* **Theorem 5.4** (reading). The algorithm is a product-balanced run with a gap complexity count, or
  one of the implementations with arithmetic counts. See `Ye.theorem_5_4`.
-/

open Matrix
open scoped BigOperators Matrix

namespace Ye

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- **§5.2.2** of [ye1997interior]. At the current estimated partition, solve
PP and DP, and accept when the projected pair is strictly complementary. The
test uses only the current state and the LP data. -/
noncomputable def lpTryExactTermination {P : LinearProgram m n} (q : PrimalDualPotentialState P) :
    Option ((n → ℝ) × ((m → ℝ) × (n → ℝ))) :=
  open Classical in
  let I := lpDominantPrimalSupport q.x q.ys.2
  (projectOntoOptimalFace q I).bind fun d ↦
    if P.strictlyComplementary (d.primalPoint q) (d.dualPoint q) then
      some (d.primalPoint q, d.dualPoint q)
    else none

/-- Every accepted projection gives an exact strictly complementary feasible pair. -/
theorem lpTryExactTermination_sound {P : LinearProgram m n} {q : PrimalDualPotentialState P}
    {p : (n → ℝ) × ((m → ℝ) × (n → ℝ))} (h : lpTryExactTermination q = some p) :
    P.strictlyComplementary p.1 p.2 := by
  classical
  unfold lpTryExactTermination at h
  cases he : projectOntoOptimalFace q (lpDominantPrimalSupport q.x q.ys.2) with
  | none => simp [he] at h
  | some d =>
    simp only [he, Option.bind_some] at h
    split at h
    · cases h
      assumption
    · contradiction

/-- **§5.2.2** of [ye1997interior]. Every accepted pair solves both LPs
and its objective gap is exactly zero. -/
theorem lpTryExactTermination_optimal {P : LinearProgram m n} {q : PrimalDualPotentialState P}
    {p : (n → ℝ) × ((m → ℝ) × (n → ℝ))} (h : lpTryExactTermination q = some p) :
    p.1 ∈ P.primalOptimal ∧ p.2 ∈ P.dualOptimal ∧ P.dualityGap p.1 p.2 = 0 := by
  have hp := lpTryExactTermination_sound h
  have he := (P.objective_eq_iff_complementary hp.1 hp.2.1).mpr hp.2.2.1
  refine ⟨(P.strong_duality_theorem_1_12 p.1).mpr ⟨hp.1, p.2, hp.2.1, he⟩,
    ⟨hp.2.1, fun ys hys ↦ (P.weak_duality_theorem_1_11 hp.1 hys).trans he.le⟩, ?_⟩
  exact sub_eq_zero.mpr he

variable [Nonempty n]

/-- A positive tolerance that guarantees the two Euclidean relative displacements
in §5.2.2 of [ye1997interior] are strictly less than one. Its extra factor
$\sqrt n$ converts the componentwise bounds into Euclidean norm bounds. -/
noncomputable def lpProjectionTolerance (P : LinearProgram m n) (I : Finset n) (β : ℝ) : ℝ :=
  β * strictComplementaritySize P ^ 2 /
    (2 * projectionConditionBound P.A I * Real.sqrt (Fintype.card n : ℝ))

/-- The projection tolerance is positive under the hypotheses of §5.2.2. -/
theorem lpProjectionTolerance_pos {P : LinearProgram m n} (q : PrimalDualPotentialState P)
    (hA : Function.Injective P.Aᵀ.mulVec)
    {x : n → ℝ} {ys : (m → ℝ) × (n → ℝ)} (h : P.strictlyComplementary x ys)
    (I : Finset n) {β : ℝ} (hβ : 0 < β) : 0 < lpProjectionTolerance P I β := by
  have hξ := (strictComplementaritySize_spec q hA h).1
  have hζ : 0 < projectionConditionBound P.A I :=
    zero_lt_one.trans_le (one_le_projectionConditionBound P.A I)
  have hN : 0 < (Fintype.card n : ℝ) := by exact_mod_cast Fintype.card_pos (α := n)
  unfold lpProjectionTolerance
  positivity

omit [Nonempty n] [DecidableEq n] in
private theorem block_euclidean_norm_le (I : Finset n) {v : I → ℝ} {U : ℝ}
    (hU : 0 ≤ U) (hv : ∀ j, |v j| ≤ U) :
    ‖(WithLp.toLp 2 v : EuclideanSpace ℝ I)‖ ≤ Real.sqrt (Fintype.card n : ℝ) * U := by
  have hcard₀ : Fintype.card I ≤ Fintype.card n := Fintype.card_le_of_injective Subtype.val
    Subtype.val_injective
  have hcard : (Fintype.card I : ℝ) ≤ (Fintype.card n : ℝ) := by exact_mod_cast hcard₀
  have hpi : ‖v‖ ≤ U := (pi_norm_le_iff_of_nonneg hU).mpr fun j ↦ by
    simpa only [Real.norm_eq_abs] using hv j
  have hnorm := PiLp.norm_toLp_two_le_sqrt_card_mul_norm_toLp_top v
  rw [PiLp.norm_toLp] at hnorm
  exact hnorm.trans (mul_le_mul (Real.sqrt_le_sqrt hcard) hpi
    (norm_nonneg _) (Real.sqrt_nonneg _))

/-- **Theorem 5.4** of [ye1997interior], the exact projection guarantee. With
uniform product balance and gap at most the quantitative tolerance, the support
guessed from the iterate yields an accepted exact solution. -/
theorem lpTryExactTermination_success {P : LinearProgram m n}
    (q : PrimalDualPotentialState P) (hA : Function.Injective P.Aᵀ.mulVec)
    {x : n → ℝ} {ys : (m → ℝ) × (n → ℝ)} (h : P.strictlyComplementary x ys)
    (I : Finset n) (hI : (↑I : Set n) = {j | 0 < x j})
    {β : ℝ} (hβ : 0 < β) (hprod : ∀ j, β * q.gap ≤ q.x j * q.ys.2 j)
    (hgap : q.gap ≤ lpProjectionTolerance P I β) :
    ∃ p, lpTryExactTermination q = some p ∧ P.strictlyComplementary p.1 p.2 ∧
      (↑I : Set n) = {j | 0 < p.1 j} := by
  classical
  let ξ := strictComplementaritySize P
  let ζ := projectionConditionBound P.A I
  let r := Real.sqrt (Fintype.card n : ℝ)
  have hξ : 0 < ξ := (strictComplementaritySize_spec q hA h).1
  have hζ : 1 ≤ ζ := one_le_projectionConditionBound P.A I
  have hN : 1 ≤ (Fintype.card n : ℝ) := by exact_mod_cast Fintype.card_pos (α := n)
  have hr : 1 ≤ r := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hN
  have hd : 0 < β * ξ ^ 2 := by positivity
  have hζr : 1 ≤ ζ * r := one_le_mul_of_one_le_of_one_le hζ hr
  have hden : 1 < 2 * ζ * r := by rw [mul_assoc]; linarith only [hζr]
  have hsmall : q.gap < β * ξ ^ 2 :=
    hgap.trans_lt (div_lt_self hd hden)
  have hguess : lpDominantPrimalSupport q.x q.ys.2 = I :=
    Finset.coe_injective ((theorem_5_3 q hA h hβ hprod hsmall).trans hI.symm)
  obtain ⟨d, he, hdProj⟩ := (projectOntoOptimalFace_some_iff q I).mpr
    (exists_isLPOptimalFaceProjection q I h hI)
  obtain ⟨hp, hs⟩ := lpOptimal_support_coordinate_bounds q hA h hβ hprod
  have hxp (j : I) : 0 < x j := by
    have hj : (j : n) ∈ (↑I : Set n) := j.2
    rwa [hI] at hj
  have hsp (j : ↥(Iᶜ)) : 0 < ys.2 j := by
    have hnot : ¬ 0 < x j := by
      intro hj
      apply Finset.mem_compl.mp j.2
      change (j : n) ∈ (↑I : Set n)
      rw [hI]
      exact hj
    linarith only [le_of_not_gt hnot, h.2.2.2 j]
  have hU : 0 ≤ q.gap / ξ := div_nonneg q.gap_pos.le hξ.le
  have hRx : ‖(WithLp.toLp 2 (fun j : ↥(Iᶜ) ↦ q.x j) : EuclideanSpace ℝ ↥(Iᶜ))‖ ≤
      r * (q.gap / ξ) := block_euclidean_norm_le Iᶜ hU fun j ↦ by
    rw [abs_of_pos (q.primalInterior.2 j)]
    exact (hs j (hsp j)).1
  have hRs : ‖(WithLp.toLp 2 (fun j : I ↦ q.ys.2 j) : EuclideanSpace ℝ I)‖ ≤
      r * (q.gap / ξ) := block_euclidean_norm_le I hU fun j ↦ by
    rw [abs_of_pos (q.dualInterior.2 j)]
    exact (hp j (hxp j)).1
  obtain ⟨hprimal, hdual⟩ := hdProj.norm_le h hI (mul_pos hβ hξ)
    (fun j ↦ (hp j (hxp j)).2) (fun j ↦ (hs j (hsp j)).2) hRx hRs
  have hbound : ζ * (r * (q.gap / ξ)) / (β * ξ) < 1 := by
    have hg : q.gap * (2 * ζ * r) ≤ β * ξ ^ 2 :=
      (le_div_iff₀ (zero_lt_one.trans hden)).mp hgap
    have hf : ζ * (r * (q.gap / ξ)) / (β * ξ) ≤ 1 / 2 := by
      apply (div_le_iff₀ (mul_pos hβ hξ)).mpr
      rw [← mul_assoc, ← mul_div_assoc]
      apply (div_le_iff₀ hξ).mpr
      nlinarith only [hg]
    exact hf.trans_lt (by norm_num)
  obtain ⟨hdOpt, hdI⟩ := hdProj.strictlyComplementary
    (hprimal.trans_lt hbound) (hdual.trans_lt hbound)
  refine ⟨(d.primalPoint q, d.dualPoint q), ?_, hdOpt, hdI⟩
  subst I
  unfold lpTryExactTermination
  simp only [he, Option.bind_some, ite_eq_left hdOpt]

/-- **Theorem 5.4** of [ye1997interior], the iteration guarantee. Any
product-balanced run with a gap complexity bound reaches the successful
projection within its corresponding count, at the projection tolerance.

**Reading.** The source states the bounds for all $O(\sqrt n \log(R/\epsilon))$ algorithms
coupled with the termination procedure, and assumes without loss of generality that $A_P$
has full row rank. This declaration takes the algorithm as a product-balanced run with a
supplied gap complexity count. The implementations with arithmetic counts are
`Ye.theorem_5_4_dense_arithmetic`, which assumes the full row rank of $A_{P^*}$, and
`Ye.theorem_5_4_finite_selective_compatible_arithmetic`, which does not. -/
theorem theorem_5_4 {P : LinearProgram m n} (q : ℕ → PrimalDualPotentialState P)
    (hA : Function.Injective P.Aᵀ.mulVec)
    {x : n → ℝ} {ys : (m → ℝ) × (n → ℝ)} (h : P.strictlyComplementary x ys)
    (I : Finset n) (hI : (↑I : Set n) = {j | 0 < x j})
    {β : ℝ} (hβ : 0 < β) (hprod : ∀ k j, β * (q k).gap ≤ (q k).x j * (q k).ys.2 j)
    (count : ℝ → ℕ) (hcount : ∀ ε > 0, ∃ k ≤ count ε, (q k).gap ≤ ε) :
    ∃ k ≤ count (lpProjectionTolerance P I β), ∃ p,
      lpTryExactTermination (q k) = some p ∧ P.strictlyComplementary p.1 p.2 ∧
        (↑I : Set n) = {j | 0 < p.1 j} := by
  obtain ⟨k, hk, hgap⟩ := hcount _ (lpProjectionTolerance_pos (q 0) hA h I hβ)
  exact ⟨k, hk, lpTryExactTermination_success (q k) hA h I hI hβ (hprod k) hgap⟩

/-- **Theorem 5.4** of [ye1997interior] for predictor–corrector. The stopping
tolerance used to bound the count is proportional to
$\xi^2/(\zeta n^{3/2})$. The actual projection test requires neither value. -/
theorem theorem_5_4_predictorCorrector [DecidableEq m]
    (P : LinearProgram m n) (hA : LinearIndependent ℝ P.A) (q₀ : PrimalDualPotentialState P)
    (hq₀ : q₀ ∈ centralNeighborhoodTwo P (1 / 4))
    {x : n → ℝ} {ys : (m → ℝ) × (n → ℝ)} (h : P.strictlyComplementary x ys)
    (I : Finset n) (hI : (↑I : Set n) = {j | 0 < x j}) :
    let β := 3 / (4 * (Fintype.card n : ℝ))
    let ε := lpProjectionTolerance P I β
    ∃ hε : 0 < ε,
      ∃ k ≤ ⌈2 * Real.sqrt (Fintype.card n : ℝ) * Real.log (q₀.gap / ε)⌉₊,
        ∃ p, lpTryExactTermination (predictorCorrectorRun P hA hε q₀ hq₀ k) = some p ∧
          P.strictlyComplementary p.1 p.2 ∧ (↑I : Set n) = {j | 0 < p.1 j} := by
  intro β ε
  have hinj : Function.Injective P.Aᵀ.mulVec := by
    change Function.Injective (fun y : m → ℝ ↦ P.Aᵀ *ᵥ y)
    simpa only [mulVec_transpose] using Matrix.vecMul_injective_of_linearIndependent hA
  have hN : 0 < (Fintype.card n : ℝ) := by exact_mod_cast Fintype.card_pos (α := n)
  have hβ : 0 < β := by dsimp only [β]; positivity
  have hε : 0 < ε := lpProjectionTolerance_pos q₀ hinj h I hβ
  obtain ⟨k, hk, hgap⟩ := theorem_4_18 P hA hε q₀ hq₀
  exact ⟨hε, k, hk, lpTryExactTermination_success _ hinj h I hI hβ
    (lpSupportBalance_of_centralNeighborhoodTwo (lemma_4_16 P hA hε q₀ hq₀ k)) hgap⟩

end Ye
