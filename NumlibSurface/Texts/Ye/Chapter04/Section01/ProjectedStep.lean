/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter04.Section01.Projective

/-!
# Ye, Section 4.1: Projected Karmarkar steps

Algorithm 4.1 of [ye1997interior] takes a projected step from the all-ones point
of the transformed simplex and dehomogenizes it to a strictly feasible primal iterate.

## Main definitions

* `Ye.lpKarmarkarDualLine` is the affine multiplier family in Equation (4.1).
* `Ye.lpKarmarkarDirection` is the projected canonical cost.
* `Ye.lpKarmarkarPrimalStep` is the dehomogenized projected step.

## Main results

* `Ye.lpKarmarkarDirection_eq` proves the residual formula of Equation (4.2).
* `Ye.lpKarmarkarDualLine_strict_of_small` proves strict feasibility when the residual
  norm is below the mean.
* Lemma 4.1, `Ye.lemma_4_1`. A radius-$2/5$ projected step at residual norm at least
  the mean decreases the potential by at least $4/15$.

## Deviations from the source

* **Projected cost** (typo). The source prints the Gram entry $n$ for the normalization row
  $e^T$, whose squared norm is $n+1$. See `Ye.lpKarmarkarDirection`.
* **Lemma 4.1** (typo). The source prints $\delta\ge 2$; the surrounding text gives
  $\delta\ge .2$. See `Ye.lemma_4_1`.
-/

open Matrix
open scoped BigOperators Matrix

namespace Ye

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- The canonical Gram matrix $A^k(A^k)^T$ in Equation (4.1) of [ye1997interior]. -/
def lpKarmarkarGram (P : LinearProgram m n) (x : n → ℝ) : Matrix m m ℝ :=
  lpKarmarkarMatrix P x * (lpKarmarkarMatrix P x)ᵀ

/-- The slope of the affine multiplier in Equation (4.1) of [ye1997interior]. -/
noncomputable def lpKarmarkarDualSlope (P : LinearProgram m n) (x : n → ℝ) : m → ℝ :=
  (lpKarmarkarGram P x)⁻¹ *ᵥ P.b

/-- The intercept of the affine multiplier in Equation (4.1) of [ye1997interior]. -/
noncomputable def lpKarmarkarDualIntercept (P : LinearProgram m n) (x : n → ℝ) : m → ℝ :=
  (lpKarmarkarGram P x)⁻¹ *ᵥ ((P.A * diagonal (fun i ↦ x i ^ 2)) *ᵥ P.c)

/-- **Equation (4.1)** of [ye1997interior]. The multiplier $y(t)=y_2+t y_1$ is
computed with the primal base point held fixed. -/
noncomputable def lpKarmarkarDualLine (P : LinearProgram m n)
    (x : n → ℝ) (t : ℝ) : m → ℝ :=
  lpKarmarkarDualIntercept P x + t • lpKarmarkarDualSlope P x

omit [Fintype m] [DecidableEq m] in
/-- The canonical matrix–cost product has the two terms in Equation (4.1). -/
theorem lpKarmarkarMatrix_mulVec_cost (P : LinearProgram m n) (x : n → ℝ) (z : ℝ) :
    lpKarmarkarMatrix P x *ᵥ lpKarmarkarCost P x z =
      (P.A * diagonal (fun i ↦ x i ^ 2)) *ᵥ P.c + z • P.b := by
  have h : diagonal (lpKarmarkarLift x) *ᵥ lpKarmarkarCost P x z =
      Sum.elim (fun j ↦ x j ^ 2 * P.c j) (fun _ : Unit ↦ -z) := by
    funext j
    cases j <;> simp [mulVec_diagonal, lpKarmarkarCost_eq, lpKarmarkarLift, pow_two, mul_assoc]
  have hm : diagonal (fun i ↦ x i ^ 2) *ᵥ P.c = fun j ↦ x j ^ 2 * P.c j := by
    funext j
    rw [mulVec_diagonal]
  rw [lpKarmarkarMatrix, ← mulVec_mulVec, h, lpObjectiveLevelMatrix_mulVec]
  simp only [Sum.elim_inl, Sum.elim_inr, Fintype.sum_unique]
  rw [← hm, mulVec_mulVec, neg_smul, sub_neg_eq_add]

/-- The affine multiplier is the Schur-complement projection multiplier. -/
theorem lpKarmarkarDualLine_eq (P : LinearProgram m n) (x : n → ℝ) (z : ℝ) :
    lpKarmarkarDualLine P x z =
      (lpKarmarkarGram P x)⁻¹ *ᵥ (lpKarmarkarMatrix P x *ᵥ lpKarmarkarCost P x z) := by
  rw [lpKarmarkarMatrix_mulVec_cost, mulVec_add, mulVec_smul]
  rfl

omit [Fintype m] [DecidableEq m] [DecidableEq n] in
/-- At the all-ones center the canonical objective is $c^Tx-z$. -/
theorem lpKarmarkarCost_dotProduct_one (P : LinearProgram m n) (x : n → ℝ) (z : ℝ) :
    lpKarmarkarCost P x z ⬝ᵥ (fun _ ↦ 1) = P.primalObjective x - z := by
  rw [← lpObjectiveLevelCost_dotProduct_lpKarmarkarLift P z x]
  unfold lpKarmarkarCost dotProduct
  simp only [one_mul, mul_comm]

omit [DecidableEq m] in
/-- The slack in canonical coordinates is the original augmented slack multiplied
by the diagonal of the lifted primal base point. -/
theorem lpKarmarkarSlack_eq (P : LinearProgram m n) (x : n → ℝ) (z : ℝ) (y : m → ℝ) :
    polytopeSlack (lpKarmarkarMatrix P x) (lpKarmarkarCost P x z) y =
      fun j ↦ lpKarmarkarLift x j *
        polytopeSlack (lpObjectiveLevelMatrix P Unit) (lpObjectiveLevelCost P Unit z) y j := by
  funext j
  simp only [polytopeSlack, lpKarmarkarMatrix, transpose_mul, diagonal_transpose,
    ← mulVec_mulVec, mulVec_diagonal, lpKarmarkarCost, Pi.sub_apply, mul_sub]

/-- **Section 4.1** of [ye1997interior]. The projected cost $p^k$: the orthogonal projection of
the canonical cost $c^k$ onto the null space of $A^k$ and $e^T$, at the all-ones point of the
canonical problem.

**Typo.** The printed projection formula has the Gram block $n$ for the row $e^T$. The row
$e^T$ has $n+1$ entries, so its squared norm is $n+1$, which is also the divisor in the second
line of that display and in Equation (4.2). -/
noncomputable def lpKarmarkarDirection (P : LinearProgram m n) (x : n → ℝ) (z : ℝ) :
    (n ⊕ Unit) → ℝ :=
  karmarkarPotentialDirection (lpKarmarkarMatrix P x) (lpKarmarkarCost P x z) (fun _ ↦ 1)

/-- **Equation (4.2)** of [ye1997interior]. The projected cost is the vector
of scaled slacks minus its mean $(c^Tx-z)/(n+1)$. -/
theorem lpKarmarkarDirection_eq (P : LinearProgram m n) (x : n → ℝ) (z : ℝ) :
    lpKarmarkarDirection P x z = fun j ↦
      lpKarmarkarLift x j * (Sum.elim (polytopeSlack P.A P.c (lpKarmarkarDualLine P x z))
        (fun _ ↦ P.b ⬝ᵥ lpKarmarkarDualLine P x z - z) j) -
      (P.primalObjective x - z) / (Fintype.card n + 1) := by
  have hproj : primalSlackProjection (lpKarmarkarMatrix P x) (lpKarmarkarCost P x z)
      (fun _ ↦ 1) =
      polytopeSlack (lpKarmarkarMatrix P x) (lpKarmarkarCost P x z)
        (lpKarmarkarDualLine P x z) := by
    rw [lpKarmarkarDualLine_eq]
    simp [primalSlackProjection, diagonal_one, lpKarmarkarGram]
  unfold lpKarmarkarDirection karmarkarPotentialDirection
  simp only [one_mul, lpKarmarkarCost_dotProduct_one, hproj, lpKarmarkarSlack_eq,
    polytopeSlack_lpObjectiveLevel, Fintype.card_sum, Fintype.card_unit, Nat.cast_add, Nat.cast_one]

omit [Fintype m] [DecidableEq m] in
/-- Scaling by the positive base point preserves independence of the canonical rows. -/
theorem linearIndependent_lpKarmarkarMatrix (P : LinearProgram m n) (hA : LinearIndependent ℝ P.A)
    {x : n → ℝ} (hx : ∀ j, 0 < x j) :
    LinearIndependent ℝ (lpKarmarkarMatrix P x) := by
  have hD : Function.Injective ((diagonal (lpKarmarkarLift x)).vecMul) := by
    intro a b h
    funext j
    have hj := congrFun h j
    simp only [vecMul_diagonal] at hj
    exact mul_right_cancel₀ (lpKarmarkarLift_pos hx j).ne' hj
  exact (linearIndependent_lpObjectiveLevelMatrix (k := Unit) P hA).map'
    (Matrix.vecMulLinear (diagonal (lpKarmarkarLift x))) (LinearMap.ker_eq_bot.mpr hD)

omit [Fintype m] [DecidableEq m] in
/-- A feasible primal base point makes the all-ones vector canonical-feasible. -/
theorem lpKarmarkarMatrix_mulVec_one (P : LinearProgram m n) {x : n → ℝ}
    (hx : x ∈ P.primalFeasible) :
    lpKarmarkarMatrix P x *ᵥ (fun _ ↦ 1) = 0 := by
  have he : diagonal (lpKarmarkarLift x) *ᵥ (fun _ ↦ 1) = lpKarmarkarLift x := by
    ext j
    simp [mulVec_diagonal]
  rw [lpKarmarkarMatrix, ← mulVec_mulVec, he, lpObjectiveLevelMatrix_mulVec_lpKarmarkarLift,
    hx.1, sub_self]

/-- The projected cost annihilates the canonical constraints and the all-ones row. -/
theorem lpKarmarkarDirection_orthogonal (P : LinearProgram m n) (hA : LinearIndependent ℝ P.A)
    {x : n → ℝ} (hx : x ∈ P.primalInterior) (z : ℝ) :
    lpKarmarkarMatrix P x *ᵥ lpKarmarkarDirection P x z = 0 ∧
      ∑ j, lpKarmarkarDirection P x z j = 0 := by
  have he := lpKarmarkarMatrix_mulVec_one P hx.1
  have hrow := linearIndependent_lpKarmarkarMatrix P hA (P.mem_primalInterior.mp hx).2
  have hcone : (fun _ : n ⊕ Unit ↦ (1 : ℝ)) ∈ primalAnalyticCone (lpKarmarkarMatrix P x) :=
    ⟨he, fun _ ↦ zero_lt_one⟩
  refine ⟨?_, sum_karmarkarPotentialDirection _ he⟩
  simpa [lpKarmarkarDirection, diagonal_one] using
    karmarkarPotentialDirection_mulVec_eq_zero (lpKarmarkarMatrix P x) hrow hcone
    (c := lpKarmarkarCost P x z)

/-- A projected residual smaller than the mean makes the affine multiplier
strictly feasible in the objective section. -/
theorem lpKarmarkarDualLine_strict_of_small (P : LinearProgram m n) {x : n → ℝ} {z : ℝ}
    (hx : ∀ i, 0 < x i)
    (hp : ‖(WithLp.toLp 2 (lpKarmarkarDirection P x z) : EuclideanSpace ℝ (n ⊕ Unit))‖ <
      (P.primalObjective x - z) / (Fintype.card n + 1)) :
    lpKarmarkarDualLine P x z ∈ strictAnalyticPolytope
      (lpObjectiveLevelMatrix P Unit) (lpObjectiveLevelCost P Unit z) := by
  let p := lpKarmarkarDirection P x z
  let μ := (P.primalObjective x - z) / (Fintype.card n + 1)
  have hi (j : n ⊕ Unit) : -μ < p j := by
    exact (abs_lt.mp ((PiLp.norm_apply_le (WithLp.toLp 2 p) j).trans_lt hp)).1
  intro j
  have h := hi j
  dsimp only [p] at h
  rw [lpKarmarkarDirection_eq] at h
  have hprod : 0 < lpKarmarkarLift x j *
      Sum.elim (polytopeSlack P.A P.c (lpKarmarkarDualLine P x z))
        (fun _ ↦ P.b ⬝ᵥ lpKarmarkarDualLine P x z - z) j := by
    change -μ < _ - μ at h
    linarith only [h]
  rw [polytopeSlack_lpObjectiveLevel]
  exact pos_of_mul_pos_right hprod (lpKarmarkarLift_pos hx j).le

omit [Fintype m] [DecidableEq m] [DecidableEq n] in
/-- In the affine chart the canonical objective is the last coordinate times
the original primal gap above the threshold. -/
theorem lpKarmarkarCost_dotProduct_inverse (P : LinearProgram m n) (x : n → ℝ)
    (z : ℝ) {u : (n ⊕ Unit) → ℝ} (ht : 0 < u (.inr ())) :
    lpKarmarkarCost P x z ⬝ᵥ u =
      u (.inr ()) * (P.primalObjective (lpKarmarkarInverse x u) - z) := by
  classical
  let D := diagonal (lpKarmarkarLift x)
  let t := u (.inr ())
  have hD : D *ᵥ u = t • lpKarmarkarLift (lpKarmarkarInverse x u) := by
    funext j
    rw [mulVec_diagonal]
    cases j with
    | inl j =>
      change x j * u (.inl j) = t * (x j * u (.inl j) / t)
      rw [mul_comm t, div_mul_cancel₀ _ (show t ≠ 0 from ht.ne')]
    | inr j => cases j; simp [lpKarmarkarLift, t]
  have hcost :
      lpKarmarkarCost P x z ⬝ᵥ u = lpObjectiveLevelCost P Unit z ⬝ᵥ (D *ᵥ u) := by
    rw [dotProduct, dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mulVec_diagonal]
    dsimp [lpKarmarkarCost]
    ring
  rw [hcost, hD, dotProduct_smul, lpObjectiveLevelCost_dotProduct_lpKarmarkarLift]
  rfl

/-- Step 3 of Algorithm 4.1 takes a normalized projected step in the canonical simplex. -/
noncomputable def lpKarmarkarTrial (P : LinearProgram m n) (x : n → ℝ) (z α : ℝ) :
    (n ⊕ Unit) → ℝ :=
  (fun _ ↦ 1) + karmarkarPotentialDisplacement (lpKarmarkarMatrix P x) (lpKarmarkarCost P x z)
    (fun _ ↦ 1) α

/-- The trial point of Step 3 dehomogenized to the original primal variables. -/
noncomputable def lpKarmarkarPrimalStep (P : LinearProgram m n)
    (x : n → ℝ) (z α : ℝ) : n → ℝ :=
  lpKarmarkarInverse x (lpKarmarkarTrial P x z α)

private theorem lpKarmarkarDirection_slack_sub_mean (P : LinearProgram m n)
    (x : n → ℝ) (z : ℝ) :
    lpKarmarkarDirection P x z =
      polytopeSlack (lpKarmarkarMatrix P x) (lpKarmarkarCost P x z) (lpKarmarkarDualLine P x z) -
        ((P.primalObjective x - z) / (Fintype.card n + 1)) • (fun _ ↦ 1) := by
  ext j
  simp [lpKarmarkarDirection_eq, lpKarmarkarSlack_eq, polytopeSlack_lpObjectiveLevel]

/-- The projected primal update preserves strict feasibility and decreases the
primal potential according to the residual norm in Section 4.1.
A feasible dual lower bound suffices, including a bound attained at optimality. -/
theorem lpKarmarkarPrimalStep_decrease (P : LinearProgram m n) (hA : LinearIndependent ℝ P.A)
    {x : n → ℝ} (hx : x ∈ P.primalInterior) {ys : (m → ℝ) × (n → ℝ)}
    (hys : ys ∈ P.dualFeasible)
    {z α : ℝ} (hz : z ≤ P.dualObjective ys) (hg : z < P.primalObjective x)
    (hα₀ : 0 ≤ α) (hα₁ : α < 1) (hdir : lpKarmarkarDirection P x z ≠ 0) :
    let x' := lpKarmarkarPrimalStep P x z α
    x' ∈ P.primalInterior ∧ z < P.primalObjective x' ∧
      lpPrimalPotential P 1 z x' - lpPrimalPotential P 1 z x ≤
        -α * ((Fintype.card n + 1) / (P.primalObjective x - z)) *
          ‖(WithLp.toLp 2 (lpKarmarkarDirection P x z) : EuclideanSpace ℝ (n ⊕ Unit))‖ +
          α ^ 2 / (2 * (1 - α)) := by
  intro x'
  let A := lpKarmarkarMatrix P x
  let c := lpKarmarkarCost P x z
  let e : n ⊕ Unit → ℝ := fun _ ↦ 1
  let p := lpKarmarkarDirection P x z
  let r := ‖(WithLp.toLp 2 p : EuclideanSpace ℝ (n ⊕ Unit))‖
  let d : (n ⊕ Unit) → ℝ := -(α / r) • p
  let u := lpKarmarkarTrial P x z α
  have hu_eq : u = e + d := rfl
  have hr : 0 < r := norm_pos_iff.mpr fun hz ↦
    hdir ((WithLp.toLp_injective 2) (by simpa only [WithLp.toLp_zero] using hz))
  have hd₂ : ‖(WithLp.toLp 2 d : EuclideanSpace ℝ (n ⊕ Unit))‖ = α := by
    change ‖(WithLp.toLp 2 (-(α / r) • p) : EuclideanSpace ℝ (n ⊕ Unit))‖ = α
    rw [WithLp.toLp_smul, norm_smul, Real.norm_eq_abs, abs_neg,
      abs_of_nonneg (div_nonneg hα₀ hr.le), div_mul_cancel₀ _ hr.ne']
  have hd (j : n ⊕ Unit) : |d j| ≤ α := hd₂ ▸ PiLp.norm_apply_le (WithLp.toLp 2 d) j
  have hdSup : ‖d‖ ≤ α := (pi_norm_le_iff_of_nonneg hα₀).mpr hd
  have heker : A *ᵥ e = 0 := lpKarmarkarMatrix_mulVec_one P hx.1
  have ⟨hpker, hpsum⟩ := lpKarmarkarDirection_orthogonal P hA hx z
  have hdker : A *ᵥ d = 0 := by
    change A *ᵥ (-(α / r) • p) = 0
    rw [mulVec_smul, hpker, smul_zero]
  have hdsum : ∑ j, d j = 0 := by
    simp only [d, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    change -(α / r) * (∑ j, lpKarmarkarDirection P x z j) = 0
    rw [hpsum, mul_zero]
  have he_dot : e ⬝ᵥ d = 0 := by simpa [e, dotProduct] using hdsum
  have hu_pos (j : n ⊕ Unit) : 0 < u j := by
    rw [hu_eq]
    change 0 < 1 + d j
    linarith only [hα₁, (neg_le_neg (hd j)).trans (neg_abs_le (d j))]
  have hu : u ∈ lpKarmarkarSimplex P x := by
    refine ⟨?_, ?_, fun j ↦ (hu_pos j).le⟩
    · rw [hu_eq, mulVec_add, heker, hdker, add_zero]
    · rw [hu_eq]
      simp [Pi.add_apply, Finset.sum_add_distrib, hdsum, e, Fintype.card_sum]
  have hxpos := (P.mem_primalInterior.mp hx).2
  have hx' : x' ∈ P.primalInterior := lpKarmarkarInverse_mem_interior P hxpos hu hu_pos
  have hg' : z < P.primalObjective x' := by
    by_contra! hbad
    have hw := P.weak_duality_theorem_1_11 hx'.1 hys
    have heq : P.primalObjective x' = P.dualObjective ys := le_antisymm (hbad.trans hz) hw
    have hs_eq : ys.2 = 0 := by
      have hc := (P.objective_eq_iff_complementary hx'.1 hys).mp heq
      exact funext fun j ↦ (mul_eq_zero.mp (hc j)).resolve_left
        ((P.mem_primalInterior.mp hx').2 j).ne'
    have h := P.dualityGap_eq_dotProduct hx.1 hys
    rw [hs_eq, dotProduct_zero] at h
    change P.primalObjective x - P.dualObjective ys = 0 at h
    linarith only [h, hg, hbad, heq, hz]
  have hgE : 0 < c ⬝ᵥ e := by
    dsimp only [c, e]
    rw [lpKarmarkarCost_dotProduct_one]
    exact sub_pos.mpr hg
  have huCost : 0 < c ⬝ᵥ u := by
    rw [lpKarmarkarCost_dotProduct_inverse P x z (hu_pos (.inr ()))]
    exact mul_pos (hu_pos (.inr ())) (sub_pos.mpr hg')
  let y := lpKarmarkarDualLine P x z
  let μ := (P.primalObjective x - z) / (Fintype.card n + 1)
  have hp_eq : p = c - Aᵀ *ᵥ y - μ • e := lpKarmarkarDirection_slack_sub_mean P x z
  have hcd : c ⬝ᵥ d = p ⬝ᵥ d := by
    rw [hp_eq, sub_dotProduct, sub_dotProduct, dotProduct_comm (Aᵀ *ᵥ y) d,
      dotProduct_transpose_mulVec, hdker, dotProduct_zero, smul_dotProduct, he_dot, smul_zero,
      sub_zero, sub_zero]
  have hdescent : p ⬝ᵥ d = -α * r := by
    change p ⬝ᵥ (-(α / r) • p) = _
    rw [dotProduct_smul, smul_eq_mul, dotProduct_self_eq_norm_sq]
    change -(α / r) * r ^ 2 = _
    rw [sq, ← mul_assoc, neg_mul, div_mul_cancel₀ _ hr.ne']
  have hdiag : diagonal e = 1 := diagonal_one
  have hstep : e + diagonal e *ᵥ d = u := by rw [hu_eq, hdiag, one_mulVec]
  have hpot := primalAnalyticPotential_step_le (c := c) (d := d) (fun _ ↦ zero_lt_one) hgE
    (hdSup.trans_lt hα₁) (hstep.symm ▸ huCost)
  rw [hstep, hdiag, one_mulVec, hd₂, hdsum, sub_zero, hcd, hdescent] at hpot
  have hrem : α ^ 2 / (2 * (1 - ‖d‖)) ≤ α ^ 2 / (2 * (1 - α)) :=
    div_le_div_of_nonneg_left (sq_nonneg α) (mul_pos two_pos (sub_pos.mpr hα₁))
      (by linarith only [hdSup])
  have hInv : lpKarmarkarProjectiveMap x x' = u :=
    lpKarmarkarProjectiveMap_inverse P hxpos hu (hu_pos (.inr ()))
  have he : lpKarmarkarProjectiveMap x x = e := lpKarmarkarProjectiveMap_self hxpos
  have hdiff := lpKarmarkarProjectiveMap_potential_difference P hxpos hxpos
    (P.mem_primalInterior.mp hx').2 hg hg'
  rw [hInv, he] at hdiff
  change primalAnalyticPotential c u - primalAnalyticPotential c e = _ at hdiff
  refine ⟨hx', hg', ?_⟩
  rw [← hdiff]
  have hce : c ⬝ᵥ e = P.primalObjective x - z := lpKarmarkarCost_dotProduct_one P x z
  rw [hce] at hpot
  have ht := hpot.trans (add_le_add_right hrem _)
  simp only [Fintype.card_sum, Fintype.card_unit, Nat.cast_add, Nat.cast_one] at ht
  change _ ≤ -α * ((Fintype.card n + 1) / (P.primalObjective x - z)) * r + _
  convert ht using 1
  ring

/-- **Lemma 4.1** of [ye1997interior] for an active projected step. A residual at least the
mean and radius $2/5$ give decrease $4/15$, which is greater than the stated $.2$.

**Typo.** The lemma display prints $\delta\ge 2$. The preceding text gives $\delta\ge .2$, and
the display omits the decimal point. -/
theorem lemma_4_1 (P : LinearProgram m n) (hA : LinearIndependent ℝ P.A)
    {x : n → ℝ} (hx : x ∈ P.primalInterior) {ys : (m → ℝ) × (n → ℝ)}
    (hys : ys ∈ P.dualFeasible)
    {z zNext : ℝ} (hcut : z ≤ zNext) (hz : zNext ≤ P.dualObjective ys)
    (hg : zNext < P.primalObjective x)
    (hp : (P.primalObjective x - zNext) / (Fintype.card n + 1) ≤
      ‖(WithLp.toLp 2 (lpKarmarkarDirection P x zNext) : EuclideanSpace ℝ (n ⊕ Unit))‖) :
    let x' := lpKarmarkarPrimalStep P x zNext (2 / 5)
    x' ∈ P.primalInterior ∧ zNext < P.primalObjective x' ∧
      lpPrimalPotential P 1 zNext x' ≤ lpPrimalPotential P 1 z x - 4 / 15 := by
  let N : ℝ := Fintype.card n + 1
  let g := P.primalObjective x - zNext
  let r := ‖(WithLp.toLp 2 (lpKarmarkarDirection P x zNext) : EuclideanSpace ℝ (n ⊕ Unit))‖
  have hN : 0 < N := by positivity
  have hg₀ : 0 < g := sub_pos.mpr hg
  have hdir : lpKarmarkarDirection P x zNext ≠ 0 := by
    intro hzero
    have hr : 0 < r := (div_pos hg₀ hN).trans_le hp
    simp [r, hzero] at hr
  have ⟨hx', hg', hstep⟩ := lpKarmarkarPrimalStep_decrease P hA hx hys hz hg
    (by norm_num : (0 : ℝ) ≤ 2 / 5) (by norm_num) hdir
  have hprod : 1 ≤ (N / g) * r := by
    have h := mul_le_mul_of_nonneg_left hp (div_nonneg hN.le hg₀.le)
    change (N / g) * (g / N) ≤ (N / g) * r at h
    rw [show (N / g) * (g / N) = 1 by field_simp [hg₀.ne', hN.ne']] at h
    exact h
  have hmono : lpPrimalPotential P 1 zNext x ≤ lpPrimalPotential P 1 z x := by
    unfold lpPrimalPotential
    have hlog := Real.log_le_log hg₀ (sub_le_sub_left hcut (P.primalObjective x))
    exact sub_le_sub_right (mul_le_mul_of_nonneg_left hlog hN.le) _
  refine ⟨hx', hg', ?_⟩
  change _ - lpPrimalPotential P 1 zNext x ≤ -(2 / 5) * (N / g) * r +
    (2 / 5) ^ 2 / (2 * (1 - 2 / 5)) at hstep
  norm_num at hstep
  linarith only [hstep, hprod, hmono]

end Ye
