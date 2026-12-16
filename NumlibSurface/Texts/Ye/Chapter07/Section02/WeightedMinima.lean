/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter07.Section02.DirectionBlocks

/-!
# Ye, Section 7.2: Weighted least squares for the affine predictor

The affine predictor equations give two weighted minimum-norm problems after
restricting to the strict complementarity blocks [ye1997interior].

## Main results

* Equation (7.7), `Ye.lpAffineDirection_scaled_eq`.
* Lemma 7.4, `Ye.lemma_7_4`. The primal direction and free multiplier minimize
  the two constrained weighted objectives.

## Deviations from the source

* **Lemma 7.4** (typo). The source prints $(d_s)_Z=A_Z^Tv$ and the objective $\|D_Zv\|^2$;
  Equation (7.4) gives $(d_s)_Z=-A_Z^Tv$, and the objective is $\|D_ZA_Z^Tv\|^2$. See
  `Ye.lemma_7_4`.
-/

open Matrix Set
open scoped BigOperators Matrix

namespace Ye

/-- Half the weighted squared norm for the constrained least-squares
problems of Lemma 7.4. -/
noncomputable def lpWeightedSquaredNorm {ι : Type*} [Fintype ι] (w u : ι → ℝ) : ℝ :=
  (1 / 2) * ∑ i, w i * (u i) ^ 2

private theorem lpWeightedSquaredNorm_le_of_orthogonal {ι : Type*} [Fintype ι]
    {w u v : ι → ℝ}
    (hw : ∀ i, 0 ≤ w i) (h : (fun i ↦ w i * u i) ⬝ᵥ (v - u) = 0) :
    lpWeightedSquaredNorm w u ≤ lpWeightedSquaredNorm w v := by
  have hsum :
      (∑ i, w i * v i ^ 2) = (∑ i, w i * u i ^ 2) + (∑ i, w i * (v i - u i) ^ 2) +
        2 * (∑ i, (w i * u i) * (v i - u i)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hnn : 0 ≤ ∑ i, w i * (v i - u i) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i) (sq_nonneg _)
  change (∑ i, (w i * u i) * (v i - u i)) = 0 at h
  unfold lpWeightedSquaredNorm
  linarith only [hsum, hnn, h]

variable {m n : Type*} [Fintype m] [Fintype n]

/-- **Equation (7.7)** of [ye1997interior]. The affine predictor equations
express each directional block in terms of the other block. -/
theorem lpAffineDirection_scaled_eq {A : Matrix m n ℝ} {x s : n → ℝ}
    {d : PrimalDualAnalyticNewtonDirections m n} (hx : ∀ i, 0 < x i)
    (hs : ∀ i, 0 < s i) (hd : IsSymmetricNewtonDirection A x s 0 d) (i : n) :
    d.primal i = -x i - (x i / s i) * d.slack i ∧
      d.slack i = -s i - (s i / x i) * d.primal i := by
  have h := hd.complementarity i
  constructor
  · field_simp [(hs i).ne']
    linear_combination h
  · field_simp [(hx i).ne']
    linear_combination h

/-- **Lemma 7.4** of [ye1997interior]. Let $P$ be a set of coordinates with complement $Z$ such
that some primal feasible $x^*$ vanishes on $Z$ and some dual feasible slack $s^*$ vanishes on
$P$, and let $(d_x,d_y,d_s)$ be the affine predictor direction (7.4) at a strictly
feasible pair, with $D=(XS^{-1})^{1/2}$. Then $(d_x)_P$ minimizes $\frac12\|D_P^{-1}u\|^2$
subject to $A_Pu=-A_Z(d_x)_Z$; moreover $(d_s)_Z=-A_Z^Tv$ for $v=d_y$, and $v$ minimizes
$\frac12\|D_ZA_Z^Tv\|^2$ subject to $A_P^Tv=-(d_s)_P$.

**Typo.** The source writes $(d_s)_Z=A_Z^Tv$ and the objective $\|D_Zv\|^2$ of the second
problem. By Equation (7.4) the multiplier produces the slack with a minus sign, and the
weight $D_Z$ applies to the $Z$ block of the slack $A_Z^Tv$. -/
theorem lemma_7_4 [DecidableEq n] {P : LinearProgram m n} (q : PrimalDualPotentialState P)
    {d : PrimalDualAnalyticNewtonDirections m n}
    (hd : IsSymmetricNewtonDirection P.A q.x q.ys.2 0 d)
    (I : Finset n) {xStar : n → ℝ} {ysStar : (m → ℝ) × (n → ℝ)}
    (hxStar : xStar ∈ P.primalFeasible) (hyStar : ysStar ∈ P.dualFeasible)
    (hP : ∀ i ∈ I, ysStar.2 i = 0) (hZ : ∀ i ∈ Iᶜ, xStar i = 0) :
    let AP := lpColumnBlock P.A I
    let AZ := lpColumnBlock P.A (Iᶜ)
    let xP := (fun i : ↥I ↦ d.primal i)
    let sZ := (fun i : ↥(Iᶜ) ↦ d.slack i)
    let X : Set (↥I → ℝ) := {u | AP *ᵥ u = -(AZ *ᵥ (fun i ↦ d.primal i))}
    let Y : Set (m → ℝ) := {v | APᵀ *ᵥ v = -(fun i : ↥I ↦ d.slack i)}
    (xP ∈ X ∧ IsMinOn (lpWeightedSquaredNorm (fun i : ↥I ↦ q.ys.2 i / q.x i)) X xP) ∧
      sZ = -(AZᵀ *ᵥ d.multiplier) ∧ d.multiplier ∈ Y ∧
      IsMinOn
        (fun v ↦ lpWeightedSquaredNorm (fun i : ↥(Iᶜ) ↦ q.x i / q.ys.2 i) (AZᵀ *ᵥ v))
        Y d.multiplier := by
  intro AP AZ xP sZ X Y
  let A := P.A
  let x := q.x
  let s := q.ys.2
  let y := q.ys.1
  let dy := d.multiplier
  let w := fun i : n ↦ x i / s i
  let w' := fun i : n ↦ s i / x i
  have hx := (P.mem_primalInterior.mp q.primalInterior).2
  have hs := (P.mem_dualInterior.mp q.dualInterior).2
  have hAx := (P.mem_primalInterior.mp q.primalInterior).1
  have hy := (P.mem_dualInterior.mp q.dualInterior).1
  have hdY := (P.mem_dualFeasible.mp hyStar).1
  have hX : xP ∈ X := by
    change AP *ᵥ xP = -(AZ *ᵥ (fun i ↦ d.primal i))
    have h := (lpColumnBlock_mulVec_add_compl A I d.primal).trans hd.primal
    exact eq_neg_of_add_eq_zero_left h
  have hdS (i : n) : d.slack i = -(Aᵀ *ᵥ dy) i := congrFun hd.slack i
  have hY : d.multiplier ∈ Y := by
    change APᵀ *ᵥ dy = -(fun i : ↥I ↦ d.slack i)
    rw [lpColumnBlock_transpose_mulVec]
    funext i
    change (Aᵀ *ᵥ dy) i = -d.slack i
    rw [hdS, neg_neg]
  have hsZ : sZ = -(AZᵀ *ᵥ dy) := by
    rw [lpColumnBlock_transpose_mulVec]
    funext i
    exact hdS i
  refine ⟨⟨hX, ?_⟩, hsZ, hY, ?_⟩
  · have hn : (fun i : ↥I ↦ w' i * xP i) = APᵀ *ᵥ (y + dy - ysStar.1) := by
      rw [lpColumnBlock_transpose_mulVec, mulVec_sub, mulVec_add]
      funext i
      have hzero : (Aᵀ *ᵥ ysStar.1) i = P.c i := by
        have h := congrFun hdY i
        simpa only [Pi.add_apply, hP i i.property, add_zero] using h
      have hi := congrFun hy i
      have he := (lpAffineDirection_scaled_eq hx hs hd i).2
      change d.slack i = -s i - w' i * d.primal i at he
      change w' i * d.primal i =
        (Aᵀ *ᵥ y) i + (Aᵀ *ᵥ dy) i - (Aᵀ *ᵥ ysStar.1) i
      change (Aᵀ *ᵥ y) i + s i = P.c i at hi
      linarith only [he, hdS i, hzero, hi]
    refine isMinOn_iff.mpr fun u hu ↦ lpWeightedSquaredNorm_le_of_orthogonal
      (fun i ↦ div_nonneg (hs i).le (hx i).le) ?_
    change (fun i : ↥I ↦ w' i * xP i) ⬝ᵥ (u - xP) = 0
    have he : AP *ᵥ u = AP *ᵥ xP := hu.trans hX.symm
    rw [hn, dotProduct_comm, dotProduct_transpose_mulVec, mulVec_sub, he, sub_self, dotProduct_zero]
  · let wP : I → ℝ := fun i ↦ w i * d.slack i
    let wZ : ↥(Iᶜ) → ℝ := fun i ↦ w i * d.slack i
    let xPStar : I → ℝ := fun i ↦ xStar i
    have hbalance : A *ᵥ (fun i ↦ w i * d.slack i) = -P.b := by
      have he : d.primal = -x - (fun i ↦ w i * d.slack i) :=
        funext fun i ↦ (lpAffineDirection_scaled_eq hx hs hd i).1
      have h := hd.primal
      rw [he, mulVec_sub, mulVec_neg, hAx, sub_eq_zero] at h
      exact h.symm
    have hsum : AP *ᵥ wP + AZ *ᵥ wZ = -P.b :=
      (lpColumnBlock_mulVec_add_compl A I (fun i ↦ w i * d.slack i)).trans hbalance
    have hstar : AP *ᵥ xPStar = P.b := by
      have h := (lpColumnBlock_mulVec_add_compl A I xStar).trans hxStar.1
      have hzero : (fun i : ↥(Iᶜ) ↦ xStar i) = 0 := funext fun i ↦ hZ i i.property
      rw [hzero, mulVec_zero, add_zero] at h
      exact h
    have hnorm : (fun i : ↥(Iᶜ) ↦ w i * (AZᵀ *ᵥ dy) i) = -wZ := by
      funext i
      have he := congrFun hsZ i
      change d.slack i = -(AZᵀ *ᵥ dy) i at he
      change w i * (AZᵀ *ᵥ dy) i = -(w i * d.slack i)
      rw [he, mul_neg, neg_neg]
    have hnormal :
        AZ *ᵥ (fun i : ↥(Iᶜ) ↦ w i * (AZᵀ *ᵥ dy) i) = AP *ᵥ (xPStar + wP) := by
      rw [hnorm, mulVec_neg, mulVec_add, hstar]
      have h := congrArg Neg.neg hsum
      rw [neg_neg, neg_add] at h
      rw [← h]
      abel
    refine isMinOn_iff.mpr fun v hv ↦ lpWeightedSquaredNorm_le_of_orthogonal
      (fun i ↦ div_nonneg (hx i).le (hs i).le) ?_
    change (fun i : ↥(Iᶜ) ↦ w i * (AZᵀ *ᵥ dy) i) ⬝ᵥ (AZᵀ *ᵥ v - AZᵀ *ᵥ dy) = 0
    have hdiff : APᵀ *ᵥ (v - dy) = 0 := by rw [mulVec_sub, hv, hY, sub_self]
    rw [← mulVec_sub, dotProduct_transpose_mulVec, hnormal,
      ← dotProduct_transpose_mulVec, hdiff, dotProduct_zero]

end Ye
