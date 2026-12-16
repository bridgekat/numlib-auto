/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Optimization.InteriorPoint.RelativeErrors
import NumlibSurface.Texts.Ye.Chapter03.Section01

/-!
# Ye, Section 3.1: Relative errors from the analytic center

The primal and dual affine equations make their displacements orthogonal.
The relative errors to the analytic centers are therefore bounded by the
paired complementarity proximity divided by one minus that proximity.
This is §3.1 of [ye1997interior].

## Main results

* `Ye.normalizedPrimalAnalyticMinimizer_eq_invSlack` identifies the normalized
  primal minimizer with the reciprocal of the analytic center slack.
* `Ye.theorem_3_2_iv` gives both relative-error bounds.
-/

open Matrix Set
open scoped BigOperators Matrix

namespace Ye

variable {m n : Type*} [Fintype m] [Fintype n]

/-- The reciprocal slack of an analytic center equals the normalized primal
potential minimizer. -/
theorem normalizedPrimalAnalyticMinimizer_eq_invSlack [Nonempty n]
    {A : Matrix m n ℝ} {c xa : n → ℝ} {ya : m → ℝ}
    (hya : IsDualAnalyticCenter A c ya)
    (hxa : xa ∈ primalAnalyticCone A) (hnorm : c ⬝ᵥ xa = Fintype.card n)
    (hmin : IsMinOn (primalAnalyticPotential c)
      (primalAnalyticCone A ∩ {x | c ⬝ᵥ x = Fintype.card n}) xa) :
    xa = fun i => (polytopeSlack A c ya i)⁻¹ := by
  let sa := polytopeSlack A c ya
  let xbar : n → ℝ := fun i => (sa i)⁻¹
  let N : ℝ := Fintype.card n
  have hN : 0 < N := by
    change 0 < (Fintype.card n : ℝ)
    exact_mod_cast Fintype.card_pos (α := n)
  have hsa : ∀ i, 0 < sa i := hya.positive_slack
  have hxbar : xbar ∈ primalAnalyticCone A :=
    ⟨(isDualAnalyticCenter_iff_mulVec_inv_eq_zero hsa).mp hya, fun i => inv_pos.mpr (hsa i)⟩
  have hcomp (i : n) : xbar i * sa i = 1 := inv_mul_cancel₀ (hsa i).ne'
  have hsum : xbar ⬝ᵥ sa = N := by simp [dotProduct, hcomp, N]
  have hgap (w : n → ℝ) (hw : w ∈ primalAnalyticCone A) : c ⬝ᵥ w = w ⬝ᵥ sa := by
    rw [dotProduct_comm c]
    change w ⬝ᵥ c = w ⬝ᵥ (c - Aᵀ *ᵥ ya)
    rw [dotProduct_sub, dotProduct_transpose_mulVec, hw.1, dotProduct_zero, sub_zero]
  have hpot (w : n → ℝ) (hw : w ∈ primalAnalyticCone A) :
      analyticPrimalDualPotential w sa =
        primalAnalyticPotential c w - dualAnalyticPotential sa := by
    have hlog (i : n) : Real.log (w i * sa i) = Real.log (w i) + Real.log (sa i) :=
      Real.log_mul (hw.2 i).ne' (hsa i).ne'
    simp only [analyticPrimalDualPotential, primalAnalyticPotential, hgap w hw,
      dualAnalyticPotential, hlog, Finset.sum_add_distrib]
    ring
  have hbar : analyticPrimalDualPotential xbar sa = N * Real.log N := by
    apply (analyticPrimalDualPotential_min hxbar.2 hsa).2.mpr
    intro i
    change xbar i * sa i = (xbar ⬝ᵥ sa) / N
    rw [hsum, div_self hN.ne', hcomp]
  have hle := (isMinOn_iff.mp hmin) xbar ⟨hxbar, (hgap xbar hxbar).trans hsum⟩
  have hle' : analyticPrimalDualPotential xa sa ≤ analyticPrimalDualPotential xbar sa := by
    rw [hpot xa hxa, hpot xbar hxbar]
    exact sub_le_sub_right hle _
  have hlower := (analyticPrimalDualPotential_min hxa.2 hsa).1
  have hEq : analyticPrimalDualPotential xa sa = N * Real.log N :=
    le_antisymm (hle'.trans_eq hbar) hlower
  have hmean := (analyticPrimalDualPotential_min hxa.2 hsa).2.mp hEq
  have hxgap : xa ⬝ᵥ sa = N := (hgap xa hxa).symm.trans hnorm
  change xa = xbar
  ext i
  have hi := hmean i
  change xa i * sa i = (xa ⬝ᵥ sa) / N at hi
  rw [hxgap, div_self hN.ne'] at hi
  exact mul_right_cancel₀ (hsa i).ne' (hi.trans (hcomp i).symm)

/-- The relative errors for the multiplier slack and the reciprocal center
are controlled by the complementarity proximity of the current pair. -/
theorem dualAnalyticCenter_relative_errors {A : Matrix m n ℝ}
    {c x : n → ℝ} {y ya : m → ℝ} (hx : x ∈ primalAnalyticCone A)
    (hy : y ∈ strictAnalyticPolytope A c) (hya : IsDualAnalyticCenter A c ya)
    (hη : primalDualCenterProximity x (polytopeSlack A c y) < 1) :
    let s := polytopeSlack A c y
    let sa := polytopeSlack A c ya
    let xa : n → ℝ := fun i => (sa i)⁻¹
    let η := primalDualCenterProximity x s
    ‖(WithLp.toLp 2 (fun i => sa i / s i - 1) : EuclideanSpace ℝ n)‖ ≤ η / (1 - η) ∧
      ‖(WithLp.toLp 2 (fun i => xa i / x i - 1) : EuclideanSpace ℝ n)‖ ≤ η / (1 - η) := by
  let s := polytopeSlack A c y
  let sa := polytopeSlack A c ya
  let xa : n → ℝ := fun i => (sa i)⁻¹
  have hsa : ∀ i, 0 < sa i := hya.positive_slack
  have hxa : A *ᵥ xa = 0 := (isDualAnalyticCenter_iff_mulVec_inv_eq_zero hsa).mp hya
  have hcomp (i : n) : xa i * sa i = 1 := inv_mul_cancel₀ (hsa i).ne'
  have hsd : sa - s = Aᵀ *ᵥ (y - ya) := by
    rw [mulVec_sub]
    ext i
    simp only [sa, s, polytopeSlack, Pi.sub_apply]
    ring
  have hker : A *ᵥ (x - xa) = 0 := by rw [mulVec_sub, hx.1, hxa, sub_self]
  have horth : (x - xa) ⬝ᵥ (sa - s) = 0 := by
    rw [hsd, dotProduct_transpose_mulVec, hker, dotProduct_zero]
  have horth' : (s - sa) ⬝ᵥ (xa - x) = 0 := by
    rw [show s - sa = -(sa - s) by abel, show xa - x = -(x - xa) by abel,
      neg_dotProduct, dotProduct_neg, neg_neg, dotProduct_comm, horth]
  have hsym : primalDualCenterProximity s x = primalDualCenterProximity x s := by
    simp only [primalDualCenterProximity, mul_comm]
  refine ⟨InteriorPoint.norm_relativeDifference_le_of_complementary x s xa sa
    hy hsa hcomp horth hη, ?_⟩
  have hη' : primalDualCenterProximity s x < 1 := hsym ▸ hη
  have h := InteriorPoint.norm_relativeDifference_le_of_complementary s x sa xa
    hx.2 (fun i => inv_pos.mpr (hsa i)) (fun i => by rw [mul_comm, hcomp]) horth' hη'
  change ‖(WithLp.toLp 2 (fun i => xa i / x i - 1) : EuclideanSpace ℝ n)‖ ≤
    primalDualCenterProximity s x / (1 - primalDualCenterProximity s x) at h
  simpa only [hsym] using h

/-- **Theorem 3.2(iv)** of [ye1997interior]. If the paired proximity is below one,
then both primal and dual relative errors from their analytic centers are bounded
by $eta/(1-eta)$. The primal comparison uses the normalized minimizer. -/
theorem theorem_3_2_iv [Nonempty n] {A : Matrix m n ℝ}
    {c x xa : n → ℝ} {y ya : m → ℝ} (hx : x ∈ primalAnalyticCone A)
    (hy : y ∈ strictAnalyticPolytope A c) (hya : IsDualAnalyticCenter A c ya)
    (hxa : xa ∈ primalAnalyticCone A) (hnorm : c ⬝ᵥ xa = Fintype.card n)
    (hmin : IsMinOn (primalAnalyticPotential c)
      (primalAnalyticCone A ∩ {u | c ⬝ᵥ u = Fintype.card n}) xa)
    (hη : primalDualCenterProximity x (polytopeSlack A c y) < 1) :
    let s := polytopeSlack A c y
    let sa := polytopeSlack A c ya
    let η := primalDualCenterProximity x s
    ‖(WithLp.toLp 2 (fun i => sa i / s i - 1) : EuclideanSpace ℝ n)‖ ≤ η / (1 - η) ∧
      ‖(WithLp.toLp 2 (fun i => xa i / x i - 1) : EuclideanSpace ℝ n)‖ ≤ η / (1 - η) := by
  have he := normalizedPrimalAnalyticMinimizer_eq_invSlack hya hxa hnorm hmin
  rw [he]
  exact dualAnalyticCenter_relative_errors hx hy hya hη

end Ye
