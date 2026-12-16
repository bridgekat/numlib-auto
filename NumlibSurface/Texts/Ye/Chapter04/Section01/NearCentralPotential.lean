/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter03.Section01.RelativeErrors
import NumlibSurface.Texts.Ye.Chapter04.Section01.PotentialBounds

/-!
# Ye, Section 4.1: Potential bounds near the central path

The relative primal error of the added coordinate controls the ratio between the
test point's threshold gap and the gap at the objective section's center [ye1997interior].

## Main results

* Corollary 4.3, `Ye.corollary_4_3`. The initial section's central gap and the
  starting primal barrier excess give explicit corrections for an arbitrary start.
* `Ye.corollary_4_3_centralStart` recovers the $O(n)$ loss at a central start.

## Deviations from the source

* **Equation (4.9)** (typo). The source divides the mean product by $n$; the augmented vector
  has $n+1$ coordinates, and the mean divides by $n+1$. See `Ye.lpObjectiveLevelProximity`.
* **Corollary 4.3** (correction). For an arbitrary interior start the loss is not $O(n)$; the
  bound retains the initial gap ratio and barrier excess. Counterexample:
  `Ye.corollary_4_3_unbounded_initialGapPenalty`. See `Ye.corollary_4_3`.
-/

open Matrix Set
open scoped BigOperators Matrix

namespace Ye

variable {m n : Type*} [Fintype m] [Fintype n]

/-- **Equation (4.9)** of [ye1997interior]. The proximity is the norm of the
complementarity residual relative to the mean $(c^Tx-z)/(n+1)$.

**Typo.** The source divides by $n$ in both places. The augmented vector has $n+1$
coordinates, whose products sum to $c^Tx-z$, so the mean is $(c^Tx-z)/(n+1)$. -/
noncomputable def lpObjectiveLevelProximity (P : LinearProgram m n) (z : ℝ)
    (x : n → ℝ) (y : m → ℝ) : ℝ :=
  let μ := (P.primalObjective x - z) / (Fintype.card n + 1)
  let s := polytopeSlack (lpObjectiveLevelMatrix P Unit) (lpObjectiveLevelCost P Unit z) y
  primalDualCenterProximity (μ⁻¹ • lpKarmarkarLift x) s

/-- The primal objective strictly exceeds a strictly feasible objective threshold. -/
theorem lpObjectiveLevel_gap_pos (P : LinearProgram m n) {z : ℝ}
    {x : n → ℝ} {y : m → ℝ} (hx : x ∈ P.primalInterior)
    (hy : y ∈ strictAnalyticPolytope (lpObjectiveLevelMatrix P Unit)
      (lpObjectiveLevelCost P Unit z)) :
    0 < P.primalObjective x - z := by
  rw [← lpObjectiveLevel_lift_gap P hx.1 z y]
  exact Finset.sum_pos (fun j _ ↦
    mul_pos (lpKarmarkarLift_pos (P.mem_primalInterior.mp hx).2 j) (hy j)) Finset.univ_nonempty

/-- The normalized proximity bound is equivalent to the radius condition of (4.9)
with the mean product over all augmented coordinates. -/
theorem lpObjectiveLevelProximity_le_iff (P : LinearProgram m n) {z β : ℝ}
    {x : n → ℝ} {y : m → ℝ} (hx : x ∈ P.primalInterior)
    (hy : y ∈ strictAnalyticPolytope (lpObjectiveLevelMatrix P Unit)
      (lpObjectiveLevelCost P Unit z)) :
    let μ := (P.primalObjective x - z) / (Fintype.card n + 1)
    let s := polytopeSlack (lpObjectiveLevelMatrix P Unit) (lpObjectiveLevelCost P Unit z) y
    lpObjectiveLevelProximity P z x y ≤ β ↔
      ‖(WithLp.toLp 2 (fun j ↦ lpKarmarkarLift x j * s j - μ) :
        EuclideanSpace ℝ (n ⊕ Unit))‖ ≤ β * μ := by
  intro μ s
  have hμ : 0 < μ := div_pos (lpObjectiveLevel_gap_pos P hx hy) (by positivity)
  let r : EuclideanSpace ℝ (n ⊕ Unit) :=
    WithLp.toLp 2 (fun j ↦ lpKarmarkarLift x j * s j - μ)
  have hr :
      WithLp.toLp 2 (fun j ↦ (μ⁻¹ • lpKarmarkarLift x) j * s j - 1) = μ⁻¹ • r := by
    ext j
    change μ⁻¹ * lpKarmarkarLift x j * s j - 1 =
      μ⁻¹ * (lpKarmarkarLift x j * s j - μ)
    rw [mul_sub, inv_mul_cancel₀ hμ.ne', ← mul_assoc]
  change ‖(WithLp.toLp 2 (fun j ↦ (μ⁻¹ • lpKarmarkarLift x) j * s j - 1) :
    EuclideanSpace ℝ (n ⊕ Unit))‖ ≤ β ↔ ‖r‖ ≤ β * μ
  rw [hr, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hμ), ← div_eq_inv_mul]
  exact div_le_iff₀ hμ

/-- The relative primal error in the added coordinate controls the threshold-gap ratio. -/
theorem lpObjectiveLevel_gap_le_of_proximity (P : LinearProgram m n) {z β : ℝ}
    {x : n → ℝ} {y ya : m → ℝ}
    (hx : x ∈ P.primalInterior)
    (hy : y ∈ strictAnalyticPolytope (lpObjectiveLevelMatrix P Unit)
      (lpObjectiveLevelCost P Unit z))
    (ha : IsDualAnalyticCenter (lpObjectiveLevelMatrix P Unit) (lpObjectiveLevelCost P Unit z) ya)
    (hβ : β < 1) (hprox : lpObjectiveLevelProximity P z x y ≤ β) :
    (1 - β) * (P.primalObjective x - z) ≤ (Fintype.card n + 1) * (P.b ⬝ᵥ ya - z) := by
  let A := lpObjectiveLevelMatrix P Unit
  let c := lpObjectiveLevelCost P Unit z
  let s := polytopeSlack A c y
  let sa := polytopeSlack A c ya
  let μ := (P.primalObjective x - z) / (Fintype.card n + 1)
  let u := μ⁻¹ • lpKarmarkarLift x
  let η := primalDualCenterProximity u s
  let j : n ⊕ Unit := .inr ()
  have hμ : 0 < μ := div_pos (lpObjectiveLevel_gap_pos P hx hy) (by positivity)
  have hsa : 0 < sa j := ha.positive_slack j
  have hu : u ∈ primalAnalyticCone A := by
    refine ⟨?_, fun i ↦ mul_pos (inv_pos.mpr hμ)
      (lpKarmarkarLift_pos (P.mem_primalInterior.mp hx).2 i)⟩
    rw [mulVec_smul, lpObjectiveLevelMatrix_mulVec_lpKarmarkarLift, hx.1.1, sub_self, smul_zero]
  have hηβ : η ≤ β := hprox
  have hη : η < 1 := hηβ.trans_lt hβ
  let r : EuclideanSpace ℝ (n ⊕ Unit) := WithLp.toLp 2 (fun i ↦ (sa i)⁻¹ / u i - 1)
  have hr : ‖r‖ ≤ η / (1 - η) := (dualAnalyticCenter_relative_errors hu hy ha hη).2
  have hfrac : η / (1 - η) ≤ β / (1 - β) := by
    apply (div_le_div_iff₀ (sub_pos.mpr hη) (sub_pos.mpr hβ)).2
    nlinarith only [hηβ]
  have hj : (sa j)⁻¹ / u j - 1 ≤ β / (1 - β) :=
    (le_abs_self _).trans ((PiLp.norm_apply_le r j).trans (hr.trans hfrac))
  have he : (sa j)⁻¹ / u j = μ / sa j := by
    change (sa j)⁻¹ / (μ⁻¹ * 1) = μ / sa j
    rw [mul_one, div_inv_eq_mul, div_eq_inv_mul]
  have hratio : μ / sa j ≤ 1 / (1 - β) := by
    rw [he] at hj
    have hone : 1 + β / (1 - β) = 1 / (1 - β) := by
      field_simp [(sub_pos.mpr hβ).ne']
      ring
    linarith only [hj, hone]
  have hwidth := (div_le_div_iff₀ hsa (sub_pos.mpr hβ)).1 hratio
  have hN : 0 < (Fintype.card n : ℝ) + 1 := by positivity
  have hμN : μ * (Fintype.card n + 1) = P.primalObjective x - z := div_mul_cancel₀ _ hN.ne'
  have hobj : sa j = P.b ⬝ᵥ ya - z := by
    dsimp only [sa, A, c, j]
    rw [polytopeSlack_lpObjectiveLevel]
    rfl
  rw [hobj, one_mul] at hwidth
  have h := mul_le_mul_of_nonneg_left hwidth hN.le
  nlinarith only [h, congrArg ((1 - β) * ·) hμN]

/-- **Corollary 4.3** of [ye1997interior] for a central start. The neighborhood
condition adds at most $(n+1)\log(1/(1-\beta))$ to the loss in Proposition 4.2. -/
theorem corollary_4_3_centralStart (P : LinearProgram m n) (hA : LinearIndependent ℝ P.A)
    {μ₀ : ℝ} {x₀ x : n → ℝ} {ys₀ ysStar : (m → ℝ) × (n → ℝ)} {y : m → ℝ}
    (h₀ : IsLPCentralPoint P μ₀ x₀ ys₀) (hStar : ysStar ∈ P.dualFeasible)
    {z β : ℝ} (hz : P.dualObjective ys₀ - μ₀ ≤ z) (hzStar : z < P.dualObjective ysStar)
    (hx : x ∈ P.primalInterior)
    (hy : y ∈ strictAnalyticPolytope (lpObjectiveLevelMatrix P Unit)
      (lpObjectiveLevelCost P Unit z))
    (hβ : β < 1) (hprox : lpObjectiveLevelProximity P z x y ≤ β) :
    let z₀ := P.dualObjective ys₀ - μ₀
    let L := (Fintype.card n + 1) * (Real.log ((P.primalObjective x - z) /
      (P.primalObjective x₀ - z₀)) + Real.log (1 - β)) - Fintype.card n * Real.log 2
    lpObjectiveLevelMaxPotential P z₀ + L ≤ lpObjectiveLevelMaxPotential P z ∧
      ∀ v ∈ P.primalInterior,
        lpPrimalPotential P 1 z₀ x₀ + L ≤ lpPrimalPotential P 1 z v := by
  intro z₀ L
  obtain ⟨xa, ysa, ha, hmax, hprim⟩ := proposition_4_2 P hA h₀ hStar hz hzStar
  let μa := P.dualObjective ysa - z
  have hcenter := lpObjectiveLevelCenter_of_lpCentralPoint ha
  change IsDualAnalyticCenter (lpObjectiveLevelMatrix P Unit)
    (lpObjectiveLevelCost P Unit (P.dualObjective ysa - μa)) ysa.1 at hcenter
  rw [show P.dualObjective ysa - μa = z from sub_sub_cancel _ _] at hcenter
  have hgap : P.primalObjective xa - z = (Fintype.card n + 1) * μa := by
    have he := (P.dualityGap_eq_dotProduct ha.primalFeasible ha.dualFeasible).trans ha.dotProduct_eq
    unfold LinearProgram.dualityGap at he
    dsimp only [μa]
    linarith only [he]
  have hnear := lpObjectiveLevel_gap_le_of_proximity P hx hy hcenter hβ hprox
  change (1 - β) * (P.primalObjective x - z) ≤ (Fintype.card n + 1) * μa at hnear
  rw [← hgap] at hnear
  have hg := lpObjectiveLevel_gap_pos P hx hy
  have hg₀ : 0 < P.primalObjective x₀ - z₀ :=
    sub_pos.mpr ((sub_lt_self _ h₀.2.2.1).trans_le
      (P.weak_duality_theorem_1_11 h₀.primalFeasible h₀.dualFeasible))
  have hlog := Real.log_le_log
    (div_pos (mul_pos (sub_pos.mpr hβ) hg) hg₀) (div_le_div_of_nonneg_right hnear hg₀.le)
  rw [mul_div_assoc, Real.log_mul (sub_pos.mpr hβ).ne' (div_pos hg hg₀).ne'] at hlog
  have hL : L ≤ (Fintype.card n + 1) * Real.log ((P.primalObjective xa - z) /
      (P.primalObjective x₀ - z₀)) - Fintype.card n * Real.log 2 := by
    dsimp only [L]
    have h := mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ (Fintype.card n : ℝ) + 1)
    linarith only [h]
  exact ⟨(add_le_add_right hL _).trans hmax,
    fun v hv ↦ (add_le_add_right hL _).trans (hprim v hv)⟩

/-- **Corollary 4.3** of [ye1997interior] for an arbitrary strictly feasible start.
The comparison uses the central primal gap $g_a$ of the initial section, the
supplied start gap $g_0$, and the initial primal barrier excess $E_0$.
The max-potential bound subtracts $(n+1)\log(g_a/g_0)$ from the central-start
estimate. The primal-potential bound also subtracts $E_0$.

**Correction.** The source states the bounds with a loss $O(n)$ for any interior starting
point. That loss is not uniform in the start: `Ye.corollary_4_3_unbounded_initialGapPenalty`
shows that the log-gap term can exceed $Cn$ for every fixed $C$. The terms with $g_a$ and $E_0$
account for the deviation of the start from the center, and vanish at a central start
(`Ye.corollary_4_3_centralStart`). -/
theorem corollary_4_3 [Nonempty n] (P : LinearProgram m n) (hA : LinearIndependent ℝ P.A)
    {x₀ x : n → ℝ} {ys₀ ysStar : (m → ℝ) × (n → ℝ)} {y : m → ℝ}
    (hx₀ : x₀ ∈ P.primalInterior) (hy₀ : ys₀ ∈ P.dualInterior)
    (hStar : ysStar ∈ P.dualFeasible) {z β : ℝ}
    (hz : P.dualObjective ys₀ - P.dualityGap x₀ ys₀ / Fintype.card n ≤ z)
    (hzStar : z < P.dualObjective ysStar) (hx : x ∈ P.primalInterior)
    (hy : y ∈ strictAnalyticPolytope (lpObjectiveLevelMatrix P Unit)
      (lpObjectiveLevelCost P Unit z))
    (hβ : β < 1) (hprox : lpObjectiveLevelProximity P z x y ≤ β) :
    let z₀ := P.dualObjective ys₀ - P.dualityGap x₀ ys₀ / Fintype.card n
    let N : ℝ := Fintype.card n + 1
    let g₀ := P.primalObjective x₀ - z₀
    let E₀ := lpPrimalPotential P 1 z₀ x₀ -
      (lpObjectiveLevelMaxPotential P z₀ + N * Real.log N)
    let L := N * (Real.log ((P.primalObjective x - z) / g₀) + Real.log (1 - β)) -
      Fintype.card n * Real.log 2
    ∃ xa ysa, IsLPCentralPoint P (P.dualObjective ysa - z₀) xa ysa ∧
      let R := N * Real.log ((P.primalObjective xa - z₀) / g₀)
      0 ≤ E₀ ∧
        lpObjectiveLevelMaxPotential P z₀ + L - R ≤ lpObjectiveLevelMaxPotential P z ∧
        ∀ v ∈ P.primalInterior,
          lpPrimalPotential P 1 z₀ x₀ + L - R - E₀ ≤ lpPrimalPotential P 1 z v := by
  intro z₀ N g₀ E₀ L
  have hgap₀ : 0 < P.dualityGap x₀ ys₀ := by
    rw [P.dualityGap_eq_dotProduct hx₀.1 hy₀.1]
    exact Finset.sum_pos (fun j _ ↦ mul_pos ((P.mem_primalInterior.mp hx₀).2 j)
      ((P.mem_dualInterior.mp hy₀).2 j)) Finset.univ_nonempty
  have hz₀ : z₀ < P.dualObjective ys₀ :=
    sub_lt_self _ (div_pos hgap₀ (by positivity))
  obtain ⟨ya, ha, _⟩ := existsUnique_lpObjectiveLevelCenter (k := Unit)
    P hA hx₀ hy₀ hy₀.1 hz₀
  obtain ⟨xa, hRef⟩ := lpCentralPoint_of_lpObjectiveLevelCenter P ha
  let ysa := (ya, polytopeSlack P.A P.c ya)
  let μa := P.dualObjective ysa - z₀
  have hc : IsLPCentralPoint P μa xa ysa := hRef
  have hlevel : P.dualObjective ysa - μa = z₀ := sub_sub_cancel _ _
  have hB := corollary_4_3_centralStart P hA hc hStar (hlevel.symm ▸ hz) hzStar hx hy hβ hprox
  dsimp only at hB
  rw [hlevel] at hB
  have hmaxEq := lpObjectiveLevel_potential_eq_of_central hc
  dsimp only at hmaxEq
  rw [hlevel] at hmaxEq
  have hnonneg : 0 ≤ E₀ :=
    sub_nonneg.mpr (lpObjectiveLevel_primal_potential_ge P hx₀ ha)
  have hga := lpObjectiveLevel_gap_pos P hc.1 ha.1
  have hg := lpObjectiveLevel_gap_pos P hx hy
  have hg₀ : 0 < g₀ := lpObjectiveLevel_gap_pos P hx₀ ha.1
  have hlog :
      Real.log ((P.primalObjective x - z) / (P.primalObjective xa - z₀)) =
        Real.log ((P.primalObjective x - z) / g₀) -
          Real.log ((P.primalObjective xa - z₀) / g₀) := by
    rw [Real.log_div hg.ne' hga.ne', Real.log_div hg.ne' hg₀.ne',
      Real.log_div hga.ne' hg₀.ne']
    ring
  have hchange :
      (Fintype.card n + 1) *
          (Real.log ((P.primalObjective x - z) / (P.primalObjective xa - z₀)) +
            Real.log (1 - β)) - Fintype.card n * Real.log 2 =
        L - N * Real.log ((P.primalObjective xa - z₀) / g₀) := by
    rw [hlog]
    dsimp only [L, N]
    ring
  rw [hchange] at hB
  refine ⟨xa, ysa, hc, hnonneg, ?_, fun v hv ↦ ?_⟩
  · linarith only [hB.1]
  · have h := hB.2 v hv
    dsimp only [E₀, N]
    linarith only [h, hmaxEq]

/-- A central pair has zero augmented proximity at its corresponding threshold. -/
theorem lpObjectiveLevelProximity_eq_zero_of_central {P : LinearProgram m n} {μ : ℝ}
    {x : n → ℝ} {ys : (m → ℝ) × (n → ℝ)} (h : IsLPCentralPoint P μ x ys) :
    lpObjectiveLevelProximity P (P.dualObjective ys - μ) x ys.1 = 0 := by
  let z := P.dualObjective ys - μ
  let s := polytopeSlack (lpObjectiveLevelMatrix P Unit) (lpObjectiveLevelCost P Unit z) ys.1
  let N : ℝ := Fintype.card n + 1
  have hN : 0 < N := by positivity
  have hgap : P.primalObjective x - z = N * μ := by
    have he := (P.dualityGap_eq_dotProduct h.primalFeasible h.dualFeasible).trans h.dotProduct_eq
    dsimp only [LinearProgram.dualityGap] at he
    dsimp only [N, z]
    linarith only [he]
  have hμ : (P.primalObjective x - z) / N = μ := by
    rw [hgap, mul_div_cancel_left₀ _ hN.ne']
  have hs : s = Sum.elim ys.2 (fun _ ↦ μ) := by
    obtain ⟨hd, _⟩ := P.mem_dualInterior.mp h.2.1
    dsimp only [s]
    rw [polytopeSlack_lpObjectiveLevel]
    simp [polytopeSlack, z, LinearProgram.dualObjective, ← eq_sub_iff_add_eq'.mpr hd]
  have he (j : n ⊕ Unit) : lpKarmarkarLift x j * s j = μ := by
    rw [hs]
    cases j with
    | inl j => exact h.2.2.2 j
    | inr j => simp [lpKarmarkarLift]
  have hres : (fun j ↦ (μ⁻¹ • lpKarmarkarLift x) j * s j - 1) = 0 := by
    funext j
    change μ⁻¹ * lpKarmarkarLift x j * s j - 1 = 0
    rw [mul_assoc, he, inv_mul_cancel₀ h.2.2.1.ne', sub_self]
  change
    primalDualCenterProximity (((P.primalObjective x - z) / N)⁻¹ • lpKarmarkarLift x) s = 0
  rw [hμ, primalDualCenterProximity, hres]
  simp

/-- Counterexample to the printed **Corollary 4.3** of [ye1997interior]. With arbitrary strictly
feasible starts there is no universal $O(n)$ loss in the max-potential bound. The test point can be
an exact center at the same objective threshold, and the log-gap term can exceed $Cn$ for any fixed
coefficient $C$. -/
theorem corollary_4_3_unbounded_initialGapPenalty (C : ℝ) :
    ∃ (d : ℕ) (P : LinearProgram Unit (Unit ⊕ Fin d)),
      LinearIndependent ℝ P.A ∧ P.b ≠ 0 ∧
      ∃ (x₀ x : (Unit ⊕ Fin d) → ℝ)
        (ys₀ ys : (Unit → ℝ) × ((Unit ⊕ Fin d) → ℝ)),
        x₀ ∈ P.primalInterior ∧ ys₀ ∈ P.dualInterior ∧
          let n := Fintype.card (Unit ⊕ Fin d)
          let z₀ := P.dualObjective ys₀ - P.dualityGap x₀ ys₀ / n
          IsLPCentralPoint P (P.dualObjective ys - z₀) x ys ∧
            lpObjectiveLevelProximity P z₀ x ys.1 = 0 ∧
            C * n < (n + 1) * Real.log
              ((P.primalObjective x - z₀) / (P.primalObjective x₀ - z₀)) := by
  obtain ⟨d, hd⟩ := exists_nat_gt (4 * Real.exp (max C 0 + 1))
  let n : ℝ := (d : ℝ) + 1
  have hn : 0 < n := by dsimp [n]; positivity
  have hcard : (Fintype.card (Unit ⊕ Fin d) : ℝ) = n := by simp [n, Fintype.card_sum, add_comm]
  let P : LinearProgram Unit (Unit ⊕ Fin d) :=
    ⟨Matrix.of fun _ ↦ Sum.elim (fun _ ↦ 1) (fun _ ↦ 0), fun _ ↦ 1, fun _ ↦ 1⟩
  let px (t : ℝ) : (Unit ⊕ Fin d) → ℝ := Sum.elim (fun _ ↦ 1) (fun _ ↦ t)
  let dy (v : ℝ) : (Unit → ℝ) × ((Unit ⊕ Fin d) → ℝ) :=
    (fun _ ↦ v, Sum.elim (fun _ ↦ 1 - v) (fun _ ↦ 1))
  have hA : LinearIndependent ℝ P.A := by
    apply linearIndependent_unique_iff.mpr
    intro h
    have e := congrFun h (.inl ())
    change (1 : ℝ) = 0 at e
    norm_num at e
  have hb : P.b ≠ 0 := by
    intro h
    have e := congrFun h ()
    change (1 : ℝ) = 0 at e
    norm_num at e
  have hpx (t : ℝ) (ht : 0 < t) : px t ∈ P.primalInterior := by
    refine P.mem_primalInterior.mpr ⟨?_, ?_⟩
    · funext i
      simp [P, px, mulVec, dotProduct, Fintype.sum_sum_type]
    · rintro (i | i)
      · exact zero_lt_one
      · exact ht
  have hdy (v : ℝ) (hv : v < 1) : dy v ∈ P.dualInterior := by
    refine P.mem_dualInterior.mpr ⟨?_, ?_⟩
    · funext j
      cases j <;> simp [P, dy, mulVec, dotProduct, sub_eq_add_neg, Function.swap]
    · rintro (i | i)
      · exact sub_pos.mpr hv
      · exact zero_lt_one
  let x₀ := px n⁻¹
  let ys₀ := dy 0
  let μ₀ := P.dualityGap x₀ ys₀ / n
  let z₀ := P.dualObjective ys₀ - μ₀
  have hx₀ := hpx n⁻¹ (inv_pos.mpr hn)
  have hy₀ := hdy 0 zero_lt_one
  have hobj₀ : P.dualityGap x₀ ys₀ = 1 + (d : ℝ) * n⁻¹ := by
    simp [LinearProgram.dualityGap, LinearProgram.primalObjective, LinearProgram.dualObjective,
      x₀, ys₀, px, dy, P, dotProduct, Fintype.sum_sum_type]
  have hμ₀ : 0 < μ₀ := by
    dsimp only [μ₀]
    rw [hobj₀]
    positivity
  have hμN : μ₀ * n = 1 + (d : ℝ) * n⁻¹ := by
    dsimp only [μ₀]
    rw [div_mul_cancel₀ _ hn.ne', hobj₀]
  have hμup : μ₀ * n ≤ 2 := by
    have hdn : (d : ℝ) ≤ n := le_add_of_nonneg_right zero_le_one
    have h := (div_le_one hn).2 hdn
    rw [hμN, ← div_eq_mul_inv]
    linarith only [h]
  let μ := (1 + μ₀) / 2
  let x := px μ
  let ys := dy (1 - μ)
  have hμ : 0 < μ := by dsimp [μ]; positivity
  have hys : P.dualObjective ys = 1 - μ := by simp [ys, dy, P, LinearProgram.dualObjective]
  have hys₀ : P.dualObjective ys₀ = 0 := by simp [ys₀, dy, P, LinearProgram.dualObjective]
  have hlevel : P.dualObjective ys - z₀ = μ := by
    rw [hys]
    dsimp only [z₀]
    rw [hys₀]
    dsimp only [μ]
    ring
  have hc : IsLPCentralPoint P μ x ys := by
    refine ⟨hpx μ hμ, hdy (1 - μ) (sub_lt_self _ hμ), hμ, ?_⟩
    rintro (i | i) <;> simp [x, ys, px, dy]
  have hc' : IsLPCentralPoint P (P.dualObjective ys - z₀) x ys := hlevel.symm ▸ hc
  have hgap : P.primalObjective x - z₀ = (n + 1) * μ := by
    have h := (P.dualityGap_eq_dotProduct hc.primalFeasible hc.dualFeasible).trans hc.dotProduct_eq
    rw [hcard] at h
    dsimp only [LinearProgram.dualityGap] at h
    linarith only [h, hlevel]
  have hgap₀ : P.primalObjective x₀ - z₀ = (n + 1) * μ₀ := by
    have he : μ₀ * n = P.dualityGap x₀ ys₀ := div_mul_cancel₀ _ hn.ne'
    unfold LinearProgram.dualityGap at he
    dsimp only [z₀]
    linarith only [he]
  have hrat : (P.primalObjective x - z₀) / (P.primalObjective x₀ - z₀) = μ / μ₀ := by
    rw [hgap, hgap₀, mul_div_mul_left _ _ (by positivity : n + 1 ≠ 0)]
  have hsmall : n / 4 ≤ μ / μ₀ := by
    apply (le_div_iff₀ hμ₀).2
    dsimp only [μ]
    nlinarith only [hμup, hμ₀.le]
  have hexp : Real.exp (max C 0 + 1) < μ / μ₀ := by
    apply lt_of_lt_of_le _ hsmall
    dsimp only [n]
    linarith only [hd]
  have hlog : max C 0 + 1 < Real.log (μ / μ₀) :=
    (Real.lt_log_iff_exp_lt (div_pos hμ hμ₀)).2 hexp
  have hinc : C * n < (n + 1) * Real.log (μ / μ₀) := by
    have h := mul_lt_mul_of_pos_right hlog hn
    have hmax := mul_le_mul_of_nonneg_right (le_max_left C 0) hn.le
    have hlogpos : 0 < Real.log (μ / μ₀) := by
      linarith only [le_max_right C 0, hlog]
    linarith only [h, hmax, hlogpos, hn]
  refine ⟨d, P, hA, hb, x₀, x, ys₀, ys, hx₀, hy₀, ?_⟩
  simp only [hcard]
  change IsLPCentralPoint P (P.dualObjective ys - z₀) x ys ∧
    lpObjectiveLevelProximity P z₀ x ys.1 = 0 ∧ _
  refine ⟨hc', ?_, ?_⟩
  · have h := lpObjectiveLevelProximity_eq_zero_of_central hc'
    rwa [sub_sub_cancel] at h
  · rwa [hrat]

end Ye
