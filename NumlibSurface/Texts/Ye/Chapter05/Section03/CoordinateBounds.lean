/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter05.Section03.Optimum

/-!
# Ye, Section 5.3.3: Further analysis

Theorem 5.12 of [ye1997interior] compares an iterate in $\mathcal{N}(2\eta)$ with a scaled optimal
pair or infeasibility certificate through the skew pairing: if (LP) has a solution, $\tau$ stays at
least $(1 - 2\eta)/(e^T\bar x + e^T\bar s + 1)$; otherwise $\kappa$ stays bounded below and
$\tau/\theta$ is bounded above and below.

## Main results

* Theorem 5.12, `Ye.theorem_5_12_tau`: the lower bound on $\tau$.
* Theorem 5.12, `Ye.theorem_5_12_kappa`: the bounds on $\kappa$ and $\tau/\theta$ from a
  certificate.
* Theorem 5.12, `Ye.theorem_5_12`: the two cases of the theorem.

## Deviations from the source

* **Theorem 5.12** (reading). The bounds hold at every point of $\mathcal{N}(2\eta)$ with
  $\theta \le 1$, in place of every iterate. See `Ye.theorem_5_12`.
-/

namespace Ye

open Matrix Set

variable {m n : Type*} [Fintype m] [Fintype n]

/-- A normalized original certificate has nonnegative kernel variables and
dual slacks and a combined Farkas margin of one. Either original certificate
can be used by setting the other part to zero. -/
def IsNormalizedHomogeneousSelfDualCertificate (P : LinearProgram m n)
    (x : n → ℝ) (ys : (m → ℝ) × (n → ℝ)) : Prop :=
  P.A *ᵥ x = 0 ∧ P.Aᵀ *ᵥ ys.1 + ys.2 = 0 ∧
    0 ≤ x ∧ 0 ≤ ys.2 ∧ P.b ⬝ᵥ ys.1 - P.c ⬝ᵥ x = 1

private theorem hsd_interior_feasible {P : LinearProgram m n}
    {o : HomogeneousSelfDualOffsets m n} {q : HomogeneousSelfDualPoint m n}
    (h : q ∈ homogeneousSelfDualInterior P o) : q ∈ homogeneousSelfDualLP P o :=
  ⟨h.1, (fun i ↦ (h.2.1 i).le), h.2.2.1.le, (fun i ↦ (h.2.2.2.1 i).le), h.2.2.2.2.le⟩

private theorem hsd_unitStart_product_bounds {P : LinearProgram m n}
    {q : HomogeneousSelfDualPoint m n} {δ : ℝ} (hδ : 0 ≤ δ)
    (h : q ∈ homogeneousCentralNeighborhood P (homogeneousSelfDualOffsets P 1 0 1) δ) :
    0 < q.theta ∧ (1 - δ) * q.theta ≤ q.tau * q.kappa ∧
      q.tau * q.kappa ≤ (1 + δ) * q.theta := by
  have hmean := homogeneousSelfDualMean_eq_theta_of_unitStart (hsd_interior_feasible h.1)
  have hθ : 0 < q.theta := by
    rw [← hmean]
    apply div_pos _ (by positivity)
    refine add_pos_of_nonneg_of_pos ?_ (mul_pos h.1.2.2.1 h.1.2.2.2.2)
    exact dotProduct_nonneg_of_nonneg (fun i ↦ (h.1.2.1 i).le) (fun i ↦ (h.1.2.2.2.1 i).le)
  have hsq : (q.tau * q.kappa - q.theta) ^ 2 ≤ (δ * q.theta) ^ 2 := by
    have hw := h.2
    rw [hmean] at hw
    exact le_trans (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) hw
  obtain ⟨hl, hu⟩ := abs_le_of_sq_le_sq' hsq (mul_nonneg hδ hθ.le)
  exact ⟨hθ, by linarith only [hl], by linarith only [hu]⟩

private theorem hsd_unitStart_compare {P : LinearProgram m n}
    {q z : HomogeneousSelfDualPoint m n}
    (hq : q ∈ homogeneousSelfDualInterior P (homogeneousSelfDualOffsets P 1 0 1))
    (hx : 0 ≤ z.x) (hs : 0 ≤ z.s) (hτ : 0 ≤ z.tau) (hκ : 0 ≤ z.kappa)
    (hzθ : z.theta = 0)
    (hA : P.A *ᵥ z.x - z.tau • P.b = 0)
    (hS : -(P.Aᵀ *ᵥ z.y) + z.tau • P.c = z.s)
    (hK : P.b ⬝ᵥ z.y - P.c ⬝ᵥ z.x = z.kappa) :
    let D := (1 : n → ℝ) ⬝ᵥ z.x + (1 : n → ℝ) ⬝ᵥ z.s + z.tau + z.kappa
    q.tau * z.kappa ≤ q.theta * D ∧ z.tau * q.kappa ≤ q.theta * D := by
  let o := homogeneousSelfDualOffsets P 1 0 1
  let r := -(o.b ⬝ᵥ z.y) + o.c ⬝ᵥ z.x - o.z * z.tau
  let D := (1 : n → ℝ) ⬝ᵥ z.x + (1 : n → ℝ) ⬝ᵥ z.s + z.tau + z.kappa
  have hz : homogeneousSelfDualAffine P o z r := by
    unfold homogeneousSelfDualAffine
    rw [hzθ, zero_smul, zero_smul, mul_zero, add_zero, sub_zero, add_zero]
    exact ⟨hA, hS, hK, rfl⟩
  have h := homogeneousSelfDualAffine_pairing (homogeneousSelfDualStart_affine P 1 0 1) hz
  change (1 : n → ℝ) ⬝ᵥ z.s + z.x ⬝ᵥ (1 : n → ℝ) +
    (1 : ℝ) * z.kappa + z.tau * 1 + (1 : ℝ) * r + z.theta * -o.gap = 0 at h
  rw [hzθ, zero_mul, add_zero, one_mul, mul_one, one_mul, dotProduct_comm z.x] at h
  have hr : r = -D := by
    unfold D
    linarith only [h]
  have hh := homogeneousSelfDualAffine_pairing hq.1 hz
  rw [hr, hzθ, zero_mul, add_zero] at hh
  have hqX : 0 ≤ q.x := fun i ↦ (hq.2.1 i).le
  have hqS : 0 ≤ q.s := fun i ↦ (hq.2.2.2.1 i).le
  have hxs := dotProduct_nonneg_of_nonneg hqX hs
  have hzx := dotProduct_nonneg_of_nonneg hx hqS
  exact ⟨by linarith only [hh, hxs, hzx, mul_nonneg hτ hq.2.2.2.2.le],
    by linarith only [hh, hxs, hzx, mul_nonneg hq.2.2.1.le hκ]⟩

private theorem hsd_unitStart_coordinate_bound {P : LinearProgram m n}
    {q : HomogeneousSelfDualPoint m n} {δ : ℝ} (hδ : 0 ≤ δ)
    (h : q ∈ homogeneousCentralNeighborhood P (homogeneousSelfDualOffsets P 1 0 1) δ)
    {D : ℝ} (hD : 0 < D) {a b : ℝ} (ha : 0 ≤ a)
    (hab : a * b = q.tau * q.kappa) (hbD : b ≤ q.theta * D) :
    (1 - δ) / D ≤ a := by
  obtain ⟨hθ, hlow, _⟩ := hsd_unitStart_product_bounds hδ h
  apply (div_le_iff₀ hD).mpr
  apply (mul_le_mul_iff_right₀ hθ).mp
  calc
    _ ≤ a * b := by simpa only [mul_comm q.theta] using (hab ▸ hlow)
    _ ≤ a * (q.theta * D) := mul_le_mul_of_nonneg_left hbD ha
    _ = _ := by ring

/-- **Theorem 5.12** of [ye1997interior]. Given an original feasible zero-gap
pair, the homogenizing coordinate has the stated uniform lower bound. -/
theorem theorem_5_12_tau {P : LinearProgram m n} {q : HomogeneousSelfDualPoint m n}
    {η : ℝ} (hη : 0 ≤ η)
    (h : q ∈ homogeneousCentralNeighborhood P (homogeneousSelfDualOffsets P 1 0 1) (2 * η))
    {x : n → ℝ} {ys : (m → ℝ) × (n → ℝ)}
    (hx : x ∈ P.primalFeasible) (hy : ys ∈ P.dualFeasible)
    (he : P.primalObjective x = P.dualObjective ys) :
    (1 - 2 * η) / ((1 : n → ℝ) ⬝ᵥ x + (1 : n → ℝ) ⬝ᵥ ys.2 + 1) ≤ q.tau := by
  let z : HomogeneousSelfDualPoint m n := ⟨ys.1, x, 1, 0, ys.2, 0⟩
  have hA : P.A *ᵥ z.x - z.tau • P.b = 0 := by
    change P.A *ᵥ x - (1 : ℝ) • P.b = 0
    rw [one_smul, hx.1, sub_self]
  have hS : -(P.Aᵀ *ᵥ z.y) + z.tau • P.c = z.s := by
    change -(P.Aᵀ *ᵥ ys.1) + (1 : ℝ) • P.c = ys.2
    rw [one_smul, ← hy.1]
    abel
  have hK : P.b ⬝ᵥ z.y - P.c ⬝ᵥ z.x = z.kappa := sub_eq_zero.mpr he.symm
  have hD : 0 < (1 : n → ℝ) ⬝ᵥ x + (1 : n → ℝ) ⬝ᵥ ys.2 + 1 :=
    add_pos_of_nonneg_of_pos (add_nonneg (dotProduct_nonneg_of_nonneg (by simp) hx.2)
      (dotProduct_nonneg_of_nonneg (by simp) hy.2)) one_pos
  have hub : q.kappa ≤ q.theta * ((1 : n → ℝ) ⬝ᵥ x + (1 : n → ℝ) ⬝ᵥ ys.2 + 1) := by
    simpa only [z, one_mul, add_zero] using
      (hsd_unitStart_compare h.1 hx.2 hy.2 zero_le_one le_rfl rfl hA hS hK).2
  exact hsd_unitStart_coordinate_bound (mul_nonneg (by norm_num) hη) h hD h.1.2.2.1.le rfl hub

/-- **Theorem 5.12** of [ye1997interior]. A normalized certificate gives the
uniform slack lower bound and the ratio bounds at each neighborhood iterate. -/
theorem theorem_5_12_kappa {P : LinearProgram m n} {q : HomogeneousSelfDualPoint m n}
    {η : ℝ} (hη : 0 ≤ η) (hη' : 2 * η < 1)
    (h : q ∈ homogeneousCentralNeighborhood P (homogeneousSelfDualOffsets P 1 0 1) (2 * η))
    (hθ₁ : q.theta ≤ 1) {x : n → ℝ} {ys : (m → ℝ) × (n → ℝ)}
    (hc : IsNormalizedHomogeneousSelfDualCertificate P x ys) :
    let D := (1 : n → ℝ) ⬝ᵥ x + (1 : n → ℝ) ⬝ᵥ ys.2 + 1
    (1 - 2 * η) / D ≤ q.kappa ∧
      (1 - 2 * η) / (2 * (Fintype.card n + 1)) ≤ (1 - 2 * η) / q.kappa ∧
      (1 - 2 * η) / q.kappa ≤ q.tau / q.theta ∧
      q.tau / q.theta ≤ (1 + 2 * η) / q.kappa ∧
      (1 + 2 * η) / q.kappa ≤ D * (1 + 2 * η) / (1 - 2 * η) := by
  let z : HomogeneousSelfDualPoint m n := ⟨ys.1, x, 0, 0, ys.2, 1⟩
  let D := (1 : n → ℝ) ⬝ᵥ x + (1 : n → ℝ) ⬝ᵥ ys.2 + 1
  let N : ℝ := Fintype.card n + 1
  obtain ⟨hAx, hAy, hx, hs, hgap⟩ := hc
  have hA : P.A *ᵥ z.x - z.tau • P.b = 0 := by simpa [z] using hAx
  have hS : -(P.Aᵀ *ᵥ z.y) + z.tau • P.c = z.s := by
    simp [z, eq_neg_of_add_eq_zero_right hAy]
  have hK : P.b ⬝ᵥ z.y - P.c ⬝ᵥ z.x = z.kappa := hgap
  have hD : 0 < D := add_pos_of_nonneg_of_pos (add_nonneg
    (dotProduct_nonneg_of_nonneg (by simp) hx) (dotProduct_nonneg_of_nonneg (by simp) hs)) one_pos
  have hub : q.tau ≤ q.theta * D := by
    simpa only [z, D, mul_one, add_zero] using
      (hsd_unitStart_compare h.1 hx hs le_rfl zero_le_one rfl hA hS hK).1
  have hκ : 0 < q.kappa := h.1.2.2.2.2
  have hκlow : (1 - 2 * η) / D ≤ q.kappa :=
    hsd_unitStart_coordinate_bound (mul_nonneg (by norm_num) hη) h hD hκ.le (mul_comm _ _) hub
  obtain ⟨hθ, hprod₁, hprod₂⟩ := hsd_unitStart_product_bounds (mul_nonneg (by norm_num) hη) h
  have hκhigh : q.kappa ≤ 2 * N := by
    have hn := homogeneousSelfDual_normalization (hsd_interior_feasible h.1)
    rw [homogeneousSelfDualOffsets_unitStart] at hn
    change (1 : n → ℝ) ⬝ᵥ q.x + (1 : n → ℝ) ⬝ᵥ q.s + q.tau + q.kappa - N * q.theta = N at hn
    have hX : 0 ≤ (1 : n → ℝ) ⬝ᵥ q.x :=
      dotProduct_nonneg_of_nonneg (by simp) (fun i ↦ (h.1.2.1 i).le)
    have hS : 0 ≤ (1 : n → ℝ) ⬝ᵥ q.s :=
      dotProduct_nonneg_of_nonneg (by simp) (fun i ↦ (h.1.2.2.2.1 i).le)
    have hN : 0 ≤ N := by dsimp [N]; positivity
    have ht := mul_le_mul_of_nonneg_left hθ₁ hN
    linarith only [hn, hX, hS, h.1.2.2.1.le, ht]
  have hηpos : 0 < 1 - 2 * η := sub_pos.mpr hη'
  refine ⟨hκlow, div_le_div_of_nonneg_left hηpos.le hκ hκhigh, ?_, ?_, ?_⟩
  · exact (div_le_div_iff₀ hκ hθ).mpr (by linarith only [hprod₁])
  · exact (div_le_div_iff₀ hθ hκ).mpr (by linarith only [hprod₂])
  · have hpos : 0 ≤ 1 + 2 * η := by linarith only [hη]
    calc
      _ ≤ (1 + 2 * η) / ((1 - 2 * η) / D) :=
        div_le_div_of_nonneg_left hpos (div_pos hηpos hD) hκlow
      _ = _ := by rw [div_div_eq_mul_div, mul_comm]


/-- If the original LP has no optimum, an infeasibility certificate can be
normalized to the unit margin used in the estimate of Theorem 5.12. -/
theorem exists_normalizedHomogeneousSelfDualCertificate {P : LinearProgram m n}
    (hopt : ¬P.primalOptimal.Nonempty) :
    ∃ x ys, IsNormalizedHomogeneousSelfDualCertificate P x ys := by
  classical
  by_cases hp : P.primalFeasible.Nonempty
  · have hd : ¬P.dualFeasible.Nonempty := by
      intro hd
      obtain ⟨x, hx, _⟩ := P.lp_duality_theorem_1_13 hp hd
      exact hopt ⟨x, hx⟩
    have hn : ¬ ∃ y, P.Aᵀ *ᵥ y ≤ P.c := by
      rintro ⟨y, hy⟩
      refine hd ⟨(y, P.c - P.Aᵀ *ᵥ y), ?_, sub_nonneg.mpr hy⟩
      change P.Aᵀ *ᵥ y + (P.c - P.Aᵀ *ᵥ y) = P.c
      abel
    have h := mt (farkas_inequality_theorem_1_10 P.A P.c).mpr hn
    push Not at h
    obtain ⟨x, hA, hx, hc⟩ := h
    let α := (-(P.c ⬝ᵥ x))⁻¹
    have hα : 0 < α := inv_pos.mpr (neg_pos.mpr hc)
    refine ⟨α • x, (0, 0), ?_, ?_, smul_nonneg hα.le hx, le_rfl, ?_⟩
    · rw [mulVec_smul, hA, smul_zero]
    · change P.Aᵀ *ᵥ 0 + 0 = 0
      rw [mulVec_zero, add_zero]
    · change P.b ⬝ᵥ 0 - P.c ⬝ᵥ (α • x) = 1
      rw [dotProduct_zero, zero_sub, dotProduct_smul, smul_eq_mul, ← mul_neg]
      exact inv_mul_cancel₀ (neg_pos.mpr hc).ne'
  · have hn : ¬ ∃ x, P.A *ᵥ x = P.b ∧ 0 ≤ x := fun ⟨x, hx⟩ ↦ hp ⟨x, hx⟩
    have h := mt (farkas_nonnegative_theorem_1_9 P.A P.b).mpr hn
    push Not at h
    obtain ⟨y, hA, hb⟩ := h
    let α := (P.b ⬝ᵥ y)⁻¹
    have hα : 0 < α := inv_pos.mpr hb
    refine ⟨0, (α • y, α • -(P.Aᵀ *ᵥ y)), mulVec_zero _, ?_, le_rfl,
      smul_nonneg hα.le (neg_nonneg.mpr hA), ?_⟩
    · change P.Aᵀ *ᵥ (α • y) + α • -(P.Aᵀ *ᵥ y) = 0
      rw [mulVec_smul, ← smul_add, add_neg_cancel, smul_zero]
    · change P.b ⬝ᵥ (α • y) - P.c ⬝ᵥ 0 = 1
      rw [dotProduct_zero, sub_zero, dotProduct_smul, smul_eq_mul]
      exact inv_mul_cancel₀ hb.ne'

/-- **Theorem 5.12** of [ye1997interior]. At any strictly feasible
neighborhood iterate with artificial coordinate at most one, feasible
zero-gap pairs give the lower bound on the homogenizing coordinate.
In the absence of an original optimum, every normalized Farkas certificate
gives the scalar-slack and homogenizing-to-artificial ratio bounds.

**Reading.** The source states the bounds for all iterates $k$ of the predictor–corrector
algorithm. Here they hold at every point of $\mathcal{N}(2\eta)$ with $2\eta < 1$ and
$\theta \le 1$; the iterates have $\theta^k \le \theta^0 = 1$, which the upper bound
$\kappa^k \le 2(n+1)$ of the proof uses. -/
theorem theorem_5_12 {P : LinearProgram m n} {q : HomogeneousSelfDualPoint m n}
    {η : ℝ} (hη : 0 ≤ η) (hη' : 2 * η < 1)
    (h : q ∈ homogeneousCentralNeighborhood P (homogeneousSelfDualOffsets P 1 0 1) (2 * η))
    (hθ₁ : q.theta ≤ 1) :
    (∀ x ∈ P.primalFeasible, ∀ ys ∈ P.dualFeasible, P.primalObjective x = P.dualObjective ys →
      (1 - 2 * η) / ((1 : n → ℝ) ⬝ᵥ x + (1 : n → ℝ) ⬝ᵥ ys.2 + 1) ≤ q.tau) ∧
    (¬P.primalOptimal.Nonempty →
      (∃ x ys, IsNormalizedHomogeneousSelfDualCertificate P x ys) ∧
      ∀ x ys, IsNormalizedHomogeneousSelfDualCertificate P x ys →
        let D := (1 : n → ℝ) ⬝ᵥ x + (1 : n → ℝ) ⬝ᵥ ys.2 + 1
        (1 - 2 * η) / D ≤ q.kappa ∧
          (1 - 2 * η) / (2 * (Fintype.card n + 1)) ≤ (1 - 2 * η) / q.kappa ∧
          (1 - 2 * η) / q.kappa ≤ q.tau / q.theta ∧
          q.tau / q.theta ≤ (1 + 2 * η) / q.kappa ∧
          (1 + 2 * η) / q.kappa ≤ D * (1 + 2 * η) / (1 - 2 * η)) := by
  exact ⟨fun _ hx _ hy he ↦ theorem_5_12_tau hη h hx hy he,
    fun hopt ↦ ⟨exists_normalizedHomogeneousSelfDualCertificate hopt,
      fun _ _ hc ↦ theorem_5_12_kappa hη hη' h hθ₁ hc⟩⟩

end Ye
