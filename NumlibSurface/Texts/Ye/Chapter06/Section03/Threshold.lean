/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter05.Section03.StrictComplementarity

/-!
# Ye, Section 6.3.1: Identifying the homogeneous complementary partition

This module proves Lemma 6.18 of [ye1997interior]. Write $u = (x, \tau)$ and $v = (s, \kappa)$ for
the augmented primal and slack vectors of (HSDP), let $\sigma_h^*$ be the support of $u^*$ for a
strictly self-complementary solution, and let $\xi_h^*$ be the smallest positive coordinate of $u^*
+ v^*$. With $\zeta = (1-\eta)\xi_h^*/(n+1)$, if
$$\theta^k \le \frac{1-\eta}{(n+1)^2}(\xi_h^*)^2,$$
then $v_j^k < \zeta \le u_j^k$ for $j \in \sigma_h^*$ and $u_j^k < \zeta \le v_j^k$ otherwise.

## Main definitions

* `Ye.homogeneousTerminationSize`: the minimal positive magnitude $\xi_h^*$.
* `Ye.homogeneousTerminationThreshold`: the threshold $\zeta$ of Lemma 6.18.

## Main results

* Lemma 6.18, `Ye.lemma_6_18`: the threshold recovers the augmented partition.

## Deviations from the source

* **Lemma 6.18** (generalization). The source requires the strict inequality in (6.16); equality is
  allowed. See `Ye.lemma_6_18`.
-/

open Matrix Set
open scoped Matrix BigOperators

namespace Ye

variable {m n : Type*} [Fintype m] [Fintype n]

/-- The augmented primal vector $u=(x,\tau)$ of §6.3.1. -/
def homogeneousTerminationPrimal (a : HomogeneousSelfDualPoint m n) : n ⊕ Unit → ℝ :=
  Sum.elim a.x (fun _ ↦ a.tau)

/-- A strictly self-complementary solution for the all-ones homogeneous start. -/
def IsHomogeneousTerminationSolution (P : LinearProgram m n)
    (z : HomogeneousSelfDualPoint m n) : Prop :=
  z ∈ homogeneousSelfDualLP P (homogeneousSelfDualOffsets P 1 0 1) ∧ z.theta = 0 ∧
    ∀ j, 0 < homogeneousTerminationPrimal z j + homogeneousSelfDualSkewSlack z j

/-- The minimum positive complementary magnitude $\xi_h^*$ in §6.3.1. -/
noncomputable def homogeneousTerminationSize (z : HomogeneousSelfDualPoint m n) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty
    (fun j ↦ homogeneousTerminationPrimal z j + homogeneousSelfDualSkewSlack z j)

/-- **Lemma 6.18** of [ye1997interior], the threshold. For $0 \le \eta < 1$ and a strictly
self-complementary solution with minimal positive magnitude $\xi_h^*$, the threshold separating the
two augmented supports is $\zeta = (1-\eta)\xi_h^*/(n+1)$. -/
noncomputable def homogeneousTerminationThreshold (η : ℝ)
    (z : HomogeneousSelfDualPoint m n) : ℝ :=
  (1 - η) * homogeneousTerminationSize z / ((Fintype.card n : ℝ) + 1)

/-- The augmented coordinates compared by the homogeneous termination test. -/
def homogeneousTerminationPartition (a : HomogeneousSelfDualPoint m n) : Set (n ⊕ Unit) :=
  {j | homogeneousSelfDualSkewSlack a j < homogeneousTerminationPrimal a j}

/-- A strictly feasible homogeneous point is feasible. -/
theorem homogeneousTermination_feasible_of_interior {P : LinearProgram m n}
    {a : HomogeneousSelfDualPoint m n}
    (ha : a ∈ homogeneousSelfDualInterior P (homogeneousSelfDualOffsets P 1 0 1)) :
    a ∈ homogeneousSelfDualLP P (homogeneousSelfDualOffsets P 1 0 1) :=
  ⟨ha.1, (fun i ↦ (ha.2.1 i).le), ha.2.2.1.le,
    (fun i ↦ (ha.2.2.2.1 i).le), ha.2.2.2.2.le⟩

private theorem augmented_nonneg {P : LinearProgram m n} {z : HomogeneousSelfDualPoint m n}
    (hz : z ∈ homogeneousSelfDualLP P (homogeneousSelfDualOffsets P 1 0 1)) :
    0 ≤ homogeneousTerminationPrimal z ∧ 0 ≤ homogeneousSelfDualSkewSlack z := by
  refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
  · cases j with
    | inl i => exact hz.2.1 i
    | inr i => exact hz.2.2.1
  · cases j with
    | inl i => exact hz.2.2.2.1 i
    | inr i => exact hz.2.2.2.2

private theorem augmented_strict {P : LinearProgram m n} {a : HomogeneousSelfDualPoint m n}
    (ha : a ∈ homogeneousSelfDualInterior P (homogeneousSelfDualOffsets P 1 0 1)) (j : n ⊕ Unit) :
    0 < homogeneousTerminationPrimal a j ∧ 0 < homogeneousSelfDualSkewSlack a j := by
  cases j with
  | inl i => exact ⟨ha.2.1 i, ha.2.2.2.1 i⟩
  | inr _ => exact ⟨ha.2.2.1, ha.2.2.2.2⟩

omit [Fintype m] in
private theorem augmented_pairing (a z : HomogeneousSelfDualPoint m n) :
    homogeneousTerminationPrimal a ⬝ᵥ homogeneousSelfDualSkewSlack z =
      a.x ⬝ᵥ z.s + a.tau * z.kappa := by
  simp only [homogeneousTerminationPrimal, homogeneousSelfDualSkewSlack, dotProduct,
    Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Fintype.sum_unique]

/-- The sum of the augmented optimal coordinates is $n+1$, and every
coordinate pair is complementary. -/
theorem IsHomogeneousTerminationSolution.augmented_properties {P : LinearProgram m n}
    {z : HomogeneousSelfDualPoint m n} (hz : IsHomogeneousTerminationSolution P z) :
    (∑ j, (homogeneousTerminationPrimal z j + homogeneousSelfDualSkewSlack z j)) =
      (Fintype.card n : ℝ) + 1 ∧
    ∀ j, homogeneousTerminationPrimal z j * homogeneousSelfDualSkewSlack z j = 0 := by
  have hnormal := homogeneousSelfDual_normalization hz.1
  rw [homogeneousSelfDualOffsets_unitStart, hz.2.1, mul_zero, sub_zero] at hnormal
  have hgap := homogeneousSelfDual_gap hz.1.1
  rw [homogeneousSelfDualObjective, hz.2.1, mul_zero, ← augmented_pairing] at hgap
  obtain ⟨hu, hv⟩ := augmented_nonneg hz.1
  refine ⟨?_, fun j ↦ (Finset.sum_eq_zero_iff_of_nonneg
    (fun k _ ↦ mul_nonneg (hu k) (hv k))).mp hgap j (Finset.mem_univ j)⟩
  · simp only [homogeneousTerminationPrimal, homogeneousSelfDualSkewSlack,
      Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Fintype.sum_unique,
      Finset.sum_add_distrib]
    simp only [dotProduct, Pi.one_apply, one_mul] at hnormal
    exact (by linarith only [hnormal])

/-- The source’s normalized minimum lies in $(0,1]$ and bounds each
positive component on the optimal complementary partition. -/
theorem IsHomogeneousTerminationSolution.size_bounds {P : LinearProgram m n}
    {z : HomogeneousSelfDualPoint m n} (hz : IsHomogeneousTerminationSolution P z) :
    0 < homogeneousTerminationSize z ∧ homogeneousTerminationSize z ≤ 1 ∧
    ∀ j, homogeneousTerminationSize z ≤
      homogeneousTerminationPrimal z j + homogeneousSelfDualSkewSlack z j := by
  classical
  let ξ := homogeneousTerminationSize z
  have hl (j : n ⊕ Unit) :
      ξ ≤ homogeneousTerminationPrimal z j + homogeneousSelfDualSkewSlack z j :=
    Finset.inf'_le _ (Finset.mem_univ j)
  have hpos : 0 < ξ := (Finset.lt_inf'_iff _).mpr fun j _ ↦ hz.2.2 j
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (n ⊕ Unit)))
    (fun j _ ↦ hl j)
  rw [hz.augmented_properties.1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Fintype.card_sum, Fintype.card_unit, Nat.cast_add, Nat.cast_one] at hsum
  have hN : 0 < (Fintype.card n : ℝ) + 1 := by positivity
  have hξ : ξ ≤ 1 := by
    apply le_of_mul_le_mul_left _ hN
    simpa only [mul_one] using hsum
  exact ⟨hpos, hξ, hl⟩

/-- The all-ones homogeneous central neighborhood bounds every augmented
coordinate product with artificial coordinate $\theta$ as its mean. -/
theorem homogeneousTermination_augmented_product_bounds {P : LinearProgram m n}
    {a : HomogeneousSelfDualPoint m n} {η : ℝ} (hη : 0 ≤ η)
    (ha : a ∈ homogeneousCentralNeighborhood P (homogeneousSelfDualOffsets P 1 0 1) η) :
    0 < a.theta ∧ ∀ j,
      (1 - η) * a.theta ≤ homogeneousTerminationPrimal a j * homogeneousSelfDualSkewSlack a j ∧
      homogeneousTerminationPrimal a j * homogeneousSelfDualSkewSlack a j ≤ (1 + η) * a.theta := by
  have hm := homogeneousSelfDualMean_eq_theta_of_unitStart
    (homogeneousTermination_feasible_of_interior ha.1)
  have hθ : 0 < a.theta := by
    rw [← hm]
    unfold homogeneousSelfDualMean
    apply div_pos _ (by positivity)
    exact add_pos_of_nonneg_of_pos (dotProduct_nonneg_of_nonneg
      (fun i ↦ (ha.1.2.1 i).le) (fun i ↦ (ha.1.2.2.2.1 i).le))
      (mul_pos ha.1.2.2.1 ha.1.2.2.2.2)
  refine ⟨hθ, fun j ↦ ?_⟩
  have hsq : (homogeneousTerminationPrimal a j * homogeneousSelfDualSkewSlack a j - a.theta) ^ 2 ≤
      (η * a.theta) ^ 2 := by
    have h := ha.2
    rw [hm] at h
    refine le_trans ?_ h
    cases j with
    | inl i =>
      exact (Finset.single_le_sum (f := fun k ↦ (a.x k * a.s k - a.theta) ^ 2)
        (fun k _ ↦ sq_nonneg _) (Finset.mem_univ i)).trans
        (le_add_of_nonneg_right (sq_nonneg _))
    | inr _ => exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  obtain ⟨hlo, hhi⟩ := abs_le_of_sq_le_sq' hsq (mul_nonneg hη hθ.le)
  exact ⟨by linarith only [hlo], by linarith only [hhi]⟩

variable [Nonempty n]

/-- The two mixed pairings sum to $(n+1)\theta$. Every individual term is
strictly smaller because at least one other augmented coordinate contributes
a positive term. This strengthens the weak estimates used in Lemma 6.18. -/
theorem homogeneousTermination_cross_strict {P : LinearProgram m n}
    {a z : HomogeneousSelfDualPoint m n}
    (ha : a ∈ homogeneousSelfDualInterior P (homogeneousSelfDualOffsets P 1 0 1))
    (hz : IsHomogeneousTerminationSolution P z) (j : n ⊕ Unit) :
    homogeneousTerminationPrimal z j * homogeneousSelfDualSkewSlack a j +
        homogeneousTerminationPrimal a j * homogeneousSelfDualSkewSlack z j <
      ((Fintype.card n : ℝ) + 1) * a.theta := by
  classical
  let u : HomogeneousSelfDualPoint m n → n ⊕ Unit → ℝ := homogeneousTerminationPrimal
  let v : HomogeneousSelfDualPoint m n → n ⊕ Unit → ℝ := homogeneousSelfDualSkewSlack
  let f : n ⊕ Unit → ℝ := fun i ↦ u z i * v a i + u a i * v z i
  have he : (∑ i, f i) = ((Fintype.card n : ℝ) + 1) * a.theta := by
    have hh := homogeneousSelfDualAffine_pairing ha.1 hz.1.1
    rw [hz.2.1, zero_mul, add_zero, homogeneousSelfDualOffsets_unitStart] at hh
    have hx := augmented_pairing a z
    have hy := augmented_pairing z a
    unfold f
    rw [Finset.sum_add_distrib]
    change u z ⬝ᵥ v a + u a ⬝ᵥ v z = _
    change u a ⬝ᵥ v z = _ at hx
    change u z ⬝ᵥ v a = _ at hy
    linarith only [hx, hy, hh]
  have hpos (i : n ⊕ Unit) : 0 < f i := by
    obtain ⟨ha₁, ha₂⟩ := augmented_strict ha i
    obtain ⟨hz₁, hz₂⟩ := augmented_nonneg hz.1
    change 0 < u z i * v a i + u a i * v z i
    by_cases h : 0 < u z i
    · exact add_pos_of_pos_of_nonneg (mul_pos h ha₂) (mul_nonneg ha₁.le (hz₂ i))
    · have h' : 0 < v z i := by
        have hsum : 0 < u z i + v z i := hz.2.2 i
        linarith only [hsum, le_of_not_gt h]
      exact add_pos_of_nonneg_of_pos (mul_nonneg (hz₁ i) ha₂.le) (mul_pos ha₁ h')
  obtain ⟨i, hi⟩ : ∃ i : n ⊕ Unit, i ≠ j := by
    cases j with
    | inl i => exact ⟨.inr (), by simp⟩
    | inr i => exact ⟨.inl (Classical.arbitrary n), by simp⟩
  have hsum : 0 < ∑ i ∈ Finset.univ.erase j, f i :=
    Finset.sum_pos (fun i _ ↦ hpos i) ⟨i, Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩⟩
  change f j < _
  rw [← he, ← Finset.add_sum_erase Finset.univ f (Finset.mem_univ j)]
  exact lt_add_of_pos_right _ hsum

/-- The strict optimal support gives opposite-coordinate upper bounds and
retained-coordinate lower bounds at a homogeneous neighborhood iterate. -/
theorem homogeneousTermination_coordinate_bounds {P : LinearProgram m n}
    {a z : HomogeneousSelfDualPoint m n} {η : ℝ} (hη : 0 ≤ η) (hη₁ : η < 1)
    (ha : a ∈ homogeneousCentralNeighborhood P (homogeneousSelfDualOffsets P 1 0 1) η)
    (hz : IsHomogeneousTerminationSolution P z) (j : n ⊕ Unit) :
    let u := homogeneousTerminationPrimal
    let v := homogeneousSelfDualSkewSlack
    let ξ := homogeneousTerminationSize z
    let N := (Fintype.card n : ℝ) + 1
    let ζ := homogeneousTerminationThreshold η z
    (0 < u z j → v a j < N * a.theta / ξ ∧ ζ < u a j) ∧
    (0 < v z j → u a j < N * a.theta / ξ ∧ ζ < v a j) := by
  intro u v ξ N ζ
  obtain ⟨hξ, _, hsize⟩ := hz.size_bounds
  obtain ⟨hθ, hc⟩ := homogeneousTermination_augmented_product_bounds hη ha
  obtain ⟨haU, haV⟩ := augmented_strict ha.1 j
  have hprod := hz.augmented_properties.2 j
  have hcross := homogeneousTermination_cross_strict ha.1 hz j
  have hζ : 0 < ζ := div_pos (mul_pos (sub_pos.mpr hη₁) hξ) (by positivity)
  have key {p r : ℝ} (hp : 0 < p) (hr : 0 < r)
      (hpr : (1 - η) * a.theta ≤ p * r) (hsmall : ξ * r < N * a.theta) :
      r < N * a.theta / ξ ∧ ζ < p := by
    have ht : r < N * a.theta / ξ :=
      (lt_div_iff₀ hξ).mpr (by simpa only [mul_comm r] using hsmall)
    refine ⟨ht, lt_of_not_ge fun hn ↦ ?_⟩
    have he : ζ * (N * a.theta / ξ) = (1 - η) * a.theta := by
      change ((1 - η) * ξ / N) * (N * a.theta / ξ) = _
      have hN : 0 < N := by positivity
      have hξ₀ : ξ ≠ 0 := hξ.ne'
      field_simp [hξ₀, hN.ne']
    exact (lt_irrefl _) ((hpr.trans (mul_le_mul_of_nonneg_right hn hr.le)).trans_lt
      ((mul_lt_mul_of_pos_left ht hζ).trans_eq he))
  constructor
  · intro hj
    have hzero : v z j = 0 := (mul_eq_zero.mp hprod).resolve_left hj.ne'
    have hsz := hsize j
    change ξ ≤ u z j + v z j at hsz
    rw [hzero, add_zero] at hsz
    change u z j * v a j + u a j * v z j < N * a.theta at hcross
    rw [hzero, mul_zero, add_zero] at hcross
    exact key haU haV (hc j).1 ((mul_le_mul_of_nonneg_right hsz haV.le).trans_lt hcross)
  · intro hj
    have hzero : u z j = 0 := (mul_eq_zero.mp hprod).resolve_right hj.ne'
    have hsz := hsize j
    change ξ ≤ u z j + v z j at hsz
    rw [hzero, zero_add] at hsz
    change u z j * v a j + u a j * v z j < N * a.theta at hcross
    rw [hzero, zero_mul, zero_add, mul_comm (u a j)] at hcross
    have hc' : (1 - η) * a.theta ≤ u a j * v a j := (hc j).1
    exact key haV haU (by rw [mul_comm (v a j)]; exact hc')
      ((mul_le_mul_of_nonneg_right hsz haU.le).trans_lt hcross)

/-- **Lemma 6.18** of [ye1997interior]. Let $0 \le \eta < 1$, let $a$ be an iterate in the central
neighborhood of (HSDP) with parameter $\eta$ and the all-ones start, and let $z$ be a strictly
self-complementary solution with minimal positive magnitude $\xi_h^*$. If
$$\theta \le \frac{1-\eta}{(n+1)^2}(\xi_h^*)^2,$$
then with $\zeta = (1-\eta)\xi_h^*/(n+1)$ we have $v_j < \zeta \le u_j$ whenever $u^*_j > 0$ and
$u_j < \zeta \le v_j$ otherwise. In particular the partition computed from $a$ is the support of
$u^*$.

**Generalization.** The source requires $\theta^k < (1-\eta)(\xi_h^*)^2/(n+1)^2$. Strict positivity
of the iterate and the presence of the homogenizing coordinate allow equality. -/
theorem lemma_6_18 {P : LinearProgram m n} {a z : HomogeneousSelfDualPoint m n}
    {η : ℝ} (hη : 0 ≤ η) (hη₁ : η < 1)
    (ha : a ∈ homogeneousCentralNeighborhood P (homogeneousSelfDualOffsets P 1 0 1) η)
    (hz : IsHomogeneousTerminationSolution P z)
    (hθ : a.theta ≤ (1 - η) * homogeneousTerminationSize z ^ 2 /
      ((Fintype.card n : ℝ) + 1) ^ 2) :
    let u := homogeneousTerminationPrimal
    let v := homogeneousSelfDualSkewSlack
    let ζ := homogeneousTerminationThreshold η z
    (∀ j, 0 < u z j → v a j < ζ ∧ ζ ≤ u a j) ∧
    (∀ j, ¬0 < u z j → u a j < ζ ∧ ζ ≤ v a j) ∧
    homogeneousTerminationPartition a = {j | 0 < u z j} := by
  intro u v ζ
  let N := (Fintype.card n : ℝ) + 1
  let ξ := homogeneousTerminationSize z
  have hξ := hz.size_bounds.1
  have hN : 0 < N := by positivity
  have htol : N * a.theta / ξ ≤ ζ := by
    apply (div_le_iff₀ hξ).mpr
    have hg := (le_div_iff₀ (sq_pos_of_pos hN)).mp hθ
    change N * a.theta ≤ ((1 - η) * ξ / N) * ξ
    rw [div_mul_eq_mul_div, le_div_iff₀ hN]
    nlinarith only [hg]
  have hp (j : n ⊕ Unit) (hj : 0 < u z j) : v a j < ζ ∧ ζ ≤ u a j := by
    obtain ⟨hx, hy⟩ := (homogeneousTermination_coordinate_bounds hη hη₁ ha hz j).1 hj
    exact ⟨hx.trans_le htol, hy.le⟩
  have hs (j : n ⊕ Unit) (hj : ¬0 < u z j) : u a j < ζ ∧ ζ ≤ v a j := by
    have hj' : 0 < v z j := by
      have he : 0 < u z j + v z j := hz.2.2 j
      linarith only [he, le_of_not_gt hj]
    obtain ⟨hx, hy⟩ := (homogeneousTermination_coordinate_bounds hη hη₁ ha hz j).2 hj'
    exact ⟨hx.trans_le htol, hy.le⟩
  refine ⟨hp, hs, Set.ext fun j ↦ ?_⟩
  change v a j < u a j ↔ 0 < u z j
  exact ⟨fun hj ↦ by
    by_contra hj'
    exact hj.not_ge ((hs j hj').1.le.trans (hs j hj').2),
    fun hj ↦ (hp j hj).1.trans_le (hp j hj).2⟩

end Ye
