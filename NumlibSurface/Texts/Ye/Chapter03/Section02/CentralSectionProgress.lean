/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter03.Section01.RelativeErrors
import NumlibSurface.Texts.Ye.Chapter03.Section02.CentralSection

/-!
# Ye, Section 3.2.3: Progress of approximate central sections

An unfinished cut that moves its right-hand side by the full permitted
fraction decreases the maximum analytic potential by at least
$(1-\beta)(1-\eta)$. A cut reaching its target preserves the potential
upper bound and each coordinate can reach its target only once.
This is §3.2.3 of [ye1997interior].

## Main results

* `Ye.lemma_3_6` establishes both potential bounds at every strictly feasible
  point of the translated section.
* `Ye.algorithm_3_2_targetCuts_card_le` bounds the number of target-level cuts
  in any finite prefix of Algorithm 3.2 by the number of inequalities.

## Deviations from the source

* **Lemma 3.6** (reading). The constant is $\delta = (1-\beta)(1-\eta)$, from the slack-ratio bound
  of Theorem 3.2(iv). See `Ye.lemma_3_6`.
-/

open Matrix Set
open scoped BigOperators Matrix

namespace Ye

variable {m n : Type*} [Fintype m] [Fintype n]

/-- The logarithmic tangent inequality bounds the potential at any strictly
feasible point of a translated polytope by the old center potential and the
pairing of the right-hand-side change with the reciprocal center slack. -/
theorem dualAnalyticPotential_sub_le_rhs_change {A : Matrix m n ℝ}
    {c c' : n → ℝ} {ya z : m → ℝ} (hya : IsDualAnalyticCenter A c ya)
    (hz : z ∈ strictAnalyticPolytope A c') :
    let sa := polytopeSlack A c ya
    let xa : n → ℝ := fun i => (sa i)⁻¹
    dualAnalyticPotential (polytopeSlack A c' z) - dualAnalyticPotential sa ≤
      xa ⬝ᵥ (c' - c) := by
  let sa := polytopeSlack A c ya
  let s := polytopeSlack A c' z
  let xa : n → ℝ := fun i => (sa i)⁻¹
  have hsa : ∀ i, 0 < sa i := hya.positive_slack
  have hxa : A *ᵥ xa = 0 := (isDualAnalyticCenter_iff_mulVec_inv_eq_zero hsa).mp hya
  have hdelta : s - sa = (c' - c) - Aᵀ *ᵥ (z - ya) := by
    rw [mulVec_sub]
    ext i
    simp only [s, sa, polytopeSlack, Pi.sub_apply]
    ring
  have hsum : (∑ i, (s i / sa i - 1)) = xa ⬝ᵥ (s - sa) := by
    rw [dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    change s i / sa i - 1 = (sa i)⁻¹ * (s i - sa i)
    field_simp [(hsa i).ne']
  have ht : xa ⬝ᵥ (s - sa) = xa ⬝ᵥ (c' - c) := by
    rw [hdelta, dotProduct_sub, dotProduct_transpose_mulVec, hxa, dotProduct_zero, sub_zero]
  have he := Real.sum_log_sub_sum_log_le_sum_div_sub_one hsa
    (mem_strictAnalyticPolytope.mp hz)
  change dualAnalyticPotential s - dualAnalyticPotential sa ≤ ∑ i, (s i / sa i - 1) at he
  exact he.trans_eq (hsum.trans ht)

variable [DecidableEq m] [DecidableEq n]

/-- A dual approximate center gives a lower bound on each ratio of its
slack to the analytic center slack. -/
theorem dualCenterProximity_slack_ratio_ge_one_sub (A : Matrix m n ℝ)
    (hA : LinearIndependent ℝ A) {c : n → ℝ} {y ya : m → ℝ}
    (hy : y ∈ strictAnalyticPolytope A c) (ha : IsDualAnalyticCenter A c ya)
    {η : ℝ} (hη : dualCenterProximity A (polytopeSlack A c y) ≤ η) (hη₁ : η < 1)
    (i : n) :
    1 - η ≤ polytopeSlack A c y i / polytopeSlack A c ya i := by
  let s := polytopeSlack A c y
  let sa := polytopeSlack A c ya
  let p := dualCenterProximity A s
  let q : n → ℝ := fun j => sa j / s j - 1
  have hp : p < 1 := hη.trans_lt hη₁
  have hs : ∀ j, 0 < s j := hy
  have hsa : ∀ j, 0 < sa j := ha.positive_slack
  have hx : dualCenterPrimalFit A s ∈ primalAnalyticCone A :=
    ⟨dualCenterPrimalFit_mulVec_eq_zero A hA hs, dualCenterPrimalFit_pos A hs hp⟩
  have hb := (dualAnalyticCenter_relative_errors hx hy ha hp).1
  change ‖(WithLp.toLp 2 q : EuclideanSpace ℝ n)‖ ≤ p / (1 - p) at hb
  have hfrac : p / (1 - p) ≤ η / (1 - η) := by
    apply (div_le_div_iff₀ (sub_pos.mpr hp) (sub_pos.mpr hη₁)).mpr
    change p ≤ η at hη
    nlinarith only [hη]
  have hcoord : q i ≤ η / (1 - η) :=
    (le_abs_self _).trans ((PiLp.norm_apply_le (WithLp.toLp 2 q) i).trans (hb.trans hfrac))
  have hden : 0 < 1 - η := sub_pos.mpr hη₁
  have hone : 1 + η / (1 - η) = 1 / (1 - η) := by
    field_simp [hden.ne']
    ring
  have hratio : sa i / s i ≤ 1 / (1 - η) := by
    change sa i / s i - 1 ≤ η / (1 - η) at hcoord
    linarith only [hcoord, hone]
  have hmul := (div_le_div_iff₀ (hs i) hden).mp hratio
  apply (le_div_iff₀ (hsa i)).mpr
  simpa only [one_mul, mul_comm] using hmul

/-- **Lemma 3.6** of [ye1997interior]. A central-section cut that has not
reached the target decreases the maximum analytic potential by at least
$(1-\beta)(1-\eta)$. A target-clipped cut preserves the upper bound by the old
maximum. The estimates hold for every strictly feasible point after the cut.

**Reading.** The source states a decrease by an unspecified constant $\delta > 0$ and refers
to the proof of Theorem 2.7. The statement gives $\delta = (1-\beta)(1-\eta)$, obtained from the
slack-ratio bound of Theorem 3.2(iv), and assumes that the rows of $A$ are linearly
independent. -/
theorem lemma_3_6 (A : Matrix m n ℝ) (hA : LinearIndependent ℝ A)
    {target current : n → ℝ} {y ya : m → ℝ} (hy : y ∈ strictAnalyticPolytope A current)
    (ha : IsDualAnalyticCenter A current ya) (hct : target ≤ current) {η β : ℝ}
    (hβ : β ∈ Set.Ioo 0 1) (hη : dualCenterProximity A (polytopeSlack A current y) ≤ η)
    (hη₁ : η < 1) {i : n} (hi : target i < current i)
    {z : m → ℝ} (hz : z ∈ strictAnalyticPolytope A
      (centralSectionRightHandSide A target current y β i)) :
    let c' := centralSectionRightHandSide A target current y β i
    let B := dualAnalyticPotential (polytopeSlack A current ya)
    let B' := dualAnalyticPotential (polytopeSlack A c' z)
    B' ≤ B ∧ (target i < c' i → B' ≤ B - (1 - β) * (1 - η)) := by
  let c' := centralSectionRightHandSide A target current y β i
  let s := polytopeSlack A current y
  let sa := polytopeSlack A current ya
  let xa : n → ℝ := fun j => (sa j)⁻¹
  let V := dualAnalyticPotential (polytopeSlack A c' z)
  let V₀ := dualAnalyticPotential sa
  have hsa : ∀ j, 0 < sa j := ha.positive_slack
  have hmono : c' ≤ current := (centralSectionRightHandSide_bounds A hy hct hβ.2 hi).2.1
  have ht := dualAnalyticPotential_sub_le_rhs_change ha hz
  change V - V₀ ≤ xa ⬝ᵥ (c' - current) at ht
  have hdot_le : xa ⬝ᵥ (c' - current) ≤ 0 := by
    apply Finset.sum_nonpos
    intro j _
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (hsa j).le)
      (sub_nonpos.mpr (hmono j))
  refine ⟨by linarith only [ht, hdot_le], ?_⟩
  intro halt
  have ht' : target i < β * s i + (Aᵀ *ᵥ y) i := by
    by_contra! hn
    change target i < centralSectionRightHandSide A target current y β i i at halt
    rw [centralSectionRightHandSide_apply_same, max_eq_left hn] at halt
    exact (lt_irrefl _ halt)
  have hcuti : c' i = current i - (1 - β) * s i := by
    change centralSectionRightHandSide A target current y β i i = _
    rw [centralSectionRightHandSide_apply_same, max_eq_right ht'.le]
    dsimp only [s, polytopeSlack, Pi.sub_apply]
    ring
  have hdot : xa ⬝ᵥ (c' - current) = -(1 - β) * (s i / sa i) := by
    rw [dotProduct, Finset.sum_eq_single i]
    · change (sa i)⁻¹ * (c' i - current i) = _
      rw [hcuti]
      ring
    · intro j _ hji
      change xa j * (c' j - current j) = 0
      rw [show c' j = current j from
        centralSectionRightHandSide_apply_ne A target current y β hji, sub_self, mul_zero]
    · simp
  have hr := dualCenterProximity_slack_ratio_ge_one_sub A hA hy ha hη hη₁ i
  have hb := mul_le_mul_of_nonneg_left hr (sub_nonneg.mpr hβ.2.le)
  change (1 - β) * (1 - η) ≤ (1 - β) * (s i / sa i) at hb
  rw [hdot] at ht
  linarith only [ht, hb]

/-- In any finite prefix of Algorithm 3.2 at most $n$ cuts reach their
target coordinate. A coordinate stays at its target after first reaching it. -/
theorem algorithm_3_2_targetCuts_card_le (A : Matrix m n ℝ) (hA : LinearIndependent ℝ A)
    {target : n → ℝ} {η β : ℝ} (hη : 0 < η) (hβ : β ∈ Set.Ioo 0 1)
    (hγ : η + (1 - β) * (1 + η) < 1) (q₀ : CentralSectionState A target η) (k : ℕ) :
    let q := algorithm_3_2 A hA hη hβ hγ q₀
    ((Finset.range k).filter (fun j =>
      ∃ i, target i < (q j).rhs i ∧ (q (j + 1)).rhs i = target i)).card ≤ Fintype.card n := by
  classical
  let q := algorithm_3_2 A hA hη hβ hγ q₀
  let T := (Finset.range k).filter (fun j =>
      ∃ i, target i < (q j).rhs i ∧ (q (j + 1)).rhs i = target i)
  let f : T → n := fun j => Classical.choose (Finset.mem_filter.mp j.property).2
  have hf (j : T) : target (f j) < (q j).rhs (f j) ∧ (q ((j : ℕ) + 1)).rhs (f j) = target (f j) :=
    Classical.choose_spec (Finset.mem_filter.mp j.property).2
  have hmono : Antitone (fun j => (q j).rhs) := algorithm_3_2_rhs_antitone A hA hη hβ hγ q₀
  have hneq (u v : T) (huv : (u : ℕ) < v) : f u ≠ f v := by
    intro he
    have hbound := hmono (Nat.succ_le_of_lt huv) (f v)
    change (q (v : ℕ)).rhs (f v) ≤ (q ((u : ℕ) + 1)).rhs (f v) at hbound
    rw [← he, (hf u).2] at hbound
    have hv := (hf v).1
    rw [← he] at hv
    exact hv.not_ge hbound
  have hinj : Function.Injective f := by
    intro u v h
    apply Subtype.ext
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hneq u v hlt h
    · exact hneq v u hgt h.symm
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f hinj

end Ye
