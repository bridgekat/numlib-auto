/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Optimization.LineSearch.SafeguardedLength
import NumlibSurface.Texts.FacchineiPang.Chapter11.Section08.Consistency

/-!
# The line-search smoothing algorithm and its inner stopping rule
-/

open Set Filter LineSearch Optimization InnerProductSpace
open scoped Topology

namespace FacchineiPang.Chapter11

variable {P E : Type*} [NormedAddCommGroup P] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

/-- Algorithm 11.8.6 of [facchinei2003finite] and its modified safeguard.
A zero additional safeguard is the original algorithm. -/
structure SmoothingSearchParameters where
  η : ℝ
  γ : ℝ
  p : ℝ
  ρ : ℝ
  ρ₁ : ℝ
  η_pos : 0 < η
  γ_range : γ ∈ Ioo (0 : ℝ) (1 / 2)
  p_gt : 2 < p
  ρ_pos : 0 < ρ
  ρ₁_nonneg : 0 ≤ ρ₁

/-- The alternative residual decrease test in Algorithm 11.8.6. -/
def smoothingHalves (G : E → E) (x y : E) : Prop := ‖G y‖ ≤ (1 / 2) * ‖G x‖

/-- An inner cycle exits when either its smoothed gradient is small
or the original residual meets the halving test. -/
def smoothingInnerExit (s : SmoothingSearchParameters) (G F : E → E)
    (ε : P) (x y : E) : Prop :=
  ‖gradient (squaredResidualMerit F) y‖ ≤ ‖ε‖ * s.η ∨ smoothingHalves G x y

/-- The Newton safeguard of (11.8.20) in [facchinei2003finite],
with its second test disabled when the additional coefficient is zero. -/
def smoothingNewtonGuard (s : SmoothingSearchParameters) (F : E → E) (y d : E) : Prop :=
  s.ρ * ‖d‖ ^ s.p ≤ -fderiv ℝ (squaredResidualMerit F) y d ∧
    s.ρ₁ * min ‖gradient (squaredResidualMerit F) y‖ (‖gradient (squaredResidualMerit F) y‖ ^ 2)
      ≤ ‖d‖

/-- One inner step tries a Newton solution and uses the negative gradient
if that solution fails the safeguard or no solution exists. Its index
is the first dyadic trial accepted by either test. -/
def smoothingInnerStep (s : SmoothingSearchParameters) (G F : E → E)
    (x y z d : E) (i : ℕ) : Prop :=
  ((∃ v, F y + fderiv ℝ F y v = 0 ∧
      ((smoothingNewtonGuard s F y v ∧ d = v) ∨
        (¬ smoothingNewtonGuard s F y v ∧ d = -gradient (squaredResidualMerit F) y))) ∨
    ((¬ ∃ v, F y + fderiv ℝ F y v = 0) ∧ d = -gradient (squaredResidualMerit F) y)) ∧
  IsLeast {j | DiniArmijo (squaredResidualMerit F) s.γ
      (-fderiv ℝ (squaredResidualMerit F) y d) y d (dyadicStep j) ∨
    smoothingHalves G x (y + dyadicStep j • d)} i ∧
  z = y + dyadicStep i • d

/-- The disjunctive dyadic search is well-defined for a smooth residual. -/
theorem exists_smoothingInnerStep (s : SmoothingSearchParameters)
    (G F : E → E) (x y : E) (hF : DifferentiableAt ℝ F y) :
    ∃ z d i, smoothingInnerStep s G F x y z d i := by
  classical
  let f := squaredResidualMerit F
  have hf : DifferentiableAt ℝ f y := hF.hasFDerivAt.squaredResidualMerit.differentiableAt
  have finish {d : E}
      (hd : d = -gradient f y ∨ smoothingNewtonGuard s F y d)
      (hchoice :
        (∃ v, F y + fderiv ℝ F y v = 0 ∧
          ((smoothingNewtonGuard s F y v ∧ d = v) ∨
            (¬ smoothingNewtonGuard s F y v ∧ d = -gradient f y))) ∨
          ((¬ ∃ v, F y + fderiv ℝ F y v = 0) ∧ d = -gradient f y)) :
      ∃ z i, smoothingInnerStep s G F x y z d i := by
    have hac : ∃ j, DiniArmijo f s.γ (-fderiv ℝ f y d) y d (dyadicStep j) := by
      by_cases hzero : d = 0
      · exact ⟨0, by simp [hzero, DiniArmijo]⟩
      have hs : 0 < -fderiv ℝ f y d := by
        rcases hd with hg | hs
        · have he : ‖d‖ ^ 2 = -fderiv ℝ f y d := by
            rw [hg, norm_neg, ← inner_gradient_left, inner_neg_right, neg_neg,
              real_inner_self_eq_norm_sq]
          exact he ▸ sq_pos_of_pos (norm_pos_iff.mpr hzero)
        · exact (mul_pos s.ρ_pos (Real.rpow_pos_of_pos (norm_pos_iff.mpr hzero) _)).trans_le hs.1
      have hg : s.γ < 1 := s.γ_range.2.trans (by norm_num)
      have hline := hf.hasFDerivAt.hasRightLineDerivAt d
      have hupper : upperDiniDerivative f y d ≤ ((-(-fderiv ℝ f y d) : ℝ) : EReal) := by
        rw [upperDiniDerivative_eq_of_hasRightLineDerivAt hline, neg_neg]
      obtain ⟨j, hj, _⟩ := existsUnique_diniArmijoIndex hg hs hupper
      exact ⟨j, hj.1⟩
    have hex : ∃ j, DiniArmijo f s.γ (-fderiv ℝ f y d) y d (dyadicStep j) ∨
        smoothingHalves G x (y + dyadicStep j • d) := ⟨hac.choose, Or.inl hac.choose_spec⟩
    exact ⟨_, Nat.find hex, hchoice, ⟨Nat.find_spec hex, fun _ hv => Nat.find_min' hex hv⟩, rfl⟩
  by_cases hnew : ∃ v, F y + fderiv ℝ F y v = 0
  · obtain ⟨v, hv⟩ := hnew
    by_cases hgood : smoothingNewtonGuard s F y v
    · obtain ⟨z, i, hi⟩ := finish (Or.inr hgood) (Or.inl ⟨v, hv, Or.inl ⟨hgood, rfl⟩⟩)
      exact ⟨z, v, i, hi⟩
    · obtain ⟨z, i, hi⟩ := finish (Or.inl rfl) (Or.inl ⟨v, hv, Or.inr ⟨hgood, rfl⟩⟩)
      exact ⟨z, _, i, hi⟩
  · obtain ⟨z, i, hi⟩ := finish (Or.inl rfl) (Or.inr ⟨hnew, rfl⟩)
    exact ⟨z, _, i, hi⟩

/-- The inner history starts at the outer iterate and stops at the
first noninitial point passing either exit test. -/
def smoothingCycle (s : SmoothingSearchParameters) (G F : E → E)
    (ε : P) (x z : E) : Prop :=
  ∃ (m : ℕ) (y d : ℕ → E) (i : ℕ → ℕ), 0 < m ∧ y 0 = x ∧ y m = z ∧
    (∀ j < m, G (y j) ≠ 0 ∧ smoothingInnerStep s G F x (y j) (y (j + 1)) (d j) (i j)) ∧
    (∀ j, 0 < j → j < m → ¬ smoothingInnerExit s G F ε x (y j)) ∧
    smoothingInnerExit s G F ε x z

/-- An infinite run of Algorithm 11.8.6 of [facchinei2003finite].
Exact zeros terminate before requiring a new positive parameter. -/
def algorithm_11_8_6 (s : SmoothingSearchParameters) (G : E → E) (S : P → E → E)
    (P₀ : Set P) (x : ℕ → E) (ε : ℕ → P) : Prop :=
  (∀ k, ε k ∈ P₀ ∧ ε k ≠ 0 ∧ G (x k) ≠ 0) ∧
  ∀ k, smoothingCycle s G (S (ε k)) (ε k) (x k) (x (k + 1)) ∧
    ‖ε (k + 1)‖ ≤ min ((1 / 2) * ‖ε k‖) (squaredResidualMerit G (x (k + 1)))

/-- Proposition 11.8.7 of [facchinei2003finite]. The modified length
safeguard prevents an infinite unfinished inner cycle. -/
theorem proposition_11_8_7 [FiniteDimensional ℝ E]
    (s : SmoothingSearchParameters) (hρ₁ : 0 < s.ρ₁) (G F : E → E)
    {ε : P} (hε : ε ≠ 0) (x : E) (hF : ContDiff ℝ 1 F)
    {y d : ℕ → E} {i : ℕ → ℕ}
    (h : ∀ j, smoothingInnerStep s G F x (y j) (y (j + 1)) (d j) (i j)) :
    ∃ j, smoothingInnerExit s G F ε x (y (j + 1)) := by
  by_contra! hfail
  let f := squaredResidualMerit F
  have hf : ContDiff ℝ 1 f := by
    unfold f squaredResidualMerit
    exact contDiff_const.mul (hF.norm_sq ℝ)
  let a := ‖ε‖ * s.η
  have ha : 0 < a := mul_pos (norm_pos_iff.mpr hε) s.η_pos
  have hg (k : ℕ) : a < ‖gradient f (y (k + 1))‖ :=
    not_le.mp (fun he => hfail k (Or.inl he))
  let b := min a (s.ρ₁ * min a (a ^ 2))
  have hb : 0 < b := lt_min ha (mul_pos hρ₁ (lt_min ha (sq_pos_of_pos ha)))
  have hcases (k : ℕ) : d (k + 1) = -gradient f (y (k + 1)) ∨
      smoothingNewtonGuard s F (y (k + 1)) (d (k + 1)) := by
    rcases (h (k + 1)).1 with ⟨v, _, ⟨hv, he⟩ | ⟨_, he⟩⟩ | ⟨_, he⟩
    · exact Or.inr (he.symm ▸ hv)
    · exact Or.inl he
    · exact Or.inl he
  have hbd (k : ℕ) : b ≤ ‖d (k + 1)‖ := by
    rcases hcases k with he | hh
    · rw [he, norm_neg]
      exact (min_le_left _ _).trans (hg k).le
    · have hh' := hh.2
      change s.ρ₁ * min ‖gradient f (y (k + 1))‖ (‖gradient f (y (k + 1))‖ ^ 2) ≤ _ at hh'
      exact (min_le_right _ _).trans ((mul_le_mul_of_nonneg_left
        (min_le_min (hg k).le (pow_le_pow_left₀ ha.le (hg k).le 2)) hρ₁.le).trans hh')
  have hrun : SafeguardedArmijoRun f s.ρ s.p s.γ
      (fun k => y (k + 1)) (fun k => d (k + 1)) (fun k => i (k + 1)) := by
    refine ⟨fun k => norm_ne_zero_iff.mp (ha.trans (hg k)).ne',
      fun k => (hcases k).imp_right (fun hh => ⟨norm_ne_zero_iff.mp (hb.trans_le (hbd k)).ne',
        hh.1⟩), ?_, fun k => (h (k + 1)).2.2⟩
    intro k
    have htest := (h (k + 1)).2.1
    have hh := htest.1
    change DiniArmijo f s.γ (-fderiv ℝ f (y (k + 1)) (d (k + 1)))
        (y (k + 1)) (d (k + 1)) (dyadicStep (i (k + 1))) ∨
      smoothingHalves G x (y (k + 1) + dyadicStep (i (k + 1)) • d (k + 1)) at hh
    have hhalf : ¬ smoothingHalves G x (y (k + 1) + dyadicStep (i (k + 1)) • d (k + 1)) :=
      fun he => hfail (k + 1) (Or.inr ((h (k + 1)).2.2.symm ▸ he))
    exact ⟨hh.resolve_right hhalf, fun _ ht => htest.2 (Or.inl ht)⟩
  have hbelow : BddBelow (range (f ∘ fun k => y (k + 1))) :=
    ⟨0, fun _ ⟨k, hk⟩ => hk ▸ mul_nonneg (by norm_num) (sq_nonneg _)⟩
  exact hrun.not_uniform_direction_lowerBound hf s.ρ_pos (one_lt_two.trans s.p_gt)
    ⟨s.γ_range.1, s.γ_range.2.trans (by norm_num)⟩ hbelow hb hbd

end FacchineiPang.Chapter11
