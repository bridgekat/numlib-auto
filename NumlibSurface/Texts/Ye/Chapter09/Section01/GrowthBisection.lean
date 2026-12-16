/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter09.Section01.GrowthOptimalFactors

/-!
# Ye, Section 9.1: Feasibility bisection for the von Neumann growth problem

Section 9.1 of [ye1997interior] also gives a bisection algorithm. Each
query tests the nonemptiness of one normalized level, and the lower
endpoint of the resulting bracket is feasible.
-/

open Matrix Set
open scoped Matrix

namespace Ye

variable {m n : Type*} [Fintype n]

/-- Feasibility of the growth model is preserved when the factor decreases. -/
theorem growthFactors_mem_of_le {A B : Matrix m n ℝ} (hA : ∀ i j, 0 ≤ A i j)
    {γ η : ℝ} (hγ : γ ≤ η) (hη : η ∈ growthFactors A B) : γ ∈ growthFactors A B := by
  obtain ⟨y, hne, hy, hs⟩ := hη
  refine ⟨y, hne, hy, fun i => ?_⟩
  have he : (B - γ • A) *ᵥ y = (B - η • A) *ᵥ y + (η - γ) • (A *ᵥ y) := by
    simp only [sub_mulVec, smul_mulVec, sub_smul]
    abel
  rw [he]
  have hAy : 0 ≤ (A *ᵥ y) i := Finset.sum_nonneg fun j _ => mul_nonneg (hA i j) (hy j)
  exact add_nonneg (hs i) (mul_nonneg (sub_nonneg.mpr hγ) hAy)

/-- The growth factors form the lower ray through the attained optimum. -/
theorem growthFactors_eq_Iic_of_isGreatest {A B : Matrix m n ℝ} (hA : ∀ i j, 0 ≤ A i j)
    {γstar : ℝ} (hstar : IsGreatest (growthFactors A B) γstar) :
    growthFactors A B = Iic γstar :=
  Set.ext fun _ => ⟨fun hγ => hstar.2 hγ, fun hγ => growthFactors_mem_of_le hA hγ hstar.1⟩

/-- One feasibility query at the midpoint of a growth-factor bracket. -/
noncomputable def growthBisectionStep (A B : Matrix m n ℝ) (p : ℝ × ℝ) : ℝ × ℝ := by
  classical
  let t := (p.1 + p.2) / 2
  exact if (growthLevelSet A B t).Nonempty then (t, p.2) else (p.1, t)

/-- The bracket after (k) feasibility queries, starting between zero
and a known upper bound. -/
noncomputable def growthBisectionBracket (A B : Matrix m n ℝ) (R : ℝ) :
    ℕ → ℝ × ℝ
  | 0 => (0, R)
  | k + 1 => growthBisectionStep A B (growthBisectionBracket A B R k)

/-- Every bracket contains the optimum and has width (R/2^k). The
lower endpoint is a feasible growth factor. -/
theorem growthBisectionBracket_spec {A B : Matrix m n ℝ}
    (hA : ∀ i j, 0 ≤ A i j) {γstar R : ℝ}
    (hstar : IsGreatest (growthFactors A B) γstar) (h₀ : 0 ≤ γstar) (hR : γstar ≤ R)
    (k : ℕ) :
    let p := growthBisectionBracket A B R k
    γstar ∈ Icc p.1 p.2 ∧ p.1 ∈ growthFactors A B ∧ p.2 - p.1 = R / 2 ^ k := by
  classical
  have hlevels := growthFactors_eq_Iic_of_isGreatest hA hstar
  induction k with
  | zero =>
      exact ⟨⟨h₀, hR⟩, hlevels.symm ▸ h₀, by simp [growthBisectionBracket]⟩
  | succ k ih =>
      let p := growthBisectionBracket A B R k
      let t := (p.1 + p.2) / 2
      obtain ⟨⟨hl, hr⟩, hf, hw⟩ := ih
      change let q := growthBisectionStep A B p
        γstar ∈ Icc q.1 q.2 ∧ q.1 ∈ growthFactors A B ∧ q.2 - q.1 = R / 2 ^ (k + 1)
      unfold growthBisectionStep
      change let q := if (growthLevelSet A B t).Nonempty then (t, p.2) else (p.1, t)
        γstar ∈ Icc q.1 q.2 ∧ q.1 ∈ growthFactors A B ∧ q.2 - q.1 = R / 2 ^ (k + 1)
      split_ifs with h
      · have ht := mem_growthFactors_iff_level_nonempty.mpr h
        refine ⟨⟨hstar.2 ht, hr⟩, ht, ?_⟩
        change p.2 - t = R / 2 ^ (k + 1)
        rw [pow_succ, ← div_div, ← hw]
        dsimp only [t]
        ring
      · have ht : γstar ≤ t := by
          by_contra! hn
          apply h
          exact mem_growthFactors_iff_level_nonempty.mp (hlevels.symm ▸ hn.le)
        refine ⟨⟨hl, ht⟩, hf, ?_⟩
        change t - p.1 = R / 2 ^ (k + 1)
        rw [pow_succ, ← div_div, ← hw]
        dsimp only [t]
        ring

/-- The feasibility bisection of §9.1 returns a factor within the prescribed
absolute error after the logarithmic number of level-feasibility queries. -/
theorem growthBisectionBracket_approx {A B : Matrix m n ℝ}
    (hA : ∀ i j, 0 ≤ A i j) {γstar R ε : ℝ}
    (hstar : IsGreatest (growthFactors A B) γstar) (h₀ : 0 ≤ γstar) (hR : γstar ≤ R)
    (hRpos : 0 < R) (hε : 0 < ε) :
    let k := ⌈Real.log (R / ε) / Real.log 2⌉₊
    let γ := (growthBisectionBracket A B R k).1
    (growthLevelSet A B γ).Nonempty ∧ γstar - ε ≤ γ ∧ γ ≤ γstar := by
  let k := ⌈Real.log (R / ε) / Real.log 2⌉₊
  have hlog₂ : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog : Real.log (R / ε) ≤ (k : ℝ) * Real.log 2 :=
    (div_le_iff₀ hlog₂).mp (Nat.le_ceil _)
  have hpow : R / ε ≤ (2 : ℝ) ^ k := by
    apply (Real.log_le_log_iff (div_pos hRpos hε) (by positivity)).mp
    rwa [Real.log_pow]
  have hwidth : R / (2 : ℝ) ^ k ≤ ε := by
    apply (div_le_iff₀ (by positivity : 0 < (2 : ℝ) ^ k)).2
    rw [mul_comm ε]
    exact (div_le_iff₀ hε).mp hpow
  obtain ⟨⟨hl, hh⟩, hfeas, hw⟩ := growthBisectionBracket_spec hA hstar h₀ hR k
  exact ⟨mem_growthFactors_iff_level_nonempty.mp hfeas, by linarith only [hw, hwidth, hh], hl⟩

end Ye
