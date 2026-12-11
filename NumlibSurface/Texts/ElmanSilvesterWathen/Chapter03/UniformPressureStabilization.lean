/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.Section05

/-!
# Elman, Silvester and Wathen, Chapter 3: Uniform pressure stabilization

The generalized inf-sup constant is the best lower bound of the velocity-test supremum plus the
square root of the pressure penalty. Projection tests and fluctuation bounds supply such a constant.
This material accompanies Chapter 3 of [elman2014finite].
-/

namespace ElmanSilvesterWathen.Chapter03

noncomputable section

variable {I : Type*} {V Q : I → Type*}
  [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)]
  [∀ i, NormedAddCommGroup (Q i)] [∀ i, NormedSpace ℝ (Q i)]

/-- **Equation (3.180)** of [elman2014finite]. With the velocity energy
norm, the dual norm of the divergence row gives the velocity supremum.
The penalty contributes the square root of its pressure energy. -/
def stokesStabilizedPressureFunctional {i : I}
    (b : Q i →L[ℝ] V i →L[ℝ] ℝ) (c : Q i →L[ℝ] Q i →L[ℝ] ℝ) (p : Q i) : ℝ :=
  ‖b p‖ + Real.sqrt (c p p)

/-- The functional in (3.180) equals the signed normalized velocity
supremum plus the pressure-jump term. -/
theorem stokesStabilizedPressureFunctional_eq_iSup {i : I}
    (b : Q i →L[ℝ] V i →L[ℝ] ℝ) (c : Q i →L[ℝ] Q i →L[ℝ] ℝ) (p : Q i) :
    stokesStabilizedPressureFunctional b c p =
      (⨆ v : {v : V i // v ≠ 0}, b p (v : V i) / ‖(v : V i)‖) + Real.sqrt (c p p) := by
  rw [ContinuousLinearMap.iSup_apply_div_eq_opNorm]
  rfl

/-- **Definition 3.27** of [elman2014finite]. Uniform stabilization
bounds the generalized pressure functional below by a positive constant
times the pressure norm at every discrete level. -/
def definition_3_27 (b : ∀ i, Q i →L[ℝ] V i →L[ℝ] ℝ)
    (c : ∀ i, Q i →L[ℝ] Q i →L[ℝ] ℝ) : Prop :=
  ∃ δ > 0, ∀ i (p : Q i), δ * ‖p‖ ≤ stokesStabilizedPressureFunctional (b i) (c i) p

/-- The best common generalized inf-sup constant is the infimum of the
pressure quotients over all levels and nonzero pressures. -/
def stokesGeneralizedInfSup (b : ∀ i, Q i →L[ℝ] V i →L[ℝ] ℝ)
    (c : ∀ i, Q i →L[ℝ] Q i →L[ℝ] ℝ) : ℝ :=
  sInf {r | ∃ (i : I) (p : Q i),
    p ≠ 0 ∧ r = stokesStabilizedPressureFunctional (b i) (c i) p / ‖p‖}

/-- In a family with a nonzero pressure, uniform stabilization is
equivalent to positivity of its best generalized inf-sup constant. -/
theorem definition_3_27_iff_pos_generalizedInfSup (b : ∀ i, Q i →L[ℝ] V i →L[ℝ] ℝ)
    (c : ∀ i, Q i →L[ℝ] Q i →L[ℝ] ℝ) (hne : ∃ (i : I) (p : Q i), p ≠ 0) :
    definition_3_27 b c ↔ 0 < stokesGeneralizedInfSup b c := by
  let S : Set ℝ := {r | ∃ (i : I) (p : Q i), p ≠ 0 ∧ r =
    stokesStabilizedPressureFunctional (b i) (c i) p / ‖p‖}
  have hS : S.Nonempty := by
    obtain ⟨i, p, hp⟩ := hne
    exact ⟨_, i, p, hp, rfl⟩
  have hB : BddBelow S := by
    refine ⟨0, ?_⟩
    rintro _ ⟨i, p, _, rfl⟩
    exact div_nonneg (add_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)) (norm_nonneg _)
  constructor
  · rintro ⟨δ, hδ, hp⟩
    refine hδ.trans_le (le_csInf hS ?_)
    rintro _ ⟨i, p, hp₀, rfl⟩
    exact (le_div_iff₀ (norm_pos_iff.mpr hp₀)).mpr (hp i p)
  · intro h
    refine ⟨_, h, fun i p => ?_⟩
    by_cases hp : p = 0
    · subst p
      simp [stokesStabilizedPressureFunctional]
    exact (le_div_iff₀ (norm_pos_iff.mpr hp)).mp
      (csInf_le hB ⟨i, p, hp, rfl⟩)

/-- The algebraic implication of Remark 3.28. If the weak inf-sup
estimate loses a pressure defect and the penalty bounds that same
defect, both constants combine into a uniform stabilization bound. -/
theorem stokesUniformStabilization_of_projection_bound
    (b : ∀ i, Q i →L[ℝ] V i →L[ℝ] ℝ) (c : ∀ i, Q i →L[ℝ] Q i →L[ℝ] ℝ)
    (r : ∀ i, Q i → ℝ) {a d : ℝ} (ha : 0 < a) (hd : 0 ≤ d)
    (hb : ∀ i (p : Q i), a * ‖p‖ - d * r i p ≤ ‖b i p‖)
    (hc : ∀ i (p : Q i), r i p ≤ Real.sqrt (c i p p)) :
    definition_3_27 b c := by
  refine ⟨a / (1 + d), div_pos ha (by positivity), ?_⟩
  intro i p
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < 1 + d)]
  have h₂ := mul_le_mul_of_nonneg_left (hc i p) hd
  have h₃ := mul_nonneg hd (norm_nonneg (b i p))
  unfold stokesStabilizedPressureFunctional
  nlinarith only [hb i p, h₂, h₃, Real.sqrt_nonneg (c i p p)]

/-- Uniform coarse tests and a jump bound on the pressure fluctuation
imply uniform stabilization in the generalized inf-sup sense. -/
theorem stokesUniformStabilization_of_coarse_tests
    (b : ∀ i, Q i →L[ℝ] V i →L[ℝ] ℝ) (c : ∀ i, Q i →L[ℝ] Q i →L[ℝ] ℝ)
    (P : ∀ i, Q i →L[ℝ] Q i) {κ L M : ℝ} (hκ : 0 < κ) (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hbound : ∀ i, ‖b i‖ ≤ M)
    (htest : ∀ i (p : Q i), ∃ v : V i,
      ‖v‖ ≤ L * ‖P i p‖ ∧ ‖P i p‖ ^ 2 ≤ b i (P i p) v)
    (hjump : ∀ i (p : Q i), κ * ‖p - P i p‖ ^ 2 ≤ c i p p) :
    definition_3_27 b c := by
  let K := 1 + L + (1 + L * M) / Real.sqrt κ
  have hκ₀ : 0 < Real.sqrt κ := Real.sqrt_pos.2 hκ
  have hK : 0 < K := by dsimp only [K]; positivity
  refine ⟨K⁻¹, inv_pos.2 hK, ?_⟩
  intro i p
  let q := P i p
  let r := p - q
  let d := ‖b i p‖
  let s := Real.sqrt (c i p p)
  obtain ⟨v, hv, ht⟩ := htest i p
  have hr : ‖r‖ ≤ s / Real.sqrt κ := by
    apply (le_div_iff₀ hκ₀).mpr
    have hs := Real.sqrt_le_sqrt (hjump i p)
    change Real.sqrt (κ * ‖r‖ ^ 2) ≤ s at hs
    rw [Real.sqrt_mul hκ.le, Real.sqrt_sq (norm_nonneg r)] at hs
    simpa only [mul_comm] using hs
  have hb0 : b i q v = b i p v - b i r v := by
    simp only [r, map_sub, sub_apply]
    ring
  have hb1 : b i p v ≤ d * ‖v‖ :=
    (le_abs_self _).trans ((b i p).le_opNorm v)
  have hb2 : -(b i r v) ≤ M * ‖r‖ * ‖v‖ := by
    exact (neg_le_abs _).trans (((b i).le_opNorm₂ r v).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hbound i) (norm_nonneg _)) (norm_nonneg _)))
  have hnd : 0 ≤ d := norm_nonneg _
  have hA : 0 ≤ d + M * ‖r‖ := add_nonneg hnd (mul_nonneg hM (norm_nonneg _))
  have hq : ‖q‖ ≤ L * (d + M * ‖r‖) := by
    by_cases hq : ‖q‖ = 0
    · rw [hq]
      exact mul_nonneg hL hA
    · refine le_of_mul_le_mul_right ?_ (lt_of_le_of_ne (norm_nonneg q) (Ne.symm hq))
      calc
        _ = ‖q‖ ^ 2 := by ring
        _ ≤ b i q v := ht
        _ = b i p v + -(b i r v) := by rw [hb0, sub_eq_add_neg]
        _ ≤ (d + M * ‖r‖) * ‖v‖ := by rw [add_mul]; exact add_le_add hb1 hb2
        _ ≤ (d + M * ‖r‖) * (L * ‖q‖) := mul_le_mul_of_nonneg_left hv hA
        _ = _ := by ring
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hp : ‖p‖ ≤ K * (d + s) := calc
    _ = ‖q + r‖ := by simp [r, add_sub_cancel]
    _ ≤ ‖q‖ + ‖r‖ := norm_add_le _ _
    _ ≤ L * (d + M * ‖r‖) + ‖r‖ := add_le_add_left hq _
    _ = L * d + (1 + L * M) * ‖r‖ := by ring
    _ ≤ L * d + (1 + L * M) * (s / Real.sqrt κ) := by gcongr
    _ ≤ K * (d + s) := by
      have ht : 0 ≤ (1 + L * M) / Real.sqrt κ := by positivity
      have hKd : L ≤ K := by dsimp only [K]; linarith only [ht]
      have hKs : (1 + L * M) / Real.sqrt κ ≤ K := by dsimp only [K]; linarith only [hL]
      rw [mul_add, show (1 + L * M) * (s / Real.sqrt κ) =
        (1 + L * M) / Real.sqrt κ * s from by ring]
      exact add_le_add (mul_le_mul_of_nonneg_right hKd hnd) (mul_le_mul_of_nonneg_right hKs hs)
  rw [inv_mul_eq_div]
  exact (div_le_iff₀ hK).mpr (hp.trans_eq (mul_comm _ _))

end
end ElmanSilvesterWathen.Chapter03
