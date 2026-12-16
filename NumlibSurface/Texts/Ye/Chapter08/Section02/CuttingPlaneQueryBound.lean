/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter08.Section02.CuttingPlaneStoppingBound

/-!
# Ye, Section 8.2.3: A near-quadratic oracle-query bound

The stopping threshold from Theorem 8.9 of [ye1997interior] is reached when
the number of queries is of order $m^2\epsilon^{-2}\log(2/\epsilon)$.
-/

namespace Ye

/-- An explicit cutoff reaching the oracle-query bound
following Theorem 8.9 of [ye1997interior]. -/
noncomputable def cuttingPlaneQueryBound (m : ℕ) (ε : ℝ) : ℕ :=
  ⌈16 * (m : ℝ) ^ 2 * Real.log (2 / ε) / ε ^ 2⌉₊

/-- The integral query cutoff is less than the real-valued bound plus one. -/
theorem cuttingPlaneQueryBound_lt (m : ℕ) {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1 / 2) :
    (cuttingPlaneQueryBound m ε : ℝ) <
      16 * (m : ℝ) ^ 2 * Real.log (2 / ε) / ε ^ 2 + 1 := by
  have hu : 1 ≤ 2 / ε := (le_div_iff₀ hε).mpr (by linarith only [hε₁])
  have hlog := Real.log_nonneg hu
  exact Nat.ceil_lt_add_one (by positivity)

/-- For the positive loss used in the cutting-plane analysis, the explicit
near-quadratic cutoff meets the threshold in Theorem 8.9. -/
theorem cuttingPlaneStoppingBound_le_at_queryBound (m : ℕ) (hm : 0 < m)
    {ε δ : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1 / 2) (hδ : 0 ≤ δ) :
    ∃ k : ℕ, k + 1 = cuttingPlaneQueryBound m ε ∧
      cuttingPlaneStoppingBound m k δ ≤ ε ^ 2 / m := by
  let M : ℝ := m
  let u : ℝ := 2 / ε
  let L := Real.log u
  let R := 16 * M ^ 2 * L / ε ^ 2
  let K : ℕ := cuttingPlaneQueryBound m ε
  have hM : 0 < M := by
    change 0 < (m : ℝ)
    exact_mod_cast hm
  have hM₁ : 1 ≤ M := by
    change 1 ≤ (m : ℝ)
    exact_mod_cast (show 1 ≤ m from hm)
  have hu : 0 < u := by positivity
  have hu₄ : 4 ≤ u := (le_div_iff₀ hε).mpr (by linarith only [hε₁])
  have hLlow : 3 / 4 ≤ L := by
    have h := Real.one_sub_inv_le_log_of_pos hu
    have hi : u⁻¹ ≤ (4 : ℝ)⁻¹ := (inv_le_inv₀ hu (by norm_num)).mpr hu₄
    norm_num at hi
    linarith only [h, hi]
  have hLhigh : L ≤ u := Real.log_le_self hu.le
  have hL : 0 < L := by linarith only [hLlow]
  have hR : 0 < R := by positivity
  have hK : 0 < K := Nat.one_le_ceil_iff.mpr hR
  let k := K - 1
  have hk : k + 1 = K := Nat.sub_add_cancel hK
  refine ⟨k, hk, ?_⟩
  have hKlow : R ≤ (K : ℝ) := Nat.le_ceil R
  have hKhigh : (K : ℝ) ≤ R + 1 := (Nat.ceil_lt_add_one hR.le).le
  have hR_eq : R = 4 * M ^ 2 * u ^ 2 * L := by
    dsimp only [R, u]
    ring
  have hKeq : (k + 1 : ℝ) = K := by exact_mod_cast hk
  have hlogArg : 1 + (K : ℝ) / (8 * M ^ 2) ≤ u ^ 3 := by
    have hd : 0 < 8 * M ^ 2 := by positivity
    have hdiv := div_le_div_of_nonneg_right hKhigh hd.le
    have hstep : (R + 1) / (8 * M ^ 2) = u ^ 2 * L / 2 + 1 / (8 * M ^ 2) := by
      rw [hR_eq]
      field_simp [hM.ne']
      ring
    rw [hstep] at hdiv
    have hsq : 1 ≤ M ^ 2 := by nlinarith only [hM₁, sq_nonneg (M - 1)]
    have hcap : 1 / (8 * M ^ 2) ≤ (1 / 8 : ℝ) := by
      exact div_le_div_of_nonneg_left zero_le_one (by norm_num)
        (by nlinarith only [hsq])
    have hcube : 4 ^ 3 ≤ u ^ 3 := pow_le_pow_left₀ (by norm_num) hu₄ _
    have hmul := mul_le_mul_of_nonneg_left hLhigh (sq_nonneg u)
    nlinarith only [hdiv, hcap, hcube, hmul]
  have hlog : Real.log (1 + (K : ℝ) / (8 * M ^ 2)) ≤ 3 * L := by
    have ha : 0 < 1 + (K : ℝ) / (8 * M ^ 2) := by positivity
    have h := Real.log_le_log ha hlogArg
    rw [Real.log_pow] at h
    push_cast at h
    exact h
  have hnum : 1 / 2 + 2 * M * Real.log (1 + (K : ℝ) / (8 * M ^ 2)) ≤ 16 * M * L := by
    have h := mul_le_mul_of_nonneg_left hlog (show 0 ≤ 2 * M by positivity)
    have hML := mul_le_mul_of_nonneg_right hM₁ hL.le
    nlinarith only [h, hML, hLlow]
  have hprod : 16 * M * L ≤ (ε ^ 2 / M) * (2 * M + (K : ℝ)) := by
    calc
      _ = (ε ^ 2 / M) * R := by dsimp only [R]; field_simp [hM.ne', hε.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left (hKlow.trans (by linarith only [hM]))
        (by positivity)
  have hratio : (1 / 2 + 2 * M * Real.log (1 + (K : ℝ) / (8 * M ^ 2))) /
      (2 * M + (K : ℝ)) ≤ ε ^ 2 / M :=
    (div_le_iff₀ (by positivity)).mpr (hnum.trans hprod)
  have hexp : Real.exp (-2 * δ * (K : ℝ) / ((K : ℝ) + 2 * M)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by linarith only [hδ]) (Nat.cast_nonneg _))
      (by positivity))
  unfold cuttingPlaneStoppingBound
  change (1 / 2 + 2 * M * Real.log (1 + (k + 1 : ℝ) / (8 * M ^ 2))) /
    (2 * M + k + 1) * Real.exp (-2 * δ * (k + 1 : ℝ) / ((k + 1 : ℝ) + 2 * M)) ≤ ε ^ 2 / M
  rw [add_assoc (2 * M), hKeq]
  exact (mul_le_mul hratio hexp (Real.exp_pos _).le (by positivity)).trans_eq (mul_one _)

end Ye
