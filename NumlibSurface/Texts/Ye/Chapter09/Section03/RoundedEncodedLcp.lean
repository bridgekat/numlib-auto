/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter09.Section03.EncodedPhaseIFaceStart
import NumlibSurface.Texts.Ye.Chapter09.Section03.RoundedCappedGlcp

/-!
# Ye, Section 9.3.3: Bounded-width rounded stationarity for the original LCP
-/

open Matrix

namespace Ye

variable {n : Type*} [Fintype n] [DecidableEq n]

private def lcpIntegerEntry (z : ℤ) : BinaryRational := ⟨z, 1, Nat.one_pos⟩

@[simp] private theorem lcpIntegerEntry_value (z : ℤ) : (lcpIntegerEntry z).value = z := by
  simp [lcpIntegerEntry, BinaryRational.value]

private def roundedLcpNeg (a : BinaryRational) : BinaryRational :=
  {a with numerator := -a.numerator}

@[simp] private theorem roundedLcpNeg_value (a : BinaryRational) :
    (roundedLcpNeg a).value = -a.value := by
  simp [roundedLcpNeg, BinaryRational.value, neg_div]

private def lcpSlackEntry (i j : n) : BinaryRational :=
  lcpIntegerEntry (if i = j then -1 else 0)

omit [Fintype n] in
private theorem lcpSlackEntry_value (i j : n) :
    (lcpSlackEntry i j).value = (-(1 : Matrix n n ℝ)) i j := by
  simp only [lcpSlackEntry, lcpIntegerEntry_value, Matrix.neg_apply, Matrix.one_apply]
  split <;> simp_all

/-- The reduced LCP equations retain the original rational entries, signed
identity entries, and promoted columns. -/
def encodedLcpReducedCoefficients (M : n → n → BinaryRational)
    (p : GlcpPotentialPoint n PEmpty.{1}) :
    n × (GlcpPhaseIPaired p ⊕ GlcpPhaseIPaired p ⊕ GlcpPhaseIFree p) → BinaryRational
  | (i, .inl j) => M i j.val
  | (i, .inr (.inl j)) => lcpSlackEntry i j.val
  | (i, .inr (.inr (.inl j))) => M i j.val
  | (i, .inr (.inr (.inr (.inl j)))) => lcpSlackEntry i j.val
  | (_, .inr (.inr (.inr (.inr j)))) => PEmpty.elim j.val

omit [Fintype n] in
/-- The rational coefficient array decodes to the reduced GLCP
constraint matrix. -/
theorem encodedLcpReducedCoefficients_value (M : n → n → BinaryRational)
    (p : GlcpPotentialPoint n PEmpty.{1}) (i : n)
    (j : GlcpPhaseIPaired p ⊕ GlcpPhaseIPaired p ⊕ GlcpPhaseIFree p) :
    let A := Matrix.of fun i j ↦ (M i j).value
    let B : Matrix n n ℝ := -1
    let C : Matrix n PEmpty.{1} ℝ := 0
    (encodedLcpReducedCoefficients M p (i, j)).value =
      glcpPotentialConstraint (glcpPhaseIPairedMatrix p A) (glcpPhaseIPairedMatrix p B)
        (glcpPhaseIFreeMatrix p A B C) i j := by
  rcases j with j | j | (j | j | j)
  all_goals first | exact PEmpty.elim j.val | simp [encodedLcpReducedCoefficients,
    glcpPotentialConstraint, glcpPhaseIPairedMatrix, glcpPhaseIFreeMatrix, lcpSlackEntry_value]

/-- With a binary accuracy, the rounded algorithm on the capped Phase I
face returns a feasible point of the original encoded LCP and an absolute
gap or relative KKT certificate. The iteration bound is polynomial in
the start width, the dimension, and the inverse accuracy. -/
theorem corollary_9_25_rounded_encoded_lcp (M₀ : n → n → BinaryRational)
    (q₀ : n → BinaryRational)
    (hf : ∃ x s, LinearComplementarityFeasible (Matrix.of fun i j ↦ (M₀ i j).value)
      (fun i ↦ (q₀ i).value) x s)
    (ε : BinaryRational) (hε : 0 < ε.value) (hε₁ : ε.value ≤ 1) :
    let M := Matrix.of fun i j ↦ (M₀ i j).value
    let q := fun i ↦ (q₀ i).value
    let C : Matrix n PEmpty.{1} ℝ := 0
    let D := encodedLcpPhaseIProgram M₀ q₀
    let N := 2 * Fintype.card n + 1
    let S := N * D.phaseIStartWidth
    let L := D.sumCapExponent + 1
    let V := 2 * (N : ℝ) / ε.value
    ∃ p ∈ glcpFeasible M (-1) C (-q), ∃ k : ℕ,
      (k : ℝ) ≤ 2 + 8 * (V + 2) * (V * (N + 2 * S) + S + N * L + V / ε.value) ∧
      (glcpObjective p < ε.value ∨ ∃ π, IsApproxGlcpKKTPoint M (-1) C (-q) p π ε.value) := by
  classical
  dsimp only
  let M := Matrix.of fun i j ↦ (M₀ i j).value
  let q := fun i ↦ (q₀ i).value
  let C : Matrix n PEmpty.{1} ℝ := 0
  let D := encodedLcpPhaseIProgram M₀ q₀
  let R := D.phaseICap
  let N := 2 * Fintype.card n + 1
  let S := N * D.phaseIStartWidth
  let L := D.sumCapExponent + 1
  let V := 2 * (N : ℝ) / ε.value
  obtain ⟨p, hp, hmax, hdom, hstart, w₀, henc, hsize⟩ :=
    exists_encodedLcpPhaseIFaceStart M₀ q₀ hf
  rcases isEmpty_or_nonempty (GlcpPhaseIPaired p) with hpair | hpair
  · let := hpair
    have h := glcpPhaseIFace_objective p (glcpPhaseIFaceRestrict p p)
    rw [glcpPhaseIFaceRecover_restrict hp hmax hp] at h
    have hzero : glcpObjective p = 0 := by simpa [glcpObjective, dotProduct] using h
    refine ⟨p, hp, 0, ?_, Or.inl (hzero ▸ hε)⟩
    simp only [Nat.cast_zero]
    positivity
  · let := hpair
    let np := Fintype.card (GlcpPhaseIPaired p)
    let dp := Fintype.card (GlcpPhaseIFree p ⊕ Unit)
    let K := 2 * np + dp
    let A' := glcpPhaseIPairedMatrix p M
    let B' := glcpPhaseIPairedMatrix p (-1 : Matrix n n ℝ)
    let C' := glcpPhaseIFreeMatrix p M (-1) C
    let z := glcpSumCapLift R (glcpPhaseIFaceRestrict p p)
    let cap : BinaryRational := lcpIntegerEntry ((2 ^ D.sumCapExponent + 1 : ℕ) : ℤ)
    have hcap : cap.value = R := by simp [cap, R, EncodedLinearProgram.phaseICap]
    let rhs := fun i ↦ roundedLcpNeg (q₀ i)
    have hrhs : (fun i ↦ (rhs i).value) = -q := by funext i; simp [rhs, q]
    let v := glcpEncodedRoundingWeight K ε hε
    let ν : ℚ := v.numerator / (v.denominator : ℚ)
    obtain ⟨hv, hν₀, hρ, hparam, hνval⟩ := glcpEncodedRoundingWeight_spec np dp
      (Fintype.card_pos (α := GlcpPhaseIPaired p)) ε hε hε₁
    let ρ := (ν : ℝ) - np
    have hstart' : glcpInteriorStart (glcpSumCapBlock A') (glcpSumCapBlock B')
        (glcpSumCapFreeBlock C') (glcpSumCapRhs (fun i ↦ (rhs i).value) cap.value) z := by
      rw [hrhs, hcap]
      exact hstart
    obtain ⟨k, hk, u, w, hu, hs, hw⟩ := corollary_9_25_rounded_sum_cap
      (encodedLcpReducedCoefficients M₀ p) rhs cap
        (encodedLcpReducedCoefficients_value M₀ p) z hstart' w₀
        (fun i ↦ (henc i).symm) hε (ν := ν) hν₀ v hv hparam hρ
    rw [hrhs, hcap] at hu hs
    rw [hcap] at hk
    let y := glcpSumCapDrop u
    let ans := glcpPhaseIFaceRecover p y
    have hy : y ∈ glcpFeasible A' B' C' (-q) :=
      ((glcpSumCap_feasible_iff A' B' C' (-q) R u).mp hu.1).1
    have hans : ans ∈ glcpFeasible M (-1) C (-q) :=
      (glcpPhaseIFace_feasible_iff p M (-1) C (-q) y).1 hy
    have hcert : glcpObjective ans < ε.value ∨
        ∃ π, IsApproxGlcpKKTPoint M (-1) C (-q) ans π ε.value := by
      rcases hs with hgap | hs
      · exact Or.inl ((glcpPhaseIFace_objective p y).symm ▸ hgap)
      · obtain ⟨π, hπ⟩ := glcpSumCap_drop_approxKKT hdom hs
        exact Or.inr (glcpPhaseIFace_recover_approxKKT hp hmax hπ)
    refine ⟨ans, hans, k, ?_, hcert⟩
    have hKN : K ≤ N := encodedLcpPhaseIFace_card_le p
    have hdpN : (dp : ℝ) ≤ N := by
      have h : dp ≤ N := by dsimp only [K] at hKN; omega
      exact_mod_cast h
    have hnpN : (np : ℝ) ≤ N := by
      have h : np ≤ N := by dsimp only [K] at hKN; omega
      exact_mod_cast h
    have hνV : (ν : ℝ) ≤ V := by
      have h : (2 * (np : ℝ) + dp) ≤ N := by
        exact_mod_cast hKN
      rw [hνval]
      exact div_le_div_of_nonneg_right (by linarith only [h]) hε.le
    have hνpos : (0 : ℝ) ≤ ν := by exact_mod_cast (show 0 ≤ ν from hν₀)
    have hρ₀ : 0 ≤ ρ := sub_nonneg.mpr hρ.le
    have hρV : ρ ≤ V := (sub_le_self _ (by positivity)).trans hνV
    have hV₀ : 0 ≤ V := hνpos.trans hνV
    have hR₁ : 1 ≤ R := by
      dsimp [R, EncodedLinearProgram.phaseICap]
      linarith only [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) D.sumCapExponent]
    have hRlog : Real.log R ≤ L := by
      have he : R ≤ (2 : ℝ) ^ L := by
        dsimp [R, L, EncodedLinearProgram.phaseICap]
        rw [pow_succ]
        have h : 1 ≤ (2 : ℝ) ^ D.sumCapExponent := one_le_pow₀ (by norm_num)
        linarith only [h]
      refine (Real.log_le_log (zero_lt_one.trans_le hR₁) he).trans ?_
      rw [Real.log_pow]
      have h : Real.log 2 ≤ 1 := by
        linarith only [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left h (Nat.cast_nonneg L)
    have hS : ((∑ i, (w₀ i).bitSize : ℕ) : ℝ) ≤ S := by exact_mod_cast hsize
    let σ : ℝ := V * (N + 2 * S) + S
    have hσ : 0 ≤ σ := by dsimp [σ]; positivity
    have hpot := glcpPotential_le_encoded_width w₀ henc
      ((glcpPotentialCoordinates_pos_iff z).2 hstart.2) (by
        change 0 ≤ (np : ℝ) + ρ
        dsimp [ρ]
        linarith only [hνpos])
    have ht : glcpPotential ρ z ≤ (np : ℝ) * Real.log np + σ := by
      have hbar := mul_le_mul hνV (show (np : ℝ) + 2 * ((∑ i, (w₀ i).bitSize : ℕ) : ℝ) ≤
        (N : ℝ) + 2 * S by linarith only [hnpN, hS]) (by positivity) hV₀
      have hlog : 0 ≤ Real.log (np : ℝ) := Real.log_nonneg (by
        exact_mod_cast (Nat.one_le_of_lt (Fintype.card_pos (α := GlcpPhaseIPaired p))))
      change glcpPotential ρ z ≤ ((np : ℝ) + ρ) *
        ((np : ℝ) + 2 * ((∑ i, (w₀ i).bitSize : ℕ) : ℝ)) +
          ((∑ i, (w₀ i).bitSize : ℕ) : ℝ) at hpot
      have hνeq : (np : ℝ) + ρ = (ν : ℝ) := by dsimp [ρ]; ring
      rw [hνeq] at hpot
      dsimp [σ]
      nlinarith only [hbar, hS, hpot, mul_nonneg (Nat.cast_nonneg np) hlog]
    have hbudget := glcpRoundedPotentialIterationBound_le hρ₀ hR₁ hε hε₁ hσ hν₀ ht
    have hlogR : 0 ≤ Real.log R := Real.log_nonneg hR₁
    have hlogε : 0 ≤ Real.log (1 / ε.value) := Real.log_nonneg ((one_le_div hε).2 hε₁)
    have hlogε' := (Real.log_le_sub_one_of_pos (one_div_pos.mpr hε)).trans
      (sub_le_self _ zero_le_one)
    have h₁ := mul_le_mul hdpN hRlog hlogR (Nat.cast_nonneg N)
    have h₂ := mul_le_mul hρV hlogε' hlogε hV₀
    have hsum : σ + (dp : ℝ) * Real.log R + ρ * Real.log (1 / ε.value) ≤
        σ + (N : ℝ) * L + V / ε.value := by
      rw [mul_one_div] at h₂
      linarith only [h₁, h₂]
    have hk' : (k : ℝ) ≤ (glcpRoundedPotentialIterationBound z ρ R ε.value ν : ℕ) := by
      exact Nat.cast_le.mpr hk
    have hmul : 8 * ((ν : ℝ) + 2) *
        (σ + (dp : ℝ) * Real.log R + ρ * Real.log (1 / ε.value)) ≤
        8 * (V + 2) * (σ + (N : ℝ) * L + V / ε.value) := by
      apply mul_le_mul (by linarith only [hνV]) hsum
      · exact add_nonneg (add_nonneg hσ (mul_nonneg (Nat.cast_nonneg dp) hlogR))
          (mul_nonneg hρ₀ hlogε)
      · positivity
    refine hk'.trans (hbudget.trans ?_)
    change 2 + 8 * ((ν : ℝ) + 2) *
        (σ + (dp : ℝ) * Real.log R + ρ * Real.log (1 / ε.value)) ≤
      2 + 8 * (V + 2) * (σ + (N : ℝ) * L + V / ε.value)
    exact add_le_add_right hmul 2

end Ye
