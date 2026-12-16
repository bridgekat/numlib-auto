/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter09.Section03.EncodedProjectionWidth
import NumlibSurface.Texts.Ye.Chapter09.Section03.EncodedInitialPotential
import NumlibSurface.Texts.Ye.Chapter09.Section03.GlcpAffineRound

/-!
# Ye, Section 9.3.3: A bounded-width trace through the rounded stopping test
-/

open Matrix WithLp

namespace Ye

variable {m n d : Type*} [Fintype m] [Fintype n] [Fintype d]
  [DecidableEq m] [DecidableEq n] [DecidableEq d] [Nonempty n]

/-- A uniform bound on the width per rounded entry after k iterations.
The original start encoding is also included in the bound. -/
def glcpRoundedEntryWidth (U L N H J R k : ℕ) : ℕ :=
  max U (2 * (2 * L + 2 * N + H + 2 * k + J + R + 3) + 3)

private def glcpRoundedContinue {A B : Matrix m n ℝ} {C : Matrix m d ℝ}
    (ρ ε : ℝ) (p : GlcpPotentialPoint n d) : Prop :=
  ε ≤ glcpObjective p ∧ 1 ≤
    ‖(toLp 2 (glcpPotentialProjectedGradient A B C p ρ) :
      EuclideanSpace ℝ (n ⊕ n ⊕ d))‖

/-- Exact rational projected gradients and the feasible affine rounding
construct a complete encoded run. Its per-coordinate widths grow linearly
with the iteration index, and its lower coordinate bound is dyadic. -/
theorem exists_glcpEncodedRoundedTrace
    {A B : Matrix m n ℝ} {C : Matrix m d ℝ} {q : m → ℝ} {a : ℝ}
    (ha : a ≠ 0) (T : Matrix m (n ⊕ n ⊕ d) ℤ) (b : m → ℤ)
    (hT : T.map (Int.castRingHom ℝ) = a • glcpPotentialConstraint A B C)
    (hb : (fun i ↦ (b i : ℝ)) = a • q)
    {ρ : ℝ} (ε : ℝ) {ν : ℚ} (hν : (ν : ℝ) = (Fintype.card n : ℝ) + ρ) (hν₀ : 0 ≤ ν)
    (p₀ : GlcpPotentialPoint n d) (hp₀ : glcpInteriorStart A B C q p₀)
    (w₀ : n ⊕ n ⊕ d → BinaryRational) (hw₀ : ∀ i, (w₀ i).value = glcpPotentialCoordinates p₀ i)
    (W H R J U : ℕ)
    (hW : (∑ i, ∑ j, sparseIntegerWidth (T i j)) ≤ W)
    (hbW : ∀ i, |(b i : ℝ)| ≤ 2 ^ W)
    (hpL : ∀ i, ((2 : ℝ) ^ H)⁻¹ ≤ glcpPotentialCoordinates p₀ i)
    (hwU : ∀ i, (w₀ i).bitSize ≤ U)
    (hcap : ∀ u, glcpInteriorStart A B C q u →
      ∀ i, |glcpPotentialCoordinates u i| ≤ (2 : ℝ) ^ R)
    (hJ : ((2 : ℝ) ^ J)⁻¹ ≤
      (glcpRelativeRoundingTolerance ν (Fintype.card n) (Fintype.card d) : ℝ))
    (hgradient : ∀ (p : GlcpPotentialPoint n d) (w : n ⊕ n ⊕ d → BinaryRational),
      glcpInteriorStart A B C q p → (∀ i, (w i).value = glcpPotentialCoordinates p i) →
      ∃ g : n ⊕ n ⊕ d → BinaryRational,
        ∀ i, (g i).value = glcpPotentialProjectedGradient A B C p ρ i) :
    let L := 4 * W + Fintype.card m + 2
    let N := Fintype.card (n ⊕ n ⊕ d)
    ∃ (p : ℕ → GlcpPotentialPoint n d) (w : ℕ → n ⊕ n ⊕ d → BinaryRational),
      p 0 = p₀ ∧ w 0 = w₀ ∧
      (∀ k, glcpInteriorStart A B C q (p k)) ∧
      (∀ k i, (w k i).value = glcpPotentialCoordinates (p k) i ∧
        ((2 : ℝ) ^ (H + 2 * k))⁻¹ ≤ glcpPotentialCoordinates (p k) i ∧
        (w k i).bitSize ≤ glcpRoundedEntryWidth U L N H J R k) ∧
      ∀ k, ε ≤ glcpObjective (p k) →
        1 ≤ ‖(toLp 2 (glcpPotentialProjectedGradient A B C (p k) ρ) :
          EuclideanSpace ℝ (n ⊕ n ⊕ d))‖ →
        IsGlcpRoundedDyadicStep A B C q ρ ν (p k) (p (k + 1)) := by
  classical
  intro L N
  let I := n ⊕ n ⊕ d
  let X := GlcpPotentialPoint n d × (I → BinaryRational)
  let width := glcpRoundedEntryWidth U L N H J R
  let floor (k : ℕ) : ℝ := ((2 : ℝ) ^ (H + 2 * k))⁻¹
  let Valid (k : ℕ) (x : X) :=
    glcpInteriorStart A B C q x.1 ∧
    ∀ i, (x.2 i).value = glcpPotentialCoordinates x.1 i ∧
      floor k ≤ glcpPotentialCoordinates x.1 i ∧ (x.2 i).bitSize ≤ width k
  let State (k : ℕ) := {x : X // Valid k x}
  let Go (p : GlcpPotentialPoint n d) := glcpRoundedContinue (A := A) (B := B) (C := C) ρ ε p
  have h₀ : Valid 0 (p₀, w₀) := ⟨hp₀, fun i ↦
    ⟨hw₀ i, by simpa [floor] using hpL i, (hwU i).trans (le_max_left _ _)⟩⟩
  have hwmono (k : ℕ) : width k ≤ width (k + 1) := by
    unfold width glcpRoundedEntryWidth
    gcongr
    omega
  have hfloor (k : ℕ) : floor (k + 1) = floor k / 4 := by
    change ((2 : ℝ) ^ (H + 2 * (k + 1)))⁻¹ = ((2 : ℝ) ^ (H + 2 * k))⁻¹ / 4
    rw [show H + 2 * (k + 1) = (H + 2 * k) + 2 by omega, pow_add, mul_inv, div_eq_mul_inv]
    norm_num
  have hnext (k : ℕ) (x : State k) :
      ∃ y : State (k + 1), Go x.val.1 →
        IsGlcpRoundedDyadicStep A B C q ρ ν x.val.1 y.val.1 := by
    obtain ⟨hp, hw⟩ := x.property
    by_cases hs : Go x.val.1
    · have hg : 1 ≤ ‖(toLp 2 (glcpPotentialProjectedGradient A B C x.val.1 ρ) :
          EuclideanSpace ℝ I)‖ := hs.2
      obtain ⟨v, hv⟩ := hgradient x.val.1 x.val.2 hp (fun i ↦ (hw i).1)
      let xr : I → ℚ := fun i ↦ (x.val.2 i).numerator / ((x.val.2 i).denominator : ℚ)
      have hxr (i : I) : (xr i : ℝ) = glcpPotentialCoordinates x.val.1 i := by
        simpa only [xr, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast, BinaryRational.value]
          using (hw i).1
      obtain ⟨p', w', hstep, hw', hsize⟩ := glcp_exists_encoded_rounded_dyadic_step
        ha T b hT hb hν hν₀ hp W (H + 2 * k) R J hW hbW (fun i ↦ (hw i).2.1)
        hcap hJ xr v hxr hv hg
      have hdec := hstep.decrease hp hν hν₀ hg
      refine ⟨⟨(p', w'), hstep.1, fun i ↦ ⟨hw' i, ?_, ?_⟩⟩, fun _ ↦ hstep⟩
      · rw [hfloor]
        exact (div_le_div_of_nonneg_right (hw i).2.1 (by norm_num)).trans (hdec.2 i)
      · refine (hsize i).trans ?_
        change 2 * (L + (N + L + (H + 2 * k + 1) + J) + R + N + 2) + 3 ≤ width (k + 1)
        unfold width glcpRoundedEntryWidth
        apply le_trans _ (le_max_right _ _)
        omega
    · refine ⟨⟨x.val, hp, fun i ↦ ⟨(hw i).1, ?_, (hw i).2.2.trans (hwmono k)⟩⟩,
        fun h ↦ (hs h).elim⟩
      rw [hfloor]
      exact (div_le_self (by positivity : 0 ≤ floor k) (by norm_num)).trans (hw i).2.1
  let run (k : ℕ) : State k := Nat.rec ⟨(p₀, w₀), h₀⟩
    (fun j x ↦ (hnext j x).choose) k
  refine ⟨fun k ↦ (run k).val.1, fun k ↦ (run k).val.2, rfl, rfl,
    fun k ↦ (run k).property.1, fun k ↦ (run k).property.2, ?_⟩
  intro k hg hs
  exact (hnext k (run k)).choose_spec ⟨hg, hs⟩

/-- The rational relative-rounding tolerance has a dyadic lower bound with
an exponent linear in the log-weight encoding and the packed dimension. -/
theorem glcpRelativeRoundingTolerance_ge_binary {ν : ℚ} {n d : ℕ} (hn : 0 < n)
    (hν : 0 ≤ ν) (v : BinaryRational) (hv : v.value = (ν : ℝ)) :
    ((2 : ℝ) ^ (2 * v.bitSize + (2 * n + d) + 7))⁻¹ ≤
      (glcpRelativeRoundingTolerance ν n d : ℝ) := by
  let N := 2 * n + d
  let E := v.bitSize
  have hv₀ : 0 ≤ (ν : ℝ) := by exact_mod_cast hν
  have hv₁ : (ν : ℝ) ≤ 2 ^ E := by
    simpa only [E, hv, abs_of_nonneg hv₀] using v.abs_value_le_pow
  have hE : 1 ≤ (2 : ℝ) ^ E := one_le_pow₀ (by norm_num)
  have hN : (N : ℝ) ≤ 2 ^ N := by exact_mod_cast N.lt_two_pow_self.le
  have hN₀ : 0 < (N : ℝ) := by
    exact_mod_cast (show 0 < N by dsimp [N]; omega)
  have ha : (ν : ℝ) + 2 ≤ 2 ^ (E + 2) := by
    rw [pow_add]
    norm_num
    linarith only [hv₁, hE]
  have hb : (ν : ℝ) + N ≤ 2 ^ (E + N + 1) := by
    have h' : (ν : ℝ) ≤ 2 ^ (E + N) :=
      hv₁.trans (pow_le_pow_right₀ (by norm_num) (Nat.le_add_right _ _))
    have h'' : (N : ℝ) ≤ 2 ^ (E + N) :=
      hN.trans (pow_le_pow_right₀ (by norm_num) (by omega))
    rw [pow_succ]
    linarith only [h', h'']
  have hsum : 16 * ((ν : ℝ) + 2) * ((ν : ℝ) + N) ≤ (2 : ℝ) ^ (2 * E + N + 7) := by
    calc
      _ ≤ 16 * 2 ^ (E + 2) * 2 ^ (E + N + 1) :=
        mul_le_mul (mul_le_mul_of_nonneg_left ha (by norm_num)) hb (by positivity) (by positivity)
      _ = _ := by
        rw [show (16 : ℝ) = 2 ^ 4 by norm_num, ← pow_add, ← pow_add]
        congr 1
        omega
  have he : (glcpRelativeRoundingTolerance ν n d : ℝ) =
      (16 * ((ν : ℝ) + 2) * ((ν : ℝ) + N))⁻¹ := by
    simp [glcpRelativeRoundingTolerance, div_eq_mul_inv, N]
  rw [he]
  exact inv_anti₀ (by positivity) hsum

/-- **Corollary 9.25**, rounded stationarity on a strictly feasible
encoded capped face. Every iterate through the stopping test has a
polynomial-width representation and satisfies the exact affine equations.
The projected gradients and the relative rounding are supplied by the
integer Gram and affine constructions. -/
theorem corollary_9_25_rounded_encoded_face
    {A B : Matrix m n ℝ} {C : Matrix m d ℝ} {q : m → ℝ} {a : ℝ}
    (ha : a ≠ 0) (T : Matrix m (n ⊕ n ⊕ d) ℤ) (b : m → ℤ)
    (hT : T.map (Int.castRingHom ℝ) = a • glcpPotentialConstraint A B C)
    (hb : (fun i ↦ (b i : ℝ)) = a • q)
    {ρ R ε : ℝ} {ν : ℚ} (hρ : 0 < ρ) (hε : 0 < ε)
    (hν : (ν : ℝ) = (Fintype.card n : ℝ) + ρ) (hν₀ : 0 ≤ ν)
    (hparam : let N : ℝ := 2 * Fintype.card n + Fintype.card d
      N + Real.sqrt N ≤ (ν : ℝ) * ε)
    (v : BinaryRational) (hv : v.value = (ν : ℝ))
    (Cenc : m × (n ⊕ n ⊕ d) → BinaryRational)
    (hCenc : ∀ i j, (Cenc (i, j)).value = glcpPotentialConstraint A B C i j)
    (p₀ : GlcpPotentialPoint n d) (hp₀ : glcpInteriorStart A B C q p₀)
    (w₀ : n ⊕ n ⊕ d → BinaryRational) (hw₀ : ∀ i, (w₀ i).value = glcpPotentialCoordinates p₀ i)
    (W Q : ℕ) (hW : (∑ i, ∑ j, sparseIntegerWidth (T i j)) ≤ W)
    (hbW : ∀ i, |(b i : ℝ)| ≤ 2 ^ W)
    (hcap : ∀ u, glcpInteriorStart A B C q u →
      ∀ i, |glcpPotentialCoordinates u i| ≤ (2 : ℝ) ^ Q)
    (hbound : glcpFreeBlockBound A B C q R) :
    let L := 4 * W + Fintype.card m + 2
    let N := Fintype.card (n ⊕ n ⊕ d)
    let H := ∑ i, (w₀ i).bitSize
    let J := 2 * v.bitSize + (2 * Fintype.card n + Fintype.card d) + 7
    ∃ k ≤ glcpRoundedPotentialIterationBound p₀ ρ R ε ν,
      ∃ p : GlcpPotentialPoint n d, ∃ w : n ⊕ n ⊕ d → BinaryRational,
        glcpInteriorStart A B C q p ∧
        (glcpObjective p < ε ∨
          IsApproxGlcpKKTPoint A B C q p (glcpPotentialMultiplier A B C p ρ) ε) ∧
        ∀ i, (w i).value = glcpPotentialCoordinates p i ∧
          ((2 : ℝ) ^ (H + 2 * k))⁻¹ ≤ glcpPotentialCoordinates p i ∧
          (w i).bitSize ≤ glcpRoundedEntryWidth H L N H J Q k := by
  intro L N H J
  have hHw (i : n ⊕ n ⊕ d) : (w₀ i).bitSize ≤ H :=
    Finset.single_le_sum (f := fun j ↦ (w₀ j).bitSize) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  have hLo (i : n ⊕ n ⊕ d) : ((2 : ℝ) ^ H)⁻¹ ≤ glcpPotentialCoordinates p₀ i := by
    have hp := (glcpPotentialCoordinates_pos_iff p₀).2 hp₀.2 i
    rw [← hw₀ i] at hp ⊢
    exact (inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (hHw i))).trans
      ((w₀ i).inv_pow_bitSize_le_value hp)
  have hJκ : ((2 : ℝ) ^ J)⁻¹ ≤
      (glcpRelativeRoundingTolerance ν (Fintype.card n) (Fintype.card d) : ℝ) :=
    glcpRelativeRoundingTolerance_ge_binary Fintype.card_pos hν₀ v hv
  have hgrad (p : GlcpPotentialPoint n d) (w : n ⊕ n ⊕ d → BinaryRational)
      (hp : glcpInteriorStart A B C q p)
      (hw : ∀ i, (w i).value = glcpPotentialCoordinates p i) :
      ∃ g : n ⊕ n ⊕ d → BinaryRational,
        ∀ i, (g i).value = glcpPotentialProjectedGradient A B C p ρ i := by
    have hΔ := glcpObjective_pos hp.2.1 hp.2.2.1
    obtain ⟨y, g, hy, hyW, hg⟩ := glcpEncodedProjectedGradient_exists A B C p ρ hΔ
      Cenc w v hCenc hw (hv.trans hν)
    exact ⟨g, fun i ↦ (hg i).1⟩
  obtain ⟨p, w, hstart, henc, hf, hw, hstep⟩ := exists_glcpEncodedRoundedTrace ha T b hT hb
    ε hν hν₀ p₀ hp₀ w₀ hw₀ W H Q J H hW hbW hLo hHw hcap hJκ hgrad
  obtain ⟨k, hk, hki, hs, hstop, hfloor⟩ :=
    glcpRoundedDyadicRun_stops hρ hε hν hν₀ hparam p (hstart.symm ▸ hp₀) hbound hstep
  rw [hstart] at hk
  exact ⟨k, hk, p k, w k, hki, hs.imp id And.right, hw k⟩

end Ye
