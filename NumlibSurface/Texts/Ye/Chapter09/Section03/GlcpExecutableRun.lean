/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter09.Section03.GlcpEncodedGap
import NumlibSurface.Texts.Ye.Chapter09.Section03.GlcpRoundedEncodedRun

/-!
# Ye, Section 9.3.3: Rational continuation tests and the rounded GLCP iteration

The encoded coordinates of a generalized linear complementarity problem (GLCP) point are
decoded to real vectors, and the absolute gap test and the relative KKT test of Theorem 9.23
of [ye1997interior] are evaluated in exact rational arithmetic. The rounded GLCP iteration
repeats the projected step until one of the two tests succeeds.
-/

open Matrix WithLp

namespace Ye

variable {m n d : Type*} [Fintype m] [Fintype n] [Fintype d]

local notation "I" => n ⊕ n ⊕ d

/-- Interpret the encoded coordinates of the paired and free variables. -/
noncomputable def glcpEncodedPoint (w : I → BinaryRational) : GlcpPotentialPoint n d :=
  (fun i ↦ (w (.inl i)).value, fun i ↦ (w (.inr (.inl i))).value,
    fun i ↦ (w (.inr (.inr i))).value)

omit [Fintype m] [Fintype n] [Fintype d] in
/-- Packing the decoded point restores the original coordinate values. -/
@[simp] theorem glcpEncodedPoint_coordinates (w : I → BinaryRational) (i : I) :
    glcpPotentialCoordinates (glcpEncodedPoint w) i = (w i).value := by
  rcases i with i | i | i <;> rfl

private def glcpRationalCoordinates (w : I → BinaryRational) (i : I) : ℚ :=
  (w i).numerator / ((w i).denominator : ℚ)

omit [Fintype m] [Fintype n] [Fintype d] in
private theorem glcpRationalCoordinates_cast (w : I → BinaryRational) (i : I) :
    (glcpRationalCoordinates w i : ℝ) = (w i).value := by
  simp [glcpRationalCoordinates, BinaryRational.value]

variable [DecidableEq n] [DecidableEq d]

/-- Continue exactly when the rational gap is at least the tolerance and
integer comparison finds the encoded squared gradient norm at least one. -/
def glcpChartContinue (ε : ℚ) (w g : I → BinaryRational) : Bool :=
  let z := glcpEncodedSquaredNorm g
  let gap := glcpEncodedComplementarityGap w
  decide (ε.num * (gap.denominator : ℤ) ≤ gap.numerator * (ε.den : ℤ)) &&
    decide ((z.denominator : ℤ) ≤ z.numerator)

omit [Fintype m] in
/-- The two executable comparisons agree with the real stopping criterion. -/
theorem glcpChartContinue_spec (ε : ℚ) (w g : I → BinaryRational) :
    glcpChartContinue ε w g = true ↔
      (ε : ℝ) ≤ glcpObjective (glcpEncodedPoint w) ∧
        1 ≤ ‖(toLp 2 fun i ↦ (g i).value : EuclideanSpace ℝ I)‖ := by
  let z := glcpEncodedSquaredNorm g
  let gap := glcpEncodedComplementarityGap w
  have hobj : gap.value = glcpObjective (glcpEncodedPoint w) := by
    rw [glcpEncodedComplementarityGap_value]
    rfl
  have hz : z.value = ‖(toLp 2 fun i ↦ (g i).value : EuclideanSpace ℝ I)‖ ^ 2 := by
    rw [glcpEncodedSquaredNorm_value]
    simpa only [Real.norm_eq_abs, sq_abs] using (PiLp.norm_sq_eq_of_L2
      (fun _ : I ↦ ℝ) (toLp 2 fun i ↦ (g i).value)).symm
  have hden : (0 : ℝ) < z.denominator := by exact_mod_cast z.denominator_pos
  have hnorm : ((z.denominator : ℤ) ≤ z.numerator) ↔
      1 ≤ ‖(toLp 2 fun i ↦ (g i).value : EuclideanSpace ℝ I)‖ := by
    have hcompare : ((z.denominator : ℤ) ≤ z.numerator) ↔ 1 ≤ z.value := by
      rw [BinaryRational.value, le_div_iff₀ hden, one_mul]
      exact_mod_cast Iff.rfl
    rw [hcompare, hz]
    constructor
    · intro h
      nlinarith only [h, norm_nonneg (toLp 2 (fun i ↦ (g i).value))]
    · intro h
      nlinarith only [h]
  have hε : (ε : ℝ) = (ε.num : ℝ) / (ε.den : ℝ) := by
    rw [← Rat.cast_intCast, ← Rat.cast_natCast, ← Rat.cast_div, Rat.num_div_den]
  have hεden : (0 : ℝ) < ε.den := by exact_mod_cast ε.den_pos
  have hgapden : (0 : ℝ) < gap.denominator := by exact_mod_cast gap.denominator_pos
  have hgap : (ε.num * (gap.denominator : ℤ) ≤ gap.numerator * (ε.den : ℤ)) ↔
      (ε : ℝ) ≤ glcpObjective (glcpEncodedPoint w) := by
    rw [← hobj, hε, BinaryRational.value, div_le_div_iff₀ hεden hgapden]
    exact_mod_cast Iff.rfl
  simp only [glcpChartContinue, Bool.and_eq_true, decide_eq_true_eq]
  exact and_congr hgap hnorm

/-- Run the rational update and exact affine rounding with an oracle for
encoded projected gradients. A stopped point is retained on later calls. -/
def glcpChartRoundedRun {T : Matrix m I ℤ} {b : m → ℤ} (chart : IntegerAffineChart T b)
    (L H J : ℕ) (ε ν : ℚ) (gradient : (I → BinaryRational) → I → BinaryRational)
    (w₀ : I → BinaryRational) : ℕ → I → BinaryRational
  | 0 => w₀
  | k + 1 =>
    let w := glcpChartRoundedRun chart L H J ε ν gradient w₀ k
    let g := gradient w
    if glcpChartContinue ε w g then
      glcpChartDyadicStep chart (Fintype.card I + L + (H + 2 * k + 1) + J)
        (glcpRationalCoordinates w) g ν
    else w

variable [Nonempty n] [DecidableEq m]

/-- The deterministic rounded run stays strictly feasible and keeps its
stated width and coordinate floor. Every iteration that passes both
rational tests gives a certified rounded potential step. -/
theorem glcpChartRoundedRun_spec
    {A B : Matrix m n ℝ} {C : Matrix m d ℝ} {q : m → ℝ} {a : ℝ}
    (ha : a ≠ 0) {T : Matrix m I ℤ} {b : m → ℤ}
    (hT : T.map (Int.castRingHom ℝ) = a • glcpPotentialConstraint A B C)
    (hb : (fun i ↦ (b i : ℝ)) = a • q) (chart : IntegerAffineChart T b)
    {ρ : ℝ} (ε : ℚ) {ν : ℚ} (hν : (ν : ℝ) = (Fintype.card n : ℝ) + ρ) (hν₀ : 0 ≤ ν)
    (w₀ : I → BinaryRational) (hp₀ : glcpInteriorStart A B C q (glcpEncodedPoint w₀))
    (L H R J U : ℕ)
    (hDen : (chart.denominator : ℝ) ≤ 2 ^ L)
    (hOrigin : ∀ i, |(chart.origin i : ℝ)| ≤ 2 ^ L)
    (hDir : ∀ i j, |(chart.directions i j : ℝ)| ≤ 2 ^ L)
    (hpL : ∀ i, ((2 : ℝ) ^ H)⁻¹ ≤ (w₀ i).value)
    (hwU : ∀ i, (w₀ i).bitSize ≤ U)
    (hcap : ∀ u, glcpInteriorStart A B C q u → ∀ i, |glcpPotentialCoordinates u i| ≤ (2 : ℝ) ^ R)
    (hJ : ((2 : ℝ) ^ J)⁻¹ ≤
      (glcpRelativeRoundingTolerance ν (Fintype.card n) (Fintype.card d) : ℝ))
    (gradient : (I → BinaryRational) → I → BinaryRational)
    (hg : ∀ w, glcpInteriorStart A B C q (glcpEncodedPoint w) → ∀ i,
      (gradient w i).value = glcpPotentialProjectedGradient A B C (glcpEncodedPoint w) ρ i) :
    let N := Fintype.card I
    let w := glcpChartRoundedRun chart L H J ε ν gradient w₀
    let p := fun k ↦ glcpEncodedPoint (w k)
    (∀ k, glcpInteriorStart A B C q (p k) ∧ ∀ i,
      ((2 : ℝ) ^ (H + 2 * k))⁻¹ ≤ (w k i).value ∧
        (w k i).bitSize ≤ glcpRoundedEntryWidth U L N H J R k) ∧
    ∀ k, (ε : ℝ) ≤ glcpObjective (p k) →
      1 ≤ ‖(toLp 2 (glcpPotentialProjectedGradient A B C (p k) ρ) : EuclideanSpace ℝ I)‖ →
      IsGlcpRoundedDyadicStep A B C q ρ ν (p k) (p (k + 1)) := by
  intro N w p
  let floor (k : ℕ) : ℝ := ((2 : ℝ) ^ (H + 2 * k))⁻¹
  let width := glcpRoundedEntryWidth U L N H J R
  let Valid (k : ℕ) := glcpInteriorStart A B C q (p k) ∧ ∀ i,
    floor k ≤ (w k i).value ∧ (w k i).bitSize ≤ width k
  let Go (k : ℕ) := (ε : ℝ) ≤ glcpObjective (p k) ∧
    1 ≤ ‖(toLp 2 (glcpPotentialProjectedGradient A B C (p k) ρ) : EuclideanSpace ℝ I)‖
  have hfloor (k : ℕ) : floor (k + 1) = floor k / 4 := by
    change ((2 : ℝ) ^ (H + 2 * (k + 1)))⁻¹ = ((2 : ℝ) ^ (H + 2 * k))⁻¹ / 4
    rw [show H + 2 * (k + 1) = (H + 2 * k) + 2 by omega, pow_add, mul_inv, div_eq_mul_inv]
    norm_num
  have hwidth (k : ℕ) : width k ≤ width (k + 1) := by
    unfold width glcpRoundedEntryWidth
    gcongr
    omega
  have hnext (k : ℕ) (hk : Valid k) :
      Valid (k + 1) ∧ (Go k → IsGlcpRoundedDyadicStep A B C q ρ ν (p k) (p (k + 1))) := by
    have hgrad := hg (w k) hk.1
    have htest : glcpChartContinue ε (w k) (gradient (w k)) = true ↔ Go k := by
      rw [glcpChartContinue_spec]
      simp only [hgrad, Go, p]
    by_cases hgo : Go k
    · have ht := htest.mpr hgo
      let s := N + L + (H + 2 * k + 1) + J
      have he : w (k + 1) = glcpChartDyadicStep chart s (glcpRationalCoordinates (w k))
          (gradient (w k)) ν := by
        change (if glcpChartContinue ε (w k) (gradient (w k)) then _ else _) = _
        rw [ite_eq_left ht]
      obtain ⟨p', hstep, hp', hs⟩ := glcpChartDyadicStep_spec ha hT hb chart hν hν₀
        hk.1 L (H + 2 * k) R J hDen hOrigin hDir
        (fun i ↦ by simpa only [p, glcpEncodedPoint_coordinates] using (hk.2 i).1)
        hcap hJ (glcpRationalCoordinates (w k)) (gradient (w k))
        (fun i ↦ by simp [glcpRationalCoordinates_cast, p]) hgrad hgo.2
      have he' (i : I) : (w (k + 1) i).value = glcpPotentialCoordinates p' i := by
        rw [he]
        exact hp' i
      have hp_eq : p (k + 1) = p' := by
        rcases p' with ⟨x', y', z'⟩
        exact Prod.ext (funext fun i ↦ he' (.inl i))
          (Prod.ext (funext fun i ↦ he' (.inr (.inl i))) (funext fun i ↦ he' (.inr (.inr i))))
      have hdec := hstep.decrease hk.1 hν hν₀ hgo.2
      refine ⟨⟨hp_eq.symm ▸ hstep.1, fun i ↦ ⟨?_, ?_⟩⟩, fun _ ↦ hp_eq.symm ▸ hstep⟩
      · rw [hfloor, he' i]
        exact (div_le_div_of_nonneg_right ((hk.2 i).1) (by norm_num)).trans
          (by simpa only [p, glcpEncodedPoint_coordinates] using hdec.2 i)
      · rw [he]
        refine (hs i).trans ?_
        change 2 * (L + s + R + N + 2) + 3 ≤ width (k + 1)
        unfold width glcpRoundedEntryWidth s
        exact le_trans (by omega) (le_max_right _ _)
    · have ht := mt htest.mp hgo
      have he : w (k + 1) = w k := by
        change (if glcpChartContinue ε (w k) (gradient (w k)) then _ else _) = _
        rw [ite_eq_right ht]
      have hp_eq : p (k + 1) = p k := congrArg glcpEncodedPoint he
      refine ⟨⟨hp_eq.symm ▸ hk.1, fun i ↦ ⟨?_, ?_⟩⟩, fun h ↦ (hgo h).elim⟩
      · rw [hfloor, he]
        exact (div_le_self (by positivity : 0 ≤ floor k) (by norm_num)).trans (hk.2 i).1
      · rw [he]
        exact (hk.2 i).2.trans (hwidth k)
  have hv (k : ℕ) : Valid k := by
    induction k with
    | zero => exact ⟨hp₀, fun i ↦ ⟨by simpa [floor, w, glcpChartRoundedRun] using hpL i,
        (hwU i).trans (le_max_left _ _)⟩⟩
    | succ k ih => exact (hnext k ih).1
  exact ⟨hv, fun k hgap hnorm ↦ (hnext k (hv k)).2 ⟨hgap, hnorm⟩⟩

/-- The executable rounded run reaches its first failed continuation test
within the potential budget and supplies the associated stationarity certificate. -/
theorem glcpChartRoundedRun_stops
    {A B : Matrix m n ℝ} {C : Matrix m d ℝ} {q : m → ℝ} {a : ℝ}
    (ha : a ≠ 0) {T : Matrix m I ℤ} {b : m → ℤ}
    (hT : T.map (Int.castRingHom ℝ) = a • glcpPotentialConstraint A B C)
    (hb : (fun i ↦ (b i : ℝ)) = a • q) (chart : IntegerAffineChart T b)
    {ρ R₀ : ℝ} (hρ : 0 < ρ) (ε : ℚ) (hε : 0 < (ε : ℝ)) {ν : ℚ}
    (hν : (ν : ℝ) = (Fintype.card n : ℝ) + ρ) (hν₀ : 0 ≤ ν)
    (hparam : let N : ℝ := 2 * Fintype.card n + Fintype.card d
      N + Real.sqrt N ≤ (ν : ℝ) * (ε : ℝ))
    (w₀ : I → BinaryRational) (hp₀ : glcpInteriorStart A B C q (glcpEncodedPoint w₀))
    (L H R J U : ℕ)
    (hDen : (chart.denominator : ℝ) ≤ 2 ^ L)
    (hOrigin : ∀ i, |(chart.origin i : ℝ)| ≤ 2 ^ L)
    (hDir : ∀ i j, |(chart.directions i j : ℝ)| ≤ 2 ^ L)
    (hpL : ∀ i, ((2 : ℝ) ^ H)⁻¹ ≤ (w₀ i).value)
    (hwU : ∀ i, (w₀ i).bitSize ≤ U)
    (hcap : ∀ u, glcpInteriorStart A B C q u → ∀ i, |glcpPotentialCoordinates u i| ≤ (2 : ℝ) ^ R)
    (hJ : ((2 : ℝ) ^ J)⁻¹ ≤
      (glcpRelativeRoundingTolerance ν (Fintype.card n) (Fintype.card d) : ℝ))
    (hbound : glcpFreeBlockBound A B C q R₀)
    (gradient : (I → BinaryRational) → I → BinaryRational)
    (hg : ∀ w, glcpInteriorStart A B C q (glcpEncodedPoint w) → ∀ i,
      (gradient w i).value = glcpPotentialProjectedGradient A B C (glcpEncodedPoint w) ρ i) :
    let w := glcpChartRoundedRun chart L H J ε ν gradient w₀
    let p := fun k ↦ glcpEncodedPoint (w k)
    ∃ k ≤ glcpRoundedPotentialIterationBound (p 0) ρ R₀ ε ν,
      glcpChartContinue ε (w k) (gradient (w k)) = false ∧
      (∀ j < k, glcpChartContinue ε (w j) (gradient (w j)) = true) ∧
      glcpInteriorStart A B C q (p k) ∧
      (glcpObjective (p k) < ε ∨
        IsApproxGlcpKKTPoint A B C q (p k) (glcpPotentialMultiplier A B C (p k) ρ) ε) ∧
      ∀ i, (w k i).bitSize ≤ glcpRoundedEntryWidth U L (Fintype.card I) H J R k := by
  intro w p
  obtain ⟨hv, hstep⟩ := glcpChartRoundedRun_spec ha hT hb chart ε hν hν₀ w₀ hp₀ L H R J U
    hDen hOrigin hDir hpL hwU hcap hJ gradient hg
  obtain ⟨k, hk, hki, hs, hprior, _⟩ :=
    glcpRoundedDyadicRun_stops hρ hε hν hν₀ hparam p hp₀ hbound hstep
  have hg' (j : ℕ) := hg (w j) (hv j).1
  have htest (j : ℕ) := glcpChartContinue_spec ε (w j) (gradient (w j))
  simp only [hg'] at htest
  refine ⟨k, hk, ?_, fun j hj ↦ (htest j).2 (hprior j hj), hki, hs.imp id And.right,
    fun i ↦ ((hv k).2 i).2⟩
  apply Bool.eq_false_iff.mpr
  intro ht
  rcases hs with h | h
  · exact (not_lt_of_ge ((htest k).1 ht).1) h
  · exact (not_lt_of_ge ((htest k).1 ht).2) h.1

end Ye
