/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter09.Section03.IntegerAffineChart
import NumlibSurface.Texts.Ye.Chapter09.Section03.RationalAffineRound
import NumlibSurface.Texts.Ye.Chapter09.Section03.RelativeRounding

/-!
# Ye, Section 9.3.3: A rational rounding step on the feasible affine chart
-/

open Matrix WithLp
open scoped Matrix

namespace Ye

variable {m n d : Type*} [Fintype m] [Fintype n] [Fintype d]

namespace IntegerAffineChart

omit [Fintype m] in
/-- Given lower bounds on the coordinate floor and tolerance, a dyadic grid
with an explicit linear precision produces a positive point of the same
affine space. All entries of the rounded point have bounded binary width. -/
theorem relative_round_spec {A : Matrix m n ℤ} {b : m → ℤ}
    (chart : IntegerAffineChart A b) (x : n → ℝ) (L H R J : ℕ) (κ : ℝ)
    (hDen : (chart.denominator : ℝ) ≤ 2 ^ L)
    (hOrigin : ∀ i, |(chart.origin i : ℝ)| ≤ 2 ^ L)
    (hDirections : ∀ i j, |(chart.directions i j : ℝ)| ≤ 2 ^ L)
    (hx : A.map (Int.castRingHom ℝ) *ᵥ x = (fun i ↦ (b i : ℝ)))
    (hxL : ∀ i, ((2 : ℝ) ^ H)⁻¹ ≤ x i) (hxU : ∀ i, |x i| ≤ (2 : ℝ) ^ R)
    (hκ : ((2 : ℝ) ^ J)⁻¹ ≤ κ) (hκ' : κ < 1) :
    let p := Fintype.card n + L + H + J
    let w := affineDyadicRound chart.denominator chart.denominator_pos
      chart.origin chart.directions p x
    A.map (Int.castRingHom ℝ) *ᵥ (fun i ↦ (w i).value) = (fun i ↦ (b i : ℝ)) ∧
      ∀ i, 0 < (w i).value ∧ |(w i).value - x i| ≤ κ * x i ∧
        (w i).bitSize ≤ 2 * (L + p + R + Fintype.card n + 2) + 3 := by
  intro p w
  let N := Fintype.card n
  let D := chart.denominator
  let b' := chart.origin
  let V := chart.directions
  have hD : 1 ≤ (D : ℝ) := by exact_mod_cast (Nat.one_le_of_lt chart.denominator_pos)
  have hD' : (D : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hD
  have hN : (N : ℝ) ≤ 2 ^ N := by exact_mod_cast N.lt_two_pow_self.le
  have hκ₀ : 0 ≤ κ := (by positivity : 0 ≤ ((2 : ℝ) ^ J)⁻¹).trans hκ
  have hmesh :
      (D : ℝ)⁻¹ * ((N : ℝ) * (2 : ℝ) ^ L * ((2 : ℝ) ^ p)⁻¹) ≤ κ * ((2 : ℝ) ^ H)⁻¹ := by
    calc
      _ ≤ 1 * (((2 : ℝ) ^ N) * (2 : ℝ) ^ L * ((2 : ℝ) ^ p)⁻¹) := by
        exact mul_le_mul hD' (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hN (by positivity)) (by positivity))
          (by positivity) (by norm_num)
      _ = ((2 : ℝ) ^ J)⁻¹ * ((2 : ℝ) ^ H)⁻¹ := by
        change 1 * ((2 : ℝ) ^ N * (2 : ℝ) ^ L * ((2 : ℝ) ^ (N + L + H + J))⁻¹) = _
        simp only [pow_add]
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hκ (by positivity)
  refine ⟨affineDyadicRound_preserves chart.denominator_pos b' V (A.map (Int.castRingHom ℝ))
    _ chart.origin_eq chart.directions_eq p x, ?_⟩
  intro i
  have he := congrFun (chart.represent x hx) i
  have hp := affineDyadicRound_relative chart.denominator_pos b' V p x
    (by positivity : 0 ≤ (2 : ℝ) ^ L) hDirections (by positivity : 0 < ((2 : ℝ) ^ H)⁻¹)
    hκ₀ hκ' hmesh i
  rw [show ((D : ℝ)⁻¹ • (fun t ↦ (b' t : ℝ)) +
    (D : ℝ)⁻¹ • (V.map (Int.castRingHom ℝ) *ᵥ x)) i = x i from he] at hp
  obtain ⟨hw, herr⟩ := hp (hxL i)
  exact ⟨hw, herr, affineDyadicRound_bitSize_le chart.denominator_pos b' V p L R x
    hDen hOrigin hDirections hxU i⟩

omit [Fintype m] in
/-- The chart method supplies an encoded relative rounding of each bounded
feasible point. -/
theorem exists_relative_round {A : Matrix m n ℤ} {b : m → ℤ}
    (chart : IntegerAffineChart A b) (x : n → ℝ) (L H R J : ℕ) (κ : ℝ)
    (hDen : (chart.denominator : ℝ) ≤ 2 ^ L)
    (hOrigin : ∀ i, |(chart.origin i : ℝ)| ≤ 2 ^ L)
    (hDirections : ∀ i j, |(chart.directions i j : ℝ)| ≤ 2 ^ L)
    (hx : A.map (Int.castRingHom ℝ) *ᵥ x = (fun i ↦ (b i : ℝ)))
    (hxL : ∀ i, ((2 : ℝ) ^ H)⁻¹ ≤ x i) (hxU : ∀ i, |x i| ≤ (2 : ℝ) ^ R)
    (hκ : ((2 : ℝ) ^ J)⁻¹ ≤ κ) (hκ' : κ < 1) :
    let p := Fintype.card n + L + H + J
    ∃ w : n → BinaryRational,
      A.map (Int.castRingHom ℝ) *ᵥ (fun i ↦ (w i).value) = (fun i ↦ (b i : ℝ)) ∧
      ∀ i, 0 < (w i).value ∧ |(w i).value - x i| ≤ κ * x i ∧
        (w i).bitSize ≤ 2 * (L + p + R + Fintype.card n + 2) + 3 := by
  exact ⟨_, chart.relative_round_spec x L H R J κ hDen hOrigin hDirections hx hxL hxU hκ hκ'⟩

omit [Fintype m] in
/-- Integer arithmetic realizes the same feasible relative rounding when
all coordinates of the current point are supplied as encoded fractions. -/
theorem relative_round_encoded_spec {A : Matrix m n ℤ} {b : m → ℤ}
    (chart : IntegerAffineChart A b) (x : n → BinaryRational) (L H R J : ℕ) (κ : ℝ)
    (hDen : (chart.denominator : ℝ) ≤ 2 ^ L)
    (hOrigin : ∀ i, |(chart.origin i : ℝ)| ≤ 2 ^ L)
    (hDirections : ∀ i j, |(chart.directions i j : ℝ)| ≤ 2 ^ L)
    (hx : A.map (Int.castRingHom ℝ) *ᵥ (fun i ↦ (x i).value) = (fun i ↦ (b i : ℝ)))
    (hxL : ∀ i, ((2 : ℝ) ^ H)⁻¹ ≤ (x i).value) (hxU : ∀ i, |(x i).value| ≤ (2 : ℝ) ^ R)
    (hκ : ((2 : ℝ) ^ J)⁻¹ ≤ κ) (hκ' : κ < 1) :
    let p := Fintype.card n + L + H + J
    let w := affineDyadicRoundEncoded chart.denominator chart.denominator_pos
      chart.origin chart.directions p x
    A.map (Int.castRingHom ℝ) *ᵥ (fun i ↦ (w i).value) = (fun i ↦ (b i : ℝ)) ∧
      ∀ i, 0 < (w i).value ∧ |(w i).value - (x i).value| ≤ κ * (x i).value ∧
        (w i).bitSize ≤ 2 * (L + p + R + Fintype.card n + 2) + 3 := by
  dsimp only
  rw [affineDyadicRoundEncoded_eq]
  exact chart.relative_round_spec _ L H R J κ hDen hOrigin hDirections hx hxL hxU hκ hκ'

end IntegerAffineChart

/-- A chart for an integer scaling of the GLCP equations makes the
relative rounding in the capped algorithm attainable with polynomial
binary width. -/
theorem glcp_exists_encoded_relative_round
    {A B : Matrix m n ℝ} {C : Matrix m d ℝ} {q : m → ℝ} {a : ℝ}
    (ha : a ≠ 0) (T : Matrix m (n ⊕ n ⊕ d) ℤ) (b : m → ℤ)
    (hT : T.map (Int.castRingHom ℝ) = a • glcpPotentialConstraint A B C)
    (hb : (fun i ↦ (b i : ℝ)) = a • q)
    (p : GlcpPotentialPoint n d) (hp : glcpInteriorStart A B C q p) (W H R J : ℕ) (κ : ℝ)
    (hW : (∑ i, ∑ j, sparseIntegerWidth (T i j)) ≤ W)
    (hbW : ∀ i, |(b i : ℝ)| ≤ 2 ^ W)
    (hpL : ∀ i, ((2 : ℝ) ^ H)⁻¹ ≤ glcpPotentialCoordinates p i)
    (hpU : ∀ i, |glcpPotentialCoordinates p i| ≤ (2 : ℝ) ^ R)
    (hκ : ((2 : ℝ) ^ J)⁻¹ ≤ κ) (hκ' : κ < 1) :
    let L := 4 * W + Fintype.card m + 2
    let s := Fintype.card (n ⊕ n ⊕ d) + L + H + J
    ∃ p' : GlcpPotentialPoint n d, ∃ w : n ⊕ n ⊕ d → BinaryRational,
      glcpInteriorStart A B C q p' ∧ GlcpRelativePerturbation κ p p' ∧
      (∀ i, (w i).value = glcpPotentialCoordinates p' i) ∧
      ∀ i, (w i).bitSize ≤ 2 * (L + s + R + Fintype.card (n ⊕ n ⊕ d) + 2) + 3 := by
  intro L s
  let F := glcpPotentialConstraint A B C
  have hform (u : GlcpPotentialPoint n d) :
      F *ᵥ glcpPotentialCoordinates u = A *ᵥ u.1 + B *ᵥ u.2.1 + C *ᵥ u.2.2 := by
    ext i
    simp [F, glcpPotentialConstraint, glcpPotentialCoordinates, Matrix.fromCols,
      mulVec, dotProduct, Fintype.sum_sum_type, add_assoc]
  have hFeas : T.map (Int.castRingHom ℝ) *ᵥ glcpPotentialCoordinates p =
      (fun i ↦ (b i : ℝ)) := by
    rw [hT, smul_mulVec, hform, hp.1.1, hb]
  obtain ⟨chart, hDen, hOrigin, hDir⟩ := exists_integerAffineChart T b W hW hbW ⟨_, hFeas⟩
  let w := affineDyadicRound chart.denominator chart.denominator_pos chart.origin
    chart.directions s (glcpPotentialCoordinates p)
  obtain ⟨hw, hgood⟩ := chart.relative_round_spec (glcpPotentialCoordinates p) L H R J κ
    hDen hOrigin hDir hFeas hpL hpU hκ hκ'
  let p' : GlcpPotentialPoint n d := (fun i ↦ (w (.inl i)).value,
    fun i ↦ (w (.inr (.inl i))).value, fun i ↦ (w (.inr (.inr i))).value)
  have he : glcpPotentialCoordinates p' = fun i ↦ (w i).value := by
    funext i
    rcases i with (i | i | i) <;> rfl
  have hp₀ : glcpInteriorStart A B C q p' := by
    have haf := hw
    rw [← he, hT, smul_mulVec, hform, hb] at haf
    have hpos (i) : 0 < glcpPotentialCoordinates p' i := he ▸ (hgood i).1
    obtain ⟨hx, hs, hz⟩ := (glcpPotentialCoordinates_pos_iff p').1 hpos
    exact ⟨⟨(smul_right_injective _ ha) haf, fun i ↦ (hx i).le,
      fun i ↦ (hs i).le, fun i ↦ (hz i).le⟩, hx, hs, hz⟩
  refine ⟨p', w, hp₀, ?_, fun i ↦ (congrFun he i).symm, fun i ↦ (hgood i).2.2⟩
  intro i
  rw [he]
  exact (hgood i).2.1

private theorem glcpEncodedDyadicStep_coordinate_lower
    {A B : Matrix m n ℝ} {C : Matrix m d ℝ} [DecidableEq m] [DecidableEq n] [DecidableEq d]
    {p u : GlcpPotentialPoint n d} {ρ : ℝ} {ν : ℚ} (hν₀ : 0 ≤ ν)
    (hp : ∀ i, 0 ≤ glcpPotentialCoordinates p i)
    (x : n ⊕ n ⊕ d → ℚ) (g : n ⊕ n ⊕ d → BinaryRational)
    (hx : ∀ i, (x i : ℝ) = glcpPotentialCoordinates p i)
    (hg : ∀ i, (g i).value = glcpPotentialProjectedGradient A B C p ρ i)
    (hG : 1 ≤ ‖(toLp 2 (glcpPotentialProjectedGradient A B C p ρ) :
      EuclideanSpace ℝ (n ⊕ n ⊕ d))‖)
    (hu : ∀ i, (glcpEncodedDyadicStepCoordinates x g ν i : ℝ) = glcpPotentialCoordinates u i)
    (i : n ⊕ n ⊕ d) : glcpPotentialCoordinates p i / 2 ≤ glcpPotentialCoordinates u i := by
  let w := glcpEncodedSquaredNorm g
  let G := ‖(toLp 2 (glcpPotentialProjectedGradient A B C p ρ) :
    EuclideanSpace ℝ (n ⊕ n ⊕ d))‖
  let L := (2 : ℝ) ^ w.upperSquareRootExponent
  let D := (ν : ℝ) + 2
  have hD : 2 ≤ D := by
    have hn : (0 : ℝ) ≤ ν := by exact_mod_cast hν₀
    dsimp only [D]
    linarith only [hn]
  have hD₀ : 0 < D := zero_lt_two.trans_le hD
  have hL : 0 < L := by dsimp only [L]; positivity
  have hw : w.value = G ^ 2 := by
    rw [glcpEncodedSquaredNorm_value]
    simp_rw [hg]
    simpa only [G, Real.norm_eq_abs, sq_abs] using (PiLp.norm_sq_eq_of_L2
      (fun _ : n ⊕ n ⊕ d ↦ ℝ) (toLp 2 (glcpPotentialProjectedGradient A B C p ρ))).symm
  have hw₁ : 1 ≤ w.value := by
    rw [hw]
    simpa only [one_pow] using pow_le_pow_left₀ zero_le_one hG 2
  have hGL : G ≤ L := by
    have h := (w.upperSquareRootExponent_spec hw₁).1
    rw [hw, Real.sqrt_sq (norm_nonneg _)] at h
    exact h
  have ht : |1 / (D * L) * (g i).value| ≤ 1 / 2 := by
    have hh : |(g i).value| ≤ G := by
      rw [hg i]
      exact PiLp.norm_apply_le (toLp 2 (glcpPotentialProjectedGradient A B C p ρ)) i
    rw [abs_mul, abs_of_pos (div_pos zero_lt_one (mul_pos hD₀ hL)), one_div, ← div_eq_inv_mul]
    calc
      _ ≤ L / (D * L) := div_le_div_of_nonneg_right (hh.trans hGL) (by positivity)
      _ = 1 / D := by field_simp [hD₀.ne', hL.ne']
      _ ≤ 1 / 2 := one_div_le_one_div_of_le zero_lt_two hD
  have hui : glcpPotentialCoordinates u i =
      glcpPotentialCoordinates p i * (1 - (1 / (D * L)) * (g i).value) := by
    rw [← hu i, glcpEncodedDyadicStepCoordinates, glcpDyadicStepCoordinates_eq, hx i]
    simp only [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast, D, L, w, BinaryRational.value]
  rw [hui, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left (by linarith only [(abs_le.mp ht).2]) (hp i)

/-- The relative-rounding transition required by the GLCP convergence
theorem can be realized from the exact rational gradient and a bounded
integer affine chart of the capped problem. -/
theorem glcp_exists_encoded_rounded_dyadic_step [Nonempty n]
    [DecidableEq m] [DecidableEq n] [DecidableEq d]
    {A B : Matrix m n ℝ} {C : Matrix m d ℝ} {q : m → ℝ} {a : ℝ}
    (ha : a ≠ 0) (T : Matrix m (n ⊕ n ⊕ d) ℤ) (b : m → ℤ)
    (hT : T.map (Int.castRingHom ℝ) = a • glcpPotentialConstraint A B C)
    (hb : (fun i ↦ (b i : ℝ)) = a • q)
    {ρ : ℝ} {ν : ℚ} (hν : (ν : ℝ) = (Fintype.card n : ℝ) + ρ) (hν₀ : 0 ≤ ν)
    {p : GlcpPotentialPoint n d} (hp : glcpInteriorStart A B C q p) (W H R J : ℕ)
    (hW : (∑ i, ∑ j, sparseIntegerWidth (T i j)) ≤ W)
    (hbW : ∀ i, |(b i : ℝ)| ≤ 2 ^ W)
    (hpL : ∀ i, ((2 : ℝ) ^ H)⁻¹ ≤ glcpPotentialCoordinates p i)
    (hcap : ∀ u, glcpInteriorStart A B C q u →
      ∀ i, |glcpPotentialCoordinates u i| ≤ (2 : ℝ) ^ R)
    (hJ : ((2 : ℝ) ^ J)⁻¹ ≤
      (glcpRelativeRoundingTolerance ν (Fintype.card n) (Fintype.card d) : ℝ))
    (x : n ⊕ n ⊕ d → ℚ) (g : n ⊕ n ⊕ d → BinaryRational)
    (hx : ∀ i, (x i : ℝ) = glcpPotentialCoordinates p i)
    (hg : ∀ i, (g i).value = glcpPotentialProjectedGradient A B C p ρ i)
    (hG : 1 ≤ ‖(toLp 2 (glcpPotentialProjectedGradient A B C p ρ) :
      EuclideanSpace ℝ (n ⊕ n ⊕ d))‖) :
    let L := 4 * W + Fintype.card m + 2
    let s := Fintype.card (n ⊕ n ⊕ d) + L + (H + 1) + J
    ∃ p' : GlcpPotentialPoint n d, ∃ w : n ⊕ n ⊕ d → BinaryRational,
      IsGlcpRoundedDyadicStep A B C q ρ ν p p' ∧
      (∀ i, (w i).value = glcpPotentialCoordinates p' i) ∧
      ∀ i, (w i).bitSize ≤ 2 * (L + s + R + Fintype.card (n ⊕ n ⊕ d) + 2) + 3 := by
  intro L s
  let κ := (glcpRelativeRoundingTolerance ν (Fintype.card n) (Fintype.card d) : ℝ)
  obtain ⟨u, hu, hui, _⟩ := glcpEncodedDyadicStep_decrease hp ν hν hν₀ x hx g hg hG
  have hκ : κ < 1 := (glcpRelativeRoundingTolerance_spec
    (Fintype.card_pos (α := n)) (d := Fintype.card d) hν₀).2.1.trans_lt (by norm_num)
  have hp₀ (i) : 0 ≤ glcpPotentialCoordinates p i :=
    ((glcpPotentialCoordinates_pos_iff p).2 hp.2 i).le
  have huL (i) : ((2 : ℝ) ^ (H + 1))⁻¹ ≤ glcpPotentialCoordinates u i := by
    rw [pow_succ, mul_inv, ← div_eq_mul_inv]
    exact (div_le_div_of_nonneg_right (hpL i) (by norm_num)).trans
      (glcpEncodedDyadicStep_coordinate_lower hν₀ hp₀ x g hx hg hG hu i)
  obtain ⟨p', w, hp', hrel, hw, hsize⟩ := glcp_exists_encoded_relative_round ha T b hT hb
    u hui W (H + 1) R J κ hW hbW huL (hcap u hui) hJ hκ
  exact ⟨p', w, ⟨hp', x, g, u, hx, hg, fun i ↦ (hu i).symm, hrel⟩, hw, hsize⟩

/-- Update the rational GLCP coordinates, then apply the integer rounding
rule on a fixed feasible affine chart at the requested precision. -/
def glcpChartDyadicStep [DecidableEq n] [DecidableEq d]
    {T : Matrix m (n ⊕ n ⊕ d) ℤ} {b : m → ℤ} (chart : IntegerAffineChart T b)
    (s : ℕ) (x : n ⊕ n ⊕ d → ℚ) (g : n ⊕ n ⊕ d → BinaryRational) (ν : ℚ) :
    n ⊕ n ⊕ d → BinaryRational :=
  affineDyadicRoundEncoded chart.denominator chart.denominator_pos chart.origin chart.directions
    s fun i ↦ let y := glcpEncodedDyadicStepCoordinates x g ν i; ⟨y.num, y.den, y.den_pos⟩

/-- With an encoded exact projected gradient, the integer chart step
realizes the required relative perturbation, preserves feasibility and has
an explicit output width. The same chart can be reused at every iterate. -/
theorem glcpChartDyadicStep_spec [Nonempty n] [DecidableEq m] [DecidableEq n] [DecidableEq d]
    {A B : Matrix m n ℝ} {C : Matrix m d ℝ} {q : m → ℝ} {a : ℝ}
    (ha : a ≠ 0) {T : Matrix m (n ⊕ n ⊕ d) ℤ} {b : m → ℤ}
    (hT : T.map (Int.castRingHom ℝ) = a • glcpPotentialConstraint A B C)
    (hb : (fun i ↦ (b i : ℝ)) = a • q) (chart : IntegerAffineChart T b)
    {ρ : ℝ} {ν : ℚ} (hν : (ν : ℝ) = (Fintype.card n : ℝ) + ρ) (hν₀ : 0 ≤ ν)
    {p : GlcpPotentialPoint n d} (hp : glcpInteriorStart A B C q p) (L H R J : ℕ)
    (hDen : (chart.denominator : ℝ) ≤ 2 ^ L)
    (hOrigin : ∀ i, |(chart.origin i : ℝ)| ≤ 2 ^ L)
    (hDir : ∀ i j, |(chart.directions i j : ℝ)| ≤ 2 ^ L)
    (hpL : ∀ i, ((2 : ℝ) ^ H)⁻¹ ≤ glcpPotentialCoordinates p i)
    (hcap : ∀ u, glcpInteriorStart A B C q u →
      ∀ i, |glcpPotentialCoordinates u i| ≤ (2 : ℝ) ^ R)
    (hJ : ((2 : ℝ) ^ J)⁻¹ ≤
      (glcpRelativeRoundingTolerance ν (Fintype.card n) (Fintype.card d) : ℝ))
    (x : n ⊕ n ⊕ d → ℚ) (g : n ⊕ n ⊕ d → BinaryRational)
    (hx : ∀ i, (x i : ℝ) = glcpPotentialCoordinates p i)
    (hg : ∀ i, (g i).value = glcpPotentialProjectedGradient A B C p ρ i)
    (hG : 1 ≤ ‖(toLp 2 (glcpPotentialProjectedGradient A B C p ρ) :
      EuclideanSpace ℝ (n ⊕ n ⊕ d))‖) :
    let s := Fintype.card (n ⊕ n ⊕ d) + L + (H + 1) + J
    let w := glcpChartDyadicStep chart s x g ν
    ∃ p' : GlcpPotentialPoint n d, IsGlcpRoundedDyadicStep A B C q ρ ν p p' ∧
      (∀ i, (w i).value = glcpPotentialCoordinates p' i) ∧
      ∀ i, (w i).bitSize ≤ 2 * (L + s + R + Fintype.card (n ⊕ n ⊕ d) + 2) + 3 := by
  intro s w
  let κ := (glcpRelativeRoundingTolerance ν (Fintype.card n) (Fintype.card d) : ℝ)
  obtain ⟨u, hu, hui, _⟩ := glcpEncodedDyadicStep_decrease hp ν hν hν₀ x hx g hg hG
  have hκ : κ < 1 := (glcpRelativeRoundingTolerance_spec
    (Fintype.card_pos (α := n)) (d := Fintype.card d) hν₀).2.1.trans_lt (by norm_num)
  have hp₀ (i) : 0 ≤ glcpPotentialCoordinates p i :=
    ((glcpPotentialCoordinates_pos_iff p).2 hp.2 i).le
  have huL (i) : ((2 : ℝ) ^ (H + 1))⁻¹ ≤ glcpPotentialCoordinates u i := by
    rw [pow_succ, mul_inv, ← div_eq_mul_inv]
    exact (div_le_div_of_nonneg_right (hpL i) (by norm_num)).trans
      (glcpEncodedDyadicStep_coordinate_lower hν₀ hp₀ x g hx hg hG hu i)
  let v : n ⊕ n ⊕ d → BinaryRational :=
    fun i ↦ let y := glcpEncodedDyadicStepCoordinates x g ν i; ⟨y.num, y.den, y.den_pos⟩
  have hv : (fun i ↦ (v i).value) = glcpPotentialCoordinates u := by
    funext i
    rw [← hu i]
    dsimp only [v, BinaryRational.value]
    rw [← Rat.cast_intCast, ← Rat.cast_natCast, ← Rat.cast_div, Rat.num_div_den]
  have hform (y : GlcpPotentialPoint n d) :
      glcpPotentialConstraint A B C *ᵥ glcpPotentialCoordinates y =
        A *ᵥ y.1 + B *ᵥ y.2.1 + C *ᵥ y.2.2 := by
    ext i
    simp [glcpPotentialConstraint, glcpPotentialCoordinates, Matrix.fromCols,
      mulVec, dotProduct, Fintype.sum_sum_type, add_assoc]
  have hFeas : T.map (Int.castRingHom ℝ) *ᵥ (fun i ↦ (v i).value) =
      fun i ↦ (b i : ℝ) := by
    rw [hv, hT, smul_mulVec, hform, hui.1.1, hb]
  obtain ⟨hw, hgood⟩ := chart.relative_round_encoded_spec v L (H + 1) R J κ hDen hOrigin hDir
    hFeas (fun i ↦ (congrFun hv i).symm ▸ huL i)
    (fun i ↦ (congrFun hv i).symm ▸ hcap u hui i) hJ hκ
  change T.map (Int.castRingHom ℝ) *ᵥ (fun i ↦ (w i).value) = (fun i ↦ (b i : ℝ)) at hw
  let p' : GlcpPotentialPoint n d := (fun i ↦ (w (.inl i)).value,
    fun i ↦ (w (.inr (.inl i))).value, fun i ↦ (w (.inr (.inr i))).value)
  have he : glcpPotentialCoordinates p' = fun i ↦ (w i).value := by
    funext i
    rcases i with (i | i | i) <;> rfl
  rw [← he, hT, smul_mulVec, hform, hb] at hw
  have hpos (i) : 0 < glcpPotentialCoordinates p' i := he ▸ (hgood i).1
  obtain ⟨hx', hs', hz'⟩ := (glcpPotentialCoordinates_pos_iff p').1 hpos
  have hp' : glcpInteriorStart A B C q p' :=
    ⟨⟨(smul_right_injective _ ha) hw, fun i ↦ (hx' i).le,
      fun i ↦ (hs' i).le, fun i ↦ (hz' i).le⟩, hx', hs', hz'⟩
  refine ⟨p', ⟨hp', x, g, u, hx, hg, fun i ↦ (hu i).symm, ?_⟩,
    fun i ↦ (congrFun he i).symm, fun i ↦ (hgood i).2.2⟩
  intro i
  rw [he, ← hv]
  exact (hgood i).2.1

end Ye
