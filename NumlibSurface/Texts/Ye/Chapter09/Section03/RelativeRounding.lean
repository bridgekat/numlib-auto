/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter09.Section03.RationalStep

/-!
# Ye, Section 9.3.3: Relative rounding and the potential budget

Relative rounding has a uniform potential cost. A feasible rounding within
the rational precision retains half the dyadic descent and gives a positive
coordinate bound through the stopping iterate.
-/

open Matrix WithLp

namespace Ye

variable {m n d : Type*} [Fintype m] [Fintype n] [Fintype d]

/-- Each packed coordinate changes by at most a fraction `κ` of its previous value. -/
def GlcpRelativePerturbation (κ : ℝ) (u v : GlcpPotentialPoint n d) : Prop :=
  ∀ i, |glcpPotentialCoordinates v i - glcpPotentialCoordinates u i| ≤
    κ * glcpPotentialCoordinates u i

omit [Fintype n] [Fintype d] in
/-- Relative rounding gives coordinatewise lower and upper multiplicative bounds. -/
theorem GlcpRelativePerturbation.coordinate_bounds {κ : ℝ} {u v : GlcpPotentialPoint n d}
    (h : GlcpRelativePerturbation κ u v) (i : n ⊕ n ⊕ d) :
    (1 - κ) * glcpPotentialCoordinates u i ≤ glcpPotentialCoordinates v i ∧
      glcpPotentialCoordinates v i ≤ (1 + κ) * glcpPotentialCoordinates u i := by
  obtain ⟨hl, hu⟩ := abs_le.mp (h i)
  constructor <;> linarith only [hl, hu]

omit [Fintype m] in
/-- A relative perturbation of a strictly positive point increases the potential by at most
`2κ` times the sum of the logarithm weight and the number of packed coordinates. -/
theorem glcpPotential_relativePerturbation_le [Nonempty n] {u v : GlcpPotentialPoint n d}
    {κ ρ : ℝ} (hu : ∀ i, 0 < glcpPotentialCoordinates u i)
    (hκ : 0 ≤ κ) (hκ' : κ ≤ 1 / 2) (hν : 0 ≤ (Fintype.card n : ℝ) + ρ)
    (h : GlcpRelativePerturbation κ u v) :
    glcpPotential ρ v - glcpPotential ρ u ≤
      2 * κ * ((Fintype.card n : ℝ) + ρ + (2 * (Fintype.card n : ℝ) + Fintype.card d)) := by
  have hm : 0 < 1 - κ := by linarith only [hκ']
  have hp : 0 < 1 + κ := by linarith only [hκ]
  have hv (i : n ⊕ n ⊕ d) : 0 < glcpPotentialCoordinates v i :=
    (mul_pos hm (hu i)).trans_le (h.coordinate_bounds i).1
  obtain ⟨hux, hus, huz⟩ := (glcpPotentialCoordinates_pos_iff u).1 hu
  obtain ⟨hvx, hvs, hvz⟩ := (glcpPotentialCoordinates_pos_iff v).1 hv
  have hΔu := glcpObjective_pos hux hus
  have hΔv := glcpObjective_pos hvx hvs
  have hΔ : glcpObjective v ≤ (1 + κ) ^ 2 * glcpObjective u := by
    change (∑ i, v.1 i * v.2.1 i) ≤ (1 + κ) ^ 2 * ∑ i, u.1 i * u.2.1 i
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have hx : v.1 i ≤ (1 + κ) * u.1 i := (h.coordinate_bounds (Sum.inl i)).2
    have hs : v.2.1 i ≤ (1 + κ) * u.2.1 i := (h.coordinate_bounds (Sum.inr (Sum.inl i))).2
    calc
      _ ≤ ((1 + κ) * u.1 i) * ((1 + κ) * u.2.1 i) :=
        mul_le_mul hx hs (hvs i).le (mul_nonneg hp.le (hux i).le)
      _ = _ := by ring
  have hgap : Real.log (glcpObjective v) - Real.log (glcpObjective u) ≤ 2 * κ := by
    rw [← Real.log_div hΔv.ne' hΔu.ne']
    refine (Real.log_le_log (div_pos hΔv hΔu) ((div_le_iff₀ hΔu).2 hΔ)).trans ?_
    have hh := Real.log_le_sub_one_of_pos hp
    rw [Real.log_pow]
    push_cast
    linarith only [hh]
  have hlog (i : n ⊕ n ⊕ d) :
      Real.log (glcpPotentialCoordinates u i) - Real.log (glcpPotentialCoordinates v i) ≤
        2 * κ := by
    rw [← Real.log_div (hu i).ne' (hv i).ne']
    have hfrac : glcpPotentialCoordinates u i / glcpPotentialCoordinates v i ≤ (1 - κ)⁻¹ := by
      apply (div_le_iff₀ (hv i)).2
      simpa only [inv_mul_cancel_left₀ hm.ne'] using
        mul_le_mul_of_nonneg_left (h.coordinate_bounds i).1 (inv_nonneg.mpr hm.le)
    have hB : (1 - κ)⁻¹ - 1 ≤ 2 * κ := by
      rw [sub_le_iff_le_add, ← one_div]
      apply (div_le_iff₀ hm).2
      nlinarith only [mul_nonneg hκ (show 0 ≤ 1 - 2 * κ by linarith only [hκ'])]
    exact ((Real.log_le_sub_one_of_pos (div_pos (hu i) (hv i))).trans
      (sub_le_sub_right hfrac 1)).trans hB
  have hbar := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) ↦ hlog i)
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hbar
  have he : (Fintype.card (n ⊕ n ⊕ d) : ℝ) = 2 * (Fintype.card n : ℝ) + Fintype.card d := by
    simp only [Fintype.card_sum, Nat.cast_add]
    ring
  rw [he] at hbar
  have hh := mul_le_mul_of_nonneg_left hgap hν
  rw [glcpPotential_eq_packed ρ u hux hus, glcpPotential_eq_packed ρ v hvx hvs]
  linarith only [hbar, hh]

/-- The rational precision spends at most half the guaranteed large-gradient decrease. -/
def glcpRelativeRoundingTolerance (ν : ℚ) (n d : ℕ) : ℚ :=
  1 / (16 * (ν + 2) * (ν + (2 * n + d : ℕ)))

/-- The precision is positive, at most one half, and spends one eighth of the reciprocal
of the cap scale on the potential increase from rounding. -/
theorem glcpRelativeRoundingTolerance_spec {ν : ℚ} {n d : ℕ} (hn : 0 < n) (hν : 0 ≤ ν) :
    let κ : ℝ := glcpRelativeRoundingTolerance ν n d
    let D := (ν : ℝ) + 2
    let M := (ν : ℝ) + (2 * (n : ℝ) + d)
    0 < κ ∧ κ ≤ 1 / 2 ∧ 2 * κ * M = 1 / (8 * D) := by
  intro κ D M
  have hv : 0 ≤ (ν : ℝ) := by exact_mod_cast hν
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hD : 2 ≤ D := by dsimp only [D]; linarith only [hv]
  have hM : 2 ≤ M := by dsimp only [M]; linarith only [hv, hn', Nat.cast_nonneg (α := ℝ) d]
  have hD₀ : 0 < D := zero_lt_two.trans_le hD
  have hM₀ : 0 < M := zero_lt_two.trans_le hM
  have he : κ = 1 / (16 * D * M) := by
    simp only [κ, glcpRelativeRoundingTolerance, Rat.cast_div, Rat.cast_one, Rat.cast_mul,
      Rat.cast_add, Rat.cast_ofNat, Rat.cast_natCast, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
      D, M]
  rw [he]
  refine ⟨by positivity, (div_le_iff₀ (by positivity)).2 ?_, ?_⟩
  · nlinarith only [mul_le_mul hD hM (by norm_num : (0 : ℝ) ≤ 2) hD₀.le]
  · field_simp [hD₀.ne', hM₀.ne']
    norm_num

omit [Fintype n] [Fintype d] in
private theorem glcpPotentialCoordinates_injective_rounding :
    Function.Injective (glcpPotentialCoordinates (n := n) (d := d)) := by
  intro p q h
  exact Prod.ext (funext fun i ↦ congrFun h (Sum.inl i))
    (Prod.ext (funext fun i ↦ congrFun h (Sum.inr (Sum.inl i)))
      (funext fun i ↦ congrFun h (Sum.inr (Sum.inr i))))

/-- One rounded transition uses the exact dyadic trial from rational inputs and any
strictly feasible rounding meeting the fixed relative tolerance. -/
def IsGlcpRoundedDyadicStep [DecidableEq m] [DecidableEq n] [DecidableEq d]
    (A B : Matrix m n ℝ) (C : Matrix m d ℝ) (q : m → ℝ) (ρ : ℝ) (ν : ℚ)
    (p v : GlcpPotentialPoint n d) : Prop :=
  glcpInteriorStart A B C q v ∧
    ∃ (x : n ⊕ n ⊕ d → ℚ) (g : n ⊕ n ⊕ d → BinaryRational),
      ∃ u : GlcpPotentialPoint n d,
      (∀ i, (x i : ℝ) = glcpPotentialCoordinates p i) ∧
      (∀ i, (g i).value = glcpPotentialProjectedGradient A B C p ρ i) ∧
      (∀ i, glcpPotentialCoordinates u i = (glcpEncodedDyadicStepCoordinates x g ν i : ℝ)) ∧
        GlcpRelativePerturbation (glcpRelativeRoundingTolerance ν (Fintype.card n) (Fintype.card d))
          u v

/-- An accepted large-gradient rounded step retains half the guaranteed descent and
at least one quarter of each input coordinate. -/
theorem IsGlcpRoundedDyadicStep.decrease
    [Nonempty n] [DecidableEq m] [DecidableEq n] [DecidableEq d]
    {A B : Matrix m n ℝ} {C : Matrix m d ℝ} {q : m → ℝ} {ρ : ℝ} {ν : ℚ}
    {p v : GlcpPotentialPoint n d} (hs : IsGlcpRoundedDyadicStep A B C q ρ ν p v)
    (hp : glcpInteriorStart A B C q p) (hν : (ν : ℝ) = (Fintype.card n : ℝ) + ρ)
    (hν₀ : 0 ≤ ν)
    (hG : 1 ≤ ‖(toLp 2 (glcpPotentialProjectedGradient A B C p ρ) :
      EuclideanSpace ℝ (n ⊕ n ⊕ d))‖) :
    glcpPotential ρ v - glcpPotential ρ p ≤ -(1 / (8 * ((ν : ℝ) + 2))) ∧
      ∀ i, glcpPotentialCoordinates p i / 4 ≤ glcpPotentialCoordinates v i := by
  obtain ⟨_, x, g, u, hx, hg, htrial, hrel⟩ := hs
  let κ : ℝ := glcpRelativeRoundingTolerance ν (Fintype.card n) (Fintype.card d)
  let D := (ν : ℝ) + 2
  let M := (ν : ℝ) + (2 * (Fintype.card n : ℝ) + Fintype.card d)
  have hνR : 0 ≤ (ν : ℝ) := by exact_mod_cast hν₀
  have hD : 2 ≤ D := by dsimp only [D]; linarith only [hνR]
  have hD₀ : 0 < D := zero_lt_two.trans_le hD
  have hν' : 0 ≤ (Fintype.card n : ℝ) + ρ := by rwa [← hν]
  have hn : 0 < Fintype.card n := Fintype.card_pos
  have ⟨hκ, hκ', hκM⟩ := glcpRelativeRoundingTolerance_spec (d := Fintype.card d) hn hν₀
  change 2 * κ * M = 1 / (8 * D) at hκM
  obtain ⟨u', hu', hu'feas, hdrop⟩ := glcpEncodedDyadicStep_decrease hp ν hν hν₀ x hx g hg hG
  have heu : u = u' := glcpPotentialCoordinates_injective_rounding
    (funext fun i ↦ (htrial i).trans (hu' i))
  have hu : glcpInteriorStart A B C q u := heu.symm ▸ hu'feas
  have hdu := heu.symm ▸ hdrop
  have hposu := (glcpPotentialCoordinates_pos_iff u).2 hu.2
  have hround := glcpPotential_relativePerturbation_le hposu hκ.le hκ' hν' hrel
  rw [← hν] at hround
  change _ ≤ 2 * κ * M at hround
  rw [hκM] at hround
  constructor
  · have he : 1 / (4 * D) = 2 * (1 / (8 * D)) := by
      field_simp [hD₀.ne']
      norm_num
    change _ ≤ -(1 / (4 * D)) at hdu
    change _ ≤ -(1 / (8 * D))
    linarith only [hdu, hround, he]
  · let w := glcpEncodedSquaredNorm g
    let G := ‖(toLp 2 (glcpPotentialProjectedGradient A B C p ρ) :
      EuclideanSpace ℝ (n ⊕ n ⊕ d))‖
    let L := (2 : ℝ) ^ w.upperSquareRootExponent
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
    intro i
    have hpi := (glcpPotentialCoordinates_pos_iff p).2 hp.2 i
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
      rw [htrial i, glcpEncodedDyadicStepCoordinates, glcpDyadicStepCoordinates_eq, hx i]
      simp only [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast, D, L, w, BinaryRational.value]
    have hlu : glcpPotentialCoordinates p i / 2 ≤ glcpPotentialCoordinates u i := by
      rw [hui]
      have hh := mul_le_mul_of_nonneg_left
        (show 1 / 2 ≤ 1 - (1 / (D * L)) * (g i).value by linarith only [(abs_le.mp ht).2]) hpi.le
      linarith only [hh]
    have hlv : glcpPotentialCoordinates u i / 2 ≤ glcpPotentialCoordinates v i := by
      have hh := mul_le_mul_of_nonneg_right (show 1 / 2 ≤ 1 - κ by linarith only [hκ'])
        (hposu i).le
      have hbound := (hrel.coordinate_bounds i).1
      change (1 - κ) * glcpPotentialCoordinates u i ≤ glcpPotentialCoordinates v i at hbound
      linarith only [hh, hbound]
    linarith only [hlu, hlv]

/-- The rounded iteration budget uses the uniform descent after rounding and the strict
absolute-gap threshold of Equation (9.28). -/
noncomputable def glcpRoundedPotentialIterationBound (p₀ : GlcpPotentialPoint n d)
    (ρ R ε : ℝ) (ν : ℚ) : ℕ :=
  let T := (Fintype.card n : ℝ) * Real.log (Fintype.card n) -
    (Fintype.card d : ℝ) * Real.log R + ρ * Real.log ε
  ⌈(glcpPotential ρ p₀ - T) / (1 / (8 * ((ν : ℝ) + 2)))⌉₊ + 1

/-- The rounded iteration budget has the same dependence on the starting potential,
the additional-coordinate bound and the tolerance as the exact-radius budget. -/
theorem glcpRoundedPotentialIterationBound_le {p₀ : GlcpPotentialPoint n d}
    {ρ R ε σ : ℝ} {ν : ℚ} (hρ : 0 ≤ ρ) (hR : 1 ≤ R) (hε : 0 < ε) (hε' : ε ≤ 1)
    (hσ : 0 ≤ σ) (hν : 0 ≤ ν)
    (hstart : glcpPotential ρ p₀ ≤ (Fintype.card n : ℝ) * Real.log (Fintype.card n) + σ) :
    (glcpRoundedPotentialIterationBound p₀ ρ R ε ν : ℝ) ≤
      2 + 8 * ((ν : ℝ) + 2) * (σ + (Fintype.card d : ℝ) * Real.log R + ρ * Real.log (1 / ε)) := by
  let D := 8 * ((ν : ℝ) + 2)
  let S := σ + (Fintype.card d : ℝ) * Real.log R + ρ * Real.log (1 / ε)
  let B := glcpPotential ρ p₀ - ((Fintype.card n : ℝ) * Real.log (Fintype.card n) -
    (Fintype.card d : ℝ) * Real.log R + ρ * Real.log ε)
  have hνR : 0 ≤ (ν : ℝ) := by exact_mod_cast hν
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hlog := Real.log_nonneg ((one_le_div hε).2 hε')
  have hS : 0 ≤ S := by dsimp only [S]; positivity [Real.log_nonneg hR]
  have hB : B ≤ S := by
    dsimp only [B, S]
    rw [Real.log_div one_ne_zero hε.ne', Real.log_one, zero_sub]
    linarith only [hstart]
  have hh : B / (1 / D) ≤ D * S := by
    rw [div_div_eq_mul_div, div_one, mul_comm B D]
    exact mul_le_mul_of_nonneg_left hB hD
  have hceil : (⌈B / (1 / D)⌉₊ : ℝ) ≤ ⌈D * S⌉₊ := by exact_mod_cast Nat.ceil_mono hh
  have hceil' := Nat.ceil_lt_add_one (mul_nonneg hD hS)
  change ((⌈B / (1 / D)⌉₊ + 1 : ℕ) : ℝ) ≤ 2 + D * S
  push_cast
  linarith only [hceil, hceil']

/-- A sequence performing rounded transitions before either stopping test reaches an exact
absolute-gap or relative KKT certificate within the rounded potential budget. The positive
initial coordinates retain a quarter of their value per transition through that iterate. -/
theorem glcpRoundedDyadicRun_stops [Nonempty n] [DecidableEq m] [DecidableEq n] [DecidableEq d]
    {A B : Matrix m n ℝ} {C : Matrix m d ℝ} {q : m → ℝ}
    {ρ R ε : ℝ} {ν : ℚ} (hρ : 0 < ρ) (hε : 0 < ε)
    (hν : (ν : ℝ) = (Fintype.card n : ℝ) + ρ) (hν₀ : 0 ≤ ν)
    (hparam : let N : ℝ := 2 * Fintype.card n + Fintype.card d
      N + Real.sqrt N ≤ (ν : ℝ) * ε)
    (p : ℕ → GlcpPotentialPoint n d) (hp₀ : glcpInteriorStart A B C q (p 0))
    (hbound : glcpFreeBlockBound A B C q R)
    (hstep : ∀ j, ε ≤ glcpObjective (p j) →
      1 ≤ ‖(toLp 2 (glcpPotentialProjectedGradient A B C (p j) ρ) :
        EuclideanSpace ℝ (n ⊕ n ⊕ d))‖ →
          IsGlcpRoundedDyadicStep A B C q ρ ν (p j) (p (j + 1))) :
    ∃ k ≤ glcpRoundedPotentialIterationBound (p 0) ρ R ε ν,
      glcpInteriorStart A B C q (p k) ∧
      (glcpObjective (p k) < ε ∨
        (‖(toLp 2 (glcpPotentialProjectedGradient A B C (p k) ρ) :
          EuclideanSpace ℝ (n ⊕ n ⊕ d))‖ < 1 ∧
          IsApproxGlcpKKTPoint A B C q (p k) (glcpPotentialMultiplier A B C (p k) ρ) ε)) ∧
      (∀ j < k, ε ≤ glcpObjective (p j) ∧
        1 ≤ ‖(toLp 2 (glcpPotentialProjectedGradient A B C (p j) ρ) :
          EuclideanSpace ℝ (n ⊕ n ⊕ d))‖) ∧
      ∀ j ≤ k, ∀ i,
        glcpPotentialCoordinates (p 0) i / (4 : ℝ) ^ j ≤ glcpPotentialCoordinates (p j) i := by
  let N : ℝ := 2 * Fintype.card n + Fintype.card d
  let Φ := glcpPotential (n := n) (d := d) ρ
  let δ : ℝ := 1 / (8 * ((ν : ℝ) + 2))
  let T := (Fintype.card n : ℝ) * Real.log (Fintype.card n) -
    (Fintype.card d : ℝ) * Real.log R + ρ * Real.log ε
  let K := glcpRoundedPotentialIterationBound (p 0) ρ R ε ν
  let G (j : ℕ) := ‖(toLp 2 (glcpPotentialProjectedGradient A B C (p j) ρ) :
    EuclideanSpace ℝ (n ⊕ n ⊕ d))‖
  let stop (j : ℕ) := glcpObjective (p j) < ε ∨ G j < 1
  have hνR : 0 ≤ (ν : ℝ) := by exact_mod_cast hν₀
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hcontinue {j : ℕ} (hj : ¬ stop j) : ε ≤ glcpObjective (p j) ∧ 1 ≤ G j :=
    ⟨le_of_not_gt (fun h ↦ hj (Or.inl h)), le_of_not_gt (fun h ↦ hj (Or.inr h))⟩
  have hchain (j : ℕ) (hj : ∀ i < j, ¬ stop i) :
      glcpInteriorStart A B C q (p j) ∧ Φ (p j) - Φ (p 0) ≤ -(j : ℝ) * δ ∧
        ∀ i, glcpPotentialCoordinates (p 0) i / (4 : ℝ) ^ j ≤
          glcpPotentialCoordinates (p j) i := by
    induction j with
    | zero => exact ⟨hp₀, by simp, fun i ↦ by simp⟩
    | succ j ih =>
      have hprev := ih (fun i hi ↦ hj i (hi.trans (Nat.lt_succ_self j)))
      have hh := hcontinue (hj j (Nat.lt_succ_self j))
      have hs := hstep j hh.1 hh.2
      obtain ⟨hd, hf⟩ := hs.decrease hprev.1 hν hν₀ hh.2
      refine ⟨hs.1, ?_, fun i ↦ ?_⟩
      · have hi := hprev.2.1
        change Φ (p (j + 1)) - Φ (p j) ≤ -δ at hd
        push_cast
        linarith only [hd, hi]
      · rw [pow_succ, ← div_div]
        exact (div_le_div_of_nonneg_right (hprev.2.2 i) (by norm_num)).trans (hf i)
  have hK : Φ (p 0) - T < (K : ℝ) * δ := by
    apply (div_lt_iff₀ hδ).1
    change _ < ((⌈(Φ (p 0) - T) / δ⌉₊ + 1 : ℕ) : ℝ)
    push_cast
    linarith only [Nat.le_ceil ((Φ (p 0) - T) / δ)]
  have hex : ∃ j ≤ K, stop j := by
    by_contra! hnone
    have hlast := hchain K (fun i hi ↦ hnone i hi.le)
    have hpot : Φ (p K) < T := by linarith only [hK, hlast.2.1]
    have hp := hlast.1
    have hg := glcpObjective_lt_of_potential_lt hρ hε hp.2.1 hp.2.2.1 hp.2.2.2
      (hbound _ hp.1) hpot
    exact hnone K le_rfl (Or.inl hg)
  let H : ∃ j, stop j := ⟨hex.choose, hex.choose_spec.2⟩
  let k := Nat.find H
  have hk : k ≤ K := (Nat.find_min' H hex.choose_spec.2).trans hex.choose_spec.1
  have hmin (j : ℕ) (hj : j < k) : ¬ stop j := Nat.find_min H hj
  have hp := (hchain k hmin).1
  refine ⟨k, hk, hp, ?_, fun j hj ↦ hcontinue (hmin j hj), fun j hj i ↦ ?_⟩
  · rcases Nat.find_spec H with hgap | hsmall
    · exact Or.inl hgap
    · right
      have hweight : 0 < (Fintype.card n : ℝ) + ρ := by positivity
      obtain ⟨hwx, hws, hwz, _, hrel⟩ := lemma_9_22 hp hweight hsmall
      have hfrac : (N + Real.sqrt N) / ((Fintype.card n : ℝ) + ρ) ≤ ε := by
        apply (div_le_iff₀ hweight).2
        rw [← hν, mul_comm]
        exact hparam
      have hΔ := glcpObjective_pos hp.2.1 hp.2.2.1
      have he := hrel.trans_le (mul_le_mul_of_nonneg_right hfrac hΔ.le)
      exact ⟨hsmall, hp.1, fun i ↦ (hwx i).le, fun i ↦ (hws i).le, fun i ↦ (hwz i).le,
        hΔ, (div_le_iff₀ hΔ).2 he.le⟩
  · exact (hchain j (fun i hi ↦ hmin i (hi.trans_le hj))).2.2 i

omit [Fintype n] [Fintype d] in
/-- With encoded positive starting coordinates, the quarter-per-step lower bound gives a
dyadic floor with exponent equal to the starting coordinate width plus twice the step count. -/
theorem glcpRoundedCoordinate_lower_of_encodedStart {p₀ p : GlcpPotentialPoint n d}
    (k : ℕ) (a : n ⊕ n ⊕ d → BinaryRational) (ha : ∀ i, (a i).value = glcpPotentialCoordinates p₀ i)
    (hp₀ : ∀ i, 0 < glcpPotentialCoordinates p₀ i)
    (hfloor : ∀ i, glcpPotentialCoordinates p₀ i / (4 : ℝ) ^ k ≤ glcpPotentialCoordinates p i) :
    ∀ i, ((2 : ℝ) ^ ((a i).bitSize + 2 * k))⁻¹ ≤ glcpPotentialCoordinates p i := by
  intro i
  let t := a i
  have hd : 0 < (t.denominator : ℝ) := by exact_mod_cast t.denominator_pos
  have hval : 0 < t.value := (ha i).symm ▸ hp₀ i
  have hn : (0 : ℝ) < t.numerator := (div_pos_iff_of_pos_right hd).1 hval
  have hz : (0 : ℤ) < t.numerator := by exact_mod_cast hn
  have hnum : (1 : ℝ) ≤ t.numerator := by exact_mod_cast (show (1 : ℤ) ≤ t.numerator by omega)
  have hi : ((2 : ℝ) ^ t.bitSize)⁻¹ ≤ t.value := by
    rw [← one_div]
    exact (one_div_le_one_div_of_le hd t.magnitude_le_pow.2).trans
      (div_le_div_of_nonneg_right hnum hd.le)
  change ((2 : ℝ) ^ (t.bitSize + 2 * k))⁻¹ ≤ _
  rw [pow_add, pow_mul]
  have he : ((2 : ℝ) ^ (2 : ℕ)) = 4 := by norm_num
  rw [he, mul_inv, ← div_eq_mul_inv]
  have hh := div_le_div_of_nonneg_right hi (show 0 ≤ (4 : ℝ) ^ k by positivity)
  rw [show t.value = glcpPotentialCoordinates p₀ i from ha i] at hh
  exact hh.trans (hfloor i)

end Ye
