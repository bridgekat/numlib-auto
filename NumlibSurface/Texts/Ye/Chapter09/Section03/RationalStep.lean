/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter05.Section02.Encoding
import NumlibSurface.Texts.Ye.Chapter09.Section03.Descent

/-!
# Ye, Section 9.3.3: An exact rational normalization of a large-gradient step

The dyadic search uses the encoded squared norm and compares integers. The
rational update assumes that the projected direction and its squared norm
are supplied exactly. The theorem is local to the current encoding.
-/

open Matrix WithLp

namespace Ye

namespace BinaryRational

private theorem upperSquareRootTest_bitSize (w : BinaryRational) :
    w.numerator.natAbs ≤ ((2 : ℕ) ^ w.bitSize) ^ 2 * w.denominator := by
  have hn : w.numerator.natAbs ≤ (2 : ℕ) ^ w.bitSize := by
    exact_mod_cast w.magnitude_le_pow.1
  have h₁ : 1 ≤ (2 : ℕ) ^ w.bitSize := Nat.one_le_pow _ _ (by decide)
  have h₂ : (2 : ℕ) ^ w.bitSize ≤ ((2 : ℕ) ^ w.bitSize) ^ 2 := by
    simpa only [pow_two, mul_one] using Nat.mul_le_mul_left ((2 : ℕ) ^ w.bitSize) h₁
  exact hn.trans (h₂.trans (Nat.le_mul_of_pos_right _ w.denominator_pos))

private theorem upperSquareRootWitness (w : BinaryRational) :
    ∃ e : ℕ, w.numerator.natAbs ≤ ((2 : ℕ) ^ e) ^ 2 * w.denominator :=
  ⟨w.bitSize, upperSquareRootTest_bitSize w⟩

/-- Search the dyadic exponents from zero using only an integer comparison against the
encoded numerator. The search also works for unreduced fractions. -/
def upperSquareRootExponent (w : BinaryRational) : ℕ := Nat.find (upperSquareRootWitness w)

/-- The first accepted exponent lies within the binary width of the input fraction. -/
theorem upperSquareRootExponent_le (w : BinaryRational) :
    w.upperSquareRootExponent ≤ w.bitSize := by
  exact Nat.find_min' _ (upperSquareRootTest_bitSize w)

/-- For an encoded squared norm at least one, the selected dyadic upper bound is at most
twice the norm. -/
theorem upperSquareRootExponent_spec (w : BinaryRational) (hw : 1 ≤ w.value) :
    Real.sqrt w.value ≤ (2 : ℝ) ^ w.upperSquareRootExponent ∧
      (2 : ℝ) ^ w.upperSquareRootExponent ≤ 2 * Real.sqrt w.value := by
  let e := w.upperSquareRootExponent
  have hd : 0 < (w.denominator : ℝ) := by exact_mod_cast w.denominator_pos
  have hnum : 0 ≤ w.numerator := by
    have hh := (le_div_iff₀ hd).1 hw
    exact_mod_cast hd.le.trans (by simpa only [one_mul] using hh :
      (w.denominator : ℝ) ≤ (w.numerator : ℝ))
  have ha : (w.numerator.natAbs : ℝ) = (w.numerator : ℝ) := by
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg hnum]
  have htest (k : ℕ) :
      w.numerator.natAbs ≤ ((2 : ℕ) ^ k) ^ 2 * w.denominator ↔
        w.value ≤ ((2 : ℝ) ^ k) ^ 2 := by
    rw [BinaryRational.value, div_le_iff₀ hd, ← ha]
    exact_mod_cast Iff.rfl
  have hlo : Real.sqrt w.value ≤ (2 : ℝ) ^ e :=
    (Real.sqrt_le_left (by positivity)).2 ((htest e).1 (Nat.find_spec (upperSquareRootWitness w)))
  refine ⟨hlo, ?_⟩
  cases he : e with
  | zero =>
    change (2 : ℝ) ^ e ≤ 2 * Real.sqrt w.value
    have h := Real.sqrt_le_sqrt hw
    rw [Real.sqrt_one] at h
    rw [he, pow_zero]
    linarith only [h]
  | succ k =>
    have hl : k < e := by omega
    have hfail := Nat.find_min (upperSquareRootWitness w) hl
    have hlt : ((2 : ℝ) ^ k) ^ 2 < w.value := lt_of_not_ge (fun h ↦ hfail ((htest k).2 h))
    have hr : (2 : ℝ) ^ k < Real.sqrt w.value := (Real.lt_sqrt (by positivity)).2 hlt
    change (2 : ℝ) ^ e ≤ 2 * Real.sqrt w.value
    rw [he, pow_succ, mul_comm ((2 : ℝ) ^ k)]
    linarith only [hr]

end BinaryRational

variable {m n d : Type*} [Fintype m] [Fintype n] [Fintype d]

/-- Apply a relative displacement to each of the three coordinate blocks. -/
def glcpDampedPotentialPoint (p : GlcpPotentialPoint n d) (v : n ⊕ n ⊕ d → ℝ) :
    GlcpPotentialPoint n d :=
  (fun i ↦ p.1 i * (1 + v (Sum.inl i)), fun i ↦ p.2.1 i * (1 + v (Sum.inr (Sum.inl i))),
    fun i ↦ p.2.2 i * (1 + v (Sum.inr (Sum.inr i))))

omit [Fintype n] [Fintype d] in
private theorem glcpDampedPotentialPoint_coordinates (p : GlcpPotentialPoint n d)
    (v : n ⊕ n ⊕ d → ℝ) (i : n ⊕ n ⊕ d) :
    glcpPotentialCoordinates (glcpDampedPotentialPoint p v) i =
      glcpPotentialCoordinates p i * (1 + v i) := by
  rcases i with i | (i | i) <;> rfl

/-- For rational logarithm weight `ν`, use the reciprocal of the cap scale `ν + 2`
times the dyadic upper bound for the projected-gradient norm. -/
def glcpDyadicStepParameter (ν : ℚ) (w : BinaryRational) : ℚ :=
  1 / ((ν + 2) * (2 : ℚ) ^ w.upperSquareRootExponent)

/-- The rational-coordinate update using the supplied exact projected direction and square. -/
def glcpDyadicStepCoordinates {ι : Type*} (x g : ι → ℚ) (ν : ℚ) (w : BinaryRational) :
    ι → ℚ :=
  fun i ↦ x i * (1 - glcpDyadicStepParameter ν w * g i)

/-- Casting the rational update gives the corresponding real scaled-coordinate update. -/
theorem glcpDyadicStepCoordinates_eq {ι : Type*} (x g : ι → ℚ) (ν : ℚ)
    (w : BinaryRational) (i : ι) :
    (glcpDyadicStepCoordinates x g ν w i : ℝ) =
      (x i : ℝ) * (1 - (1 / (((ν : ℝ) + 2) * (2 : ℝ) ^ w.upperSquareRootExponent)) *
        (g i : ℝ)) := by
  simp only [glcpDyadicStepCoordinates, glcpDyadicStepParameter, Rat.cast_mul, Rat.cast_sub,
    Rat.cast_one, Rat.cast_div, Rat.cast_add, Rat.cast_pow, Rat.cast_ofNat]

omit [Fintype m] in
private theorem glcpDampedPotentialPoint_interior [DecidableEq n] [DecidableEq d]
    {A B : Matrix m n ℝ} {C : Matrix m d ℝ} {q : m → ℝ} {p : GlcpPotentialPoint n d}
    (hp : glcpInteriorStart A B C q p) {v : n ⊕ n ⊕ d → ℝ}
    (hv : glcpPotentialScaledConstraint A B C p *ᵥ v = 0)
    (hn : ‖(toLp 2 v : EuclideanSpace ℝ (n ⊕ n ⊕ d))‖ ≤ 1 / 2) :
    glcpInteriorStart A B C q (glcpDampedPotentialPoint p v) := by
  let p' := glcpDampedPotentialPoint p v
  let F := glcpPotentialConstraint A B C
  let x := glcpPotentialCoordinates p
  have hF (u : GlcpPotentialPoint n d) :
      F *ᵥ glcpPotentialCoordinates u = A *ᵥ u.1 + B *ᵥ u.2.1 + C *ᵥ u.2.2 := by
    ext i
    simp [F, glcpPotentialConstraint, glcpPotentialCoordinates, fromCols, mulVec, dotProduct,
      Fintype.sum_sum_type, add_assoc]
  have hpoint : glcpPotentialCoordinates p' = x + diagonal x *ᵥ v := by
    funext i
    rw [glcpDampedPotentialPoint_coordinates, Pi.add_apply, mulVec_diagonal]
    change x i * (1 + v i) = _
    ring
  have haff : F *ᵥ glcpPotentialCoordinates p' = q := by
    rw [hpoint, mulVec_add, mulVec_mulVec]
    change F *ᵥ glcpPotentialCoordinates p + glcpPotentialScaledConstraint A B C p *ᵥ v = q
    rw [hF, hv, add_zero]
    exact hp.1.1
  have hpos (i : n ⊕ n ⊕ d) : 0 < glcpPotentialCoordinates p' i := by
    rw [glcpDampedPotentialPoint_coordinates]
    have hi := abs_le.mp ((PiLp.norm_apply_le (toLp 2 v) i).trans hn)
    exact mul_pos ((glcpPotentialCoordinates_pos_iff p).2 hp.2 i) (by linarith only [hi.1])
  obtain ⟨hx, hs, hz⟩ := (glcpPotentialCoordinates_pos_iff p').1 hpos
  exact ⟨⟨(hF p').symm ▸ haff, fun i ↦ (hx i).le, fun i ↦ (hs i).le, fun i ↦ (hz i).le⟩,
    hx, hs, hz⟩

omit [Fintype m] in
private theorem glcpDampedPotentialPoint_gradient_pairing (ρ : ℝ) (p : GlcpPotentialPoint n d)
    (v : n ⊕ n ⊕ d → ℝ) :
    let ν : ℝ := Fintype.card n + ρ
    glcpPotentialScaledGradient p ρ ⬝ᵥ v =
      ν * ((∑ i : n, p.1 i * p.2.1 i * (v (Sum.inl i) + v (Sum.inr (Sum.inl i)))) /
        glcpObjective p) - ∑ i, v i := by
  intro ν
  let Δ := glcpObjective p
  let g := glcpPotentialScaledGradient p ρ
  have hx (i : n) : g (Sum.inl i) = (ν / Δ) * (p.1 i * p.2.1 i) - 1 := rfl
  have hs (i : n) : g (Sum.inr (Sum.inl i)) = (ν / Δ) * (p.1 i * p.2.1 i) - 1 := by
    change (ν / Δ) * (p.2.1 i * p.1 i) - 1 = _
    rw [mul_comm (p.2.1 i)]
  have hz (i : d) : g (Sum.inr (Sum.inr i)) = -1 := by
    change (ν / Δ) * (p.2.2 i * 0) - 1 = _
    ring
  change g ⬝ᵥ v = _
  simp only [dotProduct, Fintype.sum_sum_type, hx, hs, hz, sub_mul, one_mul,
    neg_mul, Finset.sum_sub_distrib, Finset.sum_neg_distrib, mul_add, Finset.sum_add_distrib]
  simp_rw [mul_assoc (ν / Δ), ← Finset.mul_sum]
  change _ = ν * (_ / Δ) - _
  ring

omit [Fintype m] in
private theorem glcpDampedPotentialPoint_remainder [Nonempty n]
    {p : GlcpPotentialPoint n d} {ρ : ℝ} {v : n ⊕ n ⊕ d → ℝ}
    (hp : ∀ i, 0 < glcpPotentialCoordinates p i)
    (hν : 0 ≤ (Fintype.card n : ℝ) + ρ)
    (hn : ‖(toLp 2 v : EuclideanSpace ℝ (n ⊕ n ⊕ d))‖ ≤ 1 / 2) :
    glcpPotential ρ (glcpDampedPotentialPoint p v) - glcpPotential ρ p ≤
      glcpPotentialScaledGradient p ρ ⬝ᵥ v +
        ((Fintype.card n : ℝ) + ρ + 2) *
          ‖(toLp 2 v : EuclideanSpace ℝ (n ⊕ n ⊕ d))‖ ^ 2 / 2 := by
  let p' := glcpDampedPotentialPoint p v
  let a := ‖(toLp 2 v : EuclideanSpace ℝ (n ⊕ n ⊕ d))‖
  let ν := (Fintype.card n : ℝ) + ρ
  let Δ := glcpObjective p
  let Δ' := glcpObjective p'
  let vx (i : n) := v (Sum.inl i)
  let vs (i : n) := v (Sum.inr (Sum.inl i))
  let w (i : n) := p.1 i * p.2.1 i
  let lin := ∑ i, w i * (vx i + vs i)
  have hv (i : n ⊕ n ⊕ d) : |v i| ≤ 1 / 2 := (PiLp.norm_apply_le (toLp 2 v) i).trans hn
  have hfac (i : n ⊕ n ⊕ d) : 0 < 1 + v i := by linarith only [(abs_le.mp (hv i)).1]
  have hpp (i : n ⊕ n ⊕ d) : 0 < glcpPotentialCoordinates p' i := by
    rw [glcpDampedPotentialPoint_coordinates]
    exact mul_pos (hp i) (hfac i)
  have hpos := (glcpPotentialCoordinates_pos_iff p).1 hp
  have hpos' := (glcpPotentialCoordinates_pos_iff p').1 hpp
  have hΔ : 0 < Δ := glcpObjective_pos hpos.1 hpos.2.1
  have hΔ' : 0 < Δ' := glcpObjective_pos hpos'.1 hpos'.2.1
  have hsql : (∑ i, v i ^ 2) = a ^ 2 := by
    symm
    simpa only [a, Real.norm_eq_abs, sq_abs] using PiLp.norm_sq_eq_of_L2
      (fun _ : n ⊕ n ⊕ d ↦ ℝ) (toLp 2 v)
  have hbar : (∑ i, Real.log (glcpPotentialCoordinates p i)) -
      (∑ i, Real.log (glcpPotentialCoordinates p' i)) ≤ -(∑ i, v i) + a ^ 2 := by
    have hl (i : n ⊕ n ⊕ d) : Real.log (glcpPotentialCoordinates p' i) =
        Real.log (glcpPotentialCoordinates p i) + Real.log (1 + v i) := by
      rw [glcpDampedPotentialPoint_coordinates, Real.log_mul (hp i).ne' (hfac i).ne']
    have hh (i : n ⊕ n ⊕ d) : v i - v i ^ 2 ≤ Real.log (1 + v i) := by
      have he := Real.sub_sq_div_le_log_one_add_of_abs_le (hv i) (by norm_num : (1 / 2 : ℝ) < 1)
      norm_num at he
      exact sub_le_iff_le_add.mpr he
    have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) ↦ hh i)
    rw [Finset.sum_sub_distrib, hsql] at hsum
    simp only [hl, Finset.sum_add_distrib]
    linarith only [hsum]
  have hcross (i : n) : vx i * vs i ≤ a ^ 2 / 2 := by
    have hx := Finset.single_le_sum (f := fun j : n ↦ vx j ^ 2)
      (fun j _ ↦ sq_nonneg (vx j)) (Finset.mem_univ i)
    have hs := Finset.single_le_sum (f := fun j : n ↦ vs j ^ 2)
      (fun j _ ↦ sq_nonneg (vs j)) (Finset.mem_univ i)
    have hz : 0 ≤ ∑ j : d, v (Sum.inr (Sum.inr j)) ^ 2 :=
      Finset.sum_nonneg fun j _ ↦ sq_nonneg _
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at hsql
    change (∑ j, vx j ^ 2) +
      ((∑ j, vs j ^ 2) + ∑ j : d, v (Sum.inr (Sum.inr j)) ^ 2) = _ at hsql
    nlinarith only [hx, hs, hz, hsql, sq_nonneg (vx i - vs i)]
  have hc : Δ' ≤ Δ + lin + Δ * (a ^ 2 / 2) := by
    change (∑ i, p'.1 i * p'.2.1 i) ≤ (∑ i, w i) + (∑ i, w i * (vx i + vs i)) +
      (∑ i, w i) * (a ^ 2 / 2)
    simp only [Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    have he : p'.1 i * p'.2.1 i = w i + w i * (vx i + vs i) + w i * (vx i * vs i) := by
      change (p.1 i * (1 + vx i)) * (p.2.1 i * (1 + vs i)) = _
      dsimp only [w]
      ring
    rw [he]
    exact add_le_add_right (mul_le_mul_of_nonneg_left (hcross i)
      (mul_nonneg (hpos.1 i).le (hpos.2.1 i).le)) _
  have hlog := Real.log_le_sub_one_of_pos (div_pos hΔ' hΔ)
  rw [Real.log_div hΔ'.ne' hΔ.ne'] at hlog
  have hquot : Δ' / Δ ≤ 1 + lin / Δ + a ^ 2 / 2 := by
    apply (div_le_iff₀ hΔ).2
    convert hc using 1
    field_simp [hΔ.ne']
  have hh : Real.log Δ' - Real.log Δ ≤ lin / Δ + a ^ 2 / 2 := by linarith only [hlog, hquot]
  have hhν := mul_le_mul_of_nonneg_left hh hν
  rw [glcpPotential_eq_packed ρ p' hpos'.1 hpos'.2.1,
    glcpPotential_eq_packed ρ p hpos.1 hpos.2.1, glcpDampedPotentialPoint_gradient_pairing]
  change ν * Real.log Δ' - (∑ i, Real.log (glcpPotentialCoordinates p' i)) -
    (ν * Real.log Δ - (∑ i, Real.log (glcpPotentialCoordinates p i))) ≤
    ν * (lin / Δ) - (∑ i, v i) + (ν + 2) * a ^ 2 / 2
  change ν * (Real.log Δ' - Real.log Δ) ≤ ν * (lin / Δ + a ^ 2 / 2) at hhν
  linarith only [hhν, hbar]

/-- **Corollary 9.25** of [ye1997interior], an exact rational large-gradient step.
For an encoded squared norm at least one and a supplied rational log weight, the
dyadic normalization keeps the iterate interior and gives a uniform decrease. -/
theorem glcpDyadicStep_decrease [Nonempty n] [DecidableEq m] [DecidableEq n] [DecidableEq d]
    {A B : Matrix m n ℝ} {C : Matrix m d ℝ} {q : m → ℝ}
    {p : GlcpPotentialPoint n d} {ρ : ℝ}
    (hp : glcpInteriorStart A B C q p) (ν : ℚ) (hν : (ν : ℝ) = (Fintype.card n : ℝ) + ρ)
    (hν₀ : 0 ≤ ν) (w : BinaryRational)
    (hw : w.value = ‖(toLp 2 (glcpPotentialProjectedGradient A B C p ρ) :
      EuclideanSpace ℝ (n ⊕ n ⊕ d))‖ ^ 2) (hw₁ : 1 ≤ w.value) :
    let g := glcpPotentialProjectedGradient A B C p ρ
    let t := (glcpDyadicStepParameter ν w : ℝ)
    let p' := glcpDampedPotentialPoint p ((-t) • g)
    glcpInteriorStart A B C q p' ∧
      glcpPotential ρ p' - glcpPotential ρ p ≤ -(1 / (4 * ((ν : ℝ) + 2))) := by
  intro g t p'
  let G := ‖(toLp 2 g : EuclideanSpace ℝ (n ⊕ n ⊕ d))‖
  let D := (ν : ℝ) + 2
  let L := (2 : ℝ) ^ w.upperSquareRootExponent
  let a := t * G
  change w.value = G ^ 2 at hw
  have hG₀ : 0 ≤ G := norm_nonneg _
  have hG : 1 ≤ G := by
    have hh : 1 ^ 2 ≤ G ^ 2 := by simpa only [one_pow, ← hw] using hw₁
    exact (sq_le_sq₀ zero_le_one hG₀).1 hh
  have hD : 2 ≤ D := by
    have hh : (0 : ℝ) ≤ ν := by exact_mod_cast hν₀
    dsimp only [D]
    linarith only [hh]
  have hD₀ : 0 < D := by linarith only [hD]
  have hL : 0 < L := by dsimp only [L]; positivity
  have ht : t = 1 / (D * L) := by
    simp only [t, glcpDyadicStepParameter, D, L, Rat.cast_div, Rat.cast_add, Rat.cast_mul,
      Rat.cast_one, Rat.cast_ofNat, Rat.cast_pow]
  have ht₀ : 0 < t := ht.symm ▸ div_pos zero_lt_one (mul_pos hD₀ hL)
  obtain ⟨hlo, hhi⟩ := w.upperSquareRootExponent_spec hw₁
  rw [hw, Real.sqrt_sq hG₀] at hlo hhi
  have haD : a * D = G / L := by
    dsimp only [a]
    rw [ht]
    field_simp [hD₀.ne', hL.ne']
  have ha₁ : 1 / 2 ≤ a * D := by
    rw [haD, le_div_iff₀ hL]
    linarith only [hhi]
  have ha₂ : a * D ≤ 1 := by rw [haD, div_le_one hL]; exact hlo
  have ha₀ : 0 ≤ a := mul_nonneg ht₀.le hG₀
  have ha : a ≤ 1 / 2 := by nlinarith only [ha₂, mul_le_mul_of_nonneg_left hD ha₀]
  have hnorm : ‖(toLp 2 ((-t) • g) : EuclideanSpace ℝ (n ⊕ n ⊕ d))‖ = a := by
    rw [toLp_smul, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg ht₀.le]
  have hker : glcpPotentialScaledConstraint A B C p *ᵥ ((-t) • g) = 0 := by
    rw [mulVec_smul, glcpPotentialProjectedGradient_kernel A B C p ρ, smul_zero]
  refine ⟨glcpDampedPotentialPoint_interior hp hker (hnorm.trans_le ha), ?_⟩
  have hν' : 0 ≤ (Fintype.card n : ℝ) + ρ := by
    rw [← hν]
    exact_mod_cast hν₀
  refine (glcpDampedPotentialPoint_remainder ((glcpPotentialCoordinates_pos_iff p).2 hp.2)
    hν' (hnorm.trans_le ha)).trans ?_
  rw [glcpPotentialProjectedGradient_pairing A B C p ρ hker, dotProduct_smul,
    smul_eq_mul, Matrix.dotProduct_self_eq_norm_sq, hnorm, ← hν]
  change (-t) * G ^ 2 + D * a ^ 2 / 2 ≤ -(1 / (4 * D))
  have hlin : (-t) * G ^ 2 = -a * G := by dsimp only [a]; ring
  have hfirst : -a * G ≤ -a := by nlinarith only [mul_le_mul_of_nonneg_left hG ha₀]
  have hquad : D * a ^ 2 / 2 ≤ a / 2 := by
    nlinarith only [mul_le_mul_of_nonneg_left ha₂ ha₀]
  have hlast : 1 / (4 * D) ≤ a / 2 := by
    apply (div_le_iff₀ (by positivity)).2
    nlinarith only [ha₁]
  linarith only [hlin, hfirst, hquad, hlast]

/-- Compute the squared norm from the supplied direction by clearing its denominators once. -/
def glcpEncodedSquaredNorm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : ι → BinaryRational) : BinaryRational :=
  ⟨∑ i, (BinaryRational.clearedEntry g i) ^ 2, (BinaryRational.rowDenominator g) ^ 2,
    pow_pos (BinaryRational.rowDenominator_pos g) _⟩

/-- The computed encoding represents the squared norm of the supplied rational direction. -/
theorem glcpEncodedSquaredNorm_value {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : ι → BinaryRational) : (glcpEncodedSquaredNorm g).value = ∑ i, (g i).value ^ 2 := by
  have hD : 0 < (BinaryRational.rowDenominator g : ℝ) := by
    exact_mod_cast BinaryRational.rowDenominator_pos g
  simp only [glcpEncodedSquaredNorm, BinaryRational.value, Int.cast_sum, Int.cast_pow,
    Nat.cast_pow, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  rw [BinaryRational.cast_clearedEntry, mul_pow, mul_div_cancel_left₀ _ (pow_ne_zero _ hD.ne')]
  rfl

/-- The squared norm can be stored with width at most four times the total input width,
plus the coordinate dimension and the three fixed encoding bits. -/
theorem glcpEncodedSquaredNorm_bitSize_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : ι → BinaryRational) :
    (glcpEncodedSquaredNorm g).bitSize ≤ 4 * (∑ i, (g i).bitSize) + Fintype.card ι + 3 := by
  let a := glcpEncodedSquaredNorm g
  let W := ∑ i, (g i).bitSize
  let k := Fintype.card ι
  have hs (i : ι) : (BinaryRational.clearedEntry g i : ℝ) ^ 2 ≤ (2 : ℝ) ^ (2 * W) := by
    rw [← sq_abs, mul_comm 2 W, pow_mul]
    exact pow_le_pow_left₀ (abs_nonneg _) (BinaryRational.abs_cast_clearedEntry_le g i) 2
  have hs₀ : 0 ≤ a.numerator := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hn : (a.numerator.natAbs : ℝ) ≤ (2 : ℝ) ^ (k + 2 * W) := by
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg hs₀]
    change ((∑ i, (BinaryRational.clearedEntry g i) ^ 2 : ℤ) : ℝ) ≤ _
    rw [Int.cast_sum]
    simp only [Int.cast_pow, pow_add]
    calc
      _ ≤ ∑ _i : ι, (2 : ℝ) ^ (2 * W) := Finset.sum_le_sum fun i _ ↦ hs i
      _ = (k : ℝ) * (2 : ℝ) ^ (2 * W) := by simp [k, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.lt_two_pow_self.le) (by positivity)
  have hd : (a.denominator : ℝ) ≤ (2 : ℝ) ^ (2 * W) := by
    change (((BinaryRational.rowDenominator g) ^ 2 : ℕ) : ℝ) ≤ _
    rw [Nat.cast_pow, mul_comm 2 W, pow_mul]
    exact pow_le_pow_left₀ (by positivity) (BinaryRational.rowDenominator_le_pow g) 2
  have h (x L : ℕ) (hx : (x : ℝ) ≤ 2 ^ L) : x.log2 ≤ L := by
    rw [Nat.log2_eq_log_two, ← Nat.log_pow Nat.one_lt_two L]
    exact Nat.log_mono_right (by exact_mod_cast hx)
  have h₁ := h _ _ hn
  have h₂ := h _ _ hd
  change a.bitSize ≤ 4 * W + k + 3
  unfold BinaryRational.bitSize
  omega

/-- Compute the exact squared norm, select the dyadic multiplier, and take the rational step. -/
def glcpEncodedDyadicStepCoordinates {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → ℚ) (g : ι → BinaryRational) (ν : ℚ) : ι → ℚ :=
  glcpDyadicStepCoordinates x (fun i ↦ (g i).numerator / ((g i).denominator : ℚ)) ν
    (glcpEncodedSquaredNorm g)

/-- The executable rational-coordinate rule agrees with a strictly feasible real step
and attains the uniform large-gradient decrease when the supplied direction is exact. -/
theorem glcpEncodedDyadicStep_decrease [Nonempty n] [DecidableEq m] [DecidableEq n] [DecidableEq d]
    {A B : Matrix m n ℝ} {C : Matrix m d ℝ} {q : m → ℝ}
    {p : GlcpPotentialPoint n d} {ρ : ℝ} (hp : glcpInteriorStart A B C q p)
    (ν : ℚ) (hν : (ν : ℝ) = (Fintype.card n : ℝ) + ρ) (hν₀ : 0 ≤ ν)
    (x : n ⊕ n ⊕ d → ℚ) (hx : ∀ i, (x i : ℝ) = glcpPotentialCoordinates p i)
    (g : n ⊕ n ⊕ d → BinaryRational)
    (hg : ∀ i, (g i).value = glcpPotentialProjectedGradient A B C p ρ i)
    (hG : 1 ≤ ‖(toLp 2 (glcpPotentialProjectedGradient A B C p ρ) :
      EuclideanSpace ℝ (n ⊕ n ⊕ d))‖) :
    ∃ p', (∀ i, (glcpEncodedDyadicStepCoordinates x g ν i : ℝ) = glcpPotentialCoordinates p' i) ∧
      glcpInteriorStart A B C q p' ∧
      glcpPotential ρ p' - glcpPotential ρ p ≤ -(1 / (4 * ((ν : ℝ) + 2))) := by
  let w := glcpEncodedSquaredNorm g
  have hw : w.value = ‖(toLp 2 (glcpPotentialProjectedGradient A B C p ρ) :
      EuclideanSpace ℝ (n ⊕ n ⊕ d))‖ ^ 2 := by
    rw [glcpEncodedSquaredNorm_value]
    simp_rw [hg]
    simpa only [Real.norm_eq_abs, sq_abs] using (PiLp.norm_sq_eq_of_L2
      (fun _ : n ⊕ n ⊕ d ↦ ℝ) (toLp 2 (glcpPotentialProjectedGradient A B C p ρ))).symm
  have hw₁ : 1 ≤ w.value := by
    rw [hw]
    simpa only [one_pow] using pow_le_pow_left₀ zero_le_one hG 2
  let t := (glcpDyadicStepParameter ν w : ℝ)
  refine ⟨glcpDampedPotentialPoint p ((-t) • glcpPotentialProjectedGradient A B C p ρ), ?_,
    glcpDyadicStep_decrease hp ν hν hν₀ w hw hw₁⟩
  intro i
  unfold glcpEncodedDyadicStepCoordinates
  rw [glcpDyadicStepCoordinates_eq, glcpDampedPotentialPoint_coordinates, hx i]
  have he := hg i
  change ((g i).numerator : ℝ) / ((g i).denominator : ℝ) = _ at he
  simp only [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast, he,
    Pi.smul_apply, smul_eq_mul, neg_mul, ← sub_eq_add_neg]
  simp only [t, w, glcpDyadicStepParameter, Rat.cast_div, Rat.cast_mul, Rat.cast_ofNat,
    Rat.cast_one, Rat.cast_add, Rat.cast_pow]

end Ye
