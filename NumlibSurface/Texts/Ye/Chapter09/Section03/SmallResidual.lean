/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter09.Section03.ProjectedStep

/-!
# Ye, Section 9.3.2: The GLCP small residual certificate

The three normalized slack blocks determine their linearized gap through
the sum of the projected gradient coordinates.
-/

open Matrix WithLp

namespace Ye

variable {m n d : Type*} [Fintype m] [Fintype n] [Fintype d]

omit [Fintype m] [Fintype d] in
/-- The GLCP objective is positive at strictly positive complementary blocks. -/
theorem glcpObjective_pos [Nonempty n] {p : GlcpPotentialPoint n d}
    (hx : ∀ i, 0 < p.1 i) (hs : ∀ i, 0 < p.2.1 i) : 0 < glcpObjective p :=
  Finset.sum_pos (fun i _ ↦ mul_pos (hx i) (hs i)) Finset.univ_nonempty

private theorem linearizedGap_eq_dot (A B : Matrix m n ℝ) (C : Matrix m d ℝ)
    (p : GlcpPotentialPoint n d) (π : m → ℝ) :
    glcpLinearizedGap A B C p π =
      glcpPotentialCoordinates p ⬝ᵥ
        glcpPotentialCoordinates (glcpLinearizedDualSlacks A B C p.1 p.2.1 π) := by
  simp [glcpLinearizedGap, glcpPotentialCoordinates, dotProduct, Fintype.sum_sum_type, add_assoc]

/-- **§9.3.2** of [ye1997interior]. The sum of the GLCP projected gradient
pairs the rescaled primal coordinates with the linearized dual slacks. -/
theorem glcpProjectedGradient_sum [DecidableEq m] [DecidableEq n] [DecidableEq d]
    (A B : Matrix m n ℝ) (C : Matrix m d ℝ) (p : GlcpPotentialPoint n d) (ρ : ℝ)
    (hΔ : glcpObjective p ≠ 0) (hν : (Fintype.card n : ℝ) + ρ ≠ 0) :
    (∑ i, glcpPotentialProjectedGradient A B C p ρ i) =
      ((Fintype.card n : ℝ) + ρ) / glcpObjective p *
        glcpLinearizedGap A B C p (glcpPotentialMultiplier A B C p ρ) -
          ((2 : ℝ) * Fintype.card n + Fintype.card d) := by
  simp only [glcpPotentialProjectedGradient_eq_slacks A B C p ρ hΔ hν, Finset.sum_sub_distrib,
    ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    linearizedGap_eq_dot, dotProduct]
  congr 1
  simp only [Fintype.card_sum, Nat.cast_add]
  ring

omit [Fintype m] [Fintype n] [Fintype d] in
private theorem abs_sum_le_sqrt_card_mul_norm {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    |∑ i, v i| ≤ Real.sqrt (Fintype.card ι : ℝ) * ‖(toLp 2 v : EuclideanSpace ℝ ι)‖ := by
  let e : ι → ℝ := 1
  have he : ‖(toLp 2 e : EuclideanSpace ℝ ι)‖ = Real.sqrt (Fintype.card ι : ℝ) := by
    apply (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [← dotProduct_self_eq_norm_sq, Real.sq_sqrt (by positivity)]
    simp [e, dotProduct]
  have h := abs_real_inner_le_norm (toLp 2 e : EuclideanSpace ℝ ι) (toLp 2 v)
  rw [he, EuclideanSpace.inner_toLp_toLp, star_trivial] at h
  simpa only [e, dotProduct, Pi.one_apply, mul_one] using h

/-- **Lemma 9.22** of [ye1997interior]. A GLCP projected gradient with norm
below one certifies strictly positive dual slacks and two strict bounds
on the linearized primal-dual gap. -/
theorem lemma_9_22 [Nonempty n] [DecidableEq m] [DecidableEq n] [DecidableEq d]
    {A B : Matrix m n ℝ} {C : Matrix m d ℝ} {q : m → ℝ} {p : GlcpPotentialPoint n d} {ρ : ℝ}
    (hp : glcpInteriorStart A B C q p) (hν : 0 < (Fintype.card n : ℝ) + ρ)
    (hsmall : ‖(toLp 2 (glcpPotentialProjectedGradient A B C p ρ) :
      EuclideanSpace ℝ (n ⊕ n ⊕ d))‖ < 1) :
    let N : ℝ := 2 * Fintype.card n + Fintype.card d
    let ν : ℝ := Fintype.card n + ρ
    let Δ := glcpObjective p
    let π := glcpPotentialMultiplier A B C p ρ
    let w := glcpLinearizedDualSlacks A B C p.1 p.2.1 π
    let gap := glcpLinearizedGap A B C p π
    (∀ i, 0 < w.1 i) ∧ (∀ i, 0 < w.2.1 i) ∧ (∀ i, 0 < w.2.2 i) ∧
      (N - Real.sqrt N) / ν * Δ < gap ∧ gap < (N + Real.sqrt N) / ν * Δ := by
  let N : ℝ := 2 * Fintype.card n + Fintype.card d
  let ν : ℝ := Fintype.card n + ρ
  let Δ := glcpObjective p
  let r := glcpPotentialProjectedGradient A B C p ρ
  let π := glcpPotentialMultiplier A B C p ρ
  let w := glcpLinearizedDualSlacks A B C p.1 p.2.1 π
  let gap := glcpLinearizedGap A B C p π
  have hΔ : 0 < Δ := glcpObjective_pos hp.2.1 hp.2.2.1
  have hx := (glcpPotentialCoordinates_pos_iff p).mpr hp.2
  have hw : ∀ i, 0 < glcpPotentialCoordinates w i := by
    intro i
    have hi : |r i| < 1 := (PiLp.norm_apply_le (toLp 2 r) i).trans_lt hsmall
    have he : r i =
        (ν / Δ) * (glcpPotentialCoordinates p i * glcpPotentialCoordinates w i) - 1 :=
      glcpPotentialProjectedGradient_eq_slacks A B C p ρ hΔ.ne' hν.ne' i
    have ht : 0 < (ν / Δ) * glcpPotentialCoordinates p i := mul_pos (div_pos hν hΔ) (hx i)
    have hproduct :
        0 < ((ν / Δ) * glcpPotentialCoordinates p i) * glcpPotentialCoordinates w i := by
      rw [mul_assoc, ← add_eq_of_eq_sub he]
      exact by linarith only [(abs_lt.mp hi).1]
    exact pos_of_mul_pos_right hproduct ht.le
  have hN : 0 < N := by
    have hcard : 0 < (Fintype.card n : ℝ) := by exact_mod_cast Fintype.card_pos
    have hd : 0 ≤ (Fintype.card d : ℝ) := Nat.cast_nonneg _
    dsimp [N]
    linarith
  have hcard : (Fintype.card (n ⊕ n ⊕ d) : ℝ) = N := by
    simp only [N, Fintype.card_sum, Nat.cast_add]
    ring
  have hsum := abs_sum_le_sqrt_card_mul_norm r
  rw [hcard] at hsum
  have habs : |(ν / Δ) * gap - N| < Real.sqrt N := by
    calc
      _ = |∑ i, r i| :=
        congrArg (fun x : ℝ ↦ |x|) (glcpProjectedGradient_sum A B C p ρ hΔ.ne' hν.ne').symm
      _ ≤ Real.sqrt N * ‖(toLp 2 r : EuclideanSpace ℝ (n ⊕ n ⊕ d))‖ := hsum
      _ < Real.sqrt N := by
        simpa only [mul_one] using mul_lt_mul_of_pos_left hsmall (Real.sqrt_pos.2 hN)
  have hscale : (ν / Δ) * gap = gap * ν / Δ := by ring
  have hbounds := abs_lt.mp habs
  have hl : N - Real.sqrt N < gap * ν / Δ := by rw [← hscale]; linarith only [hbounds.1]
  have hu : gap * ν / Δ < N + Real.sqrt N := by rw [← hscale]; linarith only [hbounds.2]
  obtain ⟨h₁, h₂, h₃⟩ := (glcpPotentialCoordinates_pos_iff w).mp hw
  have hν' : 0 < ν := hν
  refine ⟨h₁, h₂, h₃, ?_, ?_⟩
  · change (N - Real.sqrt N) / ν * Δ < gap
    rw [div_mul_eq_mul_div, div_lt_iff₀ hν']
    exact (lt_div_iff₀ hΔ).1 hl
  · change gap < (N + Real.sqrt N) / ν * Δ
    rw [div_mul_eq_mul_div, lt_div_iff₀ hν']
    exact (div_lt_iff₀ hΔ).1 hu

end Ye
