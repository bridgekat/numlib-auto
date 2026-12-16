/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.SpecialFunctions.Log.Bounds
import NumlibSurface.Texts.Ye.Chapter09.Section03.SmallResidual

/-!
# Ye, Section 9.3.1: GLCP potential decrease

The objective is quadratic in the complementary blocks. The logarithmic
objective and coordinate barriers have distinct second-order bounds.
-/

open Matrix WithLp

namespace Ye

variable {m n d : Type*} [Fintype m] [Fintype n] [Fintype d]

omit [Fintype m] in
/-- **§9.3.1** of [ye1997interior]. At a strictly positive triple the potential
is the weighted gap logarithm less the logarithms of all packed coordinates. -/
theorem glcpPotential_eq_packed (ρ : ℝ) (p : GlcpPotentialPoint n d)
    (hx : ∀ i, 0 < p.1 i) (hs : ∀ i, 0 < p.2.1 i) :
    glcpPotential ρ p = ((Fintype.card n : ℝ) + ρ) * Real.log (glcpObjective p) -
      ∑ i, Real.log (glcpPotentialCoordinates p i) := by
  simp only [glcpPotential, lpPrimalDualPotential, glcpObjective, dualAnalyticPotential,
    glcpPotentialCoordinates, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  simp_rw [fun i ↦ Real.log_mul (hx i).ne' (hs i).ne', Finset.sum_add_distrib]
  ring

omit [Fintype m] in
private theorem sumLog_change_le {p p' : GlcpPotentialPoint n d} {α : ℝ}
    {t : n ⊕ n ⊕ d → ℝ} (hp : ∀ i, 0 < glcpPotentialCoordinates p i)
    (ht : ∀ i, glcpPotentialCoordinates p' i = glcpPotentialCoordinates p i * (1 + t i))
    (hα : 0 ≤ α) (hα' : α < 1) (htnorm : ‖(toLp 2 t : EuclideanSpace ℝ (n ⊕ n ⊕ d))‖ ≤ α) :
    (∑ i, Real.log (glcpPotentialCoordinates p i)) -
        (∑ i, Real.log (glcpPotentialCoordinates p' i)) ≤
      -(∑ i, t i) + α ^ 2 / (2 * (1 - α)) := by
  have hcoord (i : n ⊕ n ⊕ d) : |t i| ≤ α := (PiLp.norm_apply_le (toLp 2 t) i).trans htnorm
  have hlog (i : n ⊕ n ⊕ d) : Real.log (glcpPotentialCoordinates p' i) =
      Real.log (glcpPotentialCoordinates p i) + Real.log (1 + t i) := by
    rw [ht i, Real.log_mul (hp i).ne' (show 1 + t i ≠ 0 by
      have hi := (abs_le.mp (hcoord i)).1
      linarith)]
  have hlo : (∑ i, t i) - (∑ i, t i ^ 2) / (2 * (1 - α)) ≤ ∑ i, Real.log (1 + t i) := by
    rw [Finset.sum_div, ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun i _ ↦ Real.sub_sq_div_le_log_one_add_of_abs_le (hcoord i) hα'
  have hsq : (∑ i, t i ^ 2) ≤ α ^ 2 := by
    have he : ‖(toLp 2 t : EuclideanSpace ℝ (n ⊕ n ⊕ d))‖ ^ 2 = ∑ i, t i ^ 2 := by
      simpa only [Real.norm_eq_abs, sq_abs] using
        PiLp.norm_sq_eq_of_L2 (fun _ : n ⊕ n ⊕ d ↦ ℝ) (toLp 2 t)
    rw [← he]
    nlinarith only [mul_nonneg (sub_nonneg.2 htnorm) (add_nonneg hα (norm_nonneg (toLp 2 t)))]
  have hrem := div_le_div_of_nonneg_right hsq (by linarith : 0 ≤ 2 * (1 - α))
  simp only [hlog, Finset.sum_add_distrib]
  linarith only [hlo, hrem]

omit [Fintype m] in
private theorem logObjective_change_le [Nonempty n] {p p' : GlcpPotentialPoint n d}
    {α : ℝ} {t : n ⊕ n ⊕ d → ℝ}
    (hp : ∀ i, 0 < glcpPotentialCoordinates p i)
    (hp' : ∀ i, 0 < glcpPotentialCoordinates p' i)
    (ht : ∀ i, glcpPotentialCoordinates p' i = glcpPotentialCoordinates p i * (1 + t i))
    (hα : 0 ≤ α) (htnorm : ‖(toLp 2 t : EuclideanSpace ℝ (n ⊕ n ⊕ d))‖ ≤ α) :
    Real.log (glcpObjective p') - Real.log (glcpObjective p) ≤
      (∑ i : n, p.1 i * p.2.1 i * (t (Sum.inl i) + t (Sum.inr (Sum.inl i)))) /
        glcpObjective p + α ^ 2 / 2 := by
  let tx : n → ℝ := fun i ↦ t (Sum.inl i)
  let ts : n → ℝ := fun i ↦ t (Sum.inr (Sum.inl i))
  let w : n → ℝ := fun i ↦ p.1 i * p.2.1 i
  let Δ := glcpObjective p
  let Δ' := glcpObjective p'
  have hx := (glcpPotentialCoordinates_pos_iff p).mp hp
  have hx' := (glcpPotentialCoordinates_pos_iff p').mp hp'
  have hΔ : 0 < Δ := glcpObjective_pos hx.1 hx.2.1
  have hΔ' : 0 < Δ' := glcpObjective_pos hx'.1 hx'.2.1
  have he : Δ' = Δ + (∑ i, w i * (tx i + ts i)) + ∑ i, w i * (tx i * ts i) := by
    change (∑ i, p'.1 i * p'.2.1 i) = _
    simp only [show Δ = ∑ i, w i from rfl, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have hxi : p'.1 i = p.1 i * (1 + tx i) := ht (Sum.inl i)
    have hsi : p'.2.1 i = p.2.1 i * (1 + ts i) := ht (Sum.inr (Sum.inl i))
    rw [hxi, hsi]
    dsimp [w]
    ring
  have hnorm : ‖(toLp 2 t : EuclideanSpace ℝ (n ⊕ n ⊕ d))‖ ^ 2 =
      (∑ i : n, tx i ^ 2) + (∑ i : n, ts i ^ 2) + ∑ i : d, t (Sum.inr (Sum.inr i)) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2 (fun _ ↦ ℝ)]
    simp only [Real.norm_eq_abs, sq_abs, Fintype.sum_sum_type, tx, ts]
    ring
  have hsq : ‖(toLp 2 t : EuclideanSpace ℝ (n ⊕ n ⊕ d))‖ ^ 2 ≤ α ^ 2 := by
    nlinarith only [mul_nonneg (sub_nonneg.2 htnorm) (add_nonneg hα (norm_nonneg (toLp 2 t)))]
  have hthird : 0 ≤ ∑ i : d, t (Sum.inr (Sum.inr i)) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hcross (i : n) : tx i * ts i ≤ α ^ 2 / 2 := by
    have hxi : tx i ^ 2 ≤ ∑ j : n, tx j ^ 2 :=
      Finset.single_le_sum (fun j _ ↦ sq_nonneg (tx j)) (Finset.mem_univ i)
    have hsi : ts i ^ 2 ≤ ∑ j : n, ts j ^ 2 :=
      Finset.single_le_sum (fun j _ ↦ sq_nonneg (ts j)) (Finset.mem_univ i)
    nlinarith only [hxi, hsi, hnorm, hsq, hthird, sq_nonneg (tx i - ts i)]
  have hcurv : (∑ i : n, w i * (tx i * ts i)) ≤ Δ * (α ^ 2 / 2) := by
    rw [show Δ = ∑ i, w i from rfl, Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hcross i)
      (mul_nonneg (hx.1 i).le (hx.2.1 i).le)
  have hlog := Real.log_le_sub_one_of_pos (div_pos hΔ' hΔ)
  rw [Real.log_div hΔ'.ne' hΔ.ne'] at hlog
  change _ ≤ (∑ i, w i * (tx i + ts i)) / Δ + α ^ 2 / 2
  apply hlog.trans
  have hb : Δ' ≤ Δ + (∑ i, w i * (tx i + ts i)) + Δ * (α ^ 2 / 2) := by
    rw [he]
    gcongr
  apply sub_le_iff_le_add.mpr
  apply (div_le_iff₀ hΔ).2
  convert hb using 1
  field_simp [hΔ.ne']
  ring

omit [Fintype m] in
private theorem gradient_pairing_eq (ρ : ℝ) (p : GlcpPotentialPoint n d)
    (t : n ⊕ n ⊕ d → ℝ) :
    let ν : ℝ := Fintype.card n + ρ
    glcpPotentialScaledGradient p ρ ⬝ᵥ t =
      ν * ((∑ i : n, p.1 i * p.2.1 i * (t (Sum.inl i) + t (Sum.inr (Sum.inl i)))) /
        glcpObjective p) - ∑ i, t i := by
  -- Expand the gradient blockwise without unfolding its coordinate sums.
  let ν : ℝ := Fintype.card n + ρ
  let Δ := glcpObjective p
  let g := glcpPotentialScaledGradient p ρ
  have hx (i : n) : g (Sum.inl i) = (ν / Δ) * (p.1 i * p.2.1 i) - 1 := rfl
  have hs (i : n) : g (Sum.inr (Sum.inl i)) = (ν / Δ) * (p.2.1 i * p.1 i) - 1 := rfl
  have hz (i : d) : g (Sum.inr (Sum.inr i)) = -1 := by
    change (ν / Δ) * (p.2.2 i * 0) - 1 = _
    ring
  change g ⬝ᵥ t = _
  simp only [dotProduct, Fintype.sum_sum_type, hx, hs, hz, sub_mul, one_mul,
    neg_mul, Finset.sum_sub_distrib, Finset.sum_neg_distrib, mul_add, Finset.sum_add_distrib]
  simp_rw [mul_assoc (ν / Δ), ← Finset.mul_sum]
  have he : (∑ i : n, p.2.1 i * p.1 i * t (Sum.inr (Sum.inl i))) =
      ∑ i : n, p.1 i * p.2.1 i * t (Sum.inr (Sum.inl i)) := by
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [he]
  change _ = ν * (_ / Δ) - _
  ring

/-- **§9.3.1** of [ye1997interior]. The actual GLCP potential update is bounded
by the projected first-order decrease and the two quadratic remainders. -/
theorem glcpPotentialStep_remainder [Nonempty n] [DecidableEq m] [DecidableEq n] [DecidableEq d]
    {A B : Matrix m n ℝ} {C : Matrix m d ℝ} {q : m → ℝ} {p : GlcpPotentialPoint n d} {ρ : ℝ}
    (hp : glcpInteriorStart A B C q p) (hν : 0 ≤ (Fintype.card n : ℝ) + ρ) :
    let ν : ℝ := Fintype.card n + ρ
    let α := glcpPotentialRadius A B C p ρ
    let G := ‖(toLp 2 (glcpPotentialProjectedGradient A B C p ρ) : EuclideanSpace ℝ (n ⊕ n ⊕ d))‖
    glcpPotential ρ (glcpPotentialStep A B C p ρ) - glcpPotential ρ p ≤
      -α * G + α ^ 2 / 2 * (ν + 1 / (1 - α)) := by
  let ν : ℝ := Fintype.card n + ρ
  let α := glcpPotentialRadius A B C p ρ
  let G := ‖(toLp 2 (glcpPotentialProjectedGradient A B C p ρ) : EuclideanSpace ℝ (n ⊕ n ⊕ d))‖
  let t := glcpPotentialScaledStep A B C p ρ
  let p' := glcpPotentialStep A B C p ρ
  let lin := (∑ i : n, p.1 i * p.2.1 i * (t (Sum.inl i) + t (Sum.inr (Sum.inl i)))) /
    glcpObjective p
  have hα := glcpPotentialRadius_mem_Icc A B C p ρ hν
  have hα' : α < 1 := hα.2.trans_lt (by norm_num)
  have hp' := glcpPotentialStep_interior hp hα.1 hα'
  have hx := (glcpPotentialCoordinates_pos_iff p).2 hp.2
  have hx' := (glcpPotentialCoordinates_pos_iff p').2 hp'.2
  have hnorm := glcpPotentialScaledStep_norm_le A B C p ρ hα.1
  have ht (i : n ⊕ n ⊕ d) : glcpPotentialCoordinates p' i =
      glcpPotentialCoordinates p i * (1 + t i) :=
    congrFun (glcpPotentialStep_coordinates A B C p ρ) i
  have hlog : Real.log (glcpObjective p') - Real.log (glcpObjective p) ≤ lin + α ^ 2 / 2 :=
    logObjective_change_le hx hx' ht hα.1 hnorm
  have hbar := sumLog_change_le hx ht hα.1 hα' hnorm
  have hlin : ν * lin - ∑ i, t i = -α * G :=
    (gradient_pairing_eq ρ p t).symm.trans (glcpPotentialScaledStep_pairing A B C p ρ)
  have hterm := mul_le_mul_of_nonneg_left hlog hν
  change glcpPotential ρ p' - glcpPotential ρ p ≤ _
  rw [glcpPotential_eq_packed ρ p' hp'.2.1 hp'.2.2.1,
    glcpPotential_eq_packed ρ p hp.2.1 hp.2.2.1]
  change _ ≤ -α * G + α ^ 2 / 2 * (ν + 1 / (1 - α))
  have hr : α ^ 2 / (2 * (1 - α)) + ν * (α ^ 2 / 2) =
      α ^ 2 / 2 * (ν + 1 / (1 - α)) := by
    field_simp [ne_of_gt (sub_pos.mpr hα')]
    ring
  rw [← hr, ← hlin]
  change ν * Real.log (glcpObjective p') - (∑ i, Real.log (glcpPotentialCoordinates p' i)) -
    (ν * Real.log (glcpObjective p) - ∑ i, Real.log (glcpPotentialCoordinates p i)) ≤ _
  change ν * (Real.log (glcpObjective p') - Real.log (glcpObjective p)) ≤
    ν * (lin + α ^ 2 / 2) at hterm
  linarith only [hterm, hbar]

/-- **Equation (9.29)** of [ye1997interior]. The prescribed radius guarantees
the stated decrease for the actual GLCP potential step. -/
theorem glcpPotentialStep_decrease [Nonempty n] [DecidableEq m] [DecidableEq n] [DecidableEq d]
    {A B : Matrix m n ℝ} {C : Matrix m d ℝ} {q : m → ℝ} {p : GlcpPotentialPoint n d} {ρ : ℝ}
    (hp : glcpInteriorStart A B C q p) (hν : 0 ≤ (Fintype.card n : ℝ) + ρ) :
    let D : ℝ := Fintype.card n + ρ + 2
    let G := ‖(toLp 2 (glcpPotentialProjectedGradient A B C p ρ) : EuclideanSpace ℝ (n ⊕ n ⊕ d))‖
    glcpPotential ρ (glcpPotentialStep A B C p ρ) - glcpPotential ρ p ≤
      -min (G ^ 2 / (2 * D)) (1 / (2 * D)) := by
  let D : ℝ := Fintype.card n + ρ + 2
  let α := glcpPotentialRadius A B C p ρ
  let G := ‖(toLp 2 (glcpPotentialProjectedGradient A B C p ρ) : EuclideanSpace ℝ (n ⊕ n ⊕ d))‖
  have hD : 0 < D := by dsimp [D]; linarith
  have hα := glcpPotentialRadius_mem_Icc A B C p ρ hν
  have hrecip : 1 / (1 - α) ≤ 2 := by
    apply (div_le_iff₀ (by linarith only [hα.2] : 0 < 1 - α)).2
    linarith only [hα.2]
  have hν' : (Fintype.card n : ℝ) + ρ + 1 / (1 - α) ≤ D := by
    dsimp [D]
    linarith
  refine (glcpPotentialStep_remainder hp hν).trans ?_
  change -α * G + α ^ 2 / 2 * ((Fintype.card n : ℝ) + ρ + 1 / (1 - α)) ≤ _
  have hquad := mul_le_mul_of_nonneg_left hν' (by positivity : 0 ≤ α ^ 2 / 2)
  refine (add_le_add_right hquad (-α * G)).trans ?_
  have hdef : α = min (G / D) (1 / D) := rfl
  change -α * G + α ^ 2 / 2 * D ≤ -min (G ^ 2 / (2 * D)) (1 / (2 * D))
  rw [hdef]
  by_cases hG : G ≤ 1
  · rw [min_eq_left (div_le_div_of_nonneg_right hG hD.le)]
    have he : -(G / D) * G + (G / D) ^ 2 / 2 * D = -(G ^ 2 / (2 * D)) := by
      field_simp [hD.ne']
      ring
    rw [he, neg_le_neg_iff]
    exact min_le_left _ _
  · have hG' : 1 ≤ G := le_of_not_ge hG
    rw [min_eq_right (div_le_div_of_nonneg_right hG' hD.le)]
    have hlin := mul_le_mul_of_nonneg_left hG' (show 0 ≤ 1 / D by positivity)
    have he : (1 / D) ^ 2 / 2 * D = 1 / (2 * D) := by field_simp [hD.ne']
    have hrec : 1 / D = 2 * (1 / (2 * D)) := by field_simp [hD.ne']
    rw [he]
    have hmin := min_le_right (G ^ 2 / (2 * D)) (1 / (2 * D))
    linarith only [hlin, hrec, hmin]

end Ye
