/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.ODE.DiscreteGronwall
import NumlibSurface.ElmanSilvesterWathen.Chapter09.NavierStokesFractionalStep

/-! # Fractional-step time stability in the physical mass energy -/

namespace ElmanSilvesterWathen.Chapter09

open Matrix

noncomputable section

variable {n m : Type*} [Fintype n] [Fintype m]

private theorem real_energy_nonneg (Q : Matrix n n ℝ) (hQ : Q.PosSemidef) (x : n → ℝ) :
    0 ≤ x ⬝ᵥ (Q *ᵥ x) := by
  simpa using hQ.dotProduct_mulVec_nonneg x

private theorem real_mass_pairing_comm (Q : Matrix n n ℝ) (hQ : Q.IsHermitian)
    (x y : n → ℝ) : x ⬝ᵥ (Q *ᵥ y) = y ⬝ᵥ (Q *ᵥ x) := by
  have hT : Qᵀ = Q := (conjTranspose_eq_transpose_of_trivial Q).symm.trans hQ.eq
  rw [← dotProduct_transpose_mulVec Q y x, hT]

private theorem real_mass_projection_energy_le (Q : Matrix n n ℝ) (hQ : Q.PosSemidef)
    (x y : n → ℝ) (ho : x ⬝ᵥ (Q *ᵥ (y - x)) = 0) :
    x ⬝ᵥ (Q *ᵥ x) ≤ y ⬝ᵥ (Q *ᵥ y) := by
  let r := y - x
  have h : y = x + r := by unfold r; abel
  rw [h]
  simp only [mulVec_add, dotProduct_add, add_dotProduct]
  have ho' := (real_mass_pairing_comm Q hQ.1 r x).trans ho
  linarith only [ho, ho', real_energy_nonneg Q hQ r]

set_option maxHeartbeats 1800000 in
-- Test the shifted intermediate row and absorb the two dual energy pairings.
/-- The mass-energy estimate for one implicit diffusion row, with the
convection discrepancy and time defect measured in the dual stiffness
seminorm. The bound is independent of the largest stiffness eigenvalue. -/
theorem fractionalStepEnergy_intermediate
    (Q A : Matrix n n ℝ) (hQ : Q.PosSemidef) (hA : A.PosSemidef)
    {k ν L D : ℝ} (hk : 0 < k) (hν : 0 < ν)
    (x y c r : n → ℝ)
    (hrow : navierStokesImplicitDiffusionBlock Q A ν k *ᵥ y = k⁻¹ • (Q *ᵥ x) - c - r)
    (hc : |y ⬝ᵥ c| ≤ L * √(x ⬝ᵥ (Q *ᵥ x)) * √(y ⬝ᵥ (A *ᵥ y)))
    (hr : |y ⬝ᵥ r| ≤ k * D * √(y ⬝ᵥ (A *ᵥ y))) :
    y ⬝ᵥ (Q *ᵥ y) ≤ (1 + k * (2 * L ^ 2 / ν)) * (x ⬝ᵥ (Q *ᵥ x)) +
      k ^ 3 * (2 * D ^ 2 / ν) := by
  let q (z : n → ℝ) := z ⬝ᵥ (Q *ᵥ z)
  let a := y ⬝ᵥ (A *ᵥ y)
  let U := √(q x)
  let V := √a
  let g := L * U + k * D
  have hU : U ^ 2 = q x := Real.sq_sqrt (real_energy_nonneg Q hQ x)
  have hV : V ^ 2 = a := Real.sq_sqrt (real_energy_nonneg A hA y)
  have hpair := congrArg (fun v : n → ℝ => y ⬝ᵥ v) hrow
  have hrow' : k⁻¹ * q y + ν * a = k⁻¹ * (y ⬝ᵥ (Q *ᵥ x)) - y ⬝ᵥ c - y ⬝ᵥ r := by
    simpa only [navierStokesImplicitDiffusionBlock, add_mulVec, smul_mulVec, dotProduct_add,
      dotProduct_sub, dotProduct_smul, smul_eq_mul, q, a] using hpair
  have hscaled := congrArg (fun s : ℝ => k * s) hrow'
  simp only [mul_add, mul_sub, ← mul_assoc, mul_inv_cancel₀ hk.ne', one_mul] at hscaled
  have hx := real_energy_nonneg Q hQ (y - x)
  have hcross : 2 * (y ⬝ᵥ (Q *ᵥ x)) ≤ q y + q x := by
    simp only [mulVec_sub, dotProduct_sub, sub_dotProduct,
      real_mass_pairing_comm Q hQ.1 x y] at hx
    exact (show 2 * (y ⬝ᵥ (Q *ᵥ x)) ≤
      (y ⬝ᵥ (Q *ᵥ y)) + x ⬝ᵥ (Q *ᵥ x) by linarith only [hx])
  have hdual : -(y ⬝ᵥ c) - y ⬝ᵥ r ≤ g * V := by
    change -_ - _ ≤ (L * U + k * D) * V
    rw [add_mul]
    rw [sub_eq_add_neg]
    exact add_le_add ((neg_le_abs (y ⬝ᵥ c)).trans hc) ((neg_le_abs (y ⬝ᵥ r)).trans hr)
  have hyoung : 2 * g * V ≤ ν * a + g ^ 2 / ν := by
    have h : (2 * g * V - ν * a) * ν ≤ g ^ 2 := by
      nlinarith only [sq_nonneg (ν * V - g), congrArg (fun z : ℝ => ν ^ 2 * z) hV]
    exact sub_le_iff_le_add'.mp ((le_div_iff₀ hν).2 h)
  have hg : g ^ 2 / ν ≤ 2 * (L ^ 2 * q x + k ^ 2 * D ^ 2) / ν := by
    apply (div_le_div_iff_of_pos_right hν).2
    dsimp only [g]
    nlinarith only [sq_nonneg (L * U - k * D), congrArg (fun z : ℝ => L ^ 2 * z) hU]
  have hE : q y ≤ q x + k * (2 * (L ^ 2 * q x + k ^ 2 * D ^ 2) / ν) := by
    have h := mul_le_mul_of_nonneg_left (hyoung.trans (add_le_add_right hg _)) hk.le
    have hab := mul_le_mul_of_nonneg_left hdual hk.le
    have ha := mul_nonneg (mul_nonneg hk.le hν.le) (real_energy_nonneg A hA y)
    nlinarith only [hscaled, hcross, h, hab, ha]
  calc
    _ = q y := rfl
    _ ≤ _ := hE.trans_eq (by ring)

variable [DecidableEq n]

set_option maxHeartbeats 2300000 in
-- Shift the comparison intermediate velocity by its physical pressure correction.
/-- A fractional step has a physical mass-energy stability recurrence when
its lagged convection comparison and shifted consistency defect satisfy the
stated dual stiffness bounds. The two corrected velocities can have any
common discrete divergence. -/
theorem fractionalStepEnergy_step
    (Q A : Matrix n n ℝ) (B : Matrix m n ℝ) (hQ : Q.PosDef) (hA : A.PosSemidef)
    {k ν L D : ℝ} (hk : 0 < k) (hν : 0 < ν)
    (u₀ u₁ v s₀ s₁ g c cRef d : n → ℝ) (p pRef : m → ℝ)
    (hv : navierStokesImplicitDiffusionBlock Q A ν k *ᵥ v =
      k⁻¹ • (Q *ᵥ u₀) + g - c)
    (hu : u₁ = v - (k • Q⁻¹) *ᵥ (Bᵀ *ᵥ p))
    (hdiv : B *ᵥ u₁ = B *ᵥ s₁)
    (href : navierStokesImplicitDiffusionBlock Q A ν k *ᵥ s₁ + Bᵀ *ᵥ pRef =
      k⁻¹ • (Q *ᵥ s₀) + g - cRef - d)
    (hc : ∀ y, |y ⬝ᵥ (c - cRef)| ≤ L * √((u₀ - s₀) ⬝ᵥ (Q *ᵥ (u₀ - s₀))) *
      √(y ⬝ᵥ (A *ᵥ y)))
    (hd : ∀ y, |y ⬝ᵥ ((k * ν) • (A *ᵥ (Q⁻¹ *ᵥ (Bᵀ *ᵥ pRef))) - d)| ≤
      k * D * √(y ⬝ᵥ (A *ᵥ y))) :
    (u₁ - s₁) ⬝ᵥ (Q *ᵥ (u₁ - s₁)) ≤
      (1 + k * (2 * L ^ 2 / ν)) * ((u₀ - s₀) ⬝ᵥ (Q *ᵥ (u₀ - s₀))) +
      k ^ 3 * (2 * D ^ 2 / ν) := by
  let F := navierStokesImplicitDiffusionBlock Q A ν k
  let J := Q⁻¹ *ᵥ (Bᵀ *ᵥ pRef)
  let y := v - s₁ - k • J
  let r := (k * ν) • (A *ᵥ J) - d
  let x := u₁ - s₁
  have hQinv (z : n → ℝ) : Q *ᵥ (Q⁻¹ *ᵥ z) = z := by
    rw [mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hQ.isUnit), one_mulVec]
  have hJ : F *ᵥ (k • J) = Bᵀ *ᵥ pRef + (k * ν) • (A *ᵥ J) := by
    have hQJ : Q *ᵥ J = Bᵀ *ᵥ pRef := hQinv _
    simp only [F, navierStokesImplicitDiffusionBlock, add_mulVec, smul_mulVec, mulVec_smul,
      smul_add, smul_smul, mul_inv_cancel₀ hk.ne', one_smul, hQJ]
  have hRef : F *ᵥ s₁ = k⁻¹ • (Q *ᵥ s₀) + g - cRef - d - Bᵀ *ᵥ pRef := by
    rw [← href]
    abel
  have hy : F *ᵥ y = k⁻¹ • (Q *ᵥ (u₀ - s₀)) - (c - cRef) - r := by
    have hv' : F *ᵥ v = k⁻¹ • (Q *ᵥ u₀) + g - c := hv
    dsimp only [y, r]
    rw [mulVec_sub, mulVec_sub, hv', hRef, hJ, mulVec_sub, smul_sub]
    abel
  have hB : B *ᵥ x = 0 := by
    dsimp only [x]
    rw [mulVec_sub, hdiv, sub_self]
  have hq : Q *ᵥ (y - x) = k • (Bᵀ *ᵥ (p - pRef)) := by
    have he : y - x = k • (Q⁻¹ *ᵥ (Bᵀ *ᵥ (p - pRef))) := by
      dsimp only [y, x, J]
      rw [hu, smul_mulVec, mulVec_sub, mulVec_sub, smul_sub]
      abel
    rw [he, mulVec_smul, hQinv]
  have ho : x ⬝ᵥ (Q *ᵥ (y - x)) = 0 := by
    rw [hq, dotProduct_smul, dotProduct_transpose_mulVec, hB, dotProduct_zero, smul_zero]
  exact (real_mass_projection_energy_le Q hQ.posSemidef x y ho).trans
    (fractionalStepEnergy_intermediate Q A hQ.posSemidef hA hk hν (u₀ - s₀) y (c - cRef) r hy
      (hc y) (hd y))

set_option maxHeartbeats 2700000 in
-- Iterate the mass-energy recurrence through the finite time interval.
/-- The actual split steps satisfy a global squared mass-error bound with
constants controlled by the convection and shifted consistency estimates
in the dual stiffness seminorm. If those estimates are uniform in space,
this bound is uniform in space as well. -/
theorem fractionalStepEnergy_global
    (Q A : Matrix n n ℝ) (B : Matrix m n ℝ) (hQ : Q.PosDef) (hA : A.PosSemidef)
    {k ν L D : ℝ} (hk : 0 < k) (hν : 0 < ν) (N : ℕ)
    (u v s g c cRef d : ℕ → n → ℝ) (p pRef : ℕ → m → ℝ)
    (hv : ∀ j < N, navierStokesImplicitDiffusionBlock Q A ν k *ᵥ v j =
      k⁻¹ • (Q *ᵥ u j) + g j - c j)
    (hu : ∀ j < N, u (j + 1) = v j - (k • Q⁻¹) *ᵥ (Bᵀ *ᵥ p j))
    (hdiv : ∀ j < N, B *ᵥ u (j + 1) = B *ᵥ s (j + 1))
    (href : ∀ j < N, navierStokesImplicitDiffusionBlock Q A ν k *ᵥ s (j + 1)
      + Bᵀ *ᵥ pRef j = k⁻¹ • (Q *ᵥ s j) + g j - cRef j - d j)
    (hc : ∀ j < N, ∀ y, |y ⬝ᵥ (c j - cRef j)| ≤ L * √((u j - s j) ⬝ᵥ (Q *ᵥ (u j - s j))) *
      √(y ⬝ᵥ (A *ᵥ y)))
    (hd : ∀ j < N, ∀ y, |y ⬝ᵥ ((k * ν) • (A *ᵥ (Q⁻¹ *ᵥ (Bᵀ *ᵥ pRef j))) - d j)| ≤
      k * D * √(y ⬝ᵥ (A *ᵥ y)))
    {j : ℕ} (hj : j ≤ N) :
    (u j - s j) ⬝ᵥ (Q *ᵥ (u j - s j)) ≤
      ((u 0 - s 0) ⬝ᵥ (Q *ᵥ (u 0 - s 0)) + j * k ^ 3 * (2 * D ^ 2 / ν)) *
        Real.exp (j * k * (2 * L ^ 2 / ν)) := by
  let E (i : ℕ) := (u i - s i) ⬝ᵥ (Q *ᵥ (u i - s i))
  let C := 2 * L ^ 2 / ν
  let R := 2 * D ^ 2 / ν
  have hstep (i : ℕ) (hi : i < N) : E (i + 1) ≤ (1 + k * C) * E i + k ^ 3 * R :=
    fractionalStepEnergy_step Q A B hQ hA hk hν (u i) (u (i + 1)) (v i)
      (s i) (s (i + 1)) (g i) (c i) (cRef i) (d i) (p i) (pRef i)
      (hv i hi) (hu i hi) (hdiv i hi) (href i hi) (hc i hi) (hd i hi)
  have hsum (i : ℕ) (hi : i ≤ N) :
      E i ≤ E 0 + i * k * (k ^ 2 * R) + k * C * ∑ l ∈ Finset.range i, E l := by
    induction i with
    | zero => simp
    | succ i ih =>
      have hi' := ih (by omega)
      have hs := hstep i (by omega)
      rw [Finset.sum_range_succ, Nat.cast_succ]
      linarith only [hi', hs]
  have hE₀ : 0 ≤ E 0 := real_energy_nonneg Q hQ.posSemidef _
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hR : 0 ≤ k ^ 2 * R := by dsimp [R]; positivity
  have h := Gronwall.discrete_sum_const_of_le hE₀ hk.le hR hC hsum hj
  calc
    E j ≤ (E 0 + j * k * (k ^ 2 * R)) * Real.exp (j * k * C) := h
    _ = (E 0 + j * k ^ 3 * R) * Real.exp (j * k * C) := by ring

end

end ElmanSilvesterWathen.Chapter09
