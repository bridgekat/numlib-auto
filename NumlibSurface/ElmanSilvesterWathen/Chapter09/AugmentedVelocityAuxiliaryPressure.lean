/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Krylov.Preconditioned
import NumlibSurface.ElmanSilvesterWathen.Chapter09.AugmentedVelocityRobustGMRES

/-! # Uniform pressure solves for the auxiliary augmented velocity metric -/

namespace ElmanSilvesterWathen.Chapter09

open Matrix
open scoped Matrix InnerProductSpace

noncomputable section

section InverseForms

variable {n : Type*} [Fintype n] [DecidableEq n]

private theorem inverse_energy_of_le {A P : Matrix n n ℝ}
    (hA : A.PosDef) (hP : P.PosDef)
    (h : ∀ x : n → ℝ, x ⬝ᵥ (A *ᵥ x) ≤ x ⬝ᵥ (P *ᵥ x)) (f : n → ℝ) :
    f ⬝ᵥ (P⁻¹ *ᵥ f) ≤ f ⬝ᵥ (A⁻¹ *ᵥ f) := by
  let u := A⁻¹ *ᵥ f
  let v := P⁻¹ *ᵥ f
  have hu : A *ᵥ u = f := mulVec_nonsing_inv_mulVec hA.isUnit f
  have hv : P *ᵥ v = f := mulVec_nonsing_inv_mulVec hP.isUnit f
  have hAu : Aᵀ = A := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hA.isHermitian.eq
  have hsym : u ⬝ᵥ (A *ᵥ v) = v ⬝ᵥ f := by
    rw [← hu, ← dotProduct_transpose_mulVec, hAu]
  have hnon := hA.posSemidef.dotProduct_mulVec_nonneg (v - u)
  simp only [star_trivial, mulVec_sub, dotProduct_sub, sub_dotProduct, hu, hsym] at hnon
  have hcmp := h v
  rw [hv] at hcmp
  rw [dotProduct_comm v f, dotProduct_comm u f] at hnon
  rw [dotProduct_comm v f] at hcmp
  change f ⬝ᵥ v ≤ f ⬝ᵥ u
  linarith only [hnon, hcmp]

/-- A two-sided energy equivalence gives the corresponding inverse
energy equivalence with the two weights interchanged. -/
theorem augmentedVelocity_auxiliaryInverse_bounds {A P : Matrix n n ℝ}
    (hA : A.PosDef) (hP : P.PosDef) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : ∀ x : n → ℝ, a * (x ⬝ᵥ (P *ᵥ x)) ≤ x ⬝ᵥ (A *ᵥ x) ∧
      x ⬝ᵥ (A *ᵥ x) ≤ b * (x ⬝ᵥ (P *ᵥ x))) (f : n → ℝ) :
    a * (f ⬝ᵥ (A⁻¹ *ᵥ f)) ≤ f ⬝ᵥ (P⁻¹ *ᵥ f) ∧
      f ⬝ᵥ (P⁻¹ *ᵥ f) ≤ b * (f ⬝ᵥ (A⁻¹ *ᵥ f)) := by
  have hInv (t : ℝ) (ht : 0 < t) : (t • P)⁻¹ = t⁻¹ • P⁻¹ :=
    Matrix.inv_smul' P (Units.mk0 t ht.ne') ((isUnit_iff_isUnit_det _).mp hP.isUnit)
  have hLo := inverse_energy_of_le (hP.smul ha) hA
    (fun x => by simpa only [smul_mulVec, dotProduct_smul, smul_eq_mul] using (h x).1) f
  have hHi := inverse_energy_of_le hA (hP.smul hb)
    (fun x => by simpa only [smul_mulVec, dotProduct_smul, smul_eq_mul] using (h x).2) f
  simp only [hInv a ha, hInv b hb, smul_mulVec, dotProduct_smul, smul_eq_mul] at hLo hHi
  exact ⟨(le_inv_mul_iff₀ ha).mp hLo, (inv_mul_le_iff₀ hb).mp hHi⟩

end InverseForms

section Pressure

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

omit [DecidableEq m] in
/-- The shifted pressure block in the corrected auxiliary velocity
response is equivalent to the scaled pressure mass. The factors
are uniform in viscosity and augmentation. -/
theorem augmentedVelocity_auxiliaryPressure_bounds {A P : Matrix n n ℝ} {T : Matrix m m ℝ}
    (hA : A.PosDef) (hP : P.PosDef) (hT : T.PosDef) (B : Matrix m n ℝ)
    {a b β τ : ℝ} (ha : 0 < a) (hb : 0 < b) (hτ : 0 ≤ τ)
    (hAP : ∀ x : n → ℝ, a * (x ⬝ᵥ (P *ᵥ x)) ≤ x ⬝ᵥ (A *ᵥ x) ∧
      x ⬝ᵥ (A *ᵥ x) ≤ b * (x ⬝ᵥ (P *ᵥ x)))
    (hB : ∀ q : m → ℝ, β * (q ⬝ᵥ (T *ᵥ q)) ≤ q ⬝ᵥ ((B * A⁻¹ * Bᵀ) *ᵥ q) ∧
      q ⬝ᵥ ((B * A⁻¹ * Bᵀ) *ᵥ q) ≤ q ⬝ᵥ (T *ᵥ q)) :
    let S := T + τ • (B * P⁻¹ * Bᵀ)
    let D := (1 + τ) • T
    S.PosDef ∧ D.PosDef ∧ ∀ q : m → ℝ,
      min 1 (a * β) * (q ⬝ᵥ (D *ᵥ q)) ≤ q ⬝ᵥ (S *ᵥ q) ∧
        q ⬝ᵥ (S *ᵥ q) ≤ max 1 b * (q ⬝ᵥ (D *ᵥ q)) := by
  let G := B * P⁻¹ * Bᵀ
  have hG : G.PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      hP.inv.posSemidef.mul_mul_conjTranspose_same B
  refine ⟨hT.add_posSemidef (hG.smul hτ), hT.smul (by positivity), fun q => ?_⟩
  have hform (H : Matrix n n ℝ) :
      q ⬝ᵥ ((B * H * Bᵀ) *ᵥ q) = (Bᵀ *ᵥ q) ⬝ᵥ (H *ᵥ (Bᵀ *ᵥ q)) := by
    have h := dotProduct_transpose_mulVec Bᵀ q (H *ᵥ (Bᵀ *ᵥ q))
    rw [transpose_transpose, dotProduct_comm (H *ᵥ (Bᵀ *ᵥ q))] at h
    simpa only [mulVec_mulVec, Matrix.mul_assoc] using h
  have hi := augmentedVelocity_auxiliaryInverse_bounds hA hP ha hb hAP (Bᵀ *ᵥ q)
  rw [← hform, ← hform] at hi
  let d := q ⬝ᵥ (T *ᵥ q)
  let s := q ⬝ᵥ (G *ᵥ q)
  have hd : 0 ≤ d := by simpa only [star_trivial, d] using hT.posSemidef.dotProduct_mulVec_nonneg q
  have hs₁ : a * β * d ≤ s := by
    have h := mul_le_mul_of_nonneg_left (hB q).1 ha.le
    have h' : a * β * d ≤ a * (q ⬝ᵥ ((B * A⁻¹ * Bᵀ) *ᵥ q)) := by
      simpa only [mul_assoc] using h
    exact h'.trans hi.1
  have hs₂ : s ≤ b * d := hi.2.trans (mul_le_mul_of_nonneg_left (hB q).2 hb.le)
  change min 1 (a * β) * (q ⬝ᵥ (((1 + τ) • T) *ᵥ q)) ≤ q ⬝ᵥ ((T + τ • G) *ᵥ q) ∧
    q ⬝ᵥ ((T + τ • G) *ᵥ q) ≤ max 1 b * (q ⬝ᵥ (((1 + τ) • T) *ᵥ q))
  simp only [add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
  change min 1 (a * β) * ((1 + τ) * d) ≤ d + τ * s ∧ d + τ * s ≤ max 1 b * ((1 + τ) * d)
  have hd₁ := mul_le_mul_of_nonneg_right (min_le_left (1 : ℝ) (a * β)) hd
  have hd₂ := mul_le_mul_of_nonneg_right (le_max_left (1 : ℝ) b) hd
  have ht₁ := mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_right (min_le_right (1 : ℝ) (a * β)) hd).trans hs₁) hτ
  have ht₂ := mul_le_mul_of_nonneg_left
    (hs₂.trans (mul_le_mul_of_nonneg_right (le_max_right (1 : ℝ) b) hd)) hτ
  constructor <;> nlinarith only [hd₁, hd₂, ht₁, ht₂]

set_option maxHeartbeats 1500000 in
-- Bound the actual PCG iterate in the shifted pressure energy.
/-- The auxiliary pressure solve with the scaled pressure mass as metric
has a PCG rate independent of the shift and of the mesh when the form
constants are common. -/
theorem augmentedVelocity_auxiliaryPressure_pcg {A P : Matrix n n ℝ} {T : Matrix m m ℝ}
    (hA : A.PosDef) (hP : P.PosDef) (hT : T.PosDef) (B : Matrix m n ℝ)
    {a b β τ : ℝ} (ha : 0 < a) (hb : 0 < b) (hβ : 0 < β) (hτ : 0 ≤ τ)
    (hAP : ∀ x : n → ℝ, a * (x ⬝ᵥ (P *ᵥ x)) ≤ x ⬝ᵥ (A *ᵥ x) ∧
      x ⬝ᵥ (A *ᵥ x) ≤ b * (x ⬝ᵥ (P *ᵥ x)))
    (hB : ∀ q : m → ℝ, β * (q ⬝ᵥ (T *ᵥ q)) ≤ q ⬝ᵥ ((B * A⁻¹ * Bᵀ) *ᵥ q) ∧
      q ⬝ᵥ ((B * A⁻¹ * Bᵀ) *ᵥ q) ≤ q ⬝ᵥ (T *ᵥ q))
    (f q₀ q : EuclideanSpace ℝ m) (k : ℕ) :
    let S := T + τ • (B * P⁻¹ * Bᵀ)
    let D := (1 + τ) • T
    S.toEuclideanLin q = f →
    let s := Krylov.PCG.iterate (S.toEuclideanLin) (D⁻¹.toEuclideanLin) f q₀ k
    let κ := max 1 b / min 1 (a * β)
    energyNorm S.toEuclideanLin (q - s.x) ≤
      2 * ((√κ - 1) / (√κ + 1)) ^ k * energyNorm S.toEuclideanLin (q - q₀) := by
  intro S D hq s κ
  obtain ⟨hS, hD, hbound⟩ := augmentedVelocity_auxiliaryPressure_bounds
    hA hP hT B ha hb hτ hAP hB
  have hpos : 0 < min 1 (a * β) := lt_min zero_lt_one (mul_pos ha hβ)
  have hord : min 1 (a * β) ≤ max 1 b := (min_le_left _ _).trans (le_max_left _ _)
  have hform (M : Matrix m m ℝ) (w : EuclideanSpace ℝ m) :
      RCLike.re (⟪M.toEuclideanLin w, w⟫_ℝ) = w.ofLp ⬝ᵥ (M *ᵥ w.ofLp) := by
    rw [RCLike.re_to_real]
    change ⟪WithLp.toLp 2 (M *ᵥ w.ofLp), WithLp.toLp 2 w.ofLp⟫_ℝ = _
    rw [EuclideanSpace.inner_toLp_toLp_real, dotProduct_comm]
  exact Krylov.PCG.energyNorm_error_le (A := S.toEuclideanLin) (Minv := D⁻¹.toEuclideanLin)
    (x₀ := q₀) hD.isPreconditioner_toEuclideanLin
    hS.isSymmetricCoercive_toEuclideanLin.isSymmetric hpos hord
    (fun w => by rw [hform, hform]; exact (hbound w.ofLp).1)
    (fun w => by rw [hform, hform]; exact (hbound w.ofLp).2)
    hq k

end Pressure

end

end ElmanSilvesterWathen.Chapter09
