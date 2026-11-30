/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.NumericalAnalysis.LinearAlgebra.Krylov.Preconditioned
import Mathlib.Analysis.Matrix.Order

/-!
# Elman, Silvester and Wathen, Chapter 4: Stationary preconditioning for Stokes

Lemma 4.2 of [elman2014finite] links the energy contraction of a velocity solve to spectral
equivalence. The contraction is uniform in the initial error. In residual coordinates the energy
metric is the inverse of the velocity stiffness matrix. The Rayleigh quotient uses nonzero vectors.
-/

open Matrix Polynomial
open scoped Matrix MatrixOrder InnerProductSpace

namespace ElmanSilvesterWathen.Chapter04

variable {n : Type*} [Fintype n] [DecidableEq n]

local notation "L" => Matrix.toEuclideanLin
local notation "q[" A "," x "]" => x ⬝ᵥ (A *ᵥ x)

private theorem norm_sub_apply_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {T : E →ₗ[ℝ] E} (hT : T.IsSymmetric) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (∀ x, ‖x - T x‖ ≤ ρ * ‖x‖) ↔
      ∀ x, (1 - ρ) * ‖x‖ ^ 2 ≤ ⟪T x, x⟫_ℝ ∧
        ⟪T x, x⟫_ℝ ≤ (1 + ρ) * ‖x‖ ^ 2 := by
  constructor
  · intro h x
    have hc := (abs_real_inner_le_norm (x - T x) x).trans
      (mul_le_mul_of_nonneg_right (h x) (norm_nonneg x))
    rw [inner_sub_left, real_inner_self_eq_norm_sq, mul_assoc, ← pow_two] at hc
    obtain ⟨hl, hu⟩ := abs_le.mp hc
    constructor <;> linarith
  · intro h x
    have hb : T.IsSymmetricBoundedBy (1 - ρ) (1 + ρ) :=
      ⟨hT, fun y => (h y).1, fun y => (h y).2⟩
    have hpoly := hb.norm_aeval_map_apply_le (1 - X) x
    have hs : sSup ((fun t : ℝ => |(1 - X : ℝ[X]).eval t|) ''
        Set.Icc (1 - ρ) (1 + ρ)) ≤ ρ := by
      apply csSup_le ((Set.nonempty_Icc.mpr (by linarith)).image _)
      rintro _ ⟨t, ⟨ht₁, ht₂⟩, rfl⟩
      change |(1 - X : ℝ[X]).eval t| ≤ ρ
      rw [eval_sub, eval_one, eval_X, abs_le]
      constructor <;> linarith
    have hn := hpoly.trans (mul_le_mul_of_nonneg_right hs (norm_nonneg x))
    simpa only [Polynomial.map_sub, Polynomial.map_one, Polynomial.map_X, map_sub, map_one,
      aeval_X, LinearMap.sub_apply, Module.End.one_apply] using hn

/-- The inverse-form version of (4.22). A velocity error has the same
energy norm as its residual in the inverse stiffness metric. -/
theorem lemma_4_2_inverse {A P : Matrix n n ℝ} (hA : A.PosDef) (hP : P.PosDef)
    {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (∀ e : n → ℝ, Real.sqrt (q[A, (1 - P⁻¹ * A) *ᵥ e]) ≤ ρ * Real.sqrt (q[A, e])) ↔
      ∀ r : n → ℝ, (1 - ρ) * q[A⁻¹, r] ≤ q[P⁻¹, r] ∧
        q[P⁻¹, r] ≤ (1 + ρ) * q[A⁻¹, r] := by
  let hInv : Krylov.IsPreconditioner (L A⁻¹) (L A) :=
    ⟨hA.inv.isSymmetricCoercive_toEuclideanLin, toEuclideanLin_nonsing_inv_mul_apply hA.isUnit⟩
  let T := hInv.energyEnd (L A ∘ₗ L P⁻¹)
  have hT : T.IsSymmetric := by
    intro x y
    obtain ⟨u, rfl⟩ := hInv.toEnergy.surjective x
    obtain ⟨v, rfl⟩ := hInv.toEnergy.surjective y
    change ⟪hInv.energyEnd (L A ∘ₗ L P⁻¹) (hInv.toEnergy u), hInv.toEnergy v⟫_ℝ =
      ⟪hInv.toEnergy u, hInv.energyEnd (L A ∘ₗ L P⁻¹) (hInv.toEnergy v)⟫_ℝ
    rw [hInv.inner_energyEnd_left, hInv.inner_energyEnd_right]
    exact hP.inv.isSymmetricCoercive_toEuclideanLin.isSymmetric u v
  let z (e : n → ℝ) := hInv.toEnergy (L A (WithLp.toLp 2 e))
  have hsurj : Function.Surjective z := by
    intro w
    obtain ⟨v, rfl⟩ := hInv.toEnergy.surjective w
    refine ⟨WithLp.ofLp (L A⁻¹ v), ?_⟩
    change hInv.toEnergy (L A (WithLp.toLp 2 (WithLp.ofLp (L A⁻¹ v)))) = hInv.toEnergy v
    rw [WithLp.toLp_ofLp, toEuclideanLin_mul_nonsing_inv_apply hA.isUnit]
  have hnorm (e : n → ℝ) : ‖z e‖ = Real.sqrt (q[A, e]) := by
    have hn := hInv.norm_toEnergy_sq (L A (WithLp.toLp 2 e))
    change ‖z e‖ ^ 2 = _ at hn
    rw [hInv.apply_inv, RCLike.re_to_real, toEuclideanLin_apply,
      EuclideanSpace.inner_toLp_toLp_real, WithLp.ofLp_toLp] at hn
    rw [← hn, Real.sqrt_sq (norm_nonneg _)]
  have hstep (e : n → ℝ) : z ((1 - P⁻¹ * A) *ᵥ e) = z e - T (z e) := by
    simp only [z, T, hInv.energyEnd_apply, LinearMap.comp_apply, ← map_sub]
    rw [← toEuclideanLin_apply, toEuclideanLin_sub_apply, toEuclideanLin_one_apply,
      toEuclideanLin_mul_apply, map_sub]
  have hnorm_iff :
      (∀ e : n → ℝ, Real.sqrt (q[A, (1 - P⁻¹ * A) *ᵥ e]) ≤ ρ * Real.sqrt (q[A, e])) ↔
        ∀ w, ‖w - T w‖ ≤ ρ * ‖w‖ := by
    simp_rw [← hnorm, hstep]
    exact (hsurj.forall (p := fun w => ‖w - T w‖ ≤ ρ * ‖w‖)).symm
  rw [hnorm_iff, norm_sub_apply_iff hT hρ,
    hInv.toEnergy.surjective.forall (p := fun w =>
      (1 - ρ) * ‖w‖ ^ 2 ≤ ⟪T w, w⟫_ℝ ∧ ⟪T w, w⟫_ℝ ≤ (1 + ρ) * ‖w‖ ^ 2)]
  have hinner (M : Matrix n n ℝ) (r : EuclideanSpace ℝ n) :
      ⟪L M r, r⟫_ℝ = q[M, WithLp.ofLp r] := by
    change ⟪WithLp.toLp 2 (M *ᵥ WithLp.ofLp r), WithLp.toLp 2 (WithLp.ofLp r)⟫_ℝ = _
    rw [EuclideanSpace.inner_toLp_toLp_real, dotProduct_comm]
  simp only [T, hInv.norm_toEnergy_sq, hInv.inner_energyEnd_left, RCLike.re_to_real, hinner]
  exact ⟨fun h r => h (WithLp.toLp 2 r), fun h r => h (WithLp.ofLp r)⟩

omit [DecidableEq n] in
private theorem le_iff_form {A B : Matrix n n ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    A ≤ B ↔ ∀ x : n → ℝ, q[A, x] ≤ q[B, x] := by
  rw [Matrix.le_iff, posSemidef_iff_dotProduct_mulVec]
  simp only [hB.sub hA, true_and, star_trivial, sub_mulVec, dotProduct_sub, sub_nonneg]

private theorem inverse_form_ge {A : Matrix n n ℝ} (hA : A.PosDef) (x y : n → ℝ) :
    2 * (x ⬝ᵥ y) - q[A, y] ≤ q[A⁻¹, x] := by
  let z := A⁻¹ *ᵥ x
  have hx : A *ᵥ z = x := by
    rw [mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det A).mp hA.isUnit), one_mulVec]
  have hz : z ᵥ* A = x := by
    calc
      z ᵥ* A = z ᵥ* Aᵀ := congrArg (fun M => z ᵥ* M)
        (isHermitian_iff_isSymm.mp hA.1).eq.symm
      _ = x := by rw [vecMul_transpose, hx]
  have hcross : z ⬝ᵥ (A *ᵥ y) = x ⬝ᵥ y := by rw [dotProduct_mulVec, hz]
  have hn := hA.posSemidef.dotProduct_mulVec_nonneg (y - z)
  simp only [star_trivial, mulVec_sub, hx, sub_dotProduct, dotProduct_sub, hcross] at hn
  rw [dotProduct_comm y x, dotProduct_comm z x] at hn
  change _ ≤ x ⬝ᵥ z
  linarith

private theorem inverse_le_inverse {A B : Matrix n n ℝ} (hA : A.PosDef) (hB : B.PosDef)
    (h : A ≤ B) : B⁻¹ ≤ A⁻¹ := by
  rw [le_iff_form hA.1 hB.1] at h
  rw [le_iff_form hB.inv.1 hA.inv.1]
  intro x
  let y := B⁻¹ *ᵥ x
  have hy : B *ᵥ y = x := by
    rw [mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det B).mp hB.isUnit), one_mulVec]
  calc
    q[B⁻¹, x] = 2 * (x ⬝ᵥ y) - q[B, y] := by
      rw [hy, dotProduct_comm y x]
      change x ⬝ᵥ y = _
      ring
    _ ≤ 2 * (x ⬝ᵥ y) - q[A, y] := sub_le_sub_left (h y) _
    _ ≤ q[A⁻¹, x] := inverse_form_ge hA x y

private theorem inv_le_inv_iff {A B : Matrix n n ℝ} (hA : A.PosDef) (hB : B.PosDef) :
    A⁻¹ ≤ B⁻¹ ↔ B ≤ A := by
  constructor
  · intro h
    have h' := inverse_le_inverse hA.inv hB.inv h
    rwa [nonsing_inv_nonsing_inv _ ((isUnit_iff_isUnit_det A).mp hA.isUnit),
      nonsing_inv_nonsing_inv _ ((isUnit_iff_isUnit_det B).mp hB.isUnit)] at h'
  · exact inverse_le_inverse hB hA

private theorem inv_smul_pos {A : Matrix n n ℝ} (hA : A.PosDef) {c : ℝ} (hc : 0 < c) :
    (c • A)⁻¹ = c⁻¹ • A⁻¹ := by
  apply inv_eq_left_inv
  rw [smul_mul_smul_comm, inv_mul_cancel₀ hc.ne',
    nonsing_inv_mul _ ((isUnit_iff_isUnit_det A).mp hA.isUnit), one_smul]

private theorem inverse_forms_iff {A P : Matrix n n ℝ} (hA : A.PosDef) (hP : P.PosDef)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∀ r : n → ℝ, a * q[A⁻¹, r] ≤ q[P⁻¹, r] ∧ q[P⁻¹, r] ≤ b * q[A⁻¹, r]) ↔
      ∀ v : n → ℝ, a * q[P, v] ≤ q[A, v] ∧ q[A, v] ≤ b * q[P, v] := by
  have hl : (a • A⁻¹ ≤ P⁻¹) ↔ P ≤ a⁻¹ • A := by
    simpa only [inv_smul_pos hA (inv_pos.2 ha), inv_inv] using
      inv_le_inv_iff (hA.smul (inv_pos.2 ha)) hP
  have hu : (P⁻¹ ≤ b • A⁻¹) ↔ b⁻¹ • A ≤ P := by
    simpa only [inv_smul_pos hA (inv_pos.2 hb), inv_inv] using
      inv_le_inv_iff hP (hA.smul (inv_pos.2 hb))
  rw [le_iff_form (hA.inv.smul ha).1 hP.inv.1,
    le_iff_form hP.1 (hA.smul (inv_pos.2 ha)).1] at hl
  rw [le_iff_form hP.inv.1 (hA.inv.smul hb).1,
    le_iff_form (hA.smul (inv_pos.2 hb)).1 hP.1] at hu
  simp only [smul_mulVec, dotProduct_smul, smul_eq_mul, ← div_eq_inv_mul] at hl hu
  simp only [le_div_iff₀ ha, div_le_iff₀ hb, mul_comm (_ : ℝ) a, mul_comm (_ : ℝ) b] at hl hu
  rw [forall_and, forall_and, hl, hu]

/-- **Lemma 4.2** of [elman2014finite]. Uniform one-step contraction in the
velocity stiffness norm is equivalent to both quadratic bounds on the
stiffness form in terms of the preconditioner form. -/
theorem lemma_4_2 {A P : Matrix n n ℝ} (hA : A.PosDef) (hP : P.PosDef)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ₁ : ρ < 1) :
    (∀ e : n → ℝ, Real.sqrt (q[A, (1 - P⁻¹ * A) *ᵥ e]) ≤ ρ * Real.sqrt (q[A, e])) ↔
      ∀ v : n → ℝ, (1 - ρ) * q[P, v] ≤ q[A, v] ∧ q[A, v] ≤ (1 + ρ) * q[P, v] :=
  (lemma_4_2_inverse hA hP hρ).trans
    (inverse_forms_iff hA hP (sub_pos.mpr hρ₁) (by linarith))

/-- The Rayleigh quotient form of Lemma 4.2, with its positive denominator
ensured by the nonzero test vector and the SPD preconditioner. -/
theorem lemma_4_2_rayleigh {A P : Matrix n n ℝ} (hA : A.PosDef) (hP : P.PosDef)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ₁ : ρ < 1) :
    (∀ e : n → ℝ, Real.sqrt (q[A, (1 - P⁻¹ * A) *ᵥ e]) ≤ ρ * Real.sqrt (q[A, e])) ↔
      ∀ v : n → ℝ, v ≠ 0 →
        1 - ρ ≤ q[A, v] / q[P, v] ∧ q[A, v] / q[P, v] ≤ 1 + ρ := by
  rw [lemma_4_2 hA hP hρ hρ₁]
  have hpos (v : n → ℝ) (hv : v ≠ 0) : 0 < q[P, v] := by
    simpa only [star_trivial] using hP.dotProduct_mulVec_pos hv
  constructor
  · intro h v hv
    rw [le_div_iff₀ (hpos v hv), div_le_iff₀ (hpos v hv)]
    exact h v
  · intro h v
    by_cases hv : v = 0
    · simp [hv]
    · simpa only [le_div_iff₀ (hpos v hv), div_le_iff₀ (hpos v hv)] using h v hv

/-- The affine stationary step (4.21) propagates the error by
$I-P^{-1}A$ whenever $Au=f$. -/
theorem stokesStationaryStep_error {A P : Matrix n n ℝ} {u f : n → ℝ}
    (hu : A *ᵥ u = f) (v : n → ℝ) :
    u - ((1 - P⁻¹ * A) *ᵥ v + P⁻¹ *ᵥ f) = (1 - P⁻¹ * A) *ᵥ (u - v) := by
  simp only [sub_mulVec, one_mulVec, ← mulVec_mulVec, mulVec_sub, hu]
  abel

/-- The hypothesis (4.22) for every starting vector in the affine stationary
step is equivalent to the two coefficient inequalities in Lemma 4.2. -/
theorem lemma_4_2_stationary {A P : Matrix n n ℝ} (hA : A.PosDef) (hP : P.PosDef)
    {u f : n → ℝ} (hu : A *ᵥ u = f) {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ₁ : ρ < 1) :
    (∀ v : n → ℝ, Real.sqrt (q[A, u - ((1 - P⁻¹ * A) *ᵥ v + P⁻¹ *ᵥ f)]) ≤
      ρ * Real.sqrt (q[A, u - v])) ↔
      ∀ v : n → ℝ, (1 - ρ) * q[P, v] ≤ q[A, v] ∧ q[A, v] ≤ (1 + ρ) * q[P, v] := by
  simp only [stokesStationaryStep_error hu]
  have hs : Function.Surjective (fun v : n → ℝ => u - v) :=
    fun e => ⟨u - e, sub_sub_cancel _ _⟩
  exact (hs.forall (p := fun e =>
    Real.sqrt (q[A, (1 - P⁻¹ * A) *ᵥ e]) ≤ ρ * Real.sqrt (q[A, e]))).symm.trans
      (lemma_4_2 hA hP hρ hρ₁)

end ElmanSilvesterWathen.Chapter04
