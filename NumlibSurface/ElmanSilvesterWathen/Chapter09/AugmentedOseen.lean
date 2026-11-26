/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter09.FittedAugmentedStokes

/-!
# Inverse Schur estimates for skew Oseen flow

The viscosity-one Stokes lift is orthogonal in the stiffness energy to its
Oseen correction. Estimating the correction on the divergence kernel gives
the pressure annulus at the inverse-viscosity augmentation in the Chapter 9 discussion.
-/

open Matrix
open scoped Matrix

namespace ElmanSilvesterWathen.Chapter09

noncomputable section

variable {n p : Type*} [Fintype n] [Fintype p] [DecidableEq n] [DecidableEq p]

private abbrev energy {i : Type*} [Fintype i] (D : Matrix i i ℝ) (x : i → ℝ) :=
  Real.sqrt (x ⬝ᵥ (D *ᵥ x))

omit [DecidableEq n] [DecidableEq p] in
private theorem energy_sq {D : Matrix n n ℝ} (hD : D.PosDef) (x : n → ℝ) :
    energy D x ^ 2 = x ⬝ᵥ (D *ᵥ x) :=
  Real.sq_sqrt (by simpa using hD.posSemidef.dotProduct_mulVec_nonneg x)

omit [DecidableEq n] [DecidableEq p] in
private theorem energy_cauchy {A : Matrix n n ℝ} (hA : A.PosDef) (x y : n → ℝ) :
    |x ⬝ᵥ (A *ᵥ y)| ≤ energy A x * energy A y := by
  apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mp
  rw [sq_abs, mul_pow, energy_sq hA, energy_sq hA, pow_two]
  simpa only [star_trivial] using hA.star_dotProduct_mulVec_mul_le x y

omit [DecidableEq n] [DecidableEq p] in
private theorem transpose_pair (B : Matrix p n ℝ) (x : n → ℝ) (q : p → ℝ) :
    x ⬝ᵥ (Bᵀ *ᵥ q) = (B *ᵥ x) ⬝ᵥ q := by
  rw [dotProduct_mulVec, vecMul_transpose]

omit [DecidableEq n] [DecidableEq p] in
private theorem skew_self {N : Matrix n n ℝ} (hN : Nᵀ = -N) (x : n → ℝ) :
    x ⬝ᵥ (N *ᵥ x) = 0 := by
  have he := transpose_pair N x x
  rw [hN, neg_mulVec, dotProduct_neg, dotProduct_comm (N *ᵥ x)] at he
  linarith only [he]

omit [DecidableEq p] in
private theorem unit_of_positive_form {F : Matrix n n ℝ}
    (hF : ∀ x ≠ 0, 0 < x ⬝ᵥ (F *ᵥ x)) : IsUnit F := by
  rw [← mulVec_injective_iff_isUnit, ← coe_mulVecLin, ← LinearMap.ker_eq_bot]
  apply (Submodule.eq_bot_iff _).mpr
  intro x hx
  by_contra hn
  have hp := hF x hn
  change F *ᵥ x = 0 at hx
  simp [hx] at hp

omit [DecidableEq p] in
private theorem oseen_schur_unit {F : Matrix n n ℝ} {B : Matrix p n ℝ}
    [DecidableEq p] (hF : IsUnit F) (hpos : ∀ x ≠ 0, 0 < x ⬝ᵥ (F *ᵥ x))
    (hB : Function.Injective Bᵀ.mulVec) : IsUnit (navierStokesSchurComplement F B 0) := by
  apply unit_of_positive_form
  intro q hq
  let v := F⁻¹ *ᵥ (Bᵀ *ᵥ q)
  have hFv : F *ᵥ v = Bᵀ *ᵥ q := mulVec_nonsing_inv_mulVec hF _
  have hv : v ≠ 0 := by
    intro h
    apply hq
    apply hB
    simpa [h] using hFv.symm
  rw [navierStokesSchurComplement, add_zero, ← mulVec_mulVec, ← mulVec_mulVec]
  change 0 < q ⬝ᵥ (B *ᵥ v)
  rw [dotProduct_comm, ← transpose_pair, ← hFv]
  exact hpos v hv

omit [DecidableEq n] in
private theorem oseen_form {A N : Matrix n n ℝ} {ν : ℝ}
    (hN : Nᵀ = -N) (x : n → ℝ) :
    x ⬝ᵥ ((ν • A + N) *ᵥ x) = ν * (x ⬝ᵥ (A *ᵥ x)) := by
  rw [add_mulVec, dotProduct_add, smul_mulVec, dotProduct_smul, smul_eq_mul, skew_self hN, add_zero]

omit [DecidableEq n] in
private theorem lift_correction_bound {A N : Matrix n n ℝ} {ν K : ℝ}
    (hA : A.PosDef) (hN : Nᵀ = -N) (hν : 0 < ν) (hK : 0 ≤ K)
    (hNbound : ∀ x y, |x ⬝ᵥ (N *ᵥ y)| ≤ K * energy A x * energy A y)
    {v₀ w : n → ℝ} (horth : w ⬝ᵥ (A *ᵥ v₀) = 0)
    (hker : w ⬝ᵥ ((ν • A + N) *ᵥ (v₀ + w)) = 0) :
    energy A w ≤ K / ν * energy A v₀ := by
  rw [mulVec_add, dotProduct_add, oseen_form hN, add_mulVec, dotProduct_add, smul_mulVec,
    dotProduct_smul, horth, smul_zero, zero_add, ← energy_sq hA] at hker
  have hw : 0 ≤ energy A w := Real.sqrt_nonneg _
  have hv₀ : 0 ≤ energy A v₀ := Real.sqrt_nonneg _
  have hle := (neg_le_abs (w ⬝ᵥ (N *ᵥ v₀))).trans (hNbound w v₀)
  have he : ν * energy A w ^ 2 ≤ K * energy A w * energy A v₀ := by
    linarith only [hker, hle]
  rcases hw.eq_or_lt with hz | hw
  · rw [← hz]
    exact mul_nonneg (div_nonneg hK hν.le) hv₀
  · rw [div_mul_eq_mul_div, le_div_iff₀ hν]
    exact (mul_le_mul_iff_right₀ hw).mp (by convert he using 1 <;> ring)

/-- The unaugmented inverse Oseen Schur form is coercive in the inverse
pressure mass. Its bilinear bound uses the energy of the Stokes lift
and the kernel correction, with one quadratic term in the wind constant. -/
theorem oseenInverseSchur_forms {A N : Matrix n n ℝ} {B : Matrix p n ℝ}
    {T : Matrix p p ℝ} {a b ν K : ℝ} (hA : A.PosDef) (hT : T.PosDef)
    (ha : 0 < a) (hb : 0 < b) (hν : 0 < ν) (hK : 0 ≤ K) (hN : Nᵀ = -N)
    (hNbound : ∀ x y, |x ⬝ᵥ (N *ᵥ y)| ≤ K * Real.sqrt (x ⬝ᵥ (A *ᵥ x)) *
      Real.sqrt (y ⬝ᵥ (A *ᵥ y)))
    (hform : ∀ q, a * (q ⬝ᵥ (T *ᵥ q)) ≤
      q ⬝ᵥ (Chapter04.stokesPressureSchur A B 0 *ᵥ q) ∧
      q ⬝ᵥ (Chapter04.stokesPressureSchur A B 0 *ᵥ q) ≤ b * (q ⬝ᵥ (T *ᵥ q))) :
    let F := ν • A + N
    let S := navierStokesSchurComplement F B 0
    IsUnit F ∧ IsUnit S ∧ Function.Injective Bᵀ.mulVec ∧
      (∀ g, (ν / b) * (g ⬝ᵥ (T⁻¹ *ᵥ g)) ≤ g ⬝ᵥ (S⁻¹ *ᵥ g)) ∧
      ∀ h g, |h ⬝ᵥ (S⁻¹ *ᵥ g)| ≤ (ν + K + K ^ 2 / ν) / a *
        Real.sqrt (h ⬝ᵥ (T⁻¹ *ᵥ h)) * Real.sqrt (g ⬝ᵥ (T⁻¹ *ᵥ g)) := by
  let F := ν • A + N
  let S := navierStokesSchurComplement F B 0
  let S₀ := Chapter04.stokesPressureSchur A B 0
  have hS₀ : S₀.PosDef :=
    PosDef.of_dotProduct_mulVec_pos (Chapter04.stokesPressureSchur_posSemidef hA B).1
      (fun q hq => (mul_pos ha (by simpa using hT.dotProduct_mulVec_pos hq)).trans_le
        (hform q).1)
  have hB : Function.Injective Bᵀ.mulVec := by
    intro x y hxy
    apply hS₀.mulVec_injective
    simp only [S₀, Chapter04.stokesPressureSchur, add_zero, ← mulVec_mulVec]
    exact congrArg (fun q => B *ᵥ (A⁻¹ *ᵥ q)) hxy
  have hp (x : n → ℝ) (hx : x ≠ 0) : 0 < x ⬝ᵥ (F *ᵥ x) := by
    rw [show F = _ from rfl, oseen_form hN]
    exact mul_pos hν (by simpa using hA.dotProduct_mulVec_pos hx)
  have hF := unit_of_positive_form hp
  have hS := oseen_schur_unit hF hp hB
  have hInv := (augmentedStokesPressureMass_bounds hA hT ha hb hform zero_lt_one
    (le_refl (0 : ℝ))).2.2.1
  change (∀ q, _ ≤ q ⬝ᵥ ((augmentedNavierStokesSchurComplement (1 • A) B T 0)⁻¹ *ᵥ q) ∧ _) at hInv
  simp only [one_smul, zero_smul, add_zero, augmentedNavierStokesSchurComplement,
    navierStokesSchurComplement, one_div] at hInv
  have hInv' (q : p → ℝ) :
      b⁻¹ * (q ⬝ᵥ (T⁻¹ *ᵥ q)) ≤ q ⬝ᵥ (S₀⁻¹ *ᵥ q) ∧
        q ⬝ᵥ (S₀⁻¹ *ᵥ q) ≤ a⁻¹ * (q ⬝ᵥ (T⁻¹ *ᵥ q)) := by
    simpa only [S₀, Chapter04.stokesPressureSchur, add_zero] using hInv q
  let v₀ (g : p → ℝ) := A⁻¹ *ᵥ (Bᵀ *ᵥ (S₀⁻¹ *ᵥ g))
  let v (g : p → ℝ) := F⁻¹ *ᵥ (Bᵀ *ᵥ (S⁻¹ *ᵥ g))
  let w (g : p → ℝ) := v g - v₀ g
  have hv₀ (g : p → ℝ) : A *ᵥ v₀ g = Bᵀ *ᵥ (S₀⁻¹ *ᵥ g) :=
    mulVec_nonsing_inv_mulVec hA.isUnit _
  have hv (g : p → ℝ) : F *ᵥ v g = Bᵀ *ᵥ (S⁻¹ *ᵥ g) :=
    mulVec_nonsing_inv_mulVec hF _
  have hBv₀ (g : p → ℝ) : B *ᵥ v₀ g = g := by
    simpa only [v₀, S₀, Chapter04.stokesPressureSchur, add_zero, ← mulVec_mulVec] using
      mulVec_nonsing_inv_mulVec hS₀.isUnit g
  have hBv (g : p → ℝ) : B *ᵥ v g = g := by
    simpa only [v, S, navierStokesSchurComplement, add_zero, ← mulVec_mulVec] using
      mulVec_nonsing_inv_mulVec hS g
  have hBw (g : p → ℝ) : B *ᵥ w g = 0 := by
    simp only [w, mulVec_sub, hBv, hBv₀, sub_self]
  have hsum (g : p → ℝ) : v₀ g + w g = v g := by simp [w]
  have horth (h g : p → ℝ) : w h ⬝ᵥ (A *ᵥ v₀ g) = 0 := by
    rw [hv₀, transpose_pair, hBw, zero_dotProduct]
  have horth' (h g : p → ℝ) : v₀ h ⬝ᵥ (A *ᵥ w g) = 0 := by
    have he := transpose_pair A (w g) (v₀ h)
    rw [hA.isHermitian.isSymm.eq, dotProduct_comm (A *ᵥ w g), horth] at he
    exact he.symm
  have hkernel (g : p → ℝ) : w g ⬝ᵥ (F *ᵥ (v₀ g + w g)) = 0 := by
    rw [hsum, hv, transpose_pair, hBw, zero_dotProduct]
  have hw (g : p → ℝ) : energy A (w g) ≤ K / ν * energy A (v₀ g) :=
    lift_correction_bound hA hN hν hK hNbound (horth g g) (hkernel g)
  have hE₀ (g : p → ℝ) : v₀ g ⬝ᵥ (A *ᵥ v₀ g) = g ⬝ᵥ (S₀⁻¹ *ᵥ g) := by
    rw [hv₀, transpose_pair, hBv₀]
  have hE (h g : p → ℝ) :
      h ⬝ᵥ (S⁻¹ *ᵥ g) = v₀ h ⬝ᵥ (F *ᵥ v g) := by
    rw [hv, transpose_pair, hBv₀]
  refine ⟨hF, hS, hB, fun g => ?_, fun h g => ?_⟩
  · have he : g ⬝ᵥ (S⁻¹ *ᵥ g) = ν * (v g ⬝ᵥ (A *ᵥ v g)) := by
      rw [← oseen_form hN (ν := ν), ← show F = ν • A + N from rfl, hv,
        transpose_pair, hBv]
    have hvge : g ⬝ᵥ (S₀⁻¹ *ᵥ g) ≤ v g ⬝ᵥ (A *ᵥ v g) := by
      rw [← hsum, mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct,
        horth, horth', add_zero, zero_add, hE₀]
      exact le_add_of_nonneg_right (by
        simpa only [star_trivial] using hA.posSemidef.dotProduct_mulVec_nonneg (w g))
    rw [he, div_eq_mul_inv, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((hInv' g).1.trans hvge) hν.le
  · have hpair :
        h ⬝ᵥ (S⁻¹ *ᵥ g) =
          ν * (v₀ h ⬝ᵥ (A *ᵥ v₀ g)) + v₀ h ⬝ᵥ (N *ᵥ v₀ g) +
            v₀ h ⬝ᵥ (N *ᵥ w g) := by
      rw [hE, ← hsum g, mulVec_add, dotProduct_add]
      simp only [F, add_mulVec, dotProduct_add, smul_mulVec, dotProduct_smul, smul_eq_mul,
        horth', mul_zero, zero_add]
    have hterm := mul_le_mul_of_nonneg_left (hw g)
      (mul_nonneg hK (Real.sqrt_nonneg (v₀ h ⬝ᵥ (A *ᵥ v₀ h))))
    have ht (q : p → ℝ) :
        energy A (v₀ q) ≤ Real.sqrt a⁻¹ * energy T⁻¹ q := by
      rw [← Real.sqrt_mul (inv_nonneg.mpr ha.le)]
      exact Real.sqrt_le_sqrt (by rw [hE₀]; exact (hInv' q).2)
    have hcoef : 0 ≤ ν + K + K ^ 2 / ν := by positivity
    rw [hpair]
    calc
      _ ≤ (|ν * (v₀ h ⬝ᵥ (A *ᵥ v₀ g))| + |v₀ h ⬝ᵥ (N *ᵥ v₀ g)|) +
          |v₀ h ⬝ᵥ (N *ᵥ w g)| :=
        (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
      _ ≤ (ν * (energy A (v₀ h) * energy A (v₀ g)) +
          K * energy A (v₀ h) * energy A (v₀ g)) +
            K * energy A (v₀ h) * (K / ν * energy A (v₀ g)) := by
        rw [abs_mul, abs_of_pos hν]
        exact add_le_add (add_le_add
          (mul_le_mul_of_nonneg_left (energy_cauchy hA _ _) hν.le)
          (hNbound _ _)) ((hNbound _ _).trans hterm)
      _ = (ν + K + K ^ 2 / ν) * (energy A (v₀ h) * energy A (v₀ g)) := by ring
      _ ≤ (ν + K + K ^ 2 / ν) *
          ((Real.sqrt a⁻¹ * energy T⁻¹ h) * (Real.sqrt a⁻¹ * energy T⁻¹ g)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul (ht h) (ht g) (Real.sqrt_nonneg _)
          (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))) hcoef
      _ = _ := by
        rw [show (Real.sqrt a⁻¹ * energy T⁻¹ h) * (Real.sqrt a⁻¹ * energy T⁻¹ g) =
          (Real.sqrt a⁻¹) ^ 2 * (energy T⁻¹ h * energy T⁻¹ g) by ring,
          Real.sq_sqrt (inv_nonneg.mpr ha.le)]
        ring

omit [DecidableEq p] in
private theorem energy_map_bound {D L : Matrix p p ℝ} {c : ℝ} (hD : D.PosDef)
    (hc : 0 ≤ c) (hupper : ∀ x y,
      |x ⬝ᵥ (D *ᵥ (L *ᵥ y))| ≤ c * energy D x * energy D y) (x : p → ℝ) :
    energy D (L *ᵥ x) ≤ c * energy D x := by
  have h := (le_abs_self _).trans (hupper (L *ᵥ x) x)
  rw [← energy_sq hD] at h
  rcases (Real.sqrt_nonneg ((L *ᵥ x) ⬝ᵥ (D *ᵥ (L *ᵥ x)))).eq_or_lt with he | he
  · change 0 = energy D (L *ᵥ x) at he
    rw [← he]
    exact mul_nonneg hc (Real.sqrt_nonneg _)
  · apply (mul_le_mul_iff_right₀ he).mp
    convert h using 1 <;> ring

private theorem spectrum_of_real_weighted_bounds {D L : Matrix p p ℝ} {d c : ℝ}
    (hD : D.PosDef) (hc : 0 ≤ c)
    (hlower : ∀ x, d * (x ⬝ᵥ (D *ᵥ x)) ≤ x ⬝ᵥ (D *ᵥ (L *ᵥ x)))
    (hupper : ∀ x y, |x ⬝ᵥ (D *ᵥ (L *ᵥ y))| ≤ c * energy D x * energy D y)
    {z : ℂ} (hz : z ∈ spectrum ℂ (complexify L)) : d ≤ z.re ∧ ‖z‖ ≤ c := by
  classical
  obtain ⟨v, hv, he⟩ := (mem_spectrum_iff_exists_mulVec_eq_smul (complexify L) z).mp hz
  let x : p → ℝ := fun i => (v i).re
  let y : p → ℝ := fun i => (v i).im
  have hx : L *ᵥ x = z.re • x - z.im • y := by
    funext i
    simpa [x, y, Matrix.mulVec, Matrix.complexify, dotProduct, Complex.re_sum, Complex.mul_re]
      using congrArg Complex.re (congrFun he i)
  have hy : L *ᵥ y = z.im • x + z.re • y := by
    funext i
    simpa [x, y, Matrix.mulVec, Matrix.complexify, dotProduct, Complex.im_sum, Complex.mul_im,
      add_comm] using congrArg Complex.im (congrFun he i)
  have hsym : y ⬝ᵥ (D *ᵥ x) = x ⬝ᵥ (D *ᵥ y) := by
    rw [← dotProduct_comm (D *ᵥ y) x, ← transpose_pair, hD.isHermitian.isSymm.eq]
  have hpos : 0 < (x ⬝ᵥ (D *ᵥ x)) + (y ⬝ᵥ (D *ᵥ y)) := by
    have hnonneg (u : p → ℝ) : 0 ≤ u ⬝ᵥ (D *ᵥ u) := by
      simpa using hD.posSemidef.dotProduct_mulVec_nonneg u
    by_cases h : x = 0
    · apply add_pos_of_nonneg_of_pos (hnonneg x)
      have hne : y ≠ 0 := by
        intro hy₀
        apply hv
        funext i
        exact Complex.ext (congrFun h i) (congrFun hy₀ i)
      simpa using hD.dotProduct_mulVec_pos hne
    · exact add_pos_of_pos_of_nonneg (by simpa using hD.dotProduct_mulVec_pos h) (hnonneg y)
  constructor
  · have hf := add_le_add (hlower x) (hlower y)
    rw [hx, hy] at hf
    simp only [mulVec_sub, mulVec_add, mulVec_smul, dotProduct_sub, dotProduct_add,
      dotProduct_smul, smul_eq_mul, hsym] at hf
    apply le_of_mul_le_mul_right _ hpos
    linarith only [hf]
  · have hq (u : p → ℝ) : (L *ᵥ u) ⬝ᵥ (D *ᵥ (L *ᵥ u)) ≤ c ^ 2 * (u ⬝ᵥ (D *ᵥ u)) := by
      have h := (sq_le_sq₀ (Real.sqrt_nonneg _)
        (mul_nonneg hc (Real.sqrt_nonneg _))).mpr (energy_map_bound hD hc hupper u)
      rwa [mul_pow, energy_sq hD, energy_sq hD] at h
    have hf := add_le_add (hq x) (hq y)
    rw [hx, hy] at hf
    simp only [mulVec_sub, mulVec_add, mulVec_smul, sub_dotProduct, add_dotProduct, smul_dotProduct,
      dotProduct_sub, dotProduct_add, dotProduct_smul, smul_eq_mul, hsym] at hf
    apply (sq_le_sq₀ (norm_nonneg z) hc).mp
    apply le_of_mul_le_mul_right _ hpos
    rw [Complex.sq_norm, Complex.normSq_apply]
    linarith only [hf]

/-- The inverse-viscosity augmentation gives an annulus uniform in viscosity
for a fixed energy bound on the skew transport. The upper radius is the
upper Stokes comparison constant b, provided it is at least one. -/
theorem augmentedOseen_tunedPressureSpectrum_annulus {A N : Matrix n n ℝ} {B : Matrix p n ℝ}
    {T : Matrix p p ℝ} {a b ν K : ℝ} (hA : A.PosDef) (hT : T.PosDef)
    (ha : 0 < a) (hb : 1 ≤ b) (hν : 0 < ν) (hK : 0 ≤ K) (hN : Nᵀ = -N)
    (hNbound : ∀ x y, |x ⬝ᵥ (N *ᵥ y)| ≤ K * Real.sqrt (x ⬝ᵥ (A *ᵥ x)) *
      Real.sqrt (y ⬝ᵥ (A *ᵥ y)))
    (hform : ∀ q, a * (q ⬝ᵥ (T *ᵥ q)) ≤
      q ⬝ᵥ (Chapter04.stokesPressureSchur A B 0 *ᵥ q) ∧
      q ⬝ᵥ (Chapter04.stokesPressureSchur A B 0 *ᵥ q) ≤ b * (q ⬝ᵥ (T *ᵥ q))) :
    let F := ν • A + N
    let Sa := augmentedNavierStokesSchurComplement F B T ν⁻¹
    ∀ μ ∈ spectrum ℂ (complexify (augmentedNavierStokesInverseMassModel T ν ν⁻¹ * Sa)),
      (1 + (1 + K + K ^ 2) / a)⁻¹ ≤ ‖μ‖ ∧ ‖μ‖ ≤ b := by
  let F := ν • A + N
  let S := navierStokesSchurComplement F B 0
  let G := F + ν⁻¹ • (Bᵀ * T⁻¹ * B)
  let Sa := augmentedNavierStokesSchurComplement F B T ν⁻¹
  let c := (ν + K + K ^ 2 / ν) / a
  have hb₀ : 0 < b := zero_lt_one.trans_le hb
  obtain ⟨hF, hS, hB, hlo, hup⟩ := oseenInverseSchur_forms hA hT ha hb₀ hν hK hN hNbound hform
  change IsUnit F at hF
  change IsUnit S at hS
  have hpos (x : n → ℝ) (hx : x ≠ 0) : 0 < x ⬝ᵥ (G *ᵥ x) := by
    have hp : 0 < ν * (x ⬝ᵥ (A *ᵥ x)) :=
      mul_pos hν (by simpa using hA.dotProduct_mulVec_pos hx)
    have hpsd : (Bᵀ * T⁻¹ * B).PosSemidef := by
      simpa only [conjTranspose_eq_transpose_of_trivial] using
        hT.inv.posSemidef.conjTranspose_mul_mul_same B
    change 0 < x ⬝ᵥ (((ν • A + N) + ν⁻¹ • (Bᵀ * T⁻¹ * B)) *ᵥ x)
    rw [add_mulVec, dotProduct_add, oseen_form hN, smul_mulVec, dotProduct_smul, smul_eq_mul]
    exact add_pos_of_pos_of_nonneg hp (mul_nonneg (inv_nonneg.mpr hν.le)
      (by simpa using hpsd.dotProduct_mulVec_nonneg x))
  have hG := unit_of_positive_form hpos
  have hSa : IsUnit Sa := oseen_schur_unit hG hpos hB
  have hcancel (q : p → ℝ) : T⁻¹ *ᵥ (T *ᵥ q) = q :=
    nonsing_inv_mulVec_mulVec hT.isUnit q
  have hnorm (q : p → ℝ) : energy T⁻¹ (T *ᵥ q) = energy T q := by
    change Real.sqrt ((T *ᵥ q) ⬝ᵥ (T⁻¹ *ᵥ (T *ᵥ q))) = _
    rw [hcancel, dotProduct_comm]
  have hpair (x y : p → ℝ) :
      x ⬝ᵥ (T *ᵥ ((S⁻¹ * T) *ᵥ y)) = (T *ᵥ x) ⬝ᵥ (S⁻¹ *ᵥ (T *ᵥ y)) := by
    rw [← mulVec_mulVec, ← transpose_pair, hT.isHermitian.isSymm.eq]
  have hσ (z : ℂ) (hz : z ∈ spectrum ℂ (complexify (S⁻¹ * T))) :
      ν / b ≤ z.re ∧ ‖z‖ ≤ c := by
    refine spectrum_of_real_weighted_bounds hT (by dsimp only [c]; positivity) ?_ ?_ hz
    · intro x
      rw [hpair]
      simpa only [hcancel, dotProduct_comm (T *ᵥ x)] using hlo (T *ᵥ x)
    · intro x y
      rw [hpair, ← hnorm x, ← hnorm y]
      exact hup (T *ᵥ x) (T *ᵥ y)
  apply augmentedNavierStokes_tunedPressureSpectrum_annulus_of_massComparison
    F B T hν hb (by positivity : 0 ≤ (1 + K + K ^ 2) / a) hF hG hT.isUnit hS hSa
  intro z hz
  obtain ⟨hre, habs⟩ := hσ z hz
  refine ⟨hre, habs.trans ?_⟩
  have hsum : 1 ≤ ν + ν⁻¹ := by
    by_cases h : 1 ≤ ν
    · exact h.trans (le_add_of_nonneg_right (inv_nonneg.mpr hν.le))
    · exact ((one_le_inv₀ hν).mpr (le_of_not_ge h)).trans (le_add_of_nonneg_left hν.le)
  have hnum : ν + K + K ^ 2 / ν ≤ (1 + K + K ^ 2) * (ν + ν⁻¹) := by
    have h₁ := mul_le_mul_of_nonneg_left hsum hK
    have h₂ : K ^ 2 * ν⁻¹ ≤ K ^ 2 * (ν + ν⁻¹) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hν.le) (sq_nonneg _)
    have h₃ : ν ≤ ν + ν⁻¹ := le_add_of_nonneg_right (inv_nonneg.mpr hν.le)
    simp only [mul_one] at h₁
    rw [div_eq_mul_inv]
    linarith only [h₁, h₂, h₃]
  dsimp only [c]
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right hnum ha.le

end

end ElmanSilvesterWathen.Chapter09
