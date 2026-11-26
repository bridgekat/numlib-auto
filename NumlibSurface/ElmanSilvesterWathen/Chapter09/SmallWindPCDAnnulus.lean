/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter01.RectangleLipschitzGeometry
import NumlibSurface.ElmanSilvesterWathen.Chapter08.FittedStabilizedLinearization
import NumlibSurface.ElmanSilvesterWathen.Chapter09.FittedEnclosedPCDPressure

/-!
# PCD spectral bounds for small pressure winds

A Stokes Schur comparison in the pressure mass and velocity estimates in the stiffness metric
give two-sided norm bounds for the mass-scaled Oseen Schur operator. These bounds combine
with the enclosed pressure transport estimate to give a conditional case of Theorem 9.9
of [elman2014finite].

## Deviations from the source

* **Theorem 9.9** (reading). The annulus here uses the pressure Poincaré inequality
  with constant $C_p$, the smallness condition $C_p\|w\|_\infty < ν$, and the explicit
  velocity continuity and Stokes Schur estimates. The pressure operators act on one
  conforming mean-zero pressure carrier in the fitted specialization.
-/

namespace ElmanSilvesterWathen.Chapter09

open Matrix

noncomputable section

local macro "energy" ppSpace A:term:max ppSpace x:term:max : term =>
  `($x ⬝ᵥ ($A *ᵥ $x))

local macro "enorm" ppSpace A:term:max ppSpace x:term:max : term =>
  `(√(energy $A $x))

private theorem energy_nonneg {i : Type*} [Fintype i] {A : Matrix i i ℝ}
    (hA : A.PosDef) (x : i → ℝ) : 0 ≤ energy A x := by
  simpa only [star_trivial] using hA.posSemidef.dotProduct_mulVec_nonneg x

private theorem energy_pos {i : Type*} [Fintype i] {A : Matrix i i ℝ}
    (hA : A.PosDef) {x : i → ℝ} (hx : x ≠ 0) : 0 < energy A x := by
  simpa only [star_trivial] using hA.dotProduct_mulVec_pos hx

private theorem energyNorm_sq {i : Type*} [Fintype i] {A : Matrix i i ℝ}
    (hA : A.PosDef) (x : i → ℝ) : enorm A x ^ 2 = energy A x :=
  Real.sq_sqrt (energy_nonneg hA x)

private theorem stiffness_cauchySchwarz {i : Type*} [Fintype i] {A : Matrix i i ℝ}
    (hA : A.PosDef) (x y : i → ℝ) :
    x ⬝ᵥ (A *ᵥ y) ≤ enorm A x * enorm A y := by
  refine (le_abs_self _).trans ?_
  apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mp
  rw [sq_abs, mul_pow, energyNorm_sq hA, energyNorm_sq hA, pow_two]
  simpa only [star_trivial] using hA.star_dotProduct_mulVec_mul_le x y

variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]

omit [DecidableEq n] [DecidableEq m] in
private theorem divergence_pair (B : Matrix m n ℝ) (p : m → ℝ) (u : n → ℝ) :
    p ⬝ᵥ (B *ᵥ u) = (Bᵀ *ᵥ p) ⬝ᵥ u := by
  rw [dotProduct_mulVec]
  conv_lhs => rw [← show Bᵀᵀ = B from transpose_transpose B, vecMul_transpose]

omit [Fintype m] [DecidableEq m] in
private theorem velocity_isUnit {A F : Matrix n n ℝ} (hA : A.PosDef)
    {η : ℝ} (hη : 0 < η) (hcoer : ∀ u, η * energy A u ≤ energy F u) : IsUnit F := by
  apply isUnit_of_posDef_hermitianPart
  apply (posDef_hermitianPart_iff_forall_dotProduct_mulVec_pos F).mpr
  intro u hu
  simpa only [RCLike.re_to_real, star_trivial] using
    (mul_pos hη (energy_pos hA hu)).trans_le (hcoer u)

omit [Fintype m] [DecidableEq m] in
private theorem velocity_inverse_energyNorm_le {A F : Matrix n n ℝ} (hA : A.PosDef)
    {η L : ℝ} (hη : 0 < η) (hL : 0 < L)
    (hcoer : ∀ u, η * energy A u ≤ energy F u)
    (hcont : ∀ u v, (v ⬝ᵥ (F *ᵥ u)) ^ 2 ≤ L ^ 2 * energy A u * energy A v)
    (b : n → ℝ) : enorm A (F⁻¹ *ᵥ b) ≤ η⁻¹ * enorm A (A⁻¹ *ᵥ b) := by
  let u := F⁻¹ *ᵥ b
  let v := A⁻¹ *ᵥ b
  have hu : F *ᵥ u = b := mulVec_nonsing_inv_mulVec (velocity_isUnit hA hη hcoer) b
  have hv : A *ᵥ v = b := mulVec_nonsing_inv_mulVec hA.isUnit b
  have hb := (Chapter08.accretiveVelocityInverse_comparison hA hη hL hcoer hcont b).2
  have h₁ : η * energy A u ≤ energy F⁻¹ b := by
    simpa only [hu, dotProduct_comm u b, u] using hcoer u
  have h₂ : energy A⁻¹ b = energy A v := by
    change b ⬝ᵥ v = _
    rw [hv, dotProduct_comm]
  have h := h₁.trans (hb.trans_eq (congrArg (η⁻¹ * ·) h₂))
  change enorm A u ≤ η⁻¹ * enorm A v
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
  rw [mul_pow, energyNorm_sq hA, energyNorm_sq hA, inv_pow, inv_mul_eq_div,
    le_div_iff₀ (sq_pos_of_pos hη)]
  calc
    energy A u * η ^ 2 = η * (η * energy A u) := by ring
    _ ≤ η * (η⁻¹ * energy A v) := mul_le_mul_of_nonneg_left h hη.le
    _ = energy A v := by rw [← mul_assoc, mul_inv_cancel₀ hη.ne', one_mul]

/-- The pressure mass norm of the mass-scaled Oseen Schur action is bounded above
and below by the velocity estimates and the Stokes Schur comparison. -/
theorem accretiveSchur_massNorm_bounds {A F : Matrix n n ℝ} {Q : Matrix m m ℝ}
    (hA : A.PosDef) (hQ : Q.PosDef) (B : Matrix m n ℝ)
    {η L γ Γ : ℝ} (hη : 0 < η) (hL : 0 < L) (hΓ : 0 ≤ Γ)
    (hcoer : ∀ u, η * energy A u ≤ energy F u)
    (hcont : ∀ u v, (v ⬝ᵥ (F *ᵥ u)) ^ 2 ≤ L ^ 2 * energy A u * energy A v)
    (hS : ∀ p, γ ^ 2 * energy Q p ≤ energy (Chapter03.stokesPressureSchur A B) p ∧
      energy (Chapter03.stokesPressureSchur A B) p ≤ Γ ^ 2 * energy Q p)
    (p : m → ℝ) :
    let S := Q⁻¹ * Chapter03.stokesPressureSchur F B
    (η * γ ^ 2 / L ^ 2) * enorm Q p ≤ enorm Q (S *ᵥ p) ∧
      enorm Q (S *ᵥ p) ≤ (Γ ^ 2 / η) * enorm Q p := by
  intro S
  let z := S *ᵥ p
  have hz : Q *ᵥ z = Chapter03.stokesPressureSchur F B *ᵥ p := by
    dsimp only [z, S]
    rw [← mulVec_mulVec, mulVec_nonsing_inv_mulVec hQ.isUnit]
  have hSchur (q : m → ℝ) :
      enorm A (A⁻¹ *ᵥ (Bᵀ *ᵥ q)) ≤ Γ * enorm Q q := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [mul_pow, energyNorm_sq hA, energyNorm_sq hQ,
      mulVec_nonsing_inv_mulVec hA.isUnit, dotProduct_comm,
      ← Chapter03.stokesPressureSchur_quadratic]
    exact (hS q).2
  constructor
  · by_cases hp : p = 0
    · simp [hp]
    have hp' : 0 < enorm Q p := Real.sqrt_pos.2 (energy_pos hQ hp)
    apply le_of_mul_le_mul_right _ hp'
    calc
      (η * γ ^ 2 / L ^ 2 * enorm Q p) * enorm Q p =
          (η / L ^ 2) * (γ ^ 2 * energy Q p) := by
        rw [mul_assoc, ← pow_two, energyNorm_sq hQ]
        ring
      _ ≤ (η / L ^ 2) * energy (Chapter03.stokesPressureSchur A B) p :=
        mul_le_mul_of_nonneg_left (hS p).1 (by positivity)
      _ ≤ p ⬝ᵥ (Q *ᵥ z) := by
        rw [hz, Chapter03.stokesPressureSchur_quadratic,
          Chapter03.stokesPressureSchur_quadratic]
        exact (Chapter08.accretiveVelocityInverse_comparison hA hη hL hcoer hcont _).1
      _ ≤ enorm Q z * enorm Q p := (stiffness_cauchySchwarz hQ p z).trans_eq (mul_comm _ _)
  · change enorm Q z ≤ _
    by_cases hz0 : z = 0
    · simp only [hz0, mulVec_zero, dotProduct_zero, Real.sqrt_zero]
      positivity
    have hz' : 0 < enorm Q z := Real.sqrt_pos.2 (energy_pos hQ hz0)
    apply le_of_mul_le_mul_right _ hz'
    let u := F⁻¹ *ᵥ (Bᵀ *ᵥ p)
    let v := A⁻¹ *ᵥ (Bᵀ *ᵥ z)
    have hu : enorm A u ≤ η⁻¹ * (Γ * enorm Q p) :=
      (velocity_inverse_energyNorm_le hA hη hL hcoer hcont _).trans
        (mul_le_mul_of_nonneg_left (hSchur p) (inv_nonneg.mpr hη.le))
    have hv : enorm A v ≤ Γ * enorm Q z := hSchur z
    calc
      enorm Q z * enorm Q z = u ⬝ᵥ (A *ᵥ v) := by
        rw [← pow_two, energyNorm_sq hQ, hz, mulVec_nonsing_inv_mulVec hA.isUnit,
          Chapter03.stokesPressureSchur, ← mulVec_mulVec, ← mulVec_mulVec, divergence_pair,
          dotProduct_comm]
      _ ≤ enorm A u * enorm A v := stiffness_cauchySchwarz hA u v
      _ ≤ (η⁻¹ * (Γ * enorm Q p)) * (Γ * enorm Q z) :=
        mul_le_mul hu hv (Real.sqrt_nonneg _) (by positivity)
      _ = (Γ ^ 2 / η * enorm Q p) * enorm Q z := by ring

omit [Fintype n] [DecidableEq n] in
/-- Real lower and upper operator norm bounds in an SPD mass metric bound the
moduli of all eigenvalues, including the nonreal ones. -/
theorem spectrum_annulus_of_massNorm_bounds {Q M : Matrix m m ℝ}
    (hQ : Q.PosDef) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hM : ∀ x, a * enorm Q x ≤ enorm Q (M *ᵥ x) ∧
      enorm Q (M *ᵥ x) ≤ b * enorm Q x)
    {μ : ℂ} (hμ : μ ∈ spectrum ℂ (complexify M)) : a ≤ ‖μ‖ ∧ ‖μ‖ ≤ b := by
  obtain ⟨z, hz, hMz⟩ := (mem_spectrum_iff_exists_mulVec_eq_smul _ _).mp hμ
  let x : m → ℝ := fun i => (z i).re
  let y : m → ℝ := fun i => (z i).im
  have hx : M *ᵥ x = μ.re • x - μ.im • y := by
    ext i
    have h := congrArg (fun w : m → ℂ => (w i).re) hMz
    simpa [x, y, mulVec, dotProduct, Complex.re_sum, Complex.mul_re, smul_eq_mul] using h
  have hy : M *ᵥ y = μ.im • x + μ.re • y := by
    ext i
    have h := congrArg (fun w : m → ℂ => (w i).im) hMz
    simpa [x, y, mulVec, dotProduct, Complex.im_sum, Complex.mul_im, smul_eq_mul, add_comm] using h
  have henergy : energy Q (M *ᵥ x) + energy Q (M *ᵥ y) =
      ‖μ‖ ^ 2 * (energy Q x + energy Q y) := by
    rw [hx, hy, Complex.sq_norm, Complex.normSq_apply]
    simp only [mulVec_sub, mulVec_add, mulVec_smul, sub_dotProduct, add_dotProduct,
      dotProduct_sub, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    ring
  have hpos : 0 < energy Q x + energy Q y := by
    by_cases hx0 : x = 0
    · have hy0 : y ≠ 0 := by
        intro h
        apply hz
        funext i
        apply Complex.ext
        · simpa only [Pi.zero_apply, x, Complex.zero_re] using congrFun hx0 i
        · simpa only [Pi.zero_apply, y, Complex.zero_im] using congrFun h i
      exact add_pos_of_nonneg_of_pos (energy_nonneg hQ x) (energy_pos hQ hy0)
    · exact add_pos_of_pos_of_nonneg (energy_pos hQ hx0) (energy_nonneg hQ y)
  have hs (v : m → ℝ) :
      a ^ 2 * energy Q v ≤ energy Q (M *ᵥ v) ∧
        energy Q (M *ᵥ v) ≤ b ^ 2 * energy Q v := by
    constructor
    · have h := (sq_le_sq₀ (mul_nonneg ha (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)).2 (hM v).1
      simpa only [mul_pow, energyNorm_sq hQ] using h
    · have h := (sq_le_sq₀ (Real.sqrt_nonneg _) (mul_nonneg hb (Real.sqrt_nonneg _))).2 (hM v).2
      simpa only [mul_pow, energyNorm_sq hQ] using h
  constructor
  · apply (sq_le_sq₀ ha (norm_nonneg _)).mp
    apply le_of_mul_le_mul_right _ hpos
    rw [mul_add, ← henergy]
    exact add_le_add (hs x).1 (hs y).1
  · apply (sq_le_sq₀ (norm_nonneg _) hb).mp
    apply le_of_mul_le_mul_right _ hpos
    rw [← henergy, mul_add]
    exact add_le_add (hs x).2 (hs y).2

section PCD

variable {A F : Matrix n n ℝ} {Q : Matrix m m ℝ} (hA : A.PosDef) (hQ : Q.PosDef)
  (B : Matrix m n ℝ) {η L γ Γ : ℝ} (hη : 0 < η) (hL : 0 < L) (hΓ : 0 ≤ Γ)
  (hcoer : ∀ u, η * energy A u ≤ energy F u)
  (hcont : ∀ u v, (v ⬝ᵥ (F *ᵥ u)) ^ 2 ≤ L ^ 2 * energy A u * energy A v)
  (hS : ∀ p, γ ^ 2 * energy Q p ≤ energy (Chapter03.stokesPressureSchur A B) p ∧
    energy (Chapter03.stokesPressureSchur A B) p ≤ Γ ^ 2 * energy Q p)

include hA hQ hη hL hΓ hcoer hcont hS in
/-- If the enclosed PCD pressure transport has mass norm bounds $a$ and $b$, the
complex spectrum of the left-preconditioned pressure Schur matrix has modulus
bounds $aηγ^2/L^2$ and $bΓ^2/η$. -/
theorem pcd_pressure_spectrum_annulus (T : Matrix m m ℝ) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hT : ∀ x, a * enorm Q x ≤ enorm Q (T *ᵥ x) ∧ enorm Q (T *ᵥ x) ≤ b * enorm Q x)
    {μ : ℂ} (hμ : μ ∈ spectrum ℂ (complexify (T * (Q⁻¹ * Chapter03.stokesPressureSchur F B)))) :
    a * (η * γ ^ 2 / L ^ 2) ≤ ‖μ‖ ∧ ‖μ‖ ≤ b * (Γ ^ 2 / η) := by
  refine spectrum_annulus_of_massNorm_bounds hQ (by positivity) (by positivity) ?_ hμ
  intro p
  rw [← mulVec_mulVec]
  let x := (Q⁻¹ * Chapter03.stokesPressureSchur F B) *ᵥ p
  have hs := accretiveSchur_massNorm_bounds hA hQ B hη hL hΓ hcoer hcont hS p
  constructor
  · simpa only [mul_assoc] using (mul_le_mul_of_nonneg_left hs.1 ha).trans (hT x).1
  · simpa only [mul_assoc] using (hT x).2.trans (mul_le_mul_of_nonneg_left hs.2 hb)

include hA hQ hη hL hΓ hcoer hcont hS in
/-- The unstabilized right-preconditioned block triangular PCD matrix has the
pressure annulus together with the velocity contribution at one. The inner
radius is positive when the Stokes and pressure transport lower bounds are. -/
theorem pcd_triangular_spectrum_annulus (Ap Fp : Matrix m m ℝ)
    (hAp : IsUnit Ap) (hFp : IsUnit Fp) {a b : ℝ}
    (ha : 0 < a) (hb : 0 ≤ b) (hγ : 0 < γ)
    (hT : ∀ x, a * enorm Q x ≤ enorm Q ((Ap⁻¹ * Fp) *ᵥ x) ∧
      enorm Q ((Ap⁻¹ * Fp) *ᵥ x) ≤ b * enorm Q x)
    {μ : ℂ} (hμ : μ ∈ spectrum ℂ (complexify
      (navierStokesSystemMatrix F B 0 *
        (navierStokesBlockTriangular F B (pressureConvectionDiffusionPreconditioner Q Fp Ap))⁻¹))) :
    0 < min 1 (a * (η * γ ^ 2 / L ^ 2)) ∧
      min 1 (a * (η * γ ^ 2 / L ^ 2)) ≤ ‖μ‖ ∧ ‖μ‖ ≤ max 1 (b * (Γ ^ 2 / η)) := by
  refine ⟨lt_min zero_lt_one (by positivity), ?_⟩
  let P := pressureConvectionDiffusionPreconditioner Q Fp Ap
  let S := Chapter03.stokesPressureSchur F B
  let K := navierStokesSystemMatrix F B 0 * (navierStokesBlockTriangular F B P)⁻¹
  let M := (Ap⁻¹ * Fp) * (Q⁻¹ * S)
  have hP : IsUnit P := (hQ.isUnit.mul (isUnit_nonsing_inv_iff.mpr hFp)).mul hAp
  have hF : IsUnit F := velocity_isUnit hA hη hcoer
  have hpoly : K.charpoly = (Polynomial.X - 1) ^ Fintype.card n * M.charpoly := by
    change (navierStokesSystemMatrix F B 0 * (navierStokesBlockTriangular F B P)⁻¹).charpoly = _
    rw [equation_9_8_spectrum hF hP]
    have hS' : navierStokesSchurComplement F B 0 = S := by
      simp [navierStokesSchurComplement, S, Chapter03.stokesPressureSchur]
    rw [hS', Matrix.charpoly_mul_comm,
      show P⁻¹ = Ap⁻¹ * Fp * Q⁻¹ from
        pressureConvectionDiffusionPreconditioner_inv Q Fp Ap hQ.isUnit hFp hAp,
      Matrix.mul_assoc]
  have hroot := (mem_spectrum_complexify_iff K μ).mp hμ
  rw [hpoly, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X,
    Polynomial.map_one, Polynomial.IsRoot.def, Polynomial.eval_mul] at hroot
  rcases mul_eq_zero.mp hroot with h | h
  · rw [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one] at h
    have hμ1 : μ = 1 := sub_eq_zero.mp (eq_zero_of_pow_eq_zero h)
    rw [hμ1, norm_one]
    exact ⟨min_le_left _ _, le_max_left _ _⟩
  · have hs := (mem_spectrum_complexify_iff M μ).mpr h
    obtain ⟨hl, hu⟩ := pcd_pressure_spectrum_annulus hA hQ B hη hL hΓ hcoer hcont hS
      (Ap⁻¹ * Fp) ha.le hb hT hs
    exact ⟨(min_le_right _ _).trans hl, hu.trans (le_max_right _ _)⟩

end PCD

omit [Fintype n] [DecidableEq n] in
private theorem pressure_isUnit_of_transport_lower {Q Ap Fp : Matrix m m ℝ}
    (hQ : Q.PosDef) {a : ℝ} (ha : 0 < a)
    (hT : ∀ x, a * enorm Q x ≤ enorm Q (Ap⁻¹ *ᵥ (Fp *ᵥ x))) : IsUnit Fp := by
  rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨x, hx, hzero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have h := hT x
  simp only [hzero, mulVec_zero, dotProduct_zero, Real.sqrt_zero] at h
  exact (not_lt_of_ge h) (mul_pos ha (Real.sqrt_pos.2 (energy_pos hQ hx)))

open Chapter01 MeasureTheory SobolevMultiIndex TopologicalSpace

/-- A conditional enclosed-flow case of **Theorem 9.9** of [elman2014finite].
The conforming pressure space satisfies a physical Poincaré inequality with
constant $C_p$. If $C_p\|w\|_\infty<ν$, the finite right-preconditioned PCD
matrix has a positive spectral annulus under the stated velocity and Stokes
Schur estimates. The pressure matrices use the same conforming basis. -/
theorem enclosedPCD_smallWind_spectrum_annulus
    {d : ℕ} (D : Opens (FlowSpace d)) {P : Submodule ℝ (SobolevEuclidean d 1 2 D)}
    {BD : BoundaryData D} (tr : BD.TraceFamily) (hd : SobolevEuclidean.HasSmoothDensity d 2 D)
    (W : EnclosedPCDWind BD) (φ : Module.Basis m ℝ P)
    {ν Cₚ : ℝ} (hCₚ : 0 ≤ Cₚ)
    (hP : ∀ p : P, ‖poissonVolumeValue (p : SobolevEuclidean d 1 2 D)‖ ≤
      Cₚ * gradNorm (p : SobolevEuclidean d 1 2 D))
    (hwind : Cₚ * ‖W.toLp‖ < ν)
    {A F : Matrix n n ℝ} (hA : A.PosDef) (B : Matrix m n ℝ)
    {η L γ Γ : ℝ} (hη : 0 < η) (hL : 0 < L) (hγ : 0 < γ) (hΓ : 0 ≤ Γ)
    (hcoer : ∀ u, η * energy A u ≤ energy F u)
    (hcont : ∀ u v, (v ⬝ᵥ (F *ᵥ u)) ^ 2 ≤ L ^ 2 * energy A u * energy A v)
    (hS : ∀ p, γ ^ 2 * energy (pcdPressureMass D φ) p ≤
      energy (Chapter03.stokesPressureSchur A B) p ∧
        energy (Chapter03.stokesPressureSchur A B) p ≤ Γ ^ 2 * energy (pcdPressureMass D φ) p) :
    let ψ := fun i => (φ i : SobolevEuclidean d 1 2 D)
    let Q := pcdPressureMass D φ
    let Ap := pressureLaplacianMatrix D ψ
    let Fp := pressureConvectionDiffusionMatrix D ν W.toLp ψ
    let lower := min 1 ((ν - Cₚ * ‖W.toLp‖) * (η * γ ^ 2 / L ^ 2))
    let upper := max 1 ((ν + Cₚ * ‖W.toLp‖) * (Γ ^ 2 / η))
    0 < lower ∧ ∀ μ ∈ spectrum ℂ (complexify
      (navierStokesSystemMatrix F B 0 *
        (navierStokesBlockTriangular F B (pressureConvectionDiffusionPreconditioner Q Fp Ap))⁻¹)),
      lower ≤ ‖μ‖ ∧ ‖μ‖ ≤ upper := by
  intro ψ Q Ap Fp lower upper
  have hν : 0 < ν := (mul_nonneg hCₚ (norm_nonneg W.toLp)).trans_lt hwind
  have ha := sub_pos.mpr hwind
  have hb := add_nonneg hν.le (mul_nonneg hCₚ (norm_nonneg W.toLp))
  have hQ : Q.PosDef := pcdPressureMass_posDef φ
  have hAp : Ap.PosDef := poissonStiffness_posDef_of_poincare φ Cₚ hP
  have hT (x : m → ℝ) :
      (ν - Cₚ * ‖W.toLp‖) * enorm Q x ≤ enorm Q (Ap⁻¹ *ᵥ (Fp *ᵥ x)) ∧
        enorm Q (Ap⁻¹ *ᵥ (Fp *ᵥ x)) ≤ (ν + Cₚ * ‖W.toLp‖) * enorm Q x :=
    enclosedPCD_pressure_transport_massBounds D tr hd W φ hν.le hCₚ hP x
  have hFp : IsUnit Fp := pressure_isUnit_of_transport_lower hQ ha fun x => (hT x).1
  refine ⟨lt_min zero_lt_one (by positivity), fun μ hμ => ?_⟩
  apply (pcd_triangular_spectrum_annulus hA hQ B hη hL hΓ hcoer hcont hS Ap Fp hAp.isUnit hFp
    ha hb hγ (fun x => ?_) hμ).2
  simpa only [← mulVec_mulVec] using hT x

/-- On a fixed rectangular enclosure, the pressure Poincaré constant can be
taken to be a universal constant times the enclosure's longest side. The
Stokes lower constant is uniform for fitted Taylor–Hood meshes with the
given aspect bound, and the Stokes upper constant is one. The pressure
mass, discrete divergence, and auxiliary PCD matrices act in the same
mean-zero pressure coordinates. -/
theorem fittedRectanglePCD_smallWind_spectrum_annulus
    (R : PoissonRectangle) [IsFiniteMeasure (volume.restrict (R.cell : Set (FlowSpace 2)))]
    {ρ : ℝ} (hρ : 1 ≤ ρ) :
    ∃ γ > 0, ∃ C > 0,
      ∀ {I : Type*} [Fintype I] [Nontrivial I] (M : PoissonRectangleQ1Mesh R.cell I)
        (_refinement : PoissonRectangleSideRefinement M) (_hshape : ∀ i, (M.cells i).aspect ≤ ρ)
        {v p : Type*} [Fintype v] [Fintype p] [DecidableEq v] [DecidableEq p]
        (φ : Module.Basis v ℝ (Chapter03.stokesRectangleQ2VelocitySpace M))
        (ψ : Module.Basis p ℝ (fittedPCDMeanZeroSobolevPressure M))
        {BD : BoundaryData R.cell} (_tr : BD.TraceFamily)
        (_hd : SobolevEuclidean.HasSmoothDensity 2 2 R.cell) (W : EnclosedPCDWind BD)
        {ν η L : ℝ} (_hη : 0 < η) (_hL : 0 < L) (F : Matrix v v ℝ)
        (_hwind : (C * R.size) * ‖W.toLp‖ < ν)
        (_hcoer : ∀ u, η * energy (Chapter03.mixedStokesStiffness R.cell φ) u ≤ energy F u)
        (_hcont : ∀ u v, (v ⬝ᵥ (F *ᵥ u)) ^ 2 ≤ L ^ 2 *
          energy (Chapter03.mixedStokesStiffness R.cell φ) u *
          energy (Chapter03.mixedStokesStiffness R.cell φ) v),
        let ψv := ψ.map (fittedPCDMeanZeroPressureVolumeEquiv M)
        let K := Chapter03.stokesMatrixForms R.cell φ ψv 0
        let Ap := pressureLaplacianMatrix R.cell (fun i => (ψ i : SobolevEuclidean 2 1 2 R.cell))
        let Fp := pressureConvectionDiffusionMatrix R.cell ν W.toLp
          (fun i => (ψ i : SobolevEuclidean 2 1 2 R.cell))
        let lower := min 1 ((ν - (C * R.size) * ‖W.toLp‖) * (η * γ ^ 2 / L ^ 2))
        let upper := max 1 ((ν + (C * R.size) * ‖W.toLp‖) * (1 / η))
        0 < lower ∧ ∀ μ ∈ spectrum ℂ (complexify
          (navierStokesSystemMatrix F K.divergence 0 *
            (navierStokesBlockTriangular F K.divergence
              (pressureConvectionDiffusionPreconditioner K.pressureMass Fp Ap))⁻¹)),
          lower ≤ ‖μ‖ ∧ ‖μ‖ ≤ upper := by
  have hcenter : R.center ∈ (R.cell : Set (FlowSpace 2)) := by
    rw [R.mem_cell_iff_coords]
    intro i
    fin_cases i <;>
      dsimp [PoissonRectangle.coordLower, PoissonRectangle.coordUpper, Set.mem_Ioo] <;>
      constructor <;> linarith [R.width_pos, R.height_pos]
  have hbounded : Bornology.IsBounded (R.cell : Set (FlowSpace 2)) :=
    Metric.isBounded_closedBall.subset (EuclideanSpace.rect_subset_closedBall _ _ _ _)
  have hconnected := R.convex_cell.isConnected ⟨R.center, hcenter⟩
  obtain ⟨γ, hγ, hSchur⟩ := Chapter04.stokesFittedTaylorHoodSchur R.cell
    R.isLipschitzDomain_cell hbounded R.regularOpen_cell hconnected hρ
  obtain ⟨C, hC, hP⟩ := poissonRectangle_poincare_mean_zero
  refine ⟨γ, hγ, C, hC, ?_⟩
  intro I _ _ M ref hshape v p _ _ _ _ φ ψ BD tr hd W ν η L hη hL F hwind hcoer hcont
    ψv K Ap Fp lower upper
  have hMass : pcdPressureMass R.cell ψ = K.pressureMass := by
    rw [pcdPressureMass_eq_poissonMassMatrix]
    ext i j
    change inner ℝ (poissonVolumeValue (ψ j : SobolevEuclidean 2 1 2 R.cell))
        (poissonVolumeValue (ψ i : SobolevEuclidean 2 1 2 R.cell)) =
      inner ℝ (ψv i : Chapter03.StokesPressure R.cell) (ψv j : Chapter03.StokesPressure R.cell)
    simp only [ψv, Module.Basis.map_apply, fittedPCDMeanZeroPressureVolumeEquiv_apply]
    exact real_inner_comm _ _
  have hStokes := hSchur M ref hshape φ ψv
  have hA : K.velocity.PosDef := hStokes.1
  have hS (x : p → ℝ) :
      γ ^ 2 * energy (pcdPressureMass R.cell ψ) x ≤
        energy (Chapter03.stokesPressureSchur K.velocity K.divergence) x ∧
      energy (Chapter03.stokesPressureSchur K.velocity K.divergence) x ≤
        (1 : ℝ) ^ 2 * energy (pcdPressureMass R.cell ψ) x := by
    simpa only [hMass, Chapter04.stokesPressureSchur, Chapter03.stokesPressureSchur, add_zero,
      one_pow, one_mul] using hStokes.2.2 x
  have hsize : 0 ≤ R.size := R.width_pos.le.trans (le_max_left _ _)
  have hP' (q : fittedPCDMeanZeroSobolevPressure M) :
      ‖poissonVolumeValue (q : SobolevEuclidean 2 1 2 R.cell)‖ ≤ C * R.size * gradNorm q.val := by
    have hmean : poissonVolumeValue q.val ∈ Chapter03.stokesMeanZeroPressure R.cell := q.property.2
    exact hP R q.val ((Chapter03.mem_stokesMeanZeroPressure _ _).mp hmean)
  have h := enclosedPCD_smallWind_spectrum_annulus R.cell tr hd W ψ (mul_nonneg hC.le hsize)
    hP' hwind hA K.divergence hη hL hγ zero_le_one hcoer hcont hS
  simpa only [hMass, one_pow] using h

end

end ElmanSilvesterWathen.Chapter09
