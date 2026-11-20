/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter04.Section02
import NumlibSurface.ElmanSilvesterWathen.Chapter02.SquareConditionAsymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Stokes spectral endpoints and the square Jacobi factor

The negative bound in (4.30) has a square-root leading term as the lower
velocity equivalence factor tends to zero. For the square Dirichlet stencil,
the sharp Jacobi factor in (4.20) has a quadratic mesh limit.
-/

open Filter
open scoped Topology Asymptotics

namespace ElmanSilvesterWathen.Chapter04

/-- The negative upper spectral endpoint in (4.30), with the combined
inf-sup and pressure-equivalence factor $a=\gamma\theta$. -/
noncomputable def stokesNegativeUpperEndpoint (δ a : ℝ) : ℝ :=
  (δ - Real.sqrt (δ ^ 2 + 4 * δ * a ^ 2)) / 2

/-- **Section 4.2.2** of [elman2014finite]. For a fixed positive combined
factor, the negative endpoint is $-a\sqrt\delta+\delta/2$ with remainder
bounded by $\delta\sqrt\delta/(8a)$. This gives the leading factor of one. -/
theorem stokesNegativeUpperEndpoint_error_le {δ a : ℝ} (hδ : 0 ≤ δ) (ha : 0 < a) :
    |stokesNegativeUpperEndpoint δ a - (-a * Real.sqrt δ + δ / 2)| ≤
      δ * Real.sqrt δ / (8 * a) := by
  let s := Real.sqrt (δ / 4 + a ^ 2)
  have hrad : 0 ≤ δ / 4 + a ^ 2 := by positivity
  have hs : a ≤ s := by
    rw [← Real.sqrt_sq ha.le]
    exact Real.sqrt_le_sqrt (by linarith)
  have hs₀ : 0 ≤ s := ha.le.trans hs
  have hroot : Real.sqrt (δ ^ 2 + 4 * δ * a ^ 2) = 2 * Real.sqrt δ * s := by
    rw [show δ ^ 2 + 4 * δ * a ^ 2 = 4 * δ * (δ / 4 + a ^ 2) by ring,
      Real.sqrt_mul (by positivity : 0 ≤ (4 : ℝ) * δ),
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
    have h4 : Real.sqrt (4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h4]
  have hdiff : s - a = (δ / 4) / (s + a) := by
    apply (eq_div_iff (show s + a ≠ 0 by positivity)).2
    have hs_sq : s ^ 2 = δ / 4 + a ^ 2 := Real.sq_sqrt hrad
    nlinarith only [hs_sq]
  have hnorm : |stokesNegativeUpperEndpoint δ a - (-a * Real.sqrt δ + δ / 2)| =
      Real.sqrt δ * (s - a) := by
    rw [stokesNegativeUpperEndpoint, hroot,
      show (δ - 2 * Real.sqrt δ * s) / 2 - (-a * Real.sqrt δ + δ / 2) =
        -(Real.sqrt δ * (s - a)) by ring,
      abs_neg, abs_of_nonneg (by positivity : 0 ≤ Real.sqrt δ * (s - a))]
  rw [hnorm, hdiff]
  calc
    _ ≤ Real.sqrt δ * ((δ / 4) / (2 * a)) :=
      mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith))
        (Real.sqrt_nonneg _)
    _ = _ := by ring

/-- The remainder in the negative spectral bound is of order
$\delta\sqrt\delta$ as $\delta$ tends to zero from above. -/
theorem stokesNegativeUpperEndpoint_isBigO {a : ℝ} (ha : 0 < a) :
    (fun δ : ℝ => stokesNegativeUpperEndpoint δ a - (-a * Real.sqrt δ + δ / 2))
      =O[𝓝[>] (0 : ℝ)] (fun δ : ℝ => δ * Real.sqrt δ) := by
  apply Asymptotics.IsBigO.of_bound (1 / (8 * a))
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  have hδ₀ : 0 ≤ δ := (show 0 < δ from hδ).le
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
  exact (stokesNegativeUpperEndpoint_error_le hδ₀ ha).trans_eq (by ring)

open Matrix Chapter02
open scoped Matrix

/-- For the square $Q_1$ stencil, the lower Jacobi equivalence factor
is the smallest eigenvalue divided by the diagonal entry $8/3$. -/
noncomputable def uniformSquareQ1JacobiLower (n : ℕ) : ℝ :=
  sInf (spectrum ℝ (poissonSquareQ1Stencil (n + 1))) / (8 / 3)

/-- The stiffness diagonal on the square stencil is $(8/3) I$. -/
theorem uniformSquareQ1_diagonal (n : ℕ) :
    diagonal (poissonSquareQ1Stencil (n + 1)).diag =
      (8 / 3 : ℝ) • (1 : Matrix (Fin (n + 1) × Fin (n + 1)) _ ℝ) := by
  ext i j
  by_cases hij : i = j
  · subst j
    have h := poissonSquareQ1Stencil_optimalDamping_eq_diag (n + 1) i
    simp only [diagonal_apply_eq, diag_apply, Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one]
    linarith
  · simp [diagonal_apply_ne _ hij, one_apply_ne hij]

/-- The smallest eigenvalue of the Jacobi-normalized square stiffness stencil
is attained, and the extremal formula is expressed by the first sine angle. -/
theorem uniformSquareQ1JacobiLower_eq (n : ℕ) :
    let c := Real.cos (Real.pi / ((n : ℝ) + 2))
    uniformSquareQ1JacobiLower n = (1 - c) * (c + 2) / 2 := by
  intro c
  let A := poissonSquareQ1Stencil (n + 1)
  let μ := (8 - 4 * c - 4 * c ^ 2) / 3
  have hE := uniformSquareQ1Spectrum_extrema n
  dsimp only at hE
  rw [poissonSquareQ1AssembledStiffness_eq] at hE
  have hs (t : ℝ) : Module.End.HasEigenvalue A.mulVecLin t ↔ t ∈ spectrum ℝ A := by
    rw [Module.End.hasEigenvalue_iff_mem_spectrum]
    exact congrArg (fun s : Set ℝ => t ∈ s) (Matrix.spectrum_toLin' (R := ℝ) (A := A)) |> iff_of_eq
  have hmin : IsLeast (spectrum ℝ A) μ :=
    ⟨(hs μ).1 hE.1, fun t ht => (hE.2.2 t ((hs t).2 ht)).1⟩
  rw [uniformSquareQ1JacobiLower, hmin.csInf_eq]
  dsimp [μ]
  ring

/-- **Section 4.2.2** of [elman2014finite]. For the square stencil on a side of
length $L$, the Jacobi lower factor divided by $h^2$ tends to
$3\pi^2/(4L^2)$, where $h=L/(n+2)$. -/
theorem stokesSquareJacobiLower_div_mesh_sq_tendsto {L : ℝ} (hL : 0 < L) :
    Tendsto (fun n : ℕ => uniformSquareQ1JacobiLower n / (L / ((n : ℝ) + 2)) ^ 2)
      atTop (𝓝 (3 * Real.pi ^ 2 / (4 * L ^ 2))) := by
  let N (n : ℕ) := (n : ℝ) + 2
  let x (n : ℕ) := Real.pi / N n
  let y (n : ℕ) := x n / 2
  have hN (n : ℕ) : 0 < N n := by dsimp [N]; positivity
  have hx (n : ℕ) : 0 < x n := div_pos Real.pi_pos (hN n)
  have hy (n : ℕ) : 0 < y n := half_pos (hx n)
  have hNlim : Tendsto N atTop atTop :=
    tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop
  have hxlim : Tendsto x atTop (𝓝 0) := by
    simpa [x, div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hNlim).const_mul Real.pi
  have hylim : Tendsto y atTop (𝓝[≠] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n => (hy n).ne'⟩
    simpa [y] using hxlim.div_const 2
  have hsin := Real.tendsto_sin_div_nhdsNE_zero.comp hylim
  have hcos : Tendsto (fun n => Real.cos (x n) + 2) atTop (𝓝 (3 : ℝ)) := by
    have h₃ : Real.cos 0 + 2 = (3 : ℝ) := by
      rw [Real.cos_zero]
      norm_num
    rw [← h₃]
    exact (Real.continuous_cos.continuousAt.tendsto.comp hxlim).add_const 2
  have hlim := ((hsin.pow 2).mul hcos).const_mul (Real.pi ^ 2 / (4 * L ^ 2))
  rw [show Real.pi ^ 2 / (4 * L ^ 2) * (1 ^ 2 * 3) =
      3 * Real.pi ^ 2 / (4 * L ^ 2) by ring] at hlim
  refine hlim.congr' (Eventually.of_forall fun n => ?_)
  change Real.pi ^ 2 / (4 * L ^ 2) * ((Real.sin (y n) / y n) ^ 2 * (Real.cos (x n) + 2)) =
    uniformSquareQ1JacobiLower n / (L / N n) ^ 2
  have hangle : 1 - Real.cos (x n) = 2 * Real.sin (y n) ^ 2 := by
    rw [show x n = 2 * y n by dsimp [y]; ring, Real.cos_two_mul_eq_one_sub]
    ring
  rw [uniformSquareQ1JacobiLower_eq]
  change _ = ((1 - Real.cos (x n)) * (Real.cos (x n) + 2) / 2) / (L / N n) ^ 2
  rw [hangle]
  dsimp only [y, x]
  field_simp [hL.ne', Real.pi_ne_zero, (hN n).ne']
  ring

open scoped InnerProductSpace in
/-- The factor is sharp for the Jacobi quadratic-form comparison
in (4.20) on the square stencil. -/
theorem uniformSquareQ1JacobiLower_iff (n : ℕ) (d : ℝ) :
    let A := poissonSquareQ1Stencil (n + 1)
    let P := diagonal A.diag
    (∀ x : EuclideanSpace ℝ (Fin (n + 1) × Fin (n + 1)),
      d * ⟪toEuclideanLin P x, x⟫_ℝ ≤ ⟪toEuclideanLin A x, x⟫_ℝ) ↔
      d ≤ uniformSquareQ1JacobiLower n := by
  intro A P
  let c := Real.cos (Real.pi / ((n : ℝ) + 2))
  let μ := (8 - 4 * c - 4 * c ^ 2) / 3
  let ν := (8 + 4 * c ^ 2) / 3
  have hE := uniformSquareQ1Spectrum_extrema n
  dsimp only at hE
  rw [poissonSquareQ1AssembledStiffness_eq] at hE
  have hlin (t : ℝ) : Module.End.HasEigenvalue (toEuclideanLin A) t ↔
      Module.End.HasEigenvalue A.mulVecLin t := by
    rw [Matrix.hasEigenvalue_toEuclideanLin_iff A t, Module.End.hasEigenvalue_iff_mem_spectrum]
    change _ ↔ t ∈ spectrum ℝ A.toLin'
    rw [Matrix.spectrum_toLin']
  have ha := (poissonSquareQ1Stencil_posDef (n + 1)).1
  have hspec := (isSymmetric_toEuclideanLin_iff.mpr ha).isSymmetricBoundedBy_iff_forall_hasEigenvalue μ ν
  have hbounds := hspec.mpr fun t ht => hE.2.2 t ((hlin t).mp ht)
  have hP (x : EuclideanSpace ℝ (Fin (n + 1) × Fin (n + 1))) :
      ⟪toEuclideanLin P x, x⟫_ℝ = (8 / 3) * ‖x‖ ^ 2 := by
    rw [show P = (8 / 3 : ℝ) • (1 : Matrix _ _ ℝ) from uniformSquareQ1_diagonal n,
      toEuclideanLin_smul_apply, toEuclideanLin_one_apply, real_inner_smul_left,
      real_inner_self_eq_norm_sq]
  have hδ : uniformSquareQ1JacobiLower n = μ / (8 / 3) := by
    rw [uniformSquareQ1JacobiLower_eq]
    dsimp [μ, c]
    ring
  simp_rw [hP, hδ, le_div_iff₀ (by norm_num : 0 < (8 : ℝ) / 3), ← mul_assoc]
  constructor
  · intro h
    obtain ⟨x, hx⟩ := ((hlin μ).2 hE.1).exists_hasEigenvector
    have hh := h x
    rw [Module.End.mem_eigenspace_iff.mp hx.1, real_inner_smul_left,
      real_inner_self_eq_norm_sq] at hh
    exact le_of_mul_le_mul_right hh (pow_pos (norm_pos_iff.mpr hx.2) _)
  · intro h x
    exact (mul_le_mul_of_nonneg_right h (sq_nonneg ‖x‖)).trans
      (by simpa only [RCLike.re_to_real] using hbounds.le_re_inner x)

end ElmanSilvesterWathen.Chapter04
