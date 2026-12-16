/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Real.Pi.Bounds
import NumlibSurface.Texts.Ye.Chapter09.Section05.Arcsine
import NumlibSurface.Texts.Ye.Chapter09.Section05.BoxRelaxation

/-!
# Ye, Section 9.5.2: Bounds on the arcsine covariance objective

The scaled arcsine transform of a feasible relaxation matrix is a convex
combination of that matrix and another feasible relaxation matrix with the
same diagonal. This gives the objective bounds without an attainment
assumption on the relaxation's dual.
-/

open Filter Matrix Set
open scoped Topology

namespace Ye

variable {m n : Type*} [Fintype n] [DecidableEq n]

/-- **Theorem 9.32** of [ye1997interior]. The diagonal scaling matrix
contains the square roots of the diagonal entries of $X$. -/
noncomputable def quadraticBoxDiagonalScale (X : Matrix n n ℝ) : Matrix n n ℝ :=
  diagonal (fun i ↦ Real.sqrt (X i i))

/-- **Theorem 9.32** of [ye1997interior]. Normalize a positive semidefinite
matrix by its diagonal. A zero diagonal entry uses inverse scale zero. -/
noncomputable def quadraticBoxCorrelation (X : Matrix n n ℝ) : Matrix n n ℝ :=
  let Dinv := diagonal (fun i ↦ (Real.sqrt (X i i))⁻¹)
  Dinv * X * Dinv

/-- **Theorem 9.32** of [ye1997interior]. The arcsine transform takes
the normalized matrix entrywise and restores its original diagonal scale. -/
noncomputable def quadraticBoxArcsineCovariance (X : Matrix n n ℝ) : Matrix n n ℝ :=
  let D := quadraticBoxDiagonalScale X
  (2 / Real.pi) • (D * entrywiseMatrix Real.arcsin (quadraticBoxCorrelation X) * D)

/-- For strictly positive diagonal entries the normalization uses the ordinary
matrix inverse of the diagonal scaling, as in Theorem 9.32. -/
theorem quadraticBoxCorrelation_of_diag_pos {X : Matrix n n ℝ} (hX : ∀ i, 0 < X i i) :
    quadraticBoxCorrelation X =
      (quadraticBoxDiagonalScale X)⁻¹ * X * (quadraticBoxDiagonalScale X)⁻¹ := by
  have hD : (quadraticBoxDiagonalScale X)⁻¹ = diagonal (fun i ↦ (Real.sqrt (X i i))⁻¹) := by
    apply inv_eq_left_inv
    rw [quadraticBoxDiagonalScale, diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext i
    exact inv_mul_cancel₀ (Real.sqrt_pos.mpr (hX i)).ne'
  simp [quadraticBoxCorrelation, hD]

/-- Each correlation entry is the original entry divided by its diagonal scales. -/
theorem quadraticBoxCorrelation_apply (X : Matrix n n ℝ) (i j : n) :
    quadraticBoxCorrelation X i j =
      (Real.sqrt (X i i))⁻¹ * X i j * (Real.sqrt (X j j))⁻¹ := by
  simp [quadraticBoxCorrelation, mul_diagonal,
    diagonal_mul]

private theorem quadraticBoxCorrelation_diag {X : Matrix n n ℝ} (hX : X.PosSemidef) (i : n) :
    quadraticBoxCorrelation X i i = if X i i = 0 then 0 else 1 := by
  rw [quadraticBoxCorrelation_apply]
  by_cases hi : X i i = 0
  · simp [hi]
  · rw [ite_eq_right hi]
    have hd : 0 ≤ X i i := hX.diag_nonneg
    have hroot : Real.sqrt (X i i) ≠ 0 := (Real.sqrt_pos.mpr (lt_of_le_of_ne hd (Ne.symm hi))).ne'
    field_simp
    nlinarith [Real.sq_sqrt hd]

private theorem quadraticBoxCorrelation_psd {X : Matrix n n ℝ} (hX : X.PosSemidef) :
    (quadraticBoxCorrelation X).PosSemidef := by
  have h := hX.mul_mul_conjTranspose_same (diagonal (fun i ↦ (Real.sqrt (X i i))⁻¹))
  simpa [quadraticBoxCorrelation, diagonal_conjTranspose, star_trivial] using h

private theorem quadraticBoxDiagonalScale_mul_correlation {X : Matrix n n ℝ}
    (hX : X.PosSemidef) :
    quadraticBoxDiagonalScale X * quadraticBoxCorrelation X * quadraticBoxDiagonalScale X = X := by
  ext i j
  simp only [quadraticBoxDiagonalScale, mul_diagonal, diagonal_mul, quadraticBoxCorrelation_apply]
  by_cases hi : X i i = 0
  · simp [hi, (hX.apply_eq_zero_of_diag_eq_zero hi j).1]
  by_cases hj : X j j = 0
  · simp [hj, (hX.apply_eq_zero_of_diag_eq_zero hj i).2]
  have hni : Real.sqrt (X i i) ≠ 0 :=
    (Real.sqrt_pos.mpr (lt_of_le_of_ne hX.diag_nonneg (Ne.symm hi))).ne'
  have hnj : Real.sqrt (X j j) ≠ 0 :=
    (Real.sqrt_pos.mpr (lt_of_le_of_ne hX.diag_nonneg (Ne.symm hj))).ne'
  field_simp

private theorem two_div_pi_lt_one : (2 / Real.pi : ℝ) < 1 :=
  (div_lt_one Real.pi_pos).mpr (by linarith [Real.pi_gt_three])

/-- The arcsine covariance preserves every diagonal entry of a positive
semidefinite matrix, including zero entries. -/
theorem quadraticBoxArcsineCovariance_diag {X : Matrix n n ℝ} (hX : X.PosSemidef) :
    (quadraticBoxArcsineCovariance X).diag = X.diag := by
  funext i
  change quadraticBoxArcsineCovariance X i i = X i i
  simp only [quadraticBoxArcsineCovariance, Matrix.smul_apply, smul_eq_mul,
    quadraticBoxDiagonalScale, mul_diagonal, diagonal_mul, entrywiseMatrix_apply,
    quadraticBoxCorrelation_diag hX]
  by_cases hi : X i i = 0
  · simp [hi]
  · rw [ite_eq_right hi, Real.arcsin_one]
    calc
      _ = Real.sqrt (X i i) ^ 2 := by field_simp
      _ = X i i := Real.sq_sqrt hX.diag_nonneg

/-- **Lemma 9.31** of [ye1997interior], after diagonal rescaling. Subtracting
$(2/π)X$ from the arcsine covariance leaves a positive semidefinite matrix. -/
theorem quadraticBoxArcsineCovariance_sub_psd {X : Matrix n n ℝ} (hX : X.PosSemidef) :
    (quadraticBoxArcsineCovariance X - (2 / Real.pi : ℝ) • X).PosSemidef := by
  let C := quadraticBoxCorrelation X
  let D := quadraticBoxDiagonalScale X
  have hc (i : n) : C i i ≤ 1 := by
    change quadraticBoxCorrelation X i i ≤ 1
    rw [quadraticBoxCorrelation_diag hX]
    split_ifs <;> norm_num
  have h := (lemma_9_31 (quadraticBoxCorrelation_psd hX) hc).mul_mul_conjTranspose_same D
  have hD : Dᴴ = D := by simp [D, quadraticBoxDiagonalScale]
  rw [hD, Matrix.mul_sub, Matrix.sub_mul, quadraticBoxDiagonalScale_mul_correlation hX] at h
  rw [quadraticBoxArcsineCovariance, ← smul_sub]
  exact h.smul (div_nonneg (by norm_num) Real.pi_pos.le)

private noncomputable def quadraticBoxArcsineResidual (X : Matrix n n ℝ) : Matrix n n ℝ :=
  (1 - (2 / Real.pi : ℝ))⁻¹ • (quadraticBoxArcsineCovariance X - (2 / Real.pi : ℝ) • X)

/-- Each covariance entry depends only on its correlation and the two diagonal scales. -/
theorem quadraticBoxArcsineCovariance_apply (X : Matrix n n ℝ) (i j : n) :
    quadraticBoxArcsineCovariance X i j = (2 / Real.pi) *
      (Real.sqrt (X i i) * Real.sqrt (X j j)) * Real.arcsin (quadraticBoxCorrelation X i j) := by
  simp only [quadraticBoxArcsineCovariance, quadraticBoxDiagonalScale, Matrix.smul_apply,
    smul_eq_mul, mul_diagonal, diagonal_mul, entrywiseMatrix_apply]
  ring

/-- The arcsine covariance is continuous, including at matrices with a zero
diagonal entry. The square-root scales suppress each such row and column. -/
theorem continuous_quadraticBoxArcsineCovariance :
    Continuous (quadraticBoxArcsineCovariance (n := n)) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  apply continuous_iff_continuousAt.mpr
  intro X
  let d (Y : Matrix n n ℝ) := Real.sqrt (Y i i) * Real.sqrt (Y j j)
  have hd : Continuous d := by unfold d; fun_prop
  by_cases hz : d X = 0
  · have hBX : quadraticBoxArcsineCovariance X i j = 0 := by
      rw [quadraticBoxArcsineCovariance_apply]
      change (2 / Real.pi) * d X * _ = 0
      rw [hz, mul_zero, zero_mul]
    change Tendsto (fun Y ↦ quadraticBoxArcsineCovariance Y i j) (𝓝 X)
      (𝓝 (quadraticBoxArcsineCovariance X i j))
    rw [hBX]
    refine squeeze_zero_norm (fun Y ↦ ?_) (hz ▸ hd.continuousAt.tendsto)
    rw [Real.norm_eq_abs, quadraticBoxArcsineCovariance_apply, abs_mul, abs_mul,
      abs_of_nonneg (div_nonneg (by norm_num) Real.pi_pos.le),
      abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
    have ha : |Real.arcsin (quadraticBoxCorrelation Y i j)| ≤ Real.pi / 2 :=
      abs_le.mpr ⟨Real.neg_pi_div_two_le_arcsin _, Real.arcsin_le_pi_div_two _⟩
    calc
      _ ≤ (2 / Real.pi) * d Y * (Real.pi / 2) :=
        mul_le_mul_of_nonneg_left ha (by unfold d; positivity)
      _ = d Y := by field_simp
  · have hi : Real.sqrt (X i i) ≠ 0 := fun he ↦ hz (by simp [d, he])
    have hj : Real.sqrt (X j j) ≠ 0 := fun he ↦ hz (by simp [d, he])
    have hC (a b : n) : Continuous (fun Y : Matrix n n ℝ ↦ Y a b) :=
      (continuous_apply b).comp (continuous_apply a)
    have hI := (Real.continuous_sqrt.comp (hC i i)).continuousAt (x := X)
    have hJ := (Real.continuous_sqrt.comp (hC j j)).continuousAt (x := X)
    have hIJ := (hC i j).continuousAt (x := X)
    have hcorr : ContinuousAt (fun Y : Matrix n n ℝ ↦
        (Real.sqrt (Y i i))⁻¹ * Y i j * (Real.sqrt (Y j j))⁻¹) X :=
      ((hI.inv₀ hi).mul hIJ).mul (hJ.inv₀ hj)
    have hc : ContinuousAt (fun _ : Matrix n n ℝ ↦ 2 / Real.pi) X := continuousAt_const
    simp_rw [quadraticBoxArcsineCovariance_apply, quadraticBoxCorrelation_apply]
    exact (hc.mul hd.continuousAt).mul (Real.continuous_arcsin.continuousAt.comp hcorr)

private theorem quadraticBoxArcsineResidual_feasible {A : Matrix m n ℝ} {b : m → ℝ}
    {X : Matrix n n ℝ} (hX : X ∈ quadraticBoxRelaxation A b) :
    quadraticBoxArcsineResidual X ∈ quadraticBoxRelaxation A b := by
  have hpos := sub_pos.mpr two_div_pi_lt_one
  have hdiag : (quadraticBoxArcsineResidual X).diag = X.diag := by
    funext i
    have hd := congrFun (quadraticBoxArcsineCovariance_diag hX.1) i
    change quadraticBoxArcsineCovariance X i i = X i i at hd
    change quadraticBoxArcsineResidual X i i = X i i
    simp only [quadraticBoxArcsineResidual, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply, hd]
    rw [← one_sub_mul, inv_mul_cancel_left₀ hpos.ne']
  exact ⟨(quadraticBoxArcsineCovariance_sub_psd hX.1).smul (inv_nonneg.mpr hpos.le),
    hdiag ▸ hX.2.1, hdiag ▸ hX.2.2⟩

/-- **Theorem 9.33** of [ye1997interior], objective estimate. The arcsine
covariance objective at any relaxed feasible matrix lies between the linear
interpolation of its objective with the relaxed minimum and the corresponding
interpolation with the relaxed maximum. -/
theorem quadraticBoxArcsineCovariance_objective_bounds [Finite m]
    {A : Matrix m n ℝ} {b : m → ℝ} {Q X : Matrix n n ℝ} (hQ : Q.IsSymm)
    (hX : X ∈ quadraticBoxRelaxation A b) :
    (2 / Real.pi) * matrixInner Q X + (1 - 2 / Real.pi) * quadraticBoxRelaxationValue A b Q ≤
        matrixInner Q (quadraticBoxArcsineCovariance X) ∧
      matrixInner Q (quadraticBoxArcsineCovariance X) ≤
        (2 / Real.pi) * matrixInner Q X +
          (1 - 2 / Real.pi) * (-quadraticBoxRelaxationValue A b (-Q)) := by
  let θ := 2 / Real.pi
  let R := quadraticBoxArcsineResidual X
  have hR := quadraticBoxArcsineResidual_feasible hX
  have hθ : 0 < 1 - θ := sub_pos.mpr two_div_pi_lt_one
  have hB : quadraticBoxArcsineCovariance X = θ • X + (1 - θ) • R := by
    change _ = θ • X + (1 - θ) • ((1 - θ)⁻¹ • (quadraticBoxArcsineCovariance X - θ • X))
    rw [smul_smul, mul_inv_cancel₀ hθ.ne', one_smul, add_sub_cancel]
  have hobj : matrixInner Q (quadraticBoxArcsineCovariance X) =
      θ * matrixInner Q X + (1 - θ) * matrixInner Q R := by
    rw [hB]
    simp [matrixInner, Matrix.mul_add, trace_add, trace_smul, smul_eq_mul]
  obtain ⟨Z, _, hmin, hZv⟩ := quadraticBoxRelaxation_exists_min hQ ⟨X, hX⟩
  obtain ⟨Y, _, hnegmin, hYv⟩ := quadraticBoxRelaxation_exists_min hQ.neg ⟨X, hX⟩
  have h₁ : quadraticBoxRelaxationValue A b Q ≤ matrixInner Q R := by
    rw [← hZv]
    exact isMinOn_iff.mp hmin R hR
  have h₂ : matrixInner Q R ≤ -quadraticBoxRelaxationValue A b (-Q) := by
    rw [← hYv]
    have h := isMinOn_iff.mp hnegmin R hR
    simpa [matrixInner] using h
  rw [hobj]
  exact ⟨add_le_add (le_refl _) (mul_le_mul_of_nonneg_left h₁ hθ.le),
    add_le_add (le_refl _) (mul_le_mul_of_nonneg_left h₂ hθ.le)⟩

omit [DecidableEq n] in
private theorem continuous_matrixInner_left (Q : Matrix n n ℝ) :
    Continuous (matrixInner Q) := by
  change Continuous (fun X : Matrix n n ℝ ↦ ∑ i, ∑ j, Q j i * X j i)
  fun_prop

/-- **Corollary 9.34** of [ye1997interior], deterministic limit. The
arcsine objective converges to its value at a relaxation minimizer,
and that value is at most $(2/π)p+(1-2/π)\bar p$. -/
theorem quadraticBoxArcsineCovariance_limit_upper [Finite m]
    {A : Matrix m n ℝ} {b : m → ℝ} {Q X : Matrix n n ℝ} (hQ : Q.IsSymm)
    (hX : X ∈ quadraticBoxRelaxation A b)
    (hmin : matrixInner Q X = quadraticBoxRelaxationValue A b Q)
    {ι : Type*} {l : Filter ι} {Y : ι → Matrix n n ℝ} (hY : Tendsto Y l (𝓝 X)) :
    Tendsto (fun k ↦ matrixInner Q (quadraticBoxArcsineCovariance (Y k))) l
      (𝓝 (matrixInner Q (quadraticBoxArcsineCovariance X))) ∧
    matrixInner Q (quadraticBoxArcsineCovariance X) ≤
      (2 / Real.pi) * quadraticBoxRelaxationValue A b Q +
        (1 - 2 / Real.pi) * (-quadraticBoxRelaxationValue A b (-Q)) := by
  refine ⟨((continuous_matrixInner_left Q).comp
    continuous_quadraticBoxArcsineCovariance).continuousAt.tendsto.comp hY, ?_⟩
  simpa only [hmin] using (quadraticBoxArcsineCovariance_objective_bounds hQ hX).2

end Ye
