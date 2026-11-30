/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter02.Section01
import Numlib.NumericalAnalysis.LinearAlgebra.Krylov.Preconditioned
import Numlib.LinearAlgebra.Eigenspace.Pencil
import Numlib.LinearAlgebra.Matrix.Decomposition.Cholesky
import Numlib.NumericalAnalysis.LinearAlgebra.Stationary.SPD
import Numlib.NumericalAnalysis.LinearAlgebra.Preconditioner.ILU
import Numlib.NumericalAnalysis.LinearAlgebra.Direct.Substitution

/-!
# Elman, Silvester and Wathen, Section 2.2: Preconditioning

Section 2.2 of [elman2014finite], including the left and symmetric preconditioned systems,
Algorithms 2.2–2.3, and stationary iteration.

For stationary splittings with complex spectrum, the general convergence condition is
$|1-\lambda|<1$. The interval in the text applies to real spectrum. Algorithm 2.2 extends exact
termination to a fixed number of steps, with a zero search direction at termination. The preserved
energies compare norm to norm. The stationary spectral criterion is stated for positive dimension,
and its convergence characterization also covers dimension zero.

## Implementation notes

Algorithm 2.3 divides the full off-diagonal numerator by the previous diagonal pivot, as required by
agreement of $LL^T$ with the input on the retained positions. Starting the row sum at zero is
equivalent to starting at the first retained position. The exact-real and executable Float versions
use the same loops. A failed diagonal test reports the row and radicand.

## Not formalized

* Poisson condition-number scaling and floating-point error bounds. The row-sum-preserving
  recurrence is in `Chapter02.ModifiedCholesky`.
* **Section 2.2.2, practical multigrid cycles.** Mesh-independent estimates require
  compatible coarse spaces and smoothing bounds.
-/

open Matrix Polynomial
open scoped Matrix

namespace ElmanSilvesterWathen.Chapter02

variable {n : ℕ}

local notation "Vec" => EuclideanSpace ℝ (Fin n)
local notation "Mat" => Matrix (Fin n) (Fin n) ℝ
local notation "L" => Matrix.toEuclideanLin

/-- **Equations (2.22)–(2.23)** of [elman2014finite]. The left and symmetric preconditioned
systems, represented by their coefficient matrices and right-hand sides. For $M=HH^T$ the
symmetric system uses the coordinates $v=H^T u$. -/
noncomputable def preconditionedPoissonSystems (A M H : Mat) (f : Vec) :
    (Mat × Vec) × (Mat × Vec) :=
  ((M⁻¹ * A, L M⁻¹ f), (H⁻¹ * A * (Hᵀ)⁻¹, L H⁻¹ f))

/-- The first component of `preconditionedPoissonSystems` is the left-preconditioned
equation, with coefficient matrix $M^{-1}A$ and right-hand side $M^{-1}f$. -/
@[simp] theorem preconditionedPoissonSystems_left (A M H : Mat) (f : Vec) :
    (preconditionedPoissonSystems A M H f).1 = (M⁻¹ * A, L M⁻¹ f) := rfl

/-- The second component is the symmetrically preconditioned equation, with coefficient
matrix $H^{-1}A(H^T)^{-1}$ and right-hand side $H^{-1}f$. -/
@[simp] theorem preconditionedPoissonSystems_symmetric (A M H : Mat) (f : Vec) :
    (preconditionedPoissonSystems A M H f).2 = (H⁻¹ * A * (Hᵀ)⁻¹, L H⁻¹ f) := rfl

private theorem congruence_mul_transpose (A H : Mat) (hH : IsUnit H) :
    H⁻¹ * A * (Hᵀ)⁻¹ * Hᵀ = H⁻¹ * A :=
  Matrix.nonsing_inv_mul_cancel_right _ _ (Matrix.isUnit_iff_isUnit_det _ |>.mp
    ((Matrix.isUnit_transpose H).mpr hH))

private theorem poisson_inverse_factor (H : Mat) (hH : IsUnit H) :
    (H * Hᵀ)⁻¹ = (Hᵀ)⁻¹ * H⁻¹ := by
  simp only [Matrix.nonsing_inv_eq_ringInverse]
  exact Ring.inverse_mul (Or.inl hH)

/-- Both preconditioned equations have the original solutions, with the indicated change
of coordinates in the symmetric equation. -/
theorem preconditionedPoissonSystems_solution_iff {A M H : Mat} (hM : IsUnit M)
    (hH : IsUnit H) (f u : Vec) :
    (L (M⁻¹ * A) u = L M⁻¹ f ↔ L A u = f) ∧
    (L (H⁻¹ * A * (Hᵀ)⁻¹) (L Hᵀ u) = L H⁻¹ f ↔ L A u = f) := by
  constructor
  · rw [Matrix.toEuclideanLin_mul_apply]
    exact (Function.LeftInverse.injective (Matrix.toEuclideanLin_mul_nonsing_inv_apply hM)).eq_iff
  · rw [← Matrix.toEuclideanLin_mul_apply, congruence_mul_transpose A H hH,
      Matrix.toEuclideanLin_mul_apply]
    exact (Function.LeftInverse.injective (Matrix.toEuclideanLin_mul_nonsing_inv_apply hH)).eq_iff

/-- The similarity in (2.23) conjugates the symmetric representative by $H^T$. -/
theorem poissonCongruence_similarity {A M H : Mat} (hH : IsUnit H) (hM : M = H * Hᵀ) :
    (Hᵀ)⁻¹ * (H⁻¹ * A * (Hᵀ)⁻¹) * Hᵀ = M⁻¹ * A := by
  rw [mul_assoc, congruence_mul_transpose A H hH, hM, poisson_inverse_factor H hH, mul_assoc]

/-- **Equation (2.23)** of [elman2014finite]. The symmetric representative is positive
definite, has the spectrum of $M^{-1}A$, and preserves the $A$-energy norm under $H^T$. -/
theorem poissonCongruence_energy_spectrum {A M H : Mat} (hA : A.PosDef) (hH : IsUnit H)
    (hM : M = H * Hᵀ) :
    let B := H⁻¹ * A * (Hᵀ)⁻¹
    B.PosDef ∧ spectrum ℝ (M⁻¹ * A) = spectrum ℝ B ∧
      ∀ x : Vec, poissonEnergyNorm B (L Hᵀ x) = poissonEnergyNorm A x := by
  dsimp only
  have hdet := (Matrix.isUnit_iff_isUnit_det H).mp hH
  have hinv : IsUnit H⁻¹ := by
    rw [Matrix.nonsing_inv_eq_ringInverse]
    exact isUnit_ringInverse.mpr hH
  refine ⟨?_, ?_, fun x => ?_⟩
  · simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_nonsing_inv]
      using hA.mul_mul_conjTranspose_same (Matrix.vecMul_injective_of_isUnit hinv)
  · let U := ((Matrix.isUnit_transpose H).mpr hH).unit
    have hU : (U : Mat) = Hᵀ := ((Matrix.isUnit_transpose H).mpr hH).unit_spec
    have hUi : (↑(U⁻¹) : Mat) = (Hᵀ)⁻¹ := by
      rw [← hU, Matrix.nonsing_inv_eq_ringInverse, Ring.inverse_unit]
    have hconj : (↑(U⁻¹) : Mat) * (H⁻¹ * A * (Hᵀ)⁻¹) * (U : Mat) = M⁻¹ * A := by
      rw [hUi, hU]
      exact poissonCongruence_similarity hH hM
    rw [← hconj, spectrum.units_conjugate']
  · have hinner : inner ℝ (L (H⁻¹ * A * (Hᵀ)⁻¹) (L Hᵀ x)) (L Hᵀ x)
        = inner ℝ (L A x) x := by
      rw [← Matrix.toEuclideanLin_mul_apply, congruence_mul_transpose A H hH,
        Matrix.toEuclideanLin_transpose_inner_right, ← Matrix.toEuclideanLin_mul_apply,
        ← mul_assoc, Matrix.mul_nonsing_inv _ hdet, one_mul]
    simp only [energyNorm, hinner]

/-- **Equation (2.24)** of [elman2014finite]. The effective spectral condition number is
the ratio of the largest to the smallest eigenvalue of the symmetric representative.
For a positive-definite representative of positive dimension, this is its spectral
condition number. -/
noncomputable def poissonEffectiveConditionNumber [NeZero n] (B : Mat) (hB : B.IsHermitian) : ℝ :=
  (Finset.univ.image hB.eigenvalues).max' (Finset.univ_nonempty.image _) /
    (Finset.univ.image hB.eigenvalues).min' (Finset.univ_nonempty.image _)

/-- **Remark 2.5** of [elman2014finite]. The SPD families $A_h$ and $M_h$ are
spectrally equivalent when their quadratic forms are bounded above and below
by positive multiples of each other with constants independent of $h$. -/
def spectrallyEquivalent {ι : Type*} {dim : ι → ℕ}
    (A M : (i : ι) → Matrix (Fin (dim i)) (Fin (dim i)) ℝ) : Prop :=
  (∀ i, (A i).PosDef ∧ (M i).PosDef) ∧
    ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∀ i (x : Fin (dim i) → ℝ),
      c * ((M i) *ᵥ x ⬝ᵥ x) ≤ (A i) *ᵥ x ⬝ᵥ x ∧
        (A i) *ᵥ x ⬝ᵥ x ≤ C * ((M i) *ᵥ x ⬝ᵥ x)

/-- Under the uniform quadratic bounds of (2.26), every preconditioned eigenvalue
is real and lies in an interval independent of the mesh. -/
theorem spectrallyEquivalent_uniform_spectrum {ι : Type*} {dim : ι → ℕ}
    {A M : (i : ι) → Matrix (Fin (dim i)) (Fin (dim i)) ℝ}
    (h : spectrallyEquivalent A M) :
    ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∀ i,
      spectrum ℂ (Matrix.complexify ((M i)⁻¹ * A i)) ⊆ Complex.ofReal '' Set.Icc c C := by
  obtain ⟨hPD, c, C, hc, hcC, hbounds⟩ := h
  exact ⟨c, C, hc, hcC, fun i =>
    Matrix.spectrum_inv_mul_subset_of_posDef (hPD i).1.1 (hPD i).2
      (fun x => (hbounds i x).1) (fun x => (hbounds i x).2)⟩

private theorem poissonCongruence_spectrum_real_subset {A M H : Mat}
    (hA : A.PosDef) (hH : IsUnit H) (hM : M = H * Hᵀ) {c C : ℝ}
    (hs : spectrum ℂ (Matrix.complexify (M⁻¹ * A)) ⊆ Complex.ofReal '' Set.Icc c C) :
    spectrum ℝ (H⁻¹ * A * (Hᵀ)⁻¹) ⊆ Set.Icc c C := by
  intro t₀ ht₀
  have hr : t₀ ∈ spectrum ℝ (M⁻¹ * A) := by
    rwa [(poissonCongruence_energy_spectrum hA hH hM).2.1]
  have hz := (Matrix.ofReal_mem_spectrum_complexify_iff (M⁻¹ * A) t₀).mpr hr
  obtain ⟨t, ht, he⟩ := hs hz
  simpa only [Complex.ofReal_injective he] using ht

/-- The eigenvalue enclosure for the symmetric representative of the
preconditioned matrix controls its effective condition number. -/
theorem poissonEffectiveConditionNumber_le_of_spectrum [NeZero n] {B : Mat} (hB : B.PosDef)
    {c C : ℝ} (hc : 0 < c) (hcC : c ≤ C) (hs : spectrum ℝ B ⊆ Set.Icc c C) :
    poissonEffectiveConditionNumber B hB.isHermitian ≤ C / c := by
  let S := Finset.univ.image hB.isHermitian.eigenvalues
  have hS : S.Nonempty := Finset.univ_nonempty.image _
  have hb {t : ℝ} (ht : t ∈ S) : t ∈ Set.Icc c C := by
    apply hs
    rw [hB.isHermitian.spectrum_real_eq_range_eigenvalues]
    simpa [S] using ht
  have hlo := (hb (S.min'_mem hS)).1
  have hhi := (hb (S.max'_mem hS)).2
  change S.max' hS / S.min' hS ≤ C / c
  exact (div_le_div_of_nonneg_right hhi (hc.le.trans hlo)).trans
    (div_le_div_of_nonneg_left (hc.le.trans hcC) hc hlo)

/-- The converse form of (2.26) follows from the Rayleigh bounds for the
symmetric representative and the change of variables $H^T x$. -/
theorem poissonSpectralBounds_quadratic {A M H : Mat} (hA : A.PosDef) (hH : IsUnit H)
    (hM : M = H * Hᵀ) {c C : ℝ}
    (hs : spectrum ℂ (Matrix.complexify (M⁻¹ * A)) ⊆ Complex.ofReal '' Set.Icc c C)
    (x : Fin n → ℝ) :
    c * (M *ᵥ x ⬝ᵥ x) ≤ A *ᵥ x ⬝ᵥ x ∧ A *ᵥ x ⬝ᵥ x ≤ C * (M *ᵥ x ⬝ᵥ x) := by
  let B := H⁻¹ * A * (Hᵀ)⁻¹
  let z : Vec := WithLp.toLp 2 x
  let y := L Hᵀ z
  have hC := poissonCongruence_energy_spectrum hA hH hM
  have hB : B.PosDef := hC.1
  have hspec := poissonCongruence_spectrum_real_subset hA hH hM hs
  have hBounds : (L B).IsSymmetricBoundedBy c C :=
    hB.isHermitian.isSymmetricBoundedBy_toEuclideanLin fun i => hspec (by
      rw [hB.isHermitian.spectrum_real_eq_range_eigenvalues]
      exact ⟨i, rfl⟩)
  have hAeq : inner ℝ (L B y) y = A *ᵥ x ⬝ᵥ x := by
    have h := congrArg (fun a : ℝ => a ^ 2) (hC.2.2 z)
    change energyNorm (L B) y ^ 2 = energyNorm (L A) z ^ 2 at h
    rw [hB.isSymmetricCoercive_toEuclideanLin.energyNorm_sq,
      hA.isSymmetricCoercive_toEuclideanLin.energyNorm_sq] at h
    have he : inner ℝ (L A z) z = A *ᵥ x ⬝ᵥ x := EuclideanSpace.inner_toLp_toLp_real _ _
    simpa only [RCLike.re_to_real, he] using h
  have hMeq : ‖y‖ ^ 2 = M *ᵥ x ⬝ᵥ x := by
    rw [← real_inner_self_eq_norm_sq]
    change inner ℝ (L Hᵀ z) (L Hᵀ z) = _
    rw [← toEuclideanLin_transpose_inner_right, transpose_transpose,
      ← toEuclideanLin_mul_apply, ← hM, toEuclideanLin_apply]
    simp only [z, EuclideanSpace.inner_toLp_toLp_real, dotProduct_comm]
  have hl := hBounds.le_re_inner y
  have hu := hBounds.re_inner_le y
  simp only [RCLike.re_to_real, hAeq, hMeq] at hl hu
  exact ⟨hl, hu⟩

/-- **Remark 2.5** of [elman2014finite]. An interval enclosing the preconditioned
spectra of an SPD family gives its uniform quadratic-form comparison. For
each nonempty system the symmetric preconditioned condition number is at
most $C/c$. -/
theorem remark_2_5 {ι : Type*} {dim : ι → ℕ}
    {A M : (i : ι) → Matrix (Fin (dim i)) (Fin (dim i)) ℝ}
    (h : ∀ i, (A i).PosDef ∧ (M i).PosDef)
    {c C : ℝ} (hc : 0 < c) (hcC : c ≤ C)
    (hs : ∀ i, spectrum ℂ (Matrix.complexify ((M i)⁻¹ * A i)) ⊆ Complex.ofReal '' Set.Icc c C) :
    spectrallyEquivalent A M ∧
      ∀ (i : ι) (hi : 0 < dim i) (H : Matrix (Fin (dim i)) (Fin (dim i)) ℝ)
        (hH : IsUnit H) (hM : M i = H * Hᵀ),
        let _ : NeZero (dim i) := ⟨hi.ne'⟩
        let hB := (poissonCongruence_energy_spectrum (h i).1 hH hM).1
        poissonEffectiveConditionNumber _ hB.isHermitian ≤ C / c := by
  constructor
  · refine ⟨h, c, C, hc, hcC, fun i x => ?_⟩
    obtain ⟨W, hW, hM⟩ := Matrix.posDef_iff_exists_isUnit_conjTranspose_mul_self.mp (h i).2
    have hH := (Matrix.isUnit_transpose W).mpr hW
    have hF : M i = Wᵀ * (Wᵀ)ᵀ := by
      simpa only [conjTranspose_eq_transpose_of_trivial, transpose_transpose] using hM.symm
    exact poissonSpectralBounds_quadratic (h i).1 hH hF (hs i) x
  · intro i hi H hH hM
    let _ : NeZero (dim i) := ⟨hi.ne'⟩
    exact poissonEffectiveConditionNumber_le_of_spectrum
      (poissonCongruence_energy_spectrum (h i).1 hH hM).1 hc hcC
      (poissonCongruence_spectrum_real_subset (h i).1 hH hM (hs i))

/-- **Algorithm 2.2** of [elman2014finite]. With $z_k=M^{-1}r_k$, initialize $p_0=z_0$ and
update $u_k,r_k,p_k$ with the PCG step. Applications of $M^{-1}$ are the preconditioner
solves, and the step rules use total scalar division after exact convergence. -/
noncomputable abbrev algorithm_2_2 (A M : Mat) (f u₀ : Vec) (k : ℕ) : Krylov.PCG.State Vec :=
  Krylov.PCG.iterate (L A) (L M⁻¹) f u₀ k

/-- At iteration count zero, Algorithm 2.2 returns the initial iterate, its residual, and
the preconditioned residual. -/
@[simp] theorem algorithm_2_2_zero (A M : Mat) (f u₀ : Vec) :
    algorithm_2_2 A M f u₀ 0 = ⟨u₀, f - L A u₀, L M⁻¹ (f - L A u₀)⟩ := rfl

/-- The preconditioned residual is the unique solution of $Mz_k=r_k$. -/
theorem algorithm_2_2_preconditioned_residual {A M : Mat} (hM : M.PosDef)
    (f u₀ : Vec) (k : ℕ) (z : Vec) :
    L M z = (algorithm_2_2 A M f u₀ k).r ↔
      z = L M⁻¹ (algorithm_2_2 A M f u₀ k).r := by
  constructor
  · intro hz
    rw [← hz, toEuclideanLin_nonsing_inv_mul_apply hM.isUnit]
  · rintro rfl
    exact toEuclideanLin_mul_nonsing_inv_apply hM.isUnit _

/-- The residual stored by PCG is the true residual. -/
theorem algorithm_2_2_residual {A M : Mat} (hM : M.PosDef) (f u₀ : Vec) (k : ℕ) :
    (algorithm_2_2 A M f u₀ k).r = f - L A (algorithm_2_2 A M f u₀ k).x :=
  Krylov.PCG.residual_eq _ _ _ _ hM.isPreconditioner_toEuclideanLin k

/-- Every zero-residual PCG state reached by Algorithm 2.2 is fixed by the subsequent step. -/
theorem algorithm_2_2_succ_of_residual_eq_zero {A M : Mat} {f u₀ : Vec} {k : ℕ}
    (hr : (algorithm_2_2 A M f u₀ k).r = 0) :
    algorithm_2_2 A M f u₀ (k + 1) = algorithm_2_2 A M f u₀ k := by
  have hp : (algorithm_2_2 A M f u₀ k).p = 0 := by
    cases k with
    | zero => simpa [algorithm_2_2_zero] using congrArg (L M⁻¹) hr
    | succ k =>
      unfold algorithm_2_2 at hr ⊢
      rw [Krylov.PCG.iterate_succ] at hr ⊢
      rw [Krylov.PCG.step_p]
      simp [Krylov.PCG.beta, hr]
  unfold algorithm_2_2 at hr hp ⊢
  rw [Krylov.PCG.iterate_succ]
  generalize Krylov.PCG.iterate (L A) (L M⁻¹) f u₀ k = s at hr hp ⊢
  cases s
  simp_all [Krylov.PCG.step, Krylov.PCG.alpha]

/-- The identity preconditioner gives the ordinary CG iterate, residual and direction. -/
theorem algorithm_2_2_identity (A : Mat) (f u₀ : Vec) (k : ℕ) :
    let s := algorithm_2_2 A 1 f u₀ k
    let t := algorithm_2_1 A f u₀ k
    s.x = t.x ∧ s.r = t.r ∧ s.p = t.p := by
  induction k with
  | zero => simp [algorithm_2_1, CG.iterate, CG.init]
  | succ k ih =>
    dsimp only at ih ⊢
    obtain ⟨hx, hr, hp⟩ := ih
    unfold algorithm_2_2 algorithm_2_1 at *
    have hα : Krylov.PCG.alpha (L A) (L ((1 : Mat)⁻¹))
        (Krylov.PCG.iterate (L A) (L ((1 : Mat)⁻¹)) f u₀ k) =
        CG.alpha (L A) (CG.iterate (L A) f u₀ k) := by
      rw [Krylov.PCG.alpha, CG.alpha, hr, hp]
      simp
    have hnext : (Krylov.PCG.iterate (L A) (L ((1 : Mat)⁻¹)) f u₀ (k + 1)).r =
        (CG.iterate (L A) f u₀ (k + 1)).r := by
      rw [Krylov.PCG.iterate_succ, Krylov.PCG.step_r, CG.iterate_succ_r, hr, hp, hα]
    refine ⟨?_, hnext, ?_⟩
    · rw [Krylov.PCG.iterate_succ, Krylov.PCG.step_x, CG.iterate_succ_x, hx, hp, hα]
    · rw [Krylov.PCG.iterate_succ, Krylov.PCG.step_p, ← Krylov.PCG.iterate_succ,
        CG.iterate_succ_p, Krylov.PCG.beta, ← Krylov.PCG.iterate_succ, hnext, hr, hp,
        CG.beta_iterate]
      simp

/-- When $M=A$, a single PCG step reaches the solution, including an exact initial guess. -/
theorem algorithm_2_2_exact_preconditioner {A : Mat} {f u₀ u : Vec} (hA : A.PosDef)
    (hu : L A u = f) : (algorithm_2_2 A A f u₀ 1).x = u := by
  have hz : L A⁻¹ (f - L A u₀) = u - u₀ := by
    rw [← hu, ← map_sub, Matrix.toEuclideanLin_nonsing_inv_mul_apply hA.isUnit]
  have hr : f - L A u₀ = L A (u - u₀) := by rw [map_sub, hu]
  by_cases he : u - u₀ = 0
  · have he' := sub_eq_zero.mp he
    subst u
    simp [algorithm_2_2, Krylov.PCG.step_x, Krylov.PCG.iterate,
      Krylov.PCG.init, hu]
  · have hn : inner ℝ (L A (u - u₀)) (u - u₀) ≠ 0 := by
      obtain ⟨c, hc, hcoer⟩ := hA.isSymmetricCoercive_toEuclideanLin.isCoercive
      have hpos := lt_of_lt_of_le (mul_pos hc (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr he)))
        (hcoer (u - u₀))
      exact ne_of_gt (show 0 < inner ℝ (L A (u - u₀)) (u - u₀) from hpos)
    unfold algorithm_2_2
    rw [Krylov.PCG.iterate_succ, Krylov.PCG.step_x]
    change u₀ + (inner ℝ (f - L A u₀) (L A⁻¹ (f - L A u₀)) /
      inner ℝ (L A (L A⁻¹ (f - L A u₀))) (L A⁻¹ (f - L A u₀))) •
        L A⁻¹ (f - L A u₀) = u
    rw [hz, hr, div_self hn, one_smul, add_sub_cancel]

/-- **Equations (2.27) and (2.29)** of [elman2014finite]. Iterate the affine map with
linear part $G=I-M^{-1}A$ and constant part $M^{-1}f$ from the given initial vector. -/
noncomputable def poissonStationaryIteration {A : Mat} (s : Stationary.Splitting A)
    (f u₀ : Fin n → ℝ) (k : ℕ) : Fin n → ℝ :=
  (fun x => s.iterationOperator *ᵥ x + s.m⁻¹ *ᵥ f)^[k] u₀

/-- The stationary iteration at count zero equals its initial vector $u_0$. -/
@[simp] theorem poissonStationaryIteration_zero {A : Mat} (s : Stationary.Splitting A)
    (f u₀ : Fin n → ℝ) : poissonStationaryIteration s f u₀ 0 = u₀ := rfl

private theorem poisson_iterationOperator {A : Mat} (s : Stationary.Splitting A) :
    s.iterationOperator = 1 - s.m⁻¹ * A := by
  rw [Stationary.Splitting.iterationOperator, Matrix.nonsing_inv_eq_ringInverse]

/-- The stationary step can be written as a solve against the splitting remainder or as
a preconditioned residual correction. -/
theorem poissonStationaryIteration_succ {A : Mat} (s : Stationary.Splitting A)
    (f u₀ : Fin n → ℝ) (k : ℕ) :
    let x := poissonStationaryIteration s f u₀ k
    poissonStationaryIteration s f u₀ (k + 1) = s.m⁻¹ *ᵥ (s.n *ᵥ x + f) ∧
      poissonStationaryIteration s f u₀ (k + 1) = x + s.m⁻¹ *ᵥ (f - A *ᵥ x) := by
  dsimp only [poissonStationaryIteration]
  rw [Function.iterate_succ_apply']
  constructor
  · rw [s.iterationOperator_eq, ← Matrix.nonsing_inv_eq_ringInverse, mulVec_add, mulVec_mulVec]
  · rw [poisson_iterationOperator, sub_mulVec, one_mulVec, mulVec_sub, mulVec_mulVec]
    abel

/-- **Equation (2.28)** of [elman2014finite]. The stationary error is propagated by $G^k$. -/
theorem poissonStationary_error {A : Mat} (s : Stationary.Splitting A)
    {f u : Fin n → ℝ} (hu : A *ᵥ u = f) (u₀ : Fin n → ℝ) (k : ℕ) :
    u - poissonStationaryIteration s f u₀ k = (s.iterationOperator ^ k) *ᵥ (u - u₀) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ← mulVec_mulVec, ← ih, (poissonStationaryIteration_succ s f u₀ k).2,
      poisson_iterationOperator, sub_mulVec, one_mulVec, ← mulVec_mulVec, mulVec_sub,
      mulVec_sub, hu, mulVec_sub]
    abel

/-- The stationary iteration converges to the solution from every initial vector exactly
when its iteration matrix has spectral radius less than one. -/
theorem poissonStationary_error_convergence {A : Mat} (s : Stationary.Splitting A)
    {f u : Fin n → ℝ} (hu : A *ᵥ u = f) :
    (∀ u₀, Filter.Tendsto (fun k => poissonStationaryIteration s f u₀ k)
      Filter.atTop (nhds u)) ↔ Matrix.complexSpectralRadius s.iterationOperator < 1 := by
  rw [← Matrix.tendsto_pow_iff_complexSpectralRadius_lt_one,
    Matrix.tendsto_pow_zero_iff_forall_mulVec]
  constructor
  · intro h x
    have hx := Filter.Tendsto.const_sub u (h (u - x))
    simpa only [sub_self, poissonStationary_error s hu, sub_sub_cancel] using hx
  · intro h u₀
    have hx := Filter.Tendsto.const_sub u (h (u - u₀))
    simpa only [sub_zero, ← poissonStationary_error s hu, sub_sub_cancel] using hx

/-- For a general splitting the relevant eigenvalue region for $M^{-1}A$ is the open
unit disk centered at one. -/
theorem poissonStationary_spectral_criterion [NeZero n] {A : Mat} (s : Stationary.Splitting A) :
    Matrix.complexSpectralRadius s.iterationOperator < 1 ↔
      ∀ μ ∈ spectrum ℂ (Matrix.complexify (s.m⁻¹ * A)), ‖1 - μ‖ < 1 := by
  rw [Matrix.complexSpectralRadius_lt_one_iff_forall_norm_lt, poisson_iterationOperator]
  have hG : 1 - s.m⁻¹ * A = (1 : ℝ) • 1 + (-1 : ℝ) • (s.m⁻¹ * A) := by
    simp [sub_eq_add_neg]
  rw [hG, Matrix.spectrum_complexify_affine _ (by norm_num : (-1 : ℝ) ≠ 0)]
  simp [sub_eq_add_neg]

/-- If the complex spectrum of the preconditioned matrix is real, the stationary
convergence criterion reduces to the real interval $(0,2)$. -/
theorem poissonStationary_spectral_criterion_real [NeZero n] {A : Mat}
    (s : Stationary.Splitting A)
    (hreal : spectrum ℂ (Matrix.complexify (s.m⁻¹ * A)) ⊆ Complex.ofReal '' (Set.univ : Set ℝ)) :
    Matrix.complexSpectralRadius s.iterationOperator < 1 ↔
      spectrum ℝ (s.m⁻¹ * A) ⊆ Set.Ioo 0 2 := by
  rw [poissonStationary_spectral_criterion]
  constructor
  · intro h x hx
    have hnorm := h (x : ℂ) ((Matrix.ofReal_mem_spectrum_complexify_iff _ _).mpr hx)
    have habs : |1 - x| < 1 := by
      simpa only [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        using hnorm
    exact ⟨by linarith [(abs_lt.mp habs).2], by linarith [(abs_lt.mp habs).1]⟩
  · intro h μ hμ
    obtain ⟨x, -, rfl⟩ := hreal hμ
    have hx := h ((Matrix.ofReal_mem_spectrum_complexify_iff _ _).mp hμ)
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]
    exact ⟨by linarith [hx.2], by linarith [hx.1]⟩

/-- An SPD system with SPD preconditioner has real spectrum and hence the same
real-interval convergence criterion. -/
theorem poissonStationary_spectral_criterion_posDef [NeZero n] {A : Mat}
    (s : Stationary.Splitting A) (hA : A.PosDef) (hM : s.m.PosDef) :
    Matrix.complexSpectralRadius s.iterationOperator < 1 ↔
      spectrum ℝ (s.m⁻¹ * A) ⊆ Set.Ioo 0 2 := by
  refine poissonStationary_spectral_criterion_real s (fun μ hμ => ?_)
  obtain ⟨x, -, rfl⟩ := Matrix.exists_pos_ofReal_eq_of_mem_spectrum_inv_mul hA hM hμ
  exact ⟨x, Set.mem_univ _, rfl⟩

/-- Damped Jacobi with $M=\theta D$ and forward Gauss–Seidel with $M=D+L$. The parameter
used by Jacobi over-relaxation is $\omega=1/\theta$. -/
noncomputable def poissonJacobiGaussSeidelSplittings (A : Mat) (hD : IsUnit (diagPart A))
    {θ : ℝ} (hθ : θ ≠ 0) : Stationary.Splitting A × Stationary.Splitting A :=
  (Matrix.jorSplitting A hD (inv_ne_zero hθ), Matrix.gaussSeidelSplitting A hD)

/-- The two splittings use the diagonal and the lower triangular part, respectively. -/
theorem poissonJacobiGaussSeidelSplittings_m (A : Mat) (hD : IsUnit (diagPart A))
    {θ : ℝ} (hθ : θ ≠ 0) :
    (poissonJacobiGaussSeidelSplittings A hD hθ).1.m = θ • diagPart A ∧
      (poissonJacobiGaussSeidelSplittings A hD hθ).2.m = diagPart A + strictLower A := by
  simp [poissonJacobiGaussSeidelSplittings, Matrix.jorSplitting, Matrix.gaussSeidelSplitting]

/-- **Algorithm 2.2 and Problem 2.7** of [elman2014finite]. The CG iterates and directions
in the congruence coordinates are obtained by applying $H^T$, and the CG residuals by
applying $H^{-1}$, to their PCG counterparts. -/
theorem algorithm_2_2_eq_congruenceCG {A M H : Mat} (hH : IsUnit H) (hM : M = H * Hᵀ)
    (f u₀ : Vec) (k : ℕ) :
    let s := algorithm_2_2 A M f u₀ k
    let t := algorithm_2_1 (H⁻¹ * A * (Hᵀ)⁻¹) (L H⁻¹ f) (L Hᵀ u₀) k
    L Hᵀ s.x = t.x ∧ L H⁻¹ s.r = t.r ∧ L Hᵀ s.p = t.p := by
  let B := H⁻¹ * A * (Hᵀ)⁻¹
  have hcomp (x : Vec) : L B (L Hᵀ x) = L H⁻¹ (L A x) := by
    rw [← toEuclideanLin_mul_apply, show B * Hᵀ = H⁻¹ * A from
      congruence_mul_transpose A H hH, toEuclideanLin_mul_apply]
  have hz (r : Vec) : L Hᵀ (L M⁻¹ r) = L H⁻¹ r := by
    rw [← toEuclideanLin_mul_apply, hM, poisson_inverse_factor H hH, ← mul_assoc,
      mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp ((isUnit_transpose H).mpr hH)), one_mul]
  have hnum (r : Vec) : inner ℝ (L H⁻¹ r) (L H⁻¹ r) = inner ℝ r (L M⁻¹ r) := by
    conv_lhs => arg 3; rw [← hz]
    rw [toEuclideanLin_transpose_inner_right, ← toEuclideanLin_mul_apply,
      mul_nonsing_inv _ ((isUnit_iff_isUnit_det H).mp hH), toEuclideanLin_one,
      LinearMap.id_apply]
  have hden (p : Vec) : inner ℝ (L B (L Hᵀ p)) (L Hᵀ p) = inner ℝ (L A p) p := by
    rw [hcomp, toEuclideanLin_transpose_inner_right, ← toEuclideanLin_mul_apply,
      mul_nonsing_inv _ ((isUnit_iff_isUnit_det H).mp hH), toEuclideanLin_one,
      LinearMap.id_apply]
  induction k with
  | zero =>
    simp only [algorithm_2_2_zero, algorithm_2_1_zero]
    rw [show L (H⁻¹ * A * (Hᵀ)⁻¹) (L Hᵀ u₀) = L H⁻¹ (L A u₀) from hcomp u₀,
      ← map_sub, hz]
    simp
  | succ k ih =>
    obtain ⟨hx, hr, hp⟩ := ih
    unfold algorithm_2_2 algorithm_2_1 at *
    let s := Krylov.PCG.iterate (L A) (L M⁻¹) f u₀ k
    let t := CG.iterate (L B) (L H⁻¹ f) (L Hᵀ u₀) k
    have hα : Krylov.PCG.alpha (L A) (L M⁻¹) s = CG.alpha (L B) t := by
      rw [Krylov.PCG.alpha, CG.alpha, ← hr, ← hp, hnum, hden]
    have hnext : L H⁻¹ (Krylov.PCG.iterate (L A) (L M⁻¹) f u₀ (k + 1)).r =
        (CG.iterate (L B) (L H⁻¹ f) (L Hᵀ u₀) (k + 1)).r := by
      rw [Krylov.PCG.iterate_succ, Krylov.PCG.step_r, CG.iterate_succ_r, map_sub,
        map_smul, hr, ← hp, hcomp]
      change _ - Krylov.PCG.alpha (L A) (L M⁻¹) s • _ = _
      rw [hα]
    refine ⟨?_, hnext, ?_⟩
    · rw [Krylov.PCG.iterate_succ, Krylov.PCG.step_x, CG.iterate_succ_x, map_add, map_smul,
        hx, hp, hα]
    · rw [Krylov.PCG.iterate_succ, Krylov.PCG.step_p, map_add, map_smul, hz,
        ← Krylov.PCG.iterate_succ, hnext, hp, CG.iterate_succ_p, CG.beta_iterate,
        ← hnext, ← hr, hnum, hnum, Krylov.PCG.beta, ← Krylov.PCG.iterate_succ]

private theorem poissonQuadratic_lower {A M : Mat} (hA : A.PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : Vec, c * inner ℝ (L M x) x ≤ inner ℝ (L A x) x := by
  obtain ⟨a, ha, hlow⟩ := hA.isSymmetricCoercive_toEuclideanLin.isCoercive
  let T := (L M).toContinuousLinearMap
  let d := max 1 ‖T‖
  have hd : 0 < d := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨a / d, div_pos ha hd, fun x => ?_⟩
  have hhi : inner ℝ (L M x) x ≤ d * ‖x‖ ^ 2 := by
    calc
      _ ≤ ‖T x‖ * ‖x‖ := real_inner_le_norm _ _
      _ ≤ (‖T‖ * ‖x‖) * ‖x‖ := mul_le_mul_of_nonneg_right (T.le_opNorm x) (norm_nonneg _)
      _ ≤ d * ‖x‖ ^ 2 := by
        rw [mul_assoc, ← pow_two]
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)
  calc
    _ ≤ (a / d) * (d * ‖x‖ ^ 2) := mul_le_mul_of_nonneg_left hhi (div_nonneg ha.le hd.le)
    _ = a * ‖x‖ ^ 2 := by field_simp
    _ ≤ _ := hlow x

/-- PCG is the Galerkin iterate over the left-preconditioned Krylov space. In particular,
it minimizes the original $A$-energy error over its affine translate by $u_0$. -/
theorem pcg_poisson_optimality {A M : Mat} (hA : A.PosDef) (hM : M.PosDef)
    (f u₀ : Vec) (k : ℕ) :
    IsGalerkin (L A) f u₀ (poissonKrylovSubspace (M⁻¹ * A) (L M⁻¹ (f - L A u₀)) k)
      (algorithm_2_2 A M f u₀ k).x := by
  obtain ⟨c, hc, hcoer⟩ := poissonQuadratic_lower (M := M) hA
  rw [poissonKrylovSubspace, Matrix.toEuclideanLin_mul]
  exact Krylov.PCG.isGalerkinIterate hM.isPreconditioner_toEuclideanLin
    hA.isSymmetricCoercive_toEuclideanLin.isSymmetric hc hcoer k

/-- The PCG energy error is no larger than that of any vector in its affine Krylov space. -/
theorem pcg_poisson_energy_min {A M : Mat} (hA : A.PosDef) (hM : M.PosDef)
    {f u₀ u : Vec} (hu : L A u = f) (k : ℕ) {y : Vec}
    (hy : y - u₀ ∈ poissonKrylovSubspace (M⁻¹ * A) (L M⁻¹ (f - L A u₀)) k) :
    poissonEnergyNorm A (u - (algorithm_2_2 A M f u₀ k).x) ≤ poissonEnergyNorm A (u - y) :=
  (IsGalerkin.iff_energyNorm_min hA.isSymmetricCoercive_toEuclideanLin hu).mp
    (pcg_poisson_optimality hA hM f u₀ k) |>.2 y hy

private theorem poisson_aeval_intertwine {B C T : Vec →ₗ[ℝ] Vec}
    (h : ∀ x, T (B x) = C (T x)) (p : ℝ[X]) (x : Vec) :
    T (aeval B p x) = aeval C p (T x) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, LinearMap.add_apply, hp, hq]
  | monomial j a =>
    have hp (k : ℕ) : T ((B ^ k) x) = (C ^ k) (T x) := by
      induction k with
      | zero => rfl
      | succ k ih => rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, h, ih]
    simp only [aeval_monomial, Algebra.algebraMap_eq_smul_one, Module.End.mul_apply,
      LinearMap.smul_apply, Module.End.one_apply, map_smul, hp]

/-- **Equation (2.25)** of [elman2014finite]. The same normalized polynomial describes
the error for $M^{-1}A$ and the residual for $AM^{-1}$. -/
theorem pcg_poisson_error_residual_polynomial {A M : Mat} (hA : A.PosDef) (hM : M.PosDef)
    {f u₀ u : Vec} (hu : L A u = f) (k : ℕ) :
    let s := algorithm_2_2 A M f u₀ k
    ∃ p : poissonIterationPolynomials k,
      u - s.x = aeval (L (M⁻¹ * A)) p.1 (u - u₀) ∧
      s.r = aeval (L (A * M⁻¹)) p.1 (f - L A u₀) := by
  intro s
  let B := L (M⁻¹ * A)
  let b := L M⁻¹ f
  have hb : b - B u₀ = L M⁻¹ (f - L A u₀) := by rw [toEuclideanLin_mul_apply, map_sub]
  have hbu : B u = b := by rw [toEuclideanLin_mul_apply, hu]
  have hmem := (pcg_poisson_optimality hA hM f u₀ k).mem
  change s.x - u₀ ∈ Krylov.subspace B (L M⁻¹ (f - L A u₀)) k at hmem
  rw [← hb] at hmem
  obtain ⟨p, hp, hp0, hres⟩ := Krylov.exists_residual_poly hmem
  have hinj : Function.Injective B := by
    rw [show B = _ from toEuclideanLin_mul _ _]
    exact (Function.LeftInverse.injective (toEuclideanLin_mul_nonsing_inv_apply hM.isUnit)).comp
      hA.isSymmetricCoercive_toEuclideanLin.isCoercive.injective
  have he := Krylov.error_eq_aeval_of_injective hinj hbu hres
  refine ⟨⟨p, hp, hp0⟩, he, ?_⟩
  change (algorithm_2_2 A M f u₀ k).r = _
  have hr (v : Vec) : f - L A v = L A (u - v) := by rw [map_sub, hu]
  rw [algorithm_2_2_residual hM, hr, show u - (algorithm_2_2 A M f u₀ k).x = _ from he,
    poisson_aeval_intertwine (C := L (A * M⁻¹))
      (fun x => by simp only [B, toEuclideanLin_mul_apply]), hr]

/-- Theorem 2.4 applies to PCG with the effective spectral condition number of (2.24). -/
theorem pcg_poisson_chebyshev [NeZero n] {A M H : Mat} (hA : A.PosDef) (hH : IsUnit H)
    (hM : M = H * Hᵀ) {f u₀ u : Vec} (hu : L A u = f) (k : ℕ) :
    let hB := (poissonCongruence_energy_spectrum hA hH hM).1
    let κ := poissonEffectiveConditionNumber _ hB.1
    poissonEnergyNorm A (u - (algorithm_2_2 A M f u₀ k).x) ≤
      2 * ((Real.sqrt κ - 1) / (Real.sqrt κ + 1)) ^ k * poissonEnergyNorm A (u - u₀) := by
  intro hB κ
  let S := Finset.univ.image hB.1.eigenvalues
  have hS : S.Nonempty := Finset.univ_nonempty.image _
  have hm {x : ℝ} : x ∈ S ↔ x ∈ spectrum ℝ (H⁻¹ * A * (Hᵀ)⁻¹) := by
    rw [hB.1.spectrum_real_eq_range_eigenvalues]
    simp [S]
  have hbound := theorem_2_4 (u₀ := L Hᵀ u₀) hB
    ((preconditionedPoissonSystems_solution_iff (M := H) hH hH f u).2.mpr hu)
    (hm.mp (S.min'_mem hS)) (hm.mp (S.max'_mem hS))
    (fun x hx => ⟨S.min'_le x (hm.mpr hx), S.le_max' x (hm.mpr hx)⟩) k
  have henergy := (poissonCongruence_energy_spectrum hA hH hM).2.2
  rw [← (algorithm_2_2_eq_congruenceCG hH hM f u₀ k).1, ← map_sub, ← map_sub,
    henergy, henergy] at hbound
  exact hbound

/-- The stationary iteration polynomial is $(1-X)^k$, normalized at zero. -/
noncomputable def poissonStationaryPolynomial (k : ℕ) : poissonIterationPolynomials k :=
  ⟨(1 - X) ^ k, by
    have h : degree (1 - X : ℝ[X]) ≤ (1 : WithBot ℕ) :=
      (degree_sub_le 1 (X : ℝ[X])).trans (max_le (degree_one_le.trans zero_le_one) degree_X_le)
    simpa using degree_pow_le_of_le k h, by simp⟩

private theorem poissonStationaryPolynomial_aeval (B : Vec →ₗ[ℝ] Vec) (k : ℕ) :
    aeval B (poissonStationaryPolynomial k).1 = (1 - B) ^ k := by
  simp [poissonStationaryPolynomial]

/-- The stationary error and residual are obtained by evaluating $(1-X)^k$ at
$M^{-1}A$ and $AM^{-1}$, respectively. -/
theorem poissonStationary_error_residual_polynomial {A : Mat} (s : Stationary.Splitting A)
    {f u : Fin n → ℝ} (hu : A *ᵥ u = f) (u₀ : Fin n → ℝ) (k : ℕ) :
    let p := (poissonStationaryPolynomial k).1
    let x := poissonStationaryIteration s f u₀ k
    WithLp.toLp 2 (u - x) = aeval (L (s.m⁻¹ * A)) p (WithLp.toLp 2 (u - u₀)) ∧
      WithLp.toLp 2 (f - A *ᵥ x) = aeval (L (A * s.m⁻¹)) p (WithLp.toLp 2 (f - A *ᵥ u₀)) := by
  intro p x
  have hG : L s.iterationOperator = 1 - L (s.m⁻¹ * A) := by
    rw [poisson_iterationOperator, map_sub, toEuclideanLin_one]
    rfl
  have he : WithLp.toLp 2 (u - x) = aeval (L (s.m⁻¹ * A)) p (WithLp.toLp 2 (u - u₀)) := by
    rw [poissonStationary_error s hu, ← Matrix.toEuclideanLin_toLp, Matrix.toEuclideanLin_pow,
      hG, poissonStationaryPolynomial_aeval]
  refine ⟨he, ?_⟩
  have hr (v : Fin n → ℝ) :
      WithLp.toLp 2 (f - A *ᵥ v) = L A (WithLp.toLp 2 (u - v)) := by
    rw [toEuclideanLin_toLp, mulVec_sub, hu]
  rw [hr, hr, he, poisson_aeval_intertwine (C := L (A * s.m⁻¹))
    (fun v => by simp only [toEuclideanLin_mul_apply])]

/-- With an SPD splitting preconditioner, PCG has no larger energy error than the
stationary method from the same initial vector at the same step count. -/
theorem pcg_poisson_accelerates_stationary {A : Mat} (s : Stationary.Splitting A)
    (hA : A.PosDef) (hM : s.m.PosDef) {f u : Fin n → ℝ} (hu : A *ᵥ u = f)
    (u₀ : Fin n → ℝ) (k : ℕ) :
    let u' : Vec := WithLp.toLp 2 u
    let f' : Vec := WithLp.toLp 2 f
    let u₀' : Vec := WithLp.toLp 2 u₀
    poissonEnergyNorm A (u' - (algorithm_2_2 A s.m f' u₀' k).x) ≤
      poissonEnergyNorm A (u' - WithLp.toLp 2 (poissonStationaryIteration s f u₀ k)) := by
  intro u' f' u₀'
  let B := L (s.m⁻¹ * A)
  let b := L s.m⁻¹ f'
  let p := poissonStationaryPolynomial k
  have hu' : L A u' = f' := by rw [toEuclideanLin_toLp, hu]
  have hb : b - B u₀' = L s.m⁻¹ (f' - L A u₀') := by rw [toEuclideanLin_mul_apply, map_sub]
  have hbu : B u' = b := by rw [toEuclideanLin_mul_apply, hu']
  have hinj : Function.Injective B := by
    rw [show B = _ from toEuclideanLin_mul _ _]
    exact (Function.LeftInverse.injective (toEuclideanLin_mul_nonsing_inv_apply hM.isUnit)).comp
      hA.isSymmetricCoercive_toEuclideanLin.isCoercive.injective
  obtain ⟨y, hy, hres⟩ := Krylov.exists_mem_of_residual_poly
    (A := B) (b := b) (x₀ := u₀') p.1 p.2.1 p.2.2
  have hey := Krylov.error_eq_aeval_of_injective hinj hbu hres
  have he := (poissonStationary_error_residual_polynomial s hu u₀ k).1
  change u' - WithLp.toLp 2 (poissonStationaryIteration s f u₀ k) =
    aeval B p.1 (u' - u₀') at he
  rw [← he] at hey
  have hy' : y = WithLp.toLp 2 (poissonStationaryIteration s f u₀ k) :=
    (sub_right_inj.mp hey)
  apply pcg_poisson_energy_min hA hM hu' k
  rw [← hy', ← hb]
  exact hy

/-- **Section 2.2.1(i)** of [elman2014finite]. The Jacobi preconditioner is the diagonal
of the coefficient matrix. -/
abbrev poissonDiagonalPreconditioner (A : Mat) : Mat := Matrix.diagPart A

/-- For an SPD coefficient matrix the Jacobi preconditioner is SPD. -/
theorem poissonDiagonalPreconditioner_posDef {A : Mat} (hA : A.PosDef) :
    (poissonDiagonalPreconditioner A).PosDef :=
  Matrix.PosDef.diagonal fun _ => hA.diag_pos

/-- Applying the inverse of the Jacobi preconditioner divides each coordinate by the
corresponding diagonal entry. -/
theorem poissonDiagonalPreconditioner_inv_mulVec {A : Mat} (hA : A.PosDef)
    (x : Fin n → ℝ) (i : Fin n) :
    ((poissonDiagonalPreconditioner A)⁻¹ *ᵥ x) i = x i / A i i := by
  rw [poissonDiagonalPreconditioner, Matrix.inv_diagPart
      (poissonDiagonalPreconditioner_posDef hA).isUnit, Matrix.mulVec_diagonal]
  simp [div_eq_mul_inv, mul_comm]

/-- **Section 2.5.1** of [elman2014finite]. With constant diagonal $d$, damped Jacobi
uses the scalar matrix $(\theta d)I$. -/
theorem poissonJacobiSplitting_constantDiagonal (A : Mat) (hD : IsUnit (diagPart A))
    {θ d : ℝ} (hθ : θ ≠ 0) (hd : ∀ i, A i i = d) :
    (poissonJacobiGaussSeidelSplittings A hD hθ).1.m = (θ * d) • 1 := by
  have hdiag : diagPart A = d • 1 := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [diagPart_apply, hd]
    · simp [diagPart_apply, hij, Matrix.one_apply_ne hij]
  rw [(poissonJacobiGaussSeidelSplittings_m A hD hθ).1, hdiag, smul_smul]

/-! ### Incomplete factorization -/

/-- Scalar tests and square root for the IC(0) recurrence. The same loops can
use exact real arithmetic in the specification or floating-point arithmetic
for evaluation. -/
structure IC0Arithmetic (α : Type*) where
  isZero : α → Bool
  positive : α → Bool
  sqrt : α → α

/-- The first row whose diagonal radicand fails the positivity test. -/
structure IC0Breakdown (n : ℕ) (α : Type*) where
  row : Fin n
  radicand : α
  deriving Repr

/-- Accumulate the prefixes of a dot product in ascending order. Values beyond
the vector length leave the accumulator unchanged. -/
def ic0DotPrefix {α : Type*} [OfNat α 0] [Add α] [Mul α] (u v : Fin n → α) : ℕ → α
  | 0 => 0
  | k + 1 =>
    if hk : k < n then ic0DotPrefix u v k + u ⟨k, hk⟩ * v ⟨k, hk⟩
    else ic0DotPrefix u v k

/-- Over the reals the executable accumulation is the dot product over the
coordinates strictly before the given bound. -/
theorem ic0DotPrefix_eq_sum (u v : Fin n → ℝ) (t : ℕ) :
    ic0DotPrefix u v t = ∑ k : Fin n with k.val < t, u k * v k := by
  induction t with
  | zero => simp [ic0DotPrefix]
  | succ t ih =>
    by_cases ht : t < n
    · have hset : (Finset.univ.filter fun k : Fin n => k.val < t + 1) =
          insert (⟨t, ht⟩ : Fin n) (Finset.univ.filter fun k : Fin n => k.val < t) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        omega
      rw [ic0DotPrefix, dite_eq_left ht, ih, hset, Finset.sum_insert (by simp), add_comm]
    · have hset : (Finset.univ.filter fun k : Fin n => k.val < t + 1) =
          (Finset.univ.filter fun k : Fin n => k.val < t) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hk := k.isLt
        omega
      rw [ic0DotPrefix, dite_eq_right ht, ih, hset]

private theorem ic0DotPrefix_congr {u u' v v' : Fin n → ℝ} {t : ℕ}
    (hu : ∀ k : Fin n, k.val < t → u k = u' k) (hv : ∀ k : Fin n, k.val < t → v k = v' k) :
    ic0DotPrefix u v t = ic0DotPrefix u' v' t := by
  rw [ic0DotPrefix_eq_sum, ic0DotPrefix_eq_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have h := (Finset.mem_filter.mp hk).2
  rw [hu k h, hv k h]

/-- Fill a row before its diagonal. A dropped entry keeps its initial zero.
Earlier rows of the factor are supplied in the matrix $B$. -/
def ic0RowPrefix {α : Type*} [OfNat α 0] [Add α] [Sub α] [Mul α] [Div α]
    (arith : IC0Arithmetic α) (A B : Matrix (Fin n) (Fin n) α) (i : Fin n) :
    ℕ → (Fin n → α)
  | 0 => fun _ => 0
  | k + 1 =>
    let r := ic0RowPrefix arith A B i k
    if hk : k < n then
      let j : Fin n := ⟨k, hk⟩
      if arith.isZero (A i j) then r
      else Function.update r j ((A i j - ic0DotPrefix r (B j) k) / B j j)
    else r

private def ic0SetRow {α : Type*} (B : Matrix (Fin n) (Fin n) α) (i : Fin n)
    (r : Fin n → α) : Matrix (Fin n) (Fin n) α :=
  Matrix.of fun j k => if j = i then r k else B j k

private theorem ic0SetRow_same {α : Type*} (B : Matrix (Fin n) (Fin n) α) (i : Fin n)
    (r : Fin n → α) : ic0SetRow B i r i = r := by
  funext k
  simp [ic0SetRow]

private theorem ic0SetRow_other {α : Type*} (B : Matrix (Fin n) (Fin n) α) {i j : Fin n}
    (r : Fin n → α) (hji : j ≠ i) : ic0SetRow B i r j = B j := by
  funext k
  simp [ic0SetRow, hji]

/-- Complete a row and report its radicand when it fails the pivot test. -/
def ic0CompleteRow {α : Type*} [OfNat α 0] [Add α] [Sub α] [Mul α] [Div α]
    (arith : IC0Arithmetic α) (A B : Matrix (Fin n) (Fin n) α) (i : Fin n) :
    Except (IC0Breakdown n α) (Matrix (Fin n) (Fin n) α) :=
  let r := ic0RowPrefix arith A B i i.val
  let d := A i i - ic0DotPrefix r r i.val
  if arith.positive d then
    .ok (ic0SetRow B i (Function.update r i (arith.sqrt d)))
  else .error ⟨i, d⟩

/-- The first $k$ rows of IC(0). A failed row stops the loop and preserves the
first failure report. -/
def ic0Rows {α : Type*} [OfNat α 0] [Add α] [Sub α] [Mul α] [Div α]
    (arith : IC0Arithmetic α) (A : Matrix (Fin n) (Fin n) α) :
    ℕ → Except (IC0Breakdown n α) (Matrix (Fin n) (Fin n) α)
  | 0 => .ok (fun _ _ => 0)
  | k + 1 => do
    let B ← ic0Rows arith A k
    if hk : k < n then ic0CompleteRow arith A B ⟨k, hk⟩
    else pure B

/-- Exact real tests and square root. -/
noncomputable def ic0RealArithmetic : IC0Arithmetic ℝ := by
  classical
  exact ⟨fun x => decide (x = 0), fun x => decide (0 < x), Real.sqrt⟩

/-- **Algorithm 2.3** of [elman2014finite]. Compute the lower IC(0) factor in
row order. The full numerator $a_{ij} - ∑_{k<j} l_{ik}l_{jk}$ is divided by
$l_{jj}$. Entries before the first retained position contribute zero, so
the loop may start at zero. A nonpositive diagonal radicand reports breakdown. -/
noncomputable def algorithm_2_3 (A : Mat) : Except (IC0Breakdown n ℝ) Mat :=
  ic0Rows ic0RealArithmetic A n

/-- Executable floating-point Algorithm 2.3. A nonpositive, infinite, or NaN
diagonal radicand stops the recurrence. Exact matrix identities are stated
for the real instantiation. -/
def algorithm_2_3_float (A : Matrix (Fin n) (Fin n) Float) :
    Except (IC0Breakdown n Float) (Matrix (Fin n) (Fin n) Float) :=
  ic0Rows ⟨(· == 0), fun x => x.isFinite && decide (0 < x), Float.sqrt⟩ A n

private theorem ic0RowPrefix_real_spec (A B : Mat) (i : Fin n) (t : ℕ) (ht : t ≤ i.val) :
    let r := ic0RowPrefix ic0RealArithmetic A B i t
    (∀ j : Fin n, t ≤ j.val → r j = 0) ∧
      ∀ j : Fin n, j.val < t →
        r j = if A i j = 0 then 0 else
          (A i j - ic0DotPrefix r (B j) j.val) / B j j := by
  classical
  dsimp only
  induction t with
  | zero => simp [ic0RowPrefix]
  | succ t ih =>
    let r := ic0RowPrefix ic0RealArithmetic A B i t
    let R := ic0RowPrefix ic0RealArithmetic A B i (t + 1)
    have htn : t < n := (Nat.lt_of_succ_le ht).trans i.isLt
    let c : Fin n := ⟨t, htn⟩
    obtain ⟨hzero, hrec⟩ := ih (Nat.le_of_succ_le ht)
    have hstep : R = if A i c = 0 then r else
        Function.update r c ((A i c - ic0DotPrefix r (B c) t) / B c c) := by
      change ic0RowPrefix ic0RealArithmetic A B i (t + 1) = _
      rw [ic0RowPrefix, dite_eq_left htn]
      change (if (ic0RealArithmetic.isZero (A i c)) then r else
        Function.update r c ((A i c - ic0DotPrefix r (B c) t) / B c c)) = _
      simp only [ic0RealArithmetic, decide_eq_true_eq]
    have hold (j : Fin n) (hj : j ≠ c) : R j = r j := by
      rw [hstep]
      split <;> simp [Function.update_of_ne hj]
    have hold' (j : Fin n) (hj : j.val ≠ t) : R j = r j :=
      hold j (fun h => hj (congrArg Fin.val h))
    change (∀ j : Fin n, t + 1 ≤ j.val → R j = 0) ∧ _
    refine ⟨fun j hj => (hold' j (by omega)).trans (hzero j (by omega)), ?_⟩
    intro j hj
    change R j = if A i j = 0 then 0 else (A i j - ic0DotPrefix R (B j) j.val) / B j j
    by_cases he : j.val = t
    · have heq : j = c := Fin.ext he
      subst j
      have hsum : ic0DotPrefix R (B c) t = ic0DotPrefix r (B c) t :=
        ic0DotPrefix_congr (fun k hk => hold' k (by omega)) (fun _ _ => rfl)
      change R c = if A i c = 0 then 0 else (A i c - ic0DotPrefix R (B c) t) / B c c
      rw [hsum]
      have hc0 : r c = 0 := hzero c le_rfl
      by_cases hz : A i c = 0
      · simp [hstep, hz, hc0]
      · simp [hstep, hz]
    · have hjt : j.val < t := by omega
      have hsum : ic0DotPrefix R (B j) j.val = ic0DotPrefix r (B j) j.val :=
        ic0DotPrefix_congr (fun k hk => hold' k (by omega)) (fun _ _ => rfl)
      rw [hold' j he, hsum]
      exact hrec j hjt

/-- The entry of a lower-triangular Gram product splits at the column index. -/
private theorem ic0_gram_entry (B : Mat) (i j : Fin n)
    (hrow : ∀ k : Fin n, j < k → B j k = 0) :
    (B * Bᵀ) i j = ic0DotPrefix (B i) (B j) j.val + B i j * B j j := by
  rw [Matrix.mul_apply, ic0DotPrefix_eq_sum]
  simp only [transpose_apply]
  let s := Finset.univ.filter fun k : Fin n => k.val < j.val
  have hnot : j ∉ s := by simp [s]
  calc
    (∑ k : Fin n, B i k * B j k) = ∑ k ∈ insert j s, B i k * B j k := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro k _ hk
      have hjk : j < k := by
        simp only [s, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hk
        exact lt_of_le_of_ne (le_of_not_gt (fun h => hk (Or.inr h))) (fun h => hk (Or.inl h.symm))
      rw [hrow k hjk, mul_zero]
    _ = _ := by rw [Finset.sum_insert hnot, add_comm]

private structure IC0Prefix (A B : Mat) (k : ℕ) : Prop where
  lower : ∀ i j, i < j → B i j = 0
  untouched : ∀ i j, k ≤ i.val → B i j = 0
  diag_pos : ∀ i, i.val < k → 0 < B i i
  dropped : ∀ i j, (i, j) ∈ A.zeroPattern → B i j = 0
  agree : ∀ i j, i.val < k → j ≤ i → (i, j) ∉ A.zeroPattern → (B * Bᵀ) i j = A i j

private theorem ic0CompleteRow_spec {A B C : Mat} (i : Fin n)
    (hB : IC0Prefix A B i.val) (hr : ic0CompleteRow ic0RealArithmetic A B i = .ok C) :
    IC0Prefix A C (i.val + 1) := by
  classical
  let r := ic0RowPrefix ic0RealArithmetic A B i i.val
  let d := A i i - ic0DotPrefix r r i.val
  let D : Mat := ic0SetRow B i (Function.update r i (Real.sqrt d))
  have hrun : ic0CompleteRow ic0RealArithmetic A B i =
      if 0 < d then .ok D else .error ⟨i, d⟩ := by
    change (if ic0RealArithmetic.positive d then Except.ok D
      else Except.error (⟨i, d⟩ : IC0Breakdown n ℝ)) = _
    simp only [ic0RealArithmetic, decide_eq_true_eq]
  rw [hrun] at hr
  split at hr
  · next hd =>
    obtain rfl := Except.ok.inj hr.symm
    obtain ⟨hzero, hrec⟩ := ic0RowPrefix_real_spec A B i i.val le_rfl
    change ∀ j : Fin n, i.val ≤ j.val → r j = 0 at hzero
    change ∀ j : Fin n, j.val < i.val →
      r j = if A i j = 0 then 0 else (A i j - ic0DotPrefix r (B j) j.val) / B j j at hrec
    have hold {j : Fin n} (hj : j ≠ i) : D j = B j := ic0SetRow_other _ _ hj
    have hnew {j : Fin n} (hj : j ≠ i) : D i j = r j := by
      dsimp only [D]
      rw [ic0SetRow_same, Function.update_of_ne hj]
    have hii : D i i = Real.sqrt d := by
      dsimp only [D]
      rw [ic0SetRow_same, Function.update_self]
    have hpre (j : Fin n) (hj : j.val < i.val) : D i j = r j :=
      hnew (fun h => (Nat.ne_of_lt hj) (congrArg Fin.val h))
    have hlow (j k : Fin n) (hjk : j < k) : D j k = 0 := by
      by_cases hj : j = i
      · subst j
        rw [hnew (ne_of_gt hjk)]
        exact hzero k hjk.le
      · rw [hold hj]
        exact hB.lower j k hjk
    refine ⟨hlow, ?_, ?_, ?_, ?_⟩
    · intro j k hj
      have hne : j ≠ i := fun h => by rw [h] at hj; omega
      rw [hold hne]
      exact hB.untouched j k (by omega)
    · intro j hj
      by_cases hji : j = i
      · subst j
        rw [hii]
        exact Real.sqrt_pos.mpr hd
      · rw [hold hji]
        have hne : j.val ≠ i.val := fun h => hji (Fin.ext h)
        exact hB.diag_pos j (by omega)
    · intro j k h
      by_cases hj : j = i
      · subst j
        rw [hnew h.2.symm]
        rcases lt_or_ge k i with hk | hk
        · simpa only [ite_eq_left h.1] using hrec k hk
        · exact hzero k hk
      · rw [hold hj]
        exact hB.dropped j k h
    · intro j k hj hkj hkeep
      by_cases hji : j = i
      · subst j
        rw [ic0_gram_entry D i k (hlow k)]
        rcases eq_or_lt_of_le hkj with he | hk
        · subst k
          rw [ic0DotPrefix_congr hpre hpre, hii, Real.mul_self_sqrt hd.le]
          dsimp only [d]
          ring
        · have hk' : k ≠ i := ne_of_lt hk
          have ha : A i k ≠ 0 := fun h => hkeep ⟨h, hk'.symm⟩
          have hd' : B k k ≠ 0 := (hB.diag_pos k hk).ne'
          rw [hold hk', ic0DotPrefix_congr (fun p hp => hpre p (hp.trans hk))
            (fun _ _ => rfl), hpre k hk, hrec k hk, ite_eq_right ha, div_mul_cancel₀ _ hd']
          ring
      · have hjne : j.val ≠ i.val := fun h => hji (Fin.ext h)
        have hjlt : j.val < i.val := by omega
        have hkne : k ≠ i := fun h => (not_lt_of_ge hkj) (by simpa [h] using hjlt)
        simp only [Matrix.mul_apply, Matrix.transpose_apply]
        rw [hold hji, hold hkne]
        exact hB.agree j k hjlt hkj hkeep
  · contradiction

private theorem ic0Rows_real_spec (A : Mat) (k : ℕ) {B : Mat}
    (hk : k ≤ n) (hr : ic0Rows ic0RealArithmetic A k = .ok B) : IC0Prefix A B k := by
  induction k generalizing B with
  | zero =>
    obtain rfl := Except.ok.inj hr.symm
    exact ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ h => (Nat.not_lt_zero _ h).elim,
      fun _ _ _ => rfl, fun _ _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ k ih =>
    have hkn : k < n := by omega
    cases hB : ic0Rows ic0RealArithmetic A k with
    | error e =>
      rw [ic0Rows, hB] at hr
      change Except.error e = Except.ok B at hr
      contradiction
    | ok B₀ =>
      have hp := ih (Nat.le_of_lt hkn) hB
      have hs : ic0CompleteRow ic0RealArithmetic A B₀ ⟨k, hkn⟩ = .ok B := by
        rw [ic0Rows, hB] at hr
        change (if hk : k < n then ic0CompleteRow ic0RealArithmetic A B₀ ⟨k, hk⟩
          else .ok B₀) = .ok B at hr
        rwa [dite_eq_left hkn] at hr
      exact ic0CompleteRow_spec ⟨k, hkn⟩ hp hs

/-- On success the factor is lower triangular, has a positive diagonal, and
agrees with the symmetric input after multiplying by its transpose at every
retained entry and on the diagonal. -/
theorem algorithm_2_3_isIC0 {A G : Mat} (hA : A.IsSymm)
    (hr : algorithm_2_3 A = .ok G) : A.IsIC0 G ∧ ∀ i, 0 < G i i := by
  have h := ic0Rows_real_spec A n le_rfl hr
  refine ⟨⟨h.lower, h.dropped, ?_⟩, fun i => h.diag_pos i i.isLt⟩
  intro i j hij
  rcases le_or_gt j i with hji | hji
  · exact h.agree i j i.isLt hji hij
  · have hji' : (j, i) ∉ A.zeroPattern := fun ht => hij ⟨(hA.apply j i).trans ht.1, ht.2.symm⟩
    have hs : (G * Gᵀ).IsSymm := by rw [Matrix.IsSymm, transpose_mul, transpose_transpose]
    exact (hs.apply j i).trans ((h.agree j i j.isLt hji.le hji').trans (hA.apply i j))

private theorem ic0CompleteRow_eq_factor {A G B : Mat} (hG : A.IsIC0 G)
    (hdiag : ∀ i, 0 < G i i) (i : Fin n) (hB : ∀ j : Fin n, j < i → B j = G j) :
    ic0CompleteRow ic0RealArithmetic A B i = .ok (ic0SetRow B i (G i)) := by
  classical
  let r := ic0RowPrefix ic0RealArithmetic A B i i.val
  obtain ⟨hz, hrec⟩ := ic0RowPrefix_real_spec A B i i.val le_rfl
  change ∀ j : Fin n, i.val ≤ j.val → r j = 0 at hz
  change ∀ j : Fin n, j.val < i.val →
    r j = if A i j = 0 then 0 else (A i j - ic0DotPrefix r (B j) j.val) / B j j at hrec
  have hearlier (t : ℕ) : ∀ j : Fin n, j.val = t → j < i → r j = G i j := by
    induction t using Nat.strong_induction_on with
    | h t ih =>
      intro j hj hji
      rw [hrec j hji]
      by_cases ha : A i j = 0
      · rw [ite_eq_left ha, hG.l_eq_zero_of_mem i j ⟨ha, ne_of_gt hji⟩]
      · rw [ite_eq_right ha, hB j hji]
        have hsum : ic0DotPrefix r (G j) j.val = ic0DotPrefix (G i) (G j) j.val := by
          refine ic0DotPrefix_congr (fun k hk => ?_) (fun _ _ => rfl)
          exact ih k.val (hk.trans_eq hj) k rfl (hk.trans hji)
        rw [hsum, div_eq_iff (hdiag j).ne']
        have hmatch := hG.agree i j (fun h => ha h.1)
        rw [ic0_gram_entry G i j (hG.l_eq_zero_of_lt j)] at hmatch
        linarith
  have hpre (j : Fin n) (hj : j.val < i.val) : r j = G i j :=
    hearlier j.val j rfl hj
  let d := A i i - ic0DotPrefix r r i.val
  have hd : d = G i i ^ 2 := by
    change A i i - ic0DotPrefix r r i.val = _
    rw [ic0DotPrefix_congr hpre hpre]
    have hmatch := hG.agree i i (Matrix.diag_notMem_zeroPattern A i)
    rw [ic0_gram_entry G i i (hG.l_eq_zero_of_lt i), ← pow_two] at hmatch
    linarith
  have hdpos : 0 < d := hd ▸ sq_pos_of_pos (hdiag i)
  have hrow : Function.update r i (Real.sqrt d) = G i := by
    funext j
    by_cases hji : j = i
    · subst j
      rw [Function.update_self, hd, Real.sqrt_sq (hdiag i).le]
    · rw [Function.update_of_ne hji]
      rcases lt_or_gt_of_ne hji with hj | hj
      · exact hpre j hj
      · rw [hz j hj.le, hG.l_eq_zero_of_lt i j hj]
  change (if ic0RealArithmetic.positive d then
    Except.ok (ic0SetRow B i (Function.update r i (ic0RealArithmetic.sqrt d)))
    else Except.error (⟨i, d⟩ : IC0Breakdown n ℝ)) = Except.ok (ic0SetRow B i (G i))
  simp [ic0RealArithmetic, hdpos, hrow]

/-- Any positive-diagonal factor satisfying the IC(0) equations is computed
by the row recurrence. This gives completeness as well as uniqueness. -/
theorem algorithm_2_3_eq_of_isIC0 {A G : Mat} (hG : A.IsIC0 G)
    (hdiag : ∀ i, 0 < G i i) : algorithm_2_3 A = .ok G := by
  have hrun (k : ℕ) (hk : k ≤ n) : ∃ B : Mat, ic0Rows ic0RealArithmetic A k = .ok B ∧
      ∀ i : Fin n, i.val < k → B i = G i := by
    induction k with
    | zero =>
      exact ⟨fun _ _ => 0, rfl, fun i hi => (Nat.not_lt_zero _ hi).elim⟩
    | succ k ih =>
      have hkn : k < n := by omega
      let i : Fin n := ⟨k, hkn⟩
      obtain ⟨B, hB, happly⟩ := ih (Nat.le_of_lt hkn)
      refine ⟨ic0SetRow B i (G i), ?_, ?_⟩
      · rw [ic0Rows, hB]
        change (if ht : k < n then ic0CompleteRow ic0RealArithmetic A B ⟨k, ht⟩
          else .ok B) = .ok (ic0SetRow B i (G i))
        rw [dite_eq_left hkn]
        exact ic0CompleteRow_eq_factor hG hdiag i happly
      · intro j hj
        by_cases hji : j = i
        · subst j
          exact ic0SetRow_same _ _ _
        · rw [ic0SetRow_other _ _ hji]
          have hv : j.val ≠ k := fun h => hji (Fin.ext h)
          exact happly j (by omega)
  obtain ⟨B, hB, happly⟩ := hrun n le_rfl
  have he : B = G := by ext i j; exact congrFun (happly i i.isLt) j
  exact he ▸ hB

/-- For a symmetric input, an exact successful run is equivalent to the
positive-diagonal IC(0) specification. -/
theorem algorithm_2_3_eq_ok_iff {A G : Mat} (hA : A.IsSymm) :
    algorithm_2_3 A = .ok G ↔ A.IsIC0 G ∧ ∀ i, 0 < G i i :=
  ⟨algorithm_2_3_isIC0 hA, fun ⟨hG, hdiag⟩ => algorithm_2_3_eq_of_isIC0 hG hdiag⟩

/-- The exact IC(0) run succeeds on a Stieltjes matrix. Its output is the
unique incomplete Cholesky factor with a positive diagonal. -/
theorem algorithm_2_3_stieltjes {A : Mat} (hA : A.IsStieltjes) :
    ∃! G : Mat, algorithm_2_3 A = .ok G ∧ A.IsIC0 G ∧ ∀ i, 0 < G i i := by
  obtain ⟨G, hG, hdiag⟩ := hA.exists_isIC (P := A.zeroPattern)
    (fun i j h => ⟨(hA.isSymm.apply i j).trans h.1, h.2.symm⟩)
    (Matrix.diag_notMem_zeroPattern A)
  refine ⟨G, ⟨algorithm_2_3_eq_of_isIC0 hG hdiag, hG, hdiag⟩, ?_⟩
  intro H hH
  exact hH.2.1.eq_of_diag_pos hG (Matrix.diag_notMem_zeroPattern A) hH.2.2 hdiag

/-- The preconditioner associated with a lower incomplete Cholesky factor. -/
def ic0PreconditionerMatrix (G : Mat) : Mat := G * Gᵀ

/-- Return the computed factor and its preconditioner, or report the original
pivot breakdown. -/
noncomputable def ic0FactorAndPreconditioner (A : Mat) :
    Except (IC0Breakdown n ℝ) (Mat × Mat) :=
  (algorithm_2_3 A).map fun G => (G, ic0PreconditionerMatrix G)

/-- A successful result consists of the original factor and its Gram matrix. -/
theorem ic0FactorAndPreconditioner_of_ok {A G : Mat} (h : algorithm_2_3 A = .ok G) :
    ic0FactorAndPreconditioner A = .ok (G, ic0PreconditionerMatrix G) := by
  rw [ic0FactorAndPreconditioner, h]
  rfl

/-- On a successful symmetric run the IC(0) preconditioner is SPD, with no
assumption that the input itself is positive definite. The factor has the
original sparsity and its Gram product agrees on every retained entry. -/
theorem ic0_preconditioner_properties {A G : Mat} (hA : A.IsSymm)
    (hr : algorithm_2_3 A = .ok G) :
    A.IsIC0 G ∧ (ic0PreconditionerMatrix G).PosDef := by
  obtain ⟨hG, hdiag⟩ := algorithm_2_3_isIC0 hA hr
  have hlow : G.IsLowerTriangular := fun i j h => hG.l_eq_zero_of_lt i j h
  have hunit : IsUnit G := hlow.isUnit_iff.mpr fun i => (hdiag i).ne'
  refine ⟨hG, ?_⟩
  have h := Matrix.PosDef.conjTranspose_mul_self Gᵀ
    (Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_transpose G).mpr hunit))
  simpa [ic0PreconditionerMatrix, conjTranspose_eq_transpose_of_trivial] using h

/-- Apply the IC(0) preconditioner by forward substitution with $G$ followed
by backward substitution with $G^T$. -/
noncomputable def ic0ApplyPreconditioner (G : Mat) (b : Fin n → ℝ) : Fin n → ℝ :=
  Gᵀ.backSubst (G.forwardSubst b)

/-- The two triangular solves compute the action of $(GG^T)^{-1}$. -/
theorem ic0ApplyPreconditioner_eq_inv_mulVec {A G : Mat} (hA : A.IsSymm)
    (hr : algorithm_2_3 A = .ok G) (b : Fin n → ℝ) :
    ic0ApplyPreconditioner G b = (ic0PreconditionerMatrix G)⁻¹ *ᵥ b := by
  obtain ⟨hG, hdiag⟩ := algorithm_2_3_isIC0 hA hr
  have hlo : G.IsLowerTriangular := fun i j hij => hG.l_eq_zero_of_lt i j hij
  have hup : Gᵀ.IsUpperTriangular := fun i j hij => hG.l_eq_zero_of_lt j i hij
  have hd : ∀ i, G i i ≠ 0 := fun i => (hdiag i).ne'
  have hu := (ic0_preconditioner_properties hA hr).2.isUnit
  apply (Matrix.mulVec_injective_iff_isUnit.mpr hu)
  have hm : ic0PreconditionerMatrix G *ᵥ ic0ApplyPreconditioner G b = b := by
    unfold ic0PreconditionerMatrix ic0ApplyPreconditioner
    rw [← Matrix.mulVec_mulVec, Matrix.mulVec_backSubst _ hup hd,
      Matrix.mulVec_forwardSubst _ hlo hd]
  rw [hm, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _
    ((Matrix.isUnit_iff_isUnit_det _).mp hu), Matrix.one_mulVec]

/-- A modified incomplete Cholesky factor keeps the original lower pattern
and the original retained off-diagonal equations. On the diagonal, row-sum
preservation replaces exact agreement. -/
def modifiedIncompleteCholesky (A G : Mat) : Prop :=
  G.IsLowerTriangular ∧
    (∀ i j, (i, j) ∈ A.zeroPattern → G i j = 0) ∧
    (∀ i j, i ≠ j → (i, j) ∉ A.zeroPattern → (ic0PreconditionerMatrix G) i j = A i j) ∧
    (ic0PreconditionerMatrix G) *ᵥ (1 : Fin n → ℝ) = A *ᵥ 1

/-- The residual of the modified preconditioner vanishes on the constant
coefficient vector. -/
theorem modifiedIncompleteCholesky_residual_mulVec_one {A G : Mat}
    (h : modifiedIncompleteCholesky A G) :
    (A - ic0PreconditionerMatrix G) *ᵥ (1 : Fin n → ℝ) = 0 := by
  rw [Matrix.sub_mulVec, h.2.2.2, sub_self]

private theorem ic0Rows_error_spec (A : Mat) (k : ℕ) (hk : k ≤ n)
    {e : IC0Breakdown n ℝ} (h : ic0Rows ic0RealArithmetic A k = .error e) :
    e.row.val < k ∧ ∃ B : Mat, ic0Rows ic0RealArithmetic A e.row.val = .ok B ∧
      let r := ic0RowPrefix ic0RealArithmetic A B e.row e.row.val
      e.radicand = A e.row e.row - ic0DotPrefix r r e.row.val ∧ e.radicand ≤ 0 := by
  induction k generalizing e with
  | zero => cases h
  | succ k ih =>
    have hkn : k < n := by omega
    cases hB : ic0Rows ic0RealArithmetic A k with
    | error e₀ =>
      rw [ic0Rows, hB] at h
      change Except.error e₀ = Except.error e at h
      obtain rfl := Except.error.inj h.symm
      have hh := ih (Nat.le_of_lt hkn) hB
      exact ⟨hh.1.trans (Nat.lt_succ_self k), hh.2⟩
    | ok B =>
      rw [ic0Rows, hB] at h
      change (if ht : k < n then ic0CompleteRow ic0RealArithmetic A B ⟨k, ht⟩
        else .ok B) = .error e at h
      rw [dite_eq_left hkn] at h
      let i : Fin n := ⟨k, hkn⟩
      let r := ic0RowPrefix ic0RealArithmetic A B i k
      let d := A i i - ic0DotPrefix r r k
      change (if ic0RealArithmetic.positive d then
        .ok (ic0SetRow B i (Function.update r i (Real.sqrt d)))
        else .error ⟨i, d⟩) = Except.error e at h
      by_cases hd : 0 < d
      · simp [ic0RealArithmetic, hd] at h
      · have he : (⟨i, d⟩ : IC0Breakdown n ℝ) = e := by
          simpa [ic0RealArithmetic, hd] using h
        subst e
        exact ⟨Nat.lt_succ_self k, B, hB, rfl, le_of_not_gt hd⟩

/-- A real breakdown report identifies the first unsuccessful row and its
nonpositive diagonal radicand. The earlier rows were completed successfully. -/
theorem algorithm_2_3_breakdown {A : Mat} {e : IC0Breakdown n ℝ}
    (h : algorithm_2_3 A = .error e) :
    ∃ B : Mat, ic0Rows ic0RealArithmetic A e.row.val = .ok B ∧
      let r := ic0RowPrefix ic0RealArithmetic A B e.row e.row.val
      e.radicand = A e.row e.row - ic0DotPrefix r r e.row.val ∧ e.radicand ≤ 0 :=
  (ic0Rows_error_spec A n le_rfl h).2

/-- A sufficiently large positive diagonal shift yields an exact successful
IC(0) run for a real symmetric matrix with nonpositive off-diagonals. The
shift makes every row strictly diagonally dominant with positive diagonal. -/
theorem algorithm_2_3_exists_diagonal_shift_of_nonpos_offDiag (A : Mat) (hA : A.IsSymm)
    (hZ : ∀ i j, i ≠ j → A i j ≤ 0) :
    ∃ σ : ℝ, 0 < σ ∧ ∃ G : Mat, algorithm_2_3 (A + σ • 1) = .ok G := by
  classical
  let rowBound (i : Fin n) : ℝ := (∑ j ∈ Finset.univ.erase i, ‖A i j‖) + ‖A i i‖
  have hn (i : Fin n) : 0 ≤ rowBound i :=
    add_nonneg (Finset.sum_nonneg fun j _ => norm_nonneg _) (norm_nonneg _)
  let σ := (∑ i, rowBound i) + 1
  have hσ : 0 < σ := by
    dsimp only [σ]
    positivity
  let S : Mat := A + σ • 1
  have hdiag (i : Fin n) : S i i = A i i + σ := by simp [S]
  have hoff (i j : Fin n) (hij : i ≠ j) : S i j = A i j := by
    simp [S, Matrix.one_apply_ne hij]
  have hbound (i : Fin n) : (∑ j ∈ Finset.univ.erase i, ‖A i j‖) < S i i := by
    have hs : rowBound i ≤ ∑ j, rowBound j :=
      Finset.single_le_sum (fun j _ => hn j) (Finset.mem_univ i)
    have ha : -‖A i i‖ ≤ A i i := by
      simpa only [Real.norm_eq_abs] using neg_abs_le (A i i)
    dsimp only [rowBound] at hs
    rw [hdiag]
    dsimp only [σ]
    linarith
  have hpos (i : Fin n) : 0 < S i i :=
    (Finset.sum_nonneg fun j _ => norm_nonneg _).trans_lt (hbound i)
  have hdom : S.IsStrictDiagDominant := by
    apply Matrix.isStrictDiagDominant_iff.mpr
    intro i
    rw [Real.norm_of_nonneg (hpos i).le]
    have he : (∑ j ∈ Finset.univ.erase i, ‖S i j‖) =
        ∑ j ∈ Finset.univ.erase i, ‖A i j‖ := by
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [hoff i j (Finset.mem_erase.mp hj).1.symm]
    rw [he]
    exact hbound i
  have hS : S.IsStieltjes := by
    have hsym : S.IsSymm := hA.add (Matrix.isSymm_one.smul σ)
    refine ⟨hdom.posDef (Matrix.isHermitian_iff_isSymm.mpr hsym) hpos, ?_⟩
    intro i j hij
    rw [hoff i j hij]
    exact hZ i j hij
  obtain ⟨G, hG, _⟩ := algorithm_2_3_stieltjes hS
  exact ⟨σ, hσ, G, hG.1⟩

private theorem abs_ic0DotPrefix_le {u v : Fin n → ℝ} {j : ℕ}
    (hu : ∀ k : Fin n, k.val < j → |u k| ≤ 1)
    (hv : ∀ k : Fin n, k.val < j → |v k| ≤ 1) :
    |ic0DotPrefix u v j| ≤ (n : ℝ) := by
  rw [ic0DotPrefix_eq_sum]
  let I := Finset.univ.filter (fun k : Fin n => k.val < j)
  calc
    |∑ k ∈ I, u k * v k| ≤ ∑ k ∈ I, |u k * v k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ I, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro k hk
      have h := (Finset.mem_filter.mp hk).2
      rw [abs_mul, ← one_mul (1 : ℝ)]
      exact mul_le_mul (hu k h) (hv k h) (abs_nonneg _) zero_le_one
    _ ≤ (n : ℝ) := by
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast (show I.card ≤ n by simpa only [Fintype.card_fin] using Finset.card_le_univ I)

private theorem ic0_rowPrefix_abs_le_one (A B : Mat) (i : Fin n)
    {C D : ℝ} (hCD : C + n ≤ D) (hD : 0 < D)
    (hA : ∀ j : Fin n, j < i → |A i j| ≤ C)
    (hdiag : ∀ j : Fin n, j < i → D ≤ B j j)
    (hoff : ∀ j k : Fin n, j < i → k < j → |B j k| ≤ 1)
    (t : ℕ) (ht : t ≤ i.val) :
    ∀ j : Fin n, |ic0RowPrefix ic0RealArithmetic A B i t j| ≤ 1 := by
  classical
  induction t with
  | zero => simp [ic0RowPrefix]
  | succ t ih =>
    have hti : t < i.val := by omega
    have htn : t < n := hti.trans i.isLt
    let j : Fin n := ⟨t, htn⟩
    have hj : j < i := hti
    have hr := ih (by omega)
    let r := ic0RowPrefix ic0RealArithmetic A B i t
    have hstep : ic0RowPrefix ic0RealArithmetic A B i (t + 1) =
        if A i j = 0 then r
        else Function.update r j ((A i j - ic0DotPrefix r (B j) t) / B j j) := by
      rw [ic0RowPrefix, dite_eq_left htn]
      simp only [ic0RealArithmetic, decide_eq_true_eq, r, j]
    intro k
    rw [hstep]
    by_cases hv : A i j = 0
    · simpa only [ite_eq_left hv] using hr k
    rw [ite_eq_right hv]
    by_cases hk : k = j
    · subst k
      rw [Function.update_self, abs_div, abs_of_pos (hD.trans_le (hdiag j hj))]
      apply (div_le_iff₀ (hD.trans_le (hdiag j hj))).mpr
      rw [one_mul]
      have hdot := abs_ic0DotPrefix_le (u := r) (v := B j)
        (fun l _ => hr l) (fun l hl => hoff j l hj hl)
      exact ((abs_sub _ _).trans (add_le_add (hA j hj) hdot)).trans
        (hCD.trans (hdiag j hj))
    · simpa only [Function.update_of_ne hk] using hr k

/-- A uniform bound $C$ on the retained off-diagonal entries and a diagonal
large enough to dominate $(C+n)^2+n$ guarantee positive IC(0) pivots.
The recurrence only uses the lower part of the matrix. -/
theorem algorithm_2_3_ok_of_uniform_diagonal (A : Mat) {C : ℝ} (hC : 0 < C)
    (hA : ∀ i j : Fin n, j < i → |A i j| ≤ C)
    (hdiag : ∀ i : Fin n, (C + n) ^ 2 + n ≤ A i i) :
    ∃ B : Mat, algorithm_2_3 A = .ok B ∧ ∀ i : Fin n, C + n ≤ B i i := by
  classical
  let D := C + (n : ℝ)
  have hD : 0 < D := by dsimp [D]; positivity
  have fill (t : ℕ) (ht : t ≤ n) :
      ∃ B : Mat, ic0Rows ic0RealArithmetic A t = .ok B ∧
        (∀ i : Fin n, i.val < t → D ≤ B i i) ∧
        ∀ i j : Fin n, i.val < t → j < i → |B i j| ≤ 1 := by
    induction t with
    | zero => exact ⟨0, rfl, fun _ h => (Nat.not_lt_zero _ h).elim, fun _ _ h =>
        (Nat.not_lt_zero _ h).elim⟩
    | succ t ih =>
      have htn : t < n := Nat.lt_of_succ_le ht
      obtain ⟨B, hB, hBdiag, hBoff⟩ := ih (Nat.le_of_lt htn)
      let i : Fin n := ⟨t, htn⟩
      let r := ic0RowPrefix ic0RealArithmetic A B i t
      let rad := A i i - ic0DotPrefix r r t
      have hr : ∀ j : Fin n, |r j| ≤ 1 :=
        ic0_rowPrefix_abs_le_one A B i le_rfl hD (hA i) hBdiag hBoff t le_rfl
      have hdot := abs_ic0DotPrefix_le (u := r) (v := r) (j := t)
        (fun j _ => hr j) (fun j _ => hr j)
      have hrad : D ^ 2 ≤ rad := by
        have hh := (le_abs_self (ic0DotPrefix r r t)).trans hdot
        have hi := hdiag i
        change D ^ 2 + n ≤ A i i at hi
        dsimp only [rad]
        linarith only [hh, hi]
      have hp : 0 < rad := (sq_pos_of_pos hD).trans_le hrad
      let F : Mat := Matrix.of fun j k =>
        if j = i then Function.update r i (Real.sqrt rad) k else B j k
      refine ⟨F, ?_, ?_, ?_⟩
      · rw [ic0Rows, hB]
        change (if hh : t < n then ic0CompleteRow ic0RealArithmetic A B ⟨t, hh⟩
          else .ok B) = .ok F
        rw [dite_eq_left htn, ic0CompleteRow]
        change (if ic0RealArithmetic.positive rad then
          (Except.ok F : Except (IC0Breakdown n ℝ) Mat) else Except.error ⟨i, rad⟩) = Except.ok F
        simp [ic0RealArithmetic, hp]
      · intro j hj
        change D ≤ (if j = i then Function.update r i (Real.sqrt rad) j else B j j)
        by_cases hji : j = i
        · subst j
          simp only [Function.update_self]
          exact (Real.sqrt_sq hD.le).symm.trans_le (Real.sqrt_le_sqrt hrad)
        · rw [ite_eq_right hji]
          exact hBdiag j (by
            have he : j.val ≠ t := fun he => hji (Fin.ext he)
            omega)
      · intro j k hj hk
        change |if j = i then Function.update r i (Real.sqrt rad) k else B j k| ≤ 1
        by_cases hji : j = i
        · subst j
          simp only [Function.update_of_ne (ne_of_lt hk)]
          exact hr k
        · rw [ite_eq_right hji]
          exact hBoff j k (by
            have he : j.val ≠ t := fun he => hji (Fin.ext he)
            omega) hk
  obtain ⟨B, hB, hBdiag, _⟩ := fill n le_rfl
  exact ⟨B, hB, fun i => hBdiag i i.isLt⟩

/-- Adding a sufficiently large positive diagonal shift makes every exact
IC(0) pivot positive, including when the retained off-diagonal entries
have mixed signs. -/
theorem ic0_diagonal_shift_general (A : Mat) :
    ∃ σ₀ > (0 : ℝ), ∀ σ ≥ σ₀, ∃ G : Mat, algorithm_2_3 (A + σ • 1) = .ok G := by
  let C := (∑ i : Fin n, ∑ j : Fin n, |A i j|) + 1
  have hC : 0 < C := by
    exact add_pos_of_nonneg_of_pos
      (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _) zero_lt_one
  have hCA (i j : Fin n) : |A i j| ≤ C := by
    calc
      |A i j| ≤ ∑ k : Fin n, |A i k| :=
        Finset.single_le_sum (f := fun k : Fin n => |A i k|)
          (fun k _ => abs_nonneg _) (Finset.mem_univ j)
      _ ≤ ∑ l : Fin n, ∑ k : Fin n, |A l k| :=
        Finset.single_le_sum (f := fun l : Fin n => ∑ k : Fin n, |A l k|)
          (fun l _ => Finset.sum_nonneg fun k _ => abs_nonneg _) (Finset.mem_univ i)
      _ ≤ C := le_add_of_nonneg_right zero_le_one
  refine ⟨(C + n) ^ 2 + n + C, by positivity, fun σ hσ => ?_⟩
  obtain ⟨G, hG, _⟩ := algorithm_2_3_ok_of_uniform_diagonal (A + σ • 1) hC (by
    intro i j hji
    have hne : i ≠ j := (ne_of_gt hji)
    simpa [Matrix.one_apply_ne hne] using hCA i j) (by
    intro i
    have hi := (neg_le_neg (hCA i i)).trans (neg_abs_le (A i i))
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    linarith only [hi, hσ])
  exact ⟨G, hG⟩

section MagnitudeDropping

/-- Magnitude dropping sets coefficients of magnitude below the threshold
to zero. Coefficients at the threshold are retained. -/
noncomputable def choleskyMagnitudeDrop (τ a : ℝ) : ℝ :=
  if |a| < τ then 0 else a

private noncomputable def choleskyCandidate (A B : Mat) (r : Fin n → ℝ) (i j : Fin n) : ℝ :=
  (A i j - ic0DotPrefix r (B j) j.val) / B j j

/-- The unthresholded coefficient from the stored prefixes of the two rows. -/
noncomputable def thresholdCholeskyCandidate (A G : Mat) (i j : Fin n) : ℝ :=
  choleskyCandidate A G (G i) i j

private noncomputable def thresholdRowPrefix (A B : Mat) (τ : ℝ) (i : Fin n) :
    ℕ → (Fin n → ℝ)
  | 0 => fun _ => 0
  | k + 1 =>
    let r := thresholdRowPrefix A B τ i k
    if h : k < n then
      let j : Fin n := ⟨k, h⟩
      Function.update r j (choleskyMagnitudeDrop τ (choleskyCandidate A B r i j))
    else r

private noncomputable def thresholdCompleteRow (A B : Mat) (τ : ℝ) (i : Fin n) :
    Except (IC0Breakdown n ℝ) Mat :=
  let r := thresholdRowPrefix A B τ i i.val
  let d := A i i - ic0DotPrefix r r i.val
  if 0 < d then .ok (ic0SetRow B i (Function.update r i (Real.sqrt d)))
  else .error ⟨i, d⟩

private noncomputable def thresholdRows (A : Mat) (τ : ℝ) : ℕ → Except (IC0Breakdown n ℝ) Mat
  | 0 => .ok 0
  | k + 1 => do
    let B ← thresholdRows A τ k
    if hk : k < n then thresholdCompleteRow A B τ ⟨k, hk⟩
    else pure B

/-- The magnitude-threshold incomplete Cholesky recurrence in §2.2.1 of
[elman2014finite]. Each lower off-diagonal candidate can contribute fill.
The diagonal is retained and must have a positive radicand. -/
noncomputable def thresholdCholesky (A : Mat) (τ : ℝ) : Except (IC0Breakdown n ℝ) Mat :=
  thresholdRows A τ n

/-- A positive-diagonal incomplete Cholesky factor computed using a
magnitude threshold on each proposed lower off-diagonal entry. -/
structure IsThresholdCholesky (A : Mat) (τ : ℝ) (G : Mat) : Prop where
  lower : ∀ i j : Fin n, i < j → G i j = 0
  diag_pos : ∀ i, 0 < G i i
  diagonal : ∀ i, (G * Gᵀ) i i = A i i
  offDiag : ∀ i j, j < i → G i j = choleskyMagnitudeDrop τ (thresholdCholeskyCandidate A G i j)

private theorem thresholdRowPrefix_spec (A B : Mat) (τ : ℝ) (i : Fin n) (t : ℕ) (ht : t ≤ n) :
    let r := thresholdRowPrefix A B τ i t
    (∀ j : Fin n, t ≤ j.val → r j = 0) ∧
      ∀ j : Fin n, j.val < t → r j = choleskyMagnitudeDrop τ (choleskyCandidate A B r i j) := by
  classical
  induction t with
  | zero => simp [thresholdRowPrefix]
  | succ t ih =>
    have htn : t < n := Nat.lt_of_succ_le ht
    let j : Fin n := ⟨t, htn⟩
    let r := thresholdRowPrefix A B τ i t
    let u := thresholdRowPrefix A B τ i (t + 1)
    obtain ⟨hz, hr⟩ := ih htn.le
    have hstep : u =
        Function.update r j (choleskyMagnitudeDrop τ (choleskyCandidate A B r i j)) := by
      change thresholdRowPrefix A B τ i (t + 1) = _
      rw [thresholdRowPrefix, dite_eq_left htn]
    have hsame (k : Fin n) (hk : k.val ≠ t) : u k = r k := by
      rw [hstep, Function.update_of_ne (fun h => hk (congrArg Fin.val h))]
    have hc (k : Fin n) (hk : k.val ≤ t) : choleskyCandidate A B u i k =
        choleskyCandidate A B r i k := by
      unfold choleskyCandidate
      rw [ic0DotPrefix_congr (fun l hl => hsame l (by omega)) (fun _ _ => rfl)]
    change (∀ k : Fin n, t + 1 ≤ k.val → u k = 0) ∧
      ∀ k : Fin n, k.val < t + 1 → u k = choleskyMagnitudeDrop τ (choleskyCandidate A B u i k)
    refine ⟨fun k hk => (hsame k (by omega)).trans (hz k (by omega)), ?_⟩
    intro k hk
    rw [hc k (Nat.le_of_lt_succ hk)]
    by_cases h : k = j
    · subst k
      rw [hstep, Function.update_self]
    · have hne : k.val ≠ t := fun he => h (Fin.ext he)
      rw [hsame k hne]
      exact hr k (by omega)

private structure ThresholdPrefix (A : Mat) (τ : ℝ) (G : Mat) (k : ℕ) : Prop where
  lower : ∀ i j : Fin n, i < j → G i j = 0
  diag_pos : ∀ i : Fin n, i.val < k → 0 < G i i
  diagonal : ∀ i : Fin n, i.val < k → (G * Gᵀ) i i = A i i
  offDiag : ∀ i j : Fin n, i.val < k → j < i →
    G i j = choleskyMagnitudeDrop τ (thresholdCholeskyCandidate A G i j)

private theorem thresholdCompleteRow_spec {A B G : Mat} {τ : ℝ} (i : Fin n)
    (hB : ThresholdPrefix A τ B i.val) (hG : thresholdCompleteRow A B τ i = .ok G) :
    ThresholdPrefix A τ G (i.val + 1) := by
  classical
  let r := thresholdRowPrefix A B τ i i.val
  let d := A i i - ic0DotPrefix r r i.val
  let F : Mat := ic0SetRow B i (Function.update r i (Real.sqrt d))
  change (if 0 < d then Except.ok F else Except.error (⟨i, d⟩ : IC0Breakdown n ℝ)) = .ok G at hG
  by_cases hd : 0 < d
  · rw [ite_eq_left hd] at hG
    obtain rfl := Except.ok.inj hG.symm
    obtain ⟨hz, hr⟩ := thresholdRowPrefix_spec A B τ i i.val i.isLt.le
    change ∀ j : Fin n, i.val ≤ j.val → r j = 0 at hz
    change ∀ j : Fin n, j.val < i.val →
      r j = choleskyMagnitudeDrop τ (choleskyCandidate A B r i j) at hr
    have hold {j : Fin n} (hj : j ≠ i) : F j = B j := ic0SetRow_other _ _ hj
    have hnew {j : Fin n} (h : j ≠ i) : F i j = r j := by
      dsimp only [F]
      rw [ic0SetRow_same, Function.update_of_ne h]
    have hii : F i i = Real.sqrt d := by
      dsimp only [F]
      rw [ic0SetRow_same, Function.update_self]
    have hpre (j : Fin n) (hj : j.val < i.val) : F i j = r j := hnew (ne_of_lt hj)
    have hlt (j : Fin n) (hj : j.val < i.val + 1) (hne : j ≠ i) : j.val < i.val := by
      have hv : j.val ≠ i.val := fun he => hne (Fin.ext he)
      omega
    have hlow (j k : Fin n) (hjk : j < k) : F j k = 0 := by
      by_cases he : j = i
      · subst j
        rw [hnew (ne_of_gt hjk)]
        exact hz k hjk.le
      · rw [hold he]
        exact hB.lower j k hjk
    refine ⟨hlow, ?_, ?_, ?_⟩
    · intro j hj
      by_cases he : j = i
      · subst j
        rw [hii]
        exact Real.sqrt_pos.mpr hd
      · rw [hold he]
        exact hB.diag_pos j (hlt j hj he)
    · intro j hj
      by_cases he : j = i
      · subst j
        rw [ic0_gram_entry F i i (hlow i), ic0DotPrefix_congr hpre hpre, hii,
          Real.mul_self_sqrt hd.le]
        dsimp only [d]
        ring
      · simp only [Matrix.mul_apply, Matrix.transpose_apply]
        rw [hold he]
        exact hB.diagonal j (hlt j hj he)
    · intro j k hj hk
      by_cases he : j = i
      · subst j
        rw [hpre k hk, hr k hk]
        simp only [thresholdCholeskyCandidate, choleskyCandidate]
        rw [hold (ne_of_lt hk),
          ic0DotPrefix_congr (fun l hl => hpre l (hl.trans hk)) (fun _ _ => rfl)]
      · have hki : k ≠ i := ne_of_lt (hk.trans (hlt j hj he))
        have h := hB.offDiag j k (hlt j hj he) hk
        simp only [thresholdCholeskyCandidate, choleskyCandidate] at h ⊢
        rw [hold he, hold hki]
        exact h
  · rw [ite_eq_right hd] at hG
    contradiction

private theorem thresholdRows_spec (A : Mat) (τ : ℝ) (k : ℕ) {G : Mat}
    (hk : k ≤ n) (hG : thresholdRows A τ k = .ok G) : ThresholdPrefix A τ G k := by
  induction k generalizing G with
  | zero =>
    obtain rfl := Except.ok.inj hG.symm
    exact ⟨fun i j _ => Matrix.zero_apply i j, fun _ h => (Nat.not_lt_zero _ h).elim,
      fun _ h => (Nat.not_lt_zero _ h).elim, fun _ _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ k ih =>
    have hkn : k < n := Nat.lt_of_succ_le hk
    cases hB : thresholdRows A τ k with
    | error e =>
      rw [thresholdRows, hB] at hG
      change Except.error e = Except.ok G at hG
      contradiction
    | ok B =>
      have hs : thresholdCompleteRow A B τ ⟨k, hkn⟩ = .ok G := by
        rw [thresholdRows, hB] at hG
        change (if h : k < n then thresholdCompleteRow A B τ ⟨k, h⟩ else .ok B) = .ok G at hG
        rwa [dite_eq_left hkn] at hG
      exact thresholdCompleteRow_spec ⟨k, hkn⟩ (ih hkn.le hB) hs

/-- Successful magnitude-threshold factorization satisfies the sequential
drop rule, preserves the Gram diagonal, and has positive pivots. -/
theorem thresholdCholesky_spec {A G : Mat} {τ : ℝ} (hG : thresholdCholesky A τ = .ok G) :
    IsThresholdCholesky A τ G := by
  have h := thresholdRows_spec A τ n le_rfl hG
  exact ⟨h.lower, fun i => h.diag_pos i i.isLt,
    fun i => h.diagonal i i.isLt, fun i j hji => h.offDiag i j i.isLt hji⟩

/-- A stored nonzero lower coefficient meets the requested magnitude threshold. -/
theorem IsThresholdCholesky.threshold_le_abs {A G : Mat} {τ : ℝ}
    (h : IsThresholdCholesky A τ G) {i j : Fin n} (hji : j < i) (hne : G i j ≠ 0) :
    τ ≤ |G i j| := by
  rw [h.offDiag i j hji, choleskyMagnitudeDrop] at hne ⊢
  have hnot : ¬ |thresholdCholeskyCandidate A G i j| < τ := by
    intro hp
    exact hne (ite_eq_left hp)
  rw [ite_eq_right hnot]
  exact le_of_not_gt hnot

/-- The error in a lower Gram entry is controlled by the threshold times
the corresponding diagonal pivot, including entries where fill is dropped. -/
theorem IsThresholdCholesky.abs_gram_error_le {A G : Mat} {τ : ℝ}
    (h : IsThresholdCholesky A τ G) (hτ : 0 ≤ τ) {i j : Fin n} (hji : j < i) :
    |(G * Gᵀ) i j - A i j| ≤ τ * G j j := by
  let c := thresholdCholeskyCandidate A G i j
  have hj := h.diag_pos j
  have hc : c * G j j = A i j - ic0DotPrefix (G i) (G j) j.val :=
    div_mul_cancel₀ _ hj.ne'
  rw [ic0_gram_entry G i j (h.lower j), h.offDiag i j hji]
  change |ic0DotPrefix (G i) (G j) j.val + choleskyMagnitudeDrop τ c * G j j - A i j| ≤ _
  unfold choleskyMagnitudeDrop
  by_cases ht : |c| < τ
  · have he : ic0DotPrefix (G i) (G j) j.val - A i j = -(c * G j j) := by rw [hc]; ring
    rw [ite_eq_left ht, zero_mul, add_zero, he, abs_neg, abs_mul, abs_of_pos hj]
    exact mul_le_mul_of_nonneg_right ht.le hj.le
  · rw [ite_eq_right ht, hc, add_sub_cancel, sub_self, abs_zero]
    exact mul_nonneg hτ hj.le

/-- Every successful factor gives an SPD Gram preconditioner, independently
of the size of its entrywise discrepancy. -/
theorem IsThresholdCholesky.gram_posDef {A G : Mat} {τ : ℝ}
    (h : IsThresholdCholesky A τ G) : (G * Gᵀ).PosDef := by
  have hlower : G.IsLowerTriangular := by
    intro i j hij
    exact h.lower i j hij
  have hG : IsUnit G := hlower.isUnit_iff.mpr fun i => (h.diag_pos i).ne'
  have hGt := (Matrix.isUnit_transpose G).mpr hG
  simpa only [conjTranspose_eq_transpose_of_trivial, transpose_transpose] using
    Matrix.PosDef.conjTranspose_mul_self Gᵀ (Matrix.mulVec_injective_iff_isUnit.mpr hGt)

/-- With zero threshold, every successful run on a symmetric input agrees
with the input in its full Gram product. -/
theorem IsThresholdCholesky.gram_eq_of_zero {A G : Mat}
    (h : IsThresholdCholesky A 0 G) (hA : A.IsSymm) : G * Gᵀ = A := by
  have hlow (i j : Fin n) (hji : j < i) : (G * Gᵀ) i j = A i j := by
    apply sub_eq_zero.mp
    have he := h.abs_gram_error_le le_rfl hji
    rw [zero_mul, abs_nonpos_iff] at he
    exact he
  have hG : (G * Gᵀ).IsSymm := by rw [Matrix.IsSymm, transpose_mul, transpose_transpose]
  ext i j
  rcases lt_trichotomy j i with hji | rfl | hij
  · exact hlow i j hji
  · exact h.diagonal _
  · exact (hG.apply j i).trans ((hlow j i hij).trans (hA.apply i j))

end MagnitudeDropping

/-- Row-sum preservation fixes the modified diagonal discrepancy to the
negative sum of the off-diagonal discrepancies in that row. -/
theorem modifiedIncompleteCholesky_diagonal {A G : Mat} (h : modifiedIncompleteCholesky A G)
    (i : Fin n) :
    (ic0PreconditionerMatrix G - A) i i =
      -(∑ j ∈ Finset.univ.erase i, (ic0PreconditionerMatrix G - A) i j) := by
  have hv : (ic0PreconditionerMatrix G - A) *ᵥ (1 : Fin n → ℝ) = 0 := by
    rw [Matrix.sub_mulVec, h.2.2.2, sub_self]
  have ht := congrFun hv i
  have hsum : ∑ j, (ic0PreconditionerMatrix G - A) i j = 0 := by
    simpa [Matrix.mulVec, dotProduct] using ht
  have he := Finset.sum_erase_add Finset.univ
    (fun j => (ic0PreconditionerMatrix G - A) i j) (Finset.mem_univ i)
  linarith

private abbrev ic0BreakdownExampleMatrix : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, -1, 0, -1; -1, 2, -2, 0; 0, -2, 5, 2; -1, 0, 2, 3]

private theorem ic0BreakdownExample_posDef : ic0BreakdownExampleMatrix.PosDef := by
  let T : Matrix (Fin 4) (Fin 4) ℝ := !![1, 0, 0, 0; -1, 1, 0, 0; 0, -2, 1, 0; -1, -1, 0, 1]
  have hT : T.IsLowerTriangular := by
    intro i j hij
    change (i : Fin 4).val < (j : Fin 4).val at hij
    fin_cases i <;> fin_cases j <;> norm_num at hij <;> norm_num [T]
  have hD (i : Fin 4) : T i i ≠ 0 := by fin_cases i <;> norm_num [T]
  have hgram : T * Tᵀ = ic0BreakdownExampleMatrix := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [T, Matrix.mul_apply, Fin.sum_univ_four]
  have hunit := (Matrix.isUnit_transpose T).mpr (hT.isUnit_iff.mpr hD)
  have h := Matrix.PosDef.conjTranspose_mul_self Tᵀ
    (Matrix.mulVec_injective_iff_isUnit.mpr hunit)
  rw [← hgram]
  simpa [conjTranspose_eq_transpose_of_trivial] using h

private theorem ic0BreakdownExample_no_factor {G : Matrix (Fin 4) (Fin 4) ℝ}
    (hG : ic0BreakdownExampleMatrix.IsIC0 G) (hD : ∀ i, 0 < G i i) : False := by
  let A := ic0BreakdownExampleMatrix
  have hentry (i j : Fin 4) (hkeep : (i, j) ∉ A.zeroPattern) :
      ic0DotPrefix (G i) (G j) j.val + G i j * G j j = A i j :=
    (ic0_gram_entry G i j (hG.l_eq_zero_of_lt j)).symm.trans (hG.agree i j hkeep)
  have hsqrt (x : ℝ) (hx : 0 < x) (hs : x * x = 1) : x = 1 := by
    have he := congrArg Real.sqrt hs
    rwa [← pow_two, Real.sqrt_sq hx.le, Real.sqrt_one] at he
  have hz20 : G 2 0 = 0 := hG.l_eq_zero_of_mem _ _ (by norm_num [A])
  have hz31 : G 3 1 = 0 := hG.l_eq_zero_of_mem _ _ (by norm_num [A])
  have h00 : G 0 0 = 1 := by
    apply hsqrt _ (hD 0)
    have h := hentry 0 0 (Matrix.diag_notMem_zeroPattern A 0)
    norm_num [ic0DotPrefix, A] at h
    exact h
  have h10 : G 1 0 = -1 := by
    have h := hentry 1 0 (by norm_num [A])
    norm_num [ic0DotPrefix, A, h00] at h
    exact h
  have h30 : G 3 0 = -1 := by
    have h := hentry 3 0 (by norm_num [A])
    norm_num [ic0DotPrefix, A, h00] at h
    exact h
  have h11 : G 1 1 = 1 := by
    apply hsqrt _ (hD 1)
    have h := hentry 1 1 (Matrix.diag_notMem_zeroPattern A 1)
    norm_num [ic0DotPrefix, A, h10] at h
    linarith
  have h21 : G 2 1 = -2 := by
    have h := hentry 2 1 (by norm_num [A])
    norm_num [ic0DotPrefix, A, hz20, h11] at h
    exact h
  have h22 : G 2 2 = 1 := by
    apply hsqrt _ (hD 2)
    have h := hentry 2 2 (Matrix.diag_notMem_zeroPattern A 2)
    norm_num [ic0DotPrefix, A, hz20, h21] at h
    linarith
  have h32 : G 3 2 = 2 := by
    have h := hentry 3 2 (by norm_num [A])
    norm_num [ic0DotPrefix, A, h30, hz31, hz20, h22] at h
    exact h
  have h := hentry 3 3 (Matrix.diag_notMem_zeroPattern A 3)
  norm_num [ic0DotPrefix, A, h30, hz31, h32] at h
  nlinarith [sq_nonneg (G 3 3)]

/-- Positive definiteness of the input alone does not prevent IC(0) pivot
breakdown. This four-dimensional symmetric example is a positive-definite
Gram matrix with no positive-diagonal factor in its IC(0) pattern. -/
theorem algorithm_2_3_spd_breakdown_example :
    ∃ A : Matrix (Fin 4) (Fin 4) ℝ, A.PosDef ∧ ∃ e, algorithm_2_3 A = .error e := by
  refine ⟨ic0BreakdownExampleMatrix, ic0BreakdownExample_posDef, ?_⟩
  cases h : algorithm_2_3 ic0BreakdownExampleMatrix with
  | error e => exact ⟨e, rfl⟩
  | ok G =>
    obtain ⟨hG, hD⟩ := algorithm_2_3_isIC0
      (Matrix.isHermitian_iff_isSymm.mp ic0BreakdownExample_posDef.isHermitian) h
    exact (ic0BreakdownExample_no_factor hG hD).elim

end ElmanSilvesterWathen.Chapter02
