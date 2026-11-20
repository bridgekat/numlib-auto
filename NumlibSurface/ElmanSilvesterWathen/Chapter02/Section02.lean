/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter02.Section01
import Numlib.Krylov.Preconditioned
import Numlib.Eigen.Pencil
import Numlib.Stationary.SPD

/-!
# Preconditioning for discrete Poisson problems

Section 2.2 of [elman2014finite], including the left and symmetric preconditioned systems,
Algorithm 2.2, and stationary iteration.

For stationary splittings with complex spectrum, the general convergence condition is
$|1-\lambda|<1$. The interval in the text applies to real spectrum. Algorithm 2.2 extends
exact termination to a fixed number of steps, with a zero search direction at termination.
The preserved energies compare norm to norm. The stationary spectral criterion is stated
for positive dimension, and its convergence characterization also covers dimension zero.

## Not formalized

* Algorithm 2.3 and the properties of incomplete factorizations, domain decomposition,
  and the converse and condition-number clauses of spectral equivalence are pending.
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

@[simp] theorem preconditionedPoissonSystems_left (A M H : Mat) (f : Vec) :
    (preconditionedPoissonSystems A M H f).1 = (M⁻¹ * A, L M⁻¹ f) := rfl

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

/-- **Algorithm 2.2** of [elman2014finite]. With $z_k=M^{-1}r_k$, initialize $p_0=z_0$ and
update $u_k,r_k,p_k$ with the PCG step. Applications of $M^{-1}$ are the preconditioner
solves, and the step rules use total scalar division after exact convergence. -/
noncomputable abbrev algorithm_2_2 (A M : Mat) (f u₀ : Vec) (k : ℕ) : Krylov.PCG.State Vec :=
  Krylov.PCG.iterate (L A) (L M⁻¹) f u₀ k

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

end ElmanSilvesterWathen.Chapter02
