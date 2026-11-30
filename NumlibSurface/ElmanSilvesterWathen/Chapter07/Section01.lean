/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.NumericalAnalysis.LinearAlgebra.Krylov.Convergence.ResidualMinimax
import Numlib.NumericalAnalysis.LinearAlgebra.Krylov.Hessenberg
import Numlib.NumericalAnalysis.LinearAlgebra.Krylov.TransposeFree
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.CStarAlgebra.Spectrum
import Numlib.NumericalAnalysis.LinearAlgebra.Krylov.Convergence.GMRES.BlockBound

/-!
# Elman, Silvester and Wathen, Section 7.1: Krylov subspace methods

GMRES minimizes the Euclidean residual in an affine Krylov space. The Arnoldi
decomposition reduces this minimization to Hessenberg least squares, and normalized
residual polynomials bound the convergence on sets enclosing the spectrum
[elman2014finite].

## Main definitions

* Algorithm 7.1, `ElmanSilvesterWathen.Chapter07.algorithm_7_1`: Arnoldi least squares with
  a relative residual stopping criterion.
* Algorithm 7.2, `ElmanSilvesterWathen.Chapter07.algorithm_7_2`: a guarded BiCG state update.
* Algorithm 7.3, `ElmanSilvesterWathen.Chapter07.algorithm_7_3`: a guarded BiCGSTAB state update.

## Main results

* `ElmanSilvesterWathen.Chapter07.theorem_7_1` gives the complex GMRES spectral minimax bound.
* Theorem 7.2, `ElmanSilvesterWathen.Chapter07.theorem_7_2`: the finite-degree and asymptotic
  Chebyshev bounds for the real-axis ellipse.
* Proposition 7.3, `ElmanSilvesterWathen.Chapter07.proposition_7_3`: the positive symmetric
  part bound, with the equivalent skew-part operator norm.

## Deviations from the source

* **Algorithm 7.1** (reading). The least-squares solve is specified by choice, and the residual
  test uses the Givens recurrence. The initial exact solution and zero Arnoldi remainder stop.
* **Theorem 7.1** (reading). The minimax uses an infimum over complex polynomials.
* **Theorem 7.2** (reading). The finite-degree expression bounds the minimax root, and its
  limiting value bounds the asymptotic factor. For arbitrary complex foci the denominator
  uses the modulus at the exterior Joukowski preimage.
* **Equation (7.10)** (typo). The transpose acts on the current left vector.
* **Equation (7.12)** (correction). The residual is the negative of the trailing projected
  term, with the coefficient determined by the chosen basis scaling.

## Not formalized

* The full recurrence for BiCGSTAB of degree greater than one is cited by the source.
-/

namespace ElmanSilvesterWathen.Chapter07

open Krylov Matrix Polynomial
open scoped Matrix.Norms.L2Operator Topology

variable {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜]

/-- The normal equations in §7.1 of [elman2014finite] for a nonsingular real system are
positive definite and have the same solutions. Their Euclidean condition number is the
square of that of the original matrix. -/
theorem normalEquations_condition (F : Matrix ι ι ℝ) (hF : IsUnit F)
    (f u : EuclideanSpace ℝ ι) :
    (Fᵀ * F).PosDef ∧
      ((Fᵀ * F).toEuclideanLin u = Fᵀ.toEuclideanLin f ↔ F.toEuclideanLin u = f) ∧
      ‖Fᵀ * F‖ * ‖(Fᵀ * F)⁻¹‖ = (‖F‖ * ‖F⁻¹‖) ^ 2 := by
  have hdet := (isUnit_iff_isUnit_det _).mp hF
  have hdetT : IsUnit Fᵀ.det := by simpa only [det_transpose] using hdet
  have hunitT := (isUnit_iff_isUnit_det _).mpr hdetT
  refine ⟨?_, ?_, ?_⟩
  · simpa only [conjTranspose_eq_transpose_of_trivial] using
      (PosDef.conjTranspose_mul_self F (mulVec_injective_iff_isUnit.mpr hF))
  · rw [toEuclideanLin_mul_apply]
    exact (Function.LeftInverse.injective (toEuclideanLin_nonsing_inv_mul_apply hunitT)).eq_iff
  · have hinv : (Fᵀ * F)⁻¹ = F⁻¹ * (F⁻¹)ᵀ := by
      apply inv_eq_left_inv
      rw [transpose_nonsing_inv, Matrix.mul_assoc, nonsing_inv_mul_cancel_left _ _ hdetT,
        nonsing_inv_mul F hdet]
    have hnorm : ‖F⁻¹ * (F⁻¹)ᵀ‖ = ‖F⁻¹‖ * ‖F⁻¹‖ := by
      have h := l2_opNorm_conjTranspose_mul_self (F⁻¹)ᴴ
      rw [conjTranspose_conjTranspose, l2_opNorm_conjTranspose,
        conjTranspose_eq_transpose_of_trivial] at h
      exact h
    rw [hinv, hnorm, ← conjTranspose_eq_transpose_of_trivial F,
      l2_opNorm_conjTranspose_mul_self]
    ring

/-- The CG space for the normal equations starts with the transpose applied to the original
residual, as in §7.1 of [elman2014finite]. -/
theorem normalEquations_krylov (F : Matrix ι ι ℝ) (f u₀ : EuclideanSpace ℝ ι) (k : ℕ) :
    subspace (Fᵀ * F).toEuclideanLin (Fᵀ.toEuclideanLin f - (Fᵀ * F).toEuclideanLin u₀) k =
      subspace (Fᵀ * F).toEuclideanLin (Fᵀ.toEuclideanLin (f - F.toEuclideanLin u₀)) k := by
  rw [map_sub, toEuclideanLin_mul_apply]

/-- **Equation (7.5)** of [elman2014finite]. The GMRES residual norm is attained by a
normalized polynomial of degree at most $k$ and is minimal among all such polynomials. -/
theorem gmres_residualPolynomial {F : Matrix ι ι 𝕜} {b u₀ u : EuclideanSpace 𝕜 ι} {k : ℕ}
    (hu : IsMinResidualIterate F.toEuclideanLin b u₀ k u) :
    let r₀ := b - F.toEuclideanLin u₀
    ∃ p : 𝕜[X], p.degree ≤ k ∧ p.eval 0 = 1 ∧
      b - F.toEuclideanLin u = aeval F.toEuclideanLin p r₀ ∧
      ∀ q : 𝕜[X], q.degree ≤ k → q.eval 0 = 1 →
        ‖aeval F.toEuclideanLin p r₀‖ ≤ ‖aeval F.toEuclideanLin q r₀‖ :=
  Krylov.minResidual_residualPolynomial hu

/-- Successive full GMRES residual norms are nonincreasing. -/
theorem gmres_residual_antitone {F : Matrix ι ι 𝕜} {b u₀ : EuclideanSpace 𝕜 ι}
    {u : ℕ → EuclideanSpace 𝕜 ι} (hu : ∀ k, IsMinResidualIterate F.toEuclideanLin b u₀ k (u k)) :
    Antitone fun k => ‖b - F.toEuclideanLin (u k)‖ :=
  IsMinResidualIterate.norm_residual_antitone hu

/-- For a nonsingular matrix, GMRES reaches the solution by the initial residual's Krylov grade. -/
theorem gmres_eq_at_grade {F : Matrix ι ι 𝕜} (hF : IsUnit F)
    {b u₀ u : EuclideanSpace 𝕜 ι} {k : ℕ}
    (hk : grade F.toEuclideanLin (b - F.toEuclideanLin u₀) ≤ k)
    (hu : IsMinResidualIterate F.toEuclideanLin b u₀ k u) :
    F.toEuclideanLin u = b :=
  hu.apply_eq_of_grade_le hk
    (Function.LeftInverse.injective (F.toEuclideanLin_nonsing_inv_mul_apply hF)).injOn

/-- Full GMRES for a nonsingular system solves it in at most the dimension of the system. -/
theorem gmres_eq_at_dimension {F : Matrix ι ι 𝕜} (hF : IsUnit F)
    {b u₀ u : EuclideanSpace 𝕜 ι}
    (hu : IsMinResidualIterate F.toEuclideanLin b u₀ (Fintype.card ι) u) :
    F.toEuclideanLin u = b := by
  apply gmres_eq_at_grade hF _ hu
  simpa only [finrank_euclideanSpace] using
    grade_le_finrank F.toEuclideanLin (b - F.toEuclideanLin u₀)

/-- **Equations (7.6)–(7.8)** of [elman2014finite]. The spectral minimax value is the
infimum of the uniform bounds on $E$ for complex polynomials of degree at most $k$
and value one at zero. -/
noncomputable abbrev gmresSpectralMinimax := Krylov.residualMinimax

/-- **Theorem 7.1** of [elman2014finite], for complex GMRES. If $F=V\operatorname{diag}(d)V^{-1}$
and the initial residual is nonzero, the relative residual norm is bounded by
$\kappa_2(V)m_k(\sigma(F))$, which is at most $\kappa_2(V)m_k(E)$ for every enclosing set $E$.

**Reading.** The outer minimization is expressed as an infimum, and uniform bounds
provide a meaning for arbitrary enclosing sets. -/
theorem theorem_7_1 {F V : Matrix ι ι ℂ} {d : ι → ℂ}
    (hV : IsUnit V) (hF : F = V * diagonal d * V⁻¹)
    {b u₀ u : EuclideanSpace ℂ ι} {k : ℕ} {E : Set ℂ}
    (hr : b - F.toEuclideanLin u₀ ≠ 0)
    (hu : IsMinResidualIterate F.toEuclideanLin b u₀ k u) (hE : spectrum ℂ F ⊆ E) :
    ‖b - F.toEuclideanLin u‖ / ‖b - F.toEuclideanLin u₀‖ ≤
        ‖V‖ * ‖V⁻¹‖ * gmresSpectralMinimax (spectrum ℂ F) k ∧
      ‖V‖ * ‖V⁻¹‖ * gmresSpectralMinimax (spectrum ℂ F) k ≤
        ‖V‖ * ‖V⁻¹‖ * gmresSpectralMinimax E k := by
  have hκ : 0 ≤ ‖V‖ * ‖V⁻¹‖ := by positivity
  refine ⟨?_, mul_le_mul_of_nonneg_left (residualMinimax_mono hE k) hκ⟩
  have hs : spectrum ℂ F = Set.range d := by
    let e := (similarityAlgEquiv V hV).symm
    have hconj : F = e (diagonal d) := hF.trans (similarityAlgEquiv_symm_apply V hV _).symm
    rw [hconj, AlgEquiv.spectrum_eq, spectrum_diagonal]
  have hbound := Krylov.minResidual_norm_le_of_diagonalizable hV hF hr hu
  refine hbound.trans (mul_le_mul_of_nonneg_left (le_residualMinimax ?_) hκ)
  intro a ha p hp hp₀ hpa
  refine (ciInf_le ?_ ⟨p, hp, hp₀⟩).trans ?_
  · exact ⟨0, fun _ ⟨q, hq⟩ => hq ▸ norm_nonneg _⟩
  · exact (pi_norm_le_iff_of_nonneg ha).2 fun i => hpa _ (hs ▸ Set.mem_range_self i)

omit [DecidableEq ι] in
private theorem norm_realPart_le (z : EuclideanSpace ℂ ι) :
    ‖(WithLp.toLp 2 (fun i => (z i).re) : EuclideanSpace ℝ ι)‖ ≤ ‖z‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  apply Finset.sum_le_sum
  intro i _
  exact pow_le_pow_left₀ (norm_nonneg _) (Complex.abs_re_le_norm (z i)) 2

private noncomputable def realCoefficients (p : ℂ[X]) : ℝ[X] :=
  ⟨AddMonoidAlgebra.ofCoeff (p.coeff.mapRange Complex.re Complex.zero_re)⟩

@[simp] private theorem coeff_realCoefficients (p : ℂ[X]) (j : ℕ) :
    (realCoefficients p).coeff j = (p.coeff j).re := rfl

private theorem degree_realCoefficients_le {p : ℂ[X]} {k : ℕ} (hp : p.degree ≤ k) :
    (realCoefficients p).degree ≤ k := by
  refine (degree_le_iff_coeff_zero _ _).mpr fun j hj => ?_
  simp [(degree_le_iff_coeff_zero _ _).mp hp j hj]

private def complexVector (v : EuclideanSpace ℝ ι) : EuclideanSpace ℂ ι :=
  WithLp.toLp 2 fun i => (v i : ℂ)

omit [DecidableEq ι] in
private theorem norm_complexVector (v : EuclideanSpace ℝ ι) :
    ‖complexVector v‖ = ‖v‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  simp [complexVector]

private theorem realCoefficients_aeval (F : Matrix ι ι ℝ) (v : EuclideanSpace ℝ ι)
    (p : ℂ[X]) {k : ℕ} (hp : p.degree ≤ k) :
    aeval F.toEuclideanLin (realCoefficients p) v =
      WithLp.toLp 2 (fun i => (aeval F.complexify.toEuclideanLin p (complexVector v) i).re) := by
  rw [aeval_eq_sum_range' (Nat.lt_succ_of_le (natDegree_le_of_degree_le
      (degree_realCoefficients_le hp))),
    aeval_eq_sum_range' (Nat.lt_succ_of_le (natDegree_le_of_degree_le hp))]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply]
  ext i
  change PiLp.projₗ 2 (𝕜 := ℝ) (fun _ : ι => ℝ) i (∑ j ∈ Finset.range (k + 1), _) =
    (PiLp.projₗ 2 (𝕜 := ℂ) (fun _ : ι => ℂ) i (∑ j ∈ Finset.range (k + 1), _)).re
  simp only [map_sum, map_smul, Complex.re_sum, PiLp.projₗ_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [← toEuclideanLin_pow, ← toEuclideanLin_pow, ← complexify_pow]
  simp only [coeff_realCoefficients, complexVector, toEuclideanLin_apply, PiLp.toLp_apply,
    complexify_mulVec_ofReal, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero]

/-- **Theorem 7.1** of [elman2014finite] for real GMRES. The real residual norm is bounded
by the complex minimax estimate on the spectrum of the complexified matrix. The real
part of a complex polynomial residual is an admissible real polynomial residual. -/
theorem theorem_7_1_real {F : Matrix ι ι ℝ} {V : Matrix ι ι ℂ} {d : ι → ℂ}
    (hV : IsUnit V) (hF : F.complexify = V * diagonal d * V⁻¹)
    {b u₀ u : EuclideanSpace ℝ ι} {k : ℕ} {E : Set ℂ}
    (hr : b - F.toEuclideanLin u₀ ≠ 0)
    (hu : IsMinResidualIterate F.toEuclideanLin b u₀ k u) (hE : spectrum ℂ F.complexify ⊆ E) :
    ‖b - F.toEuclideanLin u‖ / ‖b - F.toEuclideanLin u₀‖ ≤
        ‖V‖ * ‖V⁻¹‖ * gmresSpectralMinimax (spectrum ℂ F.complexify) k ∧
      ‖V‖ * ‖V⁻¹‖ * gmresSpectralMinimax (spectrum ℂ F.complexify) k ≤
        ‖V‖ * ‖V⁻¹‖ * gmresSpectralMinimax E k := by
  let A := F.complexify.toEuclideanLin
  let r := b - F.toEuclideanLin u₀
  have hstart : complexVector b - A (complexVector u₀) = complexVector r := by
    ext i
    simp [A, r, complexVector, toEuclideanLin_apply, complexify_mulVec_ofReal]
  have hrC : complexVector b - A (complexVector u₀) ≠ 0 := by
    rw [← norm_ne_zero_iff, hstart, norm_complexVector]
    exact norm_ne_zero_iff.mpr hr
  obtain ⟨v, hv⟩ := exists_isMinResidualIterate A (complexVector b) (complexVector u₀) k
  obtain ⟨p, hp, hp₀, hres, _⟩ := gmres_residualPolynomial hv
  have hq₀ : (realCoefficients p).eval 0 = 1 := by
    rw [← coeff_zero_eq_eval_zero, coeff_realCoefficients,
      coeff_zero_eq_eval_zero, hp₀, Complex.one_re]
  have hmin := hu.norm_residual_le_norm_aeval _ (degree_realCoefficients_le hp) hq₀
  rw [realCoefficients_aeval F r p hp] at hmin
  have hcomp := norm_realPart_le (aeval A p (complexVector r))
  have hle : ‖b - F.toEuclideanLin u‖ ≤ ‖complexVector b - A v‖ := by
    rw [hres, hstart]
    exact hmin.trans hcomp
  obtain ⟨hb, h₂⟩ := theorem_7_1 hV hF hrC hv hE
  rw [hstart, norm_complexVector] at hb
  exact ⟨(div_le_div_of_nonneg_right hle (norm_nonneg _)).trans hb, h₂⟩

/-- **Equation (7.8)** of [elman2014finite]. The asymptotic factor on $E$ is the infimum
of the positive-index roots of its spectral minimax values. -/
noncomputable abbrev gmresAsymptoticFactor := Krylov.asymptoticResidualFactor

/-- The minimax roots converge to the asymptotic factor. -/
theorem tendsto_gmresAsymptoticFactor (E : Set ℂ) :
    Filter.Tendsto (fun k : ℕ => gmresSpectralMinimax E k ^ (1 / (k : ℝ))) Filter.atTop
      (𝓝 (gmresAsymptoticFactor E)) :=
  tendsto_asymptoticResidualFactor E

/-- The asymptotic factor of (7.8) vanishes for a finite spectrum excluding zero. -/
theorem gmresAsymptoticFactor_finite {E : Set ℂ} (hE : E.Finite) (h₀ : 0 ∉ E) :
    gmresAsymptoticFactor E = 0 :=
  asymptoticResidualFactor_eq_zero_of_finite hE h₀


open Polynomial.Chebyshev Filter

/-- The normalized Chebyshev polynomial bounds the minimax value on any subset of a
filled complex ellipse that excludes zero. -/
theorem gmresSpectralMinimax_le_ellipse {E : Set ℂ} {c d : ℂ} {A : ℝ}
    (hA : 1 ≤ A) (hd : d ≠ 0) (h0 : 0 ∉ Set.filledEllipse c d A)
    (hE : E ⊆ Set.filledEllipse c d A) (k : ℕ) :
    gmresSpectralMinimax E k ≤
      ((A ^ k + (A ^ k)⁻¹) / 2) / ‖(T ℂ (k : ℤ)).eval (c / d)‖ := by
  have hT := eval_T_sub_div_ne_zero_of_notMem_filledEllipse k hA hd h0
  have h := fun (z : ℂ) (hz : z ∈ E) =>
    norm_eval_shiftedComplex_le_of_mem_filledEllipse k hA hd hT (hE hz)
  simp only [sub_zero, eval_T_joukowski_real k hA] at h
  have hApos : 0 < A := zero_lt_one.trans_le hA
  exact residualMinimax_le (by positivity) (shiftedComplex_degree_le k c d 0)
    (shiftedComplex_eval_self k hd hT) h

private theorem joukowskiParameter {x : ℝ} (hx : 1 ≤ x) :
    let J := x + Real.sqrt (x ^ 2 - 1)
    1 ≤ J ∧ (J + J⁻¹) / 2 = x := by
  dsimp
  have hsq := Real.sq_sqrt (show 0 ≤ x ^ 2 - 1 by nlinarith)
  have hJ : 1 ≤ x + Real.sqrt (x ^ 2 - 1) := by linarith [Real.sqrt_nonneg (x ^ 2 - 1)]
  have hmul : (x - Real.sqrt (x ^ 2 - 1)) * (x + Real.sqrt (x ^ 2 - 1)) = 1 := by
    nlinarith
  have hinv : (x + Real.sqrt (x ^ 2 - 1))⁻¹ = x - Real.sqrt (x ^ 2 - 1) := by
    apply (eq_div_iff (show x + Real.sqrt (x ^ 2 - 1) ≠ 0 by linarith)).2 at hmul
    simpa [one_div] using hmul.symm
  rw [hinv]
  exact ⟨hJ, by ring⟩

private theorem asymptoticResidualFactor_le_of_pow_bound {E : Set ℂ} {M q : ℝ}
    (hM : 0 < M) (hq : 0 ≤ q) (h : ∀ k : ℕ, 0 < k → gmresSpectralMinimax E k ≤ M * q ^ k) :
    gmresAsymptoticFactor E ≤ q := by
  have hlim : Tendsto (fun k : ℕ => M ^ (k : ℝ)⁻¹ * q) atTop (𝓝 q) := by
    have hroot := (((Real.continuous_const_rpow hM.ne').tendsto'
      0 1 (Real.rpow_zero M)).comp (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop))
    simpa using hroot.mul_const q
  refine le_of_tendsto_of_tendsto (tendsto_gmresAsymptoticFactor E) hlim ?_
  filter_upwards [eventually_ne_atTop (0 : ℕ)] with k hk
  rw [one_div]
  refine (Real.rpow_le_rpow (residualMinimax_nonneg E k) (h k hk.pos) (by positivity)).trans_eq ?_
  rw [Real.mul_rpow hM.le (pow_nonneg hq _), ← Real.rpow_natCast,
    ← Real.rpow_mul hq, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hk), Real.rpow_one]

/-- **Theorem 7.2** of [elman2014finite]. Let $c>a\ge d>0$ and let $E$ lie in the filled
ellipse with center $c$, foci $c\pm d$ and semimajor axis $a$. For every positive $k$,
$m_k(E)^{1/k}\le [(A^k+A^{-k})/(C^k+C^{-k})]^{1/k}$, and the asymptotic factor is at most
$A/C$, where $A=a/d+\sqrt{(a/d)^2-1}$ and $C=c/d+\sqrt{(c/d)^2-1}$.

**Reading.** The printed finite-degree expression bounds the root of the minimax value.
The limiting bound applies to both the filled ellipse and its spectral subsets.
The exclusion of zero is explicit in the hypotheses. -/
theorem theorem_7_2 {E : Set ℂ} {a c d : ℝ} (hd : 0 < d) (hda : d ≤ a) (hac : a < c)
    (hE : E ⊆ Set.filledEllipse c d (a / d + Real.sqrt ((a / d) ^ 2 - 1)))
    (h0 : 0 ∉ Set.filledEllipse c d (a / d + Real.sqrt ((a / d) ^ 2 - 1))) :
    let A := a / d + Real.sqrt ((a / d) ^ 2 - 1)
    let C := c / d + Real.sqrt ((c / d) ^ 2 - 1)
    (∀ k : ℕ, 0 < k → gmresSpectralMinimax E k ^ (1 / (k : ℝ)) ≤
      ((A ^ k + (A ^ k)⁻¹) / (C ^ k + (C ^ k)⁻¹)) ^ (1 / (k : ℝ))) ∧
    gmresAsymptoticFactor E ≤ A / C := by
  dsimp only
  let A := a / d + Real.sqrt ((a / d) ^ 2 - 1)
  let C := c / d + Real.sqrt ((c / d) ^ 2 - 1)
  change (∀ k : ℕ, 0 < k → _ ≤ ((A ^ k + (A ^ k)⁻¹) / (C ^ k + (C ^ k)⁻¹)) ^ _) ∧
    gmresAsymptoticFactor E ≤ A / C
  have hA : 1 ≤ A := (joukowskiParameter ((le_div_iff₀ hd).2 (by simpa))).1
  have hCpar := joukowskiParameter ((le_div_iff₀ hd).2 (by simpa using hda.trans hac.le))
  have hC : 1 ≤ C := hCpar.1
  have hCpos : 0 < C := zero_lt_one.trans_le hC
  have hJ : Complex.joukowski (C : ℂ) = (c : ℂ) / d := by
    rw [Complex.joukowski_def, ← Complex.ofReal_inv, ← Complex.ofReal_add]
    exact_mod_cast hCpar.2
  have hb (k : ℕ) : gmresSpectralMinimax E k ≤
      (A ^ k + (A ^ k)⁻¹) / (C ^ k + (C ^ k)⁻¹) := by
    have h := gmresSpectralMinimax_le_ellipse hA (Complex.ofReal_ne_zero.mpr hd.ne') h0 hE k
    rw [← hJ, eval_T_joukowski_nat k (Complex.ofReal_ne_zero.mpr hCpos.ne')] at h
    have hc : ‖((((C ^ k + (C ^ k)⁻¹) / 2 : ℝ) : ℂ))‖ =
        (C ^ k + (C ^ k)⁻¹) / 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    push_cast at hc
    rw [hc, div_div_div_cancel_right₀ (by norm_num : (2 : ℝ) ≠ 0)] at h
    exact h
  refine ⟨fun k _ => Real.rpow_le_rpow (residualMinimax_nonneg E k) (hb k) (by positivity), ?_⟩
  refine asymptoticResidualFactor_le_of_pow_bound (by norm_num : (0 : ℝ) < 2)
    (div_nonneg (by linarith) hCpos.le) fun k _ => ?_
  have hAk : 1 ≤ A ^ k := one_le_pow₀ hA
  have hden : C ^ k ≤ C ^ k + (C ^ k)⁻¹ := le_add_of_nonneg_right (by positivity)
  calc
    gmresSpectralMinimax E k ≤ _ := hb k
    _ ≤ (A ^ k + (A ^ k)⁻¹) / C ^ k :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hden
    _ ≤ (2 * A ^ k) / C ^ k := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      linarith [inv_le_one_of_one_le₀ hAk]
    _ = 2 * (A / C) ^ k := by rw [div_pow, mul_div_assoc]

/-- **Theorem 7.2** of [elman2014finite] for a filled ellipse with a complex center and
focal vector. For a Joukowski preimage $w$ of $c/d$ exterior to the defining annulus,
the finite-degree denominator is $|w^k+w^{-k}|$ and the asymptotic factor is at most
$A/|w|$, where $A$ is the outer radius of the annulus. -/
theorem theorem_7_2_complexEllipse {E : Set ℂ} {c d : ℂ} {A : ℝ}
    (hA : 1 ≤ A) (hd : d ≠ 0) (h₀ : 0 ∉ Set.filledEllipse c d A)
    (hE : E ⊆ Set.filledEllipse c d A) :
    ∃ w : ℂ, Complex.joukowski w = c / d ∧ A < ‖w‖ ∧
      (∀ k : ℕ, gmresSpectralMinimax E k ≤
        (A ^ k + (A ^ k)⁻¹) / ‖w ^ k + (w ^ k)⁻¹‖) ∧
      gmresAsymptoticFactor E ≤ A / ‖w‖ := by
  obtain ⟨w, hw₁, hw⟩ := Complex.exists_joukowski_eq (c / d)
  have hwA : A < ‖w‖ := by
    by_contra! hle
    apply h₀
    rw [Set.mem_filledEllipse_iff_div hd, sub_zero, ← hw]
    exact Set.mem_filledEllipse.mpr
      ⟨w, (inv_le_one_of_one_le₀ hA).trans hw₁, hle, by simp⟩
  have hA₀ : 0 < A := zero_lt_one.trans_le hA
  have hR₁ : 1 < ‖w‖ := hA.trans_lt hwA
  have hw₀ : w ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hR₁)
  have hb (k : ℕ) : gmresSpectralMinimax E k ≤
      (A ^ k + (A ^ k)⁻¹) / ‖w ^ k + (w ^ k)⁻¹‖ := by
    have h := gmresSpectralMinimax_le_ellipse hA hd h₀ hE k
    rw [← hw, eval_T_joukowski_nat k hw₀, norm_div, Complex.norm_ofNat,
      div_div_div_cancel_right₀ (by norm_num : (2 : ℝ) ≠ 0)] at h
    exact h
  refine ⟨w, hw, hwA, hb, ?_⟩
  let B := 1 - ‖w‖⁻¹
  have hB : 0 < B := sub_pos.mpr (inv_lt_one_of_one_lt₀ hR₁)
  refine asymptoticResidualFactor_le_of_pow_bound (div_pos two_pos hB)
    (by positivity) fun k hk => ?_
  have hAk : 1 ≤ A ^ k := one_le_pow₀ hA
  have hRk : ‖w‖ ≤ ‖w‖ ^ k := by
    simpa only [pow_one] using pow_le_pow_right₀ hR₁.le hk
  have hden : B * ‖w‖ ^ k ≤ ‖w ^ k + (w ^ k)⁻¹‖ := by
    have hinv : (‖w‖ ^ k)⁻¹ ≤ ‖w‖⁻¹ * ‖w‖ ^ k :=
      (inv_le_one_of_one_le₀ (hR₁.le.trans hRk)).trans
        ((le_inv_mul_iff₀ (zero_lt_one.trans hR₁)).mpr (by simpa using hRk))
    calc
      B * ‖w‖ ^ k ≤ ‖w‖ ^ k - (‖w‖ ^ k)⁻¹ := by dsimp [B]; linarith
      _ ≤ ‖w ^ k + (w ^ k)⁻¹‖ := by
        simpa only [norm_neg, norm_inv, norm_pow, sub_neg_eq_add] using
          norm_sub_norm_le (w ^ k) (-((w ^ k)⁻¹))
  have hBp : 0 < B * ‖w‖ ^ k := mul_pos hB (pow_pos (zero_lt_one.trans hR₁) _)
  calc
    gmresSpectralMinimax E k ≤ _ := hb k
    _ ≤ (A ^ k + (A ^ k)⁻¹) / (B * ‖w‖ ^ k) :=
      div_le_div_of_nonneg_left (by positivity) hBp hden
    _ ≤ (2 * A ^ k) / (B * ‖w‖ ^ k) := by
      apply div_le_div_of_nonneg_right _ hBp.le
      linarith [inv_le_one_of_one_le₀ hAk]
    _ = (2 / B) * (A / ‖w‖) ^ k := by rw [div_pow, div_mul_div_comm]


section PositiveSymmetricPart

open scoped RealInnerProductSpace

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

private theorem residual_step_bound {F H S : X →ₗ[ℝ] X} {a b s : ℝ}
    (hF : F = H + S) (ha : 0 < a) (hab : a ≤ b)
    (hH : H.IsSymmetric)
    (hlo : ∀ v, a * ‖v‖ ^ 2 ≤ (inner ℝ (H v) (v)))
    (hhi : ∀ v, (inner ℝ (H v) (v)) ≤ b * ‖v‖ ^ 2)
    (hskew : ∀ v, (inner ℝ (S v) (v)) = 0)
    (hS : ∀ v, ‖S v‖ ≤ s * ‖v‖) (r : X) :
    let D := b + s ^ 2 / a
    ‖r - D⁻¹ • F r‖ ≤ Real.sqrt (1 - a / D) * ‖r‖ := by
  dsimp only
  let D := b + s ^ 2 / a
  have haD : a ≤ D := le_add_of_nonneg_right (div_nonneg (sq_nonneg _) ha.le) |>.trans' hab
  have hD : 0 < D := ha.trans_le haD
  let t := D⁻¹
  have ht : 0 < t := inv_pos.mpr hD
  have htD : t * D = 1 := inv_mul_cancel₀ hD.ne'
  let y := F r
  let w := r - t • y
  have hcross : (inner ℝ (H r) (y)) = ‖y‖ ^ 2 - (inner ℝ (S w) (y)) := by
    have hy : (inner ℝ (H r) (y)) + (inner ℝ (S r) (y)) = ‖y‖ ^ 2 := by
      rw [← inner_add_left, ← LinearMap.add_apply, ← hF, ← real_inner_self_eq_norm_sq y]
    have hw : (inner ℝ (S w) (y)) = (inner ℝ (S r) (y)) := by
      simp [w, map_sub, map_smul, inner_sub_left, real_inner_smul_left, hskew y]
    linarith
  have hexpand : (inner ℝ (H w) (w)) =
      (inner ℝ (H r) (r)) - 2 * t * (inner ℝ (H r) (y)) + t ^ 2 * (inner ℝ (H y) (y)) := by
    simp only [w, map_sub, map_smul, inner_sub_left, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right]
    rw [hH y r, real_inner_comm (H r) y]
    ring
  have hswy : (inner ℝ (S w) (y)) ≤ s * ‖w‖ * ‖y‖ :=
    (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hS w) (norm_nonneg _))
  have hyoung : 2 * t * (s * ‖w‖ * ‖y‖) ≤
      a * ‖w‖ ^ 2 + t ^ 2 * (s ^ 2 / a) * ‖y‖ ^ 2 := by
    apply (mul_le_mul_iff_right₀ ha).mp
    have hcancel : s ^ 2 / a * a = s ^ 2 := div_mul_cancel₀ _ ha.ne'
    calc
      a * (2 * t * (s * ‖w‖ * ‖y‖)) ≤
          (a * ‖w‖) ^ 2 + (t * s * ‖y‖) ^ 2 := by
        nlinarith only [sq_nonneg (a * ‖w‖ - t * s * ‖y‖)]
      _ = _ := by
        rw [mul_add, show a * (t ^ 2 * (s ^ 2 / a) * ‖y‖ ^ 2) =
            t ^ 2 * (s ^ 2 / a * a) * ‖y‖ ^ 2 by ring, hcancel]
        ring
  have hq : t * ‖y‖ ^ 2 ≤ (inner ℝ (H r) (r)) := by
    have hsw := mul_le_mul_of_nonneg_left hswy (show 0 ≤ 2 * t by positivity)
    have hhy := mul_le_mul_of_nonneg_left (hhi y) (sq_nonneg t)
    have hw := hlo w
    rw [hexpand, hcross] at hw
    have htD' : t ^ 2 * b * ‖y‖ ^ 2 + t ^ 2 * (s ^ 2 / a) * ‖y‖ ^ 2 =
        t * ‖y‖ ^ 2 := by
      calc
        _ = (t * D) * (t * ‖y‖ ^ 2) := by dsimp [D]; ring
        _ = _ := by rw [htD, one_mul]
    linarith
  have hin : (inner ℝ (r) (y)) = (inner ℝ (H r) (r)) := by
    rw [real_inner_comm, show y = H r + S r by simp [y, hF], inner_add_left, hskew, add_zero]
  have hwSq : ‖w‖ ^ 2 = ‖r‖ ^ 2 - 2 * t * (inner ℝ (r) (y)) + t ^ 2 * ‖y‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq w]
    simp only [w, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_comm y r]
    rw [norm_smul, Real.norm_of_nonneg ht.le]
    ring
  have hfac : 0 ≤ 1 - a / D := sub_nonneg.mpr ((div_le_one hD).mpr haD)
  change ‖w‖ ≤ Real.sqrt (1 - a / D) * ‖r‖
  apply (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp
  rw [mul_pow, Real.sq_sqrt hfac, hwSq, hin, div_eq_mul_inv]
  have hlow := mul_le_mul_of_nonneg_left (hlo r) ht.le
  have hq' := mul_le_mul_of_nonneg_left hq ht.le
  nlinarith only [hlow, hq']

private theorem minResidual_pow_bound {Y : Type*}
    [NormedAddCommGroup Y] [InnerProductSpace 𝕜 Y]
    {F : Y →ₗ[𝕜] Y} {b u₀ u : Y} {k : ℕ}
    (hu : IsMinResidualIterate F b u₀ k u) {t : 𝕜} {q : ℝ} (hq : 0 ≤ q)
    (hstep : ∀ r, ‖r - t • F r‖ ≤ q * ‖r‖) :
    ‖b - F u‖ ≤ q ^ k * ‖b - F u₀‖ := by
  let p : 𝕜[X] := 1 - C t * Polynomial.X
  have hdeg : p.natDegree ≤ 1 := by dsimp [p]; compute_degree
  have hp : (p ^ k).degree ≤ k := by
    apply degree_le_of_natDegree_le
    exact natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left k hdeg)
  have he : ∀ r : Y, aeval F p r = r - t • F r := by
    intro r
    simp [p, Algebra.algebraMap_eq_smul_one]
  refine (hu.norm_residual_le_norm_aeval (p ^ k) hp (by simp [p])).trans ?_
  clear hu hp
  generalize b - F u₀ = r
  induction k with
  | zero => simp
  | succ k ih =>
    have ih' : ‖aeval F (p ^ k) r‖ ≤ q ^ k * ‖r‖ := by
      apply ih
    rw [pow_succ', map_mul, Module.End.mul_apply, he, pow_succ']
    exact (hstep _).trans (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left ih' hq)

/-- A GMRES residual for a real operator with positive symmetric part satisfies the bound
in (7.9) with any positive lower bound $a$ and upper bound $b$ on the symmetric part, and
any upper bound $s$ on the operator norm of the skew part. -/
theorem gmres_norm_le_of_symmetricPart {F H S : X →ₗ[ℝ] X} {a b s : ℝ}
    (hF : F = H + S) (ha : 0 < a) (hab : a ≤ b)
    (hH : H.IsSymmetric)
    (hlo : ∀ v, a * ‖v‖ ^ 2 ≤ (inner ℝ (H v) (v)))
    (hhi : ∀ v, (inner ℝ (H v) (v)) ≤ b * ‖v‖ ^ 2)
    (hskew : ∀ v, (inner ℝ (S v) (v)) = 0)
    (hS : ∀ v, ‖S v‖ ≤ s * ‖v‖)
    {f u₀ u : X} {k : ℕ} (hu : IsMinResidualIterate F f u₀ k u) :
    ‖f - F u‖ ≤ (Real.sqrt (1 - a / (b + s ^ 2 / a))) ^ k * ‖f - F u₀‖ :=
  minResidual_pow_bound hu (Real.sqrt_nonneg _) (residual_step_bound hF ha hab hH hlo hhi hskew hS)

private theorem gmres_norm_le_of_hermitianPart {Y : Type*}
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    {F H S : Y →ₗ[ℂ] Y} {a b s : ℝ} (hF : F = H + S) (ha : 0 < a) (hab : a ≤ b)
    (hH : H.IsSymmetric)
    (hlo : ∀ v, a * ‖v‖ ^ 2 ≤ RCLike.re (inner ℂ (H v) v))
    (hhi : ∀ v, RCLike.re (inner ℂ (H v) v) ≤ b * ‖v‖ ^ 2)
    (hskew : ∀ v, RCLike.re (inner ℂ (S v) v) = 0)
    (hS : ∀ v, ‖S v‖ ≤ s * ‖v‖) {f u₀ u : Y} {k : ℕ}
    (hu : IsMinResidualIterate F f u₀ k u) :
    ‖f - F u‖ ≤ (Real.sqrt (1 - a / (b + s ^ 2 / a))) ^ k * ‖f - F u₀‖ := by
  let D := b + s ^ 2 / a
  refine minResidual_pow_bound (t := Complex.ofReal (D⁻¹)) hu (Real.sqrt_nonneg _) ?_
  intro v
  let := InnerProductSpace.rclikeToReal ℂ Y
  let := IsScalarTower.restrictScalars ℝ ℂ Y
  have hsmul : D⁻¹ • F v = Complex.ofReal (D⁻¹) • F v :=
    RCLike.real_smul_eq_coe_smul (K := ℂ) (D⁻¹) (F v)
  rw [← hsmul]
  have hsum : F.restrictScalars ℝ = H.restrictScalars ℝ + S.restrictScalars ℝ :=
    congrArg (fun A : Y →ₗ[ℂ] Y => A.restrictScalars ℝ) hF
  exact residual_step_bound hsum ha hab hH.restrictScalars hlo hhi hskew hS v

end PositiveSymmetricPart


private theorem proposition_7_3_absolute [Nonempty ι] (F : Matrix ι ι ℝ)
    (hH : ((2 : ℝ)⁻¹ • (F + Fᵀ)).PosDef) {f u₀ u : EuclideanSpace ℝ ι} {k : ℕ}
    (hu : IsMinResidualIterate F.toEuclideanLin f u₀ k u) :
    let S := (2 : ℝ)⁻¹ • (F - Fᵀ)
    let a := ⨅ i, hH.1.eigenvalues i
    let b := ⨆ i, hH.1.eigenvalues i
    ‖f - F.toEuclideanLin u‖ ≤
      (Real.sqrt (1 - a ^ 2 / (a * b + ‖S‖ ^ 2))) ^ k * ‖f - F.toEuclideanLin u₀‖ := by
  dsimp only
  let H := (2 : ℝ)⁻¹ • (F + Fᵀ)
  let S := (2 : ℝ)⁻¹ • (F - Fᵀ)
  let a := ⨅ i, hH.1.eigenvalues i
  let b := ⨆ i, hH.1.eigenvalues i
  have hbounds (i : ι) : hH.1.eigenvalues i ∈ Set.Icc a b :=
    ⟨ciInf_le (Set.finite_range _).bddBelow i, le_ciSup (Set.finite_range _).bddAbove i⟩
  obtain ⟨i, hi⟩ := exists_eq_ciInf_of_finite (f := hH.1.eigenvalues)
  have ha : 0 < a := by
    dsimp [a]
    rw [← hi]
    exact hH.eigenvalues_pos i
  have hab : a ≤ b := (hbounds i).1.trans (hbounds i).2
  have hB := hH.1.isSymmetricBoundedBy_toEuclideanLin hbounds
  have hsum : F.toEuclideanLin = H.toEuclideanLin + S.toEuclideanLin := by
    rw [← map_add]
    congr 1
    dsimp [H, S]
    rw [← smul_add, show F + Fᵀ + (F - Fᵀ) = (2 : ℝ) • F by module, smul_smul]
    norm_num
  have hSt : Sᵀ = -S := by
    simp [S, transpose_sub, transpose_smul, ← smul_neg, neg_sub]
  have hskew (v : EuclideanSpace ℝ ι) : inner ℝ (S.toEuclideanLin v) v = 0 := by
    have h := LinearMap.adjoint_inner_left S.toEuclideanLin v v
    rw [← toEuclideanLin_transpose_eq_adjoint, hSt, map_neg, LinearMap.neg_apply,
      inner_neg_left] at h
    rw [← real_inner_comm v (S.toEuclideanLin v)] at h
    linarith
  have hnorm (v : EuclideanSpace ℝ ι) : ‖S.toEuclideanLin v‖ ≤ ‖S‖ * ‖v‖ := by
    rw [l2_opNorm_eq_norm_toEuclideanLin]
    exact (S.toEuclideanLin.toContinuousLinearMap).le_opNorm v
  have hR := gmres_norm_le_of_symmetricPart hsum ha hab hB.1
    (fun v => hB.le_re_inner v) (fun v => hB.re_inner_le v) hskew hnorm hu
  have hden : 0 < a * b + ‖S‖ ^ 2 := by
    have hb : 0 < b := ha.trans_le hab
    positivity
  have heq : a / (b + ‖S‖ ^ 2 / a) = a ^ 2 / (a * b + ‖S‖ ^ 2) := by
    have hD : 0 < b + ‖S‖ ^ 2 / a := add_pos_of_pos_of_nonneg (ha.trans_le hab) (by positivity)
    field_simp
  simpa only [heq] using hR

/-- **Proposition 7.3** of [elman2014finite]. Let $H=(F+F^T)/2$ be positive definite
and $S=(F-F^T)/2$. For nonzero initial residual, the relative residual after $k$ steps
is at most the $k$th power of
$\sqrt{1-\lambda_{\min}(H)^2/(\lambda_{\min}(H)\lambda_{\max}(H)+\|S\|_2^2)}$.

The one-step estimate uses a fixed Richardson step. The skew-symmetric matrix satisfies
$\|S\|_2=\rho(S)$. -/
theorem proposition_7_3 [Nonempty ι] (F : Matrix ι ι ℝ)
    (hH : ((2 : ℝ)⁻¹ • (F + Fᵀ)).PosDef) {f u₀ u : EuclideanSpace ℝ ι} {k : ℕ}
    (hr : f - F.toEuclideanLin u₀ ≠ 0) (hu : IsMinResidualIterate F.toEuclideanLin f u₀ k u) :
    let S := (2 : ℝ)⁻¹ • (F - Fᵀ)
    let a := ⨅ i, hH.1.eigenvalues i
    let b := ⨆ i, hH.1.eigenvalues i
    ‖f - F.toEuclideanLin u‖ / ‖f - F.toEuclideanLin u₀‖ ≤
      (Real.sqrt (1 - a ^ 2 / (a * b + ‖S‖ ^ 2))) ^ k :=
  (div_le_iff₀ (norm_pos_iff.mpr hr)).2 (proposition_7_3_absolute F hH hu)

open scoped ComplexOrder in
/-- The complex form of Proposition 7.3 of [elman2014finite], using the Hermitian and
skew-Hermitian parts of the matrix. The Richardson step acts on the underlying real inner
product space and gives an admissible complex residual polynomial. -/
theorem proposition_7_3_complex [Nonempty ι] (F : Matrix ι ι ℂ)
    (hH : ((2 : ℂ)⁻¹ • (F + Fᴴ)).PosDef) {f u₀ u : EuclideanSpace ℂ ι} {k : ℕ}
    (hr : f - F.toEuclideanLin u₀ ≠ 0) (hu : IsMinResidualIterate F.toEuclideanLin f u₀ k u) :
    let S := (2 : ℂ)⁻¹ • (F - Fᴴ)
    let a := ⨅ i, hH.1.eigenvalues i
    let b := ⨆ i, hH.1.eigenvalues i
    ‖f - F.toEuclideanLin u‖ / ‖f - F.toEuclideanLin u₀‖ ≤
      (Real.sqrt (1 - a ^ 2 / (a * b + ‖S‖ ^ 2))) ^ k := by
  dsimp only
  let H := (2 : ℂ)⁻¹ • (F + Fᴴ)
  let S := (2 : ℂ)⁻¹ • (F - Fᴴ)
  let a := ⨅ i, hH.1.eigenvalues i
  let b := ⨆ i, hH.1.eigenvalues i
  have hbounds (i : ι) : hH.1.eigenvalues i ∈ Set.Icc a b :=
    ⟨ciInf_le (Set.finite_range _).bddBelow i, le_ciSup (Set.finite_range _).bddAbove i⟩
  obtain ⟨i, hi⟩ := exists_eq_ciInf_of_finite (f := hH.1.eigenvalues)
  have ha : 0 < a := by
    dsimp [a]
    rw [← hi]
    exact hH.eigenvalues_pos i
  have hab : a ≤ b := (hbounds i).1.trans (hbounds i).2
  have hB := hH.1.isSymmetricBoundedBy_toEuclideanLin hbounds
  have hsum : F.toEuclideanLin = H.toEuclideanLin + S.toEuclideanLin := by
    rw [← map_add]
    congr 1
    dsimp [H, S]
    rw [← smul_add, show F + Fᴴ + (F - Fᴴ) = (2 : ℂ) • F by module, smul_smul]
    norm_num
  have hSt : Sᴴ = -S := by
    rw [show S = ((2 : ℝ)⁻¹ : ℂ) • (F - Fᴴ) by push_cast; rfl,
      conjTranspose_smul, conjTranspose_sub, conjTranspose_conjTranspose]
    simp [← smul_neg, neg_sub]
  have hnorm (v : EuclideanSpace ℂ ι) : ‖S.toEuclideanLin v‖ ≤ ‖S‖ * ‖v‖ := by
    rw [l2_opNorm_eq_norm_toEuclideanLin]
    exact (S.toEuclideanLin.toContinuousLinearMap).le_opNorm v
  have hskew (v : EuclideanSpace ℂ ι) : RCLike.re (inner ℂ (S.toEuclideanLin v) v) = 0 := by
    have h := congrArg (RCLike.re : ℂ → ℝ)
      (LinearMap.adjoint_inner_left S.toEuclideanLin v v)
    rw [← toEuclideanLin_conjTranspose_eq_adjoint, hSt, map_neg, LinearMap.neg_apply,
      inner_neg_left] at h
    simp only [map_neg, inner_re_symm (𝕜 := ℂ) v (S.toEuclideanLin v)] at h
    linarith
  have hR := gmres_norm_le_of_hermitianPart hsum ha hab hB.1
    (fun v => hB.le_re_inner v) (fun v => hB.re_inner_le v) hskew hnorm hu
  have heq : a / (b + ‖S‖ ^ 2 / a) = a ^ 2 / (a * b + ‖S‖ ^ 2) := by
    have hb : 0 < b := ha.trans_le hab
    have hD : 0 < b + ‖S‖ ^ 2 / a := add_pos_of_pos_of_nonneg hb (by positivity)
    have hden : 0 < a * b + ‖S‖ ^ 2 := by positivity
    field_simp
  exact (div_le_iff₀ (norm_pos_iff.mpr hr)).2 (by simpa only [heq] using hR)


section Algorithms

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace 𝕜 X]

/-- **Equation (7.1)** of [elman2014finite]. Modified Gram–Schmidt gives an Arnoldi
decomposition with upper-Hessenberg coefficients, including the zero trailing vector at the
Krylov grade. -/
theorem arnoldiHessenberg (F : X →ₗ[𝕜] X) (r : X) :
    HessenbergRelation F (Arnoldi.mgsVec F r) (Arnoldi.coeff F r) := by
  rw [Arnoldi.mgsVec_eq_vec]
  exact Arnoldi.hessenbergRelation F r

variable [FiniteDimensional 𝕜 X]

/-- Up to the grade, the Arnoldi columns give an orthonormal basis of the Krylov
space and the square Hessenberg matrix represents the corresponding compression. -/
theorem arnoldiBasisCompression (F : X →ₗ[𝕜] X) (r : X) {k : ℕ} (hk : k ≤ grade F r) :
    (∀ i : Fin k, (Arnoldi.orthonormalBasis F r hk i : X) = Arnoldi.mgsVec F r i) ∧
      Arnoldi.hessenbergSq F r k =
        LinearMap.toMatrix (Arnoldi.orthonormalBasis F r hk).toBasis
          (Arnoldi.orthonormalBasis F r hk).toBasis (compression F (subspace F r k)) := by
  refine ⟨fun i => ?_, Arnoldi.hessenbergSq_eq_toMatrix_compression F r hk⟩
  rw [Arnoldi.coe_orthonormalBasis_apply, Arnoldi.mgsVec_eq_vec]

omit [FiniteDimensional 𝕜 X] in
/-- The first Arnoldi vector is the initial residual normalized by its Euclidean norm. -/
theorem arnoldi_first_vector (F : X →ₗ[𝕜] X) {r : X} (hr : r ≠ 0) :
    Arnoldi.mgsVec F r 0 = (‖r‖⁻¹ : 𝕜) • r := by
  rw [Arnoldi.mgsVec_eq_vec, Arnoldi.vec_zero F r hr]

/-- **Equations (7.3)–(7.4)** of [elman2014finite]. The Hessenberg residual coordinates
represent the original residual and have the same Euclidean norm up to the Krylov grade. -/
theorem gmresArnoldiResidualCoordinates (F : X →ₗ[𝕜] X) (b u₀ : X) {k : ℕ}
    (hk : k ≤ grade F (b - F u₀)) (y : Fin k → 𝕜) :
    let r := b - F u₀
    let c := firstVec (‖r‖ : 𝕜) (k + 1) - (Arnoldi.hessenberg F r k).mulVec y
    let e := b - F (u₀ + ∑ i, y i • Arnoldi.mgsVec F r i)
    e = (∑ i : Fin (k + 1), c i • Arnoldi.mgsVec F r (i : ℕ)) ∧
      ‖e‖ = ‖(WithLp.toLp 2 c : EuclideanSpace 𝕜 (Fin (k + 1)))‖ := by
  intro r c e
  dsimp only [e, c, r]
  rw [Arnoldi.mgsVec_eq_vec]
  refine ⟨(Arnoldi.hessenbergRelation F (b - F u₀)).residual_eq
    (Arnoldi.smul_vec_zero F (b - F u₀)).symm k y, norm_residual_eq_norm_firstVec_sub_mulVec hk y⟩

private noncomputable def gmresLeastSquares (F : X →ₗ[𝕜] X) (r : X) (k : ℕ) :
    (Fin k → 𝕜) → ℝ := fun y =>
  ‖(WithLp.toLp 2 (firstVec (‖r‖ : 𝕜) (k + 1) -
    (Arnoldi.hessenberg F r k).mulVec y) : EuclideanSpace 𝕜 (Fin (k + 1)))‖

private theorem exists_gmresLeastSquares (F : X →ₗ[𝕜] X) (b u₀ : X) {k : ℕ}
    (hk : k ≤ grade F (b - F u₀)) :
    ∃ y, IsMinOn (gmresLeastSquares F (b - F u₀) k) Set.univ y := by
  obtain ⟨u, hu⟩ := exists_isMinResidualIterate F b u₀ k
  obtain ⟨y, hy⟩ := (mem_subspace_iff_exists_coeffs F (b - F u₀) k _).mp hu.mem
  have he : u = u₀ + ∑ j, y j • Arnoldi.vec F (b - F u₀) j := by rw [← hy]; abel
  exact ⟨y, (isMinResidualIterate_iff_isMinOn hk y).mp (he ▸ hu)⟩

/-- The exact GMRES step at or before the Krylov grade. It minimizes the Hessenberg
least-squares residual and lifts the coordinates in the Arnoldi basis. -/
noncomputable def gmresArnoldiIterate (F : X →ₗ[𝕜] X) (b u₀ : X) {k : ℕ}
    (hk : k ≤ grade F (b - F u₀)) : X :=
  let y := (exists_gmresLeastSquares F b u₀ hk).choose
  u₀ + ∑ j, y j • Arnoldi.mgsVec F (b - F u₀) j

/-- The iterate obtained from the Hessenberg least-squares problem minimizes the original
residual on the affine Krylov space. -/
theorem gmresArnoldiIterate_spec (F : X →ₗ[𝕜] X) (b u₀ : X) {k : ℕ}
    (hk : k ≤ grade F (b - F u₀)) :
    IsMinResidualIterate F b u₀ k (gmresArnoldiIterate F b u₀ hk) := by
  rw [gmresArnoldiIterate, Arnoldi.mgsVec_eq_vec]
  exact (isMinResidualIterate_iff_isMinOn hk _).mpr
    (exists_gmresLeastSquares F b u₀ hk).choose_spec

/-- Before the grade, the incremental Givens recurrence computes the original residual norm
from the trailing entry of the rotated right-hand side. -/
theorem gmresArnoldiIterate_norm (F : X →ₗ[𝕜] X) (b u₀ : X) {k : ℕ}
    (hk : k < grade F (b - F u₀)) :
    ‖b - F (gmresArnoldiIterate F b u₀ hk.le)‖ =
      ‖gamma (Arnoldi.coeff F (b - F u₀)) (‖b - F u₀‖ : 𝕜) k‖ :=
  (gmresArnoldiIterate_spec F b u₀ hk.le).norm_residual_eq_norm_gamma hk

/-- The Givens triangular system of Algorithm 7.1 gives the Arnoldi least-squares
iterate. The coordinates solve the triangular system even at a singular terminal grade.
When the factor is nonsingular, its inverse applied to the rotated right-hand side
gives exactly those coordinates. -/
theorem gmres_incremental_triangular_solve (F : X →ₗ[𝕜] X) (b u₀ : X) {k : ℕ}
    (hk : k ≤ grade F (b - F u₀)) :
    let r := b - F u₀
    let h := Arnoldi.coeff F r
    let R := hessenbergSqOf (rotated h k) k
    let g := fun i : Fin k => gvec h (‖r‖ : 𝕜) i
    ∃ y : Fin k → 𝕜, R.mulVec y = g ∧
      gmresArnoldiIterate F b u₀ hk = u₀ + ∑ j, y j • Arnoldi.mgsVec F r j ∧
      (IsUnit R → y = R⁻¹.mulVec g) := by
  intro r h R g
  obtain ⟨y, hy, hu⟩ := (gmresArnoldiIterate_spec F b u₀ hk).exists_mulVec_rotated_eq hk
  refine ⟨y, hy, ?_, fun hR => ?_⟩
  · simpa only [Arnoldi.mgsVec_eq_vec] using hu
  · rw [← (show R.mulVec y = g from hy), Matrix.mulVec_mulVec,
      nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hR), Matrix.one_mulVec]

/-- The exact-arithmetic stopping reasons for Algorithm 7.1. -/
inductive GMRESStopReason where
  | exactSolution
  | residualTolerance
  | arnoldiBreakdown

/-- **Algorithm 7.1** of [elman2014finite]. Return the iterate at the first positive step
whose residual norm falls below the relative tolerance, or at the Krylov grade if this comes
first. Grade zero returns the initial iterate.

**Reading.** The construction specifies exact Hessenberg least-squares minimizers by choice.
The Givens recurrence tests the relative tolerance before the grade. On a singular system,
a vanishing Arnoldi remainder can stop the process with a nonzero residual. -/
noncomputable def algorithm_7_1 (F : X →ₗ[𝕜] X) (b u₀ : X) (τ : ℝ) :
    X × GMRESStopReason := by
  classical
  let g := grade F (b - F u₀)
  let stop := fun k : ℕ => g ≤ k ∨
    ∃ hk : k < g, 0 < k ∧
      ‖gamma (Arnoldi.coeff F (b - F u₀)) (‖b - F u₀‖ : 𝕜) k‖ < τ * ‖b - F u₀‖
  have hstop : ∃ k, stop k := ⟨g, Or.inl le_rfl⟩
  let k := Nat.find hstop
  have hk : k ≤ g := Nat.find_min' hstop (show stop g from Or.inl le_rfl)
  let u := gmresArnoldiIterate F b u₀ hk
  let reason :=
    if b - F u = 0 then GMRESStopReason.exactSolution
    else if ‖b - F u‖ < τ * ‖b - F u₀‖ then GMRESStopReason.residualTolerance
    else GMRESStopReason.arnoldiBreakdown
  exact (u, reason)

/-- GMRES with restart length $m>0$ applies a fresh cycle of up to $m$ Arnoldi steps from each
cycle endpoint. Each cycle is capped at the grade of its starting residual. -/
noncomputable def restartedGMRES (F : X →ₗ[𝕜] X) (b u₀ : X) (m : ℕ+) (cycles : ℕ) : X :=
  (fun u => gmresArnoldiIterate F b u (min_le_right (m : ℕ) (grade F (b - F u))))^[cycles] u₀

/-- A complete restart cycle minimizes the residual on the space of the requested length,
even when the actual Arnoldi construction stops at a smaller grade. -/
theorem restartedGMRES_cycle_spec (F : X →ₗ[𝕜] X) (b u₀ : X) (m : ℕ+) (j : ℕ) :
    IsMinResidualIterate F b (restartedGMRES F b u₀ m j) (m : ℕ)
      (restartedGMRES F b u₀ m (j + 1)) := by
  let u := restartedGMRES F b u₀ m j
  have hs : subspace F (b - F u) (min (m : ℕ) (grade F (b - F u))) =
      subspace F (b - F u) (m : ℕ) := by
    rcases le_total (m : ℕ) (grade F (b - F u)) with h | h
    · rw [min_eq_left h]
    · rw [min_eq_right h, subspace_eq_of_grade_le F (b - F u) h]
  let v := gmresArnoldiIterate F b u (min_le_right (m : ℕ) (grade F (b - F u)))
  have hv : restartedGMRES F b u₀ m (j + 1) = v := by
    simp only [v, u, restartedGMRES, Function.iterate_succ_apply']
  change IsMinResidualIterate F b u (m : ℕ) (restartedGMRES F b u₀ m (j + 1))
  rw [hv]
  have h := gmresArnoldiIterate_spec F b u (min_le_right (m : ℕ) (grade F (b - F u)))
  exact ⟨by simpa only [hs] using h.mem,
    fun v hv => h.min v (by rwa [hs])⟩

end Algorithms

/-- The bound of Proposition 7.3 holds at every complete restart cycle, with exponent the
cycle count times the requested restart length. Stopping at a smaller Krylov grade preserves
the bound because the space has already stabilized. -/
theorem restartedGMRES_convergence [Nonempty ι] (F : Matrix ι ι ℝ)
    (hH : ((2 : ℝ)⁻¹ • (F + Fᵀ)).PosDef) (f u₀ : EuclideanSpace ℝ ι) (m : ℕ+) (j : ℕ) :
    let S := (2 : ℝ)⁻¹ • (F - Fᵀ)
    let a := ⨅ i, hH.1.eigenvalues i
    let b := ⨆ i, hH.1.eigenvalues i
    ‖f - F.toEuclideanLin (restartedGMRES F.toEuclideanLin f u₀ m j)‖ ≤
      (Real.sqrt (1 - a ^ 2 / (a * b + ‖S‖ ^ 2))) ^ (j * (m : ℕ)) *
        ‖f - F.toEuclideanLin u₀‖ := by
  intro S a b
  let A := F.toEuclideanLin
  let q := Real.sqrt (1 - a ^ 2 / (a * b + ‖S‖ ^ 2))
  change ‖f - A (restartedGMRES A f u₀ m j)‖ ≤ q ^ (j * (m : ℕ)) * ‖f - A u₀‖
  induction j with
  | zero => simp [restartedGMRES]
  | succ j ih =>
    have h := proposition_7_3_absolute F hH (restartedGMRES_cycle_spec A f u₀ m j)
    calc
      ‖f - A (restartedGMRES A f u₀ m (j + 1))‖
        ≤ q ^ (m : ℕ) * ‖f - A (restartedGMRES A f u₀ m j)‖ := h
      _ ≤ q ^ (m : ℕ) * (q ^ (j * (m : ℕ)) * ‖f - A u₀‖) :=
        mul_le_mul_of_nonneg_left ih (pow_nonneg (Real.sqrt_nonneg _) _)
      _ = q ^ ((j + 1) * (m : ℕ)) * ‖f - A u₀‖ := by
        rw [Nat.succ_mul, pow_add, mul_left_comm, mul_assoc]


/-- The spectral radius of a skew-Hermitian matrix equals its Euclidean operator norm. -/
theorem skewHermitian_spectralRadius_eq_norm {S : Matrix ι ι ℂ} (hS : Sᴴ = -S) :
    (spectralRadius ℂ S).toReal = ‖S‖ := by
  have : IsStarNormal S := ⟨by
    change Sᴴ * S = S * Sᴴ
    rw [hS, neg_mul, mul_neg]⟩
  simp [IsStarNormal.spectralRadius_eq_nnnorm]

/-- The spectral radius of a real skew-symmetric matrix equals its Euclidean operator norm. -/
theorem skew_spectralRadius_eq_norm {S : Matrix ι ι ℝ} (hS : Sᵀ = -S) :
    (S.complexSpectralRadius).toReal = ‖S‖ := by
  have hstar : S.complexifyᴴ = -S.complexify := by
    rw [← complexify_conjTranspose, conjTranspose_eq_transpose_of_trivial, hS, complexify_neg]
  exact (skewHermitian_spectralRadius_eq_norm hstar).trans (l2_opNorm_complexify S)

section BiorthogonalMethods

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- **Equation (7.10)** of [elman2014finite]. One two-sided Lanczos step uses the
adjoint operator on the left and normalizes the new pair when their pairing is nonzero.

**Typo.** The printed left recurrence applies $F^T$ to the new left vector. The explicit
recurrence applies $F^T$ to the current left vector. -/
noncomputable def biLanczosRecurrence [CompleteSpace X] (F : X →L[ℝ] X)
    (st : BiLanczos.State ℝ X) : Option (BiLanczos.State ℝ X) := by
  classical
  let B := F.adjoint.toLinearMap
  exact if inner ℝ (BiLanczos.stepWhat F.toLinearMap B st)
      (BiLanczos.stepVhat F.toLinearMap st) = 0 then none
    else some (BiLanczos.step F.toLinearMap B st)

/-- **Equations (7.10)–(7.11)** and **Problem 7.3** of [elman2014finite].
The two bases are biorthogonal. The projected matrix records the indicated inner products
and is tridiagonal. -/
theorem biLanczos_tridiagonalProjection {F B : X →ₗ[ℝ] X} {v w : X} {m : ℕ}
    (h : BiLanczos.NoBreakdown F B v w (m + 1)) (i j : Fin (m + 1)) :
    inner ℝ (BiLanczos.dualVec F B v w i) (BiLanczos.vec F B v w j) =
        (if i = j then 1 else 0) ∧
      inner ℝ (BiLanczos.dualVec F B v w i) (F (BiLanczos.vec F B v w j)) =
        hessenbergSqOf (BiLanczos.coeff F B v w) (m + 1) i j ∧
      ((i : ℕ) + 1 < j ∨ (j : ℕ) + 1 < i →
        hessenbergSqOf (BiLanczos.coeff F B v w) (m + 1) i j = 0) := by
  refine ⟨?_, BiLanczos.inner_dualVec_apply_vec h i.isLt.le (Nat.le_of_lt_succ j.isLt), ?_⟩
  · simpa only [Fin.ext_iff] using BiLanczos.inner_dualVec_vec h i.isLt.le j.isLt.le
  · intro hij
    apply BiLanczos.coeff_eq_zero <;> omega

/-- **Equation (7.12)** of [elman2014finite]. Solving the projected system leaves
only the trailing Arnoldi coordinate of the residual in the bi-Lanczos basis.
The residual has the negative sign from subtracting the projected matrix action. -/
theorem biLanczos_residual {F B : X →ₗ[ℝ] X} {b u₀ w : X} {k : ℕ}
    (h : BiLanczos.NoBreakdown F B (b - F u₀) w k) (hk : 0 < k) {y : Fin k → ℝ}
    (hy : (hessenbergSqOf (BiLanczos.coeff F B (b - F u₀) w) k).mulVec y = firstVec 1 k) :
    let v := BiLanczos.vec F B (b - F u₀) w
    let c := BiLanczos.coeff F B (b - F u₀) w k (k - 1) * y ⟨k - 1, by omega⟩
    let r := b - F (u₀ + ∑ j, y j • v j)
    r = (-c) • v k ∧ ‖r‖ = |c| * ‖v k‖ := by
  intro v c r
  have hres := h.hessenbergRelation₂.residual_eq_of_mulVec_eq
    (b := b) (x₀ := u₀) (β := (1 : ℝ)) (by simp) hk y (by
      simpa only [hessenbergSqOf, of_apply, Fin.isLt, ite_true] using hy)
  have hr : r = (-c) • v k := by
    simpa only [Fin.isLt, show k - 1 < k by omega, ite_true, v, c, r] using hres
  exact ⟨hr, by rw [hr, norm_smul, norm_neg, Real.norm_eq_abs]⟩

/-- **Problem 7.4** of [elman2014finite]. Before breakdown the BiCG iterate
equals the bi-Lanczos iterate when the tridiagonal projected matrix is nonsingular. -/
theorem bicg_eq_biLanczos_projection {F B : X →ₗ[ℝ] X} {b u₀ w : X} {m : ℕ}
    (hB : BCG.NoBreakdown F B b u₀ w (m + 1))
    (hL : BiLanczos.NoBreakdown F B (b - F u₀) w (m + 1)) :
    let v := BiLanczos.vec F B (b - F u₀) w
    let G := hessenbergSqOf (BiLanczos.coeff F B (b - F u₀) w) (m + 1)
    ∀ y : Fin (m + 1) → ℝ, IsUnit G → G.mulVec y = firstVec 1 (m + 1) →
      (BCG.iterate F B b u₀ w (m + 1)).x = u₀ + ∑ j, y j • v j := by
  intro v G y hG hy
  let x := (BCG.iterate F B b u₀ w (m + 1)).x
  have hx := BCG.isPetrovGalerkin hB
  have hxK : x - u₀ ∈ Submodule.span ℝ (Set.range fun i : Fin (m + 1) => v i) := by
    change x - u₀ ∈ Submodule.span ℝ
      (Set.range fun i : Fin (m + 1) => BiLanczos.vec F B (b - F u₀) w i)
    rw [Set.range_comp', Fin.range_val, BiLanczos.span_vec hL]
    exact hx.mem
  obtain ⟨z, hz⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hxK
  have hxeq : x = u₀ + ∑ j, z j • v j := by rw [hz]; abel
  have hzG : G.mulVec z = firstVec 1 (m + 1) := by
    funext i
    let wi := BiLanczos.dualVec F B (b - F u₀) w i
    have hmem : wi ∈ subspace B w (m + 1) := subspace_mono B w
      (Nat.succ_le_of_lt i.isLt) (BiLanczos.dualVec_mem_subspace F B (b - F u₀) w i)
    have horth := IsPetrovGalerkin.inner_residual_eq_zero hx hmem
    change inner ℝ wi (b - F x) = 0 at horth
    have hstart : inner ℝ wi (b - F u₀) = firstVec 1 (m + 1) i := by
      simpa only [wi, firstVec, BiLanczos.vec_zero] using
        BiLanczos.inner_dualVec_vec hL i.isLt.le (Nat.zero_le _)
    have hmul : inner ℝ wi (F (∑ j, z j • v j)) = G.mulVec z i := by
      simp only [map_sum, map_smul, inner_sum, inner_smul_right, Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [(biLanczos_tridiagonalProjection hL i j).2.1, mul_comm]
    rw [hxeq, map_add, ← sub_sub, inner_sub_right, hstart, hmul, sub_eq_zero] at horth
    exact horth.symm
  have : z = y := (mulVec_injective_iff_isUnit.mpr hG) (hzG.trans hy.symm)
  change x = _
  rw [hxeq, this]

/-- The initial BiCG state uses the initial residual for the first primal direction
and the supplied shadow residual for the first dual direction. -/
noncomputable def bicgInitialState [CompleteSpace X] (F : X →L[ℝ] X)
    (b u₀ shadow : X) : BCG.State X :=
  BCG.iterate F.toLinearMap F.adjoint.toLinearMap b u₀ shadow 0

/-- **Algorithm 7.2** of [elman2014finite], as an exact-arithmetic state update. An exact
residual fixes the state. A zero pairing needed as a denominator returns no next state. -/
noncomputable def algorithm_7_2 [CompleteSpace X] (F : X →L[ℝ] X) (st : BCG.State X) :
    Option (BCG.State X) := by
  classical
  exact if st.r = 0 then some st
    else if inner ℝ st.rs st.r = 0 ∨ inner ℝ st.ps (F st.p) = 0 then none
    else some (BCG.step F.toLinearMap F.adjoint.toLinearMap st)

/-- The initial BiCGSTAB state uses the initial residual as the first search direction.
The shadow residual is supplied to the iteration separately. -/
noncomputable def bicgstabInitialState (F : X →ₗ[ℝ] X) (b u₀ shadow : X) :
    BiCGSTAB.State X :=
  BiCGSTAB.iterate F b u₀ shadow 0

/-- **Algorithm 7.3** of [elman2014finite], as an exact-arithmetic state update. The
shadow residual is fixed. A zero residual at the start, half step, or full step stops
successfully. A vanishing denominator needed to continue returns no next state. -/
noncomputable def algorithm_7_3 (F : X →ₗ[ℝ] X) (shadow : X) (st : BiCGSTAB.State X) :
    Option (BiCGSTAB.State X) := by
  classical
  exact if st.r = 0 then some st
    else if inner ℝ shadow st.r = 0 ∨ inner ℝ shadow (F st.p) = 0 then none
    else
      let α := inner ℝ shadow st.r / inner ℝ shadow (F st.p)
      let s := st.r - α • F st.p
      if s = 0 then some ⟨st.x + α • st.p, 0, 0⟩
      else if F s = 0 then none
      else
        let next := BiCGSTAB.step F shadow st
        if next.r = 0 then some ⟨next.x, 0, 0⟩
        else if inner ℝ (F s) s = 0 then none
        else some next

/-- In §7.1.2 of [elman2014finite], the BiCG residual and search direction arise by
applying degree-at-most-$j$ polynomials to the starting residual. The residual
polynomial has value one at the origin. -/
theorem bicgResidualPolynomials (F B : X →ₗ[ℝ] X) (b u₀ shadow : X) (j : ℕ) :
    let φ := BCG.residualPoly F B b u₀ shadow j
    let ψ := BCG.directionPoly F B b u₀ shadow j
    φ.degree ≤ j ∧ ψ.degree ≤ j ∧ φ.eval 0 = 1 ∧
      BCG.residual F B b u₀ shadow j = aeval F φ (b - F u₀) ∧
      BCG.direction F B b u₀ shadow j = aeval F ψ (b - F u₀) ∧
      BCG.residual F B b u₀ shadow j ∈ subspace F (b - F u₀) (j + 1) ∧
      BCG.direction F B b u₀ shadow j ∈ subspace F (b - F u₀) (j + 1) := by
  obtain ⟨hr, hp, _, _⟩ := BCG.residual_eq_aeval F B b u₀ shadow j
  exact ⟨degree_le_of_natDegree_le (BCG.residualPoly_natDegree_le F B b u₀ shadow j),
    degree_le_of_natDegree_le (BCG.directionPoly_natDegree_le F B b u₀ shadow j),
    BCG.residualPoly_eval_zero F B b u₀ shadow j, hr, hp,
    BCG.residual_mem_subspace F B b u₀ shadow j, BCG.direction_mem_subspace F B b u₀ shadow j⟩

/-- **Equations (7.13)–(7.14)** of [elman2014finite]. Before breakdown, the BiCGSTAB
residual and direction are the BiCG polynomials multiplied by the stabilization polynomial.
The stabilization polynomial is updated by multiplication by $1-\omega_j X$. -/
theorem bicgstabResidualPolynomial {F B : X →ₗ[ℝ] X} {b u₀ shadow : X} {m j : ℕ}
    (h : BCG.NoBreakdown F B b u₀ shadow m)
    (hω : ∀ i < m, BiCGSTAB.omega F b u₀ shadow i ≠ 0) (hj : j ≤ m) :
    let η := BiCGSTAB.stabPoly F b u₀ shadow j
    let φ := BCG.residualPoly F B b u₀ shadow j
    let ψ := BCG.directionPoly F B b u₀ shadow j
    (BiCGSTAB.iterate F b u₀ shadow j).r = aeval F (η * φ) (b - F u₀) ∧
      (BiCGSTAB.iterate F b u₀ shadow j).p = aeval F (η * ψ) (b - F u₀) :=
  BiCGSTAB.residual_eq h hω hj

/-- **Problem 7.5** of [elman2014finite]. The alpha and beta coefficients computed
from BiCGSTAB states agree with the BiCG coefficients through a breakdown-free run
with nonzero stabilization coefficients. -/
theorem bicgstab_coefficients {F B : X →ₗ[ℝ] X} {b u₀ shadow : X} {m j : ℕ}
    (h : BCG.NoBreakdown F B b u₀ shadow m)
    (hω : ∀ i < m, BiCGSTAB.omega F b u₀ shadow i ≠ 0) (hj : j < m) :
    BiCGSTAB.alpha F b u₀ shadow j = BCG.alpha F B b u₀ shadow j ∧
      BiCGSTAB.beta F b u₀ shadow j = BCG.beta F B b u₀ shadow j :=
  ⟨BiCGSTAB.alpha_eq h hω hj, BiCGSTAB.beta_eq h hω hj⟩

/-- In (7.14), the stabilizing coefficient minimizes the Euclidean norm on the line
$s_j-\omega F s_j$. -/
theorem bicgstab_stabilization_min (F : X →ₗ[ℝ] X) (b u₀ shadow : X) (j : ℕ) (ω : ℝ) :
    ‖(BiCGSTAB.iterate F b u₀ shadow (j + 1)).r‖ ≤
      ‖BiCGSTAB.s F b u₀ shadow j - ω • F (BiCGSTAB.s F b u₀ shadow j)‖ := by
  let y := (BiCGSTAB.iterate F b u₀ shadow j).x +
    BiCGSTAB.alpha F b u₀ shadow j • (BiCGSTAB.iterate F b u₀ shadow j).p
  let s := BiCGSTAB.s F b u₀ shadow j
  have hs : b - F y = s := by
    simp only [y, s, BiCGSTAB.s, BiCGSTAB.r_eq_sub_apply_x, map_add, map_smul]
    abel
  have hmem : (y + ω • s) - y ∈ ℝ ∙ (b - F y) := by
    rw [add_sub_cancel_left, hs]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  have hmin := (Projection.minResStep_isMinResidual (A := F) (b := b) y).min (y + ω • s) hmem
  rw [← BiCGSTAB.iterate_succ_x_eq_minResStep, ← BiCGSTAB.r_eq_sub_apply_x, map_add, map_smul,
    ← sub_sub, hs] at hmin
  exact hmin

/-- The degree-$\ell$ stabilization principle described in §7.1.2 of [elman2014finite].
A normalized polynomial of degree at most $\ell$ minimizes the residual norm over all
such polynomials. Applied to the residual before stabilization, this is an $\ell$-step
minimal-residual problem. -/
theorem bicgstabL (F : X →ₗ[ℝ] X) (s : X) (ℓ : ℕ) :
    ∃ p : ℝ[X], p.degree ≤ ℓ ∧ p.eval 0 = 1 ∧
      ∀ q : ℝ[X], q.degree ≤ ℓ → q.eval 0 = 1 → ‖aeval F p s‖ ≤ ‖aeval F q s‖ := by
  obtain ⟨x, hx⟩ := exists_isMinResidualIterate F s 0 ℓ
  obtain ⟨p, hp, hp₀, hr⟩ := exists_residual_poly hx.mem
  refine ⟨p, hp, hp₀, fun q hq hq₀ => ?_⟩
  have h := hx.norm_residual_le_norm_aeval q hq hq₀
  rw [hr] at h
  simpa only [map_zero, sub_zero] using h

end BiorthogonalMethods

end ElmanSilvesterWathen.Chapter07
