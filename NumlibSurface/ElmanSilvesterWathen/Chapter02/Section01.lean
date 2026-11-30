/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.NumericalAnalysis.LinearAlgebra.Krylov.CG
import Numlib.NumericalAnalysis.LinearAlgebra.Krylov.Convergence.CG
import Numlib.NumericalAnalysis.LinearAlgebra.Krylov.Convergence.CGSpectrum
import Numlib.NumericalAnalysis.LinearAlgebra.Krylov.Singular
import Numlib.NumericalAnalysis.LinearAlgebra.Stationary.SPD

/-!
# Elman, Silvester and Wathen, Section 2.1: The conjugate gradient method

For a symmetric positive-definite matrix $A$, conjugate gradients finds the unique best
approximation to the solution in the energy norm over each translated Krylov space. The recurrences
and Galerkin optimality specialize the corresponding results in
`Numlib.NumericalAnalysis.LinearAlgebra.Krylov.CG` and
`Numlib.NumericalAnalysis.LinearAlgebra.Projection.Optimality`. The Chebyshev analysis uses
`Numlib.NumericalAnalysis.LinearAlgebra.Krylov.Convergence.CG`. This section follows
[elman2014finite].

## Main definitions

* Algorithm 2.1, `ElmanSilvesterWathen.Chapter02.algorithm_2_1`: the CG iterate, residual and search
  direction after a prescribed number of steps.

## Main results

* Lemma 2.1, `ElmanSilvesterWathen.Chapter02.lemma_2_1`: orthogonality and the finite spans of the
  CG residuals and directions.
* Theorem 2.2, `ElmanSilvesterWathen.Chapter02.theorem_2_2`: the CG iterate is both the unique
  energy minimizer and the unique Galerkin iterate in its affine Krylov space.
* Theorem 2.4, `ElmanSilvesterWathen.Chapter02.theorem_2_4`: the geometric Chebyshev bound with the
  spectral condition number.

## Deviations from the source

* **Algorithm 2.1** (reading). Exact termination extends the sequence by the terminal state.
* **Equation (2.11)** (reading). A zero initial error gives a relative error of zero by total
  division, and the spectral bound is stated as an infimum.
* **Equations (2.20)–(2.21)** (generalization). A spectral upper bound suffices for the relative
  residual estimate and the mesh-dependent stopping criterion.

The Cayley–Hamilton correction is in `ElmanSilvesterWathen.Chapter02.KrylovCorrection`. The attained
spectral bound and its interval version are in
`ElmanSilvesterWathen.Chapter02.ConjugateGradientMinimax`. The mesh-dependent iteration bounds are
in `ElmanSilvesterWathen.Chapter02.CGIterationBudget`.

Equation (2.7) and Remark 2.3 are in `ElmanSilvesterWathen.Chapter02.PoissonTotalError`.
-/

open Matrix Polynomial

namespace ElmanSilvesterWathen.Chapter02

variable {n : ℕ}

local notation "Vec" => EuclideanSpace ℝ (Fin n)

/-- **Section 2.1** of [elman2014finite]. The **Krylov subspace** $\mathcal K_k(A,v)$ is the
span of $v,Av,\ldots,A^{k-1}v$ in $\mathbb R^n$. For $k=0$ it is the zero subspace. -/
noncomputable abbrev poissonKrylovSubspace (A : Matrix (Fin n) (Fin n) ℝ) (v : Vec) (k : ℕ) :
    Submodule ℝ Vec :=
  Krylov.subspace (Matrix.toEuclideanLin A) v k

/-- **Section 2.1** of [elman2014finite], polynomial representation. A vector $y$ lies in
$\mathcal K_k(A,v)$ exactly when $y=q(A)v$ for a real polynomial $q$ of degree less than $k$.
At $k=0$ the zero polynomial is the only choice. -/
theorem poissonKrylov_polynomial (A : Matrix (Fin n) (Fin n) ℝ) (v y : Vec) (k : ℕ) :
    y ∈ poissonKrylovSubspace A v k ↔
      ∃ q : ℝ[X], q.degree < k ∧ aeval (Matrix.toEuclideanLin A) q v = y :=
  Krylov.mem_subspace_iff_exists_aeval (Matrix.toEuclideanLin A) v

/-- **Equations (2.4) and (2.6)** of [elman2014finite]. The **steepest descent step** from $v$
with residual $r=f-Av$ is $v+\alpha r$, where $\alpha=r^Tr/(r^TAr)$. Division by zero is
assigned zero, so an exact iterate is fixed. -/
noncomputable abbrev steepestDescentPoisson (A : Matrix (Fin n) (Fin n) ℝ) (f v : Vec) :
    Vec :=
  Projection.steepestDescentStep (Matrix.toEuclideanLin A) f v

/-- **Equation (2.7)** of [elman2014finite], energy norm. For a real matrix $A$ and vector $v$,
the **energy norm** expression is $\sqrt{v^TAv}$. When $A$ is positive definite this is a norm.
The real square root assigns zero to negative inputs. -/
noncomputable abbrev poissonEnergyNorm (A : Matrix (Fin n) (Fin n) ℝ) (v : Vec) : ℝ :=
  energyNorm (Matrix.toEuclideanLin A) v

/-- **Algorithm 2.1** of [elman2014finite]. The **conjugate gradient state** at step $k$ is
$(u_k,r_k,p_k)$, with $r_0=p_0=f-Au_0$. Each step uses
$\alpha_k=r_k^Tr_k/(p_k^TAp_k)$ and updates $u_{k+1}=u_k+\alpha_kp_k$,
$r_{k+1}=r_k-\alpha_kAp_k$, and $p_{k+1}=r_{k+1}+\beta_kp_k$ with
$\beta_k=r_{k+1}^Tr_{k+1}/(r_k^Tr_k)$.

**Reading.** The book stops with the convergence test. The recurrence takes a fixed step count
and uses zero for a scalar quotient with denominator zero. When $r_k=0$, all later states
equal the state at step $k$. -/
noncomputable abbrev algorithm_2_1 (A : Matrix (Fin n) (Fin n) ℝ) (f u₀ : Vec) (k : ℕ) :
    CG.State Vec :=
  CG.iterate (Matrix.toEuclideanLin A) f u₀ k

private theorem poisson_posDef {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) :
    (Matrix.toEuclideanLin A).IsSymmetricCoercive :=
  (Matrix.posDef_iff_isSymmetricCoercive A).mp hA

/-- The initial state of Algorithm 2.1 has iterate $u_0$ and residual and direction $f-Au_0$. -/
@[simp] theorem algorithm_2_1_zero {A : Matrix (Fin n) (Fin n) ℝ}
    {f u₀ : EuclideanSpace ℝ (Fin n)} :
    algorithm_2_1 A f u₀ 0 =
      ⟨u₀, f - Matrix.toEuclideanLin A u₀, f - Matrix.toEuclideanLin A u₀⟩ :=
  rfl

/-- The residual stored in Algorithm 2.1 equals $f-Au_k$ at every step. -/
theorem algorithm_2_1_residual {A : Matrix (Fin n) (Fin n) ℝ}
    {f u₀ : EuclideanSpace ℝ (Fin n)} (k : ℕ) :
    (algorithm_2_1 A f u₀ k).r = f - Matrix.toEuclideanLin A (algorithm_2_1 A f u₀ k).x :=
  CG.residual_eq (Matrix.toEuclideanLin A) f u₀ k

/-- When Algorithm 2.1 has zero residual at step $k$, its state remains fixed thereafter. -/
theorem algorithm_2_1_eq_of_residual_eq_zero {A : Matrix (Fin n) (Fin n) ℝ}
    {f u₀ : EuclideanSpace ℝ (Fin n)} {k j : ℕ}
    (hr : (algorithm_2_1 A f u₀ k).r = 0) (hkj : k ≤ j) :
    algorithm_2_1 A f u₀ j = algorithm_2_1 A f u₀ k :=
  CG.iterate_eq_of_residual_eq_zero' (Matrix.toEuclideanLin A) f u₀ hr j hkj

/-- **Lemma 2.1** of [elman2014finite]. Let $A$ be symmetric positive definite, $Au=f$, and
$u_k\ne u$. For every $j<k$ the $k$-th CG residual is orthogonal to $p_j$ and $r_j$, and
$\langle Ap_k,p_j\rangle=0$. The first $k$ residuals and the first $k$ directions each span
$\mathcal K_k(A,f-Au_0)$. -/
theorem lemma_2_1 {A : Matrix (Fin n) (Fin n) ℝ}
    {f u₀ u : EuclideanSpace ℝ (Fin n)} (hA : A.PosDef)
    (_hu : Matrix.toEuclideanLin A u = f) (k : ℕ)
    (_hk : (algorithm_2_1 A f u₀ k).x ≠ u) :
    let B := Matrix.toEuclideanLin A
    let s := algorithm_2_1 A f u₀
    let K := poissonKrylovSubspace A (f - B u₀) k
    (∀ j < k, inner ℝ (s k).r (s j).p = 0 ∧ inner ℝ (s k).r (s j).r = 0) ∧
      (∀ j < k, inner ℝ (B (s k).p) (s j).p = 0) ∧
      Submodule.span ℝ (Set.range fun j : Fin k => (s j).r) = K ∧
      Submodule.span ℝ (Set.range fun j : Fin k => (s j).p) = K := by
  intro B s K
  have h := poisson_posDef hA
  exact ⟨fun _ hj => ⟨CG.inner_residual_direction_eq_zero f u₀ h hj,
      CG.inner_residual_eq_zero f u₀ h hj.ne'⟩,
    fun _ hj => CG.inner_apply_direction_eq_zero f u₀ h hj.ne',
    CG.span_residual_eq f u₀ h k, CG.span_direction_eq f u₀ h k⟩

/-- **Equation (2.8)** of [elman2014finite]. If $A$ is symmetric positive definite and $Au=f$,
the new CG iterate minimizes the energy error over $u_k+\mathbb R p_k$. The step coefficient
$\alpha_k$ equals $p_k^Tr_k/(p_k^TAp_k)$, since $p_k^Tr_k=r_k^Tr_k$. The assertion includes
the singleton search line after exact convergence. -/
theorem cg_lineMinimization {A : Matrix (Fin n) (Fin n) ℝ}
    {f u₀ u : EuclideanSpace ℝ (Fin n)} (hA : A.PosDef)
    (hu : Matrix.toEuclideanLin A u = f) (k : ℕ) :
    let B := Matrix.toEuclideanLin A
    let s := algorithm_2_1 A f u₀ k
    CG.alpha B s = inner ℝ s.p s.r / inner ℝ (B s.p) s.p ∧
      ∀ t : ℝ, poissonEnergyNorm A (u - (algorithm_2_1 A f u₀ (k + 1)).x) ≤
        poissonEnergyNorm A (u - (s.x + t • s.p)) := by
  intro B s
  have h := poisson_posDef hA
  have hr : inner ℝ s.p s.r = ‖s.r‖ ^ 2 := by
    calc
      inner ℝ s.p s.r = inner ℝ s.r s.p := real_inner_comm _ _
      _ = ‖s.r‖ ^ 2 := by simpa using CG.inner_residual_direction_eq f u₀ h (le_refl k)
  have hα : CG.alpha B s = inner ℝ s.p s.r / inner ℝ (B s.p) s.p := by
    rw [CG.alpha, hr, real_inner_self_eq_norm_sq]
  refine ⟨hα, fun t => ?_⟩
  have hx : (algorithm_2_1 A f u₀ (k + 1)).x = Projection.step1 B f s.p s.p s.x := by
    calc
      _ = s.x + CG.alpha B s • s.p := CG.iterate_succ_x B f u₀ k
      _ = _ := by
        rw [hα, Projection.step1, real_inner_comm s.p (B s.p)]
        rw [show s.r = f - B s.x from algorithm_2_1_residual k]
  rw [hx]
  apply IsGalerkin.energyNorm_le h (Projection.step1_isGalerkin h.isCoercive _ _) hu
  rw [add_sub_cancel_left]
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

/-- **Theorem 2.2** of [elman2014finite]. Let $A$ be symmetric positive definite and $Au=f$.
The $k$-th CG iterate belongs to $u_0+\mathcal K_k(A,r_0)$, where $r_0=f-Au_0$, and has
residual orthogonal to $\mathcal K_k(A,r_0)$. A vector is this iterate exactly when it belongs
to the same affine space and minimizes $\|u-v\|_A$ over that space. The Galerkin and
minimum-energy characterizations are equivalent. -/
theorem theorem_2_2 {A : Matrix (Fin n) (Fin n) ℝ}
    {f u₀ u : EuclideanSpace ℝ (Fin n)} (hA : A.PosDef)
    (hu : Matrix.toEuclideanLin A u = f) (k : ℕ) :
    let B := Matrix.toEuclideanLin A
    let K := poissonKrylovSubspace A (f - B u₀) k
    let x := (algorithm_2_1 A f u₀ k).x
    let minimizes := fun y : Vec =>
      y - u₀ ∈ K ∧ ∀ z : Vec, z - u₀ ∈ K →
        poissonEnergyNorm A (u - y) ≤ poissonEnergyNorm A (u - z)
    IsGalerkin B f u₀ K x ∧
      ∀ y : Vec, (y = x ↔ minimizes y) ∧ (IsGalerkin B f u₀ K y ↔ minimizes y) := by
  intro B K x minimizes
  have h := poisson_posDef hA
  have hx := CG.isGalerkinIterate f u₀ h k
  refine ⟨hx, fun y => ?_⟩
  have hmin : IsGalerkin B f u₀ K y ↔ minimizes y :=
    IsGalerkin.iff_energyNorm_min h hu
  refine ⟨?_, hmin⟩
  rw [← hmin]
  constructor
  · rintro rfl
    exact hx
  · intro hy
    exact (Krylov.existsUnique_isGalerkinIterate_of_isCoercive h.isCoercive f u₀ k).unique hy hx

/-- **Section 2.1.1** of [elman2014finite]. The **normalized iteration polynomials** at step $k$
are the real polynomials of degree at most $k$ with value one at zero. -/
abbrev poissonIterationPolynomials (k : ℕ) :=
  {p : ℝ[X] // p.degree ≤ k ∧ p.eval 0 = 1}

/-- **Equations (2.9)–(2.10)** of [elman2014finite]. For symmetric positive-definite $A$ and
$Au=f$, there is a real polynomial $p$ of degree at most $k$, with $p(0)=1$, such that
$u-u_k=p(A)(u-u_0)$. This polynomial attains the minimum energy norm among all the admissible
polynomial errors. -/
theorem cg_errorPolynomial_minimax {A : Matrix (Fin n) (Fin n) ℝ}
    {f u₀ u : EuclideanSpace ℝ (Fin n)} (hA : A.PosDef)
    (hu : Matrix.toEuclideanLin A u = f) (k : ℕ) :
    let B := Matrix.toEuclideanLin A
    let e := u - (algorithm_2_1 A f u₀ k).x
    ∃ p : poissonIterationPolynomials k, e = aeval B p.1 (u - u₀) ∧
      ∀ q : poissonIterationPolynomials k,
        poissonEnergyNorm A e ≤ poissonEnergyNorm A (aeval B q.1 (u - u₀)) := by
  intro B e
  have h := poisson_posDef hA
  have hgal := (theorem_2_2 (u₀ := u₀) hA hu k).1
  obtain ⟨p, hp, hp₀, hres⟩ := Krylov.exists_residual_poly hgal.mem
  refine ⟨⟨p, hp, hp₀⟩, Krylov.error_eq_aeval_of_injective h.isCoercive.injective hu hres, ?_⟩
  exact fun q => Krylov.IsGalerkinIterate.energyNorm_error_le_energyNorm_aeval
    h hgal hu q.1 q.2.1 q.2.2

/-- **Equation (2.11)** of [elman2014finite]. For symmetric positive-definite $A$ in dimension
$n>0$ and $Au=f$, the relative CG energy error at step $k$ is bounded by the infimum over
normalized iteration polynomials of their maximum absolute value on the spectrum of $A$.

**Reading.** The ratio is zero by total division when the initial error is zero. -/
theorem cg_errorPolynomial_spectralInfBound [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    {f u₀ u : EuclideanSpace ℝ (Fin n)} (hA : A.PosDef)
    (hu : Matrix.toEuclideanLin A u = f) (k : ℕ) :
    let h := poisson_posDef hA
    let hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := by
      simp
    poissonEnergyNorm A (u - (algorithm_2_1 A f u₀ k).x) / poissonEnergyNorm A (u - u₀) ≤
      ⨅ p : poissonIterationPolynomials k, ⨆ i, |p.1.eval (h.isSymmetric.eigenvalues hn i)| := by
  intro h hn
  simpa only [Real.norm_eq_abs, RCLike.ofReal_real_eq_id, id_eq] using
    CG.energyNorm_error_le_spectralMinimax hn h hu k

/-- **Equation (2.13)** of [elman2014finite]. The **shifted Chebyshev polynomial** $\chi_k$ on
$0<a<b$ is $T_k((a+b-2t)/(b-a))/T_k((a+b)/(b-a))$. The polynomial is defined for all endpoints
by total inversion. -/
noncomputable abbrev poissonShiftedChebyshev (k : ℕ) (a b : ℝ) : ℝ[X] :=
  Chebyshev.shifted k a b 0

/-- **Equations (2.12)–(2.16)** of [elman2014finite]. For $0<a<b$, the shifted Chebyshev
polynomial has degree at most $k$ and value one at zero. Its maximum absolute value on $[a,b]$
is $1/T_k((a+b)/(b-a))$, the least possible among normalized polynomials of degree at most $k$. -/
theorem cg_chebyshev_minimax {a b : ℝ} (ha : 0 < a) (hab : a < b) (k : ℕ) :
    (poissonShiftedChebyshev k a b).degree ≤ k ∧ (poissonShiftedChebyshev k a b).eval 0 = 1 ∧
      sSup ((fun t => |(poissonShiftedChebyshev k a b).eval t|) '' Set.Icc a b) =
        1 / (Chebyshev.T ℝ k).eval ((b + a) / (b - a)) ∧
      ∀ q : poissonIterationPolynomials k,
        1 / (Chebyshev.T ℝ k).eval ((b + a) / (b - a)) ≤
          sSup ((fun t => |q.1.eval t|) '' Set.Icc a b) := by
  have hzero : (0 : ℝ) ∉ Set.Icc a b := fun h => ha.not_ge h.1
  have harg : 1 ≤ (b + a) / (b - a) := by
    rw [le_div_iff₀ (sub_pos.mpr hab)]
    linarith
  refine ⟨Chebyshev.shifted_degree_le _ _ _ _,
    Chebyshev.shifted_eval_self _ hab hzero, ?_, ?_⟩
  · unfold poissonShiftedChebyshev
    rw [Chebyshev.sSup_abs_eval_shifted _ hab hzero, mul_zero, sub_zero,
      abs_of_nonneg (zero_le_one.trans (Chebyshev.one_le_eval_T harg k))]
  · intro q
    exact Chebyshev.one_div_eval_T_le_sSup_abs_eval_of_eval_zero k ha hab q.1 q.2.1 q.2.2

/-- **Theorem 2.4** of [elman2014finite]. Let $A$ be symmetric positive definite, $Au=f$,
and let $a,b$ be the smallest and largest eigenvalues of $A$. With $\kappa=b/a$ the $k$-th
CG iterate satisfies
$$\|u-u_k\|_A\le 2\left(\frac{\sqrt\kappa-1}{\sqrt\kappa+1}\right)^k\|u-u_0\|_A.$$
The endpoints are specified by their eigenvalue membership and their inclusion bounds. -/
theorem theorem_2_4 {A : Matrix (Fin n) (Fin n) ℝ}
    {f u₀ u : EuclideanSpace ℝ (Fin n)} (hA : A.PosDef)
    (hu : Matrix.toEuclideanLin A u = f) {a b : ℝ}
    (hmin : a ∈ spectrum ℝ A) (_hmax : b ∈ spectrum ℝ A)
    (hIcc : spectrum ℝ A ⊆ Set.Icc a b) (k : ℕ) :
    poissonEnergyNorm A (u - (algorithm_2_1 A f u₀ k).x) ≤
      2 * ((Real.sqrt (b / a) - 1) / (Real.sqrt (b / a) + 1)) ^ k *
        poissonEnergyNorm A (u - u₀) := by
  have ha : 0 < a := open scoped MatrixOrder in hA.isStrictlyPositive.spectrum_pos hmin
  have hB := hA.1.isSymmetricBoundedBy_toEuclideanLin fun i => hIcc (by
    rw [hA.1.spectrum_real_eq_range_eigenvalues]
    exact ⟨i, rfl⟩)
  exact Krylov.IsGalerkinIterate.energyNorm_error_le ha (hIcc hmin).2 hB
    (theorem_2_2 (u₀ := u₀) hA hu k).1 hu

/-- **Equation (2.18)** of [elman2014finite]. For $\varepsilon>0$ and spectral
condition number $\kappa>1$, the logarithmic iteration budget guarantees an energy
error of at most $\varepsilon$ times the initial error. -/
theorem cg_energyError_le_of_logBudget {A : Matrix (Fin n) (Fin n) ℝ}
    {f u₀ u : Vec} (hA : A.PosDef) (hu : Matrix.toEuclideanLin A u = f)
    {a b ε : ℝ} (hmin : a ∈ spectrum ℝ A) (hmax : b ∈ spectrum ℝ A)
    (hIcc : spectrum ℝ A ⊆ Set.Icc a b) (hκ : 1 < b / a) (hε : 0 < ε) (k : ℕ)
    (hk : Real.log (2 / ε) /
      Real.log ((Real.sqrt (b / a) + 1) / (Real.sqrt (b / a) - 1)) ≤ k) :
    poissonEnergyNorm A (u - (algorithm_2_1 A f u₀ k).x) ≤
      ε * poissonEnergyNorm A (u - u₀) := by
  have hs : 1 < Real.sqrt (b / a) := by
    simpa using (Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 1) hκ)
  let r := (Real.sqrt (b / a) + 1) / (Real.sqrt (b / a) - 1)
  have hr : 1 < r := (one_lt_div (by linarith) |>.2 (by linarith))
  have hlog := (div_le_iff₀ (Real.log_pos hr)).1 hk
  rw [← Real.log_pow] at hlog
  have hpow : 2 / ε ≤ r ^ k := (Real.log_le_log_iff (by positivity) (by positivity)).1 hlog
  have hεk : 2 * (r⁻¹) ^ k ≤ ε := by
    rw [inv_pow, ← div_eq_mul_inv]
    apply (div_le_iff₀ (by positivity : 0 < r ^ k)).2
    exact (div_le_iff₀ hε).1 hpow |>.trans_eq (mul_comm _ _)
  have := theorem_2_4 (u₀ := u₀) hA hu hmin hmax hIcc k
  rw [show (Real.sqrt (b / a) - 1) / (Real.sqrt (b / a) + 1) = r⁻¹ by
    simp only [r, inv_div]] at this
  exact this.trans (mul_le_mul_of_nonneg_right hεk (Real.sqrt_nonneg _))

/-- **Section 2.1.1** of [elman2014finite], finite termination. Let $A$ be symmetric positive
definite and $Au=f$. If the initial residual lies in the sum of the eigenspaces for a finite
set $S$ of eigenvalues, the CG iterate after $|S|$ steps is $u$. -/
theorem cg_finiteTermination_distinctEigenvalues {A : Matrix (Fin n) (Fin n) ℝ}
    {f u₀ u : EuclideanSpace ℝ (Fin n)} (hA : A.PosDef)
    (hu : Matrix.toEuclideanLin A u = f) (S : Finset ℝ)
    (hS : f - Matrix.toEuclideanLin A u₀ ∈
      ⨆ μ ∈ S, Module.End.eigenspace (Matrix.toEuclideanLin A) μ) :
    (algorithm_2_1 A f u₀ S.card).x = u := by
  have h := poisson_posDef hA
  have hr := CG.residual_eq_zero_of_grade_le f u₀ h (Krylov.grade_le_card_of_mem_iSup_eigenspace hS)
  rw [CG.residual_eq, sub_eq_zero] at hr
  exact h.isCoercive.injective (hr.symm.trans hu.symm)

/-- **Equation (2.20)** of [elman2014finite]. Let $A$ be symmetric positive definite with
spectrum in $[a,b]$, where $a$ is its smallest eigenvalue. For an initial nonzero error $e_0$
and any error $e$, the relative energy error is at most $\sqrt{b/a}$ times the relative
Euclidean residual. Taking $b$ to be the largest eigenvalue gives the stated factor
$\sqrt{\kappa(A)}$.

**Generalization.** The upper endpoint may be an upper bound on the largest eigenvalue. -/
theorem cg_relativeError_le_relativeResidual {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) {a b : ℝ} (hmin : a ∈ spectrum ℝ A) (hIcc : spectrum ℝ A ⊆ Set.Icc a b)
    (e₀ e : Vec) (he₀ : e₀ ≠ 0) :
    poissonEnergyNorm A e / poissonEnergyNorm A e₀ ≤
      Real.sqrt (b / a) * (‖Matrix.toEuclideanLin A e‖ / ‖Matrix.toEuclideanLin A e₀‖) := by
  let B := Matrix.toEuclideanLin A
  have h := poisson_posDef hA
  have ha : 0 < a := open scoped MatrixOrder in hA.isStrictlyPositive.spectrum_pos hmin
  have hb : 0 < b := ha.trans_le (hIcc hmin).2
  have hB : B.IsSymmetricBoundedBy a b :=
    hA.1.isSymmetricBoundedBy_toEuclideanLin fun i => hIcc (by
      rw [hA.1.spectrum_real_eq_range_eigenvalues]
      exact ⟨i, rfl⟩)
  have hlo := Real.sqrt_le_sqrt (hB.le_norm_apply_sq ha.le e)
  have hhi := Real.sqrt_le_sqrt (hB.norm_apply_sq_le ha.le e₀)
  rw [Real.sqrt_mul ha.le, Real.sqrt_sq (norm_nonneg _)] at hlo
  rw [Real.sqrt_mul hb.le, Real.sqrt_sq (norm_nonneg _)] at hhi
  change Real.sqrt a * energyNorm B e ≤ ‖B e‖ at hlo
  change ‖B e₀‖ ≤ Real.sqrt b * energyNorm B e₀ at hhi
  have hepos := h.energyNorm_pos he₀
  have hrpos : 0 < ‖B e₀‖ := norm_pos_iff.mpr fun hz =>
    he₀ (h.isCoercive.injective (hz.trans (map_zero B).symm))
  change energyNorm B e / energyNorm B e₀ ≤ Real.sqrt (b / a) * (‖B e‖ / ‖B e₀‖)
  rw [Real.sqrt_div hb.le, ← mul_div_assoc, div_le_div_iff₀ hepos hrpos]
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ (Real.sqrt_pos.mpr ha)]
  calc
    energyNorm B e * ‖B e₀‖ * Real.sqrt a =
        (Real.sqrt a * energyNorm B e) * ‖B e₀‖ := by ring
    _ ≤ ‖B e‖ * (Real.sqrt b * energyNorm B e₀) :=
      mul_le_mul hlo hhi (norm_nonneg _) (norm_nonneg _)
    _ = Real.sqrt b * ‖B e‖ * energyNorm B e₀ := by ring

/-- **Equations (2.19)–(2.21)** of [elman2014finite]. Suppose that $A$ is symmetric positive
definite with smallest eigenvalue $a$, spectral upper bound $b$, and $b/a\le C h^{-2}$,
where $C,h>0$. For nonzero initial error $e_0$, a relative residual
at most $\tau h^2/\sqrt C$ gives relative energy error at most $\tau h$. With initial
iterate zero, the initial residual is the right-hand side.

**Generalization.** The criterion allows any nonzero initial error and a spectral upper bound. -/
theorem cg_poisson_stopping {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {a b C h τ : ℝ} (hmin : a ∈ spectrum ℝ A) (hIcc : spectrum ℝ A ⊆ Set.Icc a b)
    (hC : 0 < C) (hh : 0 < h) (hκ : b / a ≤ C / h ^ 2)
    (e₀ e : Vec) (he₀ : e₀ ≠ 0)
    (hr : ‖Matrix.toEuclideanLin A e‖ / ‖Matrix.toEuclideanLin A e₀‖ ≤
      τ * h ^ 2 / Real.sqrt C) :
    poissonEnergyNorm A e / poissonEnergyNorm A e₀ ≤ τ * h := by
  have hs : Real.sqrt (b / a) ≤ Real.sqrt C / h := by
    have hle := Real.sqrt_le_sqrt hκ
    rwa [Real.sqrt_div hC.le, Real.sqrt_sq hh.le] at hle
  calc
    _ ≤ Real.sqrt (b / a) *
        (‖Matrix.toEuclideanLin A e‖ / ‖Matrix.toEuclideanLin A e₀‖) :=
      cg_relativeError_le_relativeResidual hA hmin hIcc e₀ e he₀
    _ ≤ (Real.sqrt C / h) * (τ * h ^ 2 / Real.sqrt C) :=
      mul_le_mul hs hr (by positivity) (by positivity)
    _ = τ * h := by field_simp

/-- **Equations (2.4)–(2.5)** of [elman2014finite]. Given symmetric positive-definite $A$ with
smallest and largest eigenvalues $a,b$, the fixed-step Richardson sequence satisfies
$u-u_j=(I-\alpha A)^j(u-u_0)$ and $u_j-u_0\in\mathcal K_j(A,f-Au_0)$.
The step $2/(a+b)$ minimizes the spectral radius of $I-\alpha A$ over positive step sizes. -/
theorem richardsonPoisson_error_optimal {A : Matrix (Fin n) (Fin n) ℝ}
    {f u₀ u : EuclideanSpace ℝ (Fin n)} (hA : A.PosDef)
    (hu : Matrix.toEuclideanLin A u = f) {a b : ℝ}
    (hmin : a ∈ spectrum ℝ A) (hmax : b ∈ spectrum ℝ A)
    (hIcc : spectrum ℝ A ⊆ Set.Icc a b) (α : ℝ) (v : ℕ → Vec) (hv₀ : v 0 = u₀)
    (hv : ∀ j, v (j + 1) = v j + α • (f - Matrix.toEuclideanLin A (v j))) :
    (∀ j, u - v j =
      ((1 - α • Matrix.toEuclideanLin A) ^ j) (u - u₀) ∧
      v j - u₀ ∈ poissonKrylovSubspace A (f - Matrix.toEuclideanLin A u₀) j) ∧
    IsMinOn (fun t : ℝ => complexSpectralRadius (1 - t • A)) (Set.Ioi 0) (2 / (a + b)) := by
  have ha : 0 < a := open scoped MatrixOrder in hA.isStrictlyPositive.spectrum_pos hmin
  refine ⟨?_, Stationary.Splitting.isMinOn_richardson_complexSpectralRadius
    hA.1 hIcc hmin hmax ha⟩
  let B := Matrix.toEuclideanLin A
  let r₀ := f - B u₀
  intro j
  induction j with
  | zero => simp [hv₀, Krylov.subspace_zero]
  | succ j ih =>
    constructor
    · rw [hv, pow_succ', Module.End.mul_apply, ← ih.1]
      change u - (v j + α • (f - B (v j))) = (u - v j) - α • B (u - v j)
      rw [map_sub, hu]
      abel
    · change v (j + 1) - u₀ ∈ Krylov.subspace B r₀ (j + 1)
      have hr : f - B (v j) = r₀ - B (v j - u₀) := by
        dsimp [r₀]
        rw [map_sub]
        abel
      have hmap : B (v j - u₀) ∈ Krylov.subspace B r₀ (j + 1) :=
        Krylov.map_subspace_le B r₀ j (Submodule.mem_map_of_mem ih.2)
      rw [hv, add_sub_right_comm, hr]
      exact Submodule.add_mem _
        (Krylov.subspace_mono B r₀ (Nat.le_succ j) ih.2)
        (Submodule.smul_mem _ _ (Submodule.sub_mem _
          (Krylov.self_mem_subspace B r₀ (Nat.succ_pos j)) hmap))

end ElmanSilvesterWathen.Chapter02
