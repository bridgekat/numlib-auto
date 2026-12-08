import Numlib.Analysis.Matrix.Function.LogDet

/-!
# Ye, Section 8.3: Positive semidefinite programming

The primal and primal-dual potentials for semidefinite programming use the logarithm
of the determinant as a barrier. The quadratic remainder bound for this term uses
the spectral and Frobenius norms of symmetric matrices [ye1997interior].

## Main definitions

* `Ye.semidefinitePrimalPotential`: the objective gap logarithm with the log-det barrier.
* `Ye.semidefinitePrimalDualPotential`: the duality gap logarithm with the combined barriers.

## Main results

* Lemma 8.11, `Ye.lemma_8_11`: trace bounds for the log determinant of $I+X$.
-/

namespace Ye

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Section 8.3** of [ye1997interior]. The **primal potential** for a symmetric
matrix $X$ and lower bound $z$ is $(n+\rho)\log(C\bullet X-z)-\log\det X$,
where the trace pairing $C\bullet X$ is written $\operatorname{tr}(CX)$
for symmetric matrices. -/
noncomputable def semidefinitePrimalPotential (C X : Matrix n n ℝ) (z ρ : ℝ) : ℝ :=
  (Fintype.card n + ρ) * Real.log ((C * X).trace - z) - Real.log X.det

/-- **Section 8.3** of [ye1997interior]. The **primal-dual potential** for symmetric
matrices $X,S$ is $(n+\rho)\log(S\bullet X)-\log\det(XS)$. -/
noncomputable def semidefinitePrimalDualPotential (X S : Matrix n n ℝ) (ρ : ℝ) : ℝ :=
  (Fintype.card n + ρ) * Real.log (S * X).trace - Real.log (X * S).det

/-- **Lemma 8.11** of [ye1997interior]. Let $X$ be symmetric with spectral norm
$r<1$. Then the log determinant of $I+X$ satisfies
$$\operatorname{tr}(X)\geq\log\det(I+X)\geq
  \operatorname{tr}(X)-\frac{\Vert X\Vert_F^2}{2(1-r)}.$$
The spectral norm is the sup norm of the eigenvalues, and the square of the Frobenius
norm is the sum of their squares. -/
theorem lemma_8_11 {X : Matrix n n ℝ} (hX : X.IsHermitian) (hr : ‖hX.eigenvalues‖ < 1) :
    Real.log (1 + X).det ≤ X.trace ∧
      X.trace - (∑ i, hX.eigenvalues i ^ 2) / (2 * (1 - ‖hX.eigenvalues‖)) ≤
        Real.log (1 + X).det :=
  (Matrix.log_det_one_add_bounds hX hr).symm

end Ye
