/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Krylov.Singular
import NumlibSurface.ElmanSilvesterWathen.Chapter09.Section01

/-!
# Elman, Silvester and Wathen, Section 9.3: Solvers for the discrete equations

The coefficient map applies the Picard matrix frozen at the current velocity
to that same iterate. The pressure stabilization is independent of the wind.
-/

namespace ElmanSilvesterWathen.Chapter09

open Matrix

section Nonlinear

variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]

/-- **Equation (9.61)** of [elman2014finite]. Evaluate the velocity block
at the current coefficient vector, then apply the resulting saddle matrix.
For a prescribed essential lift, the velocity block is evaluated at the
lifted velocity and the corresponding lift terms enter the residual. -/
noncomputable def discreteNavierStokesNonlinearMap
    (F : (n → ℝ) → Matrix n n ℝ) (B : Matrix m n ℝ) (C : Matrix m m ℝ)
    (x : EuclideanSpace ℝ (n ⊕ m)) : EuclideanSpace ℝ (n ⊕ m) :=
  (navierStokesSystemMatrix (F fun i => x (Sum.inl i)) B C).toEuclideanLin x

/-- The relative nonlinear stopping rule in (9.62) of [elman2014finite].
The reported outer tolerance is $10^{-5}$. This inequality also applies
when the right-hand side is zero. -/
def navierStokesRelativeStopping
    (G : EuclideanSpace ℝ (n ⊕ m) → EuclideanSpace ℝ (n ⊕ m))
    (b x : EuclideanSpace ℝ (n ⊕ m)) (ε : ℝ) : Prop :=
  ‖b - G x‖ ≤ ε * ‖b‖


/-- The reported nonlinear stopping criterion in (9.62) of [elman2014finite]. -/
def equation_9_62
    (G : EuclideanSpace ℝ (n ⊕ m) → EuclideanSpace ℝ (n ⊕ m))
    (b x : EuclideanSpace ℝ (n ⊕ m)) : Prop :=
  navierStokesRelativeStopping G b x (1 / 100000)

/-- The common initial iterate for the reported nonlinear solvers drops
convection and solves the discrete Stokes system. This definition uses the
matrix inverse on the pressure space with its gauge already imposed. -/
noncomputable def discreteStokesInitialIterate (A : Matrix n n ℝ) (B : Matrix m n ℝ)
    (C : Matrix m m ℝ) (ν : ℝ)
    (b : EuclideanSpace ℝ (n ⊕ m)) : EuclideanSpace ℝ (n ⊕ m) :=
  ((navierStokesSystemMatrix (ν • A) B C)⁻¹).toEuclideanLin b

/-- The Stokes initial iterate solves the linearized system when it is invertible. -/
theorem discreteStokesInitialIterate_solves (A : Matrix n n ℝ) (B : Matrix m n ℝ)
    (C : Matrix m m ℝ) (ν : ℝ) (h : IsUnit (navierStokesSystemMatrix (ν • A) B C))
    (b : EuclideanSpace ℝ (n ⊕ m)) :
    (navierStokesSystemMatrix (ν • A) B C).toEuclideanLin
      (discreteStokesInitialIterate A B C ν b) = b := by
  rw [discreteStokesInitialIterate, ← toEuclideanLin_mul_apply, mul_nonsing_inv _
    ((isUnit_iff_isUnit_det _).mp h), toEuclideanLin_one, LinearMap.id_apply]

/-- The reported initial correction solve uses a zero initial increment
and a residual tolerance of $10^{-6}$ relative to the correction load. -/
def navierStokesLinearCorrectionStopping (J : Matrix (n ⊕ m) (n ⊕ m) ℝ)
    (r correction : EuclideanSpace ℝ (n ⊕ m)) : Prop :=
  navierStokesRelativeStopping J.toEuclideanLin r correction (1 / 1000000)

end Nonlinear

section RightPreconditioning

variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n]

/-- The response of the triangular preconditioner in (9.64) of
[elman2014finite]. The pressure inverse action can be defined on a gauge
and extended by zero on constant pressures. -/
noncomputable def navierStokesTriangularResponse (M : Matrix n n ℝ) (B : Matrix m n ℝ)
    (J : Matrix m m ℝ) : Matrix (n ⊕ m) (n ⊕ m) ℝ :=
  fromBlocks M⁻¹ (M⁻¹ * Bᵀ * J) 0 (-J)

/-- **Equation (9.64)** of [elman2014finite]. Right multiplication by the
triangular response displays all four blocks, including pressure stabilization. -/
theorem equation_9_64 (F M : Matrix n n ℝ) (B : Matrix m n ℝ) (C J : Matrix m m ℝ) :
    navierStokesSystemMatrix F B C * navierStokesTriangularResponse M B J =
      fromBlocks (F * M⁻¹) ((F * M⁻¹ - 1) * Bᵀ * J)
        (B * M⁻¹) ((B * M⁻¹ * Bᵀ + C) * J) := by
  simp only [navierStokesSystemMatrix, navierStokesTriangularResponse, fromBlocks_multiply,
    Matrix.mul_zero, add_zero, Matrix.mul_neg, neg_mul_neg, sub_eq_add_neg, Matrix.add_mul,
    Matrix.neg_mul, Matrix.one_mul, Matrix.mul_assoc]

/-- The pressure row in (9.65) is orthogonal to the constant mode when both
divergence transpose and stabilization transpose annihilate that mode. -/
theorem equation_9_65 (F M : Matrix n n ℝ) (B : Matrix m n ℝ) (C J : Matrix m m ℝ)
    (c : m → ℝ) (hB : Bᵀ *ᵥ c = 0) (hC : Cᵀ *ᵥ c = 0)
    (u : n → ℝ) (p : m → ℝ) :
    c ⬝ᵥ (((navierStokesSystemMatrix F B C * navierStokesTriangularResponse M B J)
      *ᵥ Sum.elim u p) ∘ Sum.inr) = 0 := by
  have hb (v : n → ℝ) : c ⬝ᵥ (B *ᵥ v) = 0 := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hB, zero_dotProduct]
  have hc (q : m → ℝ) : c ⬝ᵥ (C *ᵥ q) = 0 := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hC, zero_dotProduct]
  simp only [equation_9_64, fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
    ← mulVec_mulVec, add_mulVec, dotProduct_add, hb, hc, add_zero]


/-- For a compatible load, every Arnoldi vector of the right-preconditioned
system lies in the Euclidean pressure gauge of (9.65). -/
theorem equation_9_65_arnoldi [DecidableEq m] (F M : Matrix n n ℝ) (B : Matrix m n ℝ)
    (C J : Matrix m m ℝ) (c : m → ℝ) (hB : Bᵀ *ᵥ c = 0) (hC : Cᵀ *ᵥ c = 0)
    (b x : EuclideanSpace ℝ (n ⊕ m)) (j : ℕ) :
    let K := navierStokesSystemMatrix F B C * navierStokesTriangularResponse M B J
    let H := K.toEuclideanLin
    b ∈ LinearMap.range H → c ⬝ᵥ ((Arnoldi.vec H (b - H x) j).ofLp ∘ Sum.inr) = 0 := by
  intro K H hb
  have hr : b - H x ∈ LinearMap.range H := (LinearMap.range H).sub_mem hb ⟨x, rfl⟩
  have hw := Krylov.fullSubspace_le_range H hr
    (Krylov.subspace_le_fullSubspace H (b - H x) (j + 1) (Arnoldi.vec_mem_subspace H _ j))
  obtain ⟨y, hy⟩ := hw
  have he : Sum.elim (y.ofLp ∘ Sum.inl) (y.ofLp ∘ Sum.inr) = y.ofLp := by
    funext i
    cases i <;> rfl
  rw [← hy, ofLp_toEuclideanLin, ← he]
  exact equation_9_65 F M B C J c hB hC _ _

/-- **Equation (9.66)** of [elman2014finite]. This is the orthogonal
projection onto the pressure gauge perpendicular to the given constant mode.
Its coefficient vector can depend on the chosen pressure basis. -/
noncomputable def constantPressureOrthogonalProjection [DecidableEq m] (c : m → ℝ) :
    Matrix m m ℝ :=
  1 - (c ⬝ᵥ c)⁻¹ • vecMulVec c c

/-- The constant-mode projection removes exactly the component parallel to $c$. -/
theorem constantPressureOrthogonalProjection_apply [DecidableEq m] (c p : m → ℝ) :
    constantPressureOrthogonalProjection c *ᵥ p = p - ((c ⬝ᵥ p) / (c ⬝ᵥ c)) • c := by
  rw [constantPressureOrthogonalProjection, sub_mulVec, one_mulVec, smul_mulVec,
    vecMulVec_mulVec, op_smul_eq_smul, smul_smul, div_eq_mul_inv, mul_comm]

/-- The pressure projection takes values orthogonal to the constant mode
and fixes every vector in that gauge. -/
theorem constantPressureOrthogonalProjection_gauge [DecidableEq m] {c : m → ℝ} (hc : c ≠ 0)
    (p : m → ℝ) :
    c ⬝ᵥ (constantPressureOrthogonalProjection c *ᵥ p) = 0 ∧
    (c ⬝ᵥ p = 0 → constantPressureOrthogonalProjection c *ᵥ p = p) := by
  rw [constantPressureOrthogonalProjection_apply]
  constructor
  · have hcc : c ⬝ᵥ c ≠ 0 := fun h => hc (dotProduct_self_eq_zero.mp h)
    rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, div_mul_cancel₀ _ hcc, sub_self]
  · intro hp
    rw [hp, zero_div, zero_smul, sub_zero]

end RightPreconditioning


section SIMPLE

variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]

/-- **Equation (9.70)** of [elman2014finite]. The lower factor uses a velocity
response block $M$ and the Schur approximation from the simpler block $D$.
The upper factor uses the same pressure-to-velocity coupling. -/
noncomputable def simpleBlockSplitting (M D : Matrix n n ℝ) (B : Matrix m n ℝ) :
    Matrix (n ⊕ m) (n ⊕ m) ℝ × Matrix (n ⊕ m) (n ⊕ m) ℝ :=
  (fromBlocks M 0 B (-(B * D⁻¹ * Bᵀ)), fromBlocks 1 (D⁻¹ * Bᵀ) 0 1)

/-- The SIMPLE step solves the two block factors against the current residual,
then applies the prescribed velocity and pressure relaxation. Each factor
must be invertible for its inverse action to solve the corresponding equation. -/
noncomputable def simpleRelaxedIteration (F M D : Matrix n n ℝ) (B : Matrix m n ℝ)
    (ωu ωp : ℝ) (b x : n ⊕ m → ℝ) : n ⊕ m → ℝ :=
  let factors := simpleBlockSplitting M D B
  let residual := b - navierStokesSystemMatrix F B 0 *ᵥ x
  x + diagonal (Sum.elim (fun _ : n => ωu) (fun _ : m => ωp)) *ᵥ
    (factors.2⁻¹ *ᵥ (factors.1⁻¹ *ᵥ residual))

/-- With nonzero relaxation parameters, the SIMPLE update is a stationary
residual correction with splitting matrix $L U$ times the inverse relaxation matrix. -/
theorem simpleRelaxedIteration_eq_residualCorrection
    (F M D : Matrix n n ℝ) (B : Matrix m n ℝ) {ωu ωp : ℝ}
    (hu : ωu ≠ 0) (hp : ωp ≠ 0) (b x : n ⊕ m → ℝ) :
    let factors := simpleBlockSplitting M D B
    let W := diagonal (Sum.elim (fun _ : n => ωu) (fun _ : m => ωp))
    simpleRelaxedIteration F M D B ωu ωp b x =
      x + (factors.1 * factors.2 * W⁻¹)⁻¹ *ᵥ
        (b - navierStokesSystemMatrix F B 0 *ᵥ x) := by
  intro L W
  have hW : IsUnit W := isUnit_diagonal.mpr (Pi.isUnit_iff.mpr fun i =>
    Sum.rec (fun _ => isUnit_iff_ne_zero.mpr hu) (fun _ => isUnit_iff_ne_zero.mpr hp) i)
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev,
    nonsing_inv_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hW)]
  simp only [simpleRelaxedIteration, W, L, ← mulVec_mulVec]

end SIMPLE

section SingularGMRES

open Krylov

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- **Theorem 9.10** of [elman2014finite]. On a consistent system with
disjoint kernel and range, the first zero Arnoldi subdiagonal signals
an exact solution. The same proof gives exactness at every step past
the initial residual's grade. -/
theorem theorem_9_10 (H : Module.End ℝ V) {b x₀ x : V} {k : ℕ}
    (hb : b ∈ LinearMap.range H) (hH : Disjoint (LinearMap.ker H) (LinearMap.range H))
    (hx : IsMinResidualIterate H b x₀ k x) (hk : grade H (b - H x₀) ≤ k) :
    H x = b := by
  have hr : b - H x₀ ∈ LinearMap.range H := (LinearMap.range H).sub_mem hb ⟨x₀, rfl⟩
  apply hx.apply_eq_of_grade_le hk
  intro v hv w hw he
  have hker : v - w ∈ LinearMap.ker H := by rw [LinearMap.mem_ker, map_sub, he, sub_self]
  have hmem : v - w ∈ LinearMap.range H := by
    rw [subspace_grade_eq_fullSubspace] at hv hw
    exact fullSubspace_le_range H hr (Submodule.sub_mem _ hv hw)
  have hz : v - w ∈ (⊥ : Submodule ℝ V) := hH.le_bot ⟨hker, hmem⟩
  simpa only [Submodule.mem_bot, sub_eq_zero] using hz

/-- A zero Arnoldi subdiagonal on a consistent system as in Theorem 9.10
makes the corresponding GMRES step exact. If the initial residual vanishes,
zero-step GMRES already returns a solution by the grade criterion. -/
theorem theorem_9_10_happy_breakdown (H : Module.End ℝ V) {b x₀ x : V} {k : ℕ}
    (hb : b ∈ LinearMap.range H) (hH : Disjoint (LinearMap.ker H) (LinearMap.range H))
    (hx : IsMinResidualIterate H b x₀ (k + 1) x)
    (hk : Arnoldi.coeff H (b - H x₀) (k + 1) k = 0) :
    H x = b :=
  theorem_9_10 H hb hH hx ((Arnoldi.coeff_succ_self_eq_zero_iff H _ k).mp hk)

end SingularGMRES

end ElmanSilvesterWathen.Chapter09
