/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.LinearAlgebra.Matrix.Assembly
import Numlib.LinearAlgebra.Matrix.SaddlePoint.BlockSolve
import Numlib.NumericalAnalysis.LinearAlgebra.Multigrid.ResidualCycle
import Numlib.NumericalAnalysis.Nonlinear.Newton
import NumlibSurface.ElmanSilvesterWathen.Chapter08.Section03
import NumlibSurface.ElmanSilvesterWathen.Chapter09.Section01

/-!
# Elman, Silvester and Wathen, Section 9.4: Inexact iterations and relaxation

A Vanka patch groups velocity and pressure degrees of freedom in the original saddle system. A
multiplicative sweep applies each local correction to the iterate produced by the preceding patch.
For nonlinear iterations, the linear solve can use a tolerance proportional to the current nonlinear
residual. This material accompanies Chapter 9 of [elman2014finite].

## Deviations from the source

* **Equation (9.73)** (reading). The guaranteed local order under residual-power forcing is the
  minimum of two and one plus the forcing exponent.
* **Equation (9.75)** (correction). Evaluating the nonlinear residual uses the Picard block at the
  current velocity. The additional Newton block would subtract the derivative of the wind applied to
  that velocity.

## Not formalized

* **Section 9.4, distributive relaxation with boundaries.** A contraction theorem requires
  compatible velocity and pressure boundary operators.
* Further boundary closures, weak grad–div identification, mesh-uniform augmented preconditioning,
  and mesh-uniform Vanka smoothing remain pending.

* **Section 9.4, Vanka and augmented-Lagrangian multigrid.** The mesh-uniform rates require mixed
  transfers, stable coarse solves and uniform smoothing.
* **Equations (9.81)–(9.83), full fractional-step error.** A first-order time error for physical
  data needs pressure boundary compatibility and mesh-uniform projection estimates.
-/

namespace ElmanSilvesterWathen.Chapter09

open Matrix Filter
open scoped Topology

/-! ### Local patch relaxation -/

section Vanka

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- Chapter 9 discussion of [elman2014finite]. A Vanka patch groups velocity and pressure
unknowns selected by $j$. For a nonsingular principal submatrix, the update solves the
local residual equation and scatters the damped correction into the global iterate. -/
noncomputable def stokesVankaStep (K : Matrix ι ι ℝ) (j : κ → ι) (ω : ℝ)
    (b x : ι → ℝ) : ι → ℝ :=
  x + ω • ((connectivity j : Matrix ι κ ℝ) *ᵥ
    ((K.submatrix j j)⁻¹ *ᵥ ((b - K *ᵥ x) ∘ j)))

/-- The total inverse formula yields a zero correction on a singular patch. -/
theorem stokesVankaStep_eq_of_not_isUnit (K : Matrix ι ι ℝ) (j : κ → ι) (ω : ℝ)
    (b x : ι → ℝ) (h : ¬ IsUnit (K.submatrix j j)) : stokesVankaStep K j ω b x = x := by
  rw [stokesVankaStep, nonsing_inv_apply_not_isUnit _ (fun hu =>
    h ((isUnit_iff_isUnit_det _).mpr hu)), zero_mulVec, mulVec_zero, smul_zero, add_zero]

/-- A Vanka correction only changes coordinates on its patch. -/
theorem stokesVankaStep_eq_of_notMem_range (K : Matrix ι ι ℝ) (j : κ → ι) (ω : ℝ)
    (b x : ι → ℝ) {i : ι} (hi : i ∉ Set.range j) :
    stokesVankaStep K j ω b x i = x i := by
  have hj : ∀ p, i ≠ j p := fun p he => hi ⟨p, he.symm⟩
  have hzero (y : κ → ℝ) : ((connectivity j : Matrix ι κ ℝ) *ᵥ y) i = 0 := by
    simp [Matrix.mulVec, dotProduct, hj]
  change x i + ω * ((connectivity j : Matrix ι κ ℝ) *ᵥ _) i = x i
  rw [hzero, mul_zero, add_zero]

omit [DecidableEq κ] in
private theorem gather_mulVec_scatter (K : Matrix ι ι ℝ) (j : κ → ι) (y : κ → ℝ) :
    (K *ᵥ ((connectivity j : Matrix ι κ ℝ) *ᵥ y)) ∘ j =
      K.submatrix j j *ᵥ y := by
  rw [mulVec_mulVec]
  have hm : K * (connectivity j : Matrix ι κ ℝ) = K.submatrix id j := by
    ext i p
    simp [Matrix.mul_apply, Matrix.connectivity_apply, mul_ite]
  rw [hm]
  rfl

/-- On an invertible patch the new restricted residual equals $(1-\omega)$ times the old
one. With unit damping it vanishes on that patch immediately after the local solve. -/
theorem stokesVankaStep_localResidual (K : Matrix ι ι ℝ) (j : κ → ι)
    (hK : IsUnit (K.submatrix j j)) (ω : ℝ) (b x : ι → ℝ) :
    (b - K *ᵥ stokesVankaStep K j ω b x) ∘ j = (1 - ω) • ((b - K *ᵥ x) ∘ j) := by
  let r := (b - K *ᵥ x) ∘ j
  have h := gather_mulVec_scatter K j ((K.submatrix j j)⁻¹ *ᵥ r)
  have hinv : K.submatrix j j *ᵥ ((K.submatrix j j)⁻¹ *ᵥ r) = r := by
    rw [mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 hK), one_mulVec]
  rw [hinv] at h
  unfold stokesVankaStep
  rw [mulVec_add, mulVec_smul, ← sub_sub]
  change r - ω • ((K *ᵥ ((connectivity j : Matrix ι κ ℝ) *ᵥ
    ((K.submatrix j j)⁻¹ *ᵥ r))) ∘ j) = _
  rw [h, sub_smul, one_smul]

/-- The linear response of a damped Vanka patch is
$\omega P(K_{jj})^{-1}P^T$ for its scatter matrix $P$. -/
noncomputable def stokesVankaResponse (K : Matrix ι ι ℝ) (j : κ → ι) (ω : ℝ) :
    Module.End ℝ (ι → ℝ) :=
  ω • ((connectivity j : Matrix ι κ ℝ) * (K.submatrix j j)⁻¹ * (connectivity j)ᵀ).mulVecLin

/-- A Vanka update is a residual correction with the Vanka response. -/
theorem stokesVankaStep_eq_residualCorrection (K : Matrix ι ι ℝ) (j : κ → ι) (ω : ℝ)
    (b x : ι → ℝ) :
    stokesVankaStep K j ω b x =
      Multigrid.residualCorrection K.mulVecLin (stokesVankaResponse K j ω) b x := by
  simp only [stokesVankaStep, Multigrid.residualCorrection, stokesVankaResponse,
    LinearMap.smul_apply, mulVecLin_apply, ← mulVec_mulVec, transpose_connectivity_mulVec]
  rfl

/-- Relative to a solution, each patch propagates the error by $I-MK$, with $M$ the
damped Vanka response. -/
theorem stokesVankaStep_error (K : Matrix ι ι ℝ) (j : κ → ι) (ω : ℝ)
    {b xStar : ι → ℝ} (hxStar : K *ᵥ xStar = b) (x : ι → ℝ) :
    xStar - stokesVankaStep K j ω b x =
      Multigrid.residualError K.mulVecLin (stokesVankaResponse K j ω) (xStar - x) := by
  rw [stokesVankaStep_eq_residualCorrection]
  exact Multigrid.residualCorrection_error _ _ hxStar x

variable {ρ : Type*} {κs : ρ → Type*} [∀ q, Fintype (κs q)] [∀ q, DecidableEq (κs q)]

/-- A multiplicative Vanka sweep applies patches in list order to the current iterate.
Different patches may overlap and have different numbers of unknowns. -/
noncomputable def stokesVankaSweep (K : Matrix ι ι ℝ) (j : ∀ q, κs q → ι)
    (ω : ρ → ℝ) (b : ι → ℝ) (order : List ρ) (x : ι → ℝ) : ι → ℝ :=
  order.foldl (fun z q => stokesVankaStep K (j q) (ω q) b z) x

/-- An empty Vanka sweep leaves the iterate unchanged. -/
@[simp] theorem stokesVankaSweep_nil (K : Matrix ι ι ℝ) (j : ∀ q, κs q → ι)
    (ω : ρ → ℝ) (b x : ι → ℝ) : stokesVankaSweep K j ω b [] x = x := rfl

/-- The first patch of a Vanka sweep corrects the original iterate before the rest of the sweep. -/
@[simp] theorem stokesVankaSweep_cons (K : Matrix ι ι ℝ) (j : ∀ q, κs q → ι)
    (ω : ρ → ℝ) (b x : ι → ℝ) (q : ρ) (order : List ρ) :
    stokesVankaSweep K j ω b (q :: order) x =
      stokesVankaSweep K j ω b order (stokesVankaStep K (j q) (ω q) b x) := rfl

/-- The sweep propagates solution error by the ordered composition of the local
errors $I-M_qK$. This identity also permits overlapping patches. -/
theorem stokesVankaSweep_error (K : Matrix ι ι ℝ) (j : ∀ q, κs q → ι)
    (ω : ρ → ℝ) {b xStar : ι → ℝ} (hxStar : K *ᵥ xStar = b)
    (order : List ρ) (x : ι → ℝ) :
    xStar - stokesVankaSweep K j ω b order x =
      order.foldl (fun e q =>
        Multigrid.residualError K.mulVecLin (stokesVankaResponse K (j q) (ω q)) e) (xStar - x) := by
  induction order generalizing x with
  | nil => rfl
  | cons q order ih =>
    rw [stokesVankaSweep_cons, ih, stokesVankaStep_error K (j q) (ω q) hxStar]
    rfl

end Vanka

section Distributive

variable {n m : Type*}

/-- The velocity–pressure change of variables used for distributive
relaxation in (9.79) of [elman2014finite]. -/
def distributiveRelaxationTransform [DecidableEq n] (B : Matrix m n ℝ) (Fp : Matrix m m ℝ) :
    Matrix (n ⊕ m) (n ⊕ m) ℝ :=
  fromBlocks 1 Bᵀ 0 (-Fp)

variable [Fintype n] [Fintype m] [DecidableEq n]

/-- Multiplication by the distributive transform gives the commutator in
the (1,2) block and the scaled Laplacian in the (2,2) block. -/
theorem distributiveRelaxationTransform_mul (F : Matrix n n ℝ) (B : Matrix m n ℝ)
    (Fp : Matrix m m ℝ) :
    navierStokesSystemMatrix F B 0 * distributiveRelaxationTransform B Fp =
      fromBlocks F (F * Bᵀ - Bᵀ * Fp) B (B * Bᵀ) := by
  simp [navierStokesSystemMatrix, distributiveRelaxationTransform, fromBlocks_multiply,
    sub_eq_add_neg]


omit [DecidableEq n] in
/-- The augmented and original saddle systems of [elman2014finite], around
(9.80), have the same solutions. The velocity right-hand side changes by
the same multiple of the pressure load used to augment the velocity block. -/
theorem augmentedNavierStokes_iff [DecidableEq m] (F : Matrix n n ℝ) (B : Matrix m n ℝ)
    (T : Matrix m m ℝ) (γ : ℝ) (u f : n → ℝ) (p g : m → ℝ) :
    navierStokesSystemMatrix (F + γ • (Bᵀ * T⁻¹ * B)) B 0 *ᵥ Sum.elim u p =
      Sum.elim (f + γ • ((Bᵀ * T⁻¹) *ᵥ g)) g ↔
    navierStokesSystemMatrix F B 0 *ᵥ Sum.elim u p = Sum.elim f g := by
  simpa only [navierStokesSystemMatrix, neg_zero, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.smul_mulVec] using
    (Matrix.fromBlocks_transpose_zero_augment_iff (A := F) B (γ • T⁻¹) u p f g)

/-- **Equation (9.80)** of [elman2014finite]. With invertible augmented
velocity block, the pressure target is its Schur complement. -/
noncomputable def augmentedNavierStokesSchurComplement [DecidableEq m]
    (F : Matrix n n ℝ) (B : Matrix m n ℝ) (T : Matrix m m ℝ) (γ : ℝ) : Matrix m m ℝ :=
  navierStokesSchurComplement (F + γ • (Bᵀ * T⁻¹ * B)) B 0


/-- The inverse of the augmented Schur block in (9.80) adds the pressure
augmentation to the inverse original Schur block. The identity uses the
working pressure space on which the original Schur block is invertible. -/
theorem augmentedNavierStokesSchurComplement_inv [DecidableEq m]
    (F : Matrix n n ℝ) (B : Matrix m n ℝ) (T : Matrix m m ℝ) (γ : ℝ)
    (hF : IsUnit F) (hG : IsUnit (F + γ • (Bᵀ * T⁻¹ * B)))
    (hS : IsUnit (navierStokesSchurComplement F B 0)) :
    (augmentedNavierStokesSchurComplement F B T γ)⁻¹ =
      (navierStokesSchurComplement F B 0)⁻¹ + γ • T⁻¹ := by
  let W := γ • T⁻¹
  let G := F + Bᵀ * W * B
  let S := B * F⁻¹ * Bᵀ
  let Sa := B * G⁻¹ * Bᵀ
  have hGeq : G = F + γ • (Bᵀ * T⁻¹ * B) := by simp [G, W, Matrix.mul_smul, Matrix.smul_mul]
  have hSdet : IsUnit S.det := (isUnit_iff_isUnit_det _).mp
    (by simpa [S, navierStokesSchurComplement] using hS)
  have hGdet : IsUnit G.det := (isUnit_iff_isUnit_det _).mp (hGeq ▸ hG)
  have hAF : G * (F⁻¹ * Bᵀ) = Bᵀ * (1 + W * S) := by
    dsimp only [G]
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_one]
    congr 1
    · rw [← Matrix.mul_assoc, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hF),
        Matrix.one_mul]
    · simp only [S, Matrix.mul_assoc]
  have hsolve : F⁻¹ * Bᵀ = G⁻¹ * (Bᵀ * (1 + W * S)) := by
    simpa only [nonsing_inv_mul_cancel_left _ _ hGdet] using congrArg (G⁻¹ * ·) hAF
  have hSa : S = Sa * (1 + W * S) := by
    simpa only [S, Sa, Matrix.mul_assoc] using congrArg (B * ·) hsolve
  have hright : Sa * (S⁻¹ + W) = 1 := calc
    _ = Sa * ((1 + W * S) * S⁻¹) := by
      rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc W, mul_nonsing_inv _ hSdet,
        Matrix.mul_one]
    _ = S * S⁻¹ := by rw [← Matrix.mul_assoc, ← hSa]
    _ = 1 := mul_nonsing_inv _ hSdet
  have hi := Matrix.inv_eq_right_inv hright
  simpa only [Sa, S, W, hGeq, augmentedNavierStokesSchurComplement,
    navierStokesSchurComplement, add_zero] using hi

/-- Replacing the inverse original Schur block by the scaled inverse mass
gives the mass surrogate for the inverse augmented block in (9.80). -/
noncomputable def augmentedNavierStokesInverseMassModel [DecidableEq m]
    (T : Matrix m m ℝ) (ν γ : ℝ) : Matrix m m ℝ := (ν + γ) • T⁻¹

/-- The mass model adds the two inverse-mass contributions. -/
theorem augmentedNavierStokesInverseMassModel_eq [DecidableEq m]
    (T : Matrix m m ℝ) (ν γ : ℝ) :
    augmentedNavierStokesInverseMassModel T ν γ = ν • T⁻¹ + γ • T⁻¹ := by
  rw [augmentedNavierStokesInverseMassModel, add_smul]

/-- The fractional-step factorization after (9.81) uses separate
approximations to the inverse velocity block in its two factors. -/
def navierStokesTimeStepBlockFactorization [DecidableEq m]
    (F H₁ H₂ : Matrix n n ℝ) (B : Matrix m n ℝ) :
    Matrix (n ⊕ m) (n ⊕ m) ℝ × Matrix (n ⊕ m) (n ⊕ m) ℝ :=
  (fromBlocks F 0 B (-(B * H₁ * Bᵀ)), fromBlocks 1 (H₂ * Bᵀ) 0 1)

/-- Multiplying the fractional-step factors gives the displayed coupled block.
The pressure block vanishes when the two approximations agree. -/
theorem navierStokesTimeStepBlockFactorization_mul [DecidableEq m]
    (F H₁ H₂ : Matrix n n ℝ) (B : Matrix m n ℝ) :
    let factors := navierStokesTimeStepBlockFactorization F H₁ H₂ B
    factors.1 * factors.2 = fromBlocks F (F * H₂ * Bᵀ) B (B * (H₂ - H₁) * Bᵀ) := by
  simp [navierStokesTimeStepBlockFactorization, fromBlocks_multiply, Matrix.mul_assoc,
    Matrix.mul_add, Matrix.add_mul, sub_eq_add_neg]


/-- With $H_1=H_2=kQ^{-1}$, the velocity correction in the fractional-step
method uses this projection onto the null space of the discrete divergence. -/
noncomputable def navierStokesMassDivergenceProjection [DecidableEq m]
    (Q : Matrix n n ℝ) (B : Matrix m n ℝ) : Matrix n n ℝ :=
  1 - Q⁻¹ * Bᵀ * (B * Q⁻¹ * Bᵀ)⁻¹ * B

/-- The projection is divergence-free, and the correction is orthogonal
in the mass pairing to every divergence-free velocity. With a positive
definite mass matrix this is the mass-orthogonal projection. -/
theorem navierStokesMassDivergenceProjection_spec [DecidableEq m]
    (Q : Matrix n n ℝ) (B : Matrix m n ℝ)
    (hQ : IsUnit Q) (hS : IsUnit (B * Q⁻¹ * Bᵀ)) (v : n → ℝ) :
    let P := navierStokesMassDivergenceProjection Q B
    B *ᵥ (P *ᵥ v) = 0 ∧ ∀ z, B *ᵥ z = 0 → z ⬝ᵥ (Q *ᵥ (v - P *ᵥ v)) = 0 := by
  intro P
  let S := B * Q⁻¹ * Bᵀ
  let p := S⁻¹ *ᵥ (B *ᵥ v)
  have hp : S *ᵥ p = B *ᵥ v := by
    dsimp only [p]
    rw [mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hS), one_mulVec]
  have hP : P *ᵥ v = v - Q⁻¹ *ᵥ (Bᵀ *ᵥ p) := by
    simp only [P, navierStokesMassDivergenceProjection, sub_mulVec, one_mulVec, p, S,
      mulVec_mulVec, Matrix.mul_assoc]
  constructor
  · rw [hP, mulVec_sub, mulVec_mulVec, mulVec_mulVec]
    change B *ᵥ v - S *ᵥ p = 0
    exact sub_eq_zero.mpr hp.symm
  · intro z hz
    rw [hP, sub_sub_cancel, mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hQ),
      one_mulVec, dotProduct_transpose_mulVec, hz, dotProduct_zero]

/-- A velocity already satisfying the constraint is fixed by the projection. -/
theorem navierStokesMassDivergenceProjection_fixed [DecidableEq m]
    (Q : Matrix n n ℝ) (B : Matrix m n ℝ) (v : n → ℝ) (hv : B *ᵥ v = 0) :
    navierStokesMassDivergenceProjection Q B *ᵥ v = v := by
  rw [navierStokesMassDivergenceProjection, sub_mulVec, one_mulVec, ← mulVec_mulVec, hv,
    Matrix.mulVec_zero, sub_zero]


/-- With the scaled inverse mass in both fractional-step factors and zero
divergence load, the pressure solve makes the updated velocity equal to the
mass-orthogonal projection of the intermediate velocity. -/
theorem navierStokesFractionalStepVelocity_eq_projection [DecidableEq m]
    (Q : Matrix n n ℝ) (B : Matrix m n ℝ) (k : ℝ)
    (hS : IsUnit (B * Q⁻¹ * Bᵀ)) (v : n → ℝ) (p : m → ℝ)
    (hp : (k • (B * Q⁻¹ * Bᵀ)) *ᵥ p = B *ᵥ v) :
    v - (k • Q⁻¹) *ᵥ (Bᵀ *ᵥ p) = navierStokesMassDivergenceProjection Q B *ᵥ v := by
  have hscaled : (B * Q⁻¹ * Bᵀ) *ᵥ (k • p) = B *ᵥ v := by
    simpa only [mulVec_smul, smul_mulVec] using hp
  have hsolve := nonsing_inv_mulVec_eq hS hscaled
  rw [navierStokesMassDivergenceProjection, sub_mulVec, one_mulVec, smul_mulVec]
  conv_lhs =>
    rw [← mulVec_smul, ← mulVec_smul, ← hsolve]
  simp only [mulVec_mulVec, Matrix.mul_assoc]

end Distributive


section InexactNewton

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- **Equation (9.71)** of [elman2014finite]. The residual of the linear
Newton solve must be bounded by the forcing parameter times the nonlinear
residual. The linear solve is for the increment `next - x`. -/
abbrev IsInexactNewtonStep (G : X → Y) (DG : X → X →L[ℝ] Y)
    (x next : X) (η : ℝ) : Prop :=
  Newton.IsInexactResidualStep G DG x next η

/-- **Theorem 9.11** of [elman2014finite]. The error of a step based in a
sufficiently small neighborhood of the regular solution has a quadratic
term and a term proportional to the prescribed forcing. -/
theorem theorem_9_11 [CompleteSpace X] {G : X → Y} {DG : X → X →L[ℝ] Y} {xstar : X}
    (hstar : G xstar = 0) (e : X ≃L[ℝ] Y) (he : (e : X →L[ℝ] Y) = DG xstar)
    {r L : ℝ} (hr : 0 < r) (hL₀ : 0 ≤ L)
    (hG : ∀ x ∈ Metric.ball xstar r, HasFDerivAt G (DG x) x)
    (hL : ∀ x ∈ Metric.ball xstar r, ∀ y ∈ Metric.ball xstar r, ‖DG x - DG y‖ ≤ L * ‖x - y‖) :
    ∃ δ > 0, ∃ c₁ ≥ 0, ∃ c₂ ≥ 0,
      ∀ x ∈ Metric.ball xstar δ, ∀ next η, IsInexactNewtonStep G DG x next η →
        ‖xstar - next‖ ≤ c₁ * ‖xstar - x‖ ^ 2 + c₂ * η * ‖xstar - x‖ := by
  obtain ⟨δ, hδ, C, hC, c₁, hc₁, c₂, hc₂, h⟩ :=
    Newton.exists_ball_inexactResidual_bounds hstar e he hr hL₀ hG hL
  refine ⟨δ, hδ, c₁, hc₁, c₂, hc₂, fun x hx next η hs => ?_⟩
  simpa only [norm_sub_rev xstar x, norm_sub_rev xstar next] using (h x hx).2 next η hs

/-- **Equation (9.73)** of [elman2014finite]. Residual-power forcing gives the
local order estimate $\min(2,1+\alpha)$. The exact Newton term can be quadratic
when $\alpha>1$. -/
theorem inexactNewton_residual_forcing_rate [CompleteSpace X]
    {G : X → Y} {DG : X → X →L[ℝ] Y} {xstar : X}
    (hstar : G xstar = 0) (e : X ≃L[ℝ] Y) (he : (e : X →L[ℝ] Y) = DG xstar)
    {r L : ℝ} (hr : 0 < r) (hL₀ : 0 ≤ L)
    (hG : ∀ x ∈ Metric.ball xstar r, HasFDerivAt G (DG x) x)
    (hL : ∀ x ∈ Metric.ball xstar r, ∀ y ∈ Metric.ball xstar r, ‖DG x - DG y‖ ≤ L * ‖x - y‖)
    {τ α : ℝ} (hτ : 0 ≤ τ) (hα : 0 < α) :
    ∃ δ > 0, ∃ M ≥ 0, ∀ x ∈ Metric.ball xstar δ, ∀ next,
      IsInexactNewtonStep G DG x next (τ * ‖G x‖ ^ α) →
        ‖next - xstar‖ ≤ M * ‖x - xstar‖ ^ min (2 : ℝ) (1 + α) := by
  obtain ⟨δ, hδ, C, hC, c₁, hc₁, c₂, hc₂, h⟩ :=
    Newton.exists_ball_inexactResidual_bounds hstar e he hr hL₀ hG hL
  refine ⟨min δ 1, lt_min hδ zero_lt_one, c₁ + c₂ * τ * C ^ α, by positivity,
    fun x hx next hstep => ?_⟩
  let d := ‖x - xstar‖
  let q := min (2 : ℝ) (1 + α)
  have hd : 0 ≤ d := norm_nonneg _
  have hq : 0 ≤ q := le_min (by norm_num) (by positivity)
  have hd₁ : d ≤ 1 := by
    have hdist := (Metric.mem_ball.mp hx).le.trans (min_le_right δ 1)
    simpa only [dist_eq_norm, d] using hdist
  have hxδ := Metric.ball_subset_ball (min_le_left δ 1) hx
  have hu : ‖G x‖ ≤ C * d := (h x hxδ).1.2
  have hfirst : d ^ (2 : ℕ) ≤ d ^ q := by
    have heq : d ^ (2 : ℝ) = d ^ (2 : ℕ) := by
      exact_mod_cast Real.rpow_natCast d 2
    rw [← heq]
    exact Real.rpow_le_rpow_of_exponent_ge' hd hd₁ hq (min_le_left _ _)
  have hsecond : (‖G x‖ ^ α) * d ≤ C ^ α * d ^ q := by
    calc
      _ ≤ (C * d) ^ α * d :=
        mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (norm_nonneg _) hu hα.le) hd
      _ = C ^ α * d ^ (1 + α) := by
        rw [Real.mul_rpow hC.le hd, Real.rpow_add_of_nonneg hd zero_le_one hα.le, Real.rpow_one]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge' hd hd₁ hq (min_le_right _ _)) (by positivity)
  calc
    ‖next - xstar‖ ≤ c₁ * d ^ (2 : ℕ) + c₂ * (τ * ‖G x‖ ^ α) * d := (h x hxδ).2 _ _ hstep
    _ = c₁ * d ^ (2 : ℕ) + (c₂ * τ) * (‖G x‖ ^ α * d) := by ring
    _ ≤ c₁ * d ^ q + (c₂ * τ) * (C ^ α * d ^ q) := by
      exact add_le_add (mul_le_mul_of_nonneg_left hfirst hc₁)
        (mul_le_mul_of_nonneg_left hsecond (mul_nonneg hc₂ hτ))
    _ = (c₁ + c₂ * τ * C ^ α) * d ^ q := by ring

/-- **Equation (9.78)** of [elman2014finite]. A contraction estimate for the
exact Picard update persists with an additive error proportional to the
forcing tolerance and the norm of the frozen-system inverse. -/
theorem equation_9_78 (G : X → Y) (P : X → X) (B : X ≃L[ℝ] Y)
    (xstar x next : X) {c K L η : ℝ} (hη : 0 ≤ η)
    (hP : ‖P x - xstar‖ ≤ c * ‖x - xstar‖)
    (hB : ‖(B.symm : Y →L[ℝ] X)‖ ≤ K)
    (hG : ‖G x‖ ≤ L * ‖x - xstar‖)
    (hsharp : ‖B (next - P x)‖ ≤ η * ‖G x‖) :
    ‖next - xstar‖ ≤ (c + K * L * η) * ‖x - xstar‖ := by
  have hK : 0 ≤ K := (norm_nonneg _).trans hB
  have hstep : ‖next - P x‖ ≤ K * (η * (L * ‖x - xstar‖)) := by
    calc
      ‖next - P x‖ = ‖B.symm (B (next - P x))‖ := by rw [B.symm_apply_apply]
      _ ≤ ‖(B.symm : Y →L[ℝ] X)‖ * ‖B (next - P x)‖ :=
        (B.symm : Y →L[ℝ] X).le_opNorm _
      _ ≤ _ := (mul_le_mul_of_nonneg_right hB (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_left (hsharp.trans (mul_le_mul_of_nonneg_left hG hη)) hK)
  calc
    ‖next - xstar‖ = ‖(next - P x) + (P x - xstar)‖ := by rw [sub_add_sub_cancel]
    _ ≤ ‖next - P x‖ + ‖P x - xstar‖ := norm_add_le _ _
    _ ≤ _ := (add_le_add hstep hP).trans_eq (by ring)


/-- Sufficiently close initial data keep residual-power inexact Newton
iterates in a common neighborhood. They converge with the local order
bound from (9.73). -/
theorem inexactNewton_forcing_converges [CompleteSpace X]
    {G : X → Y} {DG : X → X →L[ℝ] Y} {xstar : X}
    (hstar : G xstar = 0) (e : X ≃L[ℝ] Y) (he : (e : X →L[ℝ] Y) = DG xstar)
    {r L : ℝ} (hr : 0 < r) (hL₀ : 0 ≤ L)
    (hG : ∀ x ∈ Metric.ball xstar r, HasFDerivAt G (DG x) x)
    (hL : ∀ x ∈ Metric.ball xstar r, ∀ y ∈ Metric.ball xstar r, ‖DG x - DG y‖ ≤ L * ‖x - y‖)
    {τ α : ℝ} (hτ : 0 ≤ τ) (hα : 0 < α) :
    ∃ ρ > 0, ∃ M ≥ 0, ∀ x : ℕ → X, x 0 ∈ Metric.ball xstar ρ →
      (∀ k, IsInexactNewtonStep G DG (x k) (x (k + 1)) (τ * ‖G (x k)‖ ^ α)) →
      (∀ k, x k ∈ Metric.ball xstar ρ) ∧
      (∀ k, ‖x (k + 1) - xstar‖ ≤ M * ‖x k - xstar‖ ^ min (2 : ℝ) (1 + α)) ∧
      Filter.Tendsto x Filter.atTop (𝓝 xstar) := by
  obtain ⟨δ, hδ, M, hM, hrate⟩ := inexactNewton_residual_forcing_rate hstar e he hr hL₀ hG hL hτ hα
  let q := min (2 : ℝ) (1 + α)
  have hq : 0 < q - 1 := by
    dsimp [q]
    rw [sub_pos, lt_min_iff]
    constructor <;> linarith
  let s := 1 / (2 * (M + 1))
  have hs : 0 < s := by dsimp [s]; positivity
  let ρ := min δ (s ^ (q - 1)⁻¹)
  have hρ : 0 < ρ := lt_min hδ (Real.rpow_pos_of_pos hs _)
  refine ⟨ρ, hρ, M, hM, fun x hx₀ hstep => ?_⟩
  have hlocal {k : ℕ} (hx : x k ∈ Metric.ball xstar ρ) :
      ‖x (k + 1) - xstar‖ ≤ M * ‖x k - xstar‖ ^ q :=
    hrate _ (Metric.ball_subset_ball (min_le_left _ _) hx) _ (hstep k)
  have hhalf {k : ℕ} (hx : x k ∈ Metric.ball xstar ρ) :
      ‖x (k + 1) - xstar‖ ≤ (1 / 2) * ‖x k - xstar‖ := by
    let d := ‖x k - xstar‖
    have hd : 0 ≤ d := norm_nonneg _
    have hdr : d ≤ s ^ (q - 1)⁻¹ := by
      simpa only [d, dist_eq_norm] using (Metric.mem_ball.mp hx).le.trans (min_le_right _ _)
    have hdq : d ^ (q - 1) ≤ s := by
      refine (Real.rpow_le_rpow hd hdr hq.le).trans_eq ?_
      rw [← Real.rpow_mul hs.le, inv_mul_cancel₀ hq.ne', Real.rpow_one]
    have hMs : M * s ≤ 1 / 2 := by
      dsimp [s]
      rw [mul_one_div, div_le_iff₀ (by positivity)]
      linarith
    calc
      ‖x (k + 1) - xstar‖ ≤ M * d ^ q := hlocal hx
      _ = (M * d ^ (q - 1)) * d := by
        conv_lhs => rw [show q = (q - 1) + 1 by ring]
        rw [Real.rpow_add_of_nonneg hd hq.le zero_le_one, Real.rpow_one, mul_assoc]
      _ ≤ (M * s) * d := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdq hM) hd
      _ ≤ (1 / 2) * d := mul_le_mul_of_nonneg_right hMs hd
  have hin (k : ℕ) : x k ∈ Metric.ball xstar ρ := by
    induction k with
    | zero => exact hx₀
    | succ k hk =>
      have h := hhalf hk
      have hk' := Metric.mem_ball.mp hk
      rw [dist_eq_norm] at hk'
      rw [Metric.mem_ball, dist_eq_norm]
      linarith [norm_nonneg (x k - xstar)]
  refine ⟨hin, fun k => hlocal (hin k), ?_⟩
  have hgeometric (k : ℕ) : ‖x k - xstar‖ ≤ (1 / 2 : ℝ) ^ k * ‖x 0 - xstar‖ := by
    induction k with
    | zero => simp
    | succ k hk =>
      have h := (hhalf (hin k)).trans (mul_le_mul_of_nonneg_left hk (by norm_num))
      simpa only [pow_succ', mul_assoc] using h
  refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  refine squeeze_zero (fun _ => norm_nonneg _) hgeometric ?_
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
    (by norm_num) (by norm_num)).mul_const ‖x 0 - xstar‖

/-- The residual-proportional forcing parameter in (9.77) uses $10^{-2}$
times the current nonlinear residual norm. -/
noncomputable def navierStokesInexactNewtonForcing (residual : Y) : ℝ :=
  (1 / 100 : ℝ) * ‖residual‖

end InexactNewton

section DiscreteNewton

open Chapter03 Chapter08 TopologicalSpace

variable {d : ℕ} (Ω : Opens (FlowSpace d)) (E : NavierStokesL4Embedding Ω)
variable {X : Submodule ℝ (StokesVelocity Ω)} {Q : Submodule ℝ (StokesPressure Ω)}
variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]

/-- **Equation (9.74)** of [elman2014finite]. The unstabilized Galerkin
Newton block acts on an increment about the current, possibly lifted velocity. -/
theorem equation_9_74 (φ : Module.Basis n ℝ X) (ψ : Module.Basis m ℝ Q)
    (load : StokesVelocity Ω →L[ℝ] ℝ) (ν : ℝ) (u : StokesVelocity Ω) (p : StokesPressure Ω)
    (du : n → ℝ) (dp : m → ℝ) :
    IsDiscreteNavierStokesNewtonCorrection Ω E load ν u p
      (φ.equivFun.symm du) (ψ.equivFun.symm dp) ↔
    let F := ν • mixedStokesStiffness Ω φ + vectorConvectionMatrix Ω E φ u +
      newtonDerivativeMatrix Ω E φ u
    let B := mixedStokesDivergence Ω φ ψ
    (navierStokesSystemMatrix F B 0).toEuclideanLin (WithLp.toLp 2 (Sum.elim du dp)) =
      WithLp.toLp 2 (discreteNavierStokesResidual Ω E φ ψ load ν u p) := by
  simp only [navierStokesSystemMatrix, neg_zero, toEuclideanLin_toLp,
    (WithLp.toLp_injective 2).eq_iff]
  exact equation_8_41 Ω E φ ψ load ν u p du dp

/-- The Galerkin coefficient derivative from §8.3 in the Euclidean spaces
used by the linear residual criterion. The essential lift is held fixed. -/
theorem navierStokesNewton_hasFDerivAt (φ : Module.Basis n ℝ X) (ψ : Module.Basis m ℝ Q)
    (load : StokesVelocity Ω →L[ℝ] ℝ) (ν : ℝ) (lift : StokesVelocity Ω)
    (x : EuclideanSpace ℝ (n ⊕ m)) :
    let u := lift + (φ.equivFun.symm (x.ofLp ∘ Sum.inl) : StokesVelocity Ω)
    let F := ν • mixedStokesStiffness Ω φ + vectorConvectionMatrix Ω E φ u +
      newtonDerivativeMatrix Ω E φ u
    let B := mixedStokesDivergence Ω φ ψ
    HasFDerivAt (fun y : EuclideanSpace ℝ (n ⊕ m) =>
      -WithLp.toLp 2 (discreteNavierStokesResidual Ω E φ ψ load ν
        (lift + (φ.equivFun.symm (y.ofLp ∘ Sum.inl) : StokesVelocity Ω))
        (ψ.equivFun.symm (y.ofLp ∘ Sum.inr))))
      (navierStokesSystemMatrix F B 0).toEuclideanLin.toContinuousLinearMap x := by
  intro u F B
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : n ⊕ m => ℝ)
  have h := discreteNavierStokes_hasFDerivAt Ω E φ ψ load ν lift x.ofLp
  have hcomp := e.symm.toContinuousLinearMap.hasFDerivAt.comp x
    (h.comp x e.toContinuousLinearMap.hasFDerivAt)
  apply hcomp.congr_fderiv
  ext1 z
  rw [LinearMap.coe_toContinuousLinearMap', navierStokesSystemMatrix, neg_zero]
  rfl

/-- **Equation (9.75)** of [elman2014finite], with the current Picard block
in the residual. Evaluating with the Jacobian block instead introduces
an extra momentum term from the derivative of the wind. -/
theorem equation_9_75 (F W : Matrix n n ℝ) (B : Matrix m n ℝ)
    (b : EuclideanSpace ℝ (n ⊕ m)) (u : n → ℝ) (p : m → ℝ) :
    let x := WithLp.toLp 2 (Sum.elim u p)
    b - (navierStokesSystemMatrix (F + W) B 0).toEuclideanLin x =
      (b - (navierStokesSystemMatrix F B 0).toEuclideanLin x) -
        WithLp.toLp 2 (Sum.elim (W *ᵥ u) (0 : m → ℝ)) := by
  intro x
  have hmat : navierStokesSystemMatrix (F + W) B 0 =
      navierStokesSystemMatrix F B 0 + Matrix.fromBlocks W 0 0 0 := by
    simp [navierStokesSystemMatrix, Matrix.fromBlocks_add]
  rw [hmat, map_add, LinearMap.add_apply, ← sub_sub]
  congr 1
  simp [x, fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr]

/-- **Equation (9.76)** of [elman2014finite]. For a right-hand side given by
the nonlinear residual, the Euclidean residual test on an inner iterate
is exactly the forcing condition for the corresponding outer update. -/
theorem equation_9_76 (G : EuclideanSpace ℝ (n ⊕ m) → EuclideanSpace ℝ (n ⊕ m))
    (J : EuclideanSpace ℝ (n ⊕ m) → Matrix (n ⊕ m) (n ⊕ m) ℝ)
    (b x correction : EuclideanSpace ℝ (n ⊕ m)) {η : ℝ} (hη : 0 ≤ η) :
    let residual := b - G x
    IsInexactNewtonStep (fun z => G z - b)
      (fun z => (J z).toEuclideanLin.toContinuousLinearMap) x (x + correction) η ↔
    ‖residual - (J x).toEuclideanLin correction‖ ≤ η * ‖residual‖ := by
  intro r
  change (0 ≤ η ∧ ‖(J x).toEuclideanLin ((x + correction) - x) + (G x - b)‖ ≤
      η * ‖G x - b‖) ↔ _
  rw [add_sub_cancel_left, and_iff_right hη, norm_sub_rev (G x) b]
  have hneg : (J x).toEuclideanLin correction + (G x - b) =
      -(r - (J x).toEuclideanLin correction) := by
    dsimp only [r]
    abel
  rw [hneg, norm_neg]

end DiscreteNewton

end ElmanSilvesterWathen.Chapter09
