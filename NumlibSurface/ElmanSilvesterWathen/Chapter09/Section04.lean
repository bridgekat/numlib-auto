/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.LinearAlgebra.Matrix.Assembly
import Numlib.Multigrid.ResidualCycle
import NumlibSurface.ElmanSilvesterWathen.Chapter09.Section01

/-!
# Elman, Silvester and Wathen, Chapter 9 discussion: Vanka relaxation

A Vanka patch groups velocity and pressure degrees of freedom in the original
saddle system. A multiplicative sweep applies each local correction to the
iterate produced by the preceding patch.

## Not formalized

* The main §9.4 nonlinear convergence and stopping criteria, the small-commutator
  estimate for distributive relaxation, the augmented formulation, and mesh-uniform
  Vanka smoothing remain pending.
-/

namespace ElmanSilvesterWathen.Chapter09

open Matrix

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

end Distributive

end ElmanSilvesterWathen.Chapter09
