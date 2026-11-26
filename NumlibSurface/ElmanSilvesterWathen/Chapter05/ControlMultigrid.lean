/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter02.SquareGeometricApproximation
import NumlibSurface.ElmanSilvesterWathen.Chapter05.Section03

/-!
# Elman, Silvester and Wathen, Section 5.3, shifted geometric multigrid

On the homogeneous unit-square bilinear hierarchy, the definite Helmholtz factor of (5.21)
of [elman2014finite] is $A+\beta^{-1/2}Q$, where $Q$ is the physical volume mass. Galerkin
restriction uses the transpose of the nodal prolongation. The symmetric V-cycle has an
energy contraction uniform in the grid and in the positive regularization parameter.

## Main definitions

* `ElmanSilvesterWathen.Chapter05.controlSquareLevelMatrix` assembles the definite Helmholtz factor.
* `ElmanSilvesterWathen.Chapter05.controlSquareVCycle` gives the shifted geometric V-cycle.
* `ElmanSilvesterWathen.Chapter05.controlSquareRepeatedResponse` applies a fixed number of cycles.

## Main results

* `ElmanSilvesterWathen.Chapter05.controlSquareApproximation_uniform` bounds the shifted inverse
  defect in the energy norm at the reciprocal of the scale $\sqrt{1+h^2/\sqrt{\beta}}$.
* `ElmanSilvesterWathen.Chapter05.controlSquareVCycle_energy` gives the level-independent
  V-cycle contraction of Theorem 2.15 for the shifted factor.
* `ElmanSilvesterWathen.Chapter05.controlMultigrid_realization` gives a sufficient cycle count and
  uniform Schur spectral bounds for (5.21).

## Proof outline

Shifted $H^2$ duality and square nodal interpolation give the coarse approximation when
$h^2/\sqrt{\beta} \leq 1$. For larger shifts, volume mass coercivity gives the bound directly.
The approximation and Jacobi smoothing scales match in the recursive energy estimate.
-/

open Matrix Multigrid
open scoped Matrix RealInnerProductSpace

namespace ElmanSilvesterWathen.Chapter05

open Chapter01 Chapter02 Chapter07 Chapter11 SobolevMultiIndex
open scoped ENNReal

noncomputable section

local notation "L" => Matrix.toEuclideanLin
local notation "E[" ι "]" => EuclideanSpace ℝ ι
local notation "G" => rectangularCavity 1 1
local notation "H₁" => SobolevEuclidean 2 1 2 G

/-- The volume mass of the homogeneous bilinear basis on the unit square. -/
def controlSquareLevelMass (m l : ℕ) : Matrix (poissonSquareLevel m l) (poissonSquareLevel m l) ℝ :=
  poissonMassMatrix (poissonSquareLevelBasis m l)

/-- The definite Helmholtz matrix $A+\beta^{-1/2}Q$ in (5.21) of [elman2014finite],
assembled on a square level with the physical volume mass $Q$. -/
def controlSquareLevelMatrix (m : ℕ) (β : ℝ) (l : ℕ) :
    Matrix (poissonSquareLevel m l) (poissonSquareLevel m l) ℝ :=
  controlShift (poissonSquareLevelMatrix m l) (controlSquareLevelMass m l) β

private theorem squareStiffness_posDef (m l : ℕ) : (poissonSquareLevelMatrix m l).PosDef := by
  rw [poissonSquareLevelMatrix, poissonSquareQ1AssembledStiffness_eq]
  exact poissonSquareQ1Stencil_posDef _

/-- The shifted square matrix is positive definite for every positive regularization parameter. -/
theorem controlSquareLevel_posDef (m l : ℕ) {β : ℝ} (hβ : 0 < β) :
    (controlSquareLevelMatrix m β l).PosDef :=
  controlShift_posDef (squareStiffness_posDef m l) (poissonMassMatrix_posDef _) hβ

private theorem expansion_eq_sum (m l : ℕ) (a : poissonSquareLevel m l → ℝ) :
    poissonBasisExpansion (poissonSquareLevelBasis m l) a =
      ∑ j, a j • (poissonSquareLevelBasis m l j : H₁) := by
  change ((poissonSquareLevelBasis m l).equivFun.symm a : H₁) = _
  simp only [Module.Basis.equivFun_symm_apply, Submodule.coe_sum, Submodule.coe_smul]

/-- The physical coarse volume mass is the Galerkin restriction of the fine volume mass. -/
theorem controlSquareLevelMass_galerkin (m l : ℕ) :
    controlSquareLevelMass m l =
      poissonCoarseMatrix (controlSquareLevelMass m (l + 1)) (poissonSquareLevelProlong m l) := by
  let coarse := poissonSquareLevelBasis m l
  let fine := poissonSquareLevelBasis m (l + 1)
  let P := poissonSquareLevelProlong m l
  have hP := poissonSquareLevelBasis_prolong m l
  change poissonMassMatrix coarse = poissonCoarseMatrix (poissonMassMatrix fine) P
  have he (a b : poissonSquareLevel m l → ℝ) :
      b ⬝ᵥ (poissonCoarseMatrix (poissonMassMatrix fine) P *ᵥ a) =
        b ⬝ᵥ (poissonMassMatrix coarse *ᵥ a) := by
    rw [poissonCoarseMatrix, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_transpose_mulVec,
      dotProduct_comm, poissonMassMatrix_bilinear, poissonMassMatrix_bilinear]
    have hex (x : poissonSquareLevel m l → ℝ) :
        (∑ j, (P *ᵥ x) j • (fine j : H₁)) = ∑ j, x j • (coarse j : H₁) := by
      rw [← expansion_eq_sum, ← expansion_eq_sum]
      change poissonBasisExpansion fine (poissonSquareLevelProlong m l *ᵥ x) =
        poissonBasisExpansion coarse x
      rw [← hP]
      exact poissonBasisProlongation_expand fine coarse (poissonSquareLevelSpace_le_succ m l) x
    rw [hex, hex]
  ext i j
  have h := he (Pi.single j 1) (Pi.single i 1)
  simpa only [mulVec_single_one, single_dotProduct, one_mul, Matrix.col_apply] using h.symm

/-- Rediscretizing the shifted form on the coarse level gives $P^T(A+\beta^{-1/2}Q)P$. -/
theorem controlSquareLevel_galerkin (m : ℕ) (β : ℝ) (l : ℕ) :
    controlSquareLevelMatrix m β l = poissonCoarseMatrix
      (controlSquareLevelMatrix m β (l + 1)) (poissonSquareLevelProlong m l) := by
  have hA := poissonSquareLevel_galerkin m l
  have hQ := controlSquareLevelMass_galerkin m l
  unfold controlSquareLevelMatrix controlShift
  nth_rw 1 [hA, hQ]
  simp only [poissonCoarseMatrix, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]

private theorem inner_matrix {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) (x : E[ι]) :
    ⟪L A x, x⟫ = x.ofLp ⬝ᵥ (A *ᵥ x.ofLp) := by
  rw [← show A.toQuadraticForm' x.ofLp = ⟪L A x, x⟫ from A.toQuadraticForm'_ofLp x]
  rw [Matrix.toQuadraticForm', LinearMap.BilinMap.toQuadraticMap_apply, toLinearMap₂'_apply']

private theorem squareMass_bounds (m l : ℕ) (x : E[poissonSquareLevel m l]) :
    let h := poissonSquareLevelWidth m l 1
    h ^ 2 / 9 * ‖x‖ ^ 2 ≤ ⟪L (controlSquareLevelMass m l) x, x⟫ ∧
      ⟪L (controlSquareLevelMass m l) x, x⟫ ≤ h ^ 2 * ‖x‖ ^ 2 := by
  intro h
  rw [inner_matrix, controlSquareLevelMass, poissonSquareLevelBasis_mass]
  have hlo := poissonSquareQ1AssembledMass_lower (poissonSquareLevelSize m l) h x.ofLp
  rw [WithLp.toLp_ofLp, show (1 / 9 : ℝ) * h ^ 2 = h ^ 2 / 9 by ring] at hlo
  refine ⟨hlo, ?_⟩
  have hhi := (poissonSquareQ1MassDefect_posSemidef (poissonSquareLevelSize m l) h).1
  have hx := hhi.dotProduct_mulVec_nonneg x.ofLp
  dsimp only at hx
  simp only [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul] at hx
  have hn : x.ofLp ⬝ᵥ x.ofLp = ‖x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.real_inner_eq_sum]
    rfl
  rwa [hn, sub_nonneg] at hx

private theorem squareStiffness_upper (m l : ℕ) (x : E[poissonSquareLevel m l]) :
    ⟪L (poissonSquareLevelMatrix m l) x, x⟫ ≤ 4 * ‖x‖ ^ 2 := by
  let A := poissonSquareLevelMatrix m l
  let J := L (1 - (3 : ℝ)⁻¹ • A)
  have hJ : J.IsSymmetric := by
    dsimp only [J]
    rw [map_sub, map_smul, toEuclideanLin_one]
    have hid : (LinearMap.id : Module.End ℝ E[poissonSquareLevel m l]).IsSymmetric :=
      fun _ _ => rfl
    exact hid.sub
      ((squareStiffness_posDef m l).isSymmetricCoercive_toEuclideanLin.isSymmetric.smul rfl)
  have h := (hJ.isCoerciveWith_iff_forall_hasEigenvalue (-(1 / 3 : ℝ))).2 (fun t ht => by
    change Module.End.HasEigenvalue (L (1 - (3 : ℝ)⁻¹ • A)) t at ht
    rw [show A = poissonSquareQ1Stencil (poissonSquareLevelSize m l) by
      simp only [A, poissonSquareLevelMatrix, poissonSquareQ1AssembledStiffness_eq]] at ht
    exact (poissonSquareQ1Jacobi_spectral_interval _ _ ht).1) x
  change -(1 / 3 : ℝ) * ‖x‖ ^ 2 ≤ ⟪J x, x⟫ at h
  simp only [J, map_sub, map_smul, toEuclideanLin_one, LinearMap.sub_apply, LinearMap.id_apply,
    LinearMap.smul_apply, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq] at h
  linarith only [h]

/-- The dimensionless reaction strength on a cell of side length $h$ is $h^2/\sqrt\beta$. -/
def controlSquareReaction (m : ℕ) (β : ℝ) (l : ℕ) : ℝ :=
  (Real.sqrt β)⁻¹ * poissonSquareLevelWidth m l 1 ^ 2

private theorem controlSquareReaction_pos (m l : ℕ) {β : ℝ} (hβ : 0 < β) :
    0 < controlSquareReaction m β l :=
  mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr hβ))
    (pow_pos (poissonSquareLevelWidth_pos m l) 2)

/-- The damping denominator of the square shifted cycle is $4+h^2/\sqrt\beta$. -/
def controlSquareJacobiDenominator (m : ℕ) (β : ℝ) (l : ℕ) : ℝ :=
  4 + controlSquareReaction m β l

private theorem shifted_inner (m l : ℕ) (β : ℝ) (x y : E[poissonSquareLevel m l]) :
    ⟪L (controlSquareLevelMatrix m β l) x, y⟫ =
      ⟪L (poissonSquareLevelMatrix m l) x, y⟫ +
        (Real.sqrt β)⁻¹ * ⟪L (controlSquareLevelMass m l) x, y⟫ := by
  simp only [controlSquareLevelMatrix, controlShift, map_add, map_smul, LinearMap.add_apply,
    LinearMap.smul_apply, inner_add_left, real_inner_smul_left]

/-- The shifted matrix has an upper bound $4+h^2/\sqrt\beta$ and a lower bound
$h^2/(9\sqrt\beta)$ in the coefficient norm. -/
theorem controlSquareLevel_rayleigh (m l : ℕ) {β : ℝ} (hβ : 0 < β) (x : E[poissonSquareLevel m l]) :
    controlSquareReaction m β l / 9 * ‖x‖ ^ 2 ≤
      ⟪L (controlSquareLevelMatrix m β l) x, x⟫ ∧
    ⟪L (controlSquareLevelMatrix m β l) x, x⟫ ≤
      controlSquareJacobiDenominator m β l * ‖x‖ ^ 2 := by
  obtain ⟨hlo, hhi⟩ := squareMass_bounds m l x
  have hτ : 0 ≤ (Real.sqrt β)⁻¹ := (inv_pos.mpr (Real.sqrt_pos.mpr hβ)).le
  have hAs := (squareStiffness_posDef m l).isSymmetricCoercive_toEuclideanLin
  have hA : 0 ≤ ⟪L (poissonSquareLevelMatrix m l) x, x⟫ := hAs.isPositive.re_inner_nonneg_left x
  have hA' := squareStiffness_upper m l x
  rw [shifted_inner]
  constructor
  · dsimp only [controlSquareReaction]
    nlinarith only [hA, mul_le_mul_of_nonneg_left hlo hτ]
  · dsimp only [controlSquareJacobiDenominator, controlSquareReaction]
    nlinarith only [hA', mul_le_mul_of_nonneg_left hhi hτ]

/-- The damped Jacobi eigenvalues lie in $[0,1)$ at every level, for every $\beta>0$. -/
theorem controlSquareLevel_smoothing_spectrum (m l : ℕ) {β : ℝ} (hβ : 0 < β) {t : ℝ}
    (ht : Module.End.HasEigenvalue
      (L (1 - (controlSquareJacobiDenominator m β l)⁻¹ • controlSquareLevelMatrix m β l)) t) :
    t ∈ Set.Ico (0 : ℝ) 1 := by
  let A := controlSquareLevelMatrix m β l
  let θ := controlSquareJacobiDenominator m β l
  have hθ : 0 < θ := add_pos (by norm_num) (controlSquareReaction_pos m l hβ)
  obtain ⟨x, hx, hx₀⟩ := ht.exists_hasEigenvector
  rw [Module.End.mem_eigenspace_iff] at hx
  have he := congrArg (fun v : E[poissonSquareLevel m l] => ⟪v, x⟫) hx
  change ⟪L (1 - θ⁻¹ • A) x, x⟫ = ⟪t • x, x⟫ at he
  simp only [map_sub, map_smul, toEuclideanLin_one, LinearMap.sub_apply, LinearMap.id_apply,
    LinearMap.smul_apply, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq] at he
  have hxpos := pow_pos (norm_pos_iff.mpr hx₀) 2
  have hAs := (controlSquareLevel_posDef m l hβ).isSymmetricCoercive_toEuclideanLin
  have hApos : 0 < ⟪L A x, x⟫ := hAs.isCoercive.inner_self_pos hx₀
  have hupper : ⟪L A x, x⟫ ≤ θ * ‖x‖ ^ 2 := (controlSquareLevel_rayleigh m l hβ x).2
  have hinv := mul_le_mul_of_nonneg_left hupper (inv_nonneg.mpr hθ.le)
  rw [← mul_assoc, inv_mul_cancel₀ hθ.ne', one_mul] at hinv
  have hpos := mul_pos (inv_pos.mpr hθ) hApos
  exact ⟨nonneg_of_mul_nonneg_left (by linarith only [he, hinv]) hxpos,
    (mul_lt_mul_iff_left₀ hxpos).mp (by linarith only [he, hpos])⟩

section Approximation

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

private theorem energy_sq {A : Matrix ι ι ℝ} (hA : A.PosDef) (x : E[ι]) :
    energyNorm (L A) x ^ 2 = ⟪L A x, x⟫ :=
  hA.isSymmetricCoercive_toEuclideanLin.energyNorm_sq x

private theorem le_of_sq_le_mul {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 2 ≤ a * b) :
    a ≤ b := by
  rcases eq_or_lt_of_le ha with rfl | hp
  · exact hb
  · rw [pow_two] at h
    exact (mul_le_mul_iff_right₀ hp).mp h

private theorem inverseDefect_spec {A : Matrix ι ι ℝ} {C : Matrix κ κ ℝ} (P : Matrix ι κ ℝ)
    (hA : A.PosDef) (hC : C.PosDef) (hgal : C = poissonCoarseMatrix A P) (r : E[ι]) :
    let d := L (A⁻¹ - poissonCoarseResponse A P) r
    (∀ v : E[κ], ⟪L A d, L P v⟫ = 0) ∧ ⟪L A d, d⟫ = ⟪r, d⟫ := by
  intro d
  let z := L C⁻¹ (L Pᵀ r)
  have hd : d = L A⁻¹ r - L P z := by
    simp only [d, z, map_sub, LinearMap.sub_apply, poissonCoarseResponse, ← hgal,
      toEuclideanLin_mul_apply]
  have hr : L A d = r - L A (L P z) := by
    rw [hd, map_sub, toEuclideanLin_mul_nonsing_inv_apply hA.isUnit]
  have horth (v : E[κ]) : ⟪L A d, L P v⟫ = 0 := by
    have hsol : L Pᵀ (L A (L P z)) = L Pᵀ r := by
      rw [← toEuclideanLin_mul_apply, ← toEuclideanLin_mul_apply, ← poissonCoarseMatrix, ← hgal]
      exact toEuclideanLin_mul_nonsing_inv_apply hC.isUnit _
    rw [hr, inner_sub_left, real_inner_comm (L P v) r,
      real_inner_comm (L P v) (L A (L P z)),
      ← toEuclideanLin_transpose_inner_right, ← toEuclideanLin_transpose_inner_right,
      hsol, sub_self]
  refine ⟨horth, ?_⟩
  nth_rw 1 [hr]
  rw [inner_sub_left, hA.isSymmetricCoercive_toEuclideanLin.isSymmetric (L P z) d,
    real_inner_comm (L A d) (L P z), horth z, sub_zero]


end Approximation

local notation "H₂" => SobolevEuclidean 2 2 2 G
local notation "traceD" =>
  BoundaryData.TraceFamily.traceL
    (rectangularCavity_traceFamily zero_lt_one zero_lt_one) 2 ENNReal.ofNat_ne_top

private def shiftedSquareForm (τ : ℝ) (u v : H₁) : ℝ :=
  Elliptic.dirichletForm G u v + τ * ⟪poissonVolumeValue u, poissonVolumeValue v⟫

private theorem shiftedSquareForm_comm (τ : ℝ) (u v : H₁) :
    shiftedSquareForm τ u v = shiftedSquareForm τ v u := by
  have h := (Elliptic.dirichletForm_isHermitian (Ω := G)) u v
  have he : Elliptic.dirichletForm G u v = Elliptic.dirichletForm G v u := h
  rw [shiftedSquareForm, shiftedSquareForm, he, real_inner_comm]

private theorem shiftedSquareForm_sub (τ : ℝ) (u v w : H₁) :
    shiftedSquareForm τ (u - v) w = shiftedSquareForm τ u w - shiftedSquareForm τ v w := by
  simp only [shiftedSquareForm, map_sub, sub_apply, inner_sub_left]
  ring

private theorem shiftedMatrix_form (m l : ℕ) (β : ℝ) (x y : E[poissonSquareLevel m l]) :
    ⟪L (controlSquareLevelMatrix m β l) x, y⟫ =
      shiftedSquareForm (Real.sqrt β)⁻¹
        (poissonBasisExpansion (poissonSquareLevelBasis m l) x.ofLp)
        (poissonBasisExpansion (poissonSquareLevelBasis m l) y.ofLp) := by
  have hd (A : Matrix (poissonSquareLevel m l) (poissonSquareLevel m l) ℝ) :
      ⟪L A x, y⟫ = y.ofLp ⬝ᵥ (A *ᵥ x.ofLp) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, ofLp_toEuclideanLin, star_trivial]
  rw [shifted_inner, hd, hd, ← poissonSquareLevelBasis_stiffness, controlSquareLevelMass,
    poissonStiffness_bilinear, poissonMassMatrix_bilinear, expansion_eq_sum, expansion_eq_sum]
  rfl

set_option maxHeartbeats 700000 in
-- Elaborate the physical finite element space and the trace submodule together.
private theorem shiftedOrthogonal_small (C₁ C₂ : ℝ) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hinterp : ∀ m l (u : H₂), traceD (poissonH2InEnergy u) = 0 →
      ∃ v : poissonSquareLevelSpace m l,
        gradNorm (poissonH2InEnergy u - v.val) ≤ C₁ * poissonSquareLevelWidth m l 1 * ‖u‖ ∧
        ‖poissonVolumeValue (poissonH2InEnergy u - v.val)‖ ≤
          C₂ * poissonSquareLevelWidth m l 1 ^ 2 * ‖u‖)
    (m l : ℕ) {β : ℝ} (hβ : 0 < β) (hs : controlSquareReaction m β (l + 1) ≤ 1)
    (e : E[poissonSquareLevel m (l + 1)])
    (he : ∀ y : E[poissonSquareLevel m l],
      ⟪L (controlSquareLevelMatrix m β (l + 1)) e, L (poissonSquareLevelProlong m l) y⟫ = 0) :
    let CΩ := Real.sqrt (Fintype.card (MultiIndexLE (Fin 2) 2))
    ‖e‖ ≤ (3 * (2 * C₁ + 4 * C₂) * CΩ) *
      energyNorm (L (controlSquareLevelMatrix m β (l + 1))) e := by
  intro CΩ
  let A := controlSquareLevelMatrix m β (l + 1)
  let fine := poissonSquareLevelBasis m (l + 1)
  let coarse := poissonSquareLevelBasis m l
  let P := poissonSquareLevelProlong m l
  let τ := (Real.sqrt β)⁻¹
  let h := poissonSquareLevelWidth m (l + 1) 1
  let b := energyNorm (L A) e
  let v := poissonBasisExpansion fine e.ofLp
  let f := poissonVolumeValue v
  have hτ : 0 ≤ τ := inv_nonneg.mpr (Real.sqrt_nonneg β)
  have hh : 0 < h := poissonSquareLevelWidth_pos m (l + 1)
  have hb : 0 ≤ b := energyNorm_nonneg (L A) e
  have hv : v ∈ SobolevEuclideanZero 2 1 2 G :=
    poissonSquareLevelSpace_le_zero m (l + 1) ((fine.equivFun.symm e.ofLp).property)
  have htrace : traceD v = 0 :=
    (rectangularCavity_traceFamily zero_lt_one zero_lt_one).traceL_eq_zero_of_mem_zero
      (p := 2) ENNReal.ofNat_ne_top hv
  obtain ⟨u, htr, hdual, hreg⟩ := poissonUnitSquare_shiftedDirichletH2 hτ f
  obtain ⟨iv, hi₁, hi₂⟩ := hinterp m l u htr
  let z : E[poissonSquareLevel m l] := WithLp.toLp 2 (coarse.equivFun iv)
  have hpro : poissonBasisExpansion fine (L P z).ofLp = iv.val := by
    rw [ofLp_toEuclideanLin]
    change poissonBasisExpansion fine (poissonSquareLevelProlong m l *ᵥ z.ofLp) = iv.val
    rw [← poissonSquareLevelBasis_prolong m l,
      poissonBasisProlongation_expand fine coarse (poissonSquareLevelSpace_le_succ m l)]
    change (coarse.equivFun.symm (coarse.equivFun iv) : H₁) = iv.val
    rw [LinearEquiv.symm_apply_apply]
  have horth : shiftedSquareForm τ iv.val v = 0 := by
    rw [shiftedSquareForm_comm, ← hpro]
    exact (shiftedMatrix_form m (l + 1) β e (L P z)).symm.trans (he z)
  let d := poissonH2InEnergy u - iv.val
  have hdu := hdual ⟨v, htrace⟩
  change shiftedSquareForm τ (poissonH2InEnergy u) v = ⟪f, f⟫ at hdu
  have hd : shiftedSquareForm τ d v = ‖f‖ ^ 2 := by
    dsimp only [d]
    rw [shiftedSquareForm_sub, horth, sub_zero, hdu, real_inner_self_eq_norm_sq]
  have henergy : b ^ 2 = gradNorm v ^ 2 + τ * ‖f‖ ^ 2 := by
    dsimp only [b, A]
    rw [energy_sq (controlSquareLevel_posDef m (l + 1) hβ), shiftedMatrix_form,
      shiftedSquareForm, Elliptic.dirichletForm_self_eq_gradNorm_sq, real_inner_self_eq_norm_sq]
  have hb₁ : gradNorm v ≤ b := (sq_le_sq₀ (gradNorm_nonneg _) hb).mp <| by
    rw [henergy]
    exact le_add_of_nonneg_right (mul_nonneg hτ (sq_nonneg _))
  have hb₂ : Real.sqrt τ * ‖f‖ ≤ b :=
    (sq_le_sq₀ (by positivity) hb).mp <| by
      rw [henergy, mul_pow, Real.sq_sqrt hτ]
      exact le_add_of_nonneg_left (sq_nonneg _)
  have hform : ‖f‖ ^ 2 ≤ (gradNorm d + Real.sqrt τ * ‖poissonVolumeValue d‖) * b := calc
    ‖f‖ ^ 2 = shiftedSquareForm τ d v := hd.symm
    _ ≤ gradNorm d * gradNorm v + τ * (‖poissonVolumeValue d‖ * ‖f‖) :=
      add_le_add ((le_abs_self _).trans (Elliptic.abs_dirichletForm_le G d v))
        (mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) hτ)
    _ = gradNorm d * gradNorm v + (Real.sqrt τ * ‖poissonVolumeValue d‖) *
        (Real.sqrt τ * ‖f‖) := by
      linear_combination -‖poissonVolumeValue d‖ * ‖f‖ * Real.sq_sqrt hτ
    _ ≤ _ := by
      rw [add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left hb₁ (gradNorm_nonneg _))
        (mul_le_mul_of_nonneg_left hb₂ (by positivity))
  have hsqrt : Real.sqrt τ * h ≤ 1 := (sq_le_sq₀ (by positivity) zero_le_one).mp <| by
    rw [mul_pow, Real.sq_sqrt hτ, one_pow]
    exact hs
  have hwidth : poissonSquareLevelWidth m l 1 = 2 * h := by
    have hw := poissonSquareLevelSize_meshWidth m l 1
    change h = poissonSquareLevelWidth m l 1 / 2 at hw
    linarith only [hw]
  have hgrad : gradNorm d ≤ (2 * C₁) * h * ‖u‖ := by
    rw [hwidth] at hi₁
    convert hi₁ using 1
    ring
  have hvol : Real.sqrt τ * ‖poissonVolumeValue d‖ ≤ (4 * C₂) * h * ‖u‖ := calc
    _ ≤ Real.sqrt τ * (C₂ * (2 * h) ^ 2 * ‖u‖) := by
      rw [hwidth] at hi₂
      exact mul_le_mul_of_nonneg_left hi₂ (Real.sqrt_nonneg _)
    _ = (Real.sqrt τ * h) * ((4 * C₂) * h * ‖u‖) := by ring
    _ ≤ _ := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hsqrt (by positivity :
        0 ≤ (4 * C₂) * h * ‖u‖)
  have hcoeff := (squareMass_bounds m (l + 1) e).1
  rw [inner_matrix, controlSquareLevelMass, poissonMassMatrix_quadratic] at hcoeff
  rw [← expansion_eq_sum] at hcoeff
  change h ^ 2 / 9 * ‖e‖ ^ 2 ≤ ‖f‖ ^ 2 at hcoeff
  have hvol_e : h / 3 * ‖e‖ ≤ ‖f‖ :=
    (sq_le_sq₀ (by positivity) (norm_nonneg f)).mp (by nlinarith only [hcoeff])
  have hu := (add_le_add hgrad hvol).trans (show
      2 * C₁ * h * ‖u‖ + 4 * C₂ * h * ‖u‖ ≤ (2 * C₁ + 4 * C₂) * h * (CΩ * ‖f‖) from by
    rw [← add_mul, ← add_mul]
    exact mul_le_mul_of_nonneg_left hreg (by positivity))
  have hf : ‖f‖ ≤ (2 * C₁ + 4 * C₂) * h * CΩ * b := by
    apply le_of_sq_le_mul (norm_nonneg f) (by positivity)
    exact (hform.trans (mul_le_mul_of_nonneg_right hu hb)).trans_eq (by ring)
  apply (mul_le_mul_iff_right₀ (div_pos hh (by norm_num : (0 : ℝ) < 3))).mp
  exact (hvol_e.trans hf).trans_eq (by ring)

/-- The square-root scale $\sqrt{1+h^2/\sqrt\beta}$ balances diffusion and reaction in the
scaled smoothing and approximation estimates. -/
def controlSquareScale (m : ℕ) (β : ℝ) (l : ℕ) : ℝ :=
  Real.sqrt (1 + controlSquareReaction m β l)

private theorem controlSquareScale_pos (m l : ℕ) {β : ℝ} (hβ : 0 < β) :
    0 < controlSquareScale m β l :=
  Real.sqrt_pos.mpr (add_pos zero_lt_one (controlSquareReaction_pos m l hβ))

/-- The shifted inverse defect satisfies (2.54) of [elman2014finite] with the reaction-dependent
scale. One approximation constant works for every positive $\beta$, initial grid, and level. -/
theorem controlSquareApproximation_uniform :
    ∃ C : ℝ, 0 < C ∧ ∀ m β, 0 < β →
      poissonApproximationProperty (fun l => controlSquareLevelMatrix m β (l + 1))
        (poissonSquareLevelProlong m) (fun l => controlSquareScale m β (l + 1)) C := by
  obtain ⟨C₁, C₂, hC₁, hC₂, hinterp⟩ := poissonSquareLevel_h2Approximation
  let CΩ := Real.sqrt (Fintype.card (MultiIndexLE (Fin 2) 2))
  let C := max (3 * (2 * C₁ + 4 * C₂) * CΩ) 3
  have hC : 0 < C := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  refine ⟨Real.sqrt 2 * C, by positivity, fun m β hβ l r => ?_⟩
  let A := controlSquareLevelMatrix m β (l + 1)
  let P := poissonSquareLevelProlong m l
  let e := L (A⁻¹ - poissonCoarseResponse A P) r
  let s := controlSquareReaction m β (l + 1)
  let b := energyNorm (L A) e
  have hA : A.PosDef := controlSquareLevel_posDef m (l + 1) hβ
  have hs : 0 < s := controlSquareReaction_pos m (l + 1) hβ
  have hb : 0 ≤ b := energyNorm_nonneg _ _
  have hscale : 0 < 1 + s := add_pos zero_lt_one hs
  obtain ⟨he, htest⟩ := inverseDefect_spec P hA (controlSquareLevel_posDef m l hβ)
    (controlSquareLevel_galerkin m β l) r
  have hpair : b ^ 2 = ⟪r, e⟫ := (energy_sq hA e).trans htest
  have hcs : b ^ 2 ≤ ‖r‖ * ‖e‖ := hpair.le.trans (real_inner_le_norm r e)
  have hbound : Real.sqrt (1 + s) * ‖e‖ ≤ Real.sqrt 2 * C * b := by
    by_cases hsmall : s ≤ 1
    · have h := shiftedOrthogonal_small C₁ C₂ hC₁ hC₂ hinterp m l hβ hsmall e he
      have h' : ‖e‖ ≤ C * b := h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hb)
      rw [mul_assoc]
      exact mul_le_mul (Real.sqrt_le_sqrt (by linarith only [hsmall])) h'
        (norm_nonneg _) (Real.sqrt_nonneg _)
    · have hlo : s / 9 * ‖e‖ ^ 2 ≤ b ^ 2 := by
        dsimp only [b]
        rw [energy_sq hA]
        exact (controlSquareLevel_rayleigh m (l + 1) hβ e).1
      apply (sq_le_sq₀ (by positivity) (by positivity)).mp
      rw [mul_pow, Real.sq_sqrt hscale.le, mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]
      calc
        (1 + s) * ‖e‖ ^ 2 ≤ (2 * s) * ‖e‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (by linarith only [le_of_not_ge hsmall]) (sq_nonneg _)
        _ ≤ 2 * 3 ^ 2 * b ^ 2 := by nlinarith only [hlo]
        _ ≤ _ := by
          gcongr
          exact le_max_right _ _
  change b ≤ (Real.sqrt 2 * C / Real.sqrt (1 + s)) * ‖r‖
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ (Real.sqrt_pos.mpr hscale)).2
  apply le_of_sq_le_mul (by positivity) (by positivity)
  have h := mul_le_mul_of_nonneg_left hcs (Real.sqrt_nonneg (1 + s))
  calc
    (b * Real.sqrt (1 + s)) ^ 2 = Real.sqrt (1 + s) * (Real.sqrt (1 + s) * b ^ 2) := by ring
    _ ≤ Real.sqrt (1 + s) * (Real.sqrt (1 + s) * (‖r‖ * ‖e‖)) :=
      mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _)
    _ = (Real.sqrt (1 + s) * ‖r‖) * (Real.sqrt (1 + s) * ‖e‖) := by ring
    _ ≤ (Real.sqrt (1 + s) * ‖r‖) * (Real.sqrt 2 * C * b) := by gcongr
    _ = _ := by ring

private theorem squareStiffness_lower :
    ∃ c : ℝ, 0 < c ∧ ∀ m l (x : E[poissonSquareLevel m l]),
      c * poissonSquareLevelWidth m l 1 ^ 2 * ‖x‖ ^ 2 ≤
        ⟪L (poissonSquareLevelMatrix m l) x, x⟫ := by
  obtain ⟨R, hR⟩ := (rectangularCavityBoundaryData zero_lt_one zero_lt_one).isBounded.subset_ball
    (0 : FlowSpace 2)
  let S := max R 1
  have hS : 0 ≤ S := zero_le_one.trans (le_max_right R 1)
  have hG : (G : Set (FlowSpace 2)) ⊆ Metric.ball 0 S :=
    hR.trans (Metric.ball_subset_ball (le_max_left R 1))
  let d : ℝ := 1 + (2 * S) ^ 2
  have hd : 0 < d := by dsimp only [d]; positivity
  refine ⟨1 / (9 * d), by positivity, fun m l x => ?_⟩
  let v := poissonBasisExpansion (poissonSquareLevelBasis m l) x.ofLp
  have hv : v ∈ SobolevEuclideanZero 2 1 2 G :=
    poissonSquareLevelSpace_le_zero m l ((poissonSquareLevelBasis m l).equivFun.symm _).prop
  have hp : ‖v‖ ^ 2 ≤ d * Elliptic.dirichletForm G v v :=
    Elliptic.norm_sq_le_dirichletForm_self hS hG hv
  have hvol : ‖poissonVolumeValue v‖ ≤ ‖v‖ := norm_fnL_apply_le _
  have hm := (squareMass_bounds m l x).1
  rw [inner_matrix, controlSquareLevelMass, poissonMassMatrix_quadratic, ← expansion_eq_sum]
    at hm
  have ha : ⟪L (poissonSquareLevelMatrix m l) x, x⟫ = Elliptic.dirichletForm G v v := by
    rw [inner_matrix, ← poissonSquareLevelBasis_stiffness, poissonStiffness_bilinear,
      ← expansion_eq_sum]
  have h := hm.trans ((pow_le_pow_left₀ (norm_nonneg _) hvol 2).trans hp)
  rw [ha]
  apply (mul_le_mul_iff_right₀ hd).mp
  calc
    _ = poissonSquareLevelWidth m l 1 ^ 2 / 9 * ‖x‖ ^ 2 := by field_simp
    _ ≤ _ := by simpa only [mul_comm d] using h

/-- After normalization by $1+h^2/\sqrt\beta$, the coefficient quadratic form is bounded
above by $4$ and below by a constant times $h^2$, uniformly in the level and in $\beta>0$. -/
theorem controlSquareLevel_scaledRayleigh :
    ∃ c : ℝ, 0 < c ∧ ∀ m l β, 0 < β → ∀ x : E[poissonSquareLevel m l],
      let s := controlSquareReaction m β l
      let h := poissonSquareLevelWidth m l 1
      c * (1 + s) * h ^ 2 * ‖x‖ ^ 2 ≤ ⟪L (controlSquareLevelMatrix m β l) x, x⟫ ∧
        ⟪L (controlSquareLevelMatrix m β l) x, x⟫ ≤ 4 * (1 + s) * ‖x‖ ^ 2 := by
  obtain ⟨c₀, hc₀, hA⟩ := squareStiffness_lower
  let c := min c₀ (1 / 9 : ℝ)
  have hc : 0 < c := lt_min hc₀ (by norm_num)
  refine ⟨c, hc, fun m l β hβ x => ?_⟩
  let s := controlSquareReaction m β l
  let h := poissonSquareLevelWidth m l 1
  have hs : 0 ≤ s := (controlSquareReaction_pos m l hβ).le
  have hh : 0 < h := poissonSquareLevelWidth_pos m l
  have hh₁ : h ≤ 1 := by
    unfold h poissonSquareLevelWidth
    exact (div_le_one (by positivity)).2 (le_add_of_nonneg_left (Nat.cast_nonneg _))
  have h₀ : c * h ^ 2 * ‖x‖ ^ 2 ≤ ⟪L (poissonSquareLevelMatrix m l) x, x⟫ :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_left _ _)
      (sq_nonneg h)) (sq_nonneg ‖x‖)).trans (hA m l x)
  have h₁ : c * s * ‖x‖ ^ 2 ≤ (Real.sqrt β)⁻¹ * ⟪L (controlSquareLevelMass m l) x, x⟫ := by
    have hQ := (squareMass_bounds m l x).1
    change h ^ 2 / 9 * ‖x‖ ^ 2 ≤ _ at hQ
    calc
      _ ≤ (1 / 9 : ℝ) * s * ‖x‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_right _ _) hs) (sq_nonneg _)
      _ = (Real.sqrt β)⁻¹ * (h ^ 2 / 9 * ‖x‖ ^ 2) := by
        dsimp only [h, s, controlSquareReaction]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hQ (inv_nonneg.mpr (Real.sqrt_nonneg _))
  change c * (1 + s) * h ^ 2 * ‖x‖ ^ 2 ≤ _ ∧ _ ≤ 4 * (1 + s) * ‖x‖ ^ 2
  constructor
  · rw [shifted_inner]
    have hh₂ : h ^ 2 ≤ 1 := by simpa only [one_pow] using pow_le_pow_left₀ hh.le hh₁ 2
    have hb := mul_le_mul_of_nonneg_left hh₂ (mul_nonneg (mul_nonneg hc.le hs) (sq_nonneg ‖x‖))
    nlinarith only [h₀, h₁, hb]
  · have hhi := (controlSquareLevel_rayleigh m l hβ x).2
    change _ ≤ (4 + s) * ‖x‖ ^ 2 at hhi
    exact hhi.trans (mul_le_mul_of_nonneg_right (by linarith only [hs]) (sq_nonneg _))

private def controlSquareSmoother (m : ℕ) (β : ℝ) (l : ℕ) :
    Matrix (poissonSquareLevel m l) (poissonSquareLevel m l) ℝ :=
  (controlSquareJacobiDenominator m β l)⁻¹ • 1

/-- The shifted geometric V-cycle uses equal numbers of scalar Jacobi sweeps, transpose
restriction, and an exact solve on the coarsest square grid. -/
def controlSquareVCycle (m : ℕ) (β : ℝ) (k l : ℕ) :
    Module.End ℝ E[poissonSquareLevel m l] :=
  algorithm_2_7 (fun i => L (controlSquareLevelMatrix m β i))
    (fun i => L (controlSquareSmoother m β i)) (fun i => L (controlSquareSmoother m β i))
    (fun i => poissonEuclideanTransfer (poissonSquareLevelProlong m i)) k k
    (L (controlSquareLevelMatrix m β 0)⁻¹) l

/-- The shifted square V-cycle contracts in the shifted energy norm at rate $K/(K+k)$,
where $k$ is the positive number of Jacobi sweeps on each side. The same $K$ works
for every initial square grid, level and positive regularization parameter. -/
theorem controlSquareVCycle_energy :
    ∃ K : ℝ, 0 < K ∧ ∀ m β, 0 < β → ∀ k : ℕ, 0 < k → ∀ l (x : E[poissonSquareLevel m l]),
      let A := L (controlSquareLevelMatrix m β l)
      energyNorm A (residualError A (controlSquareVCycle m β k l) x) ≤
        K / (K + (k : ℝ)) * energyNorm A x := by
  obtain ⟨C, hC, happ⟩ := controlSquareApproximation_uniform
  refine ⟨2 * C ^ 2, by positivity, fun m β hβ k hk l x => ?_⟩
  have hden (i : ℕ) : 0 < controlSquareJacobiDenominator m β i :=
    add_pos (by norm_num) (controlSquareReaction_pos m i hβ)
  have hscale (i : ℕ) :
      controlSquareJacobiDenominator m β i ≤ 4 * controlSquareScale m β i ^ 2 := by
    rw [controlSquareScale, Real.sq_sqrt
      (add_nonneg zero_le_one (controlSquareReaction_pos m i hβ).le)]
    unfold controlSquareJacobiDenominator
    linarith only [(controlSquareReaction_pos m i hβ).le]
  have h := theorem_2_15 (controlSquareLevelMatrix m β) (poissonSquareLevelProlong m)
    (controlSquareJacobiDenominator m β) (controlSquareScale m β)
    (fun i => controlSquareLevel_posDef m i hβ) (controlSquareLevel_galerkin m β)
    hden (fun i => controlSquareScale_pos m i hβ) (Θ := 4) (σ := 0)
    (by norm_num) le_rfl zero_lt_one hscale
    (fun i _ ht => by
      simpa only [neg_zero] using
        Set.Ico_subset_Icc_self (controlSquareLevel_smoothing_spectrum m i hβ ht))
    (happ m β hβ) k hk l x
  have hd : (4 : ℝ) * poissonJacobiLossConstant 0 = 2 := by
    norm_num [poissonJacobiLossConstant]
  simpa only [controlSquareVCycle, controlSquareSmoother, hd] using h

/-! ### Repeated cycle responses and the matched Schur factor -/

/-- The matrix mapping a load to the iterate after $j$ shifted geometric V-cycles from zero. -/
def controlSquareRepeatedResponse (m : ℕ) (β : ℝ) (k j l : ℕ) :
    Matrix (poissonSquareLevel m l) (poissonSquareLevel m l) ℝ :=
  Matrix.toEuclideanLin.symm
    (repeatResponse (L (controlSquareLevelMatrix m β l)) (controlSquareVCycle m β k l) j)

/-- With positive sweep and cycle counts, the repeated response and its inverse are
symmetric positive definite. The inverse can serve as $P$ in (5.21) of [elman2014finite]. -/
theorem controlSquareRepeatedResponse_posDef (m : ℕ) {β : ℝ} (hβ : 0 < β)
    {k j : ℕ} (hk : 0 < k) (hj : 0 < j) (l : ℕ) :
    (controlSquareRepeatedResponse m β k j l).PosDef ∧
      (controlSquareRepeatedResponse m β k j l)⁻¹.PosDef := by
  obtain ⟨K, hK, hrate⟩ := controlSquareVCycle_energy
  let A := controlSquareLevelMatrix m β
  let S := controlSquareSmoother m β
  let P := poissonSquareLevelProlong m
  have hA (i : ℕ) := controlSquareLevel_posDef m i hβ
  have hg (i : ℕ) (x : E[poissonSquareLevel m i]) :
      L (P i)ᵀ (L (A (i + 1)) (L (P i) x)) = L (A i) x := by
    rw [← toEuclideanLin_mul_apply, ← toEuclideanLin_mul_apply, ← poissonCoarseMatrix,
      ← controlSquareLevel_galerkin m β i]
  have hpair (i : ℕ) (x y : E[poissonSquareLevel m i]) : ⟪L (S i) x, y⟫ = ⟪x, L (S i) y⟫ := by
    have hs : (S i)ᵀ = S i := by simp [S, controlSquareSmoother, transpose_smul]
    rw [← hs, toEuclideanLin_transpose_inner_left, hs]
  have hq : 0 ≤ K / (K + (k : ℝ)) := by positivity
  have hq' : K / (K + (k : ℝ)) < 1 :=
    (div_lt_one (by positivity)).2 (lt_add_of_pos_right _ (by exact_mod_cast hk))
  have h := poissonMultigridRepeatedResponse_posDef (fun i => L (A i))
    (fun i => L (S i)) (fun i => L (S i)) (fun i => L (A i)⁻¹)
    (fun i => poissonEuclideanTransfer (P i)) k l
    (fun i => (hA i).isSymmetricCoercive_toEuclideanLin)
    (fun i x y => (toEuclideanLin_transpose_inner_right (P i) x y).symm)
    hg (fun i => toEuclideanLin_mul_nonsing_inv_apply (hA i).isUnit) hpair
    false j hj hq hq' (hrate m β hβ k hk l)
  have hR : (controlSquareRepeatedResponse m β k j l).PosDef := by
    apply (posDef_iff_isSymmetricCoercive _).2
    simpa only [controlSquareRepeatedResponse, LinearEquiv.apply_symm_apply, A, S, P,
      Bool.false_eq_true, ite_false, controlSquareVCycle] using h
  exact ⟨hR, hR.inv⟩

private theorem normSq_eq_dotProduct {ι : Type*} [Fintype ι] (x : E[ι]) :
    ‖x‖ ^ 2 = x.ofLp ⬝ᵥ x.ofLp := by
  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.real_inner_eq_sum]
  rfl

private theorem energyNorm_matrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (x : E[ι]) :
    energyNorm (L A) x = Real.sqrt (x.ofLp ⬝ᵥ (A *ᵥ x.ofLp)) :=
  congrArg Real.sqrt (inner_matrix A x)

private theorem repeated_error (m l k j : ℕ) (β : ℝ) (x : E[poissonSquareLevel m l]) :
    L (1 - controlSquareRepeatedResponse m β k j l * controlSquareLevelMatrix m β l) x =
      (residualError (L (controlSquareLevelMatrix m β l)) (controlSquareVCycle m β k l) ^ j) x := by
  let A := L (controlSquareLevelMatrix m β l)
  let M := controlSquareVCycle m β k l
  have he := residualCorrection_error A (repeatResponse A M j) (rfl : A x = A x) 0
  rw [residualCorrection_repeatResponse, residualCorrection_iterate_error A M rfl, sub_zero] at he
  rw [map_sub, LinearMap.sub_apply, toEuclideanLin_one_apply, toEuclideanLin_mul_apply,
    controlSquareRepeatedResponse, LinearEquiv.apply_symm_apply]
  exact (residualError_apply A (repeatResponse A M j) x).symm.trans he.symm

/-- After $j$ square V-cycles with $k$ sweeps on each side, the Euclidean error factor is bounded
by $D h^{-1}(K/(K+k))^j$. Both constants are independent of the positive shift and the grid. -/
theorem controlSquareVCycle_euclidean :
    ∃ D K : ℝ, 0 < D ∧ 0 < K ∧ ∀ m l β, 0 < β → ∀ k : ℕ, 0 < k → ∀ j : ℕ,
      ∀ x : E[poissonSquareLevel m l],
        ‖L (1 - controlSquareRepeatedResponse m β k j l * controlSquareLevelMatrix m β l) x‖ ≤
          D / poissonSquareLevelWidth m l 1 * (K / (K + (k : ℝ))) ^ j * ‖x‖ := by
  obtain ⟨c, hc, hscale⟩ := controlSquareLevel_scaledRayleigh
  obtain ⟨K, hK, hrate⟩ := controlSquareVCycle_energy
  refine ⟨Real.sqrt (4 / c), K, Real.sqrt_pos.mpr (by positivity), hK,
    fun m l β hβ k hk j x => ?_⟩
  let A := controlSquareLevelMatrix m β l
  let M := controlSquareVCycle m β k l
  let T := residualError (L A) M
  let ρ := K / (K + (k : ℝ))
  let h := poissonSquareLevelWidth m l 1
  let s := 1 + controlSquareReaction m β l
  let e (i : ℕ) := ((T ^ i) x).ofLp
  have hρ : 0 ≤ ρ := by dsimp only [ρ]; positivity
  have hs : 0 < s := add_pos zero_lt_one (controlSquareReaction_pos m l hβ)
  have hh : 0 < h := poissonSquareLevelWidth_pos m l
  have hpow (i : ℕ) : energyNorm (L A) ((T ^ i) x) ≤ ρ ^ i * energyNorm (L A) x := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ' T, Module.End.mul_apply, pow_succ' ρ, mul_assoc]
      exact (hrate m β hβ k hk l ((T ^ i) x)).trans (mul_le_mul_of_nonneg_left ih hρ)
  have hlo (u : poissonSquareLevel m l → ℝ) : (c * s) * h ^ 2 * (u ⬝ᵥ u) ≤ u ⬝ᵥ (A *ᵥ u) := by
    have he := (hscale m l β hβ (WithLp.toLp 2 u)).1
    rw [inner_matrix, normSq_eq_dotProduct, WithLp.ofLp_toLp] at he
    exact he
  have hhi (u : poissonSquareLevel m l → ℝ) : u ⬝ᵥ (A *ᵥ u) ≤ (4 * s) * (u ⬝ᵥ u) := by
    have he := (hscale m l β hβ (WithLp.toLp 2 u)).2
    rw [inner_matrix, normSq_eq_dotProduct, WithLp.ofLp_toLp] at he
    exact he
  have henergy : Real.sqrt (e j ⬝ᵥ (A *ᵥ e j)) ≤ ρ ^ j * Real.sqrt (e 0 ⬝ᵥ (A *ᵥ e 0)) := by
    simpa only [e, ← energyNorm_matrix, pow_zero, Module.End.one_apply] using hpow j
  have he := energy_contraction_to_euclidean A (mul_pos hc hs) (by positivity) hh hρ
    hlo hhi e j henergy
  rw [show 4 * s / (c * s) = 4 / c by field_simp] at he
  rw [repeated_error]
  simpa only [e, WithLp.toLp_ofLp, pow_zero, Module.End.one_apply, T, A, M, ρ, h] using he

/-- A logarithmic number of shifted square V-cycles gives a symmetric positive definite matched
factor $P$ in (5.21) of [elman2014finite]. For any target Euclidean contraction $0<\gamma<1$,
the resulting Schur spectrum lies in an interval independent of the grid and of $\beta>0$. -/
theorem controlMultigrid_realization :
    ∃ D K : ℝ, 0 < D ∧ 0 < K ∧ ∀ m l β, 0 < β → ∀ k : ℕ, 0 < k →
      ∀ γ : ℝ, 0 < γ → γ < 1 → ∀ j : ℕ, 0 < j →
      ⌈Real.log (D / (poissonSquareLevelWidth m l 1 * γ)) /
        Real.log (K / (K + (k : ℝ)))⁻¹⌉₊ ≤ j →
      let A := poissonSquareLevelMatrix m l
      let Q := controlSquareLevelMass m l
      let P := (controlSquareRepeatedResponse m β k j l)⁻¹
      P.PosDef ∧ equation_5_18 (controlSquareLevelMatrix m β l) P γ ∧
        spectrum ℂ (complexify ((equation_5_21 P Q)⁻¹ * poissonControlSchur A Q β)) ⊆
          Complex.ofReal '' Set.Icc ((1 / 18) * (1 - γ) ^ 2) (9 * (1 + γ) ^ 2) := by
  obtain ⟨D, K, hD, hK, hbound⟩ := controlSquareVCycle_euclidean
  refine ⟨D, K, hD, hK, fun m l β hβ k hk γ hγ hγ' j hj hcount => ?_⟩
  let h := poissonSquareLevelWidth m l 1
  let Q := controlSquareLevelMass m l
  let R := controlSquareRepeatedResponse m β k j l
  let P := R⁻¹
  let ρ := K / (K + (k : ℝ))
  have hh : 0 < h := poissonSquareLevelWidth_pos m l
  have hρ : 0 < ρ := by dsimp only [ρ]; positivity
  have hρ' : ρ < 1 :=
    (div_lt_one (by positivity)).2 (lt_add_of_pos_right _ (by exact_mod_cast hk))
  obtain ⟨hR, hP⟩ := controlSquareRepeatedResponse_posDef m hβ hk hj l
  have hPinv : P⁻¹ = R :=
    nonsing_inv_nonsing_inv R ((isUnit_iff_isUnit_det R).mp hR.isUnit)
  have hcount' : ⌈Real.log ((D / h) / γ) / Real.log ρ⁻¹⌉₊ ≤ j := by
    rw [div_div]
    exact hcount
  have hfactor := poissonControl_logarithmic_cycles (div_pos hD hh) hρ hρ' hγ hcount'
  have heuc : equation_5_18 (controlSquareLevelMatrix m β l) P γ := by
    refine (equation_5_18_iff _ _ _).2 ⟨hγ.le, hγ', fun x => ?_⟩
    rw [hPinv]
    exact (hbound m l β hβ k hk j x).trans
      (mul_le_mul_of_nonneg_right hfactor (norm_nonneg _))
  refine ⟨hP, heuc, ?_⟩
  have hQ : Q.PosDef := poissonMassMatrix_posDef _
  have hPs : Pᵀ = P := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hP.isHermitian.eq
  have hmass (x : poissonSquareLevel m l → ℝ) :=
    squareMass_bounds m l (WithLp.toLp 2 x)
  have hlo (x : poissonSquareLevel m l → ℝ) : h ^ 2 / 9 * (x ⬝ᵥ x) ≤ x ⬝ᵥ (Q *ᵥ x) := by
    simpa only [inner_matrix, normSq_eq_dotProduct, WithLp.ofLp_toLp] using (hmass x).1
  have hhi (x : poissonSquareLevel m l → ℝ) : x ⬝ᵥ (Q *ᵥ x) ≤ h ^ 2 * (x ⬝ᵥ x) := by
    simpa only [inner_matrix, normSq_eq_dotProduct, WithLp.ofLp_toLp] using (hmass x).2
  have hs := inexact_control_schur_spectrum (squareStiffness_posDef m l) hQ hPs hP.isUnit hβ
    heuc (by positivity : 0 < h ^ 2 / 9) (pow_pos hh 2) hlo hhi
  rw [show h ^ 2 / 9 / h ^ 2 = 1 / 9 by field_simp,
    show h ^ 2 / (h ^ 2 / 9) = 9 by field_simp] at hs
  have hlow : (1 / 2 : ℝ) * (1 / 9 * (1 - γ) ^ 2) = (1 / 18) * (1 - γ) ^ 2 := by ring
  rwa [hlow] at hs

end

end ElmanSilvesterWathen.Chapter05
