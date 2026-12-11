/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.NumericalLinearAlgebra.Krylov.Preconditioned
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter04.ChebyshevPressure
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter04.TriangularPressureMass

/-!
# Elman, Silvester and Wathen, Chapter 4: Diagonally preconditioned CG for the pressure mass

Remark 4.5 of [elman2014finite] applies the CG convergence bound to the diagonally preconditioned
pressure mass solve. The condition number is that of the symmetric scaled pressure mass matrix.
-/

open Matrix TopologicalSpace
open scoped Matrix InnerProductSpace

namespace ElmanSilvesterWathen.Chapter04

open Chapter01

variable {n : Type*} [Fintype n] [DecidableEq n]

local notation "L" => Matrix.toEuclideanLin

private theorem real_inner_matrix (M : Matrix n n ℝ) (v : EuclideanSpace ℝ n) :
    RCLike.re (⟪L M v, v⟫_ℝ) = v.ofLp ⬝ᵥ (M *ᵥ v.ofLp) := by
  rw [RCLike.re_to_real]
  change ⟪WithLp.toLp 2 (M *ᵥ v.ofLp), WithLp.toLp 2 v.ofLp⟫_ℝ = _
  rw [EuclideanSpace.inner_toLp_toLp_real, dotProduct_comm]

/-- The diagonal mass comparison bounds the spectrum of the symmetric
scaled pressure matrix between the same two constants. -/
theorem stokesScaledPressureMass_spectrum_subset {Q : Matrix n n ℝ}
    (hQ : Q.PosDef) {a b : ℝ} (h : MassDiagonalBounds a b Q) :
    spectrum ℝ (stokesScaledPressureMass Q) ⊆ Set.Icc a b := by
  intro t ht
  have hB := stokesScaledPressureMass_boundedBy hQ h
  have ht' := (Matrix.hasEigenvalue_toEuclideanLin_iff (stokesScaledPressureMass Q) t).2 ht
  simpa only [RCLike.re_to_real] using hB.re_mem_Icc_of_hasEigenvalue ht'

/-- The effective Euclidean condition number of the diagonal pressure
preconditioner is bounded by the ratio of the two form constants. -/
theorem stokesScaledPressureMass_conditionNumber_le [Nonempty n] {Q : Matrix n n ℝ}
    (hQ : Q.PosDef) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (h : MassDiagonalBounds a b Q) :
    poissonMatrixConditionNumber (stokesScaledPressureMass Q) ≤ b / a := by
  let H := stokesScaledPressureMass Q
  have hB := stokesScaledPressureMass_boundedBy hQ h
  have hH : H.PosDef := (posDef_iff_isSymmetricCoercive _).2 (hB.isSymmetricCoercive ha)
  have heig (i : n) : hH.1.eigenvalues i ∈ Set.Icc a b :=
    stokesScaledPressureMass_spectrum_subset hQ h
      (hH.1.spectrum_real_eq_range_eigenvalues.symm ▸ Set.mem_range_self i)
  rw [poissonMatrixConditionNumber_eq_eigenvalues hH]
  have hl : a ≤ ⨅ i, hH.1.eigenvalues i := le_ciInf fun i => (heig i).1
  exact (div_le_div_of_nonneg_right (ciSup_le fun i => (heig i).2) (ha.trans_le hl).le).trans
    (div_le_div_of_nonneg_left (ha.le.trans hab) ha hl)

/-- **Remark 4.5** of [elman2014finite]. The actual PCG iteration on the
pressure mass uses the inverse of its diagonal. The mass-norm error bound
depends only on the form comparison constants, including for arbitrary
initial guesses. -/
theorem remark_4_5_diagonalPCG {Q : Matrix n n ℝ} (hQ : Q.PosDef)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (h : MassDiagonalBounds a b Q)
    {f u₀ u : EuclideanSpace ℝ n} (hu : L Q u = f) (k : ℕ) :
    let D := diagonal Q.diag
    let s := Krylov.PCG.iterate (L Q) (L D⁻¹) f u₀ k
    energyNorm (L Q) (u - s.x) ≤
      2 * ((Real.sqrt (b / a) - 1) / (Real.sqrt (b / a) + 1)) ^ k * energyNorm (L Q) (u - u₀) := by
  let D := diagonal Q.diag
  have hD : D.PosDef := posDef_diagonal_iff.mpr (fun i => hQ.diag_pos (i := i))
  have hmin (v : EuclideanSpace ℝ n) :
      a * RCLike.re (⟪L D v, v⟫_ℝ) ≤ RCLike.re (⟪L Q v, v⟫_ℝ) := by
    rw [real_inner_matrix, real_inner_matrix]
    exact (h v.ofLp).1
  have hmax (v : EuclideanSpace ℝ n) :
      RCLike.re (⟪L Q v, v⟫_ℝ) ≤ b * RCLike.re (⟪L D v, v⟫_ℝ) := by
    rw [real_inner_matrix, real_inner_matrix]
    exact (h v.ofLp).2
  exact Krylov.PCG.energyNorm_error_le (A := L Q) (Minv := L D⁻¹) (x₀ := u₀)
    hD.isPreconditioner_toEuclideanLin hQ.isSymmetricCoercive_toEuclideanLin.isSymmetric
    ha hab hmin hmax hu k

open scoped Classical in
/-- For the assembled triangular $P_1$ pressure mass, the PCG energy error
has the uniform bound $2(1/3)^k$ times its initial value. -/
theorem remark_4_5_triangular_diagonalPCG {Ω : Opens (FlowSpace 2)} (mesh : Triangulation Ω)
    {f u₀ u : EuclideanSpace ℝ (TriangleGlobalNode mesh (conformingTriangleP1 mesh).node)}
    (hu : L (triangularP1PressureMass mesh) u = f) (k : ℕ) :
    let Q := triangularP1PressureMass mesh
    let D := diagonal Q.diag
    let s := Krylov.PCG.iterate (L Q) (L D⁻¹) f u₀ k
    energyNorm (L Q) (u - s.x) ≤ 2 * (1 / 3 : ℝ) ^ k * energyNorm (L Q) (u - u₀) := by
  have hQ : (triangularP1PressureMass mesh).PosDef :=
    poissonMassMatrix_posDef (globalNodalBasis (conformingTriangleP1 mesh))
  have h := remark_4_5_diagonalPCG hQ (a := 1 / 2) (b := 2)
    (u₀ := u₀) (by norm_num) (by norm_num) (lemma_4_3_order mesh) hu k
  have hs : Real.sqrt (2 / (1 / 2 : ℝ)) = 2 := by
    norm_num [show Real.sqrt 4 = 2 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  have hr : (Real.sqrt (2 / (1 / 2 : ℝ)) - 1) / (Real.sqrt (2 / (1 / 2 : ℝ)) + 1) =
      (1 / 3 : ℝ) := by rw [hs]; norm_num
  simpa only [hr] using h

end ElmanSilvesterWathen.Chapter04
