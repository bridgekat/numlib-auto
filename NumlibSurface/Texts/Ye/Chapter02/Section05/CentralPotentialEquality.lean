/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter02.Section05
import Numlib.Analysis.Matrix.PositiveCone
import NumlibSurface.Texts.Ye.Chapter02.Section04

/-!
# Ye, Section 2.5: Central paths as minimizers of the unweighted potential

The LP and SDP statements in §2.5 of [ye1997interior] identify the
central points with the minimum level of the unweighted primal-dual
potential. In the matrix case, the scalar equality criterion applies
to the eigenvalues of the symmetric positive definite congruence.
-/

open Matrix Set Unitary
open scoped Matrix MatrixOrder

namespace Ye

variable {m n : Type*} [Fintype m] [Fintype n] [Nonempty n]

/-- **Section 2.5.1** of [ye1997interior]. A strictly feasible LP pair is
central at its mean complementarity parameter exactly when it minimizes
the unweighted primal-dual potential. -/
theorem isLPCentralPoint_iff_unweightedPotential_eq {P : LinearProgram m n}
    {x : n → ℝ} {ys : (m → ℝ) × (n → ℝ)} (hx : x ∈ P.primalInterior)
    (hs : ys ∈ P.dualInterior) :
    IsLPCentralPoint P ((x ⬝ᵥ ys.2) / Fintype.card n) x ys ↔
      analyticPrimalDualPotential x ys.2 = Fintype.card n * Real.log (Fintype.card n) := by
  have hgap : 0 < x ⬝ᵥ ys.2 :=
    Finset.sum_pos (fun j _ ↦ mul_pos (hx.2 j) (hs.2 j)) Finset.univ_nonempty
  have hμ : 0 < (x ⬝ᵥ ys.2) / (Fintype.card n : ℝ) := div_pos hgap (by positivity)
  exact ⟨fun h ↦ (analyticPrimalDualPotential_min hx.2 hs.2).2.mpr h.2.2.2,
    fun h ↦ ⟨hx, hs, hμ, (analyticPrimalDualPotential_min hx.2 hs.2).2.mp h⟩⟩

omit [Fintype m] [Nonempty n] in
private theorem posDef_eq_smul_one_iff_eig [DecidableEq n] {Y : Matrix n n ℝ}
    (hY : Y.PosDef) (μ : ℝ) :
    Y = μ • 1 ↔ ∀ j, hY.isHermitian.eigenvalues j = μ := by
  let U := hY.isHermitian.eigenvectorUnitary
  let Z := (RCLike.ofReal : ℝ → ℝ) ∘ hY.isHermitian.eigenvalues
  have hdiag : diagonal Z = μ • (1 : Matrix n n ℝ) ↔ ∀ j, Z j = μ := by
    constructor
    · intro h j
      simpa using congrArg (fun A : Matrix n n ℝ ↦ A j j) h
    · intro h
      have he : Z = μ • (1 : n → ℝ) := funext fun j ↦ by simpa using h j
      rw [he, diagonal_smul, Pi.one_def, diagonal_one]
  have hunitary : conjStarAlgAut ℝ _ (star U) Y = diagonal Z :=
    hY.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
  have hdiagEq : Y = μ • 1 ↔ diagonal Z = μ • (1 : Matrix n n ℝ) := by
    constructor
    · intro h
      rw [← hunitary, h, map_smul, map_one]
    · intro h
      rw [← hunitary, ← map_one (conjStarAlgAut ℝ _ (star U)), ← map_smul] at h
      exact (conjStarAlgAut ℝ _ (star U)).injective h
  exact hdiagEq.trans (by
    simpa only [Z, Function.comp_apply, RCLike.ofReal_real_eq_id, id_eq] using hdiag)

/-- **Section 2.5.3** of [ye1997interior]. A strictly feasible SDP pair is
central at its mean complementarity parameter exactly when it minimizes
the unweighted primal-dual potential. -/
theorem isPSPCentralPoint_iff_unweightedPotential_eq [DecidableEq n] {P : SemidefiniteProgram m n}
    {X : Matrix n n ℝ} {ys : (m → ℝ) × Matrix n n ℝ} (hx : X ∈ P.primalInterior)
    (hs : ys ∈ P.dualInterior) :
    IsPSPCentralPoint P ((X * ys.2).trace / Fintype.card n) X ys ↔
      pspPrimalDualPotential 0 X ys.2 = Fintype.card n * Real.log (Fintype.card n) := by
  let R := CFC.sqrt X
  let Y := R * ys.2 * R
  have hR₂ : R * R = X := CFC.sqrt_mul_sqrt_self X hx.1.posSemidef.nonneg
  have hR : R.IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg X)).isHermitian
  have hRu : IsUnit R := isUnit_mul_self_iff.mp (hR₂.symm ▸ hx.1.isUnit)
  have hY : Y.PosDef := by
    have hc := hs.1.conjTranspose_mul_mul_same (Matrix.mulVec_injective_iff_isUnit.mpr hRu)
    simpa only [Y, hR.eq] using hc
  have htr : Y.trace = (X * ys.2).trace := by
    change (R * ys.2 * R).trace = _
    rw [trace_mul_cycle, hR₂]
  have hdet : Y.det = X.det * ys.2.det := by
    change (R * ys.2 * R).det = _
    rw [← hR₂, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul]
    ring
  let eigen := hY.isHermitian.eigenvalues
  have heigen (i : n) : 0 < eigen i := hY.eigenvalues_pos i
  have hts : Y.trace = ∑ i, eigen i := by
    simpa only [RCLike.ofReal_real_eq_id, id_eq] using hY.isHermitian.trace_eq_sum_eigenvalues
  have hdetp : Y.det = ∏ i, eigen i := by
    simpa only [RCLike.ofReal_real_eq_id, id_eq] using hY.isHermitian.det_eq_prod_eigenvalues
  have ht : 0 < (X * ys.2).trace :=
    hx.1.posSemidef.trace_mul_pos_of_posDef hx.1.isUnit.ne_zero hs.1
  have hμ : 0 < (X * ys.2).trace / (Fintype.card n : ℝ) := div_pos ht (by positivity)
  have hp : pspPrimalDualPotential 0 X ys.2 = analyticPrimalDualPotential eigen 1 := by
    simp only [pspPrimalDualPotential, add_zero, analyticPrimalDualPotential, dualAnalyticPotential,
      dotProduct, Pi.one_apply, mul_one]
    rw [← Real.log_prod (fun i _ ↦ (heigen i).ne'), ← hdetp, hdet, ← hts, htr]
  have heq := (analyticPrimalDualPotential_min heigen (s := (1 : n → ℝ)) (fun _ ↦ zero_lt_one)).2
  simp only [dotProduct, Pi.one_apply, mul_one, ← hts, htr] at heq
  have hcent : IsPSPCentralPoint P ((X * ys.2).trace / Fintype.card n) X ys ↔
      X * ys.2 = ((X * ys.2).trace / Fintype.card n) • 1 :=
    ⟨fun h ↦ h.2.2.2, fun h ↦ ⟨hx, hs, hμ, h⟩⟩
  exact hcent.trans ((pspCentralPoint_iff_symmetric hx.1 _).trans
    ((posDef_eq_smul_one_iff_eig hY _).trans (hp ▸ heq.symm)))

/-- **Section 8.3** of [ye1997interior]. A linear program has a semidefinite
form with diagonal cost and constraint matrices. -/
def LinearProgram.diagonalSemidefiniteProgram [DecidableEq n] (P : LinearProgram m n) :
    SemidefiniteProgram m n where
  A i := diagonal (P.A i)
  b := P.b
  C := diagonal P.c
  symm_A i := diagonal_transpose (P.A i)
  symm_C := diagonal_transpose _

omit [Nonempty n] in
/-- **Section 2.5.3** of [ye1997interior]. On diagonal primal matrices and
dual slacks, the semidefinite central equations are the LP central equations. -/
theorem lp_diagonal_isPSPCentralPoint_iff [DecidableEq n] (P : LinearProgram m n)
    (μ : ℝ) (x s : n → ℝ) (y : m → ℝ) :
    IsPSPCentralPoint P.diagonalSemidefiniteProgram μ (diagonal x) (y, diagonal s) ↔
      IsLPCentralPoint P μ x (y, s) := by
  have htr (i : m) : matrixInner (diagonal (P.A i)) (diagonal x) = (P.A *ᵥ x) i := by
    simp only [matrixInner, diagonal_transpose, diagonal_mul_diagonal, trace_diagonal, mulVec,
      dotProduct]
  have hdual : (∑ i, y i • diagonal (P.A i)) + diagonal s =
      diagonal (P.Aᵀ *ᵥ y + s) := by
    ext j k
    by_cases he : j = k
    · subst k
      simp [Matrix.sum_apply, mulVec, dotProduct, mul_comm]
    · simp [Matrix.sum_apply, he]
  have hcent : diagonal x * diagonal s = μ • (1 : Matrix n n ℝ) ↔
      ∀ j, x j * s j = μ := by
    rw [diagonal_mul_diagonal, ← diagonal_one, ← diagonal_smul, diagonal_injective.eq_iff]
    exact ⟨fun h j ↦ by simpa using congrFun h j, fun h ↦ funext fun j ↦ by simpa using h j⟩
  unfold IsPSPCentralPoint IsLPCentralPoint SemidefiniteProgram.primalInterior
    SemidefiniteProgram.dualInterior LinearProgram.diagonalSemidefiniteProgram
  simp only [mem_ofPred_eq, posDef_diagonal_iff, htr, hdual,
    diagonal_injective.eq_iff, hcent]
  rw [P.mem_primalInterior, P.mem_dualInterior]
  constructor
  · rintro ⟨⟨hx, hA⟩, ⟨hs, hc⟩, hμ, hprod⟩
    exact ⟨⟨funext hA, hx⟩, ⟨hc, hs⟩, hμ, hprod⟩
  · rintro ⟨⟨hA, hx⟩, ⟨hc, hs⟩, hμ, hprod⟩
    exact ⟨⟨hx, congrFun hA⟩, ⟨hs, hc⟩, hμ, hprod⟩

end Ye
