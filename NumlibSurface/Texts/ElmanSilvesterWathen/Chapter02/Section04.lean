/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter02.Section01
import Numlib.NumericalLinearAlgebra.Krylov.Convergence.MinRes
import Numlib.NumericalLinearAlgebra.Krylov.GalerkinMinRes
import Numlib.NumericalLinearAlgebra.Krylov.Singular
import Numlib.LinearAlgebra.Matrix.LU

/-!
# Elman, Silvester and Wathen, Section 2.4: The Lanczos and minimum residual methods

For a real symmetric operator the Lanczos process compresses the operator to a symmetric tridiagonal
matrix on the Krylov basis. CG is recovered from the square compression, whereas MINRES solves the
least-squares problem with the extra Lanczos row. The residual is bounded by normalized polynomials
on the spectrum, including when the enclosing interval contains zero. This material accompanies
Chapter 2 of [elman2014finite].

## Deviations from the source

* Algorithm 2.4 uses the equivalent banded Givens factor of the extended Lanczos matrix. The two
  previous directions determine the next update. These definitions read entries from the backbone
  rotations globally. The companion `Chapter02.MinresLocal` gives the state-cached recurrence. At a
  zero QR pivot the algorithm preserves the achieved residual and reports breakdown. A zero Lanczos
  remainder is processed as the last column, including the case of exact convergence.
* The two-interval Chebyshev estimate is an extension of (2.41). The even and odd bounds have
  exponents $j$ at steps $2j$ and $2j+1$.
-/

open Krylov Matrix Polynomial
open scoped RealInnerProductSpace Matrix

namespace ElmanSilvesterWathen.Chapter02

variable {n : ℕ}
local notation "Vec" => EuclideanSpace ℝ (Fin n)
local notation "Mat" => Matrix (Fin n) (Fin n) ℝ
local notation "L" => Matrix.toEuclideanLin

section Lanczos

variable (A : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin n))

/-- **Equation (2.30)** of [elman2014finite]. The zero-based Lanczos vectors
$v_j$ start with $b/\|b\|$. The backbone takes nonnegative off-diagonals, as
in Algorithm 2.4, and extends the vectors by zero from the Krylov grade onward. -/
noncomputable abbrev poissonLanczos (A : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) (j : ℕ) : Vec := Arnoldi.vec (L A) b j

/-- The first normalized Lanczos vector recovers the starting vector on
multiplication by its norm, including the zero start. -/
theorem poissonLanczos_start : ‖b‖ • poissonLanczos A b 0 = b :=
  Arnoldi.smul_vec_zero (L A) b

/-- The first Lanczos column has no term from a previous vector. -/
theorem poissonLanczos_recurrence_zero (hA : (L A).IsSymmetric) :
    L A (poissonLanczos A b 0) =
      Lanczos.alpha (L A) b 0 • poissonLanczos A b 0 +
        Lanczos.beta (L A) b 0 • poissonLanczos A b 1 := by
  simpa only [RCLike.ofReal_real_eq_id, id_eq] using Lanczos.apply_vec_zero b hA

/-- The Lanczos column relation (2.30) at the subsequent columns. -/
theorem poissonLanczos_recurrence_succ (hA : (L A).IsSymmetric) (j : ℕ) :
    L A (poissonLanczos A b (j + 1)) =
      Lanczos.beta (L A) b j • poissonLanczos A b j +
        Lanczos.alpha (L A) b (j + 1) • poissonLanczos A b (j + 1) +
        Lanczos.beta (L A) b (j + 1) • poissonLanczos A b (j + 2) := by
  simpa only [RCLike.ofReal_real_eq_id, id_eq] using Lanczos.apply_vec b hA j

/-- For a nonzero starting vector, the first new Lanczos direction vanishes
exactly at the grade. The condition $j+1<\operatorname{grade}(A,b)$ ensures
the next vector is present and the off-diagonal is strictly positive. -/
theorem poissonLanczos_beta_pos_iff (j : ℕ) :
    0 < Lanczos.beta (L A) b j ↔ j + 1 < grade (L A) b := by
  rw [lt_iff_le_and_ne, ne_comm]
  simp [Lanczos.beta_nonneg, Lanczos.beta_eq_zero_iff]

private theorem realMatrix_map_algebraMap {ι κ : Type*} (T : Matrix ι κ ℝ) :
    T.map (algebraMap ℝ ℝ) = T := by
  ext
  simp

private theorem lanczos_hessenbergSq (hA : (L A).IsSymmetric) (k : ℕ) :
    Arnoldi.hessenbergSq (L A) b k = Lanczos.tridiag (L A) b k := by
  exact (Lanczos.hessenbergSq_eq_map_tridiag b hA k).trans
    (realMatrix_map_algebraMap _)

private theorem lanczos_hessenberg (hA : (L A).IsSymmetric) (k : ℕ) :
    Arnoldi.hessenberg (L A) b k = Lanczos.tridiagExt (L A) b k := by
  exact (Lanczos.hessenberg_eq_map_tridiagExt b hA k).trans
    (realMatrix_map_algebraMap _)

/-- **Equations (2.31)–(2.32)** of [elman2014finite]. Through the grade, the
available columns are an orthonormal basis of the Krylov space. The entries
of $V_k^T A V_k$ are those of the square tridiagonal matrix, and applying $A$
to a column combination gives the extended tridiagonal relation. The extra
column is zero at the grade. -/
theorem poissonLanczos_tridiagonalization (hA : (L A).IsSymmetric) {k : ℕ}
    (hk : k ≤ grade (L A) b) :
    Orthonormal ℝ (fun j : Fin k => poissonLanczos A b j) ∧
      Submodule.span ℝ (Set.range fun j : Fin k => poissonLanczos A b j) =
        poissonKrylovSubspace A b k ∧
      (∀ i j : Fin k, ⟪poissonLanczos A b i, L A (poissonLanczos A b j)⟫ =
        Lanczos.tridiag (L A) b k i j) ∧
      ∀ y : Fin k → ℝ, L A (∑ j, y j • poissonLanczos A b j) =
        ∑ i : Fin (k + 1), (Lanczos.tridiagExt (L A) b k *ᵥ y) i • poissonLanczos A b i := by
  refine ⟨?_, span_range_vec (L A) b k, ?_, ?_⟩
  · refine ⟨fun i => Arnoldi.norm_vec_eq_one_of_lt_grade (L A) b (i.isLt.trans_le hk),
      fun i j hij => Arnoldi.inner_vec_eq_zero (L A) b (fun h => hij (Fin.ext h))⟩
  · intro i j
    exact congrFun (congrFun (lanczos_hessenbergSq A b hA k) i) j
  · intro y
    rw [Arnoldi.apply_sum, lanczos_hessenberg A b hA]

/-- In (2.31), the extended product is the square tridiagonal product plus
the last Lanczos direction. This formula also holds at breakdown. -/
theorem poissonLanczos_apply_sum (hA : (L A).IsSymmetric) (k : ℕ) (y : Fin (k + 1) → ℝ) :
    L A (∑ j, y j • poissonLanczos A b j) =
      (∑ j, (Lanczos.tridiag (L A) b (k + 1) *ᵥ y) j • poissonLanczos A b j) +
        (Lanczos.beta (L A) b k * y (Fin.last k)) • poissonLanczos A b (k + 1) := by
  have h := Lanczos.apply_sum b hA k y
  rw [realMatrix_map_algebraMap] at h
  exact h

/-- Each Lanczos diagonal is the Rayleigh numerator of its column. -/
theorem poissonLanczos_alpha (j : ℕ) :
    Lanczos.alpha (L A) b j = ⟪L A (poissonLanczos A b j), poissonLanczos A b j⟫ := by
  simp [Lanczos.alpha, Arnoldi.coeff, real_inner_comm]

/-- Each available Lanczos diagonal is positive for an SPD matrix. -/
theorem poissonLanczos_alpha_pos (hA : A.PosDef) {j : ℕ}
    (hj : j < grade (L A) b) : 0 < Lanczos.alpha (L A) b j := by
  rw [poissonLanczos_alpha]
  have hp := (Matrix.posDef_iff_isSymmetricCoercive A).mp hA
  exact (LinearMap.isCoercive_iff_forall_pos (L A)).mp hp.isCoercive _
    (fun h => hj.not_ge ((Arnoldi.vec_eq_zero_iff (L A) b j).mp h))

/-- An SPD matrix has SPD compression on every available Lanczos basis. -/
theorem poissonLanczos_tridiag_posDef (hA : A.PosDef) {k : ℕ}
    (hk : k ≤ grade (L A) b) : (Lanczos.tridiag (L A) b k).PosDef := by
  let T := Lanczos.tridiag (L A) b k
  have hp := (Matrix.posDef_iff_isSymmetricCoercive A).mp hA
  have hc := (poissonLanczos_tridiagonalization A b hp.isSymmetric hk).2.2.1
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr
    ⟨Matrix.isHermitian_iff_isSymm.mpr (Lanczos.tridiag_isSymm (L A) b k), ?_⟩
  intro y hy
  let w := ∑ i : Fin k, y i • poissonLanczos A b i
  have hw : w ≠ 0 := by
    have he :=
      norm_sum_smul_vec_eq (L A) b y (fun i hi => (Nat.not_lt_of_ge hi (i.isLt.trans_le hk)).elim)
    intro hz
    change ‖w‖ = ‖WithLp.toLp 2 y‖ at he
    rw [hz, norm_zero] at he
    exact hy (WithLp.toLp_injective 2 (norm_eq_zero.mp he.symm))
  have hf (i : Fin k) : ⟪poissonLanczos A b i, L A w⟫ = (T *ᵥ y) i := by
    simp [w, map_sum, inner_sum, real_inner_smul_right, hc, T, mulVec, dotProduct, mul_comm]
  have he : ⟪w, L A w⟫ = y ⬝ᵥ (T *ᵥ y) := by
    conv_lhs => rw [show w = ∑ i : Fin k, y i • poissonLanczos A b i from rfl, sum_inner]
    simp only [real_inner_smul_left, dotProduct]; exact Finset.sum_congr rfl fun i _ =>
      congrArg (y i * ·) (hf i)
  rw [star_trivial, ← he, real_inner_comm]
  exact (LinearMap.isCoercive_iff_forall_pos (L A)).mp hp.isCoercive w hw

end Lanczos

section CG

/-- **Equation (2.34)** of [elman2014finite]. The signs $(-1)^j$ convert the
nonnegative-off-diagonal Lanczos vectors to the normalized CG residuals.
The adjacent Lanczos coefficient is the residual norm ratio divided by the
CG step length. The formulas apply before the corresponding residual vanishes. -/
theorem cg_lanczos_normalizedResiduals {A : Mat} (hA : A.PosDef) (b x₀ : Vec) (j : ℕ)
    (hr : (algorithm_2_1 A b x₀ j).r ≠ 0) :
    poissonLanczos A (b - L A x₀) j =
      ((-1 : ℝ) ^ j * ‖(algorithm_2_1 A b x₀ j).r‖⁻¹) • (algorithm_2_1 A b x₀ j).r ∧
    ((algorithm_2_1 A b x₀ (j + 1)).r ≠ 0 →
      Lanczos.beta (L A) (b - L A x₀) j =
        ‖(algorithm_2_1 A b x₀ (j + 1)).r‖ /
          (‖(algorithm_2_1 A b x₀ j).r‖ * CG.alpha (L A) (algorithm_2_1 A b x₀ j))) := by
  have hp := (Matrix.posDef_iff_isSymmetricCoercive A).mp hA
  refine ⟨?_, fun hn => ?_⟩
  · simpa only [RCLike.ofReal_real_eq_id, id_eq] using CG.arnoldi_vec_eq b x₀ hp j hr
  · simpa only [RCLike.re_to_real] using CG.lanczos_beta_eq b x₀ hp hn

/-- In the negative-sign Lanczos convention of (2.34), the final subdiagonal
is minus the square root of the CG direction coefficient divided by the step length. -/
theorem cg_lanczos_negativeOffDiagonal {A : Mat} (hA : A.PosDef) (b x₀ : Vec) {j : ℕ}
    (hr : (algorithm_2_1 A b x₀ (j + 1)).r ≠ 0) :
    -Lanczos.beta (L A) (b - L A x₀) j =
      -Real.sqrt (CG.beta (L A) (algorithm_2_1 A b x₀ j)) /
        CG.alpha (L A) (algorithm_2_1 A b x₀ j) := by
  have hp := (Matrix.posDef_iff_isSymmetricCoercive A).mp hA
  have h := CG.lanczos_beta_eq b x₀ hp hr
  rw [CG.beta_iterate, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, ← div_pow,
    Real.sqrt_sq (div_nonneg (norm_nonneg _) (norm_nonneg _)), neg_div, div_div]
  simpa only [RCLike.re_to_real] using congrArg Neg.neg h

/-- The unnormalized CG residual column relation (2.33) for the columns
after the initial one. Only the preceding CG pivot is divided by. -/
theorem cg_lanczos_residual_column {A : Mat} (hA : A.PosDef) (b x₀ : Vec) (j : ℕ)
    (hr : (algorithm_2_1 A b x₀ j).r ≠ 0) :
    let B := L A
    let s := algorithm_2_1 A b x₀ j
    let t := algorithm_2_1 A b x₀ (j + 1)
    let q := CG.alpha B t * CG.beta B s / CG.alpha B s
    (algorithm_2_1 A b x₀ (j + 2)).r =
      (-CG.alpha B t) • B t.r + (1 + q) • t.r - q • s.r := by
  dsimp only [algorithm_2_1]
  have hpos := (Matrix.posDef_iff_isSymmetricCoercive A).mp hA
  have hne := CG.alpha_ne_zero b x₀ hpos hr
  have hprev := CG.iterate_succ_r (L A) b x₀ j
  have hp : (L A) (algorithm_2_1 A b x₀ j).p =
      (CG.alpha (L A) (algorithm_2_1 A b x₀ j))⁻¹ •
        ((algorithm_2_1 A b x₀ j).r - (algorithm_2_1 A b x₀ (j + 1)).r) := by
    rw [hprev, sub_sub_cancel, smul_smul, inv_mul_cancel₀ hne, one_smul]
  rw [CG.iterate_succ_r (L A) b x₀ (j + 1), CG.iterate_succ_p (L A) b x₀ j,
    map_add, map_smul, hp]
  module

section ResidualColumns

variable (A : Matrix (Fin n) (Fin n) ℝ) (b x₀ : EuclideanSpace ℝ (Fin n))

private noncomputable abbrev residualAt (j : ℕ) : Vec := (algorithm_2_1 A b x₀ j).r
private noncomputable abbrev stepAt (j : ℕ) : ℝ := CG.alpha (L A) (algorithm_2_1 A b x₀ j)
private noncomputable abbrev directionWeightAt (j : ℕ) : ℝ :=
  CG.beta (L A) (algorithm_2_1 A b x₀ j)

local notation "r" => residualAt A b x₀
local notation "α" => stepAt A b x₀
local notation "β" => directionWeightAt A b x₀

private noncomputable def residualDiagonal : ℕ → ℝ
  | 0 => (α 0)⁻¹
  | j + 1 => (α (j + 1))⁻¹ + β j / α j

/-- The tridiagonal matrix $S_k$ of (2.33) in [elman2014finite], with rows
and columns indexed from zero. -/
noncomputable def cgLanczosResidualMatrix (k : ℕ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.tridiagonalOfNat (residualDiagonal A b x₀)
    (fun i => -(α (i - 1))⁻¹) (fun i => -β i / α i) k

/-- The signed Lanczos matrix $\widetilde T_k$ of (2.34), with the same
diagonal as the usual Lanczos compression and nonpositive off-diagonals. -/
noncomputable def cgLanczosSignedMatrix (k : ℕ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.tridiagonalOfNat (Lanczos.alpha (L A) (b - L A x₀))
    (fun i => -Lanczos.beta (L A) (b - L A x₀) (i - 1))
    (fun i => -Lanczos.beta (L A) (b - L A x₀) i) k

/-- Alternating column signs convert the standard Lanczos compression
to the signed compression in (2.34). -/
theorem cgLanczosSignedMatrix_eq_sign_conjugation (k : ℕ) :
    let D := Matrix.diagonal (fun i : Fin k => (-1 : ℝ) ^ (i : ℕ))
    cgLanczosSignedMatrix A b x₀ k =
      D * Lanczos.tridiag (L A) (b - L A x₀) k * D := by
  dsimp only
  ext i j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Lanczos.tridiag_apply]
  simp only [cgLanczosSignedMatrix, Matrix.tridiagonalOfNat, Matrix.of_apply]
  have hs (l : ℕ) : (-1 : ℝ) ^ l * (-1) ^ l = 1 := by rw [← mul_pow]; norm_num
  by_cases he : (i : ℕ) = j
  · simp only [he, ite_true, mul_right_comm _ _ ((-1 : ℝ) ^ (j : ℕ)), hs, one_mul]
  by_cases hl : (j : ℕ) + 1 = i
  · have hu : ¬ (i : ℕ) + 1 = j := by omega
    simp only [he, hl, hu, ite_true, ite_false]
    rw [show (i : ℕ) - 1 = j by omega, ← hl, pow_succ]
    linear_combination Lanczos.beta (L A) (b - L A x₀) j * hs j
  by_cases hu : (i : ℕ) + 1 = j
  · simp only [he, hl, hu, ite_true, ite_false]
    rw [← hu, pow_succ]
    linear_combination Lanczos.beta (L A) (b - L A x₀) i * hs i
  simp [he, hl, hu]

/-- **Equations (2.33)–(2.34)** of [elman2014finite]. Scaling the residual
coordinates by their column norms transforms $S_k$ into the signed Lanczos
compression. The inverse diagonal is valid for every retained column. -/
theorem cg_lanczos_residualDiagonalSimilarity (hA : A.PosDef) {k : ℕ}
    (hr : ∀ i : Fin k, r i ≠ 0) :
    let D := Matrix.diagonal (fun i : Fin k => ‖r i‖)
    D * cgLanczosResidualMatrix A b x₀ k * D⁻¹ = cgLanczosSignedMatrix A b x₀ k := by
  dsimp only
  have hp := (Matrix.posDef_iff_isSymmetricCoercive A).mp hA
  have hn (i : Fin k) : ‖r i‖ ≠ 0 := norm_ne_zero_iff.mpr (hr i)
  have hα (i : Fin k) : α i ≠ 0 := CG.alpha_ne_zero b x₀ hp (hr i)
  have hβ (i : ℕ) : β i = ‖r (i + 1)‖ ^ 2 / ‖r i‖ ^ 2 := by
    change CG.beta (L A) (CG.iterate (L A) b x₀ i) = _
    rw [CG.beta_iterate, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  have hdiag (i : Fin k) :
      residualDiagonal A b x₀ i = Lanczos.alpha (L A) (b - L A x₀) i := by
    rcases i with ⟨_ | i, hi⟩
    · simpa only [RCLike.ofReal_real_eq_id, id_eq, residualDiagonal] using
        (CG.lanczos_alpha_zero_eq b x₀ hp (hr ⟨0, hi⟩)).symm
    · simpa only [RCLike.ofReal_real_eq_id, id_eq, residualDiagonal] using
        (CG.lanczos_alpha_succ_eq b x₀ hp (hr ⟨i + 1, hi⟩)).symm
  have hinv : (Matrix.diagonal (fun i : Fin k => ‖r i‖))⁻¹ =
      Matrix.diagonal (fun i : Fin k => ‖r i‖⁻¹) := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    exact congrArg Matrix.diagonal (funext fun i => mul_inv_cancel₀ (hn i))
  rw [hinv]
  ext i j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp only [cgLanczosResidualMatrix, cgLanczosSignedMatrix,
    Matrix.tridiagonalOfNat, Matrix.of_apply]
  by_cases heq : (i : ℕ) = j
  · have hij : i = j := Fin.ext heq
    subst j
    simp only [ite_true, hdiag]
    rw [mul_right_comm, mul_inv_cancel₀ (hn i), one_mul]
  by_cases hsub : (j : ℕ) + 1 = i
  · have hsuper : ¬ (i : ℕ) + 1 = j := by omega
    have hb : Lanczos.beta (L A) (b - L A x₀) j = ‖r i‖ / (‖r j‖ * α j) := by
      have hr' : r (j + 1) ≠ 0 := by rw [hsub]; exact hr i
      have h := (cg_lanczos_normalizedResiduals hA b x₀ j (hr j)).2 hr'
      change _ = ‖r (j + 1)‖ / (‖r j‖ * α j) at h
      rwa [hsub] at h
    simp only [heq, hsub, hsuper, ite_false, ite_true]
    rw [show (i : ℕ) - 1 = j by omega, hb]
    field_simp [hα j, hn j]
  by_cases hsuper : (i : ℕ) + 1 = j
  · have hb := (cg_lanczos_normalizedResiduals hA b x₀ i (hr i)).2 (show r (i + 1) ≠
      0 by simpa only [hsuper] using hr j)
    simp only [heq, hsub, hsuper, ite_false, ite_true]
    rw [hβ, hb, hsuper]
    field_simp [hα i, hn i, hn j]
  simp [heq, hsub, hsuper]

private theorem apply_residual_eq (hA : A.PosDef) {j : ℕ} (hr : r j ≠ 0) :
    L A (r j) = residualDiagonal A b x₀ j • r j -
      (α j)⁻¹ • r (j + 1) -
      (if j = 0 then 0 else (β (j - 1) / α (j - 1)) • r (j - 1)) := by
  have hp := (Matrix.posDef_iff_isSymmetricCoercive A).mp hA
  have ha : α j ≠ 0 := CG.alpha_ne_zero b x₀ hp hr
  cases j with
  | zero =>
    have h := CG.iterate_succ_r (L A) b x₀ 0
    rw [CG.direction_zero] at h
    change r (0 + 1) = r 0 - α 0 • L A (r 0) at h
    simp only [ite_true, sub_zero, residualDiagonal]
    rw [h, smul_sub, smul_smul, inv_mul_cancel₀ ha, one_smul, sub_sub_cancel]
  | succ j =>
    have hprev : r j ≠ 0 := by
      intro hz
      have hs := CG.iterate_eq_of_residual_eq_zero (A := L A) b x₀ hz 1
      exact hr ((congrArg CG.State.r hs).trans hz)
    have h := cg_lanczos_residual_column hA b x₀ j hprev
    change r (j + 1 + 1) = (-α (j + 1)) • L A (r (j + 1)) +
      (1 + α (j + 1) * β j / α j) • r (j + 1) -
      (α (j + 1) * β j / α j) • r j at h
    simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel, residualDiagonal]
    rw [h]
    match_scalars <;> field_simp [ha] <;> simp

/-- **Equation (2.33)** of [elman2014finite]. The unnormalized residual
columns satisfy the tridiagonal relation with a last-column correction. This
includes the terminal case, where the next residual vanishes. -/
theorem cg_lanczos_residualMatrix_relation (hA : A.PosDef) {k : ℕ}
    (hr : ∀ j : Fin k, r j ≠ 0) :
    let R : Matrix (Fin n) (Fin k) ℝ := Matrix.of (fun i j => r j i)
    A * R = R * cgLanczosResidualMatrix A b x₀ k -
      Matrix.of (fun (i : Fin n) (j : Fin k) => if (j : ℕ) + 1 =
      k then (α j)⁻¹ * r k i else 0) := by
  dsimp only
  ext i j
  change (L A (r j)) i =
    ((fun l : Fin k => r l i) ᵥ* cgLanczosResidualMatrix A b x₀ k) j -
      (if (j : ℕ) + 1 = k then (α j)⁻¹ * r k i else 0)
  rw [cgLanczosResidualMatrix, Matrix.tridiagonalOfNat_vecMul, apply_residual_eq A b x₀ hA (hr j)]
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  by_cases hzero : (j : ℕ) = 0
  · simp only [hzero, ite_true, PiLp.zero_apply, sub_zero, lt_irrefl, dite_false]
    by_cases hlast : (j : ℕ) + 1 < k
    · rw [dite_eq_left (show 0 + 1 < k by omega), ite_eq_right (by omega)]
      ring
    · rw [dite_eq_right (show ¬ 0 + 1 < k by omega), ite_eq_left (by omega)]
      rw [show k = 1 by omega]
      simp [mul_comm]
  · rw [dite_eq_left (Nat.pos_of_ne_zero hzero), ite_eq_right hzero, PiLp.smul_apply, smul_eq_mul]
    by_cases hlast : (j : ℕ) + 1 < k
    · rw [dite_eq_left hlast, ite_eq_right (by omega), Nat.add_sub_cancel]
      ring
    · have hrnext : r k = r (j + 1) := congrArg r (by omega)
      rw [dite_eq_right hlast, ite_eq_left (by omega), hrnext]
      ring

end ResidualColumns

/-- **Equations (2.35)–(2.38)** of [elman2014finite]. A solution to the
square Lanczos system gives the CG iterate. Its residual is the last
Lanczos direction scaled by the corresponding off-diagonal and coefficient.
The terminal remainder gives residual zero even though the next basis vector
has been extended by zero. -/
theorem cg_lanczos_recovery {A : Mat} (hA : A.PosDef) (b x₀ : Vec) {k : ℕ}
    (hk : k + 1 ≤ grade (L A) (b - L A x₀)) (y : Fin (k + 1) → ℝ)
    (hy : Lanczos.tridiag (L A) (b - L A x₀) (k + 1) *ᵥ y =
      firstVec ‖b - L A x₀‖ (k + 1)) :
    let x := (algorithm_2_1 A b x₀ (k + 1)).x
    let z := Lanczos.beta (L A) (b - L A x₀) k * y (Fin.last k)
    x = x₀ + ∑ j, y j • poissonLanczos A (b - L A x₀) j ∧
      b - L A x = -z • poissonLanczos A (b - L A x₀) (k + 1) ∧
      ‖b - L A x‖ = |z| := by
  dsimp only
  have hp := (Matrix.posDef_iff_isSymmetricCoercive A).mp hA
  rw [← lanczos_hessenbergSq A _ hp.isSymmetric] at hy
  have hgal := (isGalerkinIterate_iff_mulVec_eq hk y).mpr (by simpa using hy)
  have hx := (existsUnique_isGalerkinIterate_of_isCoercive hp.isCoercive b x₀ (k + 1)).unique
    (CG.isGalerkinIterate b x₀ hp (k + 1)) hgal
  have hres := residual_galerkin_eq (A := L A) (by omega : 0 < k + 1) y hy
  simp only [Nat.add_sub_cancel] at hres
  have hβ : Arnoldi.coeff (L A) (b - L A x₀) (k + 1) k =
      Lanczos.beta (L A) (b - L A x₀) k := (Lanczos.coe_beta (L A) (b - L A x₀) k).symm
  rw [hβ] at hres
  have hres' : b - L A (x₀ + ∑ j, y j • poissonLanczos A (b - L A x₀) j) =
      -(Lanczos.beta (L A) (b - L A x₀) k * y (Fin.last k)) •
        poissonLanczos A (b - L A x₀) (k + 1) := hres
  refine ⟨hx, by rw [hx]; exact hres', ?_⟩
  rw [hx, hres', norm_smul, Real.norm_eq_abs, abs_neg]
  rcases lt_or_eq_of_le hk with h | h
  · rw [Arnoldi.norm_vec_eq_one_of_lt_grade (L A) _ h, mul_one]
  · have hz : Lanczos.beta (L A) (b - L A x₀) k = 0 := by
      simpa only [Lanczos.beta_eq_zero_iff] using h.ge
    simp [hz]

end CG

section Optimality

/-- **Equation (2.39)** of [elman2014finite]. A MINRES iterate has minimal
Euclidean residual among the translates of the current Krylov search space.
The definition applies to symmetric systems of any inertia. -/
abbrev poissonMinResIterate (A : Mat) (b x₀ : Vec) (k : ℕ) (x : Vec) : Prop :=
  IsMinResidualIterate (L A) b x₀ k x

/-- The best residual exists, and all minimal-residual iterates have the
same residual vector, even if the correction is nonunique. -/
theorem poissonMinResIterate_existsUnique_residual (A : Mat) (b x₀ : Vec) (k : ℕ) :
    ∃! r, ∃ x, poissonMinResIterate A b x₀ k x ∧ r = b - L A x := by
  obtain ⟨x, hx⟩ := exists_isMinResidualIterate (L A) b x₀ k
  refine ⟨b - L A x, ⟨x, hx, rfl⟩, ?_⟩
  rintro r ⟨y, hy, rfl⟩
  exact hy.residual_unique hx

/-- Injectivity on the search space gives uniqueness of the MINRES iterate. -/
theorem poissonMinResIterate_existsUnique (A : Mat) (b x₀ : Vec) (k : ℕ)
    (hinj : Set.InjOn (L A) (poissonKrylovSubspace A (b - L A x₀) k)) :
    ∃! x, poissonMinResIterate A b x₀ k x :=
  existsUnique_isMinResidual_of_injOn b x₀ _ hinj

/-- **Equation (2.40)** of [elman2014finite]. MINRES on the original system
is equivalent to least squares for the rectangular Lanczos matrix through
the grade. At the grade the last coefficient of the reduced residual is
zero, so the result does not require one extra orthonormal vector. -/
theorem minres_lanczos_leastSquares {A : Mat} (hA : (L A).IsSymmetric) (b x₀ : Vec)
    {k : ℕ} (hk : k ≤ grade (L A) (b - L A x₀)) (y : Fin k → ℝ) :
    poissonMinResIterate A b x₀ k (x₀ + ∑ j, y j • poissonLanczos A (b - L A x₀) j) ↔
      IsMinOn (fun z : Fin k → ℝ =>
        ‖(WithLp.toLp 2 (firstVec ‖b - L A x₀‖ (k + 1) -
          Lanczos.tridiagExt (L A) (b - L A x₀) k *ᵥ z) :
          EuclideanSpace ℝ (Fin (k + 1)))‖) Set.univ y := by
  rw [← lanczos_hessenberg A _ hA]
  simpa only [RCLike.ofReal_real_eq_id, id_eq] using isMinResidualIterate_iff_isMinOn hk y

private theorem abs_eval_bddAbove (p : ℝ[X]) (a b : ℝ) :
    BddAbove ((fun t => |p.eval t|) '' Set.Icc a b) :=
  (isCompact_Icc.image p.continuous.abs).bddAbove

/-- **Equation (2.41)** of [elman2014finite]. The relative residual is
bounded by the interval minimax value. The initial residual is nonzero
for the ratio, and the enclosure may contain zero. -/
theorem minres_poisson_intervalBound {A : Mat} (hA : (L A).IsSymmetric) {a b : ℝ}
    (hspec : ∀ t : ℝ, Module.End.HasEigenvalue (L A) t → t ∈ Set.Icc a b)
    {f x₀ x : Vec} {k : ℕ} (hx : poissonMinResIterate A f x₀ k x) (hr : f - L A x₀ ≠ 0) :
    ‖f - L A x‖ / ‖f - L A x₀‖ ≤
      ⨅ p : poissonIterationPolynomials k, sSup ((fun t => |p.1.eval t|) '' Set.Icc a b) := by
  let : Nonempty (poissonIterationPolynomials k) := ⟨⟨1, by simp⟩⟩
  refine le_ciInf fun p => (div_le_iff₀ (norm_pos_iff.mpr hr)).2 ?_
  calc
    ‖f - L A x‖ ≤ ‖aeval (L A) p.val (f - L A x₀)‖ :=
      hx.norm_residual_le_norm_aeval p.val p.property.1 p.property.2
    _ ≤ _ := hA.norm_aeval_apply_le p.val
      (fun t ht => by
        rw [Real.norm_eq_abs]
        exact le_csSup (abs_eval_bddAbove p.val a b) ⟨t, hspec t ht, rfl⟩) _

/-- The folded Chebyshev polynomial on two equal-length spectral intervals
has degree $2j$, giving a bound at even steps. No definiteness is assumed. -/
theorem minres_twoIntervals_even {A : Mat} (hA : (L A).IsSymmetric)
    {a₁ b₁ a₂ b₂ : ℝ} (h₁ : a₁ < b₁) (hb₁ : b₁ < 0)
    (ha₂ : 0 < a₂) (h₂ : a₂ < b₂) (hlen : b₁ - a₁ = b₂ - a₂)
    (hspec : ∀ t : ℝ, Module.End.HasEigenvalue (L A) t → t ∈ Set.Icc a₁ b₁ ∪ Set.Icc a₂ b₂)
    {f x₀ x : Vec} {j : ℕ} (hx : poissonMinResIterate A f x₀ (2 * j) x) :
    ‖f - L A x‖ ≤ 2 * ((Real.sqrt |a₁ * b₂| - Real.sqrt |b₁ * a₂|) /
        (Real.sqrt |a₁ * b₂| + Real.sqrt |b₁ * a₂|)) ^ j * ‖f - L A x₀‖ :=
  hx.norm_residual_le_of_eigenvalues_mem_union_Icc hA h₁ hb₁ ha₂ h₂ hlen
    (fun t ht => by simpa only [RCLike.re_to_real] using hspec t ht)

/-- The same degree-$2j$ polynomial is admissible at step $2j+1$.
The exponent is $j$ here as well. -/
theorem minres_twoIntervals_odd {A : Mat} (hA : (L A).IsSymmetric)
    {a₁ b₁ a₂ b₂ : ℝ} (h₁ : a₁ < b₁) (hb₁ : b₁ < 0)
    (ha₂ : 0 < a₂) (h₂ : a₂ < b₂) (hlen : b₁ - a₁ = b₂ - a₂)
    (hspec : ∀ t : ℝ, Module.End.HasEigenvalue (L A) t → t ∈ Set.Icc a₁ b₁ ∪ Set.Icc a₂ b₂)
    {f x₀ x : Vec} {j : ℕ} (hx : poissonMinResIterate A f x₀ (2 * j + 1) x) :
    ‖f - L A x‖ ≤ 2 * ((Real.sqrt |a₁ * b₂| - Real.sqrt |b₁ * a₂|) /
        (Real.sqrt |a₁ * b₂| + Real.sqrt |b₁ * a₂|)) ^ j * ‖f - L A x₀‖ := by
  obtain ⟨y, hy⟩ := exists_isMinResidualIterate (L A) f x₀ (2 * j)
  have hy' : poissonMinResIterate A f x₀ (2 * j) y := hy
  exact (IsMinResidual.norm_residual_le hy' hx (subspace_mono _ _ (Nat.le_succ _))).trans
    (minres_twoIntervals_even (A := A) (f := f) (x₀ := x₀) (x := y) (j := j)
      hA h₁ hb₁ ha₂ h₂ hlen hspec hy')

end Optimality

section Givens

variable (A : Matrix (Fin n) (Fin n) ℝ) (b x₀ : EuclideanSpace ℝ (Fin n))

local notation "H" => Arnoldi.coeff (L A) (b - L A x₀)
local notation "r₀" => b - L A x₀

/-- Column $j$ of the upper triangular Givens factor, evaluated after its own
rotation. Later rotations leave that column fixed. -/
noncomputable def minresRotatedEntry (A : Mat) (b x₀ : Vec) (i j : ℕ) : ℝ :=
    rotated (Arnoldi.coeff (L A) (b - L A x₀)) (j + 1) i j

/-- The search directions of the banded Givens realization of Algorithm 2.4.
Solving the column identity $V=WR$ only uses the two previous directions.
The zero pivot convention is guarded by the iteration driver. -/
noncomputable def minresGivensDirection (A : Mat) (b x₀ : Vec) : ℕ → Vec
  | 0 => (givensRho (Arnoldi.coeff (L A) (b - L A x₀)) 0)⁻¹ • poissonLanczos A (b - L A x₀) 0
  | 1 => (givensRho (Arnoldi.coeff (L A) (b - L A x₀)) 1)⁻¹ •
      (poissonLanczos A (b - L A x₀) 1 -
      minresRotatedEntry A b x₀ 0 1 • minresGivensDirection A b x₀ 0)
  | j + 2 => (givensRho (Arnoldi.coeff (L A) (b - L A x₀)) (j + 2))⁻¹ •
      (poissonLanczos A (b - L A x₀) (j + 2) -
        minresRotatedEntry A b x₀ j (j + 2) • minresGivensDirection A b x₀ j -
        minresRotatedEntry A b x₀ (j + 1) (j + 2) • minresGivensDirection A b x₀ (j + 1))

/-- State of the Givens realization of MINRES. The residual estimate is
signed. A zero QR pivot freezes the previous state and records breakdown. -/
structure MinresGivensState (n : ℕ) where
  x : EuclideanSpace ℝ (Fin n)
  eta : ℝ
  qrBreakdown : Bool

/-- **Algorithm 2.4** of [elman2014finite], in banded Givens coordinates.
The diagonal and two superdiagonals are read from the rotated Lanczos
coefficients. Each accepted column adds $c_j\eta_j w_j$ to the iterate and
updates $\eta_{j+1}=-s_j\eta_j$. A zero residual stops the iteration.
A zero QR pivot preserves the last valid iterate and residual estimate. -/
noncomputable def algorithm_2_4 (A : Mat) (b x₀ : Vec) : ℕ → MinresGivensState n
  | 0 => ⟨x₀, ‖b - L A x₀‖, false⟩
  | j + 1 =>
      let s := algorithm_2_4 A b x₀ j
      if s.qrBreakdown = true ∨ s.eta = 0 then s
      else if givensRho (Arnoldi.coeff (L A) (b - L A x₀)) j = 0 then { s with qrBreakdown := true }
      else ⟨s.x + (givensC (Arnoldi.coeff (L A) (b - L A x₀)) j * s.eta) •
        minresGivensDirection A b x₀ j,
        -givensS (Arnoldi.coeff (L A) (b - L A x₀)) j * s.eta, false⟩

/-- A zero initial residual leaves the starting vector fixed with zero
residual estimate at every requested step. -/
theorem algorithm_2_4_of_initialResidual_zero (h : r₀ = 0) (j : ℕ) :
    algorithm_2_4 A b x₀ j = ⟨x₀, 0, false⟩ := by
  induction j with
  | zero => simp [algorithm_2_4, h]
  | succ j ih => simp [algorithm_2_4, ih]

private theorem minres_rotatedEntry_eq (k i j : ℕ) (hj : j < k) :
    minresRotatedEntry A b x₀ i j = rotated H k i j := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with h | h
    · subst k
      rfl
    · rw [rotated_succ_eq_of_lt H (Arnoldi.isUpperHessenberg_coeff (L A) r₀) k j h]
      exact ih h

private theorem minresDirection_column (hA : (L A).IsSymmetric) (j : ℕ)
    (hp : givensRho H j ≠ 0) :
    ∑ i ∈ Finset.range (j + 1), minresRotatedEntry A b x₀ i j •
      minresGivensDirection A b x₀ i = poissonLanczos A r₀ j := by
  have hd (j : ℕ) : minresRotatedEntry A b x₀ j j = givensRho H j :=
    rotated_succ_self H j
  match j with
  | 0 => simp [hd, minresGivensDirection, smul_smul, hp]
  | 1 =>
    have hdir : minresGivensDirection A b x₀ 1 = (givensRho H 1)⁻¹ •
        (poissonLanczos A r₀ 1 - minresRotatedEntry A b x₀ 0 1 •
        minresGivensDirection A b x₀ 0) := by
      simp only [minresGivensDirection]
    rw [Finset.sum_range_succ, Finset.sum_range_one, hd, hdir,
      smul_smul, mul_inv_cancel₀ hp, one_smul]
    abel
  | j + 2 =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, hd,
      minresGivensDirection, smul_smul, mul_inv_cancel₀ hp, one_smul]
    have hzero : ∑ i ∈ Finset.range j, minresRotatedEntry A b x₀ i (j + 2) •
        minresGivensDirection A b x₀ i = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [Finset.mem_range] at hi
      rw [minresRotatedEntry,
        rotated_eq_zero_of_add_two_lt H
          (fun l q h => Arnoldi.coeff_eq_zero_of_isSymmetric hA r₀ h) _ _ _ (by omega),
        zero_smul]
    rw [hzero]
    abel

private theorem minresDirection_column_fin (hA : (L A).IsSymmetric) {k : ℕ}
    (hρ : ∀ j < k, givensRho H j ≠ 0) (j : Fin k) :
    (∑ i : Fin k, rotated H k i j • minresGivensDirection A b x₀ i) =
      poissonLanczos A r₀ j := by
  simp_rw [← minres_rotatedEntry_eq A b x₀ k _ j j.isLt]
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ =>
    minresRotatedEntry A b x₀ i j • minresGivensDirection A b x₀ i)]
  refine Eq.trans (Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt j.isLt)) ?_).symm
    (minresDirection_column A b x₀ hA j (hρ _ j.isLt))
  intro i hi hin
  have hi' : (j : ℕ) < i := by simpa [Finset.mem_range] using hin
  rw [minresRotatedEntry,
    rotated_eq_zero_of_lt H (Arnoldi.isUpperHessenberg_coeff (L A) r₀)
      (j + 1) i j (by omega) hi', zero_smul]

private theorem minresDirections_reconstruct (hA : (L A).IsSymmetric) {k : ℕ}
    (hρ : ∀ j < k, givensRho H j ≠ 0) (y : Fin k → ℝ) :
    (∑ j : Fin k, y j • poissonLanczos A r₀ j) =
      ∑ i : Fin k, (hessenbergSqOf (rotated H k) k *ᵥ y) i • minresGivensDirection A b x₀ i := by
  simp_rw [← minresDirection_column_fin A b x₀ hA hρ, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mulVec, dotProduct, Finset.sum_smul]
  exact Finset.sum_congr rfl fun j _ => by rw [mul_comm]; rfl

private theorem algorithm_2_4_eq_sum {k : ℕ} (hk : k ≤ grade (L A) r₀)
    (hρ : ∀ j < k, givensRho H j ≠ 0) :
    algorithm_2_4 A b x₀ k =
      ⟨x₀ + ∑ j ∈ Finset.range k, gvec H ‖r₀‖ j • minresGivensDirection A b x₀ j,
        gamma H ‖r₀‖ k, false⟩ := by
  induction k with
  | zero => simp [algorithm_2_4, gamma]
  | succ k ih =>
    have hη : gamma H ‖r₀‖ k ≠ 0 :=
      gamma_arnoldi_ne_zero (A := L A) (b := b) (x₀ := x₀) (by omega)
    rw [algorithm_2_4, ih (by omega) (fun j hj => hρ j (by omega))]
    simp [hη, hρ k (Nat.lt_succ_self _), Finset.sum_range_succ, gamma_succ, gvec, add_assoc]

/-- Each new column of the extended Lanczos matrix is triangularized by
one additional left Givens rotation. With nonzero pivots the accumulated
rotation is unitary and the last row of the product vanishes. -/
theorem minres_lanczos_qr (hA : (L A).IsSymmetric) {k : ℕ}
    (hρ : ∀ j < k, givensRho H j ≠ 0) :
    givensQ H k ∈ Matrix.unitaryGroup (Fin (k + 1)) ℝ ∧
      (givensQ H k * Lanczos.tridiagExt (L A) r₀ k =
        hessenbergOf (rotated H k) k) ∧
      ∀ j : Fin k, (givensQ H k * Lanczos.tridiagExt (L A) r₀ k) (Fin.last k) j = 0 := by
  have hh := Arnoldi.isUpperHessenberg_coeff (L A) r₀
  have hQ : givensQ H k * Lanczos.tridiagExt (L A) r₀ k =
      hessenbergOf (rotated H k) k := by
    rw [← lanczos_hessenberg A _ hA, Arnoldi.hessenberg_eq]
    exact givensQ_mul_hessenbergOf H k
  refine ⟨givensQ_mem_unitaryGroup H k hρ, hQ, fun j => ?_⟩
  rw [hQ]
  exact rotated_last_row H hh k j j.isLt

private theorem minres_rotated_far (hA : (L A).IsSymmetric) (i : ℕ) :
    rotated H i i (i + 2) = 0 := by
  cases i with
  | zero => exact Arnoldi.coeff_eq_zero_of_isSymmetric hA r₀ (by decide)
  | succ i =>
    rw [rotated_succ_apply, ite_eq_right (by omega), ite_eq_left rfl,
      rotated_eq_zero_of_add_two_lt H
        (fun l q h => Arnoldi.coeff_eq_zero_of_isSymmetric hA r₀ h) _ _ _ (by omega),
      rotated_eq_of_le H i (i + 1) _ le_rfl,
      Arnoldi.coeff_eq_zero_of_isSymmetric hA r₀ (by omega), mul_zero, mul_zero, add_zero]

/-- At column $j+2$ the two old rotations give the two upper bands and the
unrotated diagonal of Algorithm 2.4. The first two columns use the
corresponding truncated bands. -/
theorem minres_rotated_bands (hA : (L A).IsSymmetric) (j : ℕ) :
    let d := Lanczos.alpha (L A) r₀ (j + 2)
    let g := Lanczos.beta (L A) r₀ (j + 1)
    minresRotatedEntry A b x₀ j (j + 2) = givensS H j * g ∧
      minresRotatedEntry A b x₀ (j + 1) (j + 2) =
        givensS H (j + 1) * d + givensC H j * givensC H (j + 1) * g ∧
      rotated H (j + 2) (j + 2) (j + 2) =
        givensC H (j + 1) * d - givensC H j * givensS H (j + 1) * g := by
  dsimp only
  have hs : H (j + 1) (j + 2) = Lanczos.beta (L A) r₀ (j + 1) := by
    rw [Arnoldi.coeff_conj_of_isSymmetric hA r₀ (j + 1) (j + 2)]
    exact congrArg (starRingEnd ℝ) (Lanczos.coe_beta (L A) r₀ (j + 1)).symm
  have hd : H (j + 2) (j + 2) = Lanczos.alpha (L A) r₀ (j + 2) :=
    (Lanczos.coe_alpha r₀ hA (j + 2)).symm
  have h₁ : rotated H (j + 1) j (j + 2) =
      givensS H j * Lanczos.beta (L A) r₀ (j + 1) := by
    rw [rotated_succ_apply, ite_eq_left rfl, minres_rotated_far A b x₀ hA,
      rotated_eq_of_le H j (j + 1) _ le_rfl, hs]
    simp
  have h₂ : rotated H (j + 1) (j + 1) (j + 2) =
      givensC H j * Lanczos.beta (L A) r₀ (j + 1) := by
    rw [rotated_succ_apply, ite_eq_right (by omega), ite_eq_left rfl,
      minres_rotated_far A b x₀ hA, rotated_eq_of_le H j (j + 1) _ le_rfl, hs]
    simp
  have h₃ : rotated H (j + 1) (j + 2) (j + 2) = Lanczos.alpha (L A) r₀ (j + 2) := by
    rw [rotated_eq_of_le H (j + 1) (j + 2) _ le_rfl, hd]
  refine ⟨?_, ?_, ?_⟩
  · rw [minresRotatedEntry, rotated_succ_apply, ite_eq_right (by omega),
      ite_eq_right (by omega), rotated_succ_apply, ite_eq_right (by omega),
      ite_eq_right (by omega), h₁]
  · rw [minresRotatedEntry, rotated_succ_apply, ite_eq_right (by omega),
      ite_eq_right (by omega), rotated_succ_apply, ite_eq_left rfl, h₂, h₃]
    simp only [RCLike.conj_to_real]
    ring
  · rw [rotated_succ_apply, ite_eq_right (by omega), ite_eq_left rfl, h₂, h₃]
    ring

/-- The first two columns of Algorithm 2.4 use the truncated Givens bands. -/
theorem minres_rotated_bands_initial (hA : (L A).IsSymmetric) :
    rotated H 0 0 0 = Lanczos.alpha (L A) r₀ 0 ∧
      minresRotatedEntry A b x₀ 0 1 = givensS H 0 * Lanczos.alpha (L A) r₀ 1 +
        givensC H 0 * Lanczos.beta (L A) r₀ 0 ∧
      rotated H 1 1 1 = givensC H 0 * Lanczos.alpha (L A) r₀ 1 -
        givensS H 0 * Lanczos.beta (L A) r₀ 0 := by
  have hs : H 0 1 = Lanczos.beta (L A) r₀ 0 := by
    rw [Arnoldi.coeff_conj_of_isSymmetric hA r₀ 0 1]
    exact congrArg (starRingEnd ℝ) (Lanczos.coe_beta (L A) r₀ 0).symm
  have hd : H 1 1 = Lanczos.alpha (L A) r₀ 1 := (Lanczos.coe_alpha r₀ hA 1).symm
  refine ⟨(Lanczos.coe_alpha r₀ hA 0).symm, ?_, ?_⟩
  · rw [minresRotatedEntry, rotated_succ_apply, ite_eq_right (by decide), ite_eq_right (by decide),
      rotated_succ_apply, ite_eq_left rfl]
    change _ * H 0 1 + _ * H 1 1 = _
    rw [hs, hd]
    exact add_comm _ _
  · rw [rotated_succ_apply, ite_eq_right (by decide), ite_eq_left rfl]
    change -givensS H 0 * H 0 1 + givensC H 0 * H 1 1 = _
    rw [hs, hd]
    ring

/-- The positive Lanczos off-diagonal is the incoming subdiagonal for the
current Givens rotation, yielding the Euclidean QR pivot of Algorithm 2.4. -/
theorem minres_rotated_pivot (j : ℕ) :
    givensRho H j = Real.sqrt ((rotated H j j j) ^ 2 + (Lanczos.beta (L A) r₀ j) ^ 2) := by
  rw [givensRho, rotated_eq_of_le H j (j + 1) j le_rfl]
  have hb : H (j + 1) j = Lanczos.beta (L A) r₀ j :=
    (Lanczos.coe_beta (L A) r₀ j).symm
  rw [hb, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]

/-- The banded realization delivers a minimal-residual iterate through every
nonzero QR pivot, and the absolute value of its signed residual estimate is
the Euclidean residual norm. Before the grade, all these pivots are
automatically nonzero. At the grade, the last QR pivot can vanish for
incompatible data. -/
theorem algorithm_2_4_correct (hA : (L A).IsSymmetric) {k : ℕ}
    (hk : k ≤ grade (L A) r₀) (hρ : ∀ j < k, givensRho H j ≠ 0) :
    poissonMinResIterate A b x₀ k (algorithm_2_4 A b x₀ k).x ∧
      ‖b - L A (algorithm_2_4 A b x₀ k).x‖ = |(algorithm_2_4 A b x₀ k).eta| := by
  obtain ⟨x, hx⟩ := exists_isMinResidualIterate (L A) b x₀ k
  obtain ⟨y, hy, hxy⟩ := hx.exists_mulVec_rotated_eq hk
  rw [minresDirections_reconstruct A b x₀ hA hρ, hy] at hxy
  have hxsum := hxy.trans (congrArg (x₀ + ·) (Fin.sum_univ_eq_sum_range
    (fun i : ℕ => gvec H ‖r₀‖ i • minresGivensDirection A b x₀ i) k))
  have hγ := hx.norm_residual_eq_norm_gamma_of_givensRho_ne_zero hk hρ
  rw [algorithm_2_4_eq_sum A b x₀ hk hρ, ← hxsum]
  exact ⟨hx, hγ⟩

/-- Every step strictly before Lanczos termination realizes the MINRES
optimum and its residual norm without a separate pivot hypothesis. -/
theorem algorithm_2_4_correct_of_lt_grade (hA : (L A).IsSymmetric) {k : ℕ}
    (hk : k < grade (L A) r₀) :
    poissonMinResIterate A b x₀ k (algorithm_2_4 A b x₀ k).x ∧
      ‖b - L A (algorithm_2_4 A b x₀ k).x‖ = |(algorithm_2_4 A b x₀ k).eta| :=
  algorithm_2_4_correct A b x₀ hA hk.le
    (fun j hj => givensRho_arnoldi_ne_zero (by omega))

/-- With a live pivot, a zero cosine makes the iterate stationary.
The same cosine vanishes exactly when the square Lanczos matrix is singular. -/
theorem minres_shortRecurrence_correct_stagnation (hA : (L A).IsSymmetric) {j : ℕ}
    (hj : j + 1 ≤ grade (L A) r₀) (hρ : ∀ k < j + 1, givensRho H k ≠ 0)
    (hc : givensC H j = 0) :
    (algorithm_2_4 A b x₀ (j + 1)).x = (algorithm_2_4 A b x₀ j).x ∧
      ¬IsUnit (Lanczos.tridiag (L A) r₀ (j + 1)) := by
  constructor
  · rw [algorithm_2_4_eq_sum A b x₀ hj hρ,
      algorithm_2_4_eq_sum A b x₀ (by omega) (fun k hk => hρ k (by omega))]
    simp [Finset.sum_range_succ, gvec, hc]
  · rw [← lanczos_hessenbergSq A _ hA]
    exact fun h => (isUnit_hessenbergSq_iff_givensC_ne_zero hj).mp h hc


/-- The Givens cosine is nonzero when the square Galerkin equations admit an
iterate strictly before the Lanczos grade. -/
theorem minres_givensC_ne_zero_of_galerkin_lt_grade (hA : (L A).IsSymmetric)
    {j : ℕ} (hj : j + 1 < grade (L A) r₀) {xF : Vec}
    (hF : IsGalerkinIterate (L A) b x₀ (j + 1) xF) : givensC H j ≠ 0 := by
  intro hz
  have h := hF.norm_residual_eq_div_norm_givensC hj.le
    (algorithm_2_4_correct_of_lt_grade A b x₀ hA hj).1
  rw [hz, norm_zero, div_zero, norm_eq_zero] at h
  exact hj.not_ge (grade_le_of_apply_eq hF.mem (sub_eq_zero.mp h).symm)

/-- The Galerkin iterate is recovered from MINRES by Fischer's correction.
Here the residual estimate is the updated one, just before the convergence
test. Injectivity on the current Krylov subspace gives uniqueness. The strict
grade hypothesis keeps both residuals live. -/
theorem minres_galerkin_recovery_of_local_injectivity (hA : (L A).IsSymmetric)
    {j : ℕ} (hj : j + 1 < grade (L A) r₀)
    (hinj : Set.InjOn (L A) (subspace (L A) r₀ (j + 1) : Set Vec)) {xF : Vec}
    (hF : IsGalerkinIterate (L A) b x₀ (j + 1) xF) :
    xF = (algorithm_2_4 A b x₀ (j + 1)).x -
      (givensS H j * (algorithm_2_4 A b x₀ (j + 1)).eta / givensC H j) •
        minresGivensDirection A b x₀ j := by
  let u := (algorithm_2_4 A b x₀ j).x
  let v := (algorithm_2_4 A b x₀ (j + 1)).x
  let e := (algorithm_2_4 A b x₀ j).eta
  let c := givensC H j
  let s := givensS H j
  let w := minresGivensDirection A b x₀ j
  have hc : c ≠ 0 := minres_givensC_ne_zero_of_galerkin_lt_grade A b x₀ hA hj hF
  have hF0 : b - L A xF ≠ 0 :=
    fun h => hj.not_ge (grade_le_of_apply_eq hF.mem (sub_eq_zero.mp h).symm)
  have hu := (algorithm_2_4_correct_of_lt_grade A b x₀ hA (by omega : j < grade (L A) r₀)).1
  have hv := (algorithm_2_4_correct_of_lt_grade A b x₀ hA hj).1
  have hn := hF.norm_residual_eq_div_norm_givensC hj.le hv
  have hratio : ‖b - L A v‖ ^ 2 / ‖b - L A xF‖ ^ 2 = c ^ 2 := by
    change ‖b - L A xF‖ = ‖b - L A v‖ / ‖c‖ at hn
    rw [eq_div_iff (norm_ne_zero_iff.mpr hc)] at hn
    rw [← hn, mul_pow, Real.norm_eq_abs, sq_abs,
      mul_div_cancel_left₀ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr hF0))]
  have hcombo : v = (1 - c ^ 2) • u + c ^ 2 • xF := by
    have he := minRes_eq_combination_of_injOn hu hv hF hinj hF0
    change v = (1 - ‖b - L A v‖ ^ 2 / ‖b - L A xF‖ ^ 2) • u +
      (‖b - L A v‖ ^ 2 / ‖b - L A xF‖ ^ 2) • xF at he
    rwa [hratio] at he
  have hp : ∀ i < j + 1, givensRho H i ≠ 0 := fun i hi =>
    givensRho_arnoldi_ne_zero (by omega)
  have he : gamma H ‖r₀‖ j ≠ 0 := gamma_arnoldi_ne_zero (by omega)
  have hstep : v = u + (c * e) • w ∧ (algorithm_2_4 A b x₀ (j + 1)).eta = -s * e := by
    dsimp [v, u, c, e, w, s]
    rw [algorithm_2_4, algorithm_2_4_eq_sum A b x₀ (by omega) (fun i hi => hp i (by omega))]
    simp [he, hp j (by omega)]
  have hd : c ^ 2 • (xF - u) = (c * e) • w := by
    calc
      _ = v - u := by rw [hcombo]; module
      _ = _ := by rw [hstep.1]; abel
  have hz := congrArg ((c ^ 2)⁻¹ • ·) hd
  rw [smul_smul, smul_smul, inv_mul_cancel₀ (pow_ne_zero 2 hc), one_smul] at hz
  have hrot : c ^ 2 + s ^ 2 = 1 := by
    have h := norm_givensC_sq_add_norm_givensS_sq H j (hp j (by omega))
    simpa only [Real.norm_eq_abs, sq_abs] using h
  have hscalar : (c ^ 2)⁻¹ * (c * e) = c * e - s * (-s * e) / c := by
    calc
      (c ^ 2)⁻¹ * (c * e) = e / c := by field_simp
      _ = c * e - s * (-s * e) / c := by
        field_simp
        linear_combination -e * hrot
  change xF = v - (s * (algorithm_2_4 A b x₀ (j + 1)).eta / c) • w
  rw [hstep.1, hstep.2]
  calc
    xF = u + (xF - u) := by abel
    _ = _ := by rw [hz, hscalar]; module

/-- The Galerkin iterate is recovered from MINRES by Fischer's correction.
Here the residual estimate is the updated one, just before the convergence
test. Injectivity gives a unique minimal-residual iterate, and the strict
grade hypothesis keeps both residuals live. -/
theorem minres_galerkin_recovery (hA : (L A).IsSymmetric) (hinj : Function.Injective (L A))
    {j : ℕ} (hj : j + 1 < grade (L A) r₀) {xF : Vec}
    (hF : IsGalerkinIterate (L A) b x₀ (j + 1) xF) :
    xF = (algorithm_2_4 A b x₀ (j + 1)).x -
      (givensS H j * (algorithm_2_4 A b x₀ (j + 1)).eta / givensC H j) •
        minresGivensDirection A b x₀ j :=
  minres_galerkin_recovery_of_local_injectivity A b x₀ hA hj hinj.injOn hF

/-- Strictly before the Lanczos grade, the Fischer recovery formula needs
only the existence of the Galerkin iterate. Local injectivity follows from
the grade bound, and the Givens cosine is nonzero. -/
theorem minres_galerkin_recovery_of_lt_grade (hA : (L A).IsSymmetric)
    {j : ℕ} (hj : j + 1 < grade (L A) r₀) {xF : Vec}
    (hF : IsGalerkinIterate (L A) b x₀ (j + 1) xF) :
    givensC H j ≠ 0 ∧
      xF = (algorithm_2_4 A b x₀ (j + 1)).x -
        (givensS H j * (algorithm_2_4 A b x₀ (j + 1)).eta / givensC H j) •
          minresGivensDirection A b x₀ j :=
  ⟨minres_givensC_ne_zero_of_galerkin_lt_grade A b x₀ hA hj hF,
    minres_galerkin_recovery_of_local_injectivity A b x₀ hA hj
      (Krylov.injOn_subspace_of_lt_grade hj) hF⟩

private theorem minres_noGalerkin_of_zero_pivot {j : ℕ}
    (hj : j + 1 ≤ grade (L A) r₀) (hp : givensRho H j = 0) :
    ¬∃ x, IsGalerkinIterate (L A) b x₀ (j + 1) x := by
  rintro ⟨x, hx⟩
  obtain ⟨y, hy, _⟩ := (isGalerkinIterate_iff_exists_mulVec_eq hj x).mp hx
  have h := rotated_self_mul_eq_gamma H (Arnoldi.isUpperHessenberg_coeff (L A) r₀) ‖r₀‖ hy
  rw [(rotated_eq_zero_of_givensRho_eq_zero H hp).1, zero_mul] at h
  exact gamma_arnoldi_ne_zero (A := L A) (b := b) (x₀ := x₀) (by omega) h.symm

/-- On a zero terminal QR pivot the driver retains the previous iterate.
Its residual is still minimal in the terminal Krylov space, and the retained
estimate is strictly nonzero. -/
theorem algorithm_2_4_terminal_breakdown (hA : (L A).IsSymmetric) {j : ℕ}
    (hj : j + 1 ≤ grade (L A) r₀) (hp : givensRho H j = 0) :
    algorithm_2_4 A b x₀ (j + 1) = { algorithm_2_4 A b x₀ j with qrBreakdown := true } ∧
      poissonMinResIterate A b x₀ (j + 1) (algorithm_2_4 A b x₀ (j + 1)).x ∧
      ‖b - L A (algorithm_2_4 A b x₀ (j + 1)).x‖ = |(algorithm_2_4 A b x₀ (j + 1)).eta| ∧
      (algorithm_2_4 A b x₀ (j + 1)).eta ≠ 0 := by
  have hj' : j < grade (L A) r₀ := by omega
  have hη : gamma H ‖r₀‖ j ≠ 0 :=
    gamma_arnoldi_ne_zero (A := L A) (b := b) (x₀ := x₀) hj'
  have hstate : algorithm_2_4 A b x₀ (j + 1) =
      { algorithm_2_4 A b x₀ j with qrBreakdown := true } := by
    rw [algorithm_2_4, algorithm_2_4_eq_sum A b x₀ hj'.le
      (fun i hi => givensRho_arnoldi_ne_zero (by omega))]
    simp [hη, hp]
  obtain ⟨hprev, hnorm⟩ := algorithm_2_4_correct_of_lt_grade A b x₀ hA hj'
  obtain ⟨y, hy⟩ := exists_isMinResidualIterate (L A) b x₀ (j + 1)
  have hno := minres_noGalerkin_of_zero_pivot A b x₀ hj hp
  have hy0 : b - L A y ≠ 0 := by
    intro h
    apply hno
    exact ⟨y, hy.mem, by rw [h]; exact Submodule.zero_mem _⟩
  have hnormeq := (norm_residual_minRes_eq_iff_not_exists_galerkin hprev hy hy0 hj).2 hno
  refine ⟨hstate, ?_, ?_, ?_⟩
  · rw [hstate]
    exact ⟨subspace_mono (L A) r₀ (Nat.le_succ j) hprev.mem,
      fun z hz => hnormeq.symm.le.trans (hy.min z hz)⟩
  · rw [hstate]
    exact hnorm
  · rw [hstate, algorithm_2_4_eq_sum A b x₀ hj'.le
      (fun i hi => givensRho_arnoldi_ne_zero (by omega))]
    exact hη

private theorem algorithm_2_4_stop {k : ℕ}
    (hs : (algorithm_2_4 A b x₀ k).qrBreakdown = true ∨ (algorithm_2_4 A b x₀ k).eta = 0)
    (d : ℕ) : algorithm_2_4 A b x₀ (k + d) = algorithm_2_4 A b x₀ k := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [Nat.add_succ, algorithm_2_4, ih, ite_eq_left hs]

/-- At the Lanczos grade the process has either solved the system or
returned a terminal least-squares residual after a zero QR pivot.
Both states stay fixed thereafter. -/
theorem algorithm_2_4_at_grade (hA : (L A).IsSymmetric) :
    let d := grade (L A) r₀
    let s := algorithm_2_4 A b x₀ d
    poissonMinResIterate A b x₀ d s.x ∧ ‖b - L A s.x‖ = |s.eta| ∧
      (s.qrBreakdown = true ∨ s.eta = 0) := by
  dsimp only
  generalize hd : grade (L A) r₀ = d
  cases d with
  | zero =>
    have hr := (grade_eq_zero_iff (L A) r₀).1 hd
    have hr₀ : r₀ = 0 := hr.resolve_right (not_not_intro inferInstance)
    rw [algorithm_2_4_of_initialResidual_zero A b x₀ hr₀ 0]
    refine ⟨⟨by simp, fun z _ => ?_⟩, ?_, Or.inr rfl⟩
    · rw [hr₀, norm_zero]
      exact norm_nonneg _
    · simp [hr₀]
  | succ j =>
    by_cases hρ : givensRho H j = 0
    · obtain ⟨hs, hm, hn, _⟩ := algorithm_2_4_terminal_breakdown A b x₀ hA (by omega) hρ
      refine ⟨hm, hn, Or.inl ?_⟩
      rw [hs]
    · have hp : ∀ i < j + 1, givensRho H i ≠ 0 := fun i hi => by
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with h | h
        · simpa only [h] using hρ
        · exact givensRho_arnoldi_ne_zero (by omega)
      obtain ⟨hm, hn⟩ := algorithm_2_4_correct A b x₀ hA (by omega) hp
      refine ⟨hm, hn, Or.inr ?_⟩
      rw [algorithm_2_4_eq_sum A b x₀ (by omega) hp]
      change gamma H ‖r₀‖ (j + 1) = 0
      have hw : ‖Arnoldi.w (L A) r₀ j‖ = 0 :=
        (Lanczos.beta_eq_zero_iff r₀ j).2 (by omega)
      rw [gamma_succ, givensS_arnoldi_eq, hw, zero_div, RCLike.ofReal_zero, neg_zero, zero_mul]

/-- The exact-arithmetic driver returns a minimal residual at every requested
step, including the frozen state after the grade. -/
theorem algorithm_2_4_isMinResidual (hA : (L A).IsSymmetric) (k : ℕ) :
    poissonMinResIterate A b x₀ k (algorithm_2_4 A b x₀ k).x ∧
      ‖b - L A (algorithm_2_4 A b x₀ k).x‖ = |(algorithm_2_4 A b x₀ k).eta| := by
  rcases lt_or_ge k (grade (L A) r₀) with hk | hk
  · exact algorithm_2_4_correct_of_lt_grade A b x₀ hA hk
  · obtain ⟨hm, hn, hs⟩ := algorithm_2_4_at_grade A b x₀ hA
    have he := algorithm_2_4_stop A b x₀ hs (k - grade (L A) r₀)
    rw [Nat.add_sub_of_le hk] at he
    rw [he]
    exact ⟨by
      change IsMinResidual (L A) b x₀ (subspace (L A) r₀ k) _
      rwa [subspace_eq_of_grade_le (L A) r₀ hk], hn⟩

/-- For compatible symmetric data, MINRES gives an exact solution by
the Lanczos grade, including for singular matrices. -/
theorem algorithm_2_4_solves_of_compatible (hA : (L A).IsSymmetric)
    (hb : b ∈ LinearMap.range (L A)) {k : ℕ} (hk : grade (L A) r₀ ≤ k) :
    L A (algorithm_2_4 A b x₀ k).x = b := by
  have hr : r₀ ∈ LinearMap.range (L A) := (LinearMap.range (L A)).sub_mem hb ⟨x₀, rfl⟩
  have horth := subspace_le_orthogonal_ker hA hr (grade (L A) r₀)
  apply (algorithm_2_4_isMinResidual A b x₀ hA k).1.apply_eq_of_grade_le hk
  intro y hy z hz he
  have hmem := (LinearMap.ker (L A))ᗮ |>.sub_mem (horth hy) (horth hz)
  have hzero : y - z ∈ LinearMap.ker (L A) := by
    rw [LinearMap.mem_ker, map_sub, he, sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp ((Submodule.mem_orthogonal _ _).mp hmem _ hzero))

end Givens

/-- The undivided form of (2.41) also covers an exact initial iterate. -/
theorem minres_poisson_intervalBound_undivided {A : Mat} (hA : (L A).IsSymmetric) {a b : ℝ}
    (hspec : ∀ t : ℝ, Module.End.HasEigenvalue (L A) t → t ∈ Set.Icc a b)
    {f x₀ x : Vec} {k : ℕ} (hx : poissonMinResIterate A f x₀ k x) :
    ‖f - L A x‖ ≤ ‖f - L A x₀‖ *
      (⨅ p : poissonIterationPolynomials k, sSup ((fun t => |p.1.eval t|) '' Set.Icc a b)) := by
  by_cases hz : f - L A x₀ = 0
  · have hm := hx.min x₀ (by simp)
    rw [hz, norm_zero, zero_mul]
    simpa only [hz, norm_zero] using hm
  · have hm := (div_le_iff₀ (norm_pos_iff.mpr hz)).mp
      (minres_poisson_intervalBound hA hspec hx hz)
    simpa only [mul_comm] using hm

/-- A zero cosine is equivalent to singularity of the square Lanczos compression. -/
theorem minres_givensC_eq_zero_iff_lanczos_singular (A : Mat) (b x₀ : Vec) (hA :
    (L A).IsSymmetric) {j : ℕ}
    (hj : j + 1 ≤ grade (L A) (b - L A x₀)) :
    givensC (Arnoldi.coeff (L A) (b - L A x₀)) j = 0 ↔
      ¬IsUnit (Lanczos.tridiag (L A) (b - L A x₀) (j + 1)) := by
  have h := isUnit_hessenbergSq_iff_givensC_ne_zero (A := L A) (b := b) (x₀ := x₀) hj
  rw [Lanczos.hessenbergSq_eq_map_tridiag _ hA] at h
  have hm : (Lanczos.tridiag (L A) (b - L A x₀) (j + 1)).map (algebraMap ℝ ℝ) =
      Lanczos.tridiag (L A) (b - L A x₀) (j + 1) := by ext; simp
  rw [hm] at h
  simpa only [ne_eq, not_not] using not_congr h.symm

/-- **Section 2.4** of [elman2014finite]. Given nonzero raw CG denominators
at the previous steps, the next denominator vanishes exactly when the next
square Lanczos projection is singular. The previous residual is live so long
as the projected step is at most the grade. -/
theorem minres_firstCG_breakdown (A : Mat) (b x₀ : Vec) (hA : (L A).IsSymmetric)
    {j : ℕ} (hj : j + 1 ≤ grade (L A) (b - L A x₀))
    (hprior : ∀ i < j,
      ⟪L A (algorithm_2_1 A b x₀ i).p, (algorithm_2_1 A b x₀ i).p⟫ ≠ 0) :
    ⟪L A (algorithm_2_1 A b x₀ j).p, (algorithm_2_1 A b x₀ j).p⟫ = 0 ↔
      ¬ IsUnit (Lanczos.tridiag (L A) (b - L A x₀) (j + 1)) := by
  have hr : (algorithm_2_1 A b x₀ j).r ≠ 0 := by
    intro hr
    rw [algorithm_2_1_residual, sub_eq_zero] at hr
    have hgrade := grade_le_of_apply_eq (CG.iterate_sub_mem (A := L A) b x₀ j) hr.symm
    omega
  rw [← lanczos_hessenbergSq A (b - L A x₀) hA,
    ← existsUnique_isGalerkinIterate_iff_isUnit (A := L A) (b := b) (x₀ := x₀) hj]
  constructor
  · intro hz hex
    exact CG.not_exists_isGalerkinIterate_of_zero_denominator b x₀ hA hprior hr hz hex.exists
  · intro hno
    by_contra h
    apply hno
    apply CG.existsUnique_isGalerkinIterate_of_nonzero_prefix b x₀ hA
    intro i hi
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with hEq | hLt
    · subst i
      exact h
    · exact hprior i hLt

/-- A raw CG breakdown with a live residual gives a stationary MINRES
step, including the zero-pivot terminal case. -/
theorem minres_stagnates_of_firstCG_breakdown (A : Mat) (b x₀ : Vec)
    (hA : (L A).IsSymmetric) {j : ℕ} (hj : j + 1 ≤ grade (L A) (b - L A x₀))
    (hprior : ∀ i < j,
      ⟪L A (algorithm_2_1 A b x₀ i).p, (algorithm_2_1 A b x₀ i).p⟫ ≠ 0)
    (hz : ⟪L A (algorithm_2_1 A b x₀ j).p, (algorithm_2_1 A b x₀ j).p⟫ = 0) :
    (algorithm_2_4 A b x₀ (j + 1)).x = (algorithm_2_4 A b x₀ j).x := by
  let H := Arnoldi.coeff (L A) (b - L A x₀)
  by_cases hp : givensRho H j = 0
  · rw [(algorithm_2_4_terminal_breakdown A b x₀ hA hj hp).1]
  · have hp' : ∀ i < j + 1, givensRho H i ≠ 0 := by
      intro i hi
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with he | he
      · subst i
        exact hp
      · exact givensRho_arnoldi_ne_zero (by omega)
    have hc := (minres_givensC_eq_zero_iff_lanczos_singular A b x₀ hA hj).2
      ((minres_firstCG_breakdown A b x₀ hA hj hprior).1 hz)
    exact (minres_shortRecurrence_correct_stagnation A b x₀ hA hj hp' hc).1

/-- In exact arithmetic, with every earlier CG denominator nonzero, a
MINRES stagnation before or at the Lanczos grade is equivalent to breakdown
of the corresponding raw CG step. -/
theorem minres_stagnates_iff_firstCG_breakdown (A : Mat) (b x₀ : Vec)
    (hA : (L A).IsSymmetric) {j : ℕ} (hj : j + 1 ≤ grade (L A) (b - L A x₀))
    (hprior : ∀ i < j,
      ⟪L A (algorithm_2_1 A b x₀ i).p, (algorithm_2_1 A b x₀ i).p⟫ ≠ 0) :
    (algorithm_2_4 A b x₀ (j + 1)).x = (algorithm_2_4 A b x₀ j).x ↔
      ⟪L A (algorithm_2_1 A b x₀ j).p, (algorithm_2_1 A b x₀ j).p⟫ = 0 := by
  refine ⟨fun he => ?_, minres_stagnates_of_firstCG_breakdown A b x₀ hA hj hprior⟩
  have hprev := (algorithm_2_4_isMinResidual A b x₀ hA j).1
  have hnext := (algorithm_2_4_isMinResidual A b x₀ hA (j + 1)).1
  have hres : b - L A (algorithm_2_4 A b x₀ (j + 1)).x ≠ 0 := by
    rw [he]
    intro hz
    have hg := grade_le_of_apply_eq hprev.mem (sub_eq_zero.mp hz).symm
    omega
  have hno := (norm_residual_minRes_eq_iff_not_exists_galerkin hprev hnext hres hj).mp
    (by rw [he])
  by_contra h
  apply hno
  apply (CG.existsUnique_isGalerkinIterate_of_nonzero_prefix b x₀ hA ?_).exists
  intro i hi
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | hi
  · exact h
  · exact hprior i hi

/-- At the Lanczos grade on compatible data, the residual is zero and the
Fischer recovery agrees with the exact MINRES iterate, including for singular systems. -/
theorem minres_galerkin_recovery_at_grade (A : Mat) (b x₀ : Vec) (hA : (L A).IsSymmetric)
    (hb : b ∈ LinearMap.range (L A)) {j : ℕ} (hj : j + 1 = grade (L A) (b - L A x₀))
    {xF : Vec} (hF : IsGalerkinIterate (L A) b x₀ (j + 1) xF) :
    let H := Arnoldi.coeff (L A) (b - L A x₀)
    xF = (algorithm_2_4 A b x₀ (j + 1)).x -
      (givensS H j * (algorithm_2_4 A b x₀ (j + 1)).eta / givensC H j) •
        minresGivensDirection A b x₀ j := by
  dsimp only
  let s := algorithm_2_4 A b x₀ (j + 1)
  have hs := algorithm_2_4_isMinResidual A b x₀ hA (j + 1)
  have hx := algorithm_2_4_solves_of_compatible A b x₀ hA hb hj.ge
  have hη : s.eta = 0 := by
    have hn := hs.2
    rw [hx, sub_self, norm_zero, eq_comm, abs_eq_zero] at hn
    exact hn
  have hFs : L A xF = b := by
    have hn := hF.norm_residual_eq_div_norm_givensC hj.le hs.1
    rw [hx, sub_self, norm_zero, zero_div, norm_eq_zero] at hn
    exact (sub_eq_zero.mp hn).symm
  have hr : b - L A x₀ ∈ LinearMap.range (L A) :=
    (LinearMap.range (L A)).sub_mem hb ⟨x₀, rfl⟩
  have he := injOn_subspace_of_mem_range hA hr (j + 1) hF.mem hs.1.mem (by
    rw [map_sub, map_sub, hFs, hx])
  have hsx : xF = s.x := sub_left_injective he
  change xF = s.x - (_ * s.eta / _) • _
  rw [hη, mul_zero, zero_div, zero_smul, sub_zero]
  exact hsx

end ElmanSilvesterWathen.Chapter02
