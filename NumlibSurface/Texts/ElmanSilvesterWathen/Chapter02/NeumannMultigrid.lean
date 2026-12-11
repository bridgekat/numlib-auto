/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter02.Section03
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter02.Section05

/-!
# Elman, Silvester and Wathen, Chapter 2: Multigrid reduction for the consistent Neumann problem

This module accompanies Chapter 2 of [elman2014finite]. Transpose restriction preserves
compatibility exactly when prolongation sends the coarse constant to the span of the fine constant.
-/

open Matrix Submodule
open scoped InnerProductSpace

namespace ElmanSilvesterWathen.Chapter02

open Multigrid

noncomputable section

local notation "L" => Matrix.toEuclideanLin
local notation "V[" ι "]" => EuclideanSpace ℝ ι
local notation "ones[" ι "]" => WithLp.toLp 2 (fun _ : ι => (1 : ℝ))

variable {F C : Type*} [Fintype F] [Fintype C] [DecidableEq F] [DecidableEq C]

/-- Transpose restriction preserves compatibility exactly when prolongation
sends the coarse constant to the span of the fine constant. -/
theorem neumannTransposeRestriction_compatible_iff (P : Matrix F C ℝ) :
    (∀ r : V[F], r ∈ (ℝ ∙ ones[F])ᗮ → L Pᵀ r ∈ (ℝ ∙ ones[C])ᗮ) ↔
      L P ones[C] ∈ ℝ ∙ ones[F] := by
  constructor
  · intro h
    rw [← Submodule.orthogonal_orthogonal (ℝ ∙ ones[F])]
    apply (Submodule.mem_orthogonal' _ _).2
    intro r hr
    have h0 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp (h r hr)
    rwa [Matrix.toEuclideanLin_transpose_eq_adjoint, LinearMap.adjoint_inner_right] at h0
  · intro h r hr
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right,
      Matrix.toEuclideanLin_transpose_eq_adjoint, LinearMap.adjoint_inner_right]
    exact (Submodule.mem_orthogonal _ _).mp hr _ h

/-- Constant-preserving interpolation gives a compatible transpose restriction
between the ranges of the two Neumann operators. -/
theorem neumannTransposeRestriction_mem_range {A : Matrix F F ℝ} {Ac : Matrix C C ℝ}
    (hA : (L A).IsSymmetric) (hAc : (L Ac).IsSymmetric)
    (hker : LinearMap.ker (L A) = ℝ ∙ ones[F])
    (hkerC : LinearMap.ker (L Ac) = ℝ ∙ ones[C])
    (P : Matrix F C ℝ) (hp : L P ones[C] = ones[F]) (r : V[F])
    (hr : r ∈ LinearMap.range (L A)) : L Pᵀ r ∈ LinearMap.range (L Ac) := by
  rw [singularSymmetric_range_eq_orthogonalKer _ hAc, hkerC]
  rw [singularSymmetric_range_eq_orthogonalKer _ hA, hker] at hr
  exact (neumannTransposeRestriction_compatible_iff P).2
    (hp ▸ Submodule.mem_span_singleton_self _) r hr

/-- Projecting a trial vector to the range preserves its image under a symmetric operator. -/
theorem singularRangeOperator_starProjection {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℝ) (hA : (L A).IsSymmetric) (x : V[I]) :
    L A ((LinearMap.range (L A)).starProjection x) = L A x := by
  have hpart := (LinearMap.range (L A)).sub_starProjection_mem_orthogonal x
  have he : ((LinearMap.range (L A))ᗮ : Submodule ℝ V[I]) = LinearMap.ker (L A) := by
    rw [singularSymmetric_range_eq_orthogonalKer _ hA, Submodule.orthogonal_orthogonal]
  have hz := LinearMap.mem_ker.mp (he ▸ hpart)
  rw [map_sub, sub_eq_zero] at hz
  exact hz.symm

/-- The reduction to compatible spaces projects prolongation to the fine
range and restricts the transpose as a map of compatible residuals. -/
def poissonNeumannRangeTransfer (A : Matrix F F ℝ) (Ac : Matrix C C ℝ) (P : Matrix F C ℝ)
    (hR : ∀ r ∈ LinearMap.range (L A), L Pᵀ r ∈ LinearMap.range (L Ac)) :
    TransferPair ℝ (LinearMap.range (L A)) (LinearMap.range (L Ac)) where
  restrict := ((L Pᵀ).comp (LinearMap.range (L A)).subtype).codRestrict
    (LinearMap.range (L Ac)) fun r => hR r r.prop
  prolong := (LinearMap.range (L A)).orthogonalProjectionOnto.toLinearMap.comp
    ((L P).comp (LinearMap.range (L Ac)).subtype)

/-- The compatible Neumann restriction is the adjoint of the range-projected prolongation. -/
theorem poissonNeumannRangeTransfer_adjoint (A : Matrix F F ℝ) (Ac : Matrix C C ℝ)
    (P : Matrix F C ℝ) (hR : ∀ r ∈ LinearMap.range (L A), L Pᵀ r ∈ LinearMap.range (L Ac)) :
    LinearMap.adjoint (poissonNeumannRangeTransfer A Ac P hR).prolong =
      (poissonNeumannRangeTransfer A Ac P hR).restrict := by
  apply LinearMap.ext
  intro r
  apply ext_inner_right ℝ
  intro u
  rw [LinearMap.adjoint_inner_left]
  change ⟪r.val, ↑((LinearMap.range (L A)).orthogonalProjectionOnto (L P u.val))⟫_ℝ =
    ⟪L Pᵀ r.val, u.val⟫_ℝ
  have he := (LinearMap.range (L A)).inner_orthogonalProjectionOnto_eq_of_mem_left r (L P u.val)
  change ⟪r.val, ↑((LinearMap.range (L A)).orthogonalProjectionOnto (L P u.val))⟫_ℝ =
    ⟪r.val, L P u.val⟫_ℝ at he
  rw [he, Matrix.toEuclideanLin_transpose_eq_adjoint, LinearMap.adjoint_inner_left]

/-- The Galerkin identity survives reduction of the singular systems to their
compatible ranges. Prolongation may change a representative by a null vector. -/
theorem poissonNeumannRangeTransfer_galerkin (A : Matrix F F ℝ) (P : Matrix F C ℝ)
    (hA : (L A).IsSymmetric)
    (hR : ∀ r ∈ LinearMap.range (L A),
      L Pᵀ r ∈ LinearMap.range (L (poissonCoarseMatrix A P))) :
    let Ac := poissonCoarseMatrix A P
    let tr := poissonNeumannRangeTransfer A Ac P hR
    galerkinCoarse (singularRangeOperator (L A)) tr.prolong =
      singularRangeOperator (L Ac) := by
  intro Ac tr
  apply LinearMap.ext
  intro u
  rw [galerkinCoarse_apply, poissonNeumannRangeTransfer_adjoint]
  apply Subtype.ext
  change L Pᵀ (L A ((LinearMap.range (L A)).starProjection (L P u.val))) = L Ac u.val
  rw [singularRangeOperator_starProjection A hA]
  simp only [Ac, poissonCoarseMatrix, Matrix.toEuclideanLin_mul_apply]

/-- **Equation (2.50)** of [elman2014finite]. Interval prolongation retains
the endpoint nodes and averages adjacent coarse values at the new nodes. -/
def neumannLinearInterpolation (n : ℕ) : Matrix (Fin (2 * n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun i j => if (i : ℕ) = 2 * (j : ℕ) then 1
    else if (i : ℕ) + 1 = 2 * (j : ℕ) ∨ (i : ℕ) = 2 * (j : ℕ) + 1 then 1 / 2 else 0

/-- The endpoint-inclusive linear interpolation preserves constant nodal data. -/
theorem neumannLinearInterpolation_preserves_one (n : ℕ) :
    L (neumannLinearInterpolation n) ones[Fin (n + 1)] = ones[Fin (2 * n + 1)] := by
  classical
  ext i
  change (∑ j : Fin (n + 1), neumannLinearInterpolation n i j * 1) = 1
  simp only [neumannLinearInterpolation, Matrix.of_apply, mul_one]
  let q := (i : ℕ) / 2
  have hi := i.isLt
  have hq : q < n + 1 := by dsimp [q]; omega
  let j₀ : Fin (n + 1) := ⟨q, hq⟩
  by_cases he : (i : ℕ) = 2 * q
  · rw [Finset.sum_eq_single j₀]
    · simp only [j₀, he, ite_true]
    · intro j _ hj
      have hj' : (j : ℕ) ≠ q := fun he => hj (Fin.ext he)
      rw [ite_eq_right (show (i : ℕ) ≠ 2 * (j : ℕ) by omega),
        ite_eq_right (show ¬ ((i : ℕ) + 1 = 2 * (j : ℕ) ∨ (i : ℕ) = 2 * (j : ℕ) + 1) by omega)]
    · simp
  · have ho : (i : ℕ) = 2 * q + 1 := by dsimp [q] at he ⊢; omega
    let j₁ : Fin (n + 1) := ⟨q + 1, by omega⟩
    have hn : j₀ ≠ j₁ := fun hn => by
      have hv := congrArg Fin.val hn
      change q = q + 1 at hv
      omega
    let f (j : Fin (n + 1)) : ℝ := if (i : ℕ) = 2 * (j : ℕ) then 1 else
      if (i : ℕ) + 1 = 2 * (j : ℕ) ∨ (i : ℕ) = 2 * (j : ℕ) + 1 then 1 / 2 else 0
    change ∑ j, f j = 1
    have hsum : (∑ j ∈ ({j₀, j₁} : Finset (Fin (n + 1))), f j) = ∑ j, f j := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro j _ hj
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      have h₀ : (j : ℕ) ≠ q := fun h => hj.1 (Fin.ext h)
      have h₁ : (j : ℕ) ≠ q + 1 := fun h => hj.2 (Fin.ext h)
      unfold f
      rw [ite_eq_right (show (i : ℕ) ≠ 2 * (j : ℕ) by omega),
        ite_eq_right (show ¬ ((i : ℕ) + 1 = 2 * (j : ℕ) ∨ (i : ℕ) = 2 * (j : ℕ) + 1) by omega)]
    rw [← hsum, Finset.sum_pair hn]
    have h₀ : f j₀ = 1 / 2 := by
      dsimp [f, j₀]
      rw [ite_eq_right (by omega), ite_eq_left (Or.inr ho)]
    have h₁ : f j₁ = 1 / 2 := by
      dsimp [f, j₁]
      rw [ite_eq_right (by omega), ite_eq_left (Or.inl (by omega))]
    rw [h₀, h₁]
    norm_num

/-- Lift a response on the compatible range to a normalized correction
of an ambient coefficient vector. -/
def poissonNeumannLiftResponse (A : Matrix F F ℝ)
    (B : Module.End ℝ (LinearMap.range (L A))) : Module.End ℝ V[F] :=
  ((LinearMap.range (L A)).subtype.comp B).comp
    (LinearMap.range (L A)).orthogonalProjectionOnto.toLinearMap

private theorem singularRangeOperator_projection_comm (A : Matrix F F ℝ)
    (hA : (L A).IsSymmetric) (x : V[F]) :
    (LinearMap.range (L A)).orthogonalProjectionOnto (L A x) =
      singularRangeOperator (L A) ((LinearMap.range (L A)).orthogonalProjectionOnto x) := by
  have he := (LinearMap.range (L A)).orthogonalProjectionOnto_mem_subspace_eq_self
    ⟨L A x, ⟨x, rfl⟩⟩
  rw [he]
  apply Subtype.ext
  exact (singularRangeOperator_starProjection A hA x).symm

/-- Normalizing after a lifted residual correction gives exactly the
residual correction carried out within the compatible range. -/
theorem poissonNeumannResidualCorrection_project (A : Matrix F F ℝ)
    (hA : (L A).IsSymmetric) (B : Module.End ℝ (LinearMap.range (L A))) (b x : V[F]) :
    let Q := (LinearMap.range (L A)).orthogonalProjectionOnto
    Q (residualCorrection (L A) (poissonNeumannLiftResponse A B) b x) =
      residualCorrection (singularRangeOperator (L A)) B (Q b) (Q x) := by
  intro Q
  rw [residualCorrection, residualCorrection, map_add]
  change Q x + Q ((B (Q (b - L A x))).val) = _
  rw [(LinearMap.range (L A)).orthogonalProjectionOnto_mem_subspace_eq_self, map_sub,
    singularRangeOperator_projection_comm A hA]

/-- Normalization preserves the semidefinite energy and realizes it as the
ordinary energy norm of the operator restricted to its range. -/
theorem poissonNeumannEnergy_eq_range (A : Matrix F F ℝ) (hA : (L A).IsSymmetric) (x : V[F]) :
    energyNorm (L A) x = energyNorm (singularRangeOperator (L A))
      ((LinearMap.range (L A)).orthogonalProjectionOnto x) := by
  unfold energyNorm
  congr 2
  change ⟪L A x, x⟫_ℝ =
    ⟪L A ((LinearMap.range (L A)).starProjection x),
      ((LinearMap.range (L A)).orthogonalProjectionOnto x : V[F])⟫_ℝ
  rw [singularRangeOperator_starProjection A hA]
  exact ((LinearMap.range (L A)).inner_orthogonalProjectionOnto_eq_of_mem_left
    (⟨L A x, ⟨x, rfl⟩⟩ : LinearMap.range (L A)) x).symm

/-- Any compatible-range energy contraction bound for a two-grid or
multilevel response transfers to the original consistent singular system. -/
theorem poissonNeumannResidualCorrection_contraction (A : Matrix F F ℝ)
    (hA : (L A).IsSymmetric) (B : Module.End ℝ (LinearMap.range (L A))) (u x b : V[F])
    (hu : L A u = b) {q : ℝ}
    (hbound : ∀ v w f : LinearMap.range (L A), singularRangeOperator (L A) v = f →
      energyNorm (singularRangeOperator (L A))
        (v - residualCorrection (singularRangeOperator (L A)) B f w) ≤
        q * energyNorm (singularRangeOperator (L A)) (v - w)) :
    energyNorm (L A) (u - residualCorrection (L A) (poissonNeumannLiftResponse A B) b x) ≤
      q * energyNorm (L A) (u - x) := by
  let Q := (LinearMap.range (L A)).orthogonalProjectionOnto
  have he := singularRangeOperator_projection_comm A hA u
  rw [hu] at he
  rw [poissonNeumannEnergy_eq_range A hA, poissonNeumannEnergy_eq_range A hA, map_sub, map_sub,
    poissonNeumannResidualCorrection_project A hA]
  exact hbound (Q u) (Q x) (Q b) he.symm

/-- **Remark 2.16** of [elman2014finite]. Transpose restriction between
constant-nullspace systems is compatible exactly when prolongation carries
the coarse constant to the fine constant span. In (2.50), it carries it
to the fine constant itself. -/
theorem remark_2_16 (A : Matrix F F ℝ) (Ac : Matrix C C ℝ) (P : Matrix F C ℝ)
    (hA : (L A).IsSymmetric) (hAc : (L Ac).IsSymmetric)
    (hker : LinearMap.ker (L A) = ℝ ∙ ones[F])
    (hkerC : LinearMap.ker (L Ac) = ℝ ∙ ones[C]) :
    ((∀ r ∈ LinearMap.range (L A), L Pᵀ r ∈ LinearMap.range (L Ac)) ↔
      L P ones[C] ∈ ℝ ∙ ones[F]) ∧
    ∀ n, L (neumannLinearInterpolation n) ones[Fin (n + 1)] = ones[Fin (2 * n + 1)] := by
  refine ⟨?_, neumannLinearInterpolation_preserves_one⟩
  rw [singularSymmetric_range_eq_orthogonalKer _ hA, singularSymmetric_range_eq_orthogonalKer _ hAc,
    hker, hkerC]
  exact neumannTransposeRestriction_compatible_iff P

end
end ElmanSilvesterWathen.Chapter02
