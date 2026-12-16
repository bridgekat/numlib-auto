/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Matrix.ToEuclideanLin
import Numlib.Analysis.Variational.Inequality.AffineUniqueSolvability
import Numlib.Analysis.Variational.Inequality.Complementarity.GlobalMinResidual
import Numlib.Analysis.Calculus.PiecewiseAffine.Orientation
import Numlib.Analysis.Calculus.PiecewiseAffine.Selection

/-!
# Orientation of a minimum map with simultaneous switches

The matrix with rows `(-1, 2)` and `(-2, 3)` has determinant one.
The switch arguments of the minimum map coincide in both coordinates,
so the only pieces used are the identity and the original matrix.
Its normal map exhibits a negative determinant on a mixed orthant.
-/

open Matrix Set ConvexAnalysis Complementarity

namespace FacchineiPang.Chapter04

local notation "E" => EuclideanSpace ℝ (Fin 2)

private def pair (u v : ℝ) : E := WithLp.toLp 2 ![u, v]

private noncomputable def fieldMatrix : Matrix (Fin 2) (Fin 2) ℝ := !![-1, 2; -2, 3]

private noncomputable def mixedCellMatrix : Matrix (Fin 2) (Fin 2) ℝ := !![-1, 0; -2, 1]

private theorem matrix_coords (A : Matrix (Fin 2) (Fin 2) ℝ) (z : E) :
    A.toEuclideanLin z = pair (A 0 0 * z 0 + A 0 1 * z 1) (A 1 0 * z 0 + A 1 1 * z 1) := by
  apply PiLp.ext
  intro i
  change (A.mulVec (WithLp.ofLp z)) i = _
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, pair]

private theorem min_eq_id_or_field (z : E) :
    minResidual id fieldMatrix.toEuclideanLin z = z ∨
      minResidual id fieldMatrix.toEuclideanLin z = fieldMatrix.toEuclideanLin z := by
  by_cases hz : z 0 ≤ z 1
  · left
    apply PiLp.ext
    intro i
    rw [minResidual_apply, id_eq, min_eq_left]
    rw [matrix_coords]
    fin_cases i <;> simp [fieldMatrix, pair] <;> linarith
  · right
    apply PiLp.ext
    intro i
    rw [minResidual_apply, id_eq, min_eq_right]
    rw [matrix_coords]
    fin_cases i <;> simp [fieldMatrix, pair] <;> linarith

private theorem orthant_polyhedral : Polyhedral (nonnegOrthant (Fin 2)) := by
  have he : nonnegOrthant (Fin 2) =
      ⋂ i : Fin 2, {z : E | (-(EuclideanSpace.proj (𝕜 := ℝ) i).toLinearMap) z ≤ 0} := by
    ext z
    simp [nonnegOrthant]
  rw [he]
  exact polyhedral_iInter fun i => polyhedral_halfSpace _ 0

private theorem orthant_nonempty : (nonnegOrthant (Fin 2)).Nonempty := ⟨0, fun _ => le_rfl⟩

private noncomputable def piece (A : Matrix (Fin 2) (Fin 2) ℝ) : E →ᴬ[ℝ] E :=
  A.toEuclideanLin.toContinuousLinearMap.toContinuousAffineMap

private theorem det_piece (A : Matrix (Fin 2) (Fin 2) ℝ) :
    (piece A).toAffineMap.linear.det = A.det := by
  change A.toEuclideanLin.det = _
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.det_toLin]

private theorem natural_orientation :
    IsCoherentlyOriented
      (variationalInequalityNaturalMap (nonnegOrthant (Fin 2)) fieldMatrix.toEuclideanLin) := by
  classical
  refine ⟨(AffineVI.isPiecewiseAffine_naturalMap fieldMatrix.toEuclideanLin orthant_polyhedral
    orthant_nonempty).1, {piece 1, piece fieldMatrix}, fun z => ?_, Or.inl fun p hp => ?_⟩
  · rw [naturalMap_orthant_eq_minResidual]
    rcases min_eq_id_or_field z with he | he
    · exact ⟨piece 1, by simp, he.trans (Matrix.toEuclideanLin_one_apply z).symm⟩
    · exact ⟨piece fieldMatrix, by simp, he⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> norm_num [det_piece, fieldMatrix, Matrix.det_fin_two]

private theorem normal_eq_cell (z : E) (h₀ : 0 ≤ z 0) (h₁ : z 1 ≤ 0) :
    variationalInequalityNormalMap (nonnegOrthant (Fin 2)) fieldMatrix.toEuclideanLin z =
      piece mixedCellMatrix z := by
  have hp : bestApprox (nonnegOrthant (Fin 2)) z = pair (z 0) 0 := by
    rw [bestApprox_nonnegOrthant]
    apply PiLp.ext
    intro i
    fin_cases i
    · change max 0 (z 0) = z 0
      exact max_eq_right h₀
    · change max 0 (z 1) = 0
      exact max_eq_left h₁
  change fieldMatrix.toEuclideanLin (bestApprox (nonnegOrthant (Fin 2)) z) + z -
    bestApprox (nonnegOrthant (Fin 2)) z = mixedCellMatrix.toEuclideanLin z
  rw [hp, matrix_coords fieldMatrix, matrix_coords mixedCellMatrix]
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [PiLp.add_apply, PiLp.sub_apply, fieldMatrix, mixedCellMatrix, pair]

private theorem normal_eq_negative (z : E) (h₀ : z 0 ≤ 0) (h₁ : z 1 ≤ 0) :
    variationalInequalityNormalMap (nonnegOrthant (Fin 2)) fieldMatrix.toEuclideanLin z =
      piece 1 z := by
  have hp : bestApprox (nonnegOrthant (Fin 2)) z = 0 := by
    rw [bestApprox_nonnegOrthant]
    apply PiLp.ext
    intro i
    fin_cases i <;> first | exact max_eq_left h₀ | exact max_eq_left h₁
  change fieldMatrix.toEuclideanLin (bestApprox (nonnegOrthant (Fin 2)) z) + z -
    bestApprox (nonnegOrthant (Fin 2)) z = (1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin z
  simp [hp]

/-- The converse of **Proposition 4.2.7(e)** of [facchinei2003finite] fails for a
singular preprojection map. The nonnegative orthant is already a counterexample. -/
theorem counterexample_4_2_7_natural_orientation :
    ∃ (K : Set E) (M : Matrix (Fin 2) (Fin 2) ℝ), K.Nonempty ∧ Polyhedral K ∧
      IsCoherentlyOriented (variationalInequalityNaturalMap K M.toEuclideanLin) ∧
      ¬ IsCoherentlyOriented (variationalInequalityNormalMap K M.toEuclideanLin) := by
  refine ⟨_, fieldMatrix, orthant_nonempty, orthant_polyhedral, natural_orientation, ?_⟩
  rintro ⟨_, T, hT, hsgn⟩
  let U : Set E := {z | 0 < z 0 ∧ z 1 < 0}
  let V : Set E := {z | z 0 < 0 ∧ z 1 < 0}
  have h₀ : Continuous (fun z : E => z 0) := (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous
  have h₁ : Continuous (fun z : E => z 1) := (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous
  have hU : IsOpen U := (isOpen_lt (f := (fun _ : E => (0 : ℝ))) continuous_const h₀).inter
    (isOpen_lt (g := (fun _ : E => (0 : ℝ))) h₁ continuous_const)
  have hV : IsOpen V := (isOpen_lt (g := (fun _ : E => (0 : ℝ))) h₀ continuous_const).inter
    (isOpen_lt (g := (fun _ : E => (0 : ℝ))) h₁ continuous_const)
  have hUn : U.Nonempty := ⟨pair 1 (-1), by change 0 < (1 : ℝ) ∧ -1 < 0; norm_num⟩
  have hVn : V.Nonempty := ⟨pair (-1) (-1), by change (-1 : ℝ) < 0 ∧ -1 < 0; norm_num⟩
  have hM : piece mixedCellMatrix ∈ T := by
    apply ContinuousAffineMap.mem_finset_of_eqOn_open hU hUn
    intro z hz
    obtain ⟨p, hp, he⟩ := hT z
    exact ⟨p, hp, (normal_eq_cell z hz.1.le hz.2.le).symm.trans he⟩
  have hI : piece 1 ∈ T := by
    apply ContinuousAffineMap.mem_finset_of_eqOn_open hV hVn
    intro z hz
    obtain ⟨p, hp, he⟩ := hT z
    exact ⟨p, hp, (normal_eq_negative z hz.1.le hz.2.le).symm.trans he⟩
  rcases hsgn with hsgn | hsgn
  · have h := hsgn _ hM
    norm_num [det_piece, mixedCellMatrix, Matrix.det_fin_two] at h
  · have h := hsgn _ hI
    norm_num [det_piece] at h

private theorem fieldMatrix_not_nonneg_principal_minors :
    ¬ fieldMatrix.HasNonnegPrincipalMinors := by
  intro h
  obtain ⟨i, hi, hsgn⟩ := (Matrix.hasNonnegPrincipalMinors_iff_mulVec_sign _).mp h
    (x := ![1, 0]) (by
      intro hzero
      have he := congrFun hzero 0
      norm_num at he)
  fin_cases i
  · norm_num [fieldMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hsgn
  · exact hi rfl

/-- The converse in **Proposition 4.2.10** of [facchinei2003finite] fails even
with (A=1) and zero mixed blocks. The Schur complement here is the lower
diagonal block and has a negative principal minor. -/
theorem counterexample_4_2_10_schur_is_p :
    ∃ M : Matrix (Fin 2) (Fin 2) ℝ,
      IsCoherentlyOriented (fun z : ℝ × E => (z.1, minResidual id M.toEuclideanLin z.2)) ∧
      ¬ M.HasNonnegPrincipalMinors := by
  classical
  let L (A : Matrix (Fin 2) (Fin 2) ℝ) :=
    (ContinuousLinearMap.id ℝ ℝ).prodMap A.toEuclideanLin.toContinuousLinearMap
  let p (A : Matrix (Fin 2) (Fin 2) ℝ) := (L A).toContinuousAffineMap
  refine ⟨fieldMatrix, ⟨?_, {p 1, p fieldMatrix}, ?_, Or.inl ?_⟩,
    fieldMatrix_not_nonneg_principal_minors⟩
  · exact continuous_fst.prodMk (((natural_orientation.1).congr fun z =>
      naturalMap_orthant_eq_minResidual _ z).comp continuous_snd)
  · intro z
    rcases min_eq_id_or_field z.2 with he | he
    · exact ⟨p 1, by simp, Prod.ext rfl (he.trans (Matrix.toEuclideanLin_one_apply z.2).symm)⟩
    · exact ⟨p fieldMatrix, by simp, Prod.ext rfl he⟩
  · intro q hq
    have hdet (A : Matrix (Fin 2) (Fin 2) ℝ) : (p A).toAffineMap.linear.det = A.det := by
      change ((LinearMap.id : ℝ →ₗ[ℝ] ℝ).prodMap A.toEuclideanLin).det = _
      rw [LinearMap.det_prodMap, LinearMap.det_id, one_mul,
        Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.det_toLin]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl <;> norm_num [hdet, fieldMatrix, Matrix.det_fin_two]

end FacchineiPang.Chapter04
