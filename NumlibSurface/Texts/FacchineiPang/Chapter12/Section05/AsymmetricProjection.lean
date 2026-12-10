/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.ProjectionIteration.AsymmetricMetric
import Numlib.Analysis.Variational.Inequality.ProjectionIteration.AsymmetricRate

/-!
# Section 12.5.1. Asymmetric projection
-/

open Filter Metric Set
open scoped Matrix Topology

namespace FacchineiPang.Chapter12

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {K : Set (EuclideanSpace ℝ ι)} {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
variable {D : Matrix ι ι ℝ} {u : ℕ → EuclideanSpace ℝ ι} {σ : ℝ}

/-- **Algorithm 12.5.1** of [facchinei2003finite]. Each step solves the VI
with the field frozen at the current point and the asymmetric metric applied
to the displacement. A terminated sequence is continued constantly. -/
abbrev algorithm_12_5_1 (K : Set (EuclideanSpace ℝ ι))
    (F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (D : Matrix ι ι ℝ)
    (u : ℕ → EuclideanSpace ℝ ι) : Prop :=
  IsAsymmetricProjectionIteration K F (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) D) u

/-- The step of Algorithm 12.5.1 exists uniquely when the symmetric part
of the metric is positive definite. -/
theorem algorithm_12_5_1_existsUnique_step (hne : K.Nonempty) (hcl : IsClosed K)
    (hK : Convex ℝ K) (hD : (Matrix.hermitianPart D).PosDef) (x : (EuclideanSpace ℝ ι)) :
    ∃! y, IsVariationalInequalitySolution
      (fun z ↦ F x + Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) D (z - x)) 0 0 K y := by
  let T := Matrix.asymmetricProjectionFactor D hD
  have hc : (Matrix.toEuclideanLin D).IsCoercive := by
    apply (LinearMap.isCoercive_iff_forall_pos _).mpr
    intro z hz
    change 0 < inner ℝ (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) D z) z
    rw [Matrix.asymmetricProjectionFactor_quadratic D hD]
    exact sq_pos_of_pos (norm_pos_iff.mpr (fun he ↦ hz (T.injective (he.trans T.map_zero.symm))))
  obtain ⟨m, hm, hcoercive⟩ := hc
  let G (z : EuclideanSpace ℝ ι) :=
    F x + Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) D (z - x)
  have hG : Continuous G :=
    continuous_const.add ((Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) D).continuous.comp
      (continuous_id.sub continuous_const))
  have hmono : IsStronglyMonotoneOn G K := by
    refine ⟨by norm_num, m, hm, fun y _ z _ ↦ ?_⟩
    rw [Real.rpow_two, show G y - G z = Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) D (y - z) by
      dsimp only [G]
      simp only [map_sub]
      abel]
    exact hcoercive (y - z)
  exact existsUnique_isVariationalInequalitySolution_of_isPowerMonotoneOn
    hne hcl hK hG.continuousOn hmono

/-- **Theorem 12.5.2** of [facchinei2003finite]. If the transformed forward
field is sufficiently cocoercive and the VI is solvable, the asymmetric
projection iterates converge to a solution. -/
theorem theorem_12_5_2 (hcl : IsClosed K) (hK : Convex ℝ K)
    (hD : (Matrix.hermitianPart D).PosDef)
    (hH : let T := Matrix.asymmetricProjectionFactor D hD
      IsCocoerciveOnWith (fun z ↦ linearChangeVIField T F z -
        normalizedSkewPart T (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) D) z) (T '' K) σ)
    (hσ : 1 / 2 < σ)
    (hne : {a | IsVariationalInequalitySolution F 0 0 K a}.Nonempty)
    (hiter : algorithm_12_5_1 K F D u) :
    ∃ a, IsVariationalInequalitySolution F 0 0 K a ∧ Tendsto u atTop (𝓝 a) :=
  hiter.exists_tendsto_solution hcl hK (Matrix.asymmetricProjectionFactor D hD)
    (Matrix.asymmetricProjectionFactor_quadratic D hD) hH hσ hne

/-- The hypothesis of solvability in Theorem 12.5.2 is needed.
For the identity metric and the constant field one, the transformed field
is cocoercive with every positive modulus but the VI has no solution. -/
theorem counterexample_12_5_2_without_solution :
    let D := ContinuousLinearMap.id ℝ ℝ
    let T := ContinuousLinearEquiv.refl ℝ ℝ
    let F := fun _ : ℝ ↦ (1 : ℝ)
    IsCocoerciveOnWith (fun z ↦ linearChangeVIField T F z - normalizedSkewPart T D z)
      (T '' (univ : Set ℝ)) 1 ∧
    IsAsymmetricProjectionIteration univ F D (fun k ↦ -(k : ℝ)) ∧
    ¬ ∃ a, IsVariationalInequalitySolution F 0 0 univ a := by
  dsimp only
  have hF (z : ℝ) : linearChangeVIField (ContinuousLinearEquiv.refl ℝ ℝ) (fun _ ↦ 1) z -
      normalizedSkewPart (ContinuousLinearEquiv.refl ℝ ℝ) (ContinuousLinearMap.id ℝ ℝ) z = 1 := by
    simp [linearChangeVIField, normalizedSkewPart, ContinuousLinearMap.adjoint_id]
  refine ⟨?_, ⟨mem_univ _, fun k ↦ ?_⟩, ?_⟩
  · intro x hx y hy
    norm_num [hF]
  · refine isVariationalInequalitySolution_zero_zero_iff.mpr ⟨mem_univ _, fun z _ ↦ ?_⟩
    have he : 1 + ContinuousLinearMap.id ℝ ℝ (-((k + 1 : ℕ) : ℝ) - -(k : ℝ)) = 0 := by
      simp only [ContinuousLinearMap.id_apply, Nat.cast_add, Nat.cast_one]
      ring
    rw [he, inner_zero_left]
  · simp [isVariationalInequalitySolution_zero_zero_univ_iff]

end FacchineiPang.Chapter12
