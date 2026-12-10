/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Gap.Linearized
import NumlibSurface.Texts.FacchineiPang.Chapter10.Section02.Regularized

/-!
# Linearized VI merit functions
-/

open Set Constrained FacchineiPang.Chapter01

namespace FacchineiPang.Chapter10

variable {n m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
  {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
  {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {c : ℝ} {G : Matrix (Fin n) (Fin n) ℝ}

local notation "E" => EuclideanSpace ℝ (Fin n)

/-- **Lemma 10.2.10** of [facchinei2003finite]. Convex constraints make the
linearized feasible set an outer approximation. Maximization over this larger set
majorizes the original regularized gap. -/
theorem lemma_10_2_10 (hΩ : IsOpen Ω) (hKΩ : feasible (Fin.elim0 : Fin 0 → E → ℝ) g ⊆ Ω)
    (hne : (feasible (Fin.elim0 : Fin 0 → E → ℝ) g).Nonempty)
    (hcv : ∀ j, ConvexOn ℝ Ω (g j)) (hg : ∀ j, ContDiffOn ℝ 1 (g j) Ω)
    (hc : 0 < c) (hG : G.PosDef) (x : E) (hx : x ∈ Ω) :
    let K := feasible (Fin.elim0 : Fin 0 → E → ℝ) g
    let A := c • G.toEuclideanLin
    K ⊆ LinearizedGap.linearizedFeasible g x ∧
      definition_10_2_2 K F c G x ≤ LinearizedGap.value g A F x := by
  have hsub := LinearizedGap.feasible_subset_linearizedFeasible hΩ hKΩ hcv
    (fun j => (hg j).differentiableOn (by norm_num)) hx
  exact ⟨hsub, LinearizedGap.regularizedValue_le_value
    ⟨RegularizedGap.isSymmetric_smul hG.isSymmetricCoercive_toEuclideanLin.1 c,
      RegularizedGap.isCoercive_smul hG.isSymmetricCoercive_toEuclideanLin.2 hc⟩ hne hsub⟩

/-- **Proposition 10.2.11** of [facchinei2003finite]. A feasible zero of the linearized
gap solves the VI. A VI solution satisfying Abadie's constraint qualification gives a zero. -/
theorem proposition_10_2_11 (hΩ : IsOpen Ω) (hKΩ : feasible (Fin.elim0 : Fin 0 → E → ℝ) g ⊆ Ω)
    (hcv : ∀ j, ConvexOn ℝ Ω (g j)) (hg : ∀ j, ContDiffOn ℝ 1 (g j) Ω)
    (hc : 0 < c) (hG : G.PosDef) {x : E} :
    let K := feasible (Fin.elim0 : Fin 0 → E → ℝ) g
    let A := c • G.toEuclideanLin
    ((x ∈ K ∧ LinearizedGap.value g A F x = 0) → definition_1_1_1 K F x) ∧
      (definition_1_1_1 K F x →
        IsAbadiePoint (Fin.elim0 : Fin 0 → E → ℝ) (Fin.elim0 : Fin 0 → E → E →L[ℝ] ℝ)
          g (fun j => fderiv ℝ (g j)) x → LinearizedGap.value g A F x = 0) := by
  have hA : (c • G.toEuclideanLin : E →ₗ[ℝ] E).IsSymmetricCoercive :=
    ⟨RegularizedGap.isSymmetric_smul hG.isSymmetricCoercive_toEuclideanLin.1 c,
      RegularizedGap.isCoercive_smul hG.isSymmetricCoercive_toEuclideanLin.2 hc⟩
  refine ⟨?_, LinearizedGap.value_eq_zero_of_isSolution_of_isAbadiePoint hA⟩
  rintro ⟨hx, hzero⟩
  have hsub := LinearizedGap.feasible_subset_linearizedFeasible hΩ hKΩ hcv
    (fun j => (hg j).differentiableOn (by norm_num)) (hKΩ hx)
  exact LinearizedGap.isSolution_of_value_eq_zero hA hx hsub hzero

end FacchineiPang.Chapter10
