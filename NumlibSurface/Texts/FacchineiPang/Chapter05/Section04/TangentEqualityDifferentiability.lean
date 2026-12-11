/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Optimization.Constrained.BorderedDerivativeLinearity
import Numlib.Optimization.Constrained.DirectionalKKT

/-!
# Differentiability from a fixed active equality model
-/

open Constrained Set
open scoped RealInnerProductSpace

namespace FacchineiPang.Chapter05

variable {n m : ℕ} {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "P" => EuclideanSpace ℝ (Fin m)

private noncomputable def equalityKKT (B : E →ₗ[ℝ] E) (a : ι → E) :
    E × (ι → ℝ) →ₗ[ℝ] E × (ι → ℝ) where
  toFun z := (B z.1 + ∑ i, z.2 i • a i, fun i => ⟪z.1, a i⟫)
  map_add' z w := by
    ext
    · simp [add_smul, Finset.sum_add_distrib, add_add_add_comm]
    · simp [inner_add_left]
  map_smul' q z := by
    ext
    · simp [smul_add, Finset.smul_sum, smul_smul]
    · simp [real_inner_smul_left]

/-- The active-equality criterion in **Theorem 5.4.13** of
[facchinei2003finite]. When the reduced equality space is contained in the
directional feasible set, the Bouligand derivative takes values in that
space, and the fixed bordered system is injective, the branch is Fréchet
differentiable. -/
theorem theorem_5_4_13_differentiable_of_reduced_affine_equalities
    {u D : P → E} {p : P} (hB : HasBouligandDerivativeAt u D p)
    (A : E →ₗ[ℝ] E) (a : ι → E) (Q : P →ₗ[ℝ] E) (R : P →ₗ[ℝ] (ι → ℝ))
    (K : P → Set E)
    (hE : ∀ d, {z | ∀ i, ⟪z, a i⟫ + R d i = 0} ⊆ K d)
    (hD : ∀ d i, ⟪D d, a i⟫ + R d i = 0)
    (hVI : ∀ d, IsVariationalInequalitySolution (fun z => Q d + A z) 0 0 (K d) (D d))
    (hH : Function.Injective (fun z : E × (ι → ℝ) =>
      (A z.1 + ∑ i, z.2 i • a i, fun i => ⟪z.1, a i⟫))) : DifferentiableAt ℝ u p := by
  let H := equalityKKT A a
  let T : P →ₗ[ℝ] E × (ι → ℝ) := (-Q).prod (-R)
  apply HasBouligandDerivativeAt.differentiableAt_of_fixed_bordered_system hB H T
  intro d
  have hv := (isVariationalInequalitySolution_zero_zero_iff.mp (hVI d)).2
  have hvE : IsVariationalInequalitySolution (fun z => Q d + A z) 0 0
      {z | (∀ i, ⟪z, a i⟫ + R d i = 0) ∧
        ∀ j : Fin 0, ⟪z, (Fin.elim0 j : E)⟫ + (Fin.elim0 j : ℝ) ≤ 0} (D d) :=
    isVariationalInequalitySolution_zero_zero_iff.mpr
      ⟨⟨hD d, fun j => Fin.elim0 j⟩, fun w hw => hv w (hE d hw.1)⟩
  obtain ⟨ell, ν, hKKT⟩ := (isVariationalInequalitySolution_iff_exists_directionalKKT
    (fun z => Q d + A z) a (Fin.elim0 : Fin 0 → E) (R d) (Fin.elim0 : Fin 0 → ℝ) (D d)).mp hvE
  have hstat := hKKT.2.2
  simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero] at hstat
  have hpair : H (D d, ell) = T d := by
    apply Prod.ext
    · change A (D d) + ∑ i, ell i • a i = -Q d
      exact eq_neg_of_add_eq_zero_right (by simpa only [← add_assoc] using hstat)
    · funext i
      change ⟪D d, a i⟫ = -R d i
      exact eq_neg_of_add_eq_zero_left (hD d i)
  exact ⟨ell, hpair, fun w hw => hH (hw.trans hpair.symm)⟩

end FacchineiPang.Chapter05
