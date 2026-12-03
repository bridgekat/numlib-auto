/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Calculus.FDeriv.Bouligand
import Numlib.Analysis.Variational.Inequality.CriticalCone

/-!
# Differentiability of unique affine VI solution branches on cones
-/

open Set
open scoped NNReal RealInnerProductSpace

namespace Constrained

variable {E P : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

private theorem isVariationalInequalitySolution_submodule_iff
    (S : Submodule ℝ E) (F : E → E) (v : E) :
    IsVariationalInequalitySolution F 0 0 (S : Set E) v ↔
      v ∈ S ∧ ∀ z ∈ S, ⟪F v, z⟫ = 0 := by
  rw [isVariationalInequalitySolution_zero_zero_iff]
  constructor
  · rintro ⟨hv, h⟩
    refine ⟨hv, fun z hz => le_antisymm ?_ ?_⟩
    · have hneg := h (v + -z) (S.add_mem hv (S.neg_mem hz))
      rw [add_sub_cancel_left, inner_neg_right, neg_nonneg] at hneg
      exact hneg
    · simpa only [add_sub_cancel_left] using h (v + z) (S.add_mem hv hz)
  · rintro ⟨hv, h⟩
    exact ⟨hv, fun z hz => (h _ (S.sub_mem hz hv)).ge⟩

/-- If the directional model is uniquely solvable on a cone and every
primal operator value on the cone can be canceled by a parameter load,
the solution branch is differentiable precisely when the cone is a
linear subspace. -/
theorem differentiableAt_iff_directional_cone_is_submodule
    {u : P → E} {D : P → E} {p : P} (hB : HasBouligandDerivativeAt u D p)
    (C : PointedCone ℝ E) (L : E →ₗ[ℝ] E) (B : P →ₗ[ℝ] E)
    (hRange : ∀ w ∈ C, L w ∈ Set.range B)
    (hModel : ∀ d,
      IsVariationalInequalitySolution (fun z => B d + L z) 0 0 (C : Set E) (D d) ∧
      ∀ w, IsVariationalInequalitySolution (fun z => B d + L z) 0 0 (C : Set E) w → w = D d) :
    DifferentiableAt ℝ u p ↔ ∃ S : Submodule ℝ E, (C : Set E) = S := by
  constructor
  · intro hu
    obtain ⟨k, U, hU, hlip⟩ := hB.1
    have hD := hu.hasFDerivAt.hasBouligandDerivativeAt_of_lipschitzOnWith hU hlip
    have he : D = fderiv ℝ u p := hB.bouligandDerivative_eq.symm.trans hD.bouligandDerivative_eq
    have hneg (w : E) (hw : w ∈ C) : -w ∈ C := by
      obtain ⟨d, hd⟩ := hRange w hw
      have hzero : B (-d) + L w = 0 := by rw [map_neg, hd, neg_add_cancel]
      have hsol : IsVariationalInequalitySolution (fun z => B (-d) + L z) 0 0 (C : Set E) w :=
        isVariationalInequalitySolution_zero_zero_iff.mpr ⟨hw, fun z _ => by
          rw [hzero, inner_zero_left]⟩
      have hw' := (hModel (-d)).2 w hsol
      have hmem := (hModel d).1.1
      rw [he, map_neg] at hw'
      rw [he] at hmem
      rwa [hw', neg_neg]
    refine ⟨{ carrier := C
              zero_mem' := C.zero_mem
              add_mem' := C.add_mem
              smul_mem' := ?_ }, rfl⟩
    intro c w hw
    rcases le_total 0 c with hc | hc
    · exact C.smul_mem hc hw
    · have h := C.smul_mem (neg_nonneg.mpr hc) (hneg w hw)
      change c • w ∈ (C : Set E)
      rw [SetLike.mem_coe]
      simpa only [neg_smul, smul_neg, neg_neg] using h
  · rintro ⟨S, hS⟩
    have hs (d : P) := hModel d
    have hSol (d : P) : D d ∈ S ∧ ∀ z ∈ S, ⟪B d + L (D d), z⟫ = 0 := by
      have hd := (hs d).1
      rw [hS] at hd
      exact (isVariationalInequalitySolution_submodule_iff S _ _).mp hd
    have hu (d : P) {w : E} (hw : w ∈ S) (hz : ∀ z ∈ S, ⟪B d + L w, z⟫ = 0) :
        w = D d := by
      apply (hs d).2
      rw [hS]
      exact (isVariationalInequalitySolution_submodule_iff S _ _).mpr ⟨hw, hz⟩
    let R : P →ₗ[ℝ] E :=
      { toFun := D
        map_add' := fun d e => (hu (d + e) (S.add_mem (hSol d).1 (hSol e).1)
            (fun z hz => by
              rw [map_add, map_add, add_add_add_comm, inner_add_left,
                (hSol d).2 z hz, (hSol e).2 z hz, add_zero])).symm
        map_smul' := fun r d => (hu (r • d) (S.smul_mem r (hSol d).1)
            (fun z hz => by
              rw [map_smul, map_smul, ← smul_add, real_inner_smul_left,
                (hSol d).2 z hz, mul_zero])).symm }
    exact (hB.hasFDerivAt (L := R)).differentiableAt

end Constrained
