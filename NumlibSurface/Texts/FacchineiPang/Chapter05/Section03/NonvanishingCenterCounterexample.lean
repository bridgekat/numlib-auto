/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Calculus.FDeriv.PiecewiseSmooth
import Numlib.Optimization.Constrained.MultiplierLimits
import NumlibSurface.Texts.FacchineiPang.Chapter04.Section04.ProjectionQualification
import NumlibSurface.Texts.FacchineiPang.Chapter05.Section03.DirectionalStability

/-!
# The normal coordinate in Lemma 5.3.12

Source: [facchinei2003finite], Volume I, Lemma 5.3.12.
-/

open AffineVI Constrained ConvexAnalysis Filter InnerProductSpace Optimization Set Topology

namespace FacchineiPang.Chapter05

private def h (_ : Fin 1) : ℝ →ᵃ[ℝ] ℝ := AffineMap.id ℝ ℝ
private def g (i : Fin 0) : ℝ → ℝ := i.elim0
private def F (_ : ℝ) : ℝ := 1

local notation "K" => feasible (fun i => (h i : ℝ → ℝ)) g

private theorem K_eq : K = {0} := by
  ext y
  rw [mem_feasible, mem_singleton_iff]
  exact ⟨fun hy => hy.1 0, fun hy => ⟨fun _ => hy, fun i => i.elim0⟩⟩

private theorem projection_zero (y : ℝ) : bestApprox K y = 0 := by
  rw [K_eq]
  exact (bestApprox_eq_iff (singleton_nonempty 0) isClosed_singleton (convex_singleton 0)).mpr
    ⟨mem_singleton 0, fun w hw => by rw [mem_singleton_iff.mp hw, sub_self, inner_zero_right]⟩

private theorem origin_sol : IsVariationalInequalitySolution F 0 0 K 0 := by
  rw [K_eq, isVariationalInequalitySolution_zero_zero_iff]
  exact ⟨mem_singleton 0, fun y hy => by rw [mem_singleton_iff.mp hy, sub_self, inner_zero_right]⟩

private theorem origin_mfcq : IsMFCQPoint (fun i => (h i : ℝ → ℝ)) g 0 := by
  apply isMFCQPoint_iff_direction.mpr
  refine ⟨origin_sol.1, ?_, 0, fun i => by simp, fun i => i.elim0⟩
  apply linearIndependent_unique_iff.mpr
  change fderiv ℝ id (0 : ℝ) ≠ 0
  rw [(hasFDerivAt_id (0 : ℝ)).fderiv]
  intro hz
  have he := congrArg (fun L : ℝ →L[ℝ] ℝ => L 1) hz
  norm_num at he

private theorem h_smooth (i : Fin 1) : ContDiffAt ℝ 1 (fun y => h i y) 0 :=
  contDiff_id.contDiffAt

private theorem origin_projection_sbcq :
    FacchineiPang.Chapter04.HasProjectionSBCQAt h g ((0 : ℝ) - F 0) := by
  have hh := origin_mfcq
  have hne : (K : Set ℝ).Nonempty := ⟨0, by rw [K_eq]; exact mem_singleton 0⟩
  apply FacchineiPang.Chapter04.hasProjectionSBCQAt_of_mfcq hne
  · rw [K_eq]
    exact isClosed_singleton
  · rw [K_eq]
    exact convex_singleton 0
  · rw [projection_zero]
    exact hh
  · intro i
    rw [projection_zero]
    exact h_smooth i
  · exact fun i => i.elim0

private theorem normal_identity :
    HasBouligandDerivativeAt (variationalInequalityNormalMap K F) id ((0 : ℝ) - F 0) := by
  have he : variationalInequalityNormalMap K F = fun t => 1 + t := by
    funext t
    simp [variationalInequalityNormalMap, F, projection_zero]
  rw [he]
  exact ((hasStrictFDerivAt_id ((0 : ℝ) - F 0)).const_add 1).hasStrongBouligandDerivativeAt.1

/-- The printed primal center in **Lemma 5.3.12** of [facchinei2003finite]
fails even for a singleton VI with an independent affine equality. At
the primal solution the translated directional model is nonzero. -/
theorem lemma_5_3_12_printed_center_counterexample (d : BrouwerDegree ℝ) :
    ∃ (H : Fin 1 → ℝ →ᵃ[ℝ] ℝ) (G : Fin 0 → ℝ → ℝ) (f : ℝ → ℝ),
      ContDiff ℝ 1 f ∧
      HasFixedVISBCQAt f (fun i => (H i : ℝ → ℝ)) G 0 ∧
      FacchineiPang.Chapter04.HasProjectionSBCQAt H G ((0 : ℝ) - f 0) ∧
      let K₀ := feasible (fun i => (H i : ℝ → ℝ)) G
      let W : Set ((Fin 1 → ℝ) × (Fin 0 → ℝ)) :=
        {l | IsVIKKTPoint f (fun i => (H i : ℝ → ℝ)) G 0 l.1 l.2}
      (∀ l ∈ W, (fderiv ℝ (fun y =>
        vectorLagrangian f (fun i => (H i : ℝ → ℝ)) G y l.1 l.2) 0
        ).toLinearMap.IsCopositiveOn (criticalConeAt K₀ 0 (-f 0))) ∧
      HasBouligandDerivativeAt (variationalInequalityNormalMap K₀ f) id ((0 : ℝ) - f 0) ∧
      ∀ D : Set ℝ, 0 ∈ D →
        ¬ d.HasNonvanishingAt D (fun y => y - (0 - f 0)) 0 := by
  have hF : ContDiff ℝ 1 F := contDiff_const
  refine ⟨h, g, F, hF, origin_mfcq.hasFixedVISBCQAt origin_sol h_smooth
    (fun i => i.elim0) hF.continuous.continuousWithinAt, origin_projection_sbcq, ?_,
    normal_identity, ?_⟩
  · intro l _ w _
    have hgrad (i : Fin 1) (y : ℝ) : gradient (fun z => h i z) y = 1 := by
      rw [gradient_eq_deriv']
      exact (hasDerivAt_id y).deriv
    simp [vectorLagrangian, F, hgrad]
  · rintro D hD ⟨Φ, _, _, hs⟩
    have h0 := (hs 0 le_rfl 0 hD).mpr rfl
    have h1 := (hs 1 zero_le_one 0 hD).mpr rfl
    simp only [zero_smul, add_zero] at h0
    simp [h0, F] at h1

end FacchineiPang.Chapter05
