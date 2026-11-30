/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.ProjectionStokesStability
import NumlibSurface.ElmanSilvesterWathen.Chapter08.StokesHomogeneousFirstOrder
import Numlib.Analysis.Variational.Galerkin.LinearPenaltyConsistency

/-!
# Elman, Silvester and Wathen, Chapter 3: Consistency of the enclosed pressure-projected Stokes method

This module accompanies Chapter 3 of [elman2014finite]. On a stable pressure-projected bilinear pair
the error is controlled by any conforming mixed comparison field and the consistency error of the
exact pressure projection.
-/

open ContinuousLinearMap EuclideanSpace MeasureTheory Module SobolevMultiIndex TopologicalSpace

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 Chapter08
open scoped Chapter08

noncomputable section

local notation "V" => FlowSpace 2

variable {Ω : Opens V} [IsFiniteMeasure (volume.restrict (Ω : Set V))]

local notation "H" => SobolevEuclidean 2 1 2 Ω
local notation "U" => StokesVelocity Ω
local notation "P" => StokesPressure Ω
local notation "Q" => stokesMeanZeroPressure Ω
local notation "Pair" => StokesDiscretePair Ω

set_option synthInstance.maxHeartbeats 180000 in
set_option maxHeartbeats 8500000 in
-- The ambient and restricted trial pressures use the same physical cell projection.
/-- On a stable pressure-projected bilinear pair the error is controlled
by any conforming mixed comparison field and the consistency error of
the exact pressure projection. -/
theorem existsUnique_stokesRectangleProjection_linear_error
    {I : Type*} [Fintype I] (M : PoissonRectangleQ1Mesh Ω I)
    {X Xh : Submodule ℝ U} [FiniteDimensional ℝ Xh] (hX : Xh ≤ X)
    {γ : ℝ} (hγ : 0 < γ)
    (hB : ∀ y : Pair Xh (stokesRectangleQ1MeanZero M),
      γ * ‖y‖ ≤ ‖(stokesDiscreteMixedForm Ω Xh (stokesRectangleQ1MeanZero M) -
        stokesRectanglePressureProjectionPenalty M Xh (stokesRectangleQ1MeanZero M)) y‖)
    (x : Pair X Q) :
    let Qh := stokesRectangleQ1MeanZero M
    let i := stokesConformingPair Ω hX (show Qh ≤ Q from inf_le_right)
    let A := stokesDiscreteMixedForm Ω X Q
    let row := fun (y z : Pair Xh Qh) => stokesDiscreteMixedForm Ω Xh Qh y z -
      stokesRectanglePressureProjectionPenalty M Xh Qh y z = A x (i z)
    ∃ y : Pair Xh Qh, (∀ z, row y z) ∧
      (∀ w : Pair Xh Qh, ‖i y - x‖ ≤ (1 + (‖A‖ + 1) / γ) * ‖i w - x‖ +
        ‖(x.snd : P) - stokesRectanglePZeroProjection M x.snd‖ / γ) ∧
      ∀ w : Pair Xh Qh, (∀ z, row w z) → w = y := by
  let Qh := stokesRectangleQ1MeanZero M
  let i := stokesConformingPair Ω hX (show Qh ≤ Q from inf_le_right)
  let A := stokesDiscreteMixedForm Ω X Q
  let C := stokesRectanglePressureProjectionPenalty M X Q
  let : Fintype M.Vertex := M.vertexFintype
  let : FiniteDimensional ℝ M.q1Space := M.q1NodalInterpolation.finiteDimensional
  let F := (fnL ℝ (basisFun (Fin 2) ℝ).toBasis 1 2 Ω volume).toLinearMap
  /- The image of the finite-dimensional Sobolev nodal space remains finite-dimensional. -/
  let : FiniteDimensional ℝ (M.q1Space.map F) := inferInstance
  let : FiniteDimensional ℝ Qh := Submodule.finiteDimensional_of_le
    (show Qh ≤ M.q1Space.map F from inf_le_left)
  let : FiniteDimensional ℝ (Pair Xh Qh) :=
    (WithLp.linearEquiv 1 ℝ (Xh × Qh)).symm.finiteDimensional
  have hform : (A - C).bilinearComp i.toContinuousLinearMap i.toContinuousLinearMap =
      stokesDiscreteMixedForm Ω Xh Qh - stokesRectanglePressureProjectionPenalty M Xh Qh := by
    apply ContinuousLinearMap.ext
    intro w
    apply ContinuousLinearMap.ext
    intro z
    rfl
  have hB' (y : Pair Xh Qh) :
      γ * ‖y‖ ≤ ‖((A - C).bilinearComp i.toContinuousLinearMap i.toContinuousLinearMap) y‖ := by
    rw [hform]
    exact hB y
  obtain ⟨y, hy, herr, hunique⟩ := NonlinearGalerkin.existsUnique_stabilized_linearGalerkin_consistency
    i A C hγ hB' x
  refine ⟨y, hy, ?_, hunique⟩
  intro w
  let Pg := stokesRectanglePressureFluctuation M
  let q := (x.snd : P)
  let s := (w.snd : P)
  have hC : ‖C (i w)‖ ≤ ‖Pg s‖ := by
    apply opNorm_le_bound _ (norm_nonneg _)
    intro z
    change ‖stokesRectanglePressureProjectionForm M s (z.snd : P)‖ ≤ ‖Pg s‖ * ‖z‖
    rw [Real.norm_eq_abs]
    refine (stokesRectanglePressureProjectionForm_abs_le M s (z.snd : P)).trans ?_
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    rw [WithLp.prod_norm_eq_of_L1]
    exact le_add_of_nonneg_left (norm_nonneg _)
  have hs : ‖Pg s‖ ≤ ‖i w - x‖ + ‖Pg q‖ := by
    have hs' : Pg s = Pg (s - q) + Pg q := by rw [map_sub, sub_add_cancel]
    rw [hs']
    refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
    refine (stokesRectanglePressureFluctuation_norm_le M (s - q)).trans ?_
    rw [WithLp.prod_norm_eq_of_L1, WithLp.sub_fst, WithLp.sub_snd]
    change ‖s - q‖ ≤ ‖(w.fst : U) - (x.fst : U)‖ + ‖s - q‖
    exact le_add_of_nonneg_left (norm_nonneg _)
  refine (herr w).trans ((add_le_add le_rfl
    (div_le_div_of_nonneg_right (hC.trans hs) hγ.le)).trans_eq ?_)
  change (1 + ‖A‖ / γ) * ‖i w - x‖ + (‖i w - x‖ + ‖Pg q‖) / γ =
    (1 + (‖A‖ + 1) / γ) * ‖i w - x‖ + ‖Pg q‖ / γ
  ring

end
end ElmanSilvesterWathen.Chapter03
