/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Galerkin.LinearPenaltyConsistency
import NumlibSurface.ElmanSilvesterWathen.Chapter03.PressureApproximation
import NumlibSurface.ElmanSilvesterWathen.Chapter03.ProjectionStokesStability
import NumlibSurface.ElmanSilvesterWathen.Chapter08.GalerkinForms

/-!
# Elman, Silvester and Wathen, Chapter 3: First-order pressure-projected Q₁–Q₁ on graded square outlet meshes

The comparison is between physical Sobolev fields. The pressure is ungauged, and the physical volume
projection supplies the consistency term. This material accompanies Chapter 3 of [elman2014finite].
-/

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 Chapter08 ContinuousLinearMap EuclideanSpace MeasureTheory
  Set SobolevMultiIndex TopologicalSpace

noncomputable section

local notation "V" => FlowSpace 2

section Comparison

variable {Ω : Opens V}

local notation "U" => StokesVelocity Ω
local notation "P" => StokesPressure Ω
local notation "Pair" => StokesDiscretePair Ω

set_option maxHeartbeats 8500000 in
-- The ambient and restricted bilinear maps share their pressure fluctuation.
/-- An affine velocity lift leaves the pressure penalty unchanged. Uniform
stability bounds the sum of the physical velocity and pressure errors by the
interpolation errors and the fluctuation of the exact pressure. -/
theorem existsUnique_stokesRectangleProjection_lifted_error
    {I : Type*} [Fintype I] (M : PoissonRectangleQ1Mesh Ω I)
    {X : Submodule ℝ U} {Q : Submodule ℝ P} [FiniteDimensional ℝ X] [FiniteDimensional ℝ Q]
    {γ : ℝ} (hγ : 0 < γ)
    (hB : ∀ y : Pair X Q, γ * ‖y‖ ≤ ‖(stokesDiscreteMixedForm Ω X Q -
      stokesRectanglePressureProjectionPenalty M X Q) y‖)
    (u lift : U) (p : P) (ℓ : U →L[ℝ] ℝ)
    (hweak : ∀ z : Pair X Q, stokesMixedForms Ω (u, p) (z.fst, z.snd) = ℓ z.fst) :
    let A := stokesDiscreteMixedForm Ω ⊤ ⊤
    let F := stokesRectanglePressureFluctuation M
    let row := fun (y z : Pair X Q) =>
      stokesMixedForms Ω (lift + y.fst, y.snd) (z.fst, z.snd) -
        stokesRectanglePressureProjectionForm M y.snd z.snd = ℓ z.fst
    ∃ y : Pair X Q, (∀ z, row y z) ∧
      (∀ q : Q, ‖u - (lift + y.fst)‖ + ‖p - (y.snd : P)‖ ≤
        (1 + (‖A‖ + 1) / γ) * (‖u - lift‖ + ‖p - (q : P)‖) + ‖F p‖ / γ) ∧
      ∀ w : Pair X Q, (∀ z, row w z) → w = y := by
  let i := stokesConformingPair Ω (show X ≤ ⊤ from le_top) (show Q ≤ ⊤ from le_top)
  let A := stokesDiscreteMixedForm Ω ⊤ ⊤
  let C := stokesRectanglePressureProjectionPenalty M ⊤ ⊤
  let F := stokesRectanglePressureFluctuation M
  let x : Pair ⊤ ⊤ := WithLp.toLp 1 (⟨u - lift, trivial⟩, ⟨p, trivial⟩)
  let : FiniteDimensional ℝ (Pair X Q) :=
    (WithLp.linearEquiv 1 ℝ (X × Q)).symm.finiteDimensional
  have hB' (y : Pair X Q) :
      γ * ‖y‖ ≤ ‖((A - C).bilinearComp i.toContinuousLinearMap i.toContinuousLinearMap) y‖ :=
    hB y
  obtain ⟨y, hy, herr, hunique⟩ :=
    NonlinearGalerkin.existsUnique_stabilized_linearGalerkin_consistency i A C hγ hB' x
  have hrow (w z : Pair X Q) :
      (A (i w) (i z) - C (i w) (i z) = A x (i z)) ↔
      stokesMixedForms Ω (lift + w.fst, w.snd) (z.fst, z.snd) -
        stokesRectanglePressureProjectionForm M w.snd z.snd = ℓ z.fst := by
    let b := stokesMixedForms Ω
    let t : U × P := (z.fst, z.snd)
    have hshift : (lift + (w.fst : U), (w.snd : P)) =
        ((w.fst : U), (w.snd : P)) + (lift, 0) := by
      simp [add_comm]
    have hx : (u - lift, p) = (u, p) - (lift, 0) := by simp
    change (b ((w.fst : U), (w.snd : P)) t -
      stokesRectanglePressureProjectionForm M w.snd z.snd = b (u - lift, p) t) ↔ _
    change _ ↔ b (lift + (w.fst : U), (w.snd : P)) t -
      stokesRectanglePressureProjectionForm M w.snd z.snd = ℓ z.fst
    rw [hshift, hx, map_add, add_apply, map_sub, sub_apply, hweak z]
    constructor <;> intro h <;> linarith only [h]
  refine ⟨y, fun z => (hrow y z).mp (hy z), ?_,
    fun w hw => hunique w fun z => (hrow w z).mpr (hw z)⟩
  have hdist (w : Pair X Q) :
      ‖i w - x‖ = ‖u - (lift + w.fst)‖ + ‖p - (w.snd : P)‖ := by
    rw [WithLp.prod_norm_eq_of_L1, WithLp.sub_fst, WithLp.sub_snd]
    change ‖(w.fst : U) - (u - lift)‖ + ‖(w.snd : P) - p‖ = _
    rw [norm_sub_rev (w.fst : U), norm_sub_rev (w.snd : P)]
    congr 1
    congr 1
    abel
  intro q
  let w : Pair X Q := WithLp.toLp 1 (0, q)
  have hw : ‖i w - x‖ = ‖u - lift‖ + ‖p - (q : P)‖ := by
    rw [hdist]
    change ‖u - (lift + 0)‖ + ‖p - (q : P)‖ = _
    rw [add_zero]
  have hC : ‖C (i w)‖ ≤ ‖F (q : P)‖ := by
    apply opNorm_le_bound _ (norm_nonneg _)
    intro z
    change ‖stokesRectanglePressureProjectionForm M (q : P) z.snd‖ ≤ ‖F (q : P)‖ * ‖z‖
    rw [Real.norm_eq_abs]
    refine (stokesRectanglePressureProjectionForm_abs_le M (q : P) z.snd).trans ?_
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    rw [WithLp.prod_norm_eq_of_L1]
    exact le_add_of_nonneg_left (norm_nonneg _)
  have hF : ‖F (q : P)‖ ≤ ‖p - (q : P)‖ + ‖F p‖ := by
    have he : F (q : P) = F ((q : P) - p) + F p := by rw [map_sub, sub_add_cancel]
    rw [he, norm_sub_rev p (q : P)]
    exact (norm_add_le _ _).trans <|
      add_le_add (stokesRectanglePressureFluctuation_norm_le M ((q : P) - p)) le_rfl
  rw [← hdist y, ← hw]
  calc
    _ ≤ (1 + ‖A‖ / γ) * ‖i w - x‖ + ‖C (i w)‖ / γ := herr w
    _ ≤ (1 + ‖A‖ / γ) * ‖i w - x‖ + (‖i w - x‖ + ‖F p‖) / γ := by
      gcongr
      rw [hw]
      exact hC.trans (hF.trans (add_le_add (le_add_of_nonneg_left (norm_nonneg (u - lift))) le_rfl))
    _ = _ := by ring

end Comparison

end
end ElmanSilvesterWathen.Chapter03
