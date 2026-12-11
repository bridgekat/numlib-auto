/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.MacroelementApproximation
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter08.StabilizedGalerkinForms

/-!
# Elman, Silvester and Wathen, Chapter 8: Uniform stability of the ideally stabilized Stokes forms

On the gauged fine pressure space the physical jump penalty controls the orthogonal fluctuation from
the coarse constants. A coarse-pressure divergence test then gives a uniform lower bound in the
mixed norm. This material accompanies Chapter 8 of [elman2014finite].
-/

open MeasureTheory TopologicalSpace

namespace ElmanSilvesterWathen.Chapter08

noncomputable section

open Chapter01 Chapter03
open scoped Chapter08

variable {Ω : Opens (FlowSpace 2)}
  [IsFiniteMeasure (volume.restrict (Ω : Set (FlowSpace 2)))]

local notation "U" => StokesVelocity Ω
local notation "P" => StokesPressure Ω
local notation "Pair" => StokesDiscretePair Ω

set_option synthInstance.maxSize 4096 in
set_option backward.isDefEq.respectTransparency false in
set_option synthInstance.maxHeartbeats 200000 in
-- The pressure projection and the product norm are transported to the discrete pair.
set_option maxHeartbeats 8000000 in
/-- Uniform stabilized Stokes stability for rectangular $2\times2$
macroelements follows from uniform coarse-pressure divergence tests.
The physical ideal jump controls the pressure fluctuation. -/
theorem exists_stokesRectangleIdeal_bStable
    {I J : ℕ → Type*} [∀ n, Fintype (I n)] [∀ n, Fintype (J n)]
    (M : ∀ n, PoissonRectangleQ1Mesh Ω (I n))
    (R : ∀ n, PoissonRectangleSideRefinement (M n))
    (A : ∀ n, StokesRectangleMacroelementPartition (J := J n) (M n) (R n))
    (href : ∀ n (j : J n), Nonempty (StokesRectangleMacroelementReference
      (id : Fin 4 → Fin 4) (fun i => i + 1) (A n) j))
    (Xh : ℕ → Submodule ℝ U) {α L : ℝ} (hα : 0 < α) (hL : 0 ≤ L)
    (ha : ∀ n (u : Xh n), α * ‖u‖ ^ 2 ≤ stokesVelocityForm Ω u u)
    (hcoarse : ∀ n (p : stokesRectanglePZeroMeanZero (M n)), ∃ v : Xh n,
      let p₀ := stokesRectangleMacroelementGaugedProjection (A n) p
      ‖v‖ ≤ L * ‖p₀‖ ∧ ‖p₀‖ ^ 2 ≤ stokesPressureForm Ω (p₀ : P) v) :
    ∃ γ > 0, ∀ n (z : Pair (Xh n) (stokesRectanglePZeroMeanZero (M n))),
      γ * ‖z‖ ≤ ‖(stokesDiscreteMixedForm Ω (Xh n) (stokesRectanglePZeroMeanZero (M n)) -
        scaledIdealNavierStokesPressurePenalty Ω (Xh n) (stokesRectanglePZeroMeanZero (M n))
          (A n)) z‖ := by
  obtain ⟨η, hη, hloc⟩ := exists_stokesRectangleMacroelement_reference_coercivity
    (id : Fin 4 → Fin 4) (fun i => i + 1) (fun i j => q1p0FourCellGraph_connected i j)
  let κ := (1 / 4 : ℝ) * η
  have hκ : 0 < κ := by dsimp only [κ]; positivity
  let a := stokesVelocityForm Ω
  let b := stokesPressureForm Ω
  obtain ⟨γ, hγ, hstab⟩ := NonlinearGalerkin.exists_uniform_stabilizedMixedForm_bStable
    hα hκ hL (norm_nonneg a) (norm_nonneg b)
  refine ⟨γ / 4, by positivity, ?_⟩
  intro n z
  let X := Xh n
  let Q := stokesRectanglePZeroMeanZero (M n)
  let C := stokesRectangleMacroelementPressureForm (A n) (1 / 4)
  let Ph := stokesRectangleMacroelementGaugedProjection (A n)
  let ah := a.bilinearComp X.subtypeL X.subtypeL
  let bh := b.bilinearComp Q.subtypeL X.subtypeL
  let ch := C.bilinearComp Q.subtypeL Q.subtypeL
  have hna : ‖ah‖ ≤ ‖a‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro u
    apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    intro v
    exact a.le_opNorm₂ (u : U) (v : U)
  have hnb : ‖bh‖ ≤ ‖b‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro p
    apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    intro v
    exact b.le_opNorm₂ (p : P) (v : U)
  have hc (p : Q) : κ * ‖p - Ph p‖ ^ 2 ≤ ch p p := by
    change κ * ‖(p : P) - stokesRectangleMacroelementProjection (A n) (p : P)‖ ^ 2 ≤
      C (p : P) (p : P)
    apply stokesRectangleMacroelementPressureForm_controls_fluctuation (A n) (by norm_num)
    · intro j
      exact hloc (A n) j (href n j).some
    · exact p.property.1
  have hg := hstab ah bh ch Ph hna hnb (ha n)
    (stokesRectangleMacroelementGaugedProjection_norm_le (A n)) (hcoarse n) hc
  have h := NonlinearGalerkin.mixedForm_bStable_withLp_one
    (NonlinearGalerkin.stabilizedMixedForm ah bh ch) hγ.le hg z
  let t := (WithLp.prodContinuousLinearEquiv 1 ℝ X Q).toContinuousLinearMap
  have he : (NonlinearGalerkin.stabilizedMixedForm ah bh ch).bilinearComp t t z =
      (stokesDiscreteMixedForm Ω X Q - scaledIdealNavierStokesPressurePenalty Ω X Q (A n)) z := by
    ext w
    change NonlinearGalerkin.stabilizedMixedForm ah bh ch (z.fst, z.snd) (w.fst, w.snd) =
      stokesDiscreteMixedForm Ω X Q z w - scaledIdealNavierStokesPressurePenalty Ω X Q (A n) z w
    rw [NonlinearGalerkin.stabilizedMixedForm_apply, stokesDiscreteMixedForm_apply,
      stokesMixedForms_apply]
    change a (z.fst : U) (w.fst : U) - b (z.snd : P) (w.fst : U) -
      b (w.snd : P) (z.fst : U) - C (z.snd : P) (w.snd : P) = _
    change _ = a (z.fst : U) (w.fst : U) - b (w.snd : P) (z.fst : U) -
      b (z.snd : P) (w.fst : U) - C (z.snd : P) (w.snd : P)
    ring
  change (γ / 4) * ‖z‖ ≤ ‖(NonlinearGalerkin.stabilizedMixedForm ah bh ch).bilinearComp t t z‖ at h
  exact he ▸ h

end
end ElmanSilvesterWathen.Chapter08
