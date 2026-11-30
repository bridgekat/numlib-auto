/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.Section04
import Numlib.Analysis.Variational.Galerkin.Mixed.MixedStability

/-!
# Elman, Silvester and Wathen, Chapter 3: Continuous Stokes stability

B-stability gives invertibility on a closed mixed velocity–pressure space with the sum norm used in
the finite element error bounds. This material accompanies Chapter 3 of [elman2014finite].
-/

open TopologicalSpace

namespace ElmanSilvesterWathen.Chapter03

variable {d : ℕ} (Ω : Opens (FlowSpace d))
variable (X : Submodule ℝ (StokesVelocity Ω)) (Q : Submodule ℝ (StokesPressure Ω))

/-- The signed Stokes form is symmetric on the mixed velocity–pressure space. -/
theorem stokesDiscreteMixedForm_symmetric (z w : StokesDiscretePair Ω X Q) :
    stokesDiscreteMixedForm Ω X Q z w = stokesDiscreteMixedForm Ω X Q w z := by
  simp only [stokesDiscreteMixedForm_apply, stokesMixedForms_apply]
  rw [stokesVelocityForm_symmetric Ω (z.fst : StokesVelocity Ω) w.fst]
  abel

set_option maxHeartbeats 850000 in
-- The two Sobolev Hilbert subspaces and their mixed sum norm require more elaboration.
/-- Continuous Stokes invertibility in the mixed sum norm follows from
B-stability on the chosen closed velocity and pressure spaces. -/
theorem stokesMixedForm_isInvertible_of_BStability [CompleteSpace X] [CompleteSpace Q]
    {γ : ℝ} (hγ : 0 < γ) (hB : stokesBStability Ω X Q γ) :
    (stokesDiscreteMixedForm Ω X Q).IsInvertible := by
  let : NormedSpace.IsReflexive ℝ X :=
    NormedSpace.instIsReflexiveOfInnerProductSpace (𝕜 := ℝ)
  let : NormedSpace.IsReflexive ℝ Q :=
    NormedSpace.instIsReflexiveOfInnerProductSpace (𝕜 := ℝ)
  let : NormedSpace.IsReflexive ℝ (X × Q) := NormedSpace.instIsReflexiveProd (𝕜 := ℝ)
  let : NormedSpace.IsReflexive ℝ (StokesDiscretePair Ω X Q) :=
    NormedSpace.isReflexive_of_continuousLinearEquiv (𝕜 := ℝ)
      (WithLp.prodContinuousLinearEquiv 1 ℝ X Q).symm
  exact NonlinearGalerkin.isInvertible_of_symmetric_lower_bound _
    (stokesDiscreteMixedForm_symmetric Ω X Q) hγ hB

end ElmanSilvesterWathen.Chapter03
