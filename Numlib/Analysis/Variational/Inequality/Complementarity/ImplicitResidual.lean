/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Normed.Module.ErrorBound
import Numlib.Analysis.Variational.Inequality.Complementarity.Generalized
import Numlib.Analysis.Variational.Inequality.Complementarity.GlobalMinResidual

/-!
# A residual for the implicit orthant complementarity problem
-/

open ErrorBound Set

namespace Complementarity

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
  {W : Type*} [NormedAddCommGroup W]

local notation "V" => EuclideanSpace ℝ ι
local notation "Z" => EuclideanSpace ℝ κ
local notation "X" => EuclideanSpace ℝ ((ι ⊕ ι) ⊕ κ)

/-- Coordinate projection onto the primal block of an implicit complementarity problem. -/
noncomputable def implicitPrimalBlock : X →L[ℝ] V :=
  (ContinuousLinearMap.fst ℝ V V).comp
    (EuclideanSpace.sumEquivProd.toContinuousLinearMap.comp (ContinuousLinearMap.fst ℝ _ Z))
      |>.comp EuclideanSpace.sumEquivProd.toContinuousLinearMap

/-- Coordinate projection onto the dual block of an implicit complementarity problem. -/
noncomputable def implicitDualBlock : X →L[ℝ] V :=
  (ContinuousLinearMap.snd ℝ V V).comp
    (EuclideanSpace.sumEquivProd.toContinuousLinearMap.comp (ContinuousLinearMap.fst ℝ _ Z))
      |>.comp EuclideanSpace.sumEquivProd.toContinuousLinearMap

/-- The implicit solutions in the Euclidean sum of the two complementary
coordinate blocks and the free block. -/
def implicitOrthantSolutions (H : X → W) : Set X :=
  {p | H p = 0 ∧ IsSolution (nonnegOrthant ι) (fun _ ↦ implicitDualBlock p) (implicitPrimalBlock p)}

/-- The residual consisting of the field norm, the two negative-part norms
and the absolute primal-dual pairing. -/
noncomputable def implicitOrthantResidual (H : X → W) (p : X) : ℝ :=
  ‖H p‖ + ‖negativePart (implicitPrimalBlock p)‖ + ‖negativePart (implicitDualBlock p)‖ +
    |inner ℝ (implicitPrimalBlock p) (implicitDualBlock p)|

private theorem negativePart_eq_zero_iff (u : V) : negativePart u = 0 ↔ u ∈ nonnegOrthant ι := by
  rw [mem_nonnegOrthant_iff]
  constructor
  · intro hu i
    have hi := congrArg (fun x : V ↦ x i) hu
    change max 0 (-(u i)) = 0 at hi
    exact neg_nonpos.mp (le_max_right _ _ |>.trans_eq hi)
  · intro hu
    ext i
    exact max_eq_left (neg_nonpos.mpr (hu i))

/-- The residual is nonnegative and vanishes exactly on the implicit solution set. -/
theorem isResidual_implicitOrthantResidual (H : X → W) :
    IsResidual (implicitOrthantResidual H) (implicitOrthantSolutions H) := by
  refine ⟨fun p ↦ by unfold implicitOrthantResidual; positivity, fun p ↦ ?_⟩
  change ‖H p‖ + ‖negativePart (implicitPrimalBlock p)‖ + ‖negativePart (implicitDualBlock p)‖ +
    |inner ℝ (implicitPrimalBlock p) (implicitDualBlock p)| = 0 ↔ _
  rw [add_eq_zero_iff_of_nonneg (by positivity) (abs_nonneg _),
    add_eq_zero_iff_of_nonneg (by positivity) (norm_nonneg _),
    add_eq_zero_iff_of_nonneg (norm_nonneg _) (norm_nonneg _)]
  have hd : implicitDualBlock p ∈ PointedCone.dual (innerₗ V) (nonnegOrthant ι) ↔
      implicitDualBlock p ∈ nonnegOrthant ι := by
    change implicitDualBlock p ∈ ((PointedCone.dual (innerₗ V) (nonnegOrthant ι)) : Set V) ↔ _
    rw [dual_nonnegOrthant]
  simp only [norm_eq_zero, negativePart_eq_zero_iff, abs_eq_zero, implicitOrthantSolutions,
    mem_ofPred_eq, isSolution_iff, hd, and_assoc]

omit [Fintype ι] in
/-- The coordinatewise negative-part map is continuous. -/
theorem continuous_negativePart : Continuous (negativePart : V → V) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
  exact continuous_const.max (EuclideanSpace.proj i).continuous.neg

/-- Continuity of the implicit field gives continuity of the residual. -/
theorem continuous_implicitOrthantResidual {H : X → W} (hH : Continuous H) :
    Continuous (implicitOrthantResidual H) := by
  have hp : Continuous (negativePart : V → V) := continuous_negativePart
  refine ((hH.norm.add (hp.comp implicitPrimalBlock.continuous).norm).add
    (hp.comp implicitDualBlock.continuous).norm).add ?_
  exact (implicitPrimalBlock.continuous.inner implicitDualBlock.continuous).abs

end Complementarity
