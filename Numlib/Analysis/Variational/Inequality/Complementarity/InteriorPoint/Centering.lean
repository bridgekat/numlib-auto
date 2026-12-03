/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Complementarity.InteriorPoint.Differentiable

/-!
# Centering in mixed complementarity
-/

open Set Complementarity

namespace Complementarity.InteriorPoint

variable {ι Z W : Type*} [Fintype ι]

local notation "V" => EuclideanSpace ℝ ι
local notation "E" => V × V × Z

/-- The average of the complementary coordinate products. -/
noncomputable def averageComplementarity (p : E) : ℝ :=
  (∑ i, p.1 i * p.2.1 i) / Fintype.card ι

/-- The average complementary product is continuous. -/
theorem continuous_averageComplementarity [TopologicalSpace Z] :
    Continuous (averageComplementarity : E → ℝ) := by
  unfold averageComplementarity
  exact (continuous_finsetSum _ fun i _ =>
    ((PiLp.continuous_apply 2 (fun _ : ι => ℝ) i).comp continuous_fst).mul
      ((PiLp.continuous_apply 2 (fun _ : ι => ℝ) i).comp
        (continuous_fst.comp continuous_snd))).div_const _

/-- Strict positivity of both complementary blocks gives positive
average complementarity in positive dimension. -/
theorem averageComplementarity_pos [TopologicalSpace Z] [Nonempty ι]
    {p : E} (hp : p ∈ interior (domain ι Z)) : 0 < averageComplementarity p := by
  obtain ⟨hx, hy⟩ := mem_interior_domain_iff.mp hp
  exact div_pos (Finset.sum_pos (fun i _ => mul_pos (hx i) (hy i)) Finset.univ_nonempty)
    (Nat.cast_pos.mpr Fintype.card_pos)

/-- The central neighborhood inequalities for the complementary
coordinates and field residual. -/
def InCentralNeighborhood [TopologicalSpace Z] [Norm W]
    (H : E → W) (δ η : ℝ) (p : E) : Prop :=
  p ∈ interior (domain ι Z) ∧
    (∀ i, δ * averageComplementarity p ≤ p.1 i * p.2.1 i) ∧
    ‖H p‖ ≤ η * averageComplementarity p

end Complementarity.InteriorPoint
