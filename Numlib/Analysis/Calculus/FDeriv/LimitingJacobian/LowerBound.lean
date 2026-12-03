/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Normed.Operator.Bilinear
import Numlib.Analysis.Calculus.FDeriv.Bouligand.LowerBound
import Numlib.Analysis.Calculus.FDeriv.LimitingJacobian

/-!
# Lower Lipschitz bounds for limiting Jacobians
-/

open Filter Metric Set Topology
open scoped NNReal

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {U W : Set E}
  {a : E} {K L : ℝ≥0} {A : E →L[ℝ] F}

/-- A local inverse Lipschitz bound also holds for every limiting Jacobian. -/
theorem limitingJacobianWithin_antilipschitzWith
    (hW : IsOpen W) (ha : a ∈ W) (hLip : LipschitzOnWith L f W)
    (hAnti : AntilipschitzWith K (fun y : W ↦ f y)) (hA : A ∈ limitingJacobianWithin f U a) :
    AntilipschitzWith K A := by
  obtain ⟨x, hx, hlim, hJ⟩ := hA
  have hJanti : ∀ᶠ k in atTop, AntilipschitzWith K (fderiv ℝ f (x k)) := by
    filter_upwards [hlim.eventually (hW.mem_nhds ha)] with k hk
    have hWk : W ∈ 𝓝 (x k) := hW.mem_nhds hk
    have h := (hx k).2.hasFDerivAt.hasBouligandDerivativeAt_of_lipschitzOnWith hWk hLip
    exact h.antilipschitzWith hWk hAnti
  refine AntilipschitzWith.of_le_mul_dist fun d e ↦ ?_
  have hd : Tendsto (fun k ↦ fderiv ℝ f (x k) d) atTop (𝓝 (A d)) :=
    ((ContinuousLinearMap.apply ℝ F d).continuous.tendsto A).comp hJ
  have he : Tendsto (fun k ↦ fderiv ℝ f (x k) e) atTop (𝓝 (A e)) :=
    ((ContinuousLinearMap.apply ℝ F e).continuous.tendsto A).comp hJ
  exact ge_of_tendsto ((hd.dist he).const_mul (K : ℝ))
    (hJanti.mono fun _ h ↦ h.le_mul_dist d e)
