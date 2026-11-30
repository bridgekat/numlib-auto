/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Galerkin.Mixed.MixedGalerkin
import Numlib.Analysis.Normed.Module.Reflexive
import Numlib.Analysis.Normed.Module.Annihilator

/-!
# Stability on the continuous mixed space

Dense conforming trial spaces transfer a uniform discrete lower bound to
the ambient form. For a symmetric form on a reflexive space the closed
range has trivial annihilator, giving a continuous inverse.
-/

open Filter
open scoped Topology NNReal

namespace NonlinearGalerkin

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
local notation "Form" => X →L[ℝ] StrongDual ℝ X

/-- A uniform Galerkin stability bound passes to the ambient form if the
trial spaces approximate every ambient state. -/
theorem le_norm_of_bStable_dense_approximation (A : Form)
    (V : ℕ → Submodule ℝ X) {γ : ℝ}
    (hV : ∀ x, Tendsto (fun n => Metric.infDist x (V n : Set X)) atTop (𝓝 0))
    (hB : ∀ n, ∀ v : V n, γ * ‖v‖ ≤
      ‖(A.bilinearComp (V n).subtypeL (V n).subtypeL) v‖) :
    ∀ x, γ * ‖x‖ ≤ ‖A x‖ := by
  let S := {y | γ * ‖y‖ ≤ ‖A y‖}
  have hS : IsClosed S := isClosed_le (continuous_const.mul continuous_norm)
    (continuous_norm.comp A.continuous)
  have hsub (n : ℕ) : (V n : Set X) ⊆ S := by
    intro x hx
    refine (hB n ⟨x, hx⟩).trans ?_
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (A x))
    exact fun y => (A x).le_opNorm (y : X)
  intro x
  have hle (n : ℕ) : Metric.infDist x S ≤ Metric.infDist x (V n : Set X) :=
    Metric.infDist_le_infDist_of_subset (hsub n) ⟨0, (V n).zero_mem⟩
  have hz := le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds (hV x) hle)
    Metric.infDist_nonneg
  have hne : S.Nonempty := ⟨0, hsub 0 ((V 0).zero_mem)⟩
  change x ∈ S
  rw [← hS.closure_eq]
  exact (Metric.mem_closure_iff_infDist_zero hne).mpr hz

/-- A symmetric bounded form on a reflexive real space is an isomorphism
onto the continuous dual if it is bounded below. Symmetry identifies its
range annihilator with its kernel under the bidual identification. -/
theorem isInvertible_of_symmetric_lower_bound [NormedSpace.IsReflexive ℝ X]
    (A : Form) (hsym : ∀ x y, A x y = A y x) {γ : ℝ} (hγ : 0 < γ)
    (hA : ∀ x, γ * ‖x‖ ≤ ‖A x‖) : A.IsInvertible := by
  let : CompleteSpace X := NormedSpace.completeSpace_of_isReflexive ℝ X
  let C : ℝ≥0 := ⟨γ⁻¹, inv_nonneg.mpr hγ.le⟩
  have hLip : AntilipschitzWith C A := A.antilipschitz_of_bound fun x => by
    change ‖x‖ ≤ γ⁻¹ * ‖A x‖
    rw [← div_eq_inv_mul, le_div_iff₀' hγ]
    exact hA x
  let V := LinearMap.range A.toLinearMap
  have hcl : IsClosed (V : Set (StrongDual ℝ X)) := hLip.isClosed_range A.uniformContinuous
  have hann : V.strongDualAnnihilator = ⊥ := by
    apply le_antisymm ?_ bot_le
    intro ℓ hℓ
    obtain ⟨x, rfl⟩ := NormedSpace.surjective_inclusionInDoubleDual ℓ
    have hx (y : X) : A x y = 0 :=
      (hsym x y).trans (Submodule.mem_strongDualAnnihilator.mp hℓ (A y) ⟨y, rfl⟩)
    have hAx : A x = 0 := ContinuousLinearMap.ext hx
    have hx0 : x = 0 := hLip.injective (hAx.trans (map_zero A).symm)
    simp [hx0]
  have hdense := (Submodule.strongDualAnnihilator_eq_bot_iff V).mp hann
  have hrange : V = ⊤ :=
    hcl.submodule_topologicalClosure_eq.symm.trans
      (Submodule.dense_iff_topologicalClosure_eq_top.mp hdense)
  exact ⟨ContinuousLinearEquiv.ofBijective A (LinearMap.ker_eq_bot.mpr hLip.injective) hrange, rfl⟩

end NonlinearGalerkin
