/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Topology.Semicontinuity.Defs

/-!
# Uniform inverse bounds for linear Newton models
-/

open Bornology Filter Metric Set Topology

namespace Newton

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A compact set of invertible linear operators has an open neighborhood of uniformly
bounded invertible operators, with a common bound on the inverses as well. -/
theorem exists_open_superset_of_compact_injective_linearMaps {S : Set (E →L[ℝ] E)}
    (hS : IsCompact S) (hi : ∀ A ∈ S, Function.Injective A) :
    ∃ C > (0 : ℝ), ∃ V : Set (E →L[ℝ] E), IsOpen V ∧ S ⊆ V ∧
      ∀ A ∈ V, ∃ e : E ≃L[ℝ] E, (e : E →L[ℝ] E) = A ∧ ‖A‖ ≤ C ∧
        ‖(e.symm : E →L[ℝ] E)‖ ≤ C := by
  have hunit (A : E →L[ℝ] E) (hA : A ∈ S) : IsUnit A := by
    let e := (LinearEquiv.ofInjectiveEndo A.toLinearMap (hi A hA)).toContinuousLinearEquiv
    exact ⟨e.toUnit, rfl⟩
  have hinv (A : E →L[ℝ] E) (hA : IsUnit A) : ContinuousAt Ring.inverse A := by
    obtain ⟨u, rfl⟩ := hA
    exact NormedRing.inverse_continuousAt u
  have hinvS : ContinuousOn (Ring.inverse : (E →L[ℝ] E) → E →L[ℝ] E) S :=
    fun A hA => (hinv A (hunit A hA)).continuousWithinAt
  obtain ⟨M, hM, hbound⟩ := hS.isBounded.exists_pos_norm_le
  obtain ⟨N, hN, hboundI⟩ := (hS.image_of_continuousOn hinvS).isBounded.exists_pos_norm_le
  let C := max M N + 1
  have hC : 0 < C := by dsimp only [C]; linarith [le_max_left M N]
  let V := {A : E →L[ℝ] E | IsUnit A ∧ ‖A‖ < C ∧ ‖Ring.inverse A‖ < C}
  have hV : IsOpen V := by
    rw [isOpen_iff_mem_nhds]
    intro A hA
    have hunitA : ∀ᶠ B in 𝓝 A, IsUnit B := Units.isOpen.mem_nhds hA.1
    exact hunitA.and
      ((continuous_norm.tendsto A).eventually (Iio_mem_nhds hA.2.1) |>.and
        (((hinv A hA.1).norm.tendsto).eventually (Iio_mem_nhds hA.2.2)))
  have hsub : S ⊆ V := by
    intro A hA
    refine ⟨hunit A hA, (hbound A hA).trans_lt ?_,
      (hboundI _ (mem_image_of_mem _ hA)).trans_lt ?_⟩
    · dsimp only [C]; linarith [le_max_left M N]
    · dsimp only [C]; linarith [le_max_right M N]
  refine ⟨C, hC, V, hV, hsub, fun A hA => ?_⟩
  obtain ⟨u, hu⟩ := hA.1
  refine ⟨ContinuousLinearEquiv.ofUnit u, hu, hA.2.1.le, ?_⟩
  have hb : ‖Ring.inverse A‖ ≤ C := hA.2.2.le
  rwa [← hu, Ring.inverse_unit] at hb

/-- Uniform invertibility of the linear models at the base point persists
locally under upper hemicontinuity. -/
theorem exists_eventually_uniformly_invertible_linearModels
    {T : E → Set (E →L[ℝ] E)} {a : E} (hc : IsCompact (T a))
    (huhc : UpperHemicontinuousAt T a) (hinj : ∀ A ∈ T a, Function.Injective A) :
    ∃ C > (0 : ℝ), ∀ᶠ x in 𝓝 a, ∀ A ∈ T x, ∃ e : E ≃L[ℝ] E,
      (e : E →L[ℝ] E) = A ∧ ‖A‖ ≤ C ∧ ‖(e.symm : E →L[ℝ] E)‖ ≤ C := by
  obtain ⟨C, hC, V, hV, hsub, hinv⟩ := exists_open_superset_of_compact_injective_linearMaps hc hinj
  have he := (upperHemicontinuousAt_iff.mp huhc) V (hV.mem_nhdsSet.mpr hsub)
  exact ⟨C, hC, he.mono fun x hx A hA => hinv A (subset_of_mem_nhdsSet hx hA)⟩

end Newton
