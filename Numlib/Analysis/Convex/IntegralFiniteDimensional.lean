/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Numlib.Analysis.Convex.Set.RelativeInterior

/-!
# Integrating into a nonclosed finite-dimensional convex set
-/

open Filter MeasureTheory Set
open scoped NNReal

namespace Convex

variable {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A probability average in a finite-dimensional space belongs to any convex
set containing the integrand almost everywhere. The set may be nonclosed. -/
theorem integral_mem_of_finiteDimensional {μ : Measure α} [IsProbabilityMeasure μ]
    {S : Set E} (hS : Convex ℝ S) {f : α → E} (hf : Integrable f μ)
    (hfS : ∀ᵐ t ∂μ, f t ∈ S) : (∫ t, f t ∂μ) ∈ S := by
  classical
  let := FiniteDimensional.completeSpace ℝ E
  let c := ∫ t, f t ∂μ
  let v (t : α) := f t - c
  have hv : Integrable v μ := hf.sub (integrable_const c)
  have hv0 : ∫ t, v t ∂μ = 0 := by
    rw [show v = fun t => f t - c from rfl, integral_sub hf (integrable_const c)]
    simp [c]
  have hsome : ∃ n : ℕ, ∃ L : Submodule ℝ E, Module.finrank ℝ L = n ∧ ∀ᵐ t ∂μ, v t ∈ L :=
    ⟨_, ⊤, rfl, Eventually.of_forall fun _ => Submodule.mem_top⟩
  obtain ⟨L, hL, hvL⟩ := Nat.find_spec hsome
  have hmin (M : Submodule ℝ E) (hM : ∀ᵐ t ∂μ, v t ∈ M) :
      Module.finrank ℝ L ≤ Module.finrank ℝ M :=
    hL.symm ▸ Nat.find_min' hsome ⟨M, rfl, hM⟩
  let g (t : α) : L := L.orthogonalProjectionOnto (v t)
  have hgi : Integrable g μ := L.orthogonalProjectionOnto.integrable_comp hv
  have hg0 : ∫ t, g t ∂μ = 0 := by
    change (∫ t, L.orthogonalProjectionOnto (v t) ∂μ) = 0
    rw [L.orthogonalProjectionOnto.integral_comp_comm hv, hv0, map_zero]
  have hgv : ∀ᵐ t ∂μ, (g t : E) = v t := hvL.mono fun _ ht =>
    L.starProjection_eq_self_iff.mpr ht
  let C : Set L := {x | c + (x : E) ∈ S}
  have hC : Convex ℝ C := (hS.translate_preimage_right c).linear_preimage L.subtype
  have hgC : ∀ᵐ t ∂μ, g t ∈ C := by
    filter_upwards [hfS, hgv] with t ht hgt
    change c + (g t : E) ∈ S
    rw [hgt, show c + v t = f t by dsimp only [v]; abel]
    exact ht
  have hCne : C.Nonempty := by obtain ⟨t, ht⟩ := hgC.exists; exact ⟨g t, ht⟩
  have h0 : (0 : L) ∈ C := by
    by_contra hn
    obtain ⟨ℓ, hℓ, y, hy, hlt⟩ := ConvexAnalysis.exists_lt_of_notMem_relint hC hCne
      (fun h => hn (intrinsicInterior_subset h))
    have hℓ0 : ℓ ≠ 0 := by
      intro h
      simp [h] at hlt
    let q : L →L[ℝ] ℝ := -ℓ
    have hq : Integrable (fun t => q (g t)) μ := q.integrable_comp hgi
    have hqNonneg : 0 ≤ᵐ[μ] (fun t => q (g t)) := hgC.mono fun t ht => by
      change 0 ≤ -(ℓ (g t))
      simpa only [map_zero, neg_nonneg] using hℓ (g t) ht
    have hq0 : (∫ t, q (g t) ∂μ) = 0 := by
      rw [q.integral_comp_comm hgi, hg0, map_zero]
    have hqae := (integral_eq_zero_iff_of_nonneg_ae hqNonneg hq).mp hq0
    let D := ℓ.ker
    let M := D.map L.subtype
    have hvM : ∀ᵐ t ∂μ, v t ∈ M := by
      filter_upwards [hgv, hqae] with t hgt hqt
      refine ⟨g t, ?_, hgt⟩
      exact neg_eq_zero.mp hqt
    have hD : D < ⊤ := by
      apply lt_top_iff_ne_top.mpr
      intro he
      apply hℓ0
      ext z
      exact show z ∈ D from he.symm ▸ Submodule.mem_top
    have hdim : Module.finrank ℝ D < Module.finrank ℝ L := by
      simpa only [finrank_top] using Submodule.finrank_lt_finrank_of_lt hD
    have hmm := hmin M hvM
    have hMd : Module.finrank ℝ M = Module.finrank ℝ D := Submodule.finrank_map_subtype_eq L D
    rw [hMd] at hmm
    exact (not_le_of_gt hdim) hmm
  simpa [C, c] using h0

end Convex
