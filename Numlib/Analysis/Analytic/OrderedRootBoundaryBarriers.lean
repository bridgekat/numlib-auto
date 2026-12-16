/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Topology.Instances.Sign
import Numlib.Analysis.Analytic.AnalyticBoundaryBarrier
import Numlib.Analysis.Analytic.CenteredPolynomials

/-!
# Analytic boundary barriers for ordered-root cells
-/

open Filter Polynomial Set SignType
open scoped Topology

namespace RealAnalyticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Vertical cells of continuous ordered roots inherit an analytic boundary
barrier from their base. Equality cells use the base barrier. Strict cells
multiply it by the square of the monic polynomial evaluated at the vertical
coordinate. -/
theorem HasAnalyticBoundaryBarrier.vertical_monic_root_comparison_cell
    {T S : Set E} (hS : HasAnalyticBoundaryBarrier S) (hT : IsClosed T) (hST : S ⊆ T)
    (d : ℕ) {a : ℕ → E → ℝ} (ha : ∀ j < d, AnalyticOnNhd ℝ (a j) T)
    {n : ℕ} {b : E → Fin n → ℝ} (hb : ContinuousOn b S)
    (hroots : ∀ x ∈ S, StrictMono (b x) ∧
      range (b x) = ((monicWithLowerCoefficients d (a · x)).roots.toFinset : Set ℝ))
    (σ : Fin n → SignType) :
    HasAnalyticBoundaryBarrier {z : E × ℝ | z.1 ∈ S ∧ ∀ i, sign (z.2 - b z.1 i) = σ i} := by
  obtain ⟨g, hg, hpos, hzero⟩ := hS
  let δ (z : E × ℝ) (i : Fin n) := z.2 - b z.1 i
  let C : Set (E × ℝ) := {z | z.1 ∈ S ∧ ∀ i, sign (δ z i) = σ i}
  change HasAnalyticBoundaryBarrier C
  let A : Set (E × ℝ) := Prod.fst ⁻¹' S
  have hCA : C ⊆ A := fun _ hz => hz.1
  have hproj : MapsTo (Prod.fst : E × ℝ → E) (closure C) (closure S) :=
    closure_minimal (hCA.trans (preimage_mono subset_closure))
      (isClosed_closure.preimage continuous_fst)
  have hgC : AnalyticOnNhd ℝ (fun z : E × ℝ => g z.1) (closure C) :=
    hg.comp analyticOnNhd_fst hproj
  have hcont (i : Fin n) : ContinuousOn (fun z : E × ℝ => δ z i) A :=
    continuous_snd.continuousOn.sub
      (((continuous_apply i).comp_continuousOn hb).comp continuous_fst.continuousOn
        fun _ hz => hz)
  have hsgn (z : E × ℝ) (hz : z ∈ closure C) (hzS : z.1 ∈ S) (i : Fin n)
      (hnz : δ z i ≠ 0) : sign (δ z i) = σ i := by
    let : NeBot (𝓝[C] z) := mem_closure_iff_nhdsWithin_neBot.mp hz
    have hδ : ContinuousWithinAt (fun w : E × ℝ => δ w i) C z :=
      (hcont i z hzS).mono hCA
    have hsign : ContinuousWithinAt (fun w : E × ℝ => sign (δ w i)) C z :=
      (continuousAt_sign_of_ne_zero hnz).comp_continuousWithinAt_of_eq hδ rfl
    exact isClosed_singleton.mem_of_tendsto hsign.tendsto
      ((eventually_mem_nhdsWithin (a := z) (s := C)).mono fun w hw => hw.2 i)
  by_cases hEq : ∃ i, σ i = 0
  · obtain ⟨i, hi⟩ := hEq
    refine ⟨fun z => g z.1, hgC, fun z hz => hpos z.1 hz.1, ?_⟩
    rintro z ⟨hz, hnot⟩
    apply hzero z.1 ⟨hproj hz, ?_⟩
    intro hzS
    apply hnot
    let : NeBot (𝓝[C] z) := mem_closure_iff_nhdsWithin_neBot.mp hz
    have hz0 : δ z i = 0 := isClosed_singleton.mem_of_tendsto
      ((hcont i z hzS).mono hCA).tendsto
      ((eventually_mem_nhdsWithin (a := z) (s := C)).mono fun w hw =>
        sign_eq_zero_iff.mp ((hw.2 i).trans hi))
    refine ⟨hzS, fun j => ?_⟩
    by_cases hji : j = i
    · subst j
      exact (sign_eq_zero_iff.mpr hz0).trans hi.symm
    · refine hsgn z hz hzS j fun hzj => hji ((hroots z.1 hzS).1.injective ?_)
      exact (sub_eq_zero.mp hzj).symm.trans (sub_eq_zero.mp hz0)
  · let p (z : E × ℝ) : ℝ := (monicWithLowerCoefficients d (a · z.1)).eval z.2
    have hp : AnalyticOnNhd ℝ p (closure C) := by
      simp only [p, eval_monicWithLowerCoefficients]
      refine (analyticOnNhd_snd.pow d).fun_add (Finset.analyticOnNhd_fun_sum _ fun j hj => ?_)
      exact ((ha j (Finset.mem_range.mp hj)).comp analyticOnNhd_fst
        (fun z hz => closure_minimal hST hT (hproj hz))).mul (analyticOnNhd_snd.pow j)
    have hpzero (z : E × ℝ) (hzS : z.1 ∈ S) : p z = 0 ↔ ∃ i, δ z i = 0 := by
      have hr : z.2 ∈ ((monicWithLowerCoefficients d (a · z.1)).roots.toFinset : Set ℝ) ↔
          p z = 0 :=
        Multiset.mem_toFinset.trans (Polynomial.mem_roots
          (monic_monicWithLowerCoefficients _ _).ne_zero)
      rw [← hr, ← (hroots z.1 hzS).2]
      simp only [mem_range, δ, sub_eq_zero, eq_comm]
    refine ⟨fun z => g z.1 * p z ^ 2, hgC.mul (hp.pow 2), ?_, ?_⟩
    · intro z hz
      refine mul_pos (hpos z.1 hz.1) (sq_pos_of_ne_zero fun h => ?_)
      obtain ⟨i, hz0⟩ := (hpzero z hz.1).mp h
      exact hEq ⟨i, (hz.2 i).symm.trans (sign_eq_zero_iff.mpr hz0)⟩
    · rintro z ⟨hz, hnot⟩
      change g z.1 * p z ^ 2 = 0
      by_cases hzS : z.1 ∈ S
      · have hpz : p z = 0 := by
          by_contra hpz
          exact hnot ⟨hzS, fun i => hsgn z hz hzS i
            (fun hz0 => hpz ((hpzero z hzS).mpr ⟨i, hz0⟩))⟩
        simp [hpz]
      · rw [hzero z.1 ⟨hproj hz, hzS⟩, zero_mul]

end RealAnalyticGeometry
