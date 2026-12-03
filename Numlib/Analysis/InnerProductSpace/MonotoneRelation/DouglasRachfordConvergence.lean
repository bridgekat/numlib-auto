/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.InnerProductSpace.MonotoneRelation.DouglasRachford
import Numlib.Analysis.InnerProductSpace.MonotoneRelation.Proximal

/-!
# Convergence of inexact Douglas–Rachford splitting

The errors in the two resolvent evaluations give a summable error in
the auxiliary resolvent. The inexact proximal theorem gives convergence
of the states and the second resolvent maps the limit to a zero of the sum.
-/

open Filter Set
open scoped Topology

namespace ConvexAnalysis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {A B : SetRel E E} {c : ℝ}

omit [FiniteDimensional ℝ E] in
/-- The inexact Douglas–Rachford update has error bounded by three times the
second resolvent's error plus the first resolvent's error. -/
theorem norm_sub_douglasRachfordStep_le {JA JB : E → E}
    (hA : LipschitzWith 1 JA) {x u v : E} {e₁ e₂ : ℝ}
    (h₁ : ‖u - JB x‖ ≤ e₁) (h₂ : ‖v - JA ((2 : ℝ) • u - x)‖ ≤ e₂) :
    ‖v + x - u - douglasRachfordStep JA JB x‖ ≤ 3 * e₁ + e₂ := by
  have hp := (lipschitzWith_iff_dist_le_mul.mp hA) ((2 : ℝ) • u - x) ((2 : ℝ) • JB x - x)
  simp only [NNReal.coe_one, one_mul, dist_eq_norm] at hp
  rw [show (2 : ℝ) • u - x - ((2 : ℝ) • JB x - x) = (2 : ℝ) • (u - JB x) by
    simp only [smul_sub]
    abel, norm_smul, Real.norm_ofNat] at hp
  have h₂' : ‖v - JA ((2 : ℝ) • JB x - x)‖ ≤ e₂ + 2 * e₁ := by
    calc
      _ = ‖(v - JA ((2 : ℝ) • u - x)) +
            (JA ((2 : ℝ) • u - x) - JA ((2 : ℝ) • JB x - x))‖ := by
        rw [sub_add_sub_cancel]
      _ ≤ ‖v - JA ((2 : ℝ) • u - x)‖ +
            ‖JA ((2 : ℝ) • u - x) - JA ((2 : ℝ) • JB x - x)‖ := norm_add_le _ _
      _ ≤ e₂ + 2 * e₁ := add_le_add h₂ (hp.trans (by linarith only [h₁]))
  rw [douglasRachfordStep, show v + x - u - (JA ((2 : ℝ) • JB x - x) + x - JB x) =
    (v - JA ((2 : ℝ) • JB x - x)) - (u - JB x) by abel]
  linarith only [norm_sub_le (v - JA ((2 : ℝ) • JB x - x)) (u - JB x), h₂', h₁]

/-- The relaxed inexact Douglas–Rachford recurrence converges when the sum
has a zero, the resolvent errors are summable and the relaxation factors
are uniformly inside the interval `(0, 2)`. -/
theorem tendsto_douglasRachford_of_inexact
    (hA : IsMaximalMonotoneRel (innerₗ E) A) (hB : IsMaximalMonotoneRel (innerₗ E) B)
    (hc : 0 < c) {x u v : ℕ → E} {ρ e₁ e₂ : ℕ → ℝ}
    {rm rM : ℝ} (hrm : 0 < rm) (hrM : rM < 2) (hρ : ∀ k, ρ k ∈ Icc rm rM)
    (he₁ : Summable e₁) (he₂ : Summable e₂)
    (hu : ∀ k, ‖u k - hB.resolvent hc (x k)‖ ≤ e₁ k)
    (hv : ∀ k, ‖v k - hA.resolvent hc ((2 : ℝ) • u k - x k)‖ ≤ e₂ k)
    (hstep : ∀ k, x (k + 1) = (1 - ρ k) • x k + ρ k • (v k + x k - u k))
    (hne : ∃ a : E, (a, 0) ∈ pointwiseSumRel A B) :
    ∃ a : E, (a, 0) ∈ douglasRachfordRel A B c ∧ Tendsto x atTop (𝓝 a) ∧
      (hB.resolvent hc a, 0) ∈ pointwiseSumRel A B ∧
      Tendsto u atTop (𝓝 (hB.resolvent hc a)) := by
  let M := douglasRachfordRel A B c
  let y (k : ℕ) := douglasRachfordStep (hA.resolvent hc) (hB.resolvent hc) (x k)
  let w (k : ℕ) := v k + x k - u k
  let e (k : ℕ) := 3 * e₁ k + e₂ k
  have hsum : Summable e := (he₁.mul_left 3).add he₂
  have hnon (k : ℕ) : 0 ≤ e k := by
    dsimp [e]
    linarith only [(norm_nonneg _).trans (hu k), (norm_nonneg _).trans (hv k)]
  have h : IsInexactProximalIteration M (fun _ ↦ 1) ρ e x y w := by
    intro k
    refine ⟨(mem_resolventRel_douglasRachfordRel_iff hA hB hc _ _).mpr rfl, ?_, hstep k⟩
    exact norm_sub_douglasRachfordStep_le (hA.lipschitzWith_resolvent hc) (hu k) (hv k)
  have hM : IsMaximalMonotoneRel (innerₗ E) M :=
    isMaximalMonotoneRel_douglasRachfordRel hA hB hc
  obtain ⟨a, ha⟩ := hne
  obtain ⟨b, hbA, hbB⟩ := (zero_mem_pointwiseSumRel_iff a).mp ha
  have hzero : (a + c • b, 0) ∈ M :=
    (zero_mem_douglasRachfordRel_iff hc _).mpr ⟨a, b, hbB, hbA, rfl⟩
  obtain ⟨a', ha', hlim⟩ := h.tendsto_mem_zero hM zero_lt_one hrm hrM
    (fun _ ↦ le_rfl) hρ hsum hnon ⟨a + c • b, hzero⟩
  refine ⟨a', ha', hlim, hB.zero_mem_sum_of_zero_mem_douglasRachfordRel hc ha', ?_⟩
  have hlimB := (hB.lipschitzWith_resolvent hc).continuous.continuousAt.tendsto.comp hlim
  have herr : Tendsto (fun k ↦ u k - hB.resolvent hc (x k)) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero
      (fun _ ↦ norm_nonneg _) hu he₁.tendsto_atTop_zero)
  have hlim' := herr.add hlimB
  simpa only [Function.comp_apply, sub_add_cancel, zero_add] using hlim'

end ConvexAnalysis
