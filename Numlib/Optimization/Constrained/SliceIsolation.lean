/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Topology.Sequences
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Isolation of feasible coordinates on nearby slices
-/

open Asymptotics Filter Metric Set
open scoped Topology

namespace Constrained

variable {U V ι : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- If the linearized equality and inequality system in the first coordinate
has only the zero direction, nearby points on a common slice cannot satisfy
the same comparisons with the point whose first coordinate is zero. -/
theorem eventually_fst_eq_zero_of_compared_values (f : ι → U × V → ℝ)
    (S T : Set ι) (hf : ∀ i, ContDiffAt ℝ 1 (f i) (0, 0))
    (hzero : ∀ u : U, (∀ i ∈ S, fderiv ℝ (f i) (0, 0) (u, 0) = 0) →
      (∀ i ∈ T, fderiv ℝ (f i) (0, 0) (u, 0) ≤ 0) → u = 0) :
    ∀ᶠ w : U × V in 𝓝 (0, 0),
      (∀ i ∈ S, f i w = f i (0, w.2)) →
      (∀ i ∈ T, f i w ≤ f i (0, w.2)) → w.1 = 0 := by
  classical
  by_contra! h
  obtain ⟨w, hw, hbad⟩ := exists_seq_forall_of_frequently h
  let u (n : ℕ) := (w n).1
  let v (n : ℕ) := (w n).2
  let a (n : ℕ) : U := ‖u n‖⁻¹ • u n
  have hu (n : ℕ) : u n ≠ 0 := (hbad n).2.2
  have han (n : ℕ) : ‖a n‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hu n))]
  obtain ⟨t, ht, φ, hφ, ha⟩ := (isCompact_sphere (0 : U) 1).isSeqCompact.subseq_of_frequently_in
    (x := a) (Frequently.of_forall fun n => by simpa only [mem_sphere, dist_zero_right] using han n)
  have htn : ‖t‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using ht
  have hlim (i : ι) : Tendsto (fun n => (f i (w (φ n)) - f i (0, v (φ n))) /
      ‖u (φ n)‖) atTop (𝓝 (fderiv ℝ (f i) (0, 0) (t, 0))) := by
    let D := fderiv ℝ (f i) (0, 0)
    let p (n : ℕ) : (U × V) × (U × V) := (w (φ n), (0, v (φ n)))
    have hT : Tendsto p atTop (𝓝 ((0, 0), (0, 0))) := by
      have hp := hw.comp hφ.tendsto_atTop
      exact hp.prodMk_nhds (tendsto_const_nhds.prodMk_nhds (continuous_snd.tendsto _ |>.comp hp))
    have hs₀ : (fun p : (U × V) × (U × V) => f i p.1 - f i p.2 - D (p.1 - p.2))
        =o[𝓝 ((0, 0), (0, 0))] fun p => p.1 - p.2 :=
      ((hf i).hasStrictFDerivAt_fderiv one_ne_zero).isLittleO
    have hs := hs₀.comp_tendsto (k := p) hT
    have hrat : Tendsto (fun n =>
        (f i (w (φ n)) - f i (0, v (φ n)) - D (u (φ n), 0)) / ‖u (φ n)‖)
        atTop (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      have hh := hs.norm_norm.tendsto_div_nhds_zero
      have he (n : ℕ) : (p n).1 - (p n).2 = (u (φ n), (0 : V)) :=
        Prod.ext (sub_zero _) (sub_self _)
      simpa only [Function.comp_apply, he, Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _),
        norm_div, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), p] using hh
    have hL := (D.continuous.tendsto (t, 0)).comp
      (ha.prodMk_nhds (tendsto_const_nhds (x := (0 : V))))
    have hsum := hrat.add hL
    rw [zero_add] at hsum
    refine hsum.congr' (Eventually.of_forall fun n => ?_)
    have he : D (a (φ n), 0) = D (u (φ n), 0) / ‖u (φ n)‖ := by
      rw [show (a (φ n), (0 : V)) = ‖u (φ n)‖⁻¹ • (u (φ n), (0 : V)) by simp [a],
        map_smul, smul_eq_mul, div_eq_inv_mul]
    simp only [Function.comp_apply]
    rw [he]
    ring
  have he (i : ι) (hi : i ∈ S) : fderiv ℝ (f i) (0, 0) (t, 0) = 0 := by
    apply tendsto_nhds_unique_of_eventuallyEq (hlim i)
      (tendsto_const_nhds (x := (0 : ℝ)))
    exact Eventually.of_forall fun n => by
      change (f i (w (φ n)) - f i (0, v (φ n))) / ‖u (φ n)‖ = 0
      rw [(hbad (φ n)).1 i hi]
      simp only [v, sub_self, zero_div]
  have hle (i : ι) (hi : i ∈ T) : fderiv ℝ (f i) (0, 0) (t, 0) ≤ 0 :=
    isClosed_Iic.mem_of_tendsto (hlim i) (Eventually.of_forall fun n =>
      div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ((hbad (φ n)).2.1 i hi)) (norm_nonneg _))
  have hz := hzero t he hle
  rw [hz, norm_zero] at htn
  norm_num at htn

end Constrained
