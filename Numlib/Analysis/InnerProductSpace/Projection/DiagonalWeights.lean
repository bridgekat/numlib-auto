/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Riesz representatives under positive diagonal weights

On a subspace of a finite-dimensional Euclidean coordinate space, the norm of the Riesz
representative of a fixed linear functional in any positive diagonal inner product is at
most a fixed constant times the functional evaluated at that representative. The constant
is uniform over the positive diagonal weights.
-/

open Filter Set Topology

namespace Submodule

/-- The Riesz representative $d$ of a fixed functional $f$ on a Euclidean coordinate
subspace under arbitrary positive diagonal weights satisfies $\|d\|\le M f(d)$
for a single constant $M$ independent of the weights. -/
theorem exists_norm_le_mul_of_positive_diagonal_representation {ι : Type*} [Fintype ι]
    (U : Submodule ℝ (EuclideanSpace ℝ ι)) (f : EuclideanSpace ℝ ι →ₗ[ℝ] ℝ) :
    ∃ M : ℝ, 0 < M ∧ ∀ (d : EuclideanSpace ℝ ι) (w : ι → ℝ),
      d ∈ U → (∀ i, 0 < w i) →
      (∀ v ∈ U, f v = ∑ i, w i * d i * v i) →
      ‖d‖ ≤ M * f d := by
  classical
  by_contra! hn
  choose d w hd hw hrep hfail using fun k : ℕ => hn ((k : ℝ) + 1) (by positivity)
  have hf₀ (k : ℕ) : 0 ≤ f (d k) := by
    rw [hrep k (d k) (hd k)]
    exact Finset.sum_nonneg fun i _ => by
      rw [mul_assoc]
      exact mul_nonneg (hw k i).le (mul_self_nonneg _)
  have hnorm (k : ℕ) : 0 < ‖d k‖ :=
    (mul_nonneg (by positivity) (hf₀ k)).trans_lt (hfail k)
  let u : ℕ → EuclideanSpace ℝ ι := fun k => ‖d k‖⁻¹ • d k
  have huU (k : ℕ) : u k ∈ U := U.smul_mem _ (hd k)
  have hu (k : ℕ) : ‖u k‖ = 1 := by
    simp only [u, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hnorm k)),
      inv_mul_cancel₀ (hnorm k).ne']
  obtain ⟨v, hv, φ, hφ, hvlim⟩ :=
    (isCompact_sphere (0 : EuclideanSpace ℝ ι) 1).tendsto_subseq
      (fun k => mem_sphere_zero_iff_norm.mpr (hu k))
  have hvU : v ∈ U := U.isClosed_of_finiteDimensional.mem_of_tendsto hvlim
    (Eventually.of_forall fun k => huU (φ k))
  have huf (k : ℕ) : f (u k) = f (d k) / ‖d k‖ := by
    simp [u, div_eq_mul_inv, mul_comm]
  have hf_upper (k : ℕ) : f (u k) ≤ 1 / ((k : ℝ) + 1) := by
    rw [huf, div_le_div_iff₀ (hnorm k) (by positivity : 0 < (k : ℝ) + 1), one_mul]
    simpa only [mul_comm] using (hfail k).le
  have hft : Tendsto (fun k => f (u k)) atTop (𝓝 0) := squeeze_zero
    (fun k => by rw [huf]; exact div_nonneg (hf₀ k) (hnorm k).le)
    hf_upper tendsto_one_div_add_atTop_nhds_zero_nat
  have hfv : f v = 0 := tendsto_nhds_unique
    (f.continuous_of_finiteDimensional.continuousAt.tendsto.comp hvlim)
    (hft.comp hφ.tendsto_atTop)
  have hcoord (i : ι) : Tendsto (fun k => u (φ k) i) atTop (𝓝 (v i)) :=
    (PiLp.continuous_apply 2 (fun _ : ι => ℝ) i).continuousAt.tendsto.comp hvlim
  have hweak (i : ι) : ∀ᶠ k in atTop, 0 ≤ d (φ k) i * v i := by
    rcases lt_trichotomy (v i) 0 with hlt | heq | hgt
    · filter_upwards [(hcoord i).eventually (eventually_lt_nhds hlt)] with k hk
      have hs : d (φ k) i < 0 := neg_of_mul_neg_right hk (inv_nonneg.mpr (hnorm _).le)
      exact mul_nonneg_of_nonpos_of_nonpos hs.le hlt.le
    · simp [heq]
    · filter_upwards [(hcoord i).eventually (eventually_gt_nhds hgt)] with k hk
      have hs : 0 < d (φ k) i := pos_of_mul_pos_right hk (inv_nonneg.mpr (hnorm _).le)
      exact mul_nonneg hs.le hgt.le
  have hvne : v ≠ 0 := by
    have hvnorm := mem_sphere_zero_iff_norm.mp hv
    intro hz
    simp [hz] at hvnorm
  have hvi : ∃ i, v i ≠ 0 := by
    contrapose! hvne
    ext i
    exact hvne i
  obtain ⟨j, hj⟩ := hvi
  have hstrict : ∀ᶠ k in atTop, 0 < d (φ k) j * v j := by
    rcases lt_or_gt_of_ne hj with hlt | hgt
    · filter_upwards [(hcoord j).eventually (eventually_lt_nhds hlt)] with k hk
      have hs : d (φ k) j < 0 := neg_of_mul_neg_right hk (inv_nonneg.mpr (hnorm _).le)
      exact mul_pos_of_neg_of_neg hs hlt
    · filter_upwards [(hcoord j).eventually (eventually_gt_nhds hgt)] with k hk
      have hs : 0 < d (φ k) j := pos_of_mul_pos_right hk (inv_nonneg.mpr (hnorm _).le)
      exact mul_pos hs hgt
  have hcontr : ∀ᶠ _ : ℕ in atTop, 0 < f v := by
    have hall : ∀ᶠ k in (atTop : Filter ℕ), ∀ i : ι, 0 ≤ d (φ k) i * v i :=
      Filter.eventually_all.mpr hweak
    filter_upwards [hall, hstrict] with k hk hkj
    rw [hrep (φ k) v hvU]
    simp only [mul_assoc]
    exact Finset.sum_pos' (fun i _ => mul_nonneg (hw _ _).le (hk i))
      ⟨j, Finset.mem_univ _, mul_pos (hw _ _) hkj⟩
  exact (not_lt_of_ge hfv.le) hcontr.exists.choose_spec

end Submodule
