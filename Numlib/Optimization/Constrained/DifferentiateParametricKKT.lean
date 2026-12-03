/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Calculus.FDeriv.Bouligand
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Directional differentiation of a KKT trajectory
-/

open ContinuousLinearMap Filter Set Topology

namespace Constrained

private theorem tendsto_right_slope {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {v : E} (h : HasDerivWithinAt f v (Ici 0) 0) :
    Tendsto (fun t : ℝ => t⁻¹ • (f t - f 0)) (𝓝[>] 0) (𝓝 v) := by
  have h' : HasRightLineDerivAt f v 0 1 := by
    simpa [HasRightLineDerivAt] using h
  simpa [rightLineSlope] using hasRightLineDerivAt_iff_tendsto.mp h'

private theorem eq_zero_of_eventually_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {v : E} (h : HasDerivWithinAt f v (Ici 0) 0) (h₀ : f 0 = 0)
    (he : ∀ᶠ t in 𝓝[>] (0 : ℝ), f t = 0) : v = 0 := by
  apply tendsto_nhds_unique (tendsto_right_slope h)
  apply tendsto_const_nhds.congr'
  filter_upwards [he] with t ht
  rw [ht, h₀, sub_self, smul_zero]

variable {ι Q E : Type*} [Fintype ι]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [NormedAddCommGroup E] [NormedSpace ℝ E]

set_option maxHeartbeats 700000 in
-- The stationarity equation uses the finite product rule, and the complementarity cases use right limits.
/-- The right derivative of a trajectory of stationary complementary pairs
satisfies the linearized stationarity equation and the active-set
complementarity conditions. -/
theorem derivative_parametric_kkt_conditions
    {F : Q → E} {a : ι → Q → E} {g : ι → Q → ℝ}
    {q : ℝ → Q} {l : ι → ℝ → ℝ} {d : Q} {μ : ι → ℝ}
    (hq : HasDerivWithinAt q d (Ici 0) 0)
    (hl : ∀ i, HasDerivWithinAt (l i) (μ i) (Ici 0) 0)
    (hF : DifferentiableAt ℝ F (q 0)) (ha : ∀ i, DifferentiableAt ℝ (a i) (q 0))
    (hg : ∀ i, DifferentiableAt ℝ (g i) (q 0))
    (hbase : (∀ i, 0 ≤ l i 0 ∧ g i (q 0) ≤ 0 ∧ l i 0 * g i (q 0) = 0) ∧
      F (q 0) + ∑ i, l i 0 • a i (q 0) = 0)
    (he : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      (∀ i, 0 ≤ l i t ∧ g i (q t) ≤ 0 ∧ l i t * g i (q t) = 0) ∧
      F (q t) + ∑ i, l i t • a i (q t) = 0) :
    let b := fun i => fderiv ℝ (g i) (q 0) d
    (fderiv ℝ (fun z => F z + ∑ i, l i 0 • a i z) (q 0) d +
      ∑ i, μ i • a i (q 0) = 0) ∧
    (∀ i, 0 < l i 0 → b i = 0) ∧
    (∀ i, l i 0 = 0 → g i (q 0) = 0 → 0 ≤ μ i ∧ b i ≤ 0 ∧ μ i * b i = 0) ∧
    (∀ i, g i (q 0) < 0 → μ i = 0) := by
  dsimp only
  have hgd (i : ι) : HasDerivWithinAt (g i ∘ q) (fderiv ℝ (g i) (q 0) d) (Ici 0) 0 :=
    (hg i).hasFDerivAt.comp_hasDerivWithinAt 0 hq
  have had (i : ι) := (ha i).hasFDerivAt.comp_hasDerivWithinAt 0 hq
  have hFd := hF.hasFDerivAt.comp_hasDerivWithinAt 0 hq
  have hsum := HasDerivWithinAt.fun_sum (u := Finset.univ) fun i _ => (hl i).smul (had i)
  have hD : HasDerivWithinAt (fun t => F (q t) + ∑ i, l i t • a i (q t))
      (fderiv ℝ F (q 0) d +
        ∑ i, (l i 0 • fderiv ℝ (a i) (q 0) d + μ i • a i (q 0))) (Ici 0) 0 := hFd.add hsum
  have hstat := eq_zero_of_eventually_zero hD hbase.2 (he.mono fun _ ht => ht.2)
  have hL : HasFDerivAt (fun z => F z + ∑ i, l i 0 • a i z)
      (fderiv ℝ F (q 0) + ∑ i, l i 0 • fderiv ℝ (a i) (q 0)) (q 0) :=
    hF.hasFDerivAt.add (HasFDerivAt.fun_sum (u := Finset.univ) fun i _ =>
      (ha i).hasFDerivAt.const_smul (l i 0))
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hL.fderiv]
    simpa only [add_apply, sum_apply, smul_apply,
      Finset.sum_add_distrib, add_assoc] using hstat
  · intro i hi
    have hd := (hl i).mul (hgd i)
    have hz := eq_zero_of_eventually_zero hd (hbase.1 i).2.2 (he.mono fun _ ht => (ht.1 i).2.2)
    have hgi : g i (q 0) = 0 := (mul_eq_zero.mp (hbase.1 i).2.2).resolve_left hi.ne'
    change μ i * g i (q 0) + l i 0 * fderiv ℝ (g i) (q 0) d = 0 at hz
    rw [hgi, mul_zero, zero_add] at hz
    exact (mul_eq_zero.mp hz).resolve_left hi.ne'
  · intro i hl0 hg0
    have hl' := tendsto_right_slope (hl i)
    have hg' := tendsto_right_slope (hgd i)
    have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
    refine ⟨ge_of_tendsto hl' (by
      filter_upwards [he, hp] with t ht hpos
      simpa [hl0, smul_eq_mul] using mul_nonneg (inv_nonneg.mpr hpos.le) (ht.1 i).1),
      le_of_tendsto hg' (by
        filter_upwards [he, hp] with t ht hpos
        simpa [hg0, Function.comp_apply, smul_eq_mul] using
          mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hpos.le) (ht.1 i).2.1), ?_⟩
    refine tendsto_nhds_unique (hl'.mul hg') (b := (0 : ℝ)) ?_
    apply tendsto_const_nhds.congr'
    filter_upwards [he] with t ht
    simp only [hl0, hg0, Function.comp_apply, sub_zero, smul_eq_mul]
    rw [mul_mul_mul_comm, (ht.1 i).2.2, mul_zero]
  · intro i hi
    have hd := (hl i).mul (hgd i)
    have hz := eq_zero_of_eventually_zero hd (hbase.1 i).2.2 (he.mono fun _ ht => (ht.1 i).2.2)
    have hl0 : l i 0 = 0 := (mul_eq_zero.mp (hbase.1 i).2.2).resolve_right hi.ne
    change μ i * g i (q 0) + l i 0 * fderiv ℝ (g i) (q 0) d = 0 at hz
    rw [hl0, zero_mul, add_zero] at hz
    exact (mul_eq_zero.mp hz).resolve_right hi.ne

end Constrained
