/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Convex.Extremum.ErrorBound
import Numlib.Analysis.Convex.Recession.Cone

/-!
# Global error bounds from compact bounds

A continuous convex nonnegative residual with a bounded nonempty zero set
has bounded sublevels. This allows compact-set error bounds to globalize.
-/

open Bornology ConvexAnalysis Filter Metric Set
open scoped Topology

namespace ErrorBound

variable {E : Type*} [NormedAddCommGroup E] {S : Set E} {r : E → ℝ}

/-- A continuous convex nonnegative function with a bounded nonempty
zero set has bounded sublevels. -/
theorem isBounded_sublevel_of_bounded_zeroSet [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hne : S.Nonempty) (hS : IsBounded S)
    (hr : IsResidual r S) (hcont : Continuous r) (hcv : ConvexOn ℝ univ r)
    (ε : ℝ) : IsBounded {x | r x ≤ ε} := by
  by_cases hε : 0 ≤ ε
  · let U := {x | r x ≤ ε}
    have hU : Convex ℝ U := by simpa [U] using hcv.convex_le ε
    have hUcl : IsClosed U := isClosed_le hcont continuous_const
    have hUS : S ⊆ U := by
      intro x hx
      change r x ≤ ε
      rwa [(hr.2 x).mpr hx]
    have hrec : recessionCone U ⊆ recessionCone S := by
      intro d hd x hx t ht
      have hzero : r x = 0 := (hr.2 x).mpr hx
      apply (hr.2 (x + t • d)).mp
      refine le_antisymm ?_ (hr.1 _)
      have hlim : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹ * ε) atTop (𝓝 0) := by
        simpa only [zero_mul] using tendsto_inv_nat_add_one_atTop_nhds_zero.mul_const ε
      apply ge_of_tendsto hlim
      refine Eventually.of_forall fun k ↦ ?_
      let q : ℝ := (k : ℝ) + 1
      have hq : 0 < q := by dsimp only [q]; positivity
      have hq₁ : 1 ≤ q := by dsimp only [q]; exact le_add_of_nonneg_left (Nat.cast_nonneg k)
      have hb : r (x + (q * t) • d) ≤ ε := hd x (hUS hx) _ (mul_nonneg hq.le ht)
      have ha : 0 ≤ 1 - q⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ hq₁)
      have he : (1 - q⁻¹) • x + q⁻¹ • (x + (q * t) • d) = x + t • d := by
        rw [smul_add, smul_smul, ← add_assoc, ← add_smul, sub_add_cancel, one_smul,
          ← mul_assoc, inv_mul_cancel₀ hq.ne', one_mul]
      have h := hcv.2 (mem_univ x) (mem_univ (x + (q * t) • d)) ha
        (inv_nonneg.mpr hq.le) (sub_add_cancel 1 q⁻¹)
      rw [he, hzero, smul_eq_mul, smul_eq_mul, mul_zero, zero_add] at h
      exact h.trans (mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hq.le))
    have hSconv : Convex ℝ S := by
      have he : S = {x | r x ≤ 0} := Set.ext fun x ↦ (hr.2 x).symm.trans
        ⟨fun hx ↦ hx.le, fun hx ↦ le_antisymm hx (hr.1 x)⟩
      rw [he]
      simpa using hcv.convex_le 0
    have hScl : IsClosed S := by
      have he : S = r ⁻¹' {0} := Set.ext fun x ↦ (hr.2 x).symm
      rw [he]
      exact isClosed_singleton.preimage hcont
    have hSrec := (isBounded_iff_recessionCone_eq_zero hSconv hScl hne).mp hS
    refine (isBounded_iff_recessionCone_eq_zero hU hUcl (hne.mono hUS)).mpr ?_
    exact subset_antisymm (hSrec ▸ hrec) (singleton_subset_iff.mpr (zero_mem_recessionCone U))
  · have hempty : {x | r x ≤ ε} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ hε ((hr.1 x).trans hx)
    rw [hempty]
    exact isBounded_empty

/-- Compact-set power bounds for a continuous convex residual with a
bounded nonempty zero set give a global linear-plus-power bound. -/
theorem global_of_compact_bounds_of_convexOn [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (hne : S.Nonempty) (hS : IsBounded S)
    (hr : IsResidual r S) (hcont : Continuous r) (hcv : ConvexOn ℝ univ r)
    (hlocal : ∀ T : Set E, IsCompact T → ∃ c > (0 : ℝ), ∃ γ > (0 : ℝ),
      ∀ x ∈ T, infDist x S ≤ c * r x ^ γ) :
    ∃ C > (0 : ℝ), ∃ γ > (0 : ℝ), ∀ x, infDist x S ≤ C * (r x + r x ^ γ) := by
  let _ := FiniteDimensional.completeSpace ℝ E
  let T := {x | r x ≤ 1}
  have hT : IsCompact T := Metric.isCompact_of_isClosed_isBounded
    (isClosed_le hcont continuous_const)
    (isBounded_sublevel_of_bounded_zeroSet hne hS hr hcont hcv 1)
  obtain ⟨c, hc, γ, hγ, hb⟩ := hlocal T hT
  have hScl : IsClosed S := by
    have he : S = r ⁻¹' {0} := Set.ext fun x ↦ (hr.2 x).symm
    rw [he]
    exact isClosed_singleton.preimage hcont
  obtain ⟨C, hC, hglob⟩ := global_of_small_residual_of_convexOn hne hScl hr hcv hc
    zero_lt_one hγ.le (fun x hx ↦ (hb x hx).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (hr.1 x)) hc.le))
  exact ⟨C, hC, γ, hγ, hglob⟩

end ErrorBound
