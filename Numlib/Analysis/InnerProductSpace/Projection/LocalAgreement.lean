/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.InnerProductSpace.Projection.Convex

/-!
# Local agreement of metric projections onto convex sets
-/

open Filter InnerProductSpace Set
open scoped RealInnerProductSpace Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Closed convex sets that agree near a projected point have the same
projector near the corresponding input. -/
theorem bestApprox_eventuallyEq_of_eventually_mem_iff {K Q : Set E} {z : E}
    (hKne : K.Nonempty) (hKcl : IsClosed K) (hKcv : Convex ℝ K)
    (hQcl : IsClosed Q) (hQcv : Convex ℝ Q)
    (hlocal : ∀ᶠ p in 𝓝 (bestApprox K z), p ∈ K ↔ p ∈ Q) :
    bestApprox K =ᶠ[𝓝 z] bestApprox Q := by
  let U : Set E := {p | p ∈ K ↔ p ∈ Q}
  have hU : U ∈ 𝓝 (bestApprox K z) := hlocal
  have hQne : Q.Nonempty :=
    ⟨bestApprox K z, hlocal.self_of_nhds.mp (bestApprox_mem hKne hKcl hKcv z)⟩
  have hP := (lipschitzWith_bestApprox hKne hKcl hKcv).continuous.continuousAt (x := z)
  filter_upwards [hP.eventually (interior_mem_nhds.mpr hU)] with y hy
  let p := bestApprox K y
  have hpK : p ∈ K := bestApprox_mem hKne hKcl hKcv y
  have hpQ : p ∈ Q := (interior_subset hy : p ∈ K ↔ p ∈ Q).mp hpK
  apply Eq.symm
  refine (bestApprox_eq_iff hQne hQcl hQcv).mpr ⟨hpQ, fun v hv => ?_⟩
  let c (t : ℝ) : E := (1 - t) • p + t • v
  have hc : ContinuousAt c 0 := by fun_prop
  have hc0 : c 0 = p := by simp [c]
  have hlim : Tendsto c (𝓝[>] (0 : ℝ)) (𝓝 p) := by
    simpa only [hc0] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hUP : ∀ᶠ t in 𝓝[>] (0 : ℝ), c t ∈ U :=
    hlim.eventually (Filter.Eventually.mono (isOpen_interior.mem_nhds hy)
      fun _ h => interior_subset h)
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  have hlt : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t < 1 :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)
  obtain ⟨t, htU, htpos, htlt⟩ := (hUP.and (hpos.and hlt)).exists
  have htQ : c t ∈ Q := hQcv hpQ hv (sub_nonneg.mpr htlt.le) htpos.le (sub_add_cancel 1 t)
  have htK : c t ∈ K := (show c t ∈ K ↔ c t ∈ Q from htU).mpr htQ
  have hnormal := inner_sub_bestApprox_le_zero hKne hKcl hKcv y (c t) htK
  change ⟪y - p, c t - p⟫ ≤ 0 at hnormal
  have he : c t - p = t • (v - p) := by
    simp only [c, sub_smul, one_smul, smul_sub]
    abel
  rw [he, real_inner_smul_right] at hnormal
  exact nonpos_of_mul_nonpos_right hnormal htpos
