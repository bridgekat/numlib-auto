/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.InnerProductSpace.Projection.Polyhedral
import Numlib.Analysis.InnerProductSpace.Projection.RelaxedMultipliers

/-!
# Projector directions and the projection critical cone
-/

open ConvexAnalysis Filter InnerProductSpace Set Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {K : Set E} {x d v : E}

/-- Any existing right directional derivative of a convex projector lies in
its projection critical cone. -/
theorem HasRightLineDerivAt.mem_projectionCriticalCone
    (hv : HasRightLineDerivAt (bestApprox K) v x d)
    (hne : K.Nonempty) (hcl : IsClosed K) (hK : Convex ℝ K) :
    v ∈ projectionCriticalCone K x := by
  let P := bestApprox K
  let p := P x
  let z (t : ℝ) := x + t • d
  let u (t : ℝ) := rightLineSlope P x t d
  have hz : Continuous z := by fun_prop
  have hP := (lipschitzWith_bestApprox hne hcl hK).continuous
  have hp : p ∈ K := bestApprox_mem hne hcl hK x
  have hlim : Tendsto u (𝓝[>] (0 : ℝ)) (𝓝 v) := hasRightLineDerivAt_iff_tendsto.mp hv
  have hscale {t : ℝ} (ht : 0 < t) : t • u t = P (z t) - p :=
    smul_inv_smul₀ ht.ne' (P (z t) - p)
  obtain ⟨C, hC, htang⟩ := exists_isClosed_pointedCone_eq_posTangentConeAt hK hp
  have hmem : ∀ᶠ t in 𝓝[>] (0 : ℝ), u t ∈ (C : Set E) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have htp : 0 < t := ht
    have htangent : P (z t) - p ∈ C := by
      change P (z t) - p ∈ (C : Set E)
      rw [← htang]
      exact sub_mem_posTangentConeAt_of_segment_subset
        (hK.segment_subset hp (bestApprox_mem hne hcl hK (z t)))
    exact C.smul_mem (inv_nonneg.mpr htp.le) htangent
  have hvC : v ∈ posTangentConeAt K p := by
    rw [htang]
    exact hC.mem_of_tendsto hlim hmem
  have h₁ : ∀ᶠ t in 𝓝[>] (0 : ℝ), inner ℝ (x - p) (u t) ≤ 0 := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have htp : 0 < t := ht
    have h := inner_sub_bestApprox_le_zero hne hcl hK x (P (z t))
      (bestApprox_mem hne hcl hK (z t))
    change inner ℝ (x - p) (P (z t) - p) ≤ 0 at h
    rw [← hscale htp, real_inner_smul_right] at h
    exact nonpos_of_mul_nonpos_right h htp
  have h₂ : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 ≤ inner ℝ (z t - P (z t)) (u t) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have htp : 0 < t := ht
    have h := inner_sub_bestApprox_le_zero hne hcl hK (z t) p hp
    change inner ℝ (z t - P (z t)) (p - P (z t)) ≤ 0 at h
    rw [← neg_sub (P (z t)) p, ← hscale htp, inner_neg_right, real_inner_smul_right,
      neg_nonpos] at h
    exact nonneg_of_mul_nonneg_right h htp
  have hzP : Tendsto (fun t ↦ z t - P (z t)) (𝓝[>] (0 : ℝ)) (𝓝 (x - p)) := by
    have h : Continuous (fun t ↦ z t - P (z t)) := hz.sub (hP.comp hz)
    simpa only [z, p, zero_smul, add_zero] using (h.continuousAt (x := (0 : ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  refine ⟨hvC, ?_⟩
  change inner ℝ v (x - p) = 0
  rw [real_inner_comm]
  exact le_antisymm (le_of_tendsto (tendsto_const_nhds.inner hlim) h₁)
    (le_of_tendsto_of_tendsto tendsto_const_nhds (hzP.inner hlim) h₂)

namespace Constrained

variable {κ : Type*} [Fintype κ] {g : κ → E → ℝ}

omit [Fintype κ] in
/-- The gradient of an active convex inequality is nonpositive on the
positive tangent cone to the feasible set. -/
theorem inner_gradient_nonpos_of_mem_projTangentCone {j : κ}
    (hg : DifferentiableAt ℝ (g j) x) (hcv : ConvexOn ℝ univ (g j))
    (hj : j ∈ activeSet g x) (hv : v ∈ posTangentConeAt (inequalityFeasible g) x) :
    inner ℝ (gradient (g j) x) v ≤ 0 := by
  have h := inner_nonneg_on_posTangentConeAt (v := -gradient (g j) x) (fun y hy ↦ ?_) hv
  · rwa [inner_neg_left, neg_nonneg] at h
  · rw [inner_neg_left, neg_nonneg, inner_gradient_left]
    have h' := le_add_of_hasFDerivAt_of_convexOn isOpen_univ hcv (mem_univ x)
      hg.hasFDerivAt (mem_univ y)
    rw [mem_activeSet.mp hj, zero_add] at h'
    exact h'.trans (hy j)

/-- A strongly active constraint gradient pairs to zero with each critical
direction at the base projection. -/
theorem inner_gradient_eq_zero_of_mem_projectionCriticalCone_of_strong
    (hg : ∀ j, DifferentiableAt ℝ (g j) (bestApprox (inequalityFeasible g) x))
    (hcv : ∀ j, ConvexOn ℝ univ (g j)) {j : κ}
    (hj : j ∈ stronglyActiveProjectionConstraints g x)
    (hv : v ∈ projectionCriticalCone (inequalityFeasible g) x) :
    inner ℝ (gradient (g j) (bestApprox (inequalityFeasible g) x)) v = 0 := by
  classical
  let p := bestApprox (inequalityFeasible g) x
  obtain ⟨l, hl, hlj⟩ := hj
  have hle (i : κ) : l i * inner ℝ (gradient (g i) p) v ≤ 0 := by
    by_cases hi : i ∈ activeSet g p
    · exact mul_nonpos_of_nonneg_of_nonpos (hl.1 i)
        (inner_gradient_nonpos_of_mem_projTangentCone (hg i) (hcv i) hi hv.1)
    · rw [hl.2.1 i hi, zero_mul]
  have hsum : ∑ i, l i * inner ℝ (gradient (g i) p) v = 0 := by
    have h : inner ℝ v (x - p) = 0 := hv.2
    rw [← hl.2.2, real_inner_comm, sum_inner] at h
    simpa only [real_inner_smul_left] using h
  have hz := (Finset.sum_eq_zero_iff_of_nonpos (fun i (_ : i ∈ Finset.univ) ↦ hle i)).mp
    hsum j (Finset.mem_univ j)
  exact (mul_eq_zero.mp hz).resolve_left hlj.ne'

end Constrained
