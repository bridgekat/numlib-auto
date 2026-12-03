/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Complementarity.FrictionalContact.Basic

/-!
# Bounding the contact forces by their load

For arbitrary friction, injectivity of the entire contact force map is stronger
than necessary. A trivial kernel on the cone of force pairs with nonnegative
normal force is enough to bound the force norm by the norm of the combined load.
-/

open ConvexAnalysis Metric Set

namespace FrictionalContact

private theorem exists_norm_le_mul_norm_on_of_zero_kernel
    {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {K : Set V} (hcl : IsClosed K) (hK : IsCone K)
    (A : V →ₗ[ℝ] W) (hzero : ∀ x ∈ K, A x = 0 → x = 0) :
    ∃ d > (0 : ℝ), ∀ x ∈ K, ‖x‖ ≤ d * ‖A x‖ := by
  let S := K ∩ sphere (0 : V) 1
  have hnorm (x : V) (hx : x ∈ K) (hne : x ≠ 0) : ‖x‖⁻¹ • x ∈ S := by
    have hp := norm_pos_iff.mpr hne
    refine ⟨hK.smul_mem (inv_pos.mpr hp) hx, mem_sphere_zero_iff_norm.mpr ?_⟩
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp), inv_mul_cancel₀ hp.ne']
  by_cases hne : S.Nonempty
  · have hcomp : IsCompact S := (isCompact_sphere 0 1).inter_left hcl
    obtain ⟨v, hv, hmin⟩ := hcomp.exists_isMinOn hne
      A.continuous_of_finiteDimensional.norm.continuousOn
    have hAv : 0 < ‖A v‖ := by
      apply norm_pos_iff.mpr
      intro hh
      have hv0 := hzero v hv.1 hh
      have hv1 := mem_sphere_zero_iff_norm.mp hv.2
      rw [hv0, norm_zero] at hv1
      exact zero_ne_one hv1
    refine ⟨‖A v‖⁻¹, inv_pos.mpr hAv, fun x hx => ?_⟩
    by_cases hx0 : x = 0
    · simp only [hx0, map_zero, norm_zero, mul_zero, le_rfl]
    have hp := norm_pos_iff.mpr hx0
    have h : ‖A v‖ ≤ ‖A (‖x‖⁻¹ • x)‖ := hmin (hnorm x hx hx0)
    rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp),
      ← div_eq_inv_mul] at h
    rw [← div_eq_inv_mul, le_div_iff₀ hAv, mul_comm]
    exact (le_div_iff₀ hp).mp h
  · refine ⟨1, one_pos, fun x hx => ?_⟩
    by_cases hx0 : x = 0
    · simp [hx0]
    · exact (hne ⟨_, hnorm x hx hx0⟩).elim

variable {ι : Type*} [Fintype ι] {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [FiniteDimensional ℝ U]
local notation "X" => EuclideanSpace ℝ ι
local notation "P" => WithLp 2 (X × X)

/-- A force pair with nonnegative normal component and zero load must vanish. -/
def hasTrivialNonnegativeForceKernel (N T : U →ₗ[ℝ] X) : Prop :=
  ∀ pt pn : X, (∀ i, 0 ≤ pn i) → T.adjoint pt + N.adjoint pn = 0 → (pt, pn) = 0

/-- The restricted zero-load condition is equivalent to a uniform bound on the
Euclidean norm of force pairs by the norm of their load. -/
theorem hasTrivialNonnegativeForceKernel_iff_norm_bound (N T : U →ₗ[ℝ] X) :
    hasTrivialNonnegativeForceKernel N T ↔
      ∃ δ > (0 : ℝ), ∀ pt pn : X, (∀ i, 0 ≤ pn i) →
        ‖(WithLp.toLp 2 (pt, pn) : P)‖ ≤ δ * ‖T.adjoint pt + N.adjoint pn‖ := by
  let L : P →ₗ[ℝ] U :=
    (T.adjoint.comp (LinearMap.fst ℝ X X) + N.adjoint.comp (LinearMap.snd ℝ X X)).comp
      (WithLp.linearEquiv 2 ℝ (X × X)).toLinearMap
  let K : Set P := {p | ∀ i, 0 ≤ (WithLp.ofLp p).2 i}
  have hL (p : P) : L p = T.adjoint (WithLp.ofLp p).1 + N.adjoint (WithLp.ofLp p).2 := rfl
  constructor
  · intro hker
    have hKcl : IsClosed K := by
      have he : K = ⋂ i : ι, {p : P | 0 ≤ (WithLp.ofLp p).2 i} := by
        ext p
        simp only [K, mem_ofPred_eq, mem_iInter]
      rw [he]
      exact isClosed_iInter fun i => isClosed_le continuous_const
        ((PiLp.continuous_apply 2 _ i).comp
          (continuous_snd.comp (WithLp.prod_continuous_ofLp 2 X X)))
    have hK : IsCone K := by
      intro a ha p hp i
      have hval : (WithLp.ofLp (a • p)).2 i = a * (WithLp.ofLp p).2 i := rfl
      rw [hval]
      exact mul_nonneg ha.le (hp i)
    have hLker (p : P) (hp : p ∈ K) (hz : L p = 0) : p = 0 := by
      rw [hL] at hz
      have hh := hker (WithLp.ofLp p).1 (WithLp.ofLp p).2 hp hz
      exact (WithLp.equiv 2 (X × X)).injective hh
    obtain ⟨δ, hδ, hbound⟩ := exists_norm_le_mul_norm_on_of_zero_kernel hKcl hK L hLker
    exact ⟨δ, hδ, fun pt pn hp => hbound (WithLp.toLp 2 (pt, pn)) hp⟩
  · rintro ⟨δ, _, hbound⟩ pt pn hp hload
    have h := hbound pt pn hp
    rw [hload, norm_zero, mul_zero] at h
    exact (WithLp.equiv 2 (X × X)).symm.injective
      (norm_eq_zero.mp (le_antisymm h (norm_nonneg _)))

end FrictionalContact
