/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Sensitivity.StrongStability

/-!
# Locality of strong regularity
-/

open Filter Metric Set Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {K : Set E} {F G : E → E} {a : E}

/-- A field which agrees with a strongly regular field near a solution
is also strongly regular at that solution. -/
theorem IsVIStronglyRegularSolution.congr_of_eventuallyEq
    (hs : IsVIStronglyRegularSolution K F a) (he : F =ᶠ[𝓝 a] G) :
    IsVIStronglyRegularSolution K G a := by
  obtain ⟨ha, c, hc, R, hR, ε, hε, hex, hbound⟩ := hs
  obtain ⟨r, hr, he'⟩ := Metric.mem_nhds_iff.mp he
  let ρ := min R r
  let δ := min ε (ρ / c)
  have hρ : 0 < ρ := lt_min hR hr
  have hδ : 0 < δ := lt_min hε (div_pos hρ hc)
  have hsol (q x : E) (hx : x ∈ ball a ρ) :
      IsVariationalInequalitySolution (fun y => q + F y) 0 0 K x ↔
        IsVariationalInequalitySolution (fun y => q + G y) 0 0 K x := by
    have hxEq : F x = G x := he' (ball_subset_ball (min_le_right R r) hx)
    simp only [isVariationalInequalitySolution_zero_zero_iff, hxEq]
  have ha' : IsVariationalInequalitySolution G 0 0 K a := by
    simpa only [zero_add] using (hsol 0 a (mem_ball_self hρ)).mp (by simpa using ha)
  refine ⟨ha', c, hc, ρ, hρ, δ, hδ, ?_, ?_⟩
  · intro q hq
    have hq' : ‖q‖ < ε := hq.trans_le (min_le_left _ _)
    obtain ⟨x, hx, hxsol⟩ := hex q hq'
    have hle : ‖x - a‖ ≤ c * ‖q‖ := by
      simpa using hbound q hq' 0 (by simpa) x hx a (mem_ball_self hR) hxsol (by simpa using ha)
    have hmul : ‖q‖ * c < ρ := (lt_div_iff₀ hc).mp (hq.trans_le (min_le_right _ _))
    have hxρ : x ∈ ball a ρ := by
      rw [mem_ball, dist_eq_norm]
      exact hle.trans_lt (by rwa [mul_comm])
    exact ⟨x, hxρ, (hsol q x hxρ).mp hxsol⟩
  · intro q hq q' hq' x hx y hy hxsol hysol
    exact hbound q (hq.trans_le (min_le_left _ _)) q' (hq'.trans_le (min_le_left _ _))
      x (ball_subset_ball (min_le_left R r) hx) y (ball_subset_ball (min_le_left R r) hy)
      ((hsol q x hx).mpr hxsol) ((hsol q' y hy).mpr hysol)

private theorem isVariationalInequalitySolution_image_iff
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (e : E ≃ₗᵢ[ℝ] X) (F : E → E) (x : E) (K : Set E) :
    IsVariationalInequalitySolution (fun y => e (F (e.symm y))) 0 0 (e '' K) (e x) ↔
      IsVariationalInequalitySolution F 0 0 K x := by
  simp only [isVariationalInequalitySolution_zero_zero_iff, e.symm_apply_apply,
    e.injective.mem_set_image, Set.forall_mem_image, ← map_sub, e.inner_map_map]

private theorem strongRegularity_image
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (e : E ≃ₗᵢ[ℝ] X) (hs : IsVIStronglyRegularSolution K F a) :
    IsVIStronglyRegularSolution (e '' K) (fun y => e (F (e.symm y))) (e a) := by
  obtain ⟨ha, c, hc, R, hR, ε, hε, hex, hb⟩ := hs
  have he (q : X) (x : E) :
      IsVariationalInequalitySolution (fun y => q + e (F (e.symm y))) 0 0 (e '' K) (e x) ↔
        IsVariationalInequalitySolution (fun y => e.symm q + F y) 0 0 K x := by
    simpa only [map_add, e.apply_symm_apply] using
      isVariationalInequalitySolution_image_iff e (fun y => e.symm q + F y) x K
  refine ⟨(isVariationalInequalitySolution_image_iff e F a K).mpr ha,
    c, hc, R, hR, ε, hε, ?_, ?_⟩
  · intro q hq
    obtain ⟨x, hx, hs⟩ := hex (e.symm q) (by simpa only [e.symm.norm_map] using hq)
    exact ⟨e x, by simpa only [mem_ball, e.dist_map] using hx, (he q x).mpr hs⟩
  · intro q hq q' hq' x hx y hy hxsol hysol
    obtain ⟨x, rfl⟩ := e.surjective x
    obtain ⟨y, rfl⟩ := e.surjective y
    have h := hb (e.symm q) (by simpa only [e.symm.norm_map] using hq)
      (e.symm q') (by simpa only [e.symm.norm_map] using hq')
      x (by simpa only [mem_ball, e.dist_map] using hx)
      y (by simpa only [mem_ball, e.dist_map] using hy)
      ((he q x).mp hxsol) ((he q' y).mp hysol)
    rw [← e.symm.map_sub, e.symm.norm_map] at h
    rw [← e.map_sub, e.norm_map]
    exact h

/-- Linear isometric changes of coordinates preserve strong regularity,
including the size of shifts and the solution displacement estimate. -/
theorem LinearIsometryEquiv.isVIStronglyRegularSolution_image_iff
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] (e : E ≃ₗᵢ[ℝ] X) :
    IsVIStronglyRegularSolution (e '' K) (fun y => e (F (e.symm y))) (e a) ↔
      IsVIStronglyRegularSolution K F a := by
  refine ⟨fun hs => ?_, strongRegularity_image e⟩
  have h := strongRegularity_image e.symm hs
  have hi : (fun x => e.symm (e x)) = id := funext e.symm_apply_apply
  rw [Set.image_image, hi, Set.image_id] at h
  simpa only [e.symm_symm, e.symm_apply_apply] using h
