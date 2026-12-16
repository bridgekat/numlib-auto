/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Analytic.AffineConvexProjection
import Numlib.Analysis.Analytic.LocalConvexProjection

/-!
# Local analytic convex descriptions of projector graphs
-/

open Constrained ConvexAnalysis Filter InnerProductSpace Metric Set Topology

namespace RealAnalyticGeometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A nonempty closed convex set with local finite descriptions by analytic
convex inequalities has a subanalytic Euclidean projector. The constraints
may change from point to point and need only be analytic on their chart.
An affine hull reduction supplies the relative Slater point in each chart. -/
theorem isSubanalytic_graph_bestApprox_of_local_analytic_convex_descriptions
    {S : Set E} (hne : S.Nonempty) (hcl : IsClosed S) (hcv : Convex ℝ S)
    (hlocal : ∀ p ∈ S, ∃ R > (0 : ℝ), ∃ k : ℕ, ∃ g : Fin k → E → ℝ,
      (∀ i, AnalyticOnNhd ℝ (g i) (ball p R)) ∧
      (∀ i, ConvexOn ℝ (ball p R) (g i)) ∧
      ∀ y ∈ ball p R, y ∈ S ↔ ∀ i, g i y ≤ 0) :
    IsSubanalytic (range (fun x ↦ (x, bestApprox S x))) := by
  classical
  let := FiniteDimensional.completeSpace ℝ E
  obtain ⟨a, ha⟩ := (intrinsicInterior_nonempty hcv).mpr hne
  have haS : a ∈ S := intrinsicInterior_subset ha
  obtain ⟨haAff, ε, hε, hball⟩ := mem_intrinsicInterior_iff.mp ha
  let V := (affineSpan ℝ S).direction
  let := FiniteDimensional.completeSpace ℝ V
  let embed (v : V) := a + (v : E)
  let lift : V →ᵃ[ℝ] E := AffineMap.const ℝ V a + V.subtype.toAffineMap
  let K := embed ⁻¹' S
  have hEmbed : AnalyticOnNhd ℝ embed univ :=
    analyticOnNhd_const.add (V.subtypeL.analyticOnNhd univ)
  have hEmbedDist (x y : V) : dist (embed x) (embed y) = dist x y := by
    rw [dist_eq_norm, dist_eq_norm]
    change ‖a + (x : E) - (a + (y : E))‖ = ‖(x : E) - (y : E)‖
    congr 1
    abel
  have hEmbedBall (x y : V) (R : ℝ) : embed x ∈ ball (embed y) R ↔ x ∈ ball y R := by
    simp only [mem_ball, hEmbedDist]
  have hclK : IsClosed K := hcl.preimage (continuousOn_univ.mp hEmbed.continuousOn)
  have hcvK : Convex ℝ K := hcv.affine_preimage lift
  have h0 : (0 : V) ∈ K := by
    change a + ((0 : V) : E) ∈ S
    simpa only [Submodule.coe_zero, add_zero] using haS
  have hneK : K.Nonempty := ⟨0, h0⟩
  have hint : (interior K).Nonempty := by
    use 0
    apply mem_interior_iff_mem_nhds.mpr
    refine mem_of_superset (ball_mem_nhds (0 : V) hε) fun x hx ↦ ?_
    have hxAff : embed x ∈ affineSpan ℝ S := by
      change a + (x : E) ∈ affineSpan ℝ S
      rw [add_comm]
      exact AffineSubspace.vadd_mem_of_mem_direction x.2 haAff
    apply hball (embed x) hxAff
    rw [dist_eq_norm, show embed x - a = (x : E) by dsimp [embed]; abel]
    exact mem_ball_zero_iff.mp hx
  have hsub : ∀ y ∈ S, y - a ∈ V := by
    intro y hy
    exact AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ S hy) haAff
  apply isSubanalytic_graph_bestApprox_of_affine_coordinates V a hne hcl hcv hsub
  have hgraph : range (fun z : V ↦ (z, bestApprox K z)) =
      {(x, y) : V × V | bestApprox K x = y} := by
    ext q
    exact ⟨fun ⟨z, hz⟩ ↦ by rw [← hz]; rfl, fun hp ↦ ⟨q.1, Prod.ext rfl hp⟩⟩
  have hg : IsClosed (range (fun z : V ↦ (z, bestApprox K z))) := by
    rw [hgraph]
    exact isClosed_eq ((lipschitzWith_bestApprox hneK hclK hcvK).continuous.comp continuous_fst)
      continuous_snd
  apply hg.isSubanalytic_iff.mpr
  rintro _ ⟨z, rfl⟩
  let p := bestApprox K z
  have hpK : p ∈ K := bestApprox_mem hneK hclK hcvK z
  obtain ⟨R, hR, k, g, hga, hgcv, hdesc⟩ := hlocal (embed p) hpK
  let f (i : Fin k) (x : V) := g i (embed x)
  have hmaps : MapsTo embed (ball p R) (ball (embed p) R) := fun _ hx ↦ (hEmbedBall _ _ _).mpr hx
  have hfA (i : Fin k) : AnalyticOnNhd ℝ (f i) (ball p R) :=
    (hga i).comp (hEmbed.mono (subset_univ _)) hmaps
  have hfC (i : Fin k) : ConvexOn ℝ (ball p R) (f i) := by
    have h := (hgcv i).comp_affineMap lift
    change ConvexOn ℝ (embed ⁻¹' ball (embed p) R) (f i) at h
    rwa [show embed ⁻¹' ball (embed p) R = ball p R from Set.ext fun x ↦ hEmbedBall x p R] at h
  have hfD (x : V) (hx : x ∈ ball p R) : x ∈ K ↔ ∀ i, f i x ≤ 0 :=
    hdesc (embed x) (hmaps hx)
  have hpClos : p ∈ closure (interior K) := by
    rw [hcvK.closure_interior_eq_closure_of_nonempty_interior hint, hclK.closure_eq]
    exact hpK
  obtain ⟨w, hw, hd⟩ := Metric.mem_closure_iff.mp hpClos R hR
  have hwB : w ∈ ball p R := by rwa [mem_ball, dist_comm]
  have hwF := (hfD w hwB).mp (interior_subset hw)
  have hflat (i : Fin k) (hi : f i w = 0) (x : V) (hx : x ∈ ball p R) : f i x = 0 := by
    have hmax : IsLocalMax (f i) w := by
      change ∀ᶠ v in 𝓝 w, f i v ≤ f i w
      filter_upwards [isOpen_interior.mem_nhds hw, isOpen_ball.mem_nhds hwB] with v hv hvB
      rw [hi]
      exact (hfD v hvB).mp (interior_subset hv) i
    have he := (hfC i).eqOn_const_of_analyticOnNhd_of_isLocalMax isOpen_ball (hfA i) hwB hmax
    exact (he hx).trans hi
  let J := {i : Fin k // f i w < 0}
  have hdelete (x : V) (hx : x ∈ ball p R) : x ∈ K ↔ ∀ j : J, f j.1 x ≤ 0 := by
    rw [hfD x hx]
    refine ⟨fun h j ↦ h j.1, fun h i ↦ ?_⟩
    by_cases hi : f i w < 0
    · exact h ⟨i, hi⟩
    · exact (hflat i (le_antisymm (hwF i) (le_of_not_gt hi)) x hx).le
  exact isSubanalyticAt_graph_bestApprox_of_local_analytic_inequalities hneK hclK hcvK
    (fun j : J ↦ hfA j.1) (fun j : J ↦ hfC j.1) hdelete ⟨w, hwB, fun j ↦ j.2⟩

end RealAnalyticGeometry
