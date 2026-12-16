/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Sensitivity.MovingSetStability
import Numlib.Analysis.Calculus.FDeriv.Bouligand.RootBound
import Numlib.Topology.Degree.IndexApproximation

/-!
# Local Lipschitz displacement for moving feasible sets
-/

open Filter Metric Set Topology
open scoped NNReal

variable {P E : Type*} [PseudoMetricSpace P] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {p₀ : P} {x : E} {K : P → Set E} {F : E × P → E}

/-- A linear base normal-residual estimate and uniform parameter bounds
on the projector and the field give a linear displacement estimate for
all nearby solutions. The base index supplies nearby existence. -/
theorem exists_eventually_vi_solutions_norm_sub_le_mul_dist_of_local_projection
    (d : BrouwerDegree E) (hcl : ∀ p, IsClosed (K p)) (hcv : ∀ p, Convex ℝ (K p))
    (hF : Continuous F)
    (hnearP : ∀ᶠ p in 𝓝 p₀, (K p).Nonempty)
    (hP : ∀ᶠ z in 𝓝 (x - F (x, p₀)),
      ContinuousAt (fun q : P × E => bestApprox (K q.1) q.2) (p₀, z))
    (hx : IsVariationalInequalitySolution (fun y => F (y, p₀)) 0 0 (K p₀) x)
    (hi : d.index (variationalInequalityNormalMap (K p₀) (fun y => F (y, p₀)))
      (x - F (x, p₀)) ≠ 0)
    (hr : ∃ c > (0 : ℝ), ∀ᶠ z in 𝓝 (x - F (x, p₀)),
      ‖z - (x - F (x, p₀))‖ ≤ c *
        ‖variationalInequalityNormalMap (K p₀) (fun y => F (y, p₀)) z‖)
    {δ ρ : ℝ} (hδ : 0 < δ) (hρ : 0 < ρ) {L : ℝ≥0}
    (hL : LipschitzOnWith L (fun y : E => F (y, p₀)) (ball x δ))
    {L₁ L₂ : ℝ} (h₁ : 0 ≤ L₁) (h₂ : 0 ≤ L₂)
    (hFpar : ∀ᶠ p in 𝓝 p₀, ∀ y ∈ K p ∩ ball x δ,
      ‖F (y, p) - F (y, p₀)‖ ≤ L₁ * dist p p₀)
    (hPpar : ∀ᶠ p in 𝓝 p₀, ∀ z ∈ ball (x - F (x, p₀)) ρ,
      ‖bestApprox (K p) z - bestApprox (K p₀) z‖ ≤ L₂ * dist p p₀) :
    ∃ c > (0 : ℝ), ∃ N ∈ 𝓝 x, ∀ᶠ p in 𝓝 p₀,
      (∃ y ∈ N, IsVariationalInequalitySolution (fun w => F (w, p)) 0 0 (K p) y) ∧
      ∀ y ∈ N, IsVariationalInequalitySolution (fun w => F (w, p)) 0 0 (K p) y →
        ‖y - x‖ ≤ c * dist p p₀ := by
  let _ := FiniteDimensional.completeSpace ℝ E
  let z := x - F (x, p₀)
  let G := variationalInequalityNormalMap (K p₀) (fun y => F (y, p₀))
  let Q := bestApprox (K p₀)
  let Z (q : P × E) := q.2 - F (q.2, q.1)
  have hne : (K p₀).Nonempty := ⟨x, hx.1⟩
  have hP0 : Q z = x := (sub_eq_zero.mp
    ((isVariationalInequalitySolution_iff_naturalMap_eq_zero hne (hcl p₀) (hcv p₀)).mp hx)).symm
  have hZ : Continuous Z := continuous_snd.sub (hF.comp (continuous_snd.prodMk continuous_fst))
  have hQ : Continuous Q := (lipschitzWith_bestApprox hne (hcl p₀) (hcv p₀)).continuous
  obtain ⟨k, hk, hres⟩ := hr
  have hZZ : ∀ᶠ q in 𝓝 (p₀, x), Z q ∈ ball z ρ :=
    hZ.continuousAt.eventually (ball_mem_nhds z hρ)
  have hQZ : ∀ᶠ q in 𝓝 (p₀, x), Q (Z q) ∈ ball x δ := by
    have ht : ball x δ ∈ 𝓝 (Q (Z (p₀, x))) := by
      change ball x δ ∈ 𝓝 (Q z)
      rw [hP0]
      exact ball_mem_nhds x hδ
    exact (hQ.comp hZ).continuousAt.eventually ht
  have hYZ : ∀ᶠ q : P × E in 𝓝 (p₀, x), q.2 ∈ ball x δ :=
    continuous_snd.continuousAt.eventually (ball_mem_nhds x hδ)
  have hRZ : ∀ᶠ q in 𝓝 (p₀, x), ‖Z q - z‖ ≤ k * ‖G (Z q)‖ :=
    (show Tendsto Z (𝓝 (p₀, x)) (𝓝 z) from hZ.continuousAt).eventually hres
  have hAll := hZZ.and (hQZ.and (hYZ.and hRZ))
  obtain ⟨U, hU, N, hN, hsub⟩ := mem_nhds_prod_iff.mp hAll
  let C := k * ((1 + (L : ℝ)) * L₂ + L₁) + L₂
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  refine ⟨C + 1, by linarith, N, hN, ?_⟩
  have hex := eventually_exists_isVariationalInequalitySolution_of_local_projector_index_ne_zero
    d hcl hcv hF hnearP hP hx hi hN
  filter_upwards [hU, hFpar, hPpar, hnearP, hex] with p hp hFp hPp hpne hpex
  refine ⟨hpex, fun y hy hsol => ?_⟩
  let w := Z (p, y)
  have ⟨hwρ, hQw, hyδ, hwG⟩ := hsub (show (p, y) ∈ U ×ˢ N from ⟨hp, hy⟩)
  have hPy : bestApprox (K p) w = y := (sub_eq_zero.mp
    ((isVariationalInequalitySolution_iff_naturalMap_eq_zero hpne (hcl p) (hcv p)).mp hsol)).symm
  have hPQ : ‖y - Q w‖ ≤ L₂ * dist p p₀ := by
    have h := hPp w hwρ
    change ‖bestApprox (K p) w - Q w‖ ≤ _ at h
    rwa [hPy] at h
  have hFw := hL.dist_le_mul _ hQw _ hyδ
  rw [dist_eq_norm, dist_eq_norm, norm_sub_rev (Q w)] at hFw
  have he : G w = (F (Q w, p₀) - F (y, p₀)) + (F (y, p₀) - F (y, p)) + (y - Q w) := by
    dsimp only [G, w, Z, Q, variationalInequalityNormalMap]
    abel
  have hGB : ‖G w‖ ≤ ((1 + (L : ℝ)) * L₂ + L₁) * dist p p₀ := by
    rw [he]
    calc
      _ ≤ (‖F (Q w, p₀) - F (y, p₀)‖ + ‖F (y, p₀) - F (y, p)‖) + ‖y - Q w‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ ((L : ℝ) * (L₂ * dist p p₀) + L₁ * dist p p₀) + L₂ * dist p p₀ := by
        have hFpb := hFp y ⟨hsol.1, hyδ⟩
        rw [norm_sub_rev (F (y, p))] at hFpb
        exact add_le_add (add_le_add
          (hFw.trans (mul_le_mul_of_nonneg_left hPQ L.coe_nonneg)) hFpb) hPQ
      _ = _ := by ring
  have hPdiff := norm_bestApprox_sub_bestApprox_le hpne (hcl p) (hcv p) w z
  rw [hPy] at hPdiff
  have hPx : ‖bestApprox (K p) z - x‖ ≤ L₂ * dist p p₀ := by
    have h := hPp z (mem_ball_self hρ)
    change ‖bestApprox (K p) z - Q z‖ ≤ _ at h
    rwa [hP0] at h
  calc
    ‖y - x‖ ≤ ‖y - bestApprox (K p) z‖ + ‖bestApprox (K p) z - x‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ ‖w - z‖ + L₂ * dist p p₀ := add_le_add hPdiff hPx
    _ ≤ k * (((1 + (L : ℝ)) * L₂ + L₁) * dist p p₀) + L₂ * dist p p₀ :=
      add_le_add (hwG.trans (mul_le_mul_of_nonneg_left hGB hk.le)) le_rfl
    _ = C * dist p p₀ := by dsimp only [C]; ring
    _ ≤ (C + 1) * dist p p₀ :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) dist_nonneg

/-- A normal-residual estimate and uniform local parameter bounds give
linear displacement when the full family of feasible sets converges. -/
theorem exists_eventually_vi_solutions_norm_sub_le_mul_dist_of_projection
    (d : BrouwerDegree E) (hcl : ∀ p, IsClosed (K p)) (hcv : ∀ p, Convex ℝ (K p))
    (hF : Continuous F)
    (hlim : Multifunction.innerLimit K p₀ = K p₀ ∧ Multifunction.outerLimit K p₀ = K p₀)
    (hx : IsVariationalInequalitySolution (fun y => F (y, p₀)) 0 0 (K p₀) x)
    (hi : d.index (variationalInequalityNormalMap (K p₀) (fun y => F (y, p₀)))
      (x - F (x, p₀)) ≠ 0)
    (hr : ∃ c > (0 : ℝ), ∀ᶠ z in 𝓝 (x - F (x, p₀)),
      ‖z - (x - F (x, p₀))‖ ≤ c *
        ‖variationalInequalityNormalMap (K p₀) (fun y => F (y, p₀)) z‖)
    {δ ρ : ℝ} (hδ : 0 < δ) (hρ : 0 < ρ) {L : ℝ≥0}
    (hL : LipschitzOnWith L (fun y : E => F (y, p₀)) (ball x δ))
    {L₁ L₂ : ℝ} (h₁ : 0 ≤ L₁) (h₂ : 0 ≤ L₂)
    (hFpar : ∀ᶠ p in 𝓝 p₀, ∀ y ∈ K p ∩ ball x δ,
      ‖F (y, p) - F (y, p₀)‖ ≤ L₁ * dist p p₀)
    (hPpar : ∀ᶠ p in 𝓝 p₀, ∀ z ∈ ball (x - F (x, p₀)) ρ,
      ‖bestApprox (K p) z - bestApprox (K p₀) z‖ ≤ L₂ * dist p p₀) :
    ∃ c > (0 : ℝ), ∃ N ∈ 𝓝 x, ∀ᶠ p in 𝓝 p₀,
      (∃ y ∈ N, IsVariationalInequalitySolution (fun w => F (w, p)) 0 0 (K p) y) ∧
      ∀ y ∈ N, IsVariationalInequalitySolution (fun w => F (w, p)) 0 0 (K p) y →
        ‖y - x‖ ≤ c * dist p p₀ := by
  let _ := FiniteDimensional.completeSpace ℝ E
  obtain ⟨hnearP, hP⟩ :=
    (eventually_nonempty_and_continuousAt_bestApprox_iff_setLimits hcl hcv ⟨x, hx.1⟩).mpr hlim
  exact exists_eventually_vi_solutions_norm_sub_le_mul_dist_of_local_projection d hcl hcv hF
    hnearP (Eventually.of_forall hP) hx hi hr hδ hρ hL h₁ h₂ hFpar hPpar

/-- If the directional derivative has trivial kernel, the original map
and its translated Bouligand model have the same local index. -/
theorem BrouwerDegree.index_eq_of_hasBouligandDerivativeAt_of_kernel (d : BrouwerDegree E)
    {f B : E → E} (hf : Continuous f) (hB : HasBouligandDerivativeAt f B x) (hx : f x = 0)
    (hker : ∀ v, B v = 0 → v = 0) :
    d.index f x = d.index (fun y => B (y - x)) x := by
  let H (y : E) := B (y - x)
  have hH0 : H x = 0 := by
    change B (x - x) = 0
    rw [sub_self]
    simpa using hB.map_nonneg_smul (a := 0) le_rfl (0 : E)
  obtain ⟨L, W, hW, hLW⟩ := hB.1
  have hH : Continuous H := (hB.lipschitzWith hW hLW).continuous.comp
    (continuous_id.sub continuous_const)
  obtain ⟨c, hc, hlow⟩ := hB.exists_lower_growth hker
  exact (d.index_eq_of_firstOrderApproximation (U := univ) isOpen_univ (mem_univ x)
    hf.continuousOn hH.continuousOn (by simpa only [hx, sub_zero] using hB.isLittleO_error)
    hc (Eventually.of_forall fun y => by simpa only [hH0, sub_zero] using hlow (y - x))).2.2
