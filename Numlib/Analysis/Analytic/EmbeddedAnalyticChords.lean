/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Tactic.Linarith
import Numlib.Analysis.Analytic.SemianalyticClosure

/-!
# Tangent vectors as limits of scaled chords on analytic sets
-/

open Filter Set Topology

namespace RealAnalyticGeometry

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- A scaled chord consists of a base point, direction, and positive length
such that both endpoints belong to the set. -/
def scaledChordSet (S : Set E) : Set (E × E × ℝ) :=
  {q | q.1 ∈ S ∧ 0 < q.2.2 ∧ q.1 + q.2.2 • q.2.1 ∈ S}

/-- The scaled chords of a semianalytic set are semianalytic. -/
theorem IsSemianalytic.scaledChordSet {S : Set E} (hS : IsSemianalytic S) :
    IsSemianalytic (RealAnalyticGeometry.scaledChordSet S) := by
  have hℓ : AnalyticOnNhd ℝ (fun q : E × E × ℝ => q.2.2) univ :=
    analyticOnNhd_snd.comp analyticOnNhd_snd (mapsTo_univ _ _)
  have hdir : AnalyticOnNhd ℝ (fun q : E × E × ℝ => q.2.1) univ :=
    analyticOnNhd_fst.comp analyticOnNhd_snd (mapsTo_univ _ _)
  have hend : AnalyticOnNhd ℝ (fun q : E × E × ℝ => q.1 + q.2.2 • q.2.1) univ :=
    analyticOnNhd_fst.fun_add (hℓ.smul hdir)
  exact (hS.preimage analyticOnNhd_fst).inter
    ((isSemianalytic_setOf_lt (analyticOnNhd_const (v := (0 : ℝ))) hℓ).inter
      (hS.preimage hend))

/-- The limiting scaled-chord directions at a point form the fiber
of the tangent graph. -/
def scaledChordTangentGraph (S : Set E) : Set (E × E) :=
  {p | (p.1, p.2, 0) ∈ closure (scaledChordSet S)}

/-- Semianalyticity of the chord closure passes to its zero-length slice. -/
theorem isSemianalytic_scaledChordTangentGraph_of_closure {S : Set E}
    (hS : IsSemianalytic (closure (scaledChordSet S))) :
    IsSemianalytic (scaledChordTangentGraph S) :=
  hS.preimage (analyticOnNhd_fst.prod (analyticOnNhd_snd.prod analyticOnNhd_const))

/-- Any limiting scaled chord in a strictly differentiable local section
chart is the derivative applied to its horizontal coordinates. -/
theorem eq_chart_derivative_of_mem_closure_scaledChordSet
    {S : Set E} {x v : E} {π : E →L[ℝ] H} {g : H → E} {D : H →L[ℝ] E}
    (hd : HasStrictFDerivAt g D (π x))
    (hchart : ∀ᶠ z in 𝓝 x, z ∈ S ↔ g (π z) = z)
    (hv : (x, v, 0) ∈ closure (scaledChordSet S)) : v = D (π v) := by
  let K := scaledChordSet S
  let q₀ : E × E × ℝ := (x, v, 0)
  let l := 𝓝[K] q₀
  have hl : NeBot l := mem_closure_iff_nhdsWithin_neBot.mp hv
  let _ : NeBot l := hl
  let endpoint (q : E × E × ℝ) := q.1 + q.2.2 • q.2.1
  have hec : Continuous endpoint :=
    continuous_fst.add (continuous_snd.snd.smul continuous_snd.fst)
  have h₀ : Tendsto (Prod.fst : E × E × ℝ → E) l (𝓝 x) :=
    continuous_fst.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have h₁ : Tendsto endpoint l (𝓝 x) := by
    have ht := hec.continuousAt.tendsto (x := q₀)
    have he : endpoint q₀ = x := by simp [endpoint, q₀]
    rw [he] at ht
    exact ht.mono_left nhdsWithin_le_nhds
  have hp₀ : Tendsto (fun q : E × E × ℝ => π q.1) l (𝓝 (π x)) :=
    π.continuous.continuousAt.tendsto.comp h₀
  have hp₁ : Tendsto (fun q : E × E × ℝ => π (endpoint q)) l (𝓝 (π x)) :=
    π.continuous.continuousAt.tendsto.comp h₁
  have hK : ∀ᶠ q in l, q ∈ K := self_mem_nhdsWithin
  have hsmall (ε : ℝ) (hε : 0 < ε) : ‖v - D (π v)‖ ≤ ε * ‖π v‖ := by
    have hevent : ∀ᶠ q : E × E × ℝ in l, ‖q.2.1 - D (π q.2.1)‖ ≤ ε * ‖π q.2.1‖ := by
      filter_upwards [hK, h₀.eventually hchart, h₁.eventually hchart,
        (hp₁.prodMk_nhds hp₀).eventually (hd.isLittleO.def hε)] with q hq hq₀ hq₁ hdiff
      rcases hq with ⟨hbase, hpos, hend⟩
      have hsect₀ := hq₀.mp hbase
      have hsect₁ := hq₁.mp hend
      have hdiff₀ : endpoint q - q.1 = q.2.2 • q.2.1 := by
        simp [endpoint]
      have hhorizontal : π (endpoint q) - π q.1 = q.2.2 • π q.2.1 := by
        rw [← map_sub, hdiff₀, map_smul]
      change ‖g (π (endpoint q)) - g (π q.1) - D (π (endpoint q) - π q.1)‖ ≤
        ε * ‖π (endpoint q) - π q.1‖ at hdiff
      rw [hsect₁, hsect₀, hdiff₀, hhorizontal, map_smul, ← smul_sub,
        norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hpos, ← mul_assoc,
        mul_comm ε q.2.2, mul_assoc] at hdiff
      exact le_of_not_gt fun h => (not_le_of_gt (mul_lt_mul_of_pos_left h hpos)) hdiff
    have hc₀ : Continuous (fun q : E × E × ℝ => ‖q.2.1 - D (π q.2.1)‖) :=
      (continuous_snd.fst.sub (D.continuous.comp (π.continuous.comp continuous_snd.fst))).norm
    have hc₁ : Continuous (fun q : E × E × ℝ => ε * ‖π q.2.1‖) :=
      continuous_const.mul (π.continuous.comp continuous_snd.fst).norm
    exact le_of_tendsto_of_tendsto (b := l) (f := fun q : E × E × ℝ => ‖q.2.1 - D (π q.2.1)‖)
      (g := fun q : E × E × ℝ => ε * ‖π q.2.1‖)
      (hc₀.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (hc₁.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hevent
  have hz : ‖v - D (π v)‖ = 0 := by
    by_contra hn
    have hp : 0 < ‖v - D (π v)‖ := lt_of_le_of_ne (norm_nonneg _) (fun he => hn he.symm)
    have hpos : 0 < ‖π v‖ + 1 := by positivity
    have hb := hsmall (‖v - D (π v)‖ / (‖π v‖ + 1)) (div_pos hp hpos)
    rw [div_mul_eq_mul_div] at hb
    have hc := (le_div_iff₀ hpos).mp hb
    nlinarith
  exact sub_eq_zero.mp (norm_eq_zero.mp hz)

/-- A chart derivative produces limiting scaled chords by following
the image of a line through the chart. -/
theorem mem_closure_scaledChordSet_of_chart_derivative
    {S : Set E} {x : E} (hx : x ∈ S) {π : E →L[ℝ] H} {g : H → E} {D : H →L[ℝ] E}
    (hd : HasFDerivAt g D (π x))
    (hπ : ∀ᶠ y in 𝓝 (π x), π (g y) = y)
    (hchart : ∀ᶠ z in 𝓝 x, z ∈ S ↔ g (π z) = z)
    (u : H) : (x, D u, 0) ∈ closure (scaledChordSet S) := by
  have hg₀ : g (π x) = x := hchart.self_of_nhds.mp hx
  let k (t : ℝ) := π x + t • u
  have hk : Tendsto k (𝓝 (0 : ℝ)) (𝓝 (π x)) := by
    have hc : Continuous k := continuous_const.add (continuous_id.smul continuous_const)
    simpa [k] using hc.continuousAt.tendsto (x := (0 : ℝ))
  have hg : Tendsto g (𝓝 (π x)) (𝓝 x) := by
    have ht := hd.continuousAt.tendsto
    rwa [hg₀] at ht
  have hNear : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), g (k t) ∈ S := by
    filter_upwards [hk.eventually hπ, (hg.comp hk).eventually hchart] with t hsect hmem
    exact hmem.mpr (congrArg g hsect)
  have hDline : HasLineDerivAt ℝ g (D u) (π x) u := hd.hasLineDerivAt u
  let v (t : ℝ) := t⁻¹ • (g (k t) - x)
  have hv : Tendsto v (𝓝[>] (0 : ℝ)) (𝓝 (D u)) := by
    simpa only [v, k, hg₀] using hDline.tendsto_slope_zero_right
  let q (t : ℝ) : E × E × ℝ := (x, v t, t)
  have hq : Tendsto q (𝓝[>] (0 : ℝ)) (𝓝 (x, D u, 0)) :=
    tendsto_const_nhds.prodMk_nhds
      (hv.prodMk_nhds (tendsto_id.mono_left nhdsWithin_le_nhds))
  refine mem_closure_of_tendsto hq ?_
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  filter_upwards [hpos, hNear.filter_mono nhdsWithin_le_nhds] with t ht hmem
  change x ∈ S ∧ 0 < t ∧ x + t • v t ∈ S
  refine ⟨hx, ht, ?_⟩
  have he : x + t • v t = g (k t) := by
    change x + t • (t⁻¹ • (g (k t) - x)) = g (k t)
    rw [smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
    abel
  exact he.symm ▸ hmem

/-- At an analytic section chart, limits of scaled chords recover exactly
the range of the chart derivative. -/
theorem mem_closure_scaledChordSet_iff_mem_range_chart_fderiv
    {S : Set E} {x v : E} (hx : x ∈ S) {π : E →L[ℝ] H} {g : H → E}
    (hg : AnalyticAt ℝ g (π x))
    (hπ : ∀ᶠ y in 𝓝 (π x), π (g y) = y)
    (hchart : ∀ᶠ z in 𝓝 x, z ∈ S ↔ g (π z) = z) :
    (x, v, 0) ∈ closure (scaledChordSet S) ↔ v ∈ (fderiv ℝ g (π x)).range := by
  constructor
  · intro hv
    exact ⟨π v, (eq_chart_derivative_of_mem_closure_scaledChordSet
      hg.hasStrictFDerivAt hchart hv).symm⟩
  · rintro ⟨u, hu⟩
    rw [← hu]
    exact mem_closure_scaledChordSet_of_chart_derivative hx
      hg.hasStrictFDerivAt.hasFDerivAt hπ hchart u

end RealAnalyticGeometry
