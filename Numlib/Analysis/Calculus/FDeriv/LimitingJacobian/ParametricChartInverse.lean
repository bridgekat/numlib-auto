/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Numlib.Analysis.Calculus.FDeriv.LimitingJacobian.Inverse
import Numlib.Analysis.Calculus.FDeriv.PiecewiseSmooth

/-!
# Parametric inversion by finitely many smooth charts
-/

open Filter Metric Set Topology

variable {P E ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Finite ι]

/-- A nonsingular Clarke Jacobian gives a locally unique solution along a
smooth target. If every nearby solution satisfies one of finitely many
smooth nonsingular chart equations, then the solution branch is PC¹. -/
theorem exists_piecewiseC1_branch_of_clarke_of_charts
    {f : E → E} {a : E} {p₀ : P} {target : P → E} {W : Set E} {K : NNReal}
    (htarget : ContDiffAt ℝ 1 target p₀) (ht₀ : target p₀ = f a)
    (hW : W ∈ 𝓝 a) (hLip : LipschitzOnWith K f W)
    (hinv : ∀ A ∈ clarkeJacobianWithin f univ a, Function.Injective A)
    (Q : ι → E → E) (hQ : ∀ i, ContDiffAt ℝ 1 (Q i) a) (hQ₀ : ∀ i, Q i a = f a)
    (hD : ∀ i, Function.Injective (fderiv ℝ (Q i) a))
    (hselect : ∀ᶠ q : P × E in 𝓝 (p₀, a), f q.2 = target q.1 → ∃ i, Q i q.2 = target q.1) :
    ∃ (u : P → E) (U : Set P) (B : ι → P → E),
      IsOpen U ∧ p₀ ∈ U ∧ u p₀ = a ∧ IsPiecewiseC1WithOn u B U ∧
      (∀ᶠ p in 𝓝 p₀, f (u p) = target p) ∧
      ∀ᶠ q : P × E in 𝓝 (p₀, a), f q.2 = target q.1 ↔ q.2 = u q.1 := by
  classical
  let := FiniteDimensional.completeSpace ℝ E
  obtain ⟨r, hr, C, hC, _, hDist, hImage⟩ :=
    exists_lipschitz_inverse_ball_of_clarkeJacobianWithin
      isOpen_univ (mem_univ a) hW hLip hinv
  have htnear : ∀ᶠ p in 𝓝 p₀, target p ∈ ball (f a) ((r / 2) / C) := by
    apply htarget.continuousAt
    rw [ht₀]
    exact ball_mem_nhds _ (div_pos (half_pos hr) hC)
  have htC := htarget.eventually (by simp)
  obtain ⟨d, hd, hdnear⟩ := Metric.eventually_nhds_iff_ball.mp (htnear.and htC)
  let V := ball p₀ d
  have hhalf : r / 2 ∈ Ioo (0 : ℝ) r := ⟨half_pos hr, half_lt_self hr⟩
  choose v hvBall hvEq using fun p : V => hImage _ hhalf (hdnear p p.2).1
  let u (p : P) := if hp : p ∈ V then v ⟨p, hp⟩ else a
  have hUV (p : V) : u p = v p := dite_eq_left p.2
  have huBall {p : P} (hp : p ∈ V) : u p ∈ ball a r := by
    rw [hUV ⟨p, hp⟩]
    exact ball_subset_ball (half_le_self hr.le) (hvBall ⟨p, hp⟩)
  have huEq {p : P} (hp : p ∈ V) : f (u p) = target p := by
    rw [hUV ⟨p, hp⟩]
    exact hvEq ⟨p, hp⟩
  have hbase : p₀ ∈ V := mem_ball_self hd
  have huniq {p : P} (hp : p ∈ V) {x : E} (hx : x ∈ ball a r)
      (he : f x = target p) : x = u p := by
    apply dist_eq_zero.mp
    apply le_antisymm _ dist_nonneg
    simpa only [he, huEq hp, dist_self, mul_zero] using hDist x hx (u p) (huBall hp)
  have hu₀ : u p₀ = a := (huniq hbase (mem_ball_self hr) ht₀.symm).symm
  have huCont : ContinuousOn u V := by
    rw [continuousOn_iff_continuous_domRestrict]
    apply Continuous.congr (f := v) _ (fun p => (hUV p).symm)
    refine continuous_iff_continuousAt.mpr fun p => ?_
    apply tendsto_iff_dist_tendsto_zero.mpr
    have ht : Tendsto (fun q : V => dist (target q) (target p)) (𝓝 p) (𝓝 0) := by
      have hc := ((hdnear (p : P) p.2).2.continuousAt.comp continuous_subtypeVal.continuousAt)
      simpa using hc.tendsto.dist (tendsto_const_nhds (x := target p))
    exact squeeze_zero (fun _ => dist_nonneg) (fun q => by
      simpa only [hvEq] using hDist _ (ball_subset_ball (half_le_self hr.le) (hvBall q)) _
        (ball_subset_ball (half_le_self hr.le) (hvBall p)))
        (by simpa using tendsto_const_nhds.mul ht)
  let D (i : ι) := fderiv ℝ (Q i) a
  let L (i : ι) : E ≃L[ℝ] E :=
    (LinearEquiv.ofInjectiveEndo (D i).toLinearMap (hD i)).toContinuousLinearEquiv
  have hDeriv (i : ι) : HasFDerivAt (Q i) (L i : E →L[ℝ] E) a :=
    ((hQ i).differentiableAt one_ne_zero).hasFDerivAt
  let e (i : ι) := (hQ i).toOpenPartialHomeomorph (Q i) (hDeriv i) one_ne_zero
  let B (i : ι) (p : P) := (e i).symm (target p)
  have heSrc (i : ι) : a ∈ (e i).source :=
    (hQ i).mem_toOpenPartialHomeomorph_source (hDeriv i) one_ne_zero
  have hBC (i : ι) : ContDiffAt ℝ 1 (B i) p₀ := by
    have hc := (hQ i).to_localInverse (hDeriv i) one_ne_zero
    change ContDiffAt ℝ 1 ((e i).symm : E → E) (Q i a) at hc
    have hco : ContDiffAt ℝ 1 ((e i).symm : E → E) (target p₀) := by
      rwa [ht₀, ← hQ₀ i]
    exact hco.comp p₀ htarget
  have huv : ContinuousAt u p₀ :=
    (huCont p₀ hbase).continuousAt (ball_mem_nhds _ hd)
  have huv' : Tendsto u (𝓝 p₀) (𝓝 a) := by
    simpa only [hu₀] using huv.tendsto
  have hSrc : ∀ᶠ p in 𝓝 p₀, ∀ i, u p ∈ (e i).source := by
    rw [eventually_all]
    exact fun i => huv'.eventually ((e i).open_source.mem_nhds (heSrc i))
  have hComp : Tendsto (fun p => (p, u p)) (𝓝 p₀) (𝓝 (p₀, a)) :=
    tendsto_id.prodMk_nhds huv'
  have hV : ∀ᶠ p in 𝓝 p₀, p ∈ V := ball_mem_nhds _ hd
  have hE : ∀ᶠ p in 𝓝 p₀, f (u p) = target p := hV.mono fun _ hp => huEq hp
  have hBs : ∀ᶠ p in 𝓝 p₀, ∃ i, u p = B i p := by
    filter_upwards [hE, hComp.eventually hselect, hSrc] with p hp hs hsrc
    obtain ⟨i, hi⟩ := hs hp
    refine ⟨i, ?_⟩
    change u p = (e i).symm (target p)
    rw [← hi]
    exact ((e i).left_inv (hsrc i)).symm
  have hCs : ∀ᶠ p in 𝓝 p₀, ∀ i, ContDiffAt ℝ 1 (B i) p :=
    eventually_all.mpr fun i => (hBC i).eventually (by simp)
  obtain ⟨s, hs, hsub⟩ := Metric.eventually_nhds_iff_ball.mp (hV.and (hBs.and hCs))
  refine ⟨u, ball p₀ s, B, isOpen_ball, mem_ball_self hs, hu₀,
    ⟨⟨huCont.mono (fun p hp => (hsub p hp).1), fun p hp => (hsub p hp).2.1⟩,
      fun i p hp => ((hsub p hp).2.2 i).contDiffWithinAt⟩, hE, ?_⟩
  have hnear := (continuous_fst.continuousAt (x := (p₀, a))).tendsto.eventually hV
  have hnear' := (continuous_snd.continuousAt (x := (p₀, a))).tendsto.eventually
    (ball_mem_nhds a hr)
  filter_upwards [hnear, hnear'] with q hp hq
  exact ⟨huniq hp hq, fun he => he.symm ▸ huEq hp⟩
