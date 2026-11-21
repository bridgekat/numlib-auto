/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Numlib.Analysis.Sobolev.EmbeddingDomain
import NumlibSurface.ElmanSilvesterWathen.Chapter10.Section01

/-! # Spatial and dominated time regularity for the classical-to-weak transfer -/

open Filter MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped InnerProductSpace RealInnerProductSpace Topology

namespace ElmanSilvesterWathen.Chapter10

open Chapter03

noncomputable section

private theorem tendsto_L2_of_dominated_rep {α ι : Type*} [MeasurableSpace α]
    {μ : Measure α} {l : Filter ι} [l.IsCountablyGenerated]
    {z : ι → Lp ℝ 2 μ} {a : Lp ℝ 2 μ} {f : ι → α → ℝ} {g b : α → ℝ}
    (hf : ∀ᶠ s in l, (z s : α → ℝ) =ᵐ[μ] f s)
    (hg : (a : α → ℝ) =ᵐ[μ] g)
    (hpt : ∀ᵐ x ∂μ, Tendsto (fun s => f s x) l (𝓝 (g x)))
    (hb : MemLp b 2 μ)
    (hdom : ∀ᶠ s in l, ∀ᵐ x ∂μ, |f s x - g x| ≤ |b x|) :
    Tendsto z l (𝓝 a) := by
  let d s x := f s x - g x
  have hd : ∀ᶠ s in l, ((z s - a : Lp ℝ 2 μ) : α → ℝ) =ᵐ[μ] d s :=
    hf.mono fun s hs => (Lp.coeFn_sub (z s) a).trans (hs.sub hg)
  have hmeas : ∀ᶠ s in l, AEStronglyMeasurable (fun x => d s x * d s x) μ := by
    filter_upwards [hd] with s hs
    have hm : AEStronglyMeasurable (d s) μ := (Lp.memLp (z s - a)).aestronglyMeasurable.congr hs
    exact hm.mul hm
  have hbound : ∀ᶠ s in l, ∀ᵐ x ∂μ, ‖d s x * d s x‖ ≤ b x * b x := by
    filter_upwards [hdom] with s hs
    filter_upwards [hs] with x hx
    rw [Real.norm_of_nonneg (mul_self_nonneg _), ← pow_two, ← pow_two]
    exact sq_le_sq.mpr hx
  have hlim : ∀ᵐ x ∂μ, Tendsto (fun s => d s x * d s x) l (𝓝 (0 : ℝ)) := by
    filter_upwards [hpt] with x hx
    have h : Tendsto (fun s => d s x) l (𝓝 (0 : ℝ)) := by
      simpa only [d, sub_self] using hx.sub (tendsto_const_nhds (x := g x))
    simpa only [mul_zero] using h.mul h
  have hi := tendsto_integral_filter_of_dominated_convergence (fun x => b x * b x)
    hmeas hbound (hb.integrable_mul hb) hlim
  rw [integral_zero] at hi
  have he : (fun s => dist (z s) a) =ᶠ[l]
      fun s => Real.sqrt (∫ x, d s x * d s x ∂μ) := by
    filter_upwards [hd] with s hs
    have hintegral : (∫ x, d s x * d s x ∂μ) = ‖z s - a‖ ^ 2 := by
      calc
        _ = ∫ x, (z s - a) x * (z s - a) x ∂μ := integral_congr_ae (hs.mul hs).symm
        _ = ⟪z s - a, z s - a⟫_ℝ := (L2.inner_eq_integral_mul _ _).symm
        _ = _ := real_inner_self_eq_norm_sq _
    rw [hintegral, dist_eq_norm, Real.sqrt_sq (norm_nonneg _)]
  have hdist := (Real.continuous_sqrt.continuousAt.tendsto.comp hi).congr' he.symm
  simp only [Real.sqrt_zero] at hdist
  exact tendsto_iff_dist_tendsto_zero.mpr hdist

variable {n : ℕ} (Ω : Opens (FlowSpace n))

local notation "μΩ" => volume.restrict (Ω : Set (FlowSpace n))

/-- Pointwise continuity of the classical velocity and a square-integrable
dominating function for its increments give continuity in the physical $L^2$
space. This applies at the initial endpoint as a relative continuity statement. -/
theorem velocityL2Component_continuousWithinAt_of_dominated (i : Fin n)
    {s : Set ℝ} {t : ℝ} {Z : ℝ → StokesVelocity Ω} {u : ℝ → FlowSpace n → ℝ}
    {b : FlowSpace n → ℝ}
    (hZ : ∀ᶠ r in 𝓝[s] t, fn (Z r i) =ᵐ[μΩ] u r)
    (hZt : fn (Z t i) =ᵐ[μΩ] u t)
    (hpt : ∀ᵐ x ∂μΩ, ContinuousWithinAt (fun r => u r x) s t)
    (hb : MemLp b 2 μΩ)
    (hdom : ∀ᶠ r in 𝓝[s] t, ∀ᵐ x ∂μΩ, |u r x - u t x| ≤ |b x|) :
    ContinuousWithinAt (fun r => velocityL2Component Ω i (Z r)) s t :=
  tendsto_L2_of_dominated_rep hZ hZt hpt hb hdom

set_option maxHeartbeats 900000 in
-- Identify the abstract L² slope with the pointwise slope for each fixed time.
/-- A square-integrable bound on the pointwise difference quotients yields
the actual $L^2$ time derivative from the given pointwise acceleration. -/
theorem velocityL2Component_hasDerivAt_of_dominatedSlope (i : Fin n)
    {t : ℝ} {Z : ℝ → StokesVelocity Ω} {u : ℝ → FlowSpace n → ℝ}
    {A : StokesPressure Ω} {a b : FlowSpace n → ℝ}
    (hZ : ∀ᶠ r in 𝓝[≠] t, fn (Z r i) =ᵐ[μΩ] u r)
    (hZt : fn (Z t i) =ᵐ[μΩ] u t) (hA : (A : FlowSpace n → ℝ) =ᵐ[μΩ] a)
    (hpt : ∀ᵐ x ∂μΩ, HasDerivAt (fun r => u r x) (a x) t)
    (hb : MemLp b 2 μΩ)
    (hdom : ∀ᶠ r in 𝓝[≠] t, ∀ᵐ x ∂μΩ, |slope (fun s => u s x) t r - a x| ≤ |b x|) :
    HasDerivAt (fun r => velocityL2Component Ω i (Z r)) A t := by
  let z r := velocityL2Component Ω i (Z r)
  apply hasDerivAt_iff_tendsto_slope.mpr
  apply tendsto_L2_of_dominated_rep (f := fun r x => slope (fun s => u s x) t r)
    (g := a) _ hA (hpt.mono fun _ hx => hx.tendsto_slope) hb hdom
  filter_upwards [hZ] with r hr
  change (slope z t r : FlowSpace n → ℝ) =ᵐ[μΩ] fun x => slope (fun s => u s x) t r
  simp only [slope, vsub_eq_sub]
  exact (Lp.coeFn_smul ((r - t)⁻¹) (z r - z t)).trans
    (((Lp.coeFn_sub (z r) (z t)).trans (hr.sub hZt)).const_smul _)

set_option maxHeartbeats 1600000 in
-- Resolve the componentwise pointwise derivative in the physical volume measure.
/-- Square-integrable envelopes of the pointwise velocity and acceleration
supply the time regularity of the weak equations, including continuity at the
initial time, by dominated convergence of the pointwise difference quotients. -/
theorem classicalUnsteadyL2_timeRegularity_of_dominated {B : BoundaryData Ω}
    {ΓN : Set (FlowSpace n)} {ν τ : ℝ} {w u acc f : ℝ → FlowSpace n → FlowSpace n}
    {p : ℝ → FlowSpace n → ℝ}
    (h : IsClassicalUnsteadyNavierStokes (StokesSurface.ofBoundaryData B) ΓN ν τ w u acc f p)
    (Z : ℝ → StokesVelocity Ω) (A : ℝ → Fin n → StokesPressure Ω)
    (hZ : ∀ t ∈ Icc 0 τ, ∀ i, fn (Z t i) =ᵐ[μΩ] fun x => u t x i)
    (hA : ∀ t ∈ Ioo 0 τ, ∀ i, (A t i : FlowSpace n → ℝ) =ᵐ[μΩ] fun x => acc t x i)
    (b : Fin n → FlowSpace n → ℝ) (hb : ∀ i, MemLp (b i) 2 μΩ)
    (hu : ∀ i, ∀ᵐ x ∂μΩ, ∀ t ∈ Icc 0 τ, |u t x i| ≤ |b i x|)
    (ha : ∀ i, ∀ᵐ x ∂μΩ, ∀ t ∈ Ioo 0 τ, |acc t x i| ≤ |b i x|) :
    (∀ i, ContinuousOn (fun t => velocityL2Component Ω i (Z t)) (Icc 0 τ)) ∧
      ∀ t ∈ Ioo 0 τ, ∀ i, HasDerivAt (fun s => velocityL2Component Ω i (Z s)) (A t i) t := by
  have hθ (t : ℝ) (ht : t ∈ Ioo 0 τ) (x : FlowSpace n) (hx : x ∈ (Ω : Set (FlowSpace n)))
      (i : Fin n) : HasDerivAt (fun r => u r x i) (acc t x i) t :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t
      ((h.time_derivative t ⟨ht.1, ht.2.le⟩ x hx).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
  have hΩ := ae_restrict_mem (μ := volume) Ω.isOpen.measurableSet
  have hB (i : Fin n) : MemLp (fun x => 2 * b i x) 2 μΩ := (hb i).const_mul 2
  constructor
  · intro i t ht
    apply velocityL2Component_continuousWithinAt_of_dominated Ω i
      (u := fun r x => u r x i) (hZt := hZ t ht i) (hb := hB i)
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact hZ r hr i
    · filter_upwards [hΩ] with x hx
      exact (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.continuousAt.comp_continuousWithinAt
        (h.time_continuous x (subset_closure hx) t ht)
    · filter_upwards [self_mem_nhdsWithin] with r hr
      filter_upwards [hu i] with x hx
      calc
        |u r x i - u t x i| ≤ |u r x i| + |u t x i| := abs_sub _ _
        _ ≤ |b i x| + |b i x| := add_le_add (hx r hr) (hx t ht)
        _ = |2 * b i x| := by rw [abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ)), two_mul]
  · intro t ht i
    have hneigh : Ioo 0 τ ∈ 𝓝[≠] t :=
      mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds ht)
    have ht' : t ∈ Icc 0 τ := ⟨ht.1.le, ht.2.le⟩
    apply velocityL2Component_hasDerivAt_of_dominatedSlope Ω i
      (u := fun r x => u r x i) (a := fun x => acc t x i)
      (hZt := hZ t ht' i) (hA := hA t ht i) (hb := hB i)
    · filter_upwards [hneigh] with r hr
      exact hZ r ⟨hr.1.le, hr.2.le⟩ i
    · exact hΩ.mono fun x hx => hθ t ht x hx i
    · filter_upwards [hneigh, self_mem_nhdsWithin] with r hr hrt
      have hrt' : r ≠ t := hrt
      filter_upwards [hΩ, ha i] with x hx hbnd
      have hder (s : ℝ) (hs : s ∈ Ioo 0 τ) :
          HasDerivAt (fun r => u r x i) (acc s x i) s := hθ s hs x hx i
      have hdiff := Convex.norm_image_sub_le_of_norm_deriv_le
        (fun s hs => (hder s hs).differentiableAt)
        (fun s hs => by rw [(hder s hs).deriv, Real.norm_eq_abs]; exact hbnd s hs)
        (convex_Ioo 0 τ) ht hr
      have hsl : |slope (fun s => u s x i) t r| ≤ |b i x| := by
        rw [slope_def_field, abs_div, div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hrt'))]
        simpa only [Real.norm_eq_abs] using hdiff
      calc
        |slope (fun s => u s x i) t r - acc t x i| ≤
            |slope (fun s => u s x i) t r| + |acc t x i| := abs_sub _ _
        _ ≤ |b i x| + |b i x| := add_le_add hsl (hbnd t ht)
        _ = |2 * b i x| := by rw [abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ)), two_mul]

set_option maxHeartbeats 1400000 in
-- The spatial representatives lie in different Sobolev orders.
/-- Closure regularity on a bounded physical domain gives the velocity
$H^2$ and pressure $H^1$ classes used in the time-dependent weak equations. -/
theorem classicalUnsteady_exists_spatialRepresentatives (B : BoundaryData Ω) {τ : ℝ}
    {u : ℝ → FlowSpace n → FlowSpace n} {p : ℝ → FlowSpace n → ℝ}
    (hu : ∀ t ∈ Icc 0 τ, ContDiffOn ℝ 2 (u t) (closure (Ω : Set (FlowSpace n))))
    (hp : ∀ t ∈ Ioo 0 τ, ContDiffOn ℝ 1 (p t) (closure (Ω : Set (FlowSpace n)))) :
    ∃ (U : ℝ → Fin n → SobolevEuclidean n 2 2 Ω) (P : ℝ → SobolevEuclidean n 1 2 Ω),
      (∀ t ∈ Icc 0 τ, ∀ i, fn (U t i) =ᵐ[μΩ] fun x => u t x i) ∧
      ∀ t ∈ Ioo 0 τ, fn (P t) =ᵐ[μΩ] p t := by
  have hH2 (t : ℝ) (ht : t ∈ Icc 0 τ) (i : Fin n) :
      ∃ U : SobolevEuclidean n 2 2 Ω, fn U =ᵐ[μΩ] fun x => u t x i := by
    have hc : ContDiffOn ℝ 2 (fun x => u t x i) (closure (Ω : Set (FlowSpace n))) :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp_contDiffOn (hu t ht)
    exact ((hc.contDiffOnClosure Ω.isOpen).memSobolevMultiIndex_of_isBounded_of_le
      Ω B.isBounded 2 (m := 2) (by decide)).exists_sobolevMultiIndex
  have hH1 (t : ℝ) (ht : t ∈ Ioo 0 τ) :
      ∃ P : SobolevEuclidean n 1 2 Ω, fn P =ᵐ[μΩ] p t :=
    ((hp t ht).contDiffOnClosure Ω.isOpen |>.memSobolevMultiIndex_of_isBounded
      Ω B.isBounded 2).exists_sobolevMultiIndex
  choose U hU using hH2
  choose P hP using hH1
  classical
  refine ⟨fun t i => if ht : t ∈ Icc 0 τ then U t ht i else 0,
    fun t => if ht : t ∈ Ioo 0 τ then P t ht else 0, ?_, ?_⟩
  · intro t ht i
    simpa only [dite_eq_left ht] using hU t ht i
  · intro t ht
    simpa only [dite_eq_left ht] using hP t ht

set_option maxHeartbeats 1800000 in
-- Build the Sobolev slices before applying the physical time and momentum identities.
/-- **Equations (10.1), (10.3), (10.4), and (10.9)–(10.10)** of
[elman2014finite]. A classical solution with the indicated closure regularity
and square-integrable time envelopes satisfies the weak evolution. -/
theorem classicalUnsteady_implies_weak_of_closureRegularity {B : BoundaryData Ω}
    (T : B.TraceFamily) (E : Chapter08.NavierStokesL4Embedding Ω)
    {ΓN : Set (FlowSpace n)} {ν τ : ℝ} {w u acc f : ℝ → FlowSpace n → FlowSpace n}
    {p : ℝ → FlowSpace n → ℝ}
    (h : IsClassicalUnsteadyNavierStokes (StokesSurface.ofBoundaryData B) ΓN ν τ w u acc f p)
    (huc : ∀ t ∈ Icc 0 τ, ContDiffOn ℝ 2 (u t) (closure (Ω : Set (FlowSpace n))))
    (hpc : ∀ t ∈ Ioo 0 τ, ContDiffOn ℝ 1 (p t) (closure (Ω : Set (FlowSpace n))))
    (A F : ℝ → Fin n → StokesPressure Ω) (W : ℝ → StokesBoundaryValues (B.σ.restrict ΓNᶜ))
    (hA : ∀ t ∈ Ioo 0 τ, ∀ i, (A t i : FlowSpace n → ℝ) =ᵐ[μΩ] fun x => acc t x i)
    (hF : ∀ t ∈ Ioo 0 τ, ∀ i, (F t i : FlowSpace n → ℝ) =ᵐ[μΩ] fun x => f t x i)
    (hW : ∀ t ∈ Ioo 0 τ, ∀ i, (W t i : FlowSpace n → ℝ)
      =ᵐ[B.σ.restrict ΓNᶜ] fun x => w t x i)
    (b : Fin n → FlowSpace n → ℝ) (hb : ∀ i, MemLp (b i) 2 μΩ)
    (hu : ∀ i, ∀ᵐ x ∂μΩ, ∀ t ∈ Icc 0 τ, |u t x i| ≤ |b i x|)
    (ha : ∀ i, ∀ᵐ x ∂μΩ, ∀ t ∈ Ioo 0 τ, |acc t x i| ≤ |b i x|) :
    ∃ (U : ℝ → Fin n → SobolevEuclidean n 2 2 Ω) (P : ℝ → SobolevEuclidean n 1 2 Ω),
      (∀ t ∈ Icc 0 τ, ∀ i, fn (U t i) =ᵐ[μΩ] fun x => u t x i) ∧
      (∀ t ∈ Ioo 0 τ, fn (P t) =ᵐ[μΩ] p t) ∧
      IsTimeDifferentiableWeakNavierStokes Ω E (stokesBoundaryTrace Ω T ΓNᶜ) ν τ W
        (fun t => stokesVelocityOfH2 Ω (U t)) A F (fun t => weakDeriv (P t) 0) := by
  obtain ⟨U, P, hU, hP⟩ := classicalUnsteady_exists_spatialRepresentatives Ω B huc hpc
  obtain ⟨hc, hd⟩ := classicalUnsteadyL2_timeRegularity_of_dominated Ω h
    (fun t => stokesVelocityOfH2 Ω (U t)) A (fun t ht i => hU t ht i) hA b hb hu ha
  exact ⟨U, P, hU, hP,
    classicalUnsteady_implies_weak Ω T E h U P A F W hU hP hA hF hW hc hd⟩

end
end ElmanSilvesterWathen.Chapter10
