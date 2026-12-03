/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Topology.Connected.Clopen
import Numlib.Analysis.Convex.Bregman
import Numlib.Analysis.Variational.Inequality.StrictMonotoneOpen

/-!
# Full-range gradients and compact Bregman levels

Strict monotonicity provides openness on the interior even without a
nonsingular Hessian. Compact gradient levels control boundary blow-up.
-/

open Set Filter Metric ConvexAnalysis InnerProductSpace
open scoped Topology

namespace FacchineiPang.Chapter12

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] {K : Set E} {f : E → ℝ}

/-- The gradient sublevel set in equation (12.7.5) of [facchinei2003finite]. -/
def bregmanGradientSublevel (f : E → ℝ) (K : Set E) (η : ℝ) : Set E :=
  {x ∈ interior K | ‖gradient f x‖ ≤ η}

omit [FiniteDimensional ℝ E] in
private theorem gradient_continuousOn (h : IsBregmanFunction f K) :
    ContinuousOn (gradient f) (interior K) :=
  (toDual ℝ E).symm.continuous.comp_continuousOn
    (h.contDiffOn.continuousOn_fderiv_of_isOpen isOpen_interior (by norm_num))

omit [FiniteDimensional ℝ E] in
private theorem gradient_strictMono (h : IsBregmanFunction f K) :
    IsStrictlyMonotoneOn (gradient f) (interior K) := by
  intro x hx y hy hxy
  let z := (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y
  have hz : z ∈ K := h.strictConvexOn.convexOn.1 (interior_subset hx) (interior_subset hy)
    (by norm_num) (by norm_num) (by norm_num)
  have hstr : f z < (1 / 2 : ℝ) • f x + (1 / 2 : ℝ) • f y :=
    h.strictConvexOn.2 (interior_subset hx) (interior_subset hy) hxy
      (by norm_num) (by norm_num) (by norm_num)
  have h₁ := h.nonneg hz hx
  have h₂ := h.nonneg hz hy
  have hz₁ : z - x = (-1 / 2 : ℝ) • (x - y) := by dsimp only [z]; module
  have hz₂ : z - y = (1 / 2 : ℝ) • (x - y) := by dsimp only [z]; module
  rw [bregmanDivergence, hz₁, real_inner_smul_right] at h₁
  rw [bregmanDivergence, hz₂, real_inner_smul_right] at h₂
  rw [inner_sub_left]
  simp only [smul_eq_mul] at hstr
  linarith only [hstr, h₁, h₂]

private theorem levels_compact_of_fullRange (h : IsBregmanFunction f K)
    (honto : SurjOn (gradient f) (interior K) univ) (η : ℝ) :
    IsCompact (bregmanGradientSublevel f K η) := by
  obtain ⟨e, he⟩ := exists_homeomorph_of_strictlyMonotoneOn_of_surjOn isOpen_interior
    (gradient_continuousOn h) (gradient_strictMono h) honto
  have hc := ((isCompact_closedBall (0 : E) η).image e.symm.continuous).image
    continuous_subtype_val
  have heq : Subtype.val '' (e.symm '' closedBall (0 : E) η) = bregmanGradientSublevel f K η := by
    ext x
    constructor
    · rintro ⟨p, ⟨y, hy, rfl⟩, rfl⟩
      refine ⟨(e.symm y).prop, ?_⟩
      rw [← he (e.symm y), e.apply_symm_apply]
      simpa only [mem_closedBall, dist_zero_right] using hy
    · rintro ⟨hx, hb⟩
      let z : (interior K : Set E) := ⟨x, hx⟩
      refine ⟨z, ⟨e z, ?_, e.symm_apply_apply z⟩, rfl⟩
      rw [mem_closedBall, dist_zero_right, he z]
      exact hb
  rwa [heq] at hc

private theorem fullRange_of_levels_compact (h : IsBregmanFunction f K)
    (hcomp : ∀ η : ℝ, IsCompact (bregmanGradientSublevel f K η)) :
    SurjOn (gradient f) (interior K) univ := by
  have hg := gradient_continuousOn h
  have hclosed : IsClosed (gradient f '' interior K) := by
    apply IsSeqClosed.isClosed
    intro y a hy hya
    choose x hx he using hy
    obtain ⟨M, hM⟩ := (isBounded_range_of_tendsto _ hya).exists_norm_le
    have hlevel (n : ℕ) : x n ∈ bregmanGradientSublevel f K M :=
      ⟨hx n, by rw [he n]; exact hM _ (mem_range_self n)⟩
    obtain ⟨w, hw, ψ, hψ, hW⟩ := (hcomp M).tendsto_subseq hlevel
    have hW' := (hg w hw.1).tendsto.comp (tendsto_nhdsWithin_iff.mpr
      ⟨hW, Eventually.of_forall fun n => hx (ψ n)⟩)
    refine ⟨w, hw.1, tendsto_nhds_unique hW' ?_⟩
    exact (hya.comp hψ.tendsto_atTop).congr fun n => (he (ψ n)).symm
  have hopen' := isOpenMap_subtype_of_strictlyMonotoneOn isOpen_interior hg (gradient_strictMono h)
    (univ : Set (interior K : Set E)) isOpen_univ
  have heq : (fun x : (interior K : Set E) => gradient f x) '' univ = gradient f '' interior K := by
    ext y
    constructor
    · rintro ⟨x, -, rfl⟩
      exact ⟨x, x.prop, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, mem_univ _, rfl⟩
  rw [heq] at hopen'
  exact le_of_eq ((IsClopen.eq_univ ⟨hclosed, hopen'⟩ (h.solid.image _)).symm)

private theorem boundary_divergence (h : IsBregmanFunction f K)
    (hcomp : ∀ η : ℝ, IsCompact (bregmanGradientSublevel f K η))
    {x a : E} (hx : x ∈ interior K) (ha : a ∈ frontier K) {y : ℕ → E}
    (hy : ∀ k, y k ∈ interior K) (hya : Tendsto y atTop (𝓝 a)) :
    Tendsto (fun k => inner ℝ (gradient f (y k)) (y k - x)) atTop atTop := by
  have haK : a ∈ K := h.isClosed.closure_eq ▸ ha.1
  have hgn : Tendsto (fun k => ‖gradient f (y k)‖) atTop atTop := by
    refine tendsto_atTop.mpr fun M => ?_
    have hno : a ∉ bregmanGradientSublevel f K M := fun hh => ha.2 hh.1
    have he := hya.eventually ((hcomp M).isClosed.isOpen_compl.mem_nhds hno)
    exact he.mono fun k hk => le_of_lt (lt_of_not_ge (fun hh => hk ⟨hy k, hh⟩))
  obtain ⟨r, hr, he⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hx)
  let δ := r / 2
  have hδ : 0 < δ := half_pos hr
  have hball : closedBall x δ ⊆ interior K := (closedBall_subset_ball (half_lt_self hr)).trans he
  obtain ⟨B, hB⟩ := (isCompact_closedBall x δ).bddAbove_image
    (h.continuousOn.mono (hball.trans interior_subset))
  have hfT : Tendsto (fun k => f (y k)) atTop (𝓝 (f a)) :=
    (h.continuousOn a haK).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hya, Eventually.of_forall fun k => interior_subset (hy k)⟩)
  have hn : ∀ᶠ k in atTop, 1 ≤ ‖gradient f (y k)‖ := tendsto_atTop.mp hgn 1
  have hlower : ∀ᶠ k in atTop,
      δ * ‖gradient f (y k)‖ + f (y k) - B ≤ inner ℝ (gradient f (y k)) (y k - x) := by
    filter_upwards [hn] with k hk
    let w := gradient f (y k)
    have hw : 0 < ‖w‖ := zero_lt_one.trans_le hk
    let z := x + (δ / ‖w‖) • w
    have hz : z ∈ closedBall x δ := by
      rw [mem_closedBall, dist_eq_norm, show z - x = (δ / ‖w‖) • w by dsimp only [z]; abel,
        norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hδ hw), div_mul_cancel₀ _ hw.ne']
    have hsz := h.nonneg (interior_subset (hball hz)) (hy k)
    have hBz : f z ≤ B := hB (mem_image_of_mem _ hz)
    have halg : inner ℝ w (z - y k) = -inner ℝ w (y k - x) + δ * ‖w‖ := by
      rw [show z - y k = -(y k - x) + (δ / ‖w‖) • w by dsimp only [z]; abel,
        inner_add_right, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp
    change 0 ≤ f z - f (y k) - inner ℝ w (z - y k) at hsz
    rw [halg] at hsz
    linarith only [hBz, hsz]
  refine tendsto_atTop.mpr fun M => ?_
  have hlarge : ∀ᶠ k in atTop, (M + B + 1 - f a) / δ ≤ ‖gradient f (y k)‖ :=
    tendsto_atTop.mp hgn _
  have hfLower : ∀ᶠ k in atTop, f a - 1 < f (y k) :=
    hfT.eventually (Ioi_mem_nhds (sub_lt_self _ zero_lt_one))
  filter_upwards [hlarge, hfLower, hlower] with k hgk hfk hlow
  have hh := (div_le_iff₀ hδ).mp hgk
  linarith only [hh, hfk, hlow]

/-- Proposition 12.7.3 of [facchinei2003finite]. Full range is equivalent
to compact gradient norm sublevels, which force divergence of boundary
pairings. Strict monotonicity supplies openness without a Hessian hypothesis. -/
theorem proposition_12_7_3 (h : IsBregmanFunction f K) :
    (SurjOn (gradient f) (interior K) univ ↔
      ∀ η : ℝ, IsCompact (bregmanGradientSublevel f K η)) ∧
    ((∀ η : ℝ, IsCompact (bregmanGradientSublevel f K η)) →
      ∀ x ∈ interior K, ∀ a ∈ frontier K, ∀ y : ℕ → E, (∀ k, y k ∈ interior K) →
        Tendsto y atTop (𝓝 a) →
          Tendsto (fun k => inner ℝ (gradient f (y k)) (y k - x)) atTop atTop) :=
  ⟨⟨levels_compact_of_fullRange h, fullRange_of_levels_compact h⟩,
    fun hcomp _ hx _ ha _ hy hya => boundary_divergence h hcomp hx ha hy hya⟩

end FacchineiPang.Chapter12
