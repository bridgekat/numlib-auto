/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Order.IntermediateValue
import Numlib.Analysis.Calculus.PiecewiseAffine.Polyhedral
import Numlib.Analysis.Convex.Polyhedral.FiberErrorBound

/-!
# Open piecewise affine maps and Lipschitz inverse fibers

Openness supplies nearby preimages in cells containing the reference
point. A uniform Hoffman bound corrects the fiber within such a cell.
Continuous induction along a line segment extends the estimate globally.
-/

open ConvexAnalysis Filter Metric Set
open scoped Topology

/-- The inverse fibers of $f$ have a common Lipschitz excess bound over
all target values. -/
def HasLipschitzFibers {E H : Type*} [MetricSpace E] [MetricSpace H] (f : E → H) : Prop :=
  ∃ L > (0 : ℝ), ∀ x p, ∃ y, f y = p ∧ dist x y ≤ L * dist (f x) p

/-- A uniform Lipschitz bound on inverse fibers implies openness. -/
theorem HasLipschitzFibers.isOpenMap {E H : Type*} [MetricSpace E] [MetricSpace H]
    {f : E → H} (hf : HasLipschitzFibers f) : IsOpenMap f := by
  obtain ⟨L, hL, hbound⟩ := hf
  intro U hU
  rw [Metric.isOpen_iff]
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨ε, hε, hball⟩ := (Metric.isOpen_iff.mp hU) x hx
  refine ⟨ε / L, div_pos hε hL, fun p hp => ?_⟩
  obtain ⟨y, hy, hd⟩ := hbound x p
  have hdist := (lt_div_iff₀ hL).mp (mem_ball.mp hp)
  refine ⟨y, hball (mem_ball.mpr ?_), hy⟩
  rw [dist_comm y x]
  exact hd.trans_lt (by simpa only [dist_comm p (f x), mul_comm L] using hdist)

section Polyhedral

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] {f : E → H}

private theorem exists_uniform_eventually_fiber_bound
    (hf : IsPiecewiseAffine f) (ho : IsOpenMap f) :
    ∃ L > (0 : ℝ), ∀ x, ∀ᶠ p in 𝓝 (f x), ∃ y, f y = p ∧ dist x y ≤ L * dist (f x) p := by
  classical
  obtain ⟨P, S, hP, hg⟩ := (isPiecewiseAffine_iff_exists_polyhedralSubdivision hf.1).mp hf
  have hpiece (C : P) : ∃ g : E →ᴬ[ℝ] H, EqOn f g C.1 := by
    obtain ⟨g, _, he⟩ := hg C.1 C.2
    exact ⟨g, he⟩
  choose g hge using hpiece
  have hH (C : P) := ((hP.2.1 C.1 C.2).1).exists_pos_exists_mem_fiber_dist_le (g C).contLinear
  choose κ hκ hcorr using hH
  let L := 1 + ∑ C : P, κ C
  have hκsum : 0 ≤ ∑ C : P, κ C := Finset.sum_nonneg fun C _ => (hκ C).le
  refine ⟨L, by dsimp only [L]; linarith, fun x => ?_⟩
  have hnear : ∀ᶠ y in 𝓝 x, ∀ C : P, y ∈ C.1 → x ∈ C.1 := by
    refine eventually_all.mpr fun C => ?_
    by_cases hx : x ∈ C.1
    · exact Eventually.of_forall fun _ _ => hx
    · have hc := (hP.2.1 C.1 C.2).1.isClosed
      have hn : ∀ᶠ y in 𝓝 x, y ∉ C.1 := hc.isOpen_compl.mem_nhds hx
      exact hn.mono fun _ hn' hy => (hn' hy).elim
  obtain ⟨U, hU, hUo, hxU⟩ := _root_.mem_nhds_iff.mp hnear
  have hnear' : ∀ᶠ p in 𝓝 (f x), p ∈ f '' U := (ho U hUo).mem_nhds ⟨x, hxU, rfl⟩
  filter_upwards [hnear'] with p hp
  obtain ⟨y₀, hy₀, hy₀p⟩ := hp
  obtain ⟨C₀, hC₀, hyC⟩ := hP.1 y₀
  let C : P := ⟨C₀, hC₀⟩
  have hxC : x ∈ C.1 := hU hy₀ C hyC
  let A := (g C).contLinear
  have hdec (y : E) (hy : y ∈ C.1) : f y = A y + g C 0 :=
    (hge C hy).trans (congrFun (g C).decomp y)
  have hne : ({y ∈ C.1 | A y = p - g C 0}).Nonempty := by
    refine ⟨y₀, hyC, ?_⟩
    rw [← hy₀p, hdec y₀ hyC, add_sub_cancel_right]
  obtain ⟨y, hy, hyf, hyx⟩ := hcorr C _ hne x hxC
  refine ⟨y, by rw [hdec y hy, hyf, sub_add_cancel], ?_⟩
  have hdist : ‖A x - (p - g C 0)‖ = dist (f x) p := by
    rw [dist_eq_norm, hdec x hxC]
    congr 1
    abel
  have hCL : κ C ≤ L := by
    have hh : κ C ≤ ∑ i, κ i :=
      Finset.single_le_sum (fun i _ => (hκ i).le) (Finset.mem_univ C)
    dsimp only [L]
    linarith only [hh]
  exact hyx.trans (hdist.symm ▸ mul_le_mul_of_nonneg_right hCL dist_nonneg)

omit [FiniteDimensional ℝ H] in
private theorem exists_lipschitz_fiber_of_local (hf : Continuous f) {L : ℝ} (hL : 0 ≤ L)
    (hloc : ∀ x, ∀ᶠ p in 𝓝 (f x), ∃ y, f y = p ∧ dist x y ≤ L * dist (f x) p)
    (x : E) (b : H) : ∃ y, f y = b ∧ dist x y ≤ L * dist (f x) b := by
  let q (t : ℝ) := f x + t • (b - f x)
  have hq : Continuous q := by fun_prop
  have hq₀ : q 0 = f x := by simp [q]
  have hq₁ : q 1 = b := by simp [q]
  let D := dist (f x) b
  have hD : 0 ≤ D := dist_nonneg
  let T := {t : ℝ | ∃ y, f y = q t ∧ dist x y ≤ L * t * D}
  let C := closedBall x (L * D)
  let : CompactSpace C := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let S : Set (ℝ × C) := {p | p.1 ∈ Icc 0 1 ∧ f p.2 = q p.1 ∧ dist x p.2 ≤ L * p.1 * D}
  have hSC : IsClosed S := by
    exact (isClosed_Icc.preimage continuous_fst).inter
      ((isClosed_eq (hf.comp (continuous_subtype_val.comp continuous_snd))
        (hq.comp continuous_fst)).inter
          (isClosed_le (continuous_const.dist (continuous_subtype_val.comp continuous_snd))
            (by fun_prop)))
  have hST : (Prod.fst '' S) = T ∩ Icc 0 1 := by
    ext t
    constructor
    · rintro ⟨⟨u, y⟩, ⟨hu, hey, hdy⟩, rfl⟩
      exact ⟨⟨y, hey, hdy⟩, hu⟩
    · rintro ⟨⟨y, hey, hdy⟩, ht⟩
      have hyt : y ∈ C := by
        rw [mem_closedBall, dist_comm]
        have hb := mul_nonneg (mul_nonneg hL (sub_nonneg.mpr ht.2)) hD
        exact hdy.trans (by nlinarith only [hb])
      exact ⟨(t, ⟨y, hyt⟩), ⟨ht, hey, hdy⟩, rfl⟩
  have hT : IsClosed (T ∩ Icc 0 1) := hST ▸ isClosedMap_fst_of_compactSpace _ hSC
  have hzero : (0 : ℝ) ∈ T := ⟨x, hq₀.symm, by simp⟩
  have hstep (t : ℝ) (ht : t ∈ T ∩ Ico 0 1) : (T ∩ Ioc t 1).Nonempty := by
    obtain ⟨y, hy, hdy⟩ := ht.1
    have hnear : ∀ᶠ p in 𝓝[>] t, ∃ w, f w = q p ∧ dist y w ≤ L * dist (q t) (q p) := by
      have hTend : Tendsto q (𝓝[>] t) (𝓝 (f y)) :=
        hy.symm ▸ (hq.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      simpa only [hy] using hTend.eventually (hloc y)
    have hI : ∀ᶠ p in 𝓝[>] t, p ∈ Ioo t 1 := Ioo_mem_nhdsGT ht.2.2
    obtain ⟨p, hp, w, hw, hwd⟩ := (hI.and hnear).exists
    have hdist : dist (q t) (q p) = (p - t) * D := by
      rw [dist_comm, dist_eq_norm]
      have he : q p - q t = (p - t) • (b - f x) := by dsimp [q]; module
      rw [he, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hp.1.le)]
      change _ = _ * dist (f x) b
      rw [dist_comm (f x) b, dist_eq_norm]
    refine ⟨p, ⟨w, hw, ?_⟩, hp.1, hp.2.le⟩
    rw [hdist] at hwd
    calc
      dist x w ≤ dist x y + dist y w := dist_triangle _ _ _
      _ ≤ L * t * D + L * ((p - t) * D) := add_le_add hdy hwd
      _ = L * p * D := by ring
  obtain ⟨y, hy, hd⟩ := hT.mem_of_ge_of_forall_exists_gt hzero zero_le_one hstep
  exact ⟨y, hy.trans hq₁, by simpa only [mul_one] using hd⟩

/-- A piecewise affine map is open exactly when it is surjective and its
inverse fibers satisfy a global Lipschitz bound. -/
theorem IsPiecewiseAffine.isOpenMap_iff_surjective_and_hasLipschitzFibers
    (hf : IsPiecewiseAffine f) :
    IsOpenMap f ↔ Function.Surjective f ∧ HasLipschitzFibers f := by
  refine ⟨fun ho => ?_, fun hh => hh.2.isOpenMap⟩
  obtain ⟨L, hL, hloc⟩ := exists_uniform_eventually_fiber_bound hf ho
  have h : HasLipschitzFibers f :=
    ⟨L, hL, exists_lipschitz_fiber_of_local hf.1 hL.le hloc⟩
  exact ⟨fun p => by obtain ⟨y, hy, -⟩ := h.choose_spec.2 (0 : E) p; exact ⟨y, hy⟩, h⟩

end Polyhedral
