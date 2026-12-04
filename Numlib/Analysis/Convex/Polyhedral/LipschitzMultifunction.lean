/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Semicontinuity.Hemicontinuity
import Numlib.Analysis.Convex.Polyhedral.FiberErrorBound
import Numlib.Analysis.Convex.Polyhedral.Multifunction

/-!
# Global Lipschitz estimates for lower hemicontinuous polyhedral multifunctions
-/

open Filter Metric Set
open scoped Topology

namespace ConvexAnalysis

variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- A polyhedral graph cell has a uniform Hoffman bound for every nonempty slice
of fixed first coordinate. -/
theorem Polyhedral.exists_pos_slice_dist_le {P : Set (E × V)} (hP : Polyhedral P) :
    ∃ L > (0 : ℝ), ∀ p q : E, ∀ x : V, (q, x) ∈ P → (∃ w : V, (p, w) ∈ P) →
      ∃ y : V, (p, y) ∈ P ∧ dist x y ≤ L * dist q p := by
  let W := WithLp 2 (E × V)
  let e : W ≃ₗ[ℝ] E × V := WithLp.linearEquiv 2 ℝ (E × V)
  let A := (LinearMap.fst ℝ E V).comp e.toLinearMap
  have hC : Polyhedral (e ⁻¹' P) := hP.comap e.toLinearMap
  obtain ⟨L, hL, hc⟩ := hC.exists_pos_exists_mem_fiber_dist_le A.toContinuousLinearMap
  refine ⟨L, hL, fun p q x hx ⟨w, hw⟩ => ?_⟩
  have hne : ({u ∈ e ⁻¹' P | A.toContinuousLinearMap u = p}).Nonempty :=
    ⟨WithLp.toLp 2 (p, w), hw, rfl⟩
  obtain ⟨u, hu, hup, hdu⟩ := hc p hne (WithLp.toLp 2 (q, x)) hx
  have hq : dist (WithLp.toLp 2 (q, x)) u ≤ L * dist q p := by
    rwa [show A.toContinuousLinearMap (WithLp.toLp 2 (q, x)) = q from rfl, ← dist_eq_norm] at hdu
  have hmem : (e u).1 = p := hup
  refine ⟨(e u).2, ?_, ?_⟩
  · rw [← hmem]
    exact hu
  · refine (show dist x (e u).2 ≤ dist (WithLp.toLp 2 (q, x)) u by
      rw [dist_eq_norm, dist_eq_norm]
      exact WithLp.norm_snd_le _ (WithLp.toLp 2 (q, x) - u)).trans hq

private theorem exists_uniform_local_lower_bound
    {Φ : E → Set V} (hΦ : IsPolyhedralMultifunction Φ) (hlo : LowerHemicontinuous Φ) :
    ∃ L > (0 : ℝ), ∀ q x, x ∈ Φ q → ∀ᶠ p in 𝓝 q,
      ∃ y ∈ Φ p, dist x y ≤ L * dist q p := by
  classical
  obtain ⟨n, P, hP, hgraph⟩ := hΦ
  choose κ hκ hcorr using fun i => (hP i).exists_pos_slice_dist_le
  let L := 1 + ∑ i, κ i
  have hκsum : 0 ≤ ∑ i, κ i := Finset.sum_nonneg fun i _ => (hκ i).le
  refine ⟨L, by dsimp only [L]; linarith, fun q x hx => ?_⟩
  have hn : ∀ᶠ s : E × V in 𝓝 (q, x), ∀ i, s ∈ P i → (q, x) ∈ P i := by
    refine eventually_all.mpr fun i => ?_
    by_cases hi : (q, x) ∈ P i
    · exact Eventually.of_forall fun _ _ => hi
    · have hev : ∀ᶠ s in 𝓝 (q, x), s ∉ P i := (hP i).isClosed.isOpen_compl.mem_nhds hi
      exact hev.mono fun _ hs ht => (hs ht).elim
  obtain ⟨U, W, hUo, hq, hWo, hw, hUW⟩ := mem_nhds_prod_iff'.mp hn
  have hv := (lowerHemicontinuousAt_iff.mp (lowerHemicontinuous_iff.mp hlo q))
    W hWo ⟨x, hx, hw⟩
  filter_upwards [hUo.mem_nhds hq, hv] with p hp ⟨w, hwF, hwW⟩
  have hwp : (p, w) ∈ ⋃ i, P i := hgraph ▸ hwF
  obtain ⟨i, hi⟩ := mem_iUnion.mp hwp
  have hmem : (p, w) ∈ U ×ˢ W := ⟨hp, hwW⟩
  have hxi := hUW hmem i hi
  obtain ⟨y, hy, hdist⟩ := hcorr i p q x hxi ⟨w, hi⟩
  have hyF : y ∈ Φ p := by
    change (p, y) ∈ {s | s.2 ∈ Φ s.1}
    rw [hgraph]
    exact mem_iUnion.mpr ⟨i, hy⟩
  have hiL : κ i ≤ L := by
    have he := Finset.single_le_sum (fun j _ => (hκ j).le) (Finset.mem_univ i)
    dsimp only [L]
    linarith only [he]
  exact ⟨y, hyF, hdist.trans (mul_le_mul_of_nonneg_right hiL dist_nonneg)⟩

omit [FiniteDimensional ℝ E] in
private theorem exists_global_lower_bound
    {Φ : E → Set V} (hc : IsClosed {s : E × V | s.2 ∈ Φ s.1})
    {L : ℝ} (hL : 0 ≤ L)
    (hlocal : ∀ q x, x ∈ Φ q → ∀ᶠ p in 𝓝 q, ∃ y ∈ Φ p, dist x y ≤ L * dist q p)
    {q : E} {x : V} (hx : x ∈ Φ q) (p : E) :
    ∃ y ∈ Φ p, dist x y ≤ L * dist q p := by
  let D := dist q p
  let s (t : ℝ) := q + t • (p - q)
  have hs : Continuous s := by fun_prop
  have hs0 : s 0 = q := by simp [s]
  have hs1 : s 1 = p := by simp [s]
  let T : Set (ℝ × V) := (Icc 0 1 ×ˢ closedBall x (L * D)) ∩
    {t | t.2 ∈ Φ (s t.1)} ∩ {t | dist x t.2 ≤ L * t.1 * D}
  have hclosed : IsClosed {t : ℝ × V | t.2 ∈ Φ (s t.1)} :=
    hc.preimage ((hs.comp continuous_fst).prodMk continuous_snd)
  have hcompact : IsCompact T := ((isCompact_Icc.prod (isCompact_closedBall _ _)).inter_right
    hclosed).inter_right (isClosed_le (continuous_const.dist continuous_snd) (by fun_prop))
  have hzero : ((0 : ℝ), x) ∈ T := by
    refine ⟨⟨⟨⟨le_rfl, zero_le_one⟩, mem_closedBall_self (mul_nonneg hL dist_nonneg)⟩,
      (show x ∈ Φ (s 0) from hs0.symm ▸ hx)⟩, ?_⟩
    simp
  obtain ⟨⟨t, y⟩, ht, hmax⟩ :=
    hcompact.exists_isMaxOn ⟨_, hzero⟩ continuous_fst.continuousOn
  have htI : t ∈ Icc (0 : ℝ) 1 := ht.1.1.1
  have hy : y ∈ Φ (s t) := ht.1.2
  have hty : dist x y ≤ L * t * D := ht.2
  have ht1 : t = 1 := by
    by_contra! hne
    have hlt := lt_of_le_of_ne htI.2 hne
    have htend : Tendsto s (𝓝[>] t) (𝓝 (s t)) :=
      (hs.continuousAt (x := t)).tendsto.mono_left nhdsWithin_le_nhds
    have hnear : ∀ᶠ u in 𝓝[>] t, ∃ w ∈ Φ (s u), dist y w ≤ L * dist (s t) (s u) :=
      htend.eventually (hlocal (s t) y hy)
    have hI : ∀ᶠ u in 𝓝[>] t, u ∈ Ioo t 1 := Ioo_mem_nhdsGT hlt
    obtain ⟨u, hu, w, hwF, hw⟩ := (hI.and hnear).exists
    have hdist : dist (s t) (s u) = (u - t) * D := by
      rw [dist_comm, dist_eq_norm]
      have he : s u - s t = (u - t) • (p - q) := by dsimp [s]; module
      rw [he, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hu.1.le),
        ← dist_eq_norm, dist_comm p q]
    have hwx : dist x w ≤ L * u * D := by
      rw [hdist] at hw
      calc
        dist x w ≤ dist x y + dist y w := dist_triangle _ _ _
        _ ≤ L * t * D + L * ((u - t) * D) := add_le_add hty hw
        _ = L * u * D := by ring
    have hwb : w ∈ closedBall x (L * D) := by
      rw [mem_closedBall, dist_comm]
      exact hwx.trans (by
        simpa only [mul_one] using mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hu.2.le hL) (show 0 ≤ D from dist_nonneg))
    have huT : (u, w) ∈ T := ⟨⟨⟨⟨htI.1.trans hu.1.le, hu.2.le⟩, hwb⟩, hwF⟩, hwx⟩
    exact hu.1.not_ge ((isMaxOn_iff.mp hmax) (u, w) huT)
  rw [ht1, hs1] at hy
  exact ⟨y, hy, by simpa only [ht1, mul_one] using hty⟩

/-- A polyhedral multifunction with a nonempty graph is lower hemicontinuous
exactly when it is defined everywhere and has a common Lipschitz excess bound
over all parameter pairs. -/
theorem IsPolyhedralMultifunction.lowerHemicontinuous_iff_lipschitz
    {Φ : E → Set V} (hΦ : IsPolyhedralMultifunction Φ) (hne : ∃ q, (Φ q).Nonempty) :
    LowerHemicontinuous Φ ↔ (∀ q, (Φ q).Nonempty) ∧
      ∃ L > (0 : ℝ), ∀ q p x, x ∈ Φ q → ∃ y ∈ Φ p, dist x y ≤ L * dist q p := by
  constructor
  · intro h
    obtain ⟨L, hL, hloc⟩ := exists_uniform_local_lower_bound hΦ h
    have hG : IsClosed {s : E × V | s.2 ∈ Φ s.1} := hΦ.isClosed
    have hall q p x (hx : x ∈ Φ q) := exists_global_lower_bound hG hL.le hloc hx p
    obtain ⟨q, x, hx⟩ := hne
    exact ⟨fun p => let ⟨y, hy, _⟩ := hall q p x hx; ⟨y, hy⟩, L, hL, hall⟩
  · rintro ⟨_, L, hL, hLip⟩
    rw [lowerHemicontinuous_iff]
    intro q
    rw [lowerHemicontinuousAt_iff]
    rintro U hU ⟨x, hx, hxU⟩
    obtain ⟨ε, hε, hεU⟩ := (Metric.isOpen_iff.mp hU) x hxU
    filter_upwards [ball_mem_nhds q (div_pos hε hL)] with p hp
    obtain ⟨y, hy, hxy⟩ := hLip q p x hx
    refine ⟨y, hy, hεU (mem_ball.mpr ?_)⟩
    rw [dist_comm y x]
    have ht := (lt_div_iff₀ hL).mp (mem_ball.mp hp)
    exact hxy.trans_lt (by simpa only [dist_comm p q, mul_comm L] using ht)

/-- Swapping the coordinates in a polyhedral graph gives a polyhedral inverse relation. -/
theorem IsPolyhedralMultifunction.inverse {X Y : Type*}
    [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y] {Φ : X → Set Y}
    (hΦ : IsPolyhedralMultifunction Φ) :
    IsPolyhedralMultifunction (fun y => {x | y ∈ Φ x}) := by
  unfold IsPolyhedralMultifunction at hΦ ⊢
  convert hΦ.comap_affine (LinearEquiv.prodComm ℝ Y X).toLinearMap 0 using 1
  ext z
  simp

end ConvexAnalysis
