/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Convex.Function.Gateaux
import NumlibSurface.Texts.FacchineiPang.Chapter12.Section07.EquationExistence
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Gradient.Basic

/-!
# Equation reduction with a full-range gradient

The regularized equations have interior solutions. Supporting hyperplanes
with prescribed slope bound their solutions uniformly, and continuity of
the inverse gradient excludes boundary limits.
-/

open Filter Set Metric InnerProductSpace
open scoped Topology

namespace FacchineiPang.Chapter12

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] {K : Set E} {F : E → E} {f : E → ℝ}

omit [FiniteDimensional ℝ E] in
private theorem supporting_gradient (hcv : ConvexOn ℝ (interior K) f)
    (hdf : ContDiffOn ℝ 1 f (interior K)) {x y : E}
    (hx : x ∈ interior K) (hy : y ∈ interior K) :
    f x + inner ℝ (gradient f x) (y - x) ≤ f y := by
  rw [inner_gradient_left]
  have hd := (hdf.differentiableOn (by norm_num) x hx).differentiableAt
    (isOpen_interior.mem_nhds hx)
  exact hcv.add_lineDeriv_le hx hy (fun v => hd.hasFDerivAt.hasLineDerivAt v)

omit [FiniteDimensional ℝ E] in
private theorem strictlyMonotone_gradient (hcv : StrictConvexOn ℝ (interior K) f)
    (hdf : ContDiffOn ℝ 1 f (interior K)) :
    IsStrictlyMonotoneOn (gradient f) (interior K) := by
  intro x hx y hy hne
  let m := (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y
  have hm : m ∈ interior K := hcv.convexOn.1 hx hy (by norm_num) (by norm_num) (by norm_num)
  have hmid : f m < (1 / 2 : ℝ) • f x + (1 / 2 : ℝ) • f y :=
    hcv.2 hx hy hne (by norm_num) (by norm_num) (by norm_num)
  have h₁ := supporting_gradient hcv.convexOn hdf hx hm
  have h₂ := supporting_gradient hcv.convexOn hdf hy hm
  have he₁ : m - x = (-1 / 2 : ℝ) • (x - y) := by dsimp only [m]; module
  have he₂ : m - y = (1 / 2 : ℝ) • (x - y) := by dsimp only [m]; module
  rw [he₁, real_inner_smul_right] at h₁
  rw [he₂, real_inner_smul_right] at h₂
  simp only [smul_eq_mul] at hmid
  rw [inner_sub_left]
  linarith only [h₁, h₂, hmid]

omit [FiniteDimensional ℝ E] in
private theorem exists_upper_pairing (hcv : StrictConvexOn ℝ (interior K) f)
    (hdf : ContDiffOn ℝ 1 f (interior K))
    (honto : SurjOn (gradient f) (interior K) univ) (hm : IsMonotoneOperatorOn F K)
    {a : E} (ha : a ∈ interior K) (w : E) :
    ∃ B : ℝ, ∀ z ∈ interior K,
      inner ℝ (F z + gradient f z - w) (a - z) ≤ B := by
  obtain ⟨y, hy, hyw⟩ := honto (mem_univ (w - F a))
  refine ⟨f a - f y - inner ℝ (w - F a) (a - y), fun z hz => ?_⟩
  have h₁ := supporting_gradient hcv.convexOn hdf hz ha
  have h₂ := supporting_gradient hcv.convexOn hdf hy hz
  rw [hyw] at h₂
  have hmon := isMonotoneOperatorOn_iff.mp hm (interior_subset hz) (interior_subset ha)
  simp only [inner_sub_left, inner_sub_right, inner_add_left] at h₁ h₂ hmon ⊢
  linarith only [h₁, h₂, hmon]

omit [CompleteSpace E] in
private theorem bounded_of_pointwise_pairings {x : ℕ → E}
    (h : ∀ v : E, ∃ C : ℝ, ∀ k, inner ℝ v (x k) ≤ C) :
    ∃ R : ℝ, ∀ k, ‖x k‖ ≤ R := by
  let e := stdOrthonormalBasis ℝ E
  choose P hP using fun i => h (e i)
  choose N hN using fun i => h (-e i)
  let B (i : Fin (Module.finrank ℝ E)) := max (P i) (N i)
  have hrepr (k : ℕ) (i : Fin (Module.finrank ℝ E)) :
      ‖e.repr (x k) i‖ ≤ B i := by
    rw [OrthonormalBasis.repr_apply_apply, Real.norm_eq_abs, abs_le]
    have hp := (hP i k).trans (le_max_left (P i) (N i))
    have hn := (hN i k).trans (le_max_right (P i) (N i))
    rw [inner_neg_left] at hn
    exact ⟨by linarith only [hn], hp⟩
  let S := ∑ i, B i ^ 2
  refine ⟨S + 1, fun k => ?_⟩
  have hnS : 0 ≤ S := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [← e.repr.norm_map, EuclideanSpace.norm_sq_eq]
  have hs := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hrepr k i) 2)
  exact hs.trans (by nlinarith only [hnS, sq_nonneg S])

set_option maxHeartbeats 2200000 in
-- The estimate for the perturbations is uniform over a basis and its negatives.
/-- Theorem 12.7.10 of [facchinei2003finite], with continuity of the
monotone VI field on the zone as required by the limiting argument. -/
theorem theorem_12_7_10 (hcl : IsClosed K) (hK : Convex ℝ K) (hne : (interior K).Nonempty)
    (hF : ContinuousOn F K) (hm : IsMonotoneOperatorOn F K)
    (hcv : StrictConvexOn ℝ (interior K) f) (hdf : ContDiffOn ℝ 1 f (interior K))
    (honto : SurjOn (gradient f) (interior K) univ) :
    ∃ e : (interior K : Set E) ≃ₜ E, ∀ x : (interior K : Set E), e x = F x + gradient f x := by
  let G (z : E) := F z + gradient f z
  have hgrad : ContinuousOn (gradient f) (interior K) :=
    (toDual ℝ E).symm.continuous.comp_continuousOn
      (hdf.continuousOn_fderiv_of_isOpen isOpen_interior (by norm_num))
  have hgradmono := strictlyMonotone_gradient hcv hdf
  obtain ⟨eH, heH⟩ := exists_homeomorph_of_strictlyMonotoneOn_of_surjOn isOpen_interior
    hgrad hgradmono honto
  have hGcont : ContinuousOn G (interior K) := (hF.mono interior_subset).add hgrad
  have hGmono : IsStrictlyMonotoneOn G (interior K) := by
    intro x hx y hy hxy
    change 0 < inner ℝ (F x + gradient f x - (F y + gradient f y)) (x - y)
    rw [add_sub_add_comm, inner_add_left]
    exact add_pos_of_nonneg_of_pos (isMonotoneOperatorOn_iff.mp hm
      (interior_subset hx) (interior_subset hy)) (hgradmono hx hy hxy)
  refine exists_homeomorph_of_strictlyMonotoneOn_of_surjOn isOpen_interior hGcont hGmono
    (fun w _ => ?_)
  let t (k : ℕ) := (1 / 2 : ℝ) ^ k
  have ht (k : ℕ) : 0 < t k := pow_pos (by norm_num) _
  have ht₁ (k : ℕ) : t k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have ht₀ : Tendsto t atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num) (by norm_num)
  have hex (k : ℕ) : ∃ z ∈ interior K, G z + t k • z = w := by
    let Fk (z : E) := F z + t k • z
    have hFk : ContinuousOn Fk K := hF.add (continuous_id.const_smul _).continuousOn
    have hFmono : IsStronglyMonotoneOn Fk K := by
      refine isStronglyMonotoneOn_iff_exists_pos.mpr ⟨t k, ht k, ?_⟩
      apply (isStronglyMonotoneOnWith_real_iff Fk K (t k)).mpr
      intro x hx y hy
      change t k * ‖x - y‖ ^ 2 ≤ inner ℝ (F x + t k • x - (F y + t k • y)) (x - y)
      rw [add_sub_add_comm, ← smul_sub, inner_add_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq]
      exact le_add_of_nonneg_left (isMonotoneOperatorOn_iff.mp hm hx hy)
    obtain ⟨e, he⟩ := lemma_12_7_9 hcl hK hne hFk hFmono hgrad hgradmono honto
    let z := e.symm w
    refine ⟨z, z.prop, ?_⟩
    have hEz := he z
    rw [e.apply_symm_apply] at hEz
    dsimp only [G, Fk] at hEz ⊢
    calc
      _ = F z + t k • z + gradient f z := by abel
      _ = w := hEz.symm
  choose z hz heq using hex
  obtain ⟨a, ha⟩ := hne
  have hpointwise (v : E) : ∃ B : ℝ, ∀ k, inner ℝ v (z k) ≤ B := by
    obtain ⟨B, hB⟩ := exists_upper_pairing hcv hdf honto hm ha (w + v)
    refine ⟨B + inner ℝ v a + ‖a‖ ^ 2, fun k => ?_⟩
    have hmain := hB (z k) (hz k)
    have he : F (z k) + gradient f (z k) - (w + v) = -(t k • z k) - v := by
      have h := heq k
      dsimp only [G] at h
      rw [← h]
      abel
    rw [he, inner_sub_left, inner_neg_left, real_inner_smul_left, inner_sub_right,
      inner_sub_right, real_inner_self_eq_norm_sq] at hmain
    have hd : inner ℝ (z k) a - ‖z k‖ ^ 2 ≤ ‖a‖ ^ 2 := by
      have hc := (le_abs_self (inner ℝ (z k) a)).trans (abs_real_inner_le_norm (z k) a)
      nlinarith only [hc, sq_nonneg (‖z k‖ - ‖a‖ / 2), sq_nonneg ‖a‖]
    have hpay : t k * (inner ℝ (z k) a - ‖z k‖ ^ 2) ≤ ‖a‖ ^ 2 :=
      (mul_le_mul_of_nonneg_left hd (ht k).le).trans (mul_le_of_le_one_left (sq_nonneg _) (ht₁ k))
    linarith only [hmain, hpay]
  obtain ⟨R, hR⟩ := bounded_of_pointwise_pairings hpointwise
  obtain ⟨b, _, ψ, hψ, hb⟩ := (isCompact_closedBall (0 : E) R).tendsto_subseq fun k =>
    by simpa only [mem_closedBall, dist_zero_right] using hR k
  have hbK : b ∈ K := hcl.mem_of_tendsto hb
    (Eventually.of_forall fun k => interior_subset (hz (ψ k)))
  have hFt : Tendsto (fun k => F (z (ψ k))) atTop (𝓝 (F b)) :=
    (hF b hbK).tendsto.comp (tendsto_nhdsWithin_iff.mpr
      ⟨hb, Eventually.of_forall fun k => interior_subset (hz (ψ k))⟩)
  have hsmall := (ht₀.comp hψ.tendsto_atTop).smul hb
  rw [zero_smul] at hsmall
  have hHt : Tendsto (fun k => gradient f (z (ψ k))) atTop (𝓝 (w - F b)) := by
    have he := (tendsto_const_nhds (x := w)).sub (hFt.add hsmall)
    rw [add_zero] at he
    refine he.congr fun k => ?_
    simp only [Function.comp_apply]
    have hh := heq (ψ k)
    dsimp only [G] at hh
    rw [← hh]
    abel
  let b' := eH.symm (w - F b)
  have hEt : Tendsto (fun k => eH.symm (gradient f (z (ψ k)))) atTop (𝓝 b') :=
    (eH.symm.continuous.tendsto _).comp hHt
  have hb' : Tendsto (fun k => z (ψ k)) atTop (𝓝 b'.val) := by
    refine ((continuous_subtype_val.tendsto b').comp hEt).congr fun k => ?_
    change (eH.symm (gradient f (z (ψ k)))).val = z (ψ k)
    rw [← heH ⟨z (ψ k), hz (ψ k)⟩, eH.symm_apply_apply]
  have hh : b = b'.val := tendsto_nhds_unique hb hb'
  have hsol := heH b'
  change eH (eH.symm (w - F b)) = gradient f b'.val at hsol
  rw [eH.apply_symm_apply, ← hh] at hsol
  exact ⟨b, hh ▸ b'.prop, by dsimp only [G]; rw [← hsol]; abel⟩

end FacchineiPang.Chapter12
