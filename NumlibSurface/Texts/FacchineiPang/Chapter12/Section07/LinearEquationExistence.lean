/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Topology.Connected.Clopen
import Numlib.Analysis.Variational.Inequality.StrictMonotoneOpen
import NumlibSurface.Texts.FacchineiPang.Chapter12.Section07.LinearProximal

/-!
# Existence of a linearly constrained proximal step

The penalty slopes force a monotone growth bound at infinity and a
blow-up in the pairing with a strict reference point at the boundary.
-/

open Set Filter Metric InnerProductSpace
open scoped Topology

namespace FacchineiPang.Chapter12

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [Fintype ι]

local notation "Y" => EuclideanSpace ℝ ι

private theorem scalarPenalty_pair_nonneg {t s : ℝ} (ht : 0 < t) (hs : 0 < s) :
    0 ≤ (t - s) * linearPenaltySlope t s := by
  have he : (t - s) * linearPenaltySlope t s = (t - s) ^ 2 * (2 + s / t) := by
    unfold linearPenaltySlope
    field_simp
    ring
  rw [he]
  positivity

private theorem scalarPenalty_difference_le {t u : ℝ} (ht : 0 < t) (hu : 0 < u) (s : ℝ) :
    2 * (t - u) ^ 2 ≤ (t - u) * (linearPenaltySlope t s - linearPenaltySlope u s) := by
  have he : (t - u) * (linearPenaltySlope t s - linearPenaltySlope u s) =
      2 * (t - u) ^ 2 + s ^ 2 * (t - u) ^ 2 / (t * u) := by
    unfold linearPenaltySlope
    field_simp
    ring
  rw [he]
  exact le_add_of_nonneg_right (by positivity)

omit [FiniteDimensional ℝ E] in
private theorem penaltyGradient_strong_pairing (A : E →L[ℝ] Y) (b : Y) (a : E)
    {x y : E} (hx : x ∈ linearVIStrictRegion A b) (hy : y ∈ linearVIStrictRegion A b) :
    2 * ‖A (x - y)‖ ^ 2 ≤
      inner ℝ (linearPenaltyGradient A b x a - linearPenaltyGradient A b y a) (x - y) := by
  have he : inner ℝ (linearPenaltyGradient A b y a) (x - y) =
      -inner ℝ (linearPenaltyGradient A b y a) (y - x) := by
    rw [← inner_neg_right, neg_sub]
  rw [inner_sub_left, he, sub_neg_eq_add, linearPenaltyGradient_inner, linearPenaltyGradient_inner,
    ← Finset.sum_add_distrib, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hl : (A (x - y)) i = -(linearSlack A b x i - linearSlack A b y i) := by
    simp only [linearSlack, map_sub, PiLp.sub_apply]
    ring
  have hr : (linearSlack A b x i - linearSlack A b y i) *
      linearPenaltySlope (linearSlack A b x i) (linearSlack A b a i) +
      (linearSlack A b y i - linearSlack A b x i) *
        linearPenaltySlope (linearSlack A b y i) (linearSlack A b a i) =
    (linearSlack A b x i - linearSlack A b y i) *
      (linearPenaltySlope (linearSlack A b x i) (linearSlack A b a i) -
        linearPenaltySlope (linearSlack A b y i) (linearSlack A b a i)) := by ring
  rw [hl, neg_sq, hr]
  exact scalarPenalty_difference_le (hx i) (hy i) _

omit [CompleteSpace E] [FiniteDimensional ℝ E] [Fintype ι] in
private theorem continuous_slack_coordinate (A : E →L[ℝ] Y) (b : Y) (i : ι) :
    Continuous (fun x => linearSlack A b x i) :=
  continuous_const.sub ((PiLp.continuous_apply 2 (fun _ : ι => ℝ) i).comp A.continuous)

omit [FiniteDimensional ℝ E] in
private theorem penaltyGradient_continuousOn (A : E →L[ℝ] Y) (b : Y) (a : E) :
    ContinuousOn (fun x => linearPenaltyGradient A b x a) (linearVIStrictRegion A b) := by
  have hℓ (i : ι) := (continuous_slack_coordinate A b i).continuousOn
    (s := linearVIStrictRegion A b)
  have hgrad : ContinuousOn (fun x i =>
      linearPenaltySlope (linearSlack A b x i) (linearSlack A b a i))
      (linearVIStrictRegion A b) := by
    apply continuousOn_pi.2
    intro i
    unfold linearPenaltySlope
    exact ((continuousOn_const.mul (hℓ i)).sub continuousOn_const).sub
      (continuousOn_const.div (hℓ i) fun x hx => (hx i).ne')
  exact A.adjoint.continuous.neg.comp_continuousOn
    ((PiLp.continuous_toLp 2 (fun _ : ι => ℝ)).comp_continuousOn hgrad)

set_option maxHeartbeats 2700000 in
-- Boundary exclusion passes to the limit after multiplying one slack pairing by that slack.
/-- Theorem 12.7.16 of [facchinei2003finite]. With an injective constraint
map and a strict feasible point, the penalized equation is solvable in
the feasible interior for every right-hand side. -/
theorem theorem_12_7_16 (A : E →L[ℝ] Y) (b : Y) (hA : Function.Injective A)
    {F : E → E} (hF : ContinuousOn F (linearVIRegion A b))
    (hmon : IsMonotoneOperatorOn F (linearVIRegion A b))
    {a : E} (ha : a ∈ linearVIStrictRegion A b) :
    SurjOn (fun x => F x + gradient (fun y => linearPenalty A b y a) x)
      (interior (linearVIRegion A b)) univ := by
  let S := linearVIStrictRegion A b
  let H (x : E) := linearPenaltyGradient A b x a
  let G (x : E) := F x + H x
  have hsub : S ⊆ linearVIRegion A b := fun x hx i => (hx i).le
  obtain ⟨C, hC, hCnorm⟩ := linearVI_norm_le A hA
  have hGcont : ContinuousOn G S := (hF.mono hsub).add (penaltyGradient_continuousOn A b a)
  have hmono {x y : E} (hx : x ∈ S) (hy : y ∈ S) :
      2 * ‖A (x - y)‖ ^ 2 ≤ inner ℝ (G x - G y) (x - y) := by
    change 2 * ‖A (x - y)‖ ^ 2 ≤ inner ℝ (F x + H x - (F y + H y)) (x - y)
    rw [add_sub_add_comm, inner_add_left]
    exact (penaltyGradient_strong_pairing A b a hx hy).trans
      (le_add_of_nonneg_left (isMonotoneOperatorOn_iff.mp hmon (hsub hx) (hsub hy)))
  have hsG : IsStrictlyMonotoneOn G S := by
    intro x hx y hy hne
    have hnon : A (x - y) ≠ 0 := by
      intro hz
      exact hne (sub_eq_zero.mp (hA (by rw [hz, map_zero])))
    exact (mul_pos (by norm_num) (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hnon))).trans_le
      (hmono hx hy)
  have hnorm {x y : E} (hx : x ∈ S) (hy : y ∈ S) :
      ‖x - y‖ ≤ (C ^ 2 / 2) * ‖G x - G y‖ := by
    by_cases he : x = y
    · simp [he]
    · have hd : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr he)
      have hb := (hmono hx hy).trans
        ((le_abs_self _).trans (abs_real_inner_le_norm (G x - G y) (x - y)))
      have hC' := pow_le_pow_left₀ (norm_nonneg _) (hCnorm (x - y)) 2
      rw [mul_pow] at hC'
      have hB := mul_le_mul_of_nonneg_left hb (sq_nonneg C)
      apply le_of_mul_le_mul_right _ hd
      nlinarith only [hC', hB]
  have hopen : IsOpen (G '' S) := by
    have ho := isOpenMap_subtype_of_strictlyMonotoneOn
      (isOpen_linearVIStrictRegion A b) hGcont hsG (univ : Set S) isOpen_univ
    have he : (fun x : S => G x) '' univ = G '' S := by
      ext y
      constructor
      · rintro ⟨x, -, rfl⟩
        exact ⟨x, x.prop, rfl⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨⟨x, hx⟩, mem_univ _, rfl⟩
    rwa [he] at ho
  have hclosed : IsClosed (G '' S) := by
    apply IsSeqClosed.isClosed
    intro r z hr hrz
    choose x hx he using hr
    obtain ⟨M, hM⟩ := (isBounded_range_of_tendsto _ hrz).exists_norm_le
    have hball (n : ℕ) : x n ∈ closedBall a ((C ^ 2 / 2) * (M + ‖G a‖)) := by
      rw [mem_closedBall, dist_eq_norm]
      apply (hnorm (hx n) ha).trans
      have hle := (norm_sub_le (r n) (G a)).trans (add_le_add (hM _ (mem_range_self n)) le_rfl)
      rw [he n]
      exact mul_le_mul_of_nonneg_left hle (by positivity)
    obtain ⟨p, _, ψ, hψ, hp⟩ := (isCompact_closedBall a _).tendsto_subseq hball
    have hpK : p ∈ linearVIRegion A b := (isClosed_linearVIRegion A b).mem_of_tendsto hp
      (Eventually.of_forall fun k => hsub (hx (ψ k)))
    have hFnext : Tendsto (fun k => F (x (ψ k))) atTop (𝓝 (F p)) :=
      (hF p hpK).tendsto.comp (tendsto_nhdsWithin_iff.mpr
        ⟨hp, Eventually.of_forall fun k => hsub (hx (ψ k))⟩)
    have hHnext : Tendsto (fun k => H (x (ψ k))) atTop (𝓝 (z - F p)) := by
      refine ((hrz.comp hψ.tendsto_atTop).sub hFnext).congr fun k => ?_
      change r (ψ k) - F (x (ψ k)) = H (x (ψ k))
      rw [← he (ψ k)]
      dsimp only [G]
      abel
    have hpair : Tendsto (fun k => inner ℝ (H (x (ψ k))) (x (ψ k) - a)) atTop
        (𝓝 (inner ℝ (z - F p) (p - a))) := hHnext.inner (hp.sub_const a)
    obtain ⟨R, hR⟩ := (isBounded_range_of_tendsto _ hpair).exists_norm_le
    have hpS : p ∈ S := by
      intro i
      by_contra hn
      have hzi : linearSlack A b p i = 0 := le_antisymm (le_of_not_gt hn) (hpK i)
      let t (k : ℕ) := linearSlack A b (x (ψ k)) i
      let s := linearSlack A b a i
      have hs : 0 < s := ha i
      have ht (k : ℕ) : 0 < t k := hx (ψ k) i
      have htlim : Tendsto t atTop (𝓝 0) := by
        simpa only [t, Function.comp_def, hzi] using (continuous_slack_coordinate A b i).tendsto p
          |>.comp hp
      have hcoord (k : ℕ) : (t k - s) * linearPenaltySlope (t k) s ≤ R := by
        calc
          _ ≤ inner ℝ (H (x (ψ k))) (x (ψ k) - a) := by
            change _ ≤ inner ℝ (linearPenaltyGradient A b (x (ψ k)) a) (x (ψ k) - a)
            rw [linearPenaltyGradient_inner]
            exact Finset.single_le_sum
              (fun j _ => scalarPenalty_pair_nonneg (hx (ψ k) j) (ha j)) (Finset.mem_univ i)
          _ ≤ R := (le_abs_self _).trans (hR _ (mem_range_self k))
      have hscaled (k : ℕ) : (t k - s) * (2 * t k ^ 2 - s * t k - s ^ 2) ≤ R * t k := by
        have he : (t k - s) * linearPenaltySlope (t k) s * t k =
            (t k - s) * (2 * t k ^ 2 - s * t k - s ^ 2) := by
          unfold linearPenaltySlope
          field_simp [(ht k).ne']
        rw [← he]
        exact mul_le_mul_of_nonneg_right (hcoord k) (ht k).le
      have hl := (htlim.sub_const s).mul
        ((((htlim.pow 2).const_mul 2).sub (htlim.const_mul s)).sub_const (s ^ 2))
      have hb := le_of_tendsto_of_tendsto' hl (htlim.const_mul R) hscaled
      simp only [zero_sub, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, sub_zero,
        neg_mul_neg] at hb
      exact (mul_pos hs (sq_pos_of_pos hs)).not_ge hb
    have hGt : Tendsto (fun k => G (x (ψ k))) atTop (𝓝 (G p)) :=
      (hGcont p hpS).tendsto.comp (tendsto_nhdsWithin_iff.mpr
        ⟨hp, Eventually.of_forall fun k => hx (ψ k)⟩)
    exact ⟨p, hpS, tendsto_nhds_unique hGt
      ((hrz.comp hψ.tendsto_atTop).congr fun k => (he (ψ k)).symm)⟩
  have hne : (G '' S).Nonempty := (show S.Nonempty from ⟨a, ha⟩).image G
  have hGonto : SurjOn G S univ := le_of_eq (IsClopen.eq_univ ⟨hclosed, hopen⟩ hne).symm
  rw [← linearVIStrictRegion_eq_interior A b ⟨a, ha⟩]
  intro y hy
  obtain ⟨x, hx, he⟩ := hGonto hy
  refine ⟨x, hx, ?_⟩
  change F x + gradient (fun z => linearPenalty A b z a) x = y
  rw [gradient_linearPenalty A b hx ha]
  exact he

end FacchineiPang.Chapter12
