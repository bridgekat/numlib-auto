/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Optimization.Constrained.MultiplierStability

/-!
# Limits of variational inequality multipliers
-/

open Filter InnerProductSpace Metric Set
open scoped Topology

namespace Constrained

variable {E ι κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype ι] [Fintype κ]
variable {h : ι → E → ℝ} {g : κ → E → ℝ} {F : E → E} {x : E}

local notation "M" => ((ι → ℝ) × (κ → ℝ))

/-- Feasible limits of convergent primal and dual KKT points satisfy the
same KKT conditions when the field and constraint gradients are continuous. -/
theorem isVIKKTPoint_of_tendsto_primal_multiplier {α : Type*} {l : Filter α} [l.NeBot]
    {u : α → E} {v : α → M} {p : M}
    (hx : x ∈ feasible h g) (hu : Tendsto u l (𝓝 x)) (hv : Tendsto v l (𝓝 p))
    (hh : ∀ i, ContDiffAt ℝ 1 (h i) x) (hg : ∀ j, ContDiffAt ℝ 1 (g j) x)
    (hF : ContinuousWithinAt F (feasible h g) x)
    (hK : ∀ᶠ n in l, IsVIKKTPoint F h g (u n) (v n).1 (v n).2) :
    IsVIKKTPoint F h g x p.1 p.2 := by
  have huF : Tendsto u l (𝓝[feasible h g] x) :=
    tendsto_nhdsWithin_iff.mpr ⟨hu, hK.mono fun _ hp => hp.mem_feasible⟩
  have hgrad (f : E → ℝ) (hf : ContDiffAt ℝ 1 f x) : ContinuousAt (gradient f) x :=
    (toDual ℝ E).symm.continuous.continuousAt.comp (hf.continuousAt_fderiv one_ne_zero)
  have hv₁ (i : ι) : Tendsto (fun n => (v n).1 i) l (𝓝 (p.1 i)) :=
    (((continuous_apply i).comp continuous_fst).tendsto p).comp hv
  have hv₂ (j : κ) : Tendsto (fun n => (v n).2 j) l (𝓝 (p.2 j)) :=
    (((continuous_apply j).comp continuous_snd).tendsto p).comp hv
  have hEq (i : ι) : Tendsto (fun n => (v n).1 i • gradient (h i) (u n)) l
      (𝓝 (p.1 i • gradient (h i) x)) := (hv₁ i).smul ((hgrad _ (hh i)).tendsto.comp hu)
  have hIn (j : κ) : Tendsto (fun n => (v n).2 j • gradient (g j) (u n)) l
      (𝓝 (p.2 j • gradient (g j) x)) := (hv₂ j).smul ((hgrad _ (hg j)).tendsto.comp hu)
  have hL : Tendsto (fun n => vectorLagrangian F h g (u n) (v n).1 (v n).2) l
      (𝓝 (vectorLagrangian F h g x p.1 p.2)) :=
    ((hF.tendsto.comp huF).add (tendsto_finsetSum Finset.univ fun i _ => hEq i)).add
      (tendsto_finsetSum Finset.univ fun j _ => hIn j)
  have hL0 : Tendsto (fun n => vectorLagrangian F h g (u n) (v n).1 (v n).2) l (𝓝 0) :=
    tendsto_const_nhds.congr' (hK.mono fun _ hp => (isVIKKTPoint_iff.mp hp).2.1.symm)
  refine isVIKKTPoint_iff.mpr ⟨hx, tendsto_nhds_unique hL hL0,
    fun j => ge_of_tendsto (hv₂ j) (hK.mono fun _ hp => hp.nonneg j), fun j => ?_⟩
  have hMul := (hv₂ j).mul ((hg j).continuousAt.tendsto.comp hu)
  exact tendsto_nhds_unique hMul
    (tendsto_const_nhds.congr' (hK.mono fun _ hp => (hp.complementary j).symm))

/-- At an MFCQ solution, nearby VI solutions have nonempty multiplier sets,
and every multiplier is within any prescribed positive distance of a
base-point multiplier. -/
theorem IsMFCQPoint.eventually_viKKTMultiplier_close
    (hq : IsMFCQPoint h g x) (hh : ∀ i, ContDiffAt ℝ 1 (h i) x)
    (hg : ∀ j, ContDiffAt ℝ 1 (g j) x) (hF : ContinuousWithinAt F (feasible h g) x)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y in 𝓝 x, IsVariationalInequalitySolution F 0 0 (feasible h g) y →
      (∃ p : M, IsVIKKTPoint F h g y p.1 p.2) ∧
      ∀ p : M, IsVIKKTPoint F h g y p.1 p.2 →
        ∃ q : M, IsVIKKTPoint F h g x q.1 q.2 ∧ dist p q ≤ ε := by
  obtain ⟨c, _, hn⟩ := hq.eventually_mfcq_and_kktMultiplierSet_bounded hh hg hF
  suffices hclose : ∀ᶠ y in 𝓝 x, IsVariationalInequalitySolution F 0 0 (feasible h g) y →
      ∀ p : M, IsVIKKTPoint F h g y p.1 p.2 →
        ∃ q : M, IsVIKKTPoint F h g x q.1 q.2 ∧ dist p q ≤ ε by
    filter_upwards [hn, hclose] with y hy hy' hsol
    exact ⟨hy.2.1 hsol, hy' hsol⟩
  classical
  by_contra hc
  have hfreq : ∃ᶠ y in 𝓝 x, ¬ (IsVariationalInequalitySolution F 0 0 (feasible h g) y →
      ∀ p : M, IsVIKKTPoint F h g y p.1 p.2 →
        ∃ q : M, IsVIKKTPoint F h g x q.1 q.2 ∧ dist p q ≤ ε) := by
    simpa only [Filter.Frequently, not_not] using hc
  let r (n : ℕ) := (1 : ℝ) / ((n : ℝ) + 1)
  have hr (n : ℕ) : 0 < r n := by dsimp only [r]; positivity
  have hchoose (n : ℕ) :
      ∃ (y : E) (p : M), y ∈ ball x (r n) ∧ IsVIKKTPoint F h g y p.1 p.2 ∧
        p ∈ closedBall 0 c ∧ ∀ q : M, IsVIKKTPoint F h g x q.1 q.2 → ε < dist p q := by
    obtain ⟨y, ⟨hy, hny⟩, hb⟩ := ((hfreq.and_eventually hn).and_eventually
      (ball_mem_nhds x (hr n))).exists
    push Not at hy
    obtain ⟨_, p, hp, hp'⟩ := hy
    exact ⟨y, p, hb, hp, by rw [mem_closedBall, dist_zero_right]; exact hny.2.2 p hp, hp'⟩
  choose y p hy hK hp hbad using hchoose
  have hyl : Tendsto y atTop (𝓝 x) := by
    refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_)
      tendsto_one_div_add_atTop_nhds_zero_nat)
    exact (show dist (y n) x < r n from hy n).le
  obtain ⟨q, _, φ, hφ, hq'⟩ := (isCompact_closedBall (0 : M) c).tendsto_subseq hp
  have hKq := isVIKKTPoint_of_tendsto_primal_multiplier hq.1 (hyl.comp hφ.tendsto_atTop)
    hq' hh hg hF (Eventually.of_forall fun n => hK (φ n))
  have hdist : Tendsto (fun n => dist (p (φ n)) q) atTop (𝓝 0) := by
    simpa only [dist_self, Function.comp_apply] using hq'.dist (tendsto_const_nhds (x := q))
  obtain ⟨n, hn'⟩ := (hdist.eventually (gt_mem_nhds hε)).exists
  exact (hbad (φ n) q hKq).not_gt hn'

omit [FiniteDimensional ℝ E] in
/-- The fixed-problem sequentially bounded constraint qualification.
Every convergent sequence of solutions admits a bounded choice of
multipliers from some index onward. -/
def HasFixedVISBCQAt [CompleteSpace E] (F : E → E) (h : ι → E → ℝ) (g : κ → E → ℝ)
    (x : E) : Prop :=
  IsVariationalInequalitySolution F 0 0 (feasible h g) x ∧
    ∀ u : ℕ → E, (∀ k, IsVariationalInequalitySolution F 0 0 (feasible h g) (u k)) →
      Tendsto u atTop (𝓝 x) →
        ∃ p : ℕ → M, Bornology.IsBounded (Set.range p) ∧
          ∀ᶠ k in atTop, IsVIKKTPoint F h g (u k) (p k).1 (p k).2

/-- Mangasarian–Fromovitz implies the fixed-problem sequential qualification. -/
theorem IsMFCQPoint.hasFixedVISBCQAt (hq : IsMFCQPoint h g x)
    (hx : IsVariationalInequalitySolution F 0 0 (feasible h g) x)
    (hh : ∀ i, ContDiffAt ℝ 1 (h i) x) (hg : ∀ j, ContDiffAt ℝ 1 (g j) x)
    (hF : ContinuousWithinAt F (feasible h g) x) :
    HasFixedVISBCQAt F h g x := by
  classical
  refine ⟨hx, fun u hu hut => ?_⟩
  obtain ⟨c, hc, hn⟩ := hq.eventually_mfcq_and_kktMultiplierSet_bounded hh hg hF
  let P (k : ℕ) (p : M) := IsVIKKTPoint F h g (u k) p.1 p.2 ∧ ‖p‖ ≤ c
  have hp : ∀ᶠ k in atTop, ∃ p, P k p := by
    filter_upwards [hut.eventually hn] with k hk
    obtain ⟨p, hp⟩ := hk.2.1 (hu k)
    exact ⟨p, hp, hk.2.2 p hp⟩
  let p (k : ℕ) := if hP : ∃ q, P k q then hP.choose else 0
  refine ⟨p, (isCompact_closedBall (0 : M) c).isBounded.subset ?_, ?_⟩
  · rintro _ ⟨k, rfl⟩
    rw [mem_closedBall, dist_zero_right]
    by_cases hk : ∃ q, P k q
    · simpa only [p, dite_eq_left hk] using hk.choose_spec.2
    · simpa only [p, dite_eq_right hk, norm_zero] using hc.le
  · filter_upwards [hp] with k hk
    simpa only [p, dite_eq_left hk] using hk.choose_spec.1

end Constrained
