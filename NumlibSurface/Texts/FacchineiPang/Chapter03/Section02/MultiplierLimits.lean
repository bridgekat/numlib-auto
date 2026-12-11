/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Optimization.Constrained.MultiplierLimits
import NumlibSurface.Texts.FacchineiPang.Chapter03.Section02.MultiplierStability

/-!
# Section 3.2. Upper semicontinuity of VI multipliers
-/

open Filter Metric Set Constrained
open scoped Pointwise Topology

namespace FacchineiPang.Chapter03

open FacchineiPang.Chapter01

variable {n p m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "M" => ((Fin p → ℝ) × (Fin m → ℝ))

/-- **Proposition 3.2.2** of [facchinei2003finite]. At an MFCQ solution,
nearby solution fibers are nonempty and lie in the prescribed closed
thickening of the base multiplier set. -/
theorem proposition_3_2_2 {h : Fin p → E → ℝ} {g : Fin m → E → ℝ}
    {F : E → E} {x : E} (hq : SatisfiesMFCQ h g x)
    (hh : ∀ i, ContDiffAt ℝ 1 (h i) x) (hg : ∀ j, ContDiffAt ℝ 1 (g j) x)
    (hF : ContinuousWithinAt F (equation_1_3_4 h g) x)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N ∈ 𝓝 x, ∀ y ∈ N, definition_1_1_1 (equation_1_3_4 h g) F y →
      (viKKTMultiplierSet h g F y).Nonempty ∧
        viKKTMultiplierSet h g F y ⊆ viKKTMultiplierSet h g F x + closedBall (0 : M) ε := by
  have hnear := hq.eventually_viKKTMultiplier_close hh hg hF hε
  refine ⟨_, hnear, ?_⟩
  intro y hy hsol
  obtain ⟨hne, hclose⟩ := hy hsol
  refine ⟨hne, fun a ha => ?_⟩
  obtain ⟨b, hb, hab⟩ := hclose a ha
  refine Set.mem_add.mpr ⟨b, hb, a - b, ?_, by abel⟩
  simpa only [mem_closedBall, dist_eq_norm, sub_zero] using hab

/-- **Corollary 3.2.6** of [facchinei2003finite]. If the base multiplier set
is a singleton, the largest distance from it over nearby solution
multipliers converges to zero. -/
theorem corollary_3_2_6 {h : Fin p → E → ℝ} {g : Fin m → E → ℝ}
    {F : E → E} {x : E} {a : M}
    (hsol : definition_1_1_1 (equation_1_3_4 h g) F x)
    (hh : ∀ i, ContDiffAt ℝ 1 (h i) x) (hg : ∀ j, ContDiffAt ℝ 1 (g j) x)
    (hF : ContinuousWithinAt F (equation_1_3_4 h g) x)
    (ha : viKKTMultiplierSet h g F x = {a}) :
    Tendsto (fun y => sSup ((fun b => dist b a) '' viKKTMultiplierSet h g F y))
      (𝓝[{y | definition_1_1_1 (equation_1_3_4 h g) F y}] x) (𝓝 0) := by
  have hq : SatisfiesMFCQ h g x := (proposition_3_2_1_b hsol hh hg hF).mpr
    ⟨by rw [ha]; exact singleton_nonempty _, by rw [ha]; exact isCompact_singleton.isBounded⟩
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  refine eventually_nhdsWithin_iff.mpr ?_
  filter_upwards [hq.eventually_viKKTMultiplier_close hh hg hF (half_pos hε)] with y hy hyS
  obtain ⟨hne, hclose⟩ := hy hyS
  let C := (fun b : M => dist b a) '' viKKTMultiplierSet h g F y
  have hbound : ∀ c ∈ C, c ≤ ε / 2 := by
    rintro _ ⟨b, hb, rfl⟩
    obtain ⟨q, hq', hbq⟩ := hclose b hb
    have hqa : q = a := mem_singleton_iff.mp (ha ▸ (hq' : q ∈ viKKTMultiplierSet h g F x))
    simpa only [hqa] using hbq
  have hCb : BddAbove C := ⟨_, hbound⟩
  obtain ⟨b, hb⟩ := hne
  have hCne : C.Nonempty := ⟨_, mem_image_of_mem _ hb⟩
  have hC0 : 0 ≤ sSup C := dist_nonneg.trans (le_csSup hCb (mem_image_of_mem _ hb))
  change dist (sSup C) 0 < ε
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hC0]
  exact (csSup_le hCne hbound).trans_lt (half_lt_self hε)

/-- The MFCQ implication of **Lemma 3.2.8** of [facchinei2003finite]. -/
theorem lemma_3_2_8_mfcq {h : Fin p → E → ℝ} {g : Fin m → E → ℝ}
    {F : E → E} {x : E} (hq : SatisfiesMFCQ h g x)
    (hsol : definition_1_1_1 (equation_1_3_4 h g) F x)
    (hh : ∀ i, ContDiffAt ℝ 1 (h i) x) (hg : ∀ j, ContDiffAt ℝ 1 (g j) x)
    (hF : ContinuousWithinAt F (equation_1_3_4 h g) x) :
    HasFixedVISBCQAt F h g x :=
  hq.hasFixedVISBCQAt hsol hh hg hF

end FacchineiPang.Chapter03
