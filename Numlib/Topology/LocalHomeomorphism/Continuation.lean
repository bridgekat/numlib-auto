/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Topology.IsLocalHomeomorph
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneContinuity
import Mathlib.Topology.Piecewise

/-!
# Continuation of lifts through a local homeomorphism
-/

open Filter Metric Set Topology

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
variable {f : X → Y} {q : ℝ → Y}

/-- A partially defined lift of the path has a limit in its domain at the
last time, and its limiting value lifts the endpoint of the path. -/
def HasPathContinuation (f : X → Y) (q : ℝ → Y) : Prop :=
  ∀ t ∈ Ioc (0 : ℝ) 1, ∀ p : ℝ → X,
    ContinuousOn p (Ico 0 t) → EqOn (f ∘ p) q (Ico 0 t) →
      ∃ x, Tendsto p (𝓝[Ico 0 t] t) (𝓝 x) ∧ f x = q t

private theorem IsLocalHomeomorph.exists_rightLift (hf : IsLocalHomeomorph f)
    (hq : ContinuousOn q (Icc 0 1)) {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    {x : X} (hx : f x = q a) :
    ∃ b ∈ Icc a 1, (a < 1 → a < b) ∧ ∃ p : ℝ → X,
      ContinuousOn p (Icc a b) ∧ EqOn (f ∘ p) q (Icc a b) ∧ p a = x := by
  obtain ⟨e, hxe, rfl⟩ := hf x
  have hqtarget : ∀ᶠ t in 𝓝[Icc (0 : ℝ) 1] a, q t ∈ e.target :=
    (hq a ha).tendsto (e.open_target.mem_nhds (hx ▸ e.map_source hxe))
  obtain ⟨ε, hε, hεq⟩ := Metric.mem_nhdsWithin_iff.mp hqtarget
  let b := min 1 (a + ε / 2)
  have hab : a ≤ b := le_min ha.2 (by linarith)
  have hb : b ≤ 1 := min_le_left _ _
  have hs : Icc a b ⊆ Icc (0 : ℝ) 1 := fun _ ht ↦ ⟨ha.1.trans ht.1, ht.2.trans hb⟩
  have htarget : MapsTo q (Icc a b) e.target := by
    intro t ht
    exact hεq ⟨by
      rw [mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
      have ht' := ht.2.trans (min_le_right 1 (a + ε / 2))
      linarith, hs ht⟩
  refine ⟨b, ⟨hab, hb⟩, fun h ↦ lt_min h (by linarith), e.symm ∘ q,
    e.symm.continuousOn.comp (hq.mono hs) htarget, fun t ht ↦ e.right_inv (htarget ht), ?_⟩
  rw [Function.comp_apply, ← hx, e.left_inv hxe]

/-- A local homeomorphism with continuation for a path admits a lift through
every preimage of its initial endpoint. The lift is unique on the unit interval. -/
theorem IsLocalHomeomorph.exists_lift_of_hasPathContinuation [T2Space X]
    (hf : IsLocalHomeomorph f) (hq : ContinuousOn q (Icc 0 1)) (hcont : HasPathContinuation f q)
    {x₀ : X} (hx : f x₀ = q 0) :
    ∃ p : ℝ → X, ContinuousOn p (Icc 0 1) ∧ EqOn (f ∘ p) q (Icc 0 1) ∧ p 0 = x₀ ∧
      ∀ v : ℝ → X, ContinuousOn v (Icc 0 1) → EqOn (f ∘ v) q (Icc 0 1) →
        v 0 = x₀ → EqOn p v (Icc 0 1) := by
  classical
  let T : Set ℝ := {s | s ∈ Icc 0 1 ∧ ∃ v : ℝ → X,
    ContinuousOn v (Icc 0 s) ∧ EqOn (f ∘ v) q (Icc 0 s) ∧ v 0 = x₀}
  have hTm {s : ℝ} (hs : s ∈ T) : s ∈ Icc (0 : ℝ) 1 := hs.1
  have hTb : BddAbove T := ⟨1, fun _ hs ↦ (hTm hs).2⟩
  have hTpos : ∃ t ∈ T, 0 < t := by
    obtain ⟨b, hb, hlt, p, hp, hEq, hinit⟩ := hf.exists_rightLift hq
      (show (0 : ℝ) ∈ Icc 0 1 by simp) hx
    exact ⟨b, ⟨hb, p, hp, hEq, hinit⟩, hlt zero_lt_one⟩
  have hTn : T.Nonempty := let ⟨t, ht, _⟩ := hTpos; ⟨t, ht⟩
  let a := sSup T
  have ha : a ∈ Ioc (0 : ℝ) 1 := by
    obtain ⟨t, ht, hta⟩ := hTpos
    exact ⟨hta.trans_le (le_csSup hTb ht), csSup_le hTn (fun _ hs ↦ (hTm hs).2)⟩
  have hchoose (t : ℝ) (ht : t ∈ Ico (0 : ℝ) a) : ∃ s ∈ T, t < s :=
    exists_lt_of_lt_csSup hTn ht.2
  have hex (s : ℝ) (hs : s ∈ T) : ∃ v : ℝ → X,
      ContinuousOn v (Icc 0 s) ∧ EqOn (f ∘ v) q (Icc 0 s) ∧ v 0 = x₀ := hs.2
  let lift (s : ℝ) (hs : s ∈ T) : ℝ → X := (hex s hs).choose
  have hlift (s : ℝ) (hs : s ∈ T) :
      ContinuousOn (lift s hs) (Icc 0 s) ∧ EqOn (f ∘ lift s hs) q (Icc 0 s) ∧
        lift s hs 0 = x₀ := (hex s hs).choose_spec
  have hsync {r s : ℝ} (hr : r ∈ T) (hs : s ∈ T) :
      EqOn (lift r hr) (lift s hs) (Icc 0 (min r s)) := by
    have hsubr : Icc 0 (min r s) ⊆ Icc 0 r := fun _ ht ↦
      ⟨ht.1, ht.2.trans (min_le_left _ _)⟩
    have hsubs : Icc 0 (min r s) ⊆ Icc 0 s := fun _ ht ↦
      ⟨ht.1, ht.2.trans (min_le_right _ _)⟩
    exact (T2Space.isSeparatedMap f).eqOn_of_comp_eqOn hf.isLocallyInjective isPreconnected_Icc
      ((hlift r hr).1.mono hsubr) ((hlift s hs).1.mono hsubs)
      (fun t ht ↦ ((hlift r hr).2.1 (hsubr ht)).trans ((hlift s hs).2.1 (hsubs ht)).symm)
      ⟨le_rfl, le_min (hTm hr).1 (hTm hs).1⟩ ((hlift r hr).2.2.trans (hlift s hs).2.2.symm)
  let p (t : ℝ) : X := if ht : t ∈ Ico (0 : ℝ) a then
      lift (hchoose t ht).choose (hchoose t ht).choose_spec.1 t else x₀
  have hp_eq {s : ℝ} (hs : s ∈ T) :
      EqOn p (lift s hs) (Ico (0 : ℝ) a ∩ Icc 0 s) := by
    intro t ht
    rw [show p t = _ from dite_eq_left ht.1]
    exact hsync (hchoose t ht.1).choose_spec.1 hs
      ⟨ht.1.1, le_min (hchoose t ht.1).choose_spec.2.le ht.2.2⟩
  have hp : ContinuousOn p (Ico 0 a) := by
    intro t ht
    obtain ⟨s, hs, hts⟩ := hchoose t ht
    rw [← continuousWithinAt_inter (s := Ico 0 a) (Iio_mem_nhds hts)]
    have hsub : Ico 0 a ∩ Iio s ⊆ Icc (0 : ℝ) s := fun _ hw ↦ ⟨hw.1.1, hw.2.le⟩
    have he : EqOn p (lift s hs) (Ico 0 a ∩ Iio s) :=
      fun w hw ↦ hp_eq hs ⟨hw.1, hsub hw⟩
    exact (((hlift s hs).1).mono hsub t ⟨ht, hts⟩).congr he (he ⟨ht, hts⟩)
  have hpq : EqOn (f ∘ p) q (Ico 0 a) := by
    intro t ht
    obtain ⟨s, hs, hts⟩ := hchoose t ht
    have hts' : t ∈ Icc 0 s := ⟨ht.1, hts.le⟩
    simpa only [Function.comp_apply, hp_eq hs ⟨ht, hts'⟩] using (hlift s hs).2.1 hts'
  have hp₀ : p 0 = x₀ := by
    obtain ⟨s, hs, hpos⟩ := hTpos
    exact (hp_eq hs ⟨⟨le_rfl, ha.1⟩, ⟨le_rfl, hpos.le⟩⟩).trans (hlift s hs).2.2
  obtain ⟨x, hlim, hfx⟩ := hcont a ha p hp hpq
  obtain ⟨b, hb, hlt, v, hv, hvq, hva⟩ :=
    hf.exists_rightLift hq ⟨ha.1.le, ha.2⟩ hfx
  let w := (Iio a).piecewise p v
  have hleft : Icc (0 : ℝ) b ∩ Iio a ⊆ Ico 0 a := fun _ ht ↦ ⟨ht.1.1, ht.2⟩
  have hright : Icc (0 : ℝ) b ∩ (Iio a)ᶜ ⊆ Icc a b := fun _ ht ↦
    ⟨le_of_not_gt ht.2, ht.1.2⟩
  have hw : ContinuousOn w (Icc 0 b) := by
    apply ContinuousOn.piecewise' _ _ (hp.mono hleft) (hv.mono hright)
    · intro t ht
      have ht' : t = a := by simpa only [frontier_Iio, mem_singleton_iff] using ht.2
      subst t
      simpa only [piecewise_eq_of_notMem _ _ _ (show a ∉ Iio a from lt_irrefl a), hva] using
        hlim.mono_left (nhdsWithin_mono a hleft)
    · intro t ht
      have ht' : t = a := by simpa only [frontier_Iio, mem_singleton_iff] using ht.2
      subst t
      simpa only [piecewise_eq_of_notMem _ _ _ (show a ∉ Iio a from lt_irrefl a)] using
        hv a ⟨le_rfl, hb.1⟩ |>.tendsto.mono_left (nhdsWithin_mono a hright)
  have hwq : EqOn (f ∘ w) q (Icc 0 b) := by
    intro t ht
    by_cases ht' : t ∈ Iio a
    · simpa only [Function.comp_apply, w, piecewise_eq_of_mem _ _ _ ht'] using hpq (hleft ⟨ht, ht'⟩)
    · simpa only [Function.comp_apply, w, piecewise_eq_of_notMem _ _ _ ht']
        using hvq (hright ⟨ht, ht'⟩)
  have hw₀ : w 0 = x₀ := by
    have hz : (0 : ℝ) ∈ Iio a := ha.1
    simpa only [w, piecewise_eq_of_mem _ _ _ hz] using hp₀
  have hbT : b ∈ T := ⟨⟨ha.1.le.trans hb.1, hb.2⟩, w, hw, hwq, hw₀⟩
  have hb₁ : b = 1 := by
    have hab' := le_csSup hTb hbT
    have h₁ : a = 1 := le_antisymm ha.2 (le_of_not_gt (fun h ↦ (hlt h).not_ge hab'))
    exact le_antisymm hb.2 (h₁ ▸ hb.1)
  subst b
  exact ⟨w, hw, hwq, hw₀, fun v hv hvq hv₀ ↦
    (T2Space.isSeparatedMap f).eqOn_of_comp_eqOn hf.isLocallyInjective isPreconnected_Icc hw hv
      (fun _ ht ↦ (hwq ht).trans (hvq ht).symm) (by simp) (hw₀.trans hv₀.symm)⟩

omit [TopologicalSpace Y] in
/-- Continuation only depends on the values of the path on the unit interval. -/
theorem HasPathContinuation.congr {q' : ℝ → Y} (h : HasPathContinuation f q)
    (he : EqOn q q' (Icc 0 1)) : HasPathContinuation f q' := by
  intro t ht p hp hpq
  have hsub : Ico (0 : ℝ) t ⊆ Icc 0 1 := fun _ hs ↦ ⟨hs.1, hs.2.le.trans ht.2⟩
  obtain ⟨a, ha, haq⟩ := h t ht p hp (fun s hs ↦ (hpq hs).trans (he (hsub hs)).symm)
  exact ⟨a, ha, haq.trans (he ⟨ht.1.le, ht.2⟩)⟩
