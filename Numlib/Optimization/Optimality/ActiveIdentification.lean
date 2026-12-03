/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Identification of active constraints

A continuous threshold that goes to zero more slowly than the distance
to a compact reference fiber identifies the active constraints on a
uniform neighborhood. A singleton multiplier fiber also permits
identification of its support.
-/

open Filter Metric Set
open scoped NNReal Topology

namespace Optimization

variable {X M ι : Type*} [MetricSpace X] [MetricSpace M]

/-- Sum of the primal distance and the distance to the multiplier fiber. -/
noncomputable def primalMultiplierDistance (a : X) (A : Set M) (z : X × M) : ℝ :=
  dist z.1 a + infDist z.2 A

/-- A threshold vanishes on the reference fiber and dominates the distance
to it at every fixed rate as points approach that fiber. -/
def IsIdentificationFunction (a : X) (A : Set M) (ρ : X × M → ℝ) : Prop :=
  Continuous ρ ∧ (∀ z, 0 ≤ ρ z) ∧ (∀ m ∈ A, ρ (a, m) = 0) ∧
    ∀ m ∈ A, Tendsto (fun z ↦ ρ z / primalMultiplierDistance a A z)
      (𝓝[({a} ×ˢ A)ᶜ] (a, m)) atTop

/-- Indices whose constraint values lie above the negative threshold. -/
def identifiedActiveSet (g : ι → X → ℝ) (ρ : X × M → ℝ) (z : X × M) : Set ι :=
  {i | -ρ z ≤ g i z.1}

/-- Near a point of the reference fiber, the threshold bounds every
fixed multiple of the distance to the fiber. -/
theorem IsIdentificationFunction.eventually_rate {a : X} {A : Set M} {ρ : X × M → ℝ}
    (hρ : IsIdentificationFunction a A ρ) {m : M} (hm : m ∈ A) (C : ℝ) :
    ∀ᶠ z in 𝓝 (a, m), C * primalMultiplierDistance a A z ≤ ρ z := by
  have h :=
    eventually_nhdsWithin_iff.mp ((hρ.2.2.2 m hm).eventually_ge_atTop C)
  filter_upwards [h] with z hz
  by_cases hzA : z ∈ {a} ×ˢ A
  · have hz₁ : z.1 = a := hzA.1
    have hz₂ : z.2 ∈ A := hzA.2
    simpa only [primalMultiplierDistance, hz₁, dist_self, infDist_zero_of_mem hz₂,
      add_zero, mul_zero] using hρ.2.1 z
  · have hD : 0 ≤ primalMultiplierDistance a A z := add_nonneg dist_nonneg infDist_nonneg
    rcases hD.eq_or_lt with hD₀ | hD₀
    · simpa only [← hD₀, mul_zero] using hρ.2.1 z
    · exact (le_div_iff₀ hD₀).mp (hz hzA)

private theorem IsIdentificationFunction.eventually_activeSet [Finite ι]
    {g : ι → X → ℝ} {a : X} {A : Set M} {ρ : X × M → ℝ}
    (hg : ∀ i, g i a ≤ 0)
    (hLip : ∀ i, ∃ L : ℝ≥0, ∃ U ∈ 𝓝 a, LipschitzOnWith L (g i) U)
    (hρ : IsIdentificationFunction a A ρ) {m : M} (hm : m ∈ A) :
    ∀ᶠ z in 𝓝 (a, m), identifiedActiveSet g ρ z = {i | g i a = 0} := by
  have hf (i : ι) : ∀ᶠ z in 𝓝 (a, m), (-ρ z ≤ g i z.1 ↔ g i a = 0) := by
    obtain ⟨L, U, hU, hLU⟩ := hLip i
    by_cases hi : g i a = 0
    · filter_upwards [continuous_fst.continuousAt.eventually hU,
        hρ.eventually_rate hm (L : ℝ)] with z hz hr
      have hdist := hLU.dist_le_mul z.1 hz a (mem_of_mem_nhds hU)
      rw [Real.dist_eq, hi, sub_zero] at hdist
      have hD : dist z.1 a ≤ primalMultiplierDistance a A z :=
        le_add_of_nonneg_right infDist_nonneg
      have hh := (neg_le_abs (g i z.1)).trans (hdist.trans
        ((mul_le_mul_of_nonneg_left hD L.coe_nonneg).trans hr))
      exact ⟨fun _ ↦ hi, fun _ ↦ by linarith only [hh]⟩
    · have hh : ContinuousAt (g i) a := hLU.continuousOn.continuousAt hU
      have hcont : ContinuousAt (fun z : X × M ↦ g i z.1 + ρ z) (a, m) :=
        (hh.comp continuous_fst.continuousAt).add hρ.1.continuousAt
      have hval : g i a + ρ (a, m) < 0 := by
        rw [hρ.2.2.1 m hm, add_zero]
        exact lt_of_le_of_ne (hg i) hi
      filter_upwards [hcont.eventually (gt_mem_nhds hval)] with z hz
      exact ⟨fun h ↦ False.elim (by linarith only [hz, h]), fun h ↦ (hi h).elim⟩
  filter_upwards [eventually_all.mpr hf] with z hz
  exact Set.ext hz

private theorem compact_uniform_primalMultiplierDistance {a : X} {A : Set M}
    (hA : IsCompact A) (hne : A.Nonempty) {P : Set (X × M)}
    (hP : ∀ m ∈ A, P ∈ 𝓝 (a, m)) :
    ∃ ε > (0 : ℝ), ∀ z, primalMultiplierDistance a A z ≤ ε → z ∈ P := by
  have hcompact : IsCompact ({a} ×ˢ A) := isCompact_singleton.prod hA
  have hsub : {a} ×ˢ A ⊆ interior P := by
    rintro ⟨x, m⟩ hz
    have hxa : x = a := hz.1
    subst x
    exact mem_interior_iff_mem_nhds.mpr (hP m hz.2)
  obtain ⟨δ, hδ, hδP⟩ := hcompact.exists_thickening_subset_open isOpen_interior hsub
  refine ⟨δ / 2, half_pos hδ, fun z hz ↦ interior_subset (hδP ?_)⟩
  obtain ⟨m, hm, hdist⟩ := hA.exists_infDist_eq_dist hne z.2
  rw [mem_thickening_iff_infDist_lt (singleton_nonempty _ |>.prod hne)]
  calc
    infDist z ({a} ×ˢ A) ≤ dist z (a, m) := infDist_le_dist_of_mem ⟨rfl, hm⟩
    _ ≤ primalMultiplierDistance a A z := by
      rw [Prod.dist_eq, primalMultiplierDistance, hdist]
      exact max_le (le_add_of_nonneg_right dist_nonneg) (le_add_of_nonneg_left dist_nonneg)
    _ < δ := hz.trans_lt (half_lt_self hδ)

/-- Thresholding the inequalities identifies the active set throughout
a uniform neighborhood of the compact reference fiber. -/
theorem IsIdentificationFunction.exists_uniform_activeSet [Finite ι]
    {g : ι → X → ℝ} {a : X} {A : Set M} {ρ : X × M → ℝ}
    (hg : ∀ i, g i a ≤ 0)
    (hLip : ∀ i, ∃ L : ℝ≥0, ∃ U ∈ 𝓝 a, LipschitzOnWith L (g i) U)
    (hρ : IsIdentificationFunction a A ρ) (hA : IsCompact A) (hne : A.Nonempty) :
    ∃ ε > (0 : ℝ), ∀ z, primalMultiplierDistance a A z ≤ ε →
      identifiedActiveSet g ρ z = {i | g i a = 0} :=
  compact_uniform_primalMultiplierDistance hA hne
    (fun _ hm ↦ hρ.eventually_activeSet hg hLip hm)

/-- With a singleton multiplier fiber, strict inequality in the multiplier
threshold identifies its support, including at the reference point. -/
theorem IsIdentificationFunction.exists_uniform_multiplier_support [Finite ι]
    {g : ι → X → ℝ} {lam : ι → M → ℝ} {a : X} {m : M} {ρ : X × M → ℝ}
    (hg : ∀ i, g i a ≤ 0)
    (hLip : ∀ i, ∃ L : ℝ≥0, ∃ U ∈ 𝓝 a, LipschitzOnWith L (g i) U)
    (hρ : IsIdentificationFunction a {m} ρ)
    (hlam : ∀ i, LipschitzWith 1 (lam i))
    (hpos : ∀ i, 0 ≤ lam i m) (hcomp : ∀ i, 0 < lam i m → g i a = 0) :
    ∃ ε > (0 : ℝ), ∀ z, primalMultiplierDistance a {m} z ≤ ε →
      {i ∈ identifiedActiveSet g ρ z | ρ z < lam i z.2} = {i | lam i m ≠ 0} := by
  refine compact_uniform_primalMultiplierDistance (a := a)
    (P := {z | {i ∈ identifiedActiveSet g ρ z | ρ z < lam i z.2} = {i | lam i m ≠ 0}})
    isCompact_singleton (singleton_nonempty m) ?_
  intro m' hm'
  have hme : m' = m := hm'
  subst m'
  have hlamPos (i : ι) : ∀ᶠ z in 𝓝 (a, m), (ρ z < lam i z.2 ↔ lam i m ≠ 0) := by
    by_cases hi : lam i m = 0
    · filter_upwards [hρ.eventually_rate (mem_singleton m) 1] with z hz
      have hd := (hlam i).dist_le_mul z.2 m
      rw [Real.dist_eq, hi, sub_zero, NNReal.coe_one, one_mul] at hd
      have hD : dist z.2 m ≤ primalMultiplierDistance a {m} z := by
        rw [primalMultiplierDistance, infDist_singleton]
        exact le_add_of_nonneg_left dist_nonneg
      have hle := (le_abs_self _).trans (hd.trans (hD.trans (by simpa only [one_mul] using hz)))
      exact ⟨fun h ↦ False.elim (h.not_ge hle), fun h ↦ (h hi).elim⟩
    · have hlt : ρ (a, m) < lam i m := by
        rw [hρ.2.2.1 m (mem_singleton m)]
        exact lt_of_le_of_ne (hpos i) (Ne.symm hi)
      have he := hρ.1.continuousAt.eventually_lt
        (((hlam i).continuous.comp continuous_snd).continuousAt) hlt
      exact he.mono fun _ hz ↦ ⟨fun _ ↦ hi, fun _ ↦ hz⟩
  filter_upwards [hρ.eventually_activeSet hg hLip (mem_singleton m),
    eventually_all.mpr hlamPos] with z hz hlamz
  ext i
  rw [hz]
  change (g i a = 0 ∧ ρ z < lam i z.2) ↔ lam i m ≠ 0
  exact ⟨fun hi ↦ (hlamz i).mp hi.2, fun hi ↦
    ⟨hcomp i (lt_of_le_of_ne (hpos i) (Ne.symm hi)), (hlamz i).mpr hi⟩⟩

end Optimization
