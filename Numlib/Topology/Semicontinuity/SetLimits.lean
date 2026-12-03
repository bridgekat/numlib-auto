/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Semicontinuity.Hemicontinuity

/-!
# Inner and outer limits of multifunctions

The inner limit consists of points approximated by the values eventually, whereas the outer
limit consists of limits of graph points. For closed values, equality of the inner limit with
the value is lower hemicontinuity. Equality for the outer limit is sequential closedness at
the given input. Local boundedness and properness of the range turn the latter into upper
hemicontinuity.
-/

open Set Filter Metric
open scoped Topology

namespace Multifunction

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {Φ : X → Set Y} {x : X}

/-- A multifunction is closed at $x$ when convergent graph sequences over inputs tending to $x$
give points of the value at $x$. -/
def IsClosedAt (Φ : X → Set Y) (x : X) : Prop :=
  ∀ (u : ℕ → X), Tendsto u atTop (𝓝 x) →
    ∀ (v : ℕ → Y), (∀ k, v k ∈ Φ (u k)) →
      ∀ y, Tendsto v atTop (𝓝 y) → y ∈ Φ x

/-- The outer limit at $x$ is the fiber over $x$ of the closure of the graph. -/
def outerLimit (Φ : X → Set Y) (x : X) : Set Y :=
  {y | (x, y) ∈ closure {p : X × Y | p.2 ∈ Φ p.1}}

/-- Each value belongs to the outer limit at the same input. -/
theorem subset_outerLimit : Φ x ⊆ outerLimit Φ x := fun _ hy => subset_closure hy

/-- Sequential closedness means that the outer limit equals the value at the given input. -/
theorem isClosedAt_iff_outerLimit_eq [FrechetUrysohnSpace (X × Y)] :
    IsClosedAt Φ x ↔ outerLimit Φ x = Φ x := by
  constructor
  · intro h
    refine Subset.antisymm ?_ subset_outerLimit
    intro y hy
    obtain ⟨w, hw, ht⟩ := mem_closure_iff_seq_limit.1 hy
    exact h (fun k => (w k).1) (continuous_fst.continuousAt.tendsto.comp ht) (fun k => (w k).2) hw y
      (continuous_snd.continuousAt.tendsto.comp ht)
  · intro h u hu v hv y hy
    rw [← h]
    exact mem_closure_iff_seq_limit.2 ⟨fun k => (u k, v k), hv, hu.prodMk_nhds hy⟩

section Metric

variable {X Y : Type*} [TopologicalSpace X] [PseudoMetricSpace Y] {Φ : X → Set Y} {x : X}

/-- A multifunction is locally bounded when all values in some neighborhood are contained in
one bounded set. Empty values impose no constraint. -/
def LocallyBoundedAt (Φ : X → Set Y) (x : X) : Prop :=
  ∃ B : Set Y, Bornology.IsBounded B ∧ ∀ᶠ x' in 𝓝 x, Φ x' ⊆ B

/-- The inner limit consists of points whose every neighborhood eventually intersects the
values. Using balls gives the metric formulation. -/
def innerLimit (Φ : X → Set Y) (x : X) : Set Y :=
  {y | ∀ ε > 0, ∀ᶠ x' in 𝓝 x, (Φ x' ∩ ball y ε).Nonempty}

/-- The inner limit is equivalently the set of points whose extended distance to the values
tends to zero. Extended distance assigns $+\infty$ to the empty value. -/
theorem mem_innerLimit_iff_tendsto_infEDist {y : Y} :
    y ∈ innerLimit Φ x ↔ Tendsto (fun x' => infEDist y (Φ x')) (𝓝 x) (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  constructor
  · intro h ε hε
    obtain ⟨δ, hδ₀, hδε⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hε
    filter_upwards [h (δ : ℝ) (by exact_mod_cast hδ₀)] with x' hx'
    obtain ⟨z, hz, hzy⟩ := hx'
    have hd : edist y z < δ := by
      rw [edist_comm, edist_lt_coe, ← dist_lt_coe]
      exact hzy
    exact ((infEDist_le_edist_of_mem hz).trans_lt hd).le.trans hδε.le
  · intro h ε hε
    have hδ : 0 < ε / 2 := by positivity
    filter_upwards [h (ENNReal.ofReal (ε / 2)) (ENNReal.ofReal_pos.mpr hδ)] with x' hx'
    have hlt : infEDist y (Φ x') < ENNReal.ofReal ε :=
      hx'.trans_lt (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hδ.le |>.2 (by linarith))
    obtain ⟨z, hz, hd⟩ := infEDist_lt_iff.mp hlt
    exact ⟨z, hz, by rwa [edist_comm, edist_lt_ofReal] at hd⟩

/-- A closed value contains the inner limit. -/
theorem innerLimit_subset (hΦ : IsClosed (Φ x)) : innerLimit Φ x ⊆ Φ x := by
  intro y hy
  apply hΦ.closure_subset
  exact Metric.mem_closure_iff.2 fun ε hε => by
    obtain ⟨z, hz, hzy⟩ := (hy ε hε).self_of_nhds
    exact ⟨z, hz, by simpa only [mem_ball, dist_comm] using hzy⟩

/-- Lower hemicontinuity is equivalent to inclusion of the value in the inner limit. -/
theorem lowerHemicontinuousAt_iff_subset_innerLimit :
    LowerHemicontinuousAt Φ x ↔ Φ x ⊆ innerLimit Φ x := by
  rw [lowerHemicontinuousAt_iff]
  constructor
  · intro h y hy ε hε
    exact h _ isOpen_ball ⟨y, hy, mem_ball_self hε⟩
  · rintro h U hU ⟨y, hy, hyU⟩
    have h' := h hy
    obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp hU y hyU
    exact (h' ε hε).mono fun _ hval => hval.mono (inter_subset_inter_right _ hsub)

/-- A closed-valued multifunction is lower hemicontinuous at a point exactly when its
inner limit agrees with its value there. -/
theorem lowerHemicontinuousAt_iff_innerLimit_eq (hΦ : IsClosed (Φ x)) :
    LowerHemicontinuousAt Φ x ↔ innerLimit Φ x = Φ x :=
  lowerHemicontinuousAt_iff_subset_innerLimit.trans
    ⟨fun h => Subset.antisymm (innerLimit_subset hΦ) h, fun h => h.symm.subset⟩

end Metric

section SetLimit

variable {X Y : Type*} [PseudoMetricSpace X] [MetricSpace Y] {Φ : X → Set Y} {x : X}

/-- A point belongs to the outer limit precisely when values intersect every ball around
it arbitrarily close to the base point. -/
theorem mem_outerLimit_iff_frequently {y : Y} :
    y ∈ outerLimit Φ x ↔ ∀ ε > 0, ∃ᶠ x' in 𝓝 x, (Φ x' ∩ ball y ε).Nonempty := by
  change (x, y) ∈ closure {p : X × Y | p.2 ∈ Φ p.1} ↔ _
  rw [Metric.mem_closure_iff]
  constructor
  · intro h ε hε
    by_contra! hn
    obtain ⟨δ, hδ, hdisj⟩ := Metric.eventually_nhds_iff_ball.mp hn
    obtain ⟨⟨u, v⟩, huv, hd⟩ := h (min ε δ) (lt_min hε hδ)
    rw [Prod.dist_eq, max_lt_iff] at hd
    have hdu : dist x u < δ := hd.1.trans_le (min_le_right ε δ)
    have hdv : dist y v < ε := hd.2.trans_le (min_le_left ε δ)
    have hu : u ∈ ball x δ := by rwa [mem_ball, dist_comm]
    have hv : v ∈ ball y ε := by rwa [mem_ball, dist_comm]
    exact (not_nonempty_iff_eq_empty.mpr (hdisj u hu)) ⟨v, huv, hv⟩
  · intro h ε hε
    obtain ⟨u, ⟨v, hv, hvb⟩, hu⟩ := ((h ε hε).and_eventually (ball_mem_nhds x hε)).exists
    refine ⟨(u, v), hv, ?_⟩
    rw [Prod.dist_eq, max_lt_iff]
    exact ⟨by simpa only [mem_ball, dist_comm] using hu,
      by simpa only [mem_ball, dist_comm] using hvb⟩

/-- A point is in the outer limit precisely when the extended distance to the values has
lower limit zero. -/
theorem mem_outerLimit_iff_liminf_infEDist {y : Y} :
    y ∈ outerLimit Φ x ↔ (𝓝 x).liminf (fun x' => infEDist y (Φ x')) = 0 := by
  rw [mem_outerLimit_iff_frequently]
  constructor
  · intro h
    apply le_antisymm _ bot_le
    by_contra! hp
    obtain ⟨r, hr, hr'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hp
    have hh := h (r : ℝ) (NNReal.coe_pos.mpr (ENNReal.coe_pos.mp hr))
    have hsmall : ∃ᶠ x' in 𝓝 x, infEDist y (Φ x') < r := hh.mono fun x' ⟨z, hz, hz'⟩ => by
      apply infEDist_lt_iff.2
      refine ⟨z, hz, ?_⟩
      rw [edist_comm, edist_lt_coe, ← dist_lt_coe]
      exact hz'
    exact (not_lt_of_ge (liminf_le_of_frequently_le' (hsmall.mono fun _ hlt => hlt.le))) hr'
  · intro h ε hε
    have hf : ∃ᶠ x' in 𝓝 x, infEDist y (Φ x') < ENNReal.ofReal ε :=
      frequently_lt_of_liminf_lt (by isBoundedDefault) (h ▸ ENNReal.ofReal_pos.2 hε)
    exact hf.mono fun x' hx' => by
      obtain ⟨z, hz, hd⟩ := infEDist_lt_iff.1 hx'
      exact ⟨z, hz, by rwa [edist_comm, edist_lt_ofReal] at hd⟩

/-- Upper and lower hemicontinuity with a closed value give equality of the inner and
outer limits. -/
theorem innerLimit_eq_outerLimit_of_hemicontinuousAt (hΦ : IsClosed (Φ x))
    (hl : LowerHemicontinuousAt Φ x) (hu : UpperHemicontinuousAt Φ x) :
    innerLimit Φ x = outerLimit Φ x := by
  rw [(lowerHemicontinuousAt_iff_innerLimit_eq hΦ).mp hl]
  symm
  exact isClosedAt_iff_outerLimit_eq.mp
    (fun u hu' v hv y hy => hu.mem_of_tendsto hΦ hu' (Filter.Eventually.of_forall hv).frequently hy)

/-- In a proper metric target, a locally bounded multifunction with a closed value and equal
inner and outer limits is both lower and upper hemicontinuous at the given point. -/
theorem hemicontinuousAt_of_innerLimit_eq_outerLimit [ProperSpace Y]
    (hΦ : IsClosed (Φ x)) (hb : LocallyBoundedAt Φ x) (he : innerLimit Φ x = outerLimit Φ x) :
    LowerHemicontinuousAt Φ x ∧ UpperHemicontinuousAt Φ x := by
  have he' : innerLimit Φ x = Φ x :=
    Subset.antisymm (innerLimit_subset hΦ) (he ▸ subset_outerLimit)
  refine ⟨(lowerHemicontinuousAt_iff_innerLimit_eq hΦ).2 he', ?_⟩
  obtain ⟨B, hB, hsub⟩ := hb
  have hcmp : IsCompact (closure B) := Metric.isCompact_of_isClosed_isBounded isClosed_closure
    (isBounded_closure_of_isBounded hB)
  exact UpperHemicontinuousAt.of_sequences hcmp.isSeqCompact
    (hsub.mono fun _ h => h.trans subset_closure)
    (isClosedAt_iff_outerLimit_eq.mpr (he.symm.trans he'))

end SetLimit

end Multifunction
