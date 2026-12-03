/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.Antilipschitz

/-!
# Homeomorphisms onto the image of a neighborhood

In [facchinei2003finite], the target of a local homeomorphism is the image
of its source neighborhood with the subspace topology. A continuous
injection on an open set in a proper metric space has this local property.
The locally Lipschitz version is characterized by a uniform lower
distance bound on a neighborhood.
-/

open Set Filter Topology Metric
open scoped Topology NNReal

section Topological

variable {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]

/-- A restriction of the map to an open neighborhood of the base point within
$D$ is homeomorphic to its image. -/
def IsLocalHomeomorphAtOn (D : Set E) (f : E → F) (x : E) : Prop :=
  ∃ U ⊆ D, IsOpen U ∧ x ∈ U ∧ IsEmbedding (fun y : U => f y)

end Topological

section Metric

variable {E F : Type*} [MetricSpace E] [MetricSpace F] {A : Set E} {f : E → F} {x : E}

/-- A local homeomorphism whose restriction and inverse are both Lipschitz.
Antilipschitzness is the Lipschitz condition for the inverse on the image. -/
def IsLocallyLipschitzHomeomorphAtOn (D : Set E) (f : E → F) (x : E) : Prop :=
  ∃ U ⊆ D, IsOpen U ∧ x ∈ U ∧
    ∃ K L : ℝ≥0, LipschitzOnWith K f U ∧ AntilipschitzWith L (fun y : U => f y)

/-- A homeomorphism with globally Lipschitz forward and inverse maps. -/
def IsGloballyLipschitzHomeomorphism (f : E → F) : Prop :=
  ∃ e : E ≃ₜ F, (e : E → F) = f ∧
    ∃ K L : ℝ≥0, LipschitzWith K e ∧ LipschitzWith L e.symm

/-- The two Lipschitz conditions imply that the restriction is homeomorphic to
its image. -/
theorem IsLocallyLipschitzHomeomorphAtOn.isLocalHomeomorphAtOn
    (h : IsLocallyLipschitzHomeomorphAtOn A f x) :
    IsLocalHomeomorphAtOn A f x := by
  obtain ⟨U, hU, ho, hx, _, _, hK, hL⟩ := h
  exact ⟨U, hU, ho, hx, hL.isEmbedding hK.to_restrict.continuous⟩

/-- A continuous injection on an open set of a proper metric space is a local
homeomorphism onto its image. Restrict first to a compact closed ball contained
in the open set, then to the corresponding open ball. -/
theorem isLocalHomeomorphAtOn_of_continuousOn_injOn [ProperSpace E] (hA : IsOpen A)
    (hf : ContinuousOn f A) (hInj : InjOn f A) (hx : x ∈ A) :
    IsLocalHomeomorphAtOn A f x := by
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.mp hA x hx
  let U := ball x (r / 2)
  let C := closedBall x (r / 2)
  have hUC : U ⊆ C := ball_subset_closedBall
  have hCA : C ⊆ A := (closedBall_subset_ball (half_lt_self hr)).trans hb
  have : CompactSpace C := isCompact_iff_compactSpace.mp (isCompact_closedBall x _)
  have hc : Continuous (fun y : C => f y) :=
    continuousOn_iff_continuous_domRestrict.mp (hf.mono hCA)
  have hinj : Function.Injective (fun y : C => f y) := fun y z h =>
    Subtype.ext (hInj (hCA y.property) (hCA z.property) h)
  exact ⟨U, hUC.trans hCA, isOpen_ball, mem_ball_self (half_pos hr),
    (hc.isClosedEmbedding hinj).isEmbedding.comp (.inclusion hUC)⟩

/-- An inverse Lipschitz bound on a subset is equivalent to a positive lower
distance bound there. -/
theorem exists_antilipschitzWith_restrict_iff {U : Set E} :
    (∃ L : ℝ≥0, AntilipschitzWith L (fun x : U => f x)) ↔
      ∃ c : ℝ, 0 < c ∧ ∀ y ∈ U, ∀ z ∈ U, c * dist y z ≤ dist (f y) (f z) := by
  constructor
  · rintro ⟨L, hL⟩
    refine ⟨((L : ℝ) + 1)⁻¹, by positivity, fun y hy z hz => ?_⟩
    have hb : dist y z ≤ (L : ℝ) * dist (f y) (f z) := hL.le_mul_dist ⟨y, hy⟩ ⟨z, hz⟩
    rw [← div_eq_inv_mul, div_le_iff₀ (by positivity : (0 : ℝ) < (L : ℝ) + 1)]
    linarith [dist_nonneg (x := f y) (y := f z)]
  · rintro ⟨c, hc, h⟩
    refine ⟨⟨c⁻¹, inv_nonneg.mpr hc.le⟩, AntilipschitzWith.of_le_mul_dist fun y z => ?_⟩
    change dist (y : E) z ≤ c⁻¹ * dist (f y) (f z)
    rw [← div_eq_inv_mul, le_div_iff₀ hc, mul_comm]
    exact h y y.property z z.property

/-- A locally Lipschitz homeomorphism onto its image is a locally Lipschitz map
with a uniform positive lower distance bound on some neighborhood. -/
theorem isLocallyLipschitzHomeomorphAtOn_iff
    (hA : IsOpen A) (hx : x ∈ A) :
    IsLocallyLipschitzHomeomorphAtOn A f x ↔
      (∃ K : ℝ≥0, ∃ U ∈ 𝓝 x, LipschitzOnWith K f U) ∧
      ∃ U, IsOpen U ∧ x ∈ U ∧
        ∃ c : ℝ, 0 < c ∧ ∀ y ∈ U, ∀ z ∈ U, c * dist y z ≤ dist (f y) (f z) := by
  constructor
  · rintro ⟨U, _, hU, hxU, K, L, hK, hL⟩
    exact ⟨⟨K, U, hU.mem_nhds hxU, hK⟩, U, hU, hxU,
      exists_antilipschitzWith_restrict_iff.mp ⟨L, hL⟩⟩
  · rintro ⟨⟨K, V, hV, hK⟩, U, hU, hxU, c, hc, hdist⟩
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hV
    let W := A ∩ U ∩ ball x r
    have hW : IsOpen W := (hA.inter hU).inter isOpen_ball
    refine ⟨W, fun _ h => h.1.1, hW, ⟨⟨hx, hxU⟩, mem_ball_self hr⟩, K, ?_⟩
    obtain ⟨L, hL⟩ := (exists_antilipschitzWith_restrict_iff (U := W) (f := f)).mpr
      ⟨c, hc, fun y hy z hz => hdist y hy.1.2 z hz.1.2⟩
    exact ⟨L, hK.mono (fun _ h => hball h.2), hL⟩

end Metric
