/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Topology.OpenCoverSpanningTree
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.StokesBogovskiiRightInverse
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.StokesPressureOverlap
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.StokesZeroExtension

/-!
# Elman, Silvester and Wathen, Chapter 3: Gluing physical divergence lifts across open overlaps

This module accompanies Chapter 3 of [elman2014finite]. A finite-volume domain carries a bounded
linear right inverse of weak divergence from mean-zero pressures to homogeneous velocities.
-/

open MeasureTheory Set TopologicalSpace
open scoped ENNReal

noncomputable section

namespace ElmanSilvesterWathen.Chapter03

variable {d : ℕ} {U W Ω : Opens (FlowSpace (d + 2))}

local notation "V" => FlowSpace (d + 2)
local notation "μ[" Ω "]" => Measure.restrict (volume : Measure V) (Ω : Set V)

/-- A finite-volume domain carries a bounded linear right inverse of weak
divergence from mean-zero pressures to homogeneous velocities. -/
def StokesHasBoundedDivergenceRightInverse (Ω : Opens V) : Prop :=
  ∃ h : IsFiniteMeasure μ[Ω],
    letI := h
    ∃ G : stokesMeanZeroPressure Ω →L[ℝ] stokesZeroBoundaryVelocity Ω,
      Function.RightInverse G (stokesZeroBoundaryDivergence Ω)

namespace StokesHasBoundedDivergenceRightInverse

/-- A bounded linear right inverse on the physical homogeneous Sobolev space. -/
theorem of_rightInverse [IsFiniteMeasure μ[Ω]]
    (G : stokesMeanZeroPressure Ω →L[ℝ] stokesZeroBoundaryVelocity Ω)
    (hG : Function.RightInverse G (stokesZeroBoundaryDivergence Ω)) :
    StokesHasBoundedDivergenceRightInverse Ω :=
  ⟨inferInstance, G, hG⟩

/-- A right inverse comes with a uniform positive upper bound for its operator norm. -/
theorem exists_rightInverse [IsFiniteMeasure μ[Ω]] (h : StokesHasBoundedDivergenceRightInverse Ω) :
    ∃ C > 0, ∃ G : stokesMeanZeroPressure Ω →L[ℝ] stokesZeroBoundaryVelocity Ω,
      ‖G‖ ≤ C ∧ Function.RightInverse G (stokesZeroBoundaryDivergence Ω) := by
  obtain ⟨_, G, hG⟩ := h
  exact ⟨‖G‖ + 1, by positivity, G, le_add_of_nonneg_right zero_le_one, hG⟩

set_option maxHeartbeats 2000000 in
-- Assemble the two local divergence equations on the larger physical domain.
/-- Across a nonempty overlap, construct the right inverse on the union by
composing the linear pressure split with the two given right inverses and
summing their extensions by zero. -/
theorem sup [IsFiniteMeasure μ[U ⊔ W]]
    (hU : StokesHasBoundedDivergenceRightInverse U) (hW : StokesHasBoundedDivergenceRightInverse W)
    (hne : Set.Nonempty ((U : Set V) ∩ (W : Set V))) :
    StokesHasBoundedDivergenceRightInverse (U ⊔ W) := by
  let D := U ⊔ W
  have hUD : U ≤ D := le_sup_left
  have hWD : W ≤ D := le_sup_right
  obtain ⟨hμU, GU, hGU⟩ := hU
  obtain ⟨hμW, GW, hGW⟩ := hW
  let : IsFiniteMeasure μ[U] := hμU
  let : IsFiniteMeasure μ[W] := hμW
  obtain ⟨S, T, hsplit⟩ := exists_stokesPressureOverlap_decomposition hUD hWD le_rfl hne
  let G := (stokesZeroExtension hUD).comp (GU.comp S) +
    (stokesZeroExtension hWD).comp (GW.comp T)
  refine ⟨inferInstance, G, fun q ↦ ?_⟩
  have hu : stokesDivergence U (GU (S q)) = (S q : StokesPressure U) :=
    congrArg Subtype.val (hGU (S q))
  have hw : stokesDivergence W (GW (T q)) = (T q : StokesPressure W) :=
    congrArg Subtype.val (hGW (T q))
  have heu := stokesDivergence_zeroExtension hUD (GU (S q))
  have hew := stokesDivergence_zeroExtension hWD (GW (T q))
  rw [hu] at heu
  rw [hw] at hew
  apply Subtype.ext
  change stokesDivergence D
    ((stokesZeroExtension hUD (GU (S q)) : StokesVelocity D) +
      (stokesZeroExtension hWD (GW (T q)) : StokesVelocity D)) = q.val
  rw [map_add]
  exact Lp.ext ((Lp.coeFn_add _ _).trans ((heu.add hew).trans (hsplit q)))

/-- Bounded linear divergence inverses on a finite connected open cover
glue to a bounded linear inverse on the full domain. The overlap split is used along
the edges of a spanning tree. -/
theorem of_finite_connected_cover {ι : Type*} [Finite ι] [IsFiniteMeasure μ[Ω]]
    (D : ι → Opens V) (hsub : ∀ i, D i ≤ Ω)
    (hcover : (⋃ i, (D i : Set V)) = (Ω : Set V)) (hconn : (Opens.overlapGraph D).Connected)
    (hloc : ∀ i, StokesHasBoundedDivergenceRightInverse (D i)) :
    StokesHasBoundedDivergenceRightInverse Ω := by
  refine Opens.property_of_finite_connected_cover D hsub hcover hconn hloc ?_
  intro A B hA hB hab ha hb
  let : IsFiniteMeasure μ[A ⊔ B] :=
    isFiniteMeasure_of_le μ[Ω] (Measure.restrict_mono (sup_le hA hB) le_rfl)
  exact ha.sup hb hab

/-- A finite star-shaped cover of a bounded connected domain gives
a bounded linear right inverse on the whole domain. Each subdomain uses the
bounded star-shaped right inverse. -/
theorem of_finite_starShaped_cover {ι : Type*} [Finite ι] [IsFiniteMeasure μ[Ω]]
    (hbounded : Bornology.IsBounded (Ω : Set V)) (hconn : IsConnected (Ω : Set V))
    (D : ι → Opens V) (hsub : ∀ i, D i ≤ Ω)
    (hcover : (⋃ i, (D i : Set V)) = (Ω : Set V))
    (hstar : ∀ i, ∃ c : V, ∃ r > 0, Metric.ball c r ⊆ (D i : Set V) ∧
      (∀ y ∈ Metric.ball c r, StarConvex ℝ y (D i : Set V))) :
    StokesHasBoundedDivergenceRightInverse Ω := by
  have hne (i : ι) : (D i : Set V).Nonempty := by
    obtain ⟨c, _, hr, hball, _⟩ := hstar i
    exact ⟨c, hball (Metric.mem_ball_self hr)⟩
  refine of_finite_connected_cover D hsub hcover
      (Opens.overlapGraph_connected_of_isConnected D hsub hcover hne hconn) ?_
  intro i
  let : IsFiniteMeasure μ[D i] := isFiniteMeasure_of_le μ[Ω] (Measure.restrict_mono (hsub i) le_rfl)
  obtain ⟨c, r, hr, hball, hs⟩ := hstar i
  obtain ⟨_, _, G, _, hG⟩ :=
    exists_stokesDivergenceRightInverse_starShapedBall (hbounded.subset (hsub i)) hr hball hs
  exact of_rightInverse G hG

end StokesHasBoundedDivergenceRightInverse

end ElmanSilvesterWathen.Chapter03
