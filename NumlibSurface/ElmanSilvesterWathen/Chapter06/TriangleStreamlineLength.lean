/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter06.StreamlineError

/-! # Longest physical streamline chords on fitted triangles -/

namespace ElmanSilvesterWathen.Chapter06

open Chapter01 EuclideanSpace MeasureTheory Set TopologicalSpace

noncomputable section

local notation "V" => FlowSpace 2

variable {Ω : Opens V} (M : Triangulation Ω) (K : M.elems)

private def triangleStreamlinePairs (w : V) : Set (V × V) :=
  (closure (M.K K) ×ˢ closure (M.K K)) ∩
    (fun p : V × V => p.2 - p.1) ⁻¹' (Submodule.span ℝ {w} : Set V)

private theorem triangleStreamlinePairs_compact (w : V) :
    IsCompact (triangleStreamlinePairs M K w) := by
  have hc := (M.isBounded_K K).isCompact_closure
  exact (hc.prod hc).inter_right
    ((Submodule.span ℝ {w}).closed_of_finiteDimensional.preimage (by fun_prop))

private theorem triangleStreamlinePairs_nonempty (w : V) :
    (triangleStreamlinePairs M K w).Nonempty := by
  have hv : K.val 0 ∈ closure (M.K K) := by
    rw [M.closure_K K]
    exact M.vertex_mem_closedK K 0
  refine ⟨(K.val 0, K.val 0), ?_⟩
  change (K.val 0 ∈ closure (M.K K) ∧ K.val 0 ∈ closure (M.K K)) ∧
    K.val 0 - K.val 0 ∈ Submodule.span ℝ ({w} : Set V)
  exact ⟨⟨hv, hv⟩, by simp⟩

/-- The lengths of closed physical triangle chords parallel to the chosen cell wind. -/
def triangleStreamlineChordLengths (w : V) : Set ℝ :=
  (fun p : V × V => dist p.1 p.2) '' triangleStreamlinePairs M K w

private theorem exists_triangleStreamlineChord_isGreatest (w : V) :
    ∃ d, IsGreatest (triangleStreamlineChordLengths M K w) d := by
  obtain ⟨p, hp, hm⟩ := (triangleStreamlinePairs_compact M K w).exists_isMaxOn
    (triangleStreamlinePairs_nonempty M K w) (f := fun p : V × V => dist p.1 p.2)
    (by fun_prop)
  refine ⟨dist p.1 p.2, ⟨p, hp, rfl⟩, ?_⟩
  rintro _ ⟨q, hq, rfl⟩
  exact hm hq

/-- The physical streamline length of the fitted triangle, as used in (6.44). -/
def triangleStreamlineLength (w : V) : ℝ :=
  (exists_triangleStreamlineChord_isGreatest M K w).choose

/-- A chord parallel to the frozen wind attains the length, and all such
physical chords are shorter or equal. -/
theorem triangleStreamlineLength_isGreatest (w : V) :
    IsGreatest (triangleStreamlineChordLengths M K w) (triangleStreamlineLength M K w) :=
  (exists_triangleStreamlineChord_isGreatest M K w).choose_spec

/-- The physical streamline length is attained by points of the closed
cell and is bounded by the longest side of the fitted triangle. -/
theorem triangleStreamlineLength_bounds (w : V) :
    0 ≤ triangleStreamlineLength M K w ∧
      triangleStreamlineLength M K w ≤ poissonTriangleSize (poissonTriangleSimplex M K) := by
  obtain ⟨p, hp, h⟩ := (triangleStreamlineLength_isGreatest M K w).1
  rw [← h, poissonTriangleSize_eq_diam_K M K, ← Metric.diam_closure]
  exact ⟨dist_nonneg, Metric.dist_le_diam_of_mem
    (M.isBounded_K K).closure hp.1.1 hp.1.2⟩

/-- The stabilization in (6.44) at the physical directional chord obeys
the mesh-size cap when the frozen speed controls the actual local wind. -/
theorem triangleStreamlineParameter_cap {ε κ n : ℝ} (hε : 0 < ε) (hκ : 0 ≤ κ)
    (w : V) (hn : n ≤ κ * ‖w‖) :
    let d := triangleStreamlineLength M K w
    0 ≤ streamlineDiffusionParameter ‖w‖ d ε ∧
      streamlineDiffusionParameter ‖w‖ d ε * n ≤
        (κ / 2) * poissonTriangleSize (poissonTriangleSimplex M K) := by
  let d := triangleStreamlineLength M K w
  have hd := triangleStreamlineLength_bounds M K w
  have hδ := streamlineDiffusionParameter_nonneg ‖w‖ d ε hd.1
  refine ⟨hδ, ?_⟩
  calc
    _ ≤ streamlineDiffusionParameter ‖w‖ d ε * (κ * ‖w‖) := mul_le_mul_of_nonneg_left hn hδ
    _ = κ * (streamlineDiffusionParameter ‖w‖ d ε * |‖w‖|) := by
      rw [abs_of_nonneg (norm_nonneg w)]
      ring
    _ ≤ κ * (d / 2) :=
      mul_le_mul_of_nonneg_left (streamlineDiffusionParameter_mul_speed_le ‖w‖ d ε hd.1 hε) hκ
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left hd.2 hκ]

end

end ElmanSilvesterWathen.Chapter06
