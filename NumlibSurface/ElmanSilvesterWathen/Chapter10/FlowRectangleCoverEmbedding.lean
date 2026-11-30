/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Sobolev.Compactness.CoverCompactness
import Numlib.MeasureTheory.Function.LpSeminorm.Basic
import NumlibSurface.ElmanSilvesterWathen.Chapter10.ObstacleChannelSurface
import NumlibSurface.ElmanSilvesterWathen.Chapter11.Section02

/-!
# Elman, Silvester and Wathen, Chapter 10: Physical Sobolev embeddings on the step and obstacle channels

This module accompanies Chapter 10 of [elman2014finite]. Physical $H^1$ embeds continuously in $L^4$
on a finite-volume planar domain covered by finitely many open subsets with physical embeddings.
-/

open Filter MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped ENNReal

namespace ElmanSilvesterWathen.Chapter10

open Chapter03 Chapter08 Chapter11

noncomputable section

local notation "V" => FlowSpace 2
local notation "H[" D "]" => SobolevEuclidean 2 1 2 D
local notation "μV[" D "]" => volume.restrict (D : Set V)

set_option maxHeartbeats 1600000 in
-- The L⁴ graph is the equality of two representatives in the smaller L² space.
/-- Physical $H^1$ embeds continuously in $L^4$ on a finite-volume planar
domain covered by finitely many open subsets with physical embeddings. -/
def flowL4Embedding_of_finiteCover {D : Opens V} [IsFiniteMeasure (μV[D])]
    {I : Type*} [Fintype I] (O : I → Opens V)
    (hOD : ∀ i, O i ≤ D) (hcover : (D : Set V) = ⋃ i, (O i : Set V))
    (E : ∀ i, NavierStokesL4Embedding (O i)) : NavierStokesL4Embedding D := by
  have hμ : μV[D] ≤ ∑ i, μV[O i] := by
    have h := Measure.restrict_iUnion_le (μ := (volume : Measure V))
      (s := fun i => (O i : Set V))
    rw [Measure.sum_fintype, ← hcover] at h
    exact h
  have hmem (u : H[D]) : MemLp (fn u) 4 (μV[D]) := by
    apply MemLp.mono_measure hμ
    apply memLp_finsetSum_measure (by norm_num) ENNReal.ofNat_ne_top
    intro i _
    let v := restrictL ℝ (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis 1 2 volume (hOD i) u
    exact (Lp.memLp ((E i).toL4 v)).ae_eq
      (((E i).ae_eq v).trans (fn_restrictL (hOD i) u))
  let : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
  let L := toLpₗ ℝ (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis 1 2 D volume hmem
  let J := Lp.monoExponentL ℝ (μV[D]) 4 2 (by norm_num)
  let K := fnL ℝ (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis 1 2 D volume
  have hJK (x : H[D]) : J (L x) = K x := by
    apply Lp.ext
    exact (Lp.coeFn_monoExponentL (by norm_num : (2 : ℝ≥0∞) ≤ 4) _).trans
      (toLpₗ_coeFn hmem x)
  have hclosed : IsClosed (L.graph : Set (H[D] × Lp ℝ 4 (μV[D]))) := by
    have he : (L.graph : Set (H[D] × Lp ℝ 4 (μV[D]))) =
        {z | J z.2 = K z.1} := by
      ext z
      change z.2 = L z.1 ↔ J z.2 = K z.1
      rw [← hJK]
      exact ⟨fun h => congrArg J h, fun h => (Lp.monoExponentL_injective
        (by norm_num : (2 : ℝ≥0∞) ≤ 4)) h⟩
    rw [he]
    exact isClosed_eq (J.continuous.comp continuous_snd) (K.continuous.comp continuous_fst)
  exact ⟨⟨L, L.continuous_of_isClosed_graph hclosed⟩, toLpₗ_coeFn hmem⟩

private def translatedFlowRectangle (a b c d : ℝ) : Opens V :=
  ⟨{x | x 0 ∈ Ioo a b ∧ x 1 ∈ Ioo c d},
    (isOpen_Ioo.preimage (EuclideanSpace.proj 0).continuous).inter
      (isOpen_Ioo.preimage (EuclideanSpace.proj 1).continuous)⟩

private theorem translatedFlowRectangle_extension {a b c d : ℝ}
    (hab : a < b) (hcd : c < d) :
    IsSobolevExtensionDomainAll 2 (translatedFlowRectangle a b c d) := by
  let S := rectangularCavity (b - a) (d - c)
  let A := ContinuousLinearEquiv.refl ℝ V
  let z := planeVector (-a) (-c)
  have he : affinePreimage A z S = translatedFlowRectangle a b c d := by
    ext x
    change (x + z) 0 ∈ Ioo 0 (b - a) ∧ (x + z) 1 ∈ Ioo 0 (d - c) ↔
      x 0 ∈ Ioo a b ∧ x 1 ∈ Ioo c d
    simp only [z, PiLp.add_apply, planeVector_zero_coord, planeVector_one_coord, mem_Ioo]
    constructor <;> rintro ⟨⟨hx₀, hx₁⟩, ⟨hy₀, hy₁⟩⟩ <;>
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  exact (rectangularCavity_isSobolevExtensionDomainAll (sub_pos.mpr hab) (sub_pos.mpr hcd)
    ).of_preimage_affine A z (congrArg (fun O : Opens V => (O : Set V)) he.symm)

private structure FlowRectangleCover (D : Opens V) (n : ℕ) where
  part : Fin n → Opens V
  part_le : ∀ i, part i ≤ D
  covers : (D : Set V) = ⋃ i, (part i : Set V)
  extension : ∀ i, IsSobolevExtensionDomainAll 2 (part i)

local notation "inclusion[" D "]" =>
  fnL ℝ (OrthonormalBasis.toBasis (EuclideanSpace.basisFun (Fin 2) ℝ)) 1 2 D volume

private theorem FlowRectangleCover.compact_inclusion {D : Opens V} {n : ℕ}
    [IsFiniteMeasure (μV[D])] (C : FlowRectangleCover D n) :
    IsCompactOperator (inclusion[D]) := by
  apply SobolevEuclidean.isCompactOperator_fnL_of_finiteCover C.part C.part_le C.covers
  intro i
  have hD : volume (D : Set V) ≠ ⊤ := by
    simpa only [Measure.restrict_apply_univ] using (measure_lt_top (μV[D]) univ).ne
  have hpart : volume (C.part i : Set V) ≠ ⊤ :=
    ne_top_of_le_ne_top hD (measure_mono (C.part_le i))
  let : Fact (1 ≤ ((2 : NNReal) : ℝ≥0∞)) := ⟨by norm_num⟩
  have h := (SobolevEuclidean.isCompactEmbedding_toLp_self_of_isSobolevExtensionDomain
    (p := 2) (C.extension i 2) hpart).isCompactOperator
  rwa [toLpₗ_self] at h


private def stepRectangleCover : FlowRectangleCover stepReferenceDomain 2 := by
  let O : Fin 2 → Opens V := ![translatedFlowRectangle (-1) 5 0 1,
    translatedFlowRectangle 0 5 (-1) 1]
  have hsub (i : Fin 2) : O i ≤ stepReferenceDomain := by
    intro x hx
    change (x 0 ∈ Ioo (-1 : ℝ) 5 ∧ x 1 ∈ Ioo (-1 : ℝ) 1) ∧
      ¬ (x 0 ≤ 0 ∧ x 1 ≤ 0)
    fin_cases i
    · change x 0 ∈ Ioo (-1 : ℝ) 5 ∧ x 1 ∈ Ioo (0 : ℝ) 1 at hx
      exact ⟨⟨hx.1, ⟨by linarith [hx.2.1], hx.2.2⟩⟩, fun h => hx.2.1.not_ge h.2⟩
    · change x 0 ∈ Ioo (0 : ℝ) 5 ∧ x 1 ∈ Ioo (-1 : ℝ) 1 at hx
      exact ⟨⟨⟨by linarith [hx.1.1], hx.1.2⟩, hx.2⟩, fun h => hx.1.1.not_ge h.1⟩
  refine ⟨O, hsub, ?_, fun i => ?_⟩
  · ext x
    rw [mem_iUnion]
    refine ⟨?_, fun ⟨i, hi⟩ => hsub i hi⟩
    rintro ⟨hx, hnot⟩
    by_cases h₀ : 0 < x 0
    · exact ⟨1, ⟨⟨h₀, hx.1.2⟩, hx.2⟩⟩
    · exact ⟨0, ⟨hx.1, ⟨lt_of_not_ge fun hn => hnot ⟨le_of_not_gt h₀, hn⟩, hx.2.2⟩⟩⟩
  · refine Fin.cases ?_ (fun j => Fin.cases ?_ finZeroElim j) i
    · exact translatedFlowRectangle_extension (by norm_num : (-1 : ℝ) < 5)
        (by norm_num : (0 : ℝ) < 1)
    · exact translatedFlowRectangle_extension (by norm_num : (0 : ℝ) < 5)
        (by norm_num : (-1 : ℝ) < 1)

private def obstacleChannelRectangleCover : FlowRectangleCover obstacleChannel 4 := by
  let O : Fin 4 → Opens V := ![translatedFlowRectangle 0 (7 / 4) (-1) 1,
    translatedFlowRectangle (9 / 4) 8 (-1) 1,
    translatedFlowRectangle 0 8 (-1) (-1 / 4),
    translatedFlowRectangle 0 8 (1 / 4) 1]
  have hsub (i : Fin 4) : O i ≤ obstacleChannel := by
    intro x hx
    change (x 0 ∈ Ioo (0 : ℝ) 8 ∧ x 1 ∈ Ioo (-1 : ℝ) 1) ∧
      ¬ (x 0 ∈ Icc (7 / 4 : ℝ) (9 / 4) ∧ x 1 ∈ Icc (-1 / 4 : ℝ) (1 / 4))
    fin_cases i
    · change x 0 ∈ Ioo (0 : ℝ) (7 / 4) ∧ x 1 ∈ Ioo (-1 : ℝ) 1 at hx
      exact ⟨⟨⟨hx.1.1, by linarith [hx.1.2]⟩, hx.2⟩, fun h => hx.1.2.not_ge h.1.1⟩
    · change x 0 ∈ Ioo (9 / 4 : ℝ) 8 ∧ x 1 ∈ Ioo (-1 : ℝ) 1 at hx
      exact ⟨⟨⟨by linarith [hx.1.1], hx.1.2⟩, hx.2⟩, fun h => hx.1.1.not_ge h.1.2⟩
    · change x 0 ∈ Ioo (0 : ℝ) 8 ∧ x 1 ∈ Ioo (-1 : ℝ) (-1 / 4) at hx
      exact ⟨⟨hx.1, ⟨hx.2.1, by linarith [hx.2.2]⟩⟩, fun h => hx.2.2.not_ge h.2.1⟩
    · change x 0 ∈ Ioo (0 : ℝ) 8 ∧ x 1 ∈ Ioo (1 / 4 : ℝ) 1 at hx
      exact ⟨⟨hx.1, ⟨by linarith [hx.2.1], hx.2.2⟩⟩, fun h => hx.2.1.not_ge h.2.2⟩
  refine ⟨O, hsub, ?_, fun i => ?_⟩
  · ext x
    rw [mem_iUnion]
    refine ⟨?_, fun ⟨i, hi⟩ => hsub i hi⟩
    rintro ⟨hx, hnot⟩
    by_cases h₀ : x 0 < 7 / 4
    · exact ⟨0, ⟨⟨hx.1.1, h₀⟩, hx.2⟩⟩
    by_cases h₁ : 9 / 4 < x 0
    · exact ⟨1, ⟨⟨h₁, hx.1.2⟩, hx.2⟩⟩
    by_cases h₂ : x 1 < -1 / 4
    · exact ⟨2, ⟨hx.1, ⟨hx.2.1, h₂⟩⟩⟩
    exact ⟨3, ⟨hx.1, ⟨lt_of_not_ge fun h₃ => hnot
      ⟨⟨le_of_not_gt h₀, le_of_not_gt h₁⟩, ⟨le_of_not_gt h₂, h₃⟩⟩, hx.2.2⟩⟩⟩
  · refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => Fin.cases ?_
      (fun l => Fin.cases ?_ finZeroElim l) k) j) i
    · exact translatedFlowRectangle_extension (by norm_num : (0 : ℝ) < 7 / 4)
        (by norm_num : (-1 : ℝ) < 1)
    · exact translatedFlowRectangle_extension (by norm_num : (9 / 4 : ℝ) < 8)
        (by norm_num : (-1 : ℝ) < 1)
    · exact translatedFlowRectangle_extension (by norm_num : (0 : ℝ) < 8)
        (by norm_num : (-1 : ℝ) < -1 / 4)
    · exact translatedFlowRectangle_extension (by norm_num : (0 : ℝ) < 8)
        (by norm_num : (1 / 4 : ℝ) < 1)


/-- The physical step has the $H^1$ to $L^4$ embedding required by the weak
momentum equation, obtained from the upper and right open rectangles. -/
def stepL4Embedding : NavierStokesL4Embedding stepReferenceDomain := by
  let : IsFiniteMeasure (μV[stepReferenceDomain]) :=
    stepBoundaryData.isFiniteMeasure_volume_restrict
  let C := stepRectangleCover
  exact flowL4Embedding_of_finiteCover C.part C.part_le C.covers
    (fun i => NavierStokesL4Embedding.ofExtensionTwo (C.extension i 2))

/-- The perforated physical channel has the $H^1$ to $L^4$ embedding
required by the convection term. Its four open rectangles cover the fluid. -/
def obstacleChannelL4Embedding : NavierStokesL4Embedding obstacleChannel := by
  let : IsFiniteMeasure (μV[obstacleChannel]) :=
    obstacleChannelBoundaryData.isFiniteMeasure_volume_restrict
  let C := obstacleChannelRectangleCover
  exact flowL4Embedding_of_finiteCover C.part C.part_le C.covers
    (fun i => NavierStokesL4Embedding.ofExtensionTwo (C.extension i 2))

/-- Rellich compactness on the physical backward-facing step domain. -/
theorem step_isCompactOperator_fnL : IsCompactOperator (inclusion[stepReferenceDomain]) := by
  let : IsFiniteMeasure (μV[stepReferenceDomain]) :=
    stepBoundaryData.isFiniteMeasure_volume_restrict
  exact stepRectangleCover.compact_inclusion

/-- Rellich compactness on the physical channel with the square obstacle removed. -/
theorem obstacleChannel_isCompactOperator_fnL :
    IsCompactOperator (inclusion[obstacleChannel]) := by
  let : IsFiniteMeasure (μV[obstacleChannel]) :=
    obstacleChannelBoundaryData.isFiniteMeasure_volume_restrict
  exact obstacleChannelRectangleCover.compact_inclusion

end
end ElmanSilvesterWathen.Chapter10
