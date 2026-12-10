/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.Section05

/-!
# Elman, Silvester and Wathen, Chapter 1: Rectangular covers

An almost-everywhere cover by fine rectangles bounds the side lengths of the coarse rectangle. The
proof projects the finite closed cover onto each physical axis and bounds the length of the
projected union. This material accompanies Chapter 1 of [elman2014finite].
-/

open EuclideanSpace MeasureTheory Set TopologicalSpace

namespace ElmanSilvesterWathen.Chapter01

noncomputable section

local notation "V" => FlowSpace 2

private def rectangleCoordinateLength (T : PoissonRectangle) (a : Fin 2) : ℝ :=
  ![T.width, T.height] a

private theorem rectangleCoordinateLength_pos (T : PoissonRectangle) (a : Fin 2) :
    0 < rectangleCoordinateLength T a := by
  fin_cases a <;> first | exact T.width_pos | exact T.height_pos

private theorem rectangleCoordinateLength_le_size (T : PoissonRectangle) (a : Fin 2) :
    rectangleCoordinateLength T a ≤ T.size := by
  fin_cases a
  · exact le_max_left _ _
  · exact le_max_right _ _

private def rectangleCoordinateLower (T : PoissonRectangle) (a : Fin 2) : ℝ :=
  T.center a - rectangleCoordinateLength T a / 2

private def rectangleCoordinateUpper (T : PoissonRectangle) (a : Fin 2) : ℝ :=
  T.center a + rectangleCoordinateLength T a / 2

private theorem rectangleClosure_coordinate_le (T : PoissonRectangle) (a : Fin 2)
    {x : V} (hx : x ∈ closure (T.cell : Set V)) :
    x a ∈ Icc (rectangleCoordinateLower T a) (rectangleCoordinateUpper T a) := by
  refine closure_minimal (t := (fun x : V => x a) ⁻¹'
    Icc (rectangleCoordinateLower T a) (rectangleCoordinateUpper T a)) ?_
      (isClosed_Icc.preimage (EuclideanSpace.proj a).continuous) hx
  intro y hy
  change y a ∈ Icc _ _
  rw [PoissonRectangle.cell, EuclideanSpace.mem_rect] at hy
  fin_cases a
  · exact ⟨hy.1.le, hy.2.1.le⟩
  · exact ⟨hy.2.2.1.le, hy.2.2.2.le⟩

private theorem rectangleCoordinate_mem_of_interior (T : PoissonRectangle) (a : Fin 2)
    {t : ℝ} (ht : t ∈ Ioo (rectangleCoordinateLower T a) (rectangleCoordinateUpper T a)) :
    ∃ x ∈ (T.cell : Set V), x a = t := by
  fin_cases a
  · refine ⟨WithLp.toLp 2 ![t, T.center 1], ?_, rfl⟩
    rw [PoissonRectangle.cell, EuclideanSpace.mem_rect]
    refine ⟨ht.1, ht.2, ?_, ?_⟩
    · change T.center 1 - T.height / 2 < T.center 1
      linarith only [T.height_pos]
    · change T.center 1 < T.center 1 + T.height / 2
      linarith only [T.height_pos]
  · refine ⟨WithLp.toLp 2 ![T.center 0, t], ?_, rfl⟩
    rw [PoissonRectangle.cell, EuclideanSpace.mem_rect]
    refine ⟨?_, ?_, ht.1, ht.2⟩
    · change T.center 0 - T.width / 2 < T.center 0
      linarith only [T.width_pos]
    · change T.center 0 < T.center 0 + T.width / 2
      linarith only [T.width_pos]

private theorem rectangle_subset_fineClosures {I : Type*} (T : PoissonRectangle)
    (s : Finset I) (K : I → PoissonRectangle)
    (hcover : (⋃ i ∈ s, ((K i).cell : Set V)) =ᵐ[volume] (T.cell : Set V)) :
    (T.cell : Set V) ⊆ ⋃ i ∈ s, closure ((K i).cell : Set V) := by
  let Z := ⋃ i ∈ s, closure ((K i).cell : Set V)
  have hZ : IsClosed Z := isClosed_biUnion_finset fun _ _ => isClosed_closure
  have hAE : ∀ᵐ x ∂(volume : Measure V), x ∉ (T.cell : Set V) \ Z := by
    filter_upwards [hcover] with x hx
    rintro ⟨hT, hz⟩
    apply hz
    have he : x ∈ ⋃ i ∈ s, ((K i).cell : Set V) := hx.mpr hT
    obtain ⟨i, he⟩ := mem_iUnion.mp he
    obtain ⟨hi, hx⟩ := mem_iUnion.mp he
    exact mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨hi, subset_closure hx⟩⟩
  have hnull : volume ((T.cell : Set V) \ Z) = 0 := by
    simpa only [not_not, ofPred_mem_eq] using ae_iff.mp hAE
  intro x hx
  by_contra hn
  have ho : IsOpen ((T.cell : Set V) \ Z) := T.cell.isOpen.sdiff hZ
  have hpos := ho.measure_pos volume ⟨x, hx, hn⟩
  rw [hnull] at hpos
  exact (lt_irrefl 0 hpos).elim

/-- The longest side of a rectangle is bounded by the sum of the longest
sides of finitely many rectangles covering it up to a null set. -/
theorem poissonRectangle_size_le_sum_size_of_ae_cover {I : Type*} (T : PoissonRectangle)
    (s : Finset I) (K : I → PoissonRectangle)
    (hcover : (⋃ i ∈ s, ((K i).cell : Set V)) =ᵐ[volume] (T.cell : Set V)) :
    T.size ≤ ∑ i ∈ s, (K i).size := by
  have hcover' := rectangle_subset_fineClosures T s K hcover
  have hbound (a : Fin 2) : rectangleCoordinateLength T a ≤ ∑ i ∈ s, (K i).size := by
    let Iᵢ (S : PoissonRectangle) :=
      Icc (rectangleCoordinateLower S a) (rectangleCoordinateUpper S a)
    have hsub : Ioo (rectangleCoordinateLower T a) (rectangleCoordinateUpper T a) ⊆
        ⋃ i ∈ s, Iᵢ (K i) := by
      intro t ht
      obtain ⟨x, hx, hxa⟩ := rectangleCoordinate_mem_of_interior T a ht
      have he := hcover' hx
      obtain ⟨i, he⟩ := mem_iUnion.mp he
      obtain ⟨hi, hxi⟩ := mem_iUnion.mp he
      exact mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨hi,
        hxa ▸ rectangleClosure_coordinate_le (K i) a hxi⟩⟩
    have h := (measure_mono (μ := (volume : Measure ℝ)) hsub).trans
      (measure_biUnion_finset_le s (fun i => Iᵢ (K i)))
    have hd (S : PoissonRectangle) : rectangleCoordinateUpper S a - rectangleCoordinateLower S a =
        rectangleCoordinateLength S a := by
      unfold rectangleCoordinateUpper rectangleCoordinateLower
      ring
    simp only [Iᵢ, Real.volume_Ioo, Real.volume_Icc, hd] at h
    have hfinite : (∑ i ∈ s, ENNReal.ofReal (rectangleCoordinateLength (K i) a)) ≠ ⊤ :=
      ENNReal.sum_ne_top.mpr (fun _ _ => ENNReal.ofReal_ne_top)
    have hreal := ENNReal.toReal_mono hfinite h
    rw [ENNReal.toReal_sum (fun _ _ => ENNReal.ofReal_ne_top),
      ENNReal.toReal_ofReal (rectangleCoordinateLength_pos T a).le] at hreal
    have hinner (i : I) : (ENNReal.ofReal (rectangleCoordinateLength (K i) a)).toReal ≤
        (K i).size := by
      rw [ENNReal.toReal_ofReal (rectangleCoordinateLength_pos (K i) a).le]
      exact rectangleCoordinateLength_le_size (K i) a
    exact hreal.trans (Finset.sum_le_sum fun i _ => hinner i)
  exact max_le (hbound 0) (hbound 1)

end
end ElmanSilvesterWathen.Chapter01
