import Numlib.ThirdParty.Grunbaum.BrunnMinkowski

/-!
# The Brunn–Minkowski inequality on Euclidean spaces

A volume-preserving reindexing transports Brunn–Minkowski from natural-number
coordinates to any nonempty finite coordinate type.
-/

open Set
open scoped ENNReal Pointwise

namespace MeasureTheory

/-- The Brunn–Minkowski inequality for nonempty measurable sets in a
positive-dimensional Euclidean space, with measurable Minkowski sum. -/
theorem brunn_minkowski_euclideanSpace {m : Type*} [Fintype m] [Nonempty m]
    {A B : Set (EuclideanSpace ℝ m)} (hA : A.Nonempty) (hAm : MeasurableSet A)
    (hB : B.Nonempty) (hBm : MeasurableSet B) (hAB : MeasurableSet (A + B)) :
    volume A ^ (Fintype.card m : ℝ)⁻¹ + volume B ^ (Fintype.card m : ℝ)⁻¹ ≤
      volume (A + B) ^ (Fintype.card m : ℝ)⁻¹ := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero : Fintype.card m ≠ 0)
  let e : EuclideanSpace ℝ m ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1)) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ ((Fintype.equivFin m).trans (finCongr hd))
  let M := e.toHomeomorph.toMeasurableEquiv
  have hpres : MeasurePreserving e volume volume := e.measurePreserving
  have hm (S : Set (EuclideanSpace ℝ m)) (hS : MeasurableSet S) : MeasurableSet (e '' S) :=
    M.measurableSet_image.mpr hS
  have hvol (S : Set (EuclideanSpace ℝ m)) (hS : MeasurableSet S) :
      volume (e '' S) = volume S := by
    rw [← hpres.map_eq, Measure.map_apply e.continuous.measurable (hm S hS),
      preimage_image_eq _ e.injective]
  have he : e '' A + e '' B = e '' (A + B) := by
    ext x
    simp only [mem_add, mem_image, exists_exists_and_eq_and]
    constructor
    · rintro ⟨a, ha, b, hb, rfl⟩
      exact ⟨a + b, ⟨a, ha, b, hb, rfl⟩, map_add e a b⟩
    · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
      exact ⟨a, ha, b, hb, (map_add e a b).symm⟩
  have h := brunn_minkowski_fin_euclideanSpace
    (hA.image e) (hm A hAm) (hB.image e) (hm B hBm)
    (by rw [he]; exact hm (A + B) hAB)
  rw [hvol A hAm, hvol B hBm, he, hvol (A + B) hAB] at h
  simpa only [hd, Nat.cast_succ] using h

end MeasureTheory
