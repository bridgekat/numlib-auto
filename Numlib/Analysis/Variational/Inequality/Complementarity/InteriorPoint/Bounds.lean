/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Complementarity.InteriorPoint.EquiMonotone

/-!
# Bounds from cross pairings and coordinate products
-/

open Set
open scoped RealInnerProductSpace

namespace Complementarity.InteriorPoint

variable {ι : Type*} [Fintype ι]
local notation "V" => EuclideanSpace ℝ ι

omit [Fintype ι] in
/-- Any two strictly positive finite vectors have a common positive
lower bound for their coordinates. -/
theorem exists_pos_le_coordinates [Finite ι] {a b : V} (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) :
    ∃ δ > (0 : ℝ), ∀ i, δ ≤ a i ∧ δ ≤ b i := by
  classical
  let := Fintype.ofFinite ι
  cases isEmpty_or_nonempty ι with
  | inl he =>
    exact ⟨1, one_pos, fun i => (he.false i).elim⟩
  | inr hn =>
    let δ := Finset.univ.inf' Finset.univ_nonempty (fun i => min (a i) (b i))
    refine ⟨δ, (Finset.lt_inf'_iff _).mpr (fun i _ => lt_min (ha i) (hb i)), fun i => ?_⟩
    exact le_min_iff.mp (Finset.inf'_le _ (Finset.mem_univ i))

/-- The real Euclidean pairing is the sum of the coordinate products. -/
theorem inner_eq_sum_coordProduct (x y : V) : ⟪x, y⟫ = ∑ i, x i * y i := by
  simp only [PiLp.inner_apply, Real.inner_apply]

/-- A common upper bound on coordinate products bounds the pairing. -/
theorem inner_le_card_mul_of_coordProduct_le {x y : V} {r : ℝ}
    (h : ∀ i, x i * y i ≤ r) : ⟪x, y⟫ ≤ Fintype.card ι * r := by
  rw [inner_eq_sum_coordProduct]
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
    Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)

/-- A bound on a positively weighted sum of two nonnegative vectors
gives a common coordinate bound and therefore a bound on their pair norm. -/
theorem norm_pair_le_of_nonneg_cross_bound {x y a b : V} {δ r : ℝ}
    (hx : x ∈ nonnegOrthant ι) (hy : y ∈ nonnegOrthant ι) (hδ : 0 < δ)
    (ha : ∀ i, δ ≤ a i) (hb : ∀ i, δ ≤ b i)
    (h : ⟪x, a⟫ + ⟪y, b⟫ ≤ r) :
    ‖(x, y)‖ ≤ ‖(WithLp.toLp 2 (fun _ : ι => r / δ) : V)‖ := by
  rw [inner_eq_sum_coordProduct, inner_eq_sum_coordProduct] at h
  have hna (i : ι) : 0 ≤ x i * a i := mul_nonneg (hx i) (hδ.le.trans (ha i))
  have hnb (i : ι) : 0 ≤ y i * b i := mul_nonneg (hy i) (hδ.le.trans (hb i))
  have hxa (i : ι) : x i ≤ r / δ := (le_div_iff₀ hδ).mpr <|
    (mul_le_mul_of_nonneg_left (ha i) (hx i)).trans <|
      (Finset.single_le_sum (fun j _ => hna j) (Finset.mem_univ i)).trans <|
        (le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => hnb j)).trans h
  have hyb (i : ι) : y i ≤ r / δ := (le_div_iff₀ hδ).mpr <|
    (mul_le_mul_of_nonneg_left (hb i) (hy i)).trans <|
      (Finset.single_le_sum (fun j _ => hnb j) (Finset.mem_univ i)).trans <|
        (le_add_of_nonneg_left (Finset.sum_nonneg fun j _ => hna j)).trans h
  apply max_le
  · apply norm_le_of_coord_abs_le
    intro i
    change |x i| ≤ |r / δ|
    rw [abs_of_nonneg (hx i)]
    exact (hxa i).trans (le_abs_self _)
  · apply norm_le_of_coord_abs_le
    intro i
    change |y i| ≤ |r / δ|
    rw [abs_of_nonneg (hy i)]
    exact (hyb i).trans (le_abs_self _)

end Complementarity.InteriorPoint
