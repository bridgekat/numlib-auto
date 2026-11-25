/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.TriangularTaylorHoodRows

/-! # The pressure kernel on arbitrary adjacent triangles -/

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 EuclideanSpace Matrix
open scoped Matrix

noncomputable section

local notation "V" => FlowSpace 2

variable (A B C D : V) (ha : LinearIndependent ℝ ![B - A, C - A])
  (hd : LinearIndependent ℝ ![B - D, C - D])

/-- The assembled midpoint velocity rows for the triangles with off-edge
vertices (A,D) and common endpoints (B,C). The four columns are ordered
(A,B,D,C). -/
def stokesTriangularPairP2P1PressureRows : Matrix (Fin 2) (Fin 4) ℝ :=
  let r := stokesTriangleP2P1EdgeCellRow A B C ha
  let s := stokesTriangleP2P1EdgeCellRow D B C hd
  Matrix.of fun i => ![r i 0, r i 1 + s i 1, s i 0, r i 2 + s i 2]

private theorem directionalCoord (L : V →L[ℝ] ℝ) (z : V) :
    (∑ i : Fin 2, z i * L (EuclideanSpace.single i 1)) = L z := by
  have h : ∑ i : Fin 2, z i • EuclideanSpace.single i (1 : ℝ) = z := by
    ext i
    fin_cases i <;>
      simp [Fin.sum_univ_two, PiLp.add_apply, PiLp.smul_apply]
  calc
    _ = L (∑ i : Fin 2, z i • EuclideanSpace.single i (1 : ℝ)) := by
      simp only [map_sum, map_smul, smul_eq_mul]
    _ = _ := congrArg L h

private theorem triangleCellDirection (h : LinearIndependent ℝ ![B - A, C - A])
    (z : V) (k : Fin 3) :
    (∑ i : Fin 2, z i * stokesTriangleP2P1EdgeCellRow A B C h i k) =
      -(|(triangleJacobian A B C).det| / 6) *
        (stokesTriangleReferenceCoordinate A B C h 0 z * (if k = 2 then 2 else 1) +
           stokesTriangleReferenceCoordinate A B C h 1 z * (if k = 1 then 2 else 1)) := by
  simp_rw [stokesTriangleP2P1EdgeCellRow_eq, triangleP1Mass_apply]
  rw [← directionalCoord (stokesTriangleReferenceCoordinate A B C h 0) z,
    ← directionalCoord (stokesTriangleReferenceCoordinate A B C h 1) z]
  simp only [Fin.sum_univ_two]
  ring

private theorem triangleCellPressureDirection
    (h : LinearIndependent ℝ ![B - A, C - A]) (z : V) (p₀ p₁ p₂ : ℝ) :
    (∑ i : Fin 2, z i *
      (stokesTriangleP2P1EdgeCellRow A B C h i 0 * p₀ +
        stokesTriangleP2P1EdgeCellRow A B C h i 1 * p₁ +
          stokesTriangleP2P1EdgeCellRow A B C h i 2 * p₂)) =
      -(|(triangleJacobian A B C).det| / 6) *
        (stokesTriangleReferenceCoordinate A B C h 0 z * (p₀ + p₁ + 2 * p₂) +
          stokesTriangleReferenceCoordinate A B C h 1 z * (p₀ + 2 * p₁ + p₂)) := by
  calc
    _ = (∑ i : Fin 2, z i * stokesTriangleP2P1EdgeCellRow A B C h i 0) * p₀ +
        (∑ i : Fin 2, z i * stokesTriangleP2P1EdgeCellRow A B C h i 1) * p₁ +
        (∑ i : Fin 2, z i * stokesTriangleP2P1EdgeCellRow A B C h i 2) * p₂ := by
      simp only [Fin.sum_univ_two]
      ring
    _ = _ := by
      rw [triangleCellDirection, triangleCellDirection, triangleCellDirection]
      norm_num
      ring

private theorem trianglePairDirection (z : V) (p : Fin 4 → ℝ) :
    (∑ i : Fin 2, z i * (stokesTriangularPairP2P1PressureRows A B C D ha hd *ᵥ p) i) =
      (∑ i : Fin 2, z i *
        (stokesTriangleP2P1EdgeCellRow A B C ha i 0 * p 0 +
          stokesTriangleP2P1EdgeCellRow A B C ha i 1 * p 1 +
            stokesTriangleP2P1EdgeCellRow A B C ha i 2 * p 3)) +
      (∑ i : Fin 2, z i *
        (stokesTriangleP2P1EdgeCellRow D B C hd i 0 * p 2 +
          stokesTriangleP2P1EdgeCellRow D B C hd i 1 * p 1 +
            stokesTriangleP2P1EdgeCellRow D B C hd i 2 * p 3)) := by
  simp [stokesTriangularPairP2P1PressureRows, mulVec, dotProduct, Fin.sum_univ_succ]
  ring

private theorem triangleCoordinate_tangent (h : LinearIndependent ℝ ![B - A, C - A]) :
    stokesTriangleReferenceCoordinate A B C h 0 (C - B) = -1 ∧
      stokesTriangleReferenceCoordinate A B C h 1 (C - B) = 1 := by
  have he : (triangleEquiv A B C h).symm (C - B) = WithLp.toLp 2 ![-1, 1] := by
    apply (triangleEquiv A B C h).injective
    rw [ContinuousLinearEquiv.apply_symm_apply, triangleEquiv_apply]
    change C - B = (-1 : ℝ) • (B - A) + (1 : ℝ) • (C - A)
    rw [neg_one_smul, one_smul]
    abel
  change ((triangleEquiv A B C h).symm (C - B)) 0 = -1 ∧
    ((triangleEquiv A B C h).symm (C - B)) 1 = 1
  rw [he]
  exact ⟨rfl, rfl⟩

private theorem triangleCoordinate_normal (h : LinearIndependent ℝ ![B - A, C - A]) (z : V) :
    (triangleJacobian A B C).det *
      (stokesTriangleReferenceCoordinate A B C h 0 z +
        stokesTriangleReferenceCoordinate A B C h 1 z) =
      (C 1 - B 1) * z 0 + (B 0 - C 0) * z 1 := by
  let y := (triangleEquiv A B C h).symm z
  have hy : triangleEquiv A B C h y = z := (triangleEquiv A B C h).apply_symm_apply z
  rw [triangleEquiv_apply] at hy
  have h₀ := congrArg (fun w : V => w 0) hy
  have h₁ := congrArg (fun w : V => w 1) hy
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply] at h₀ h₁
  change (triangleJacobian A B C).det * (y 0 + y 1) = _
  rw [triangleJacobian_det]
  linear_combination (C 1 - B 1) * h₀ + (B 0 - C 0) * h₁

private theorem trianglePair_tangentialRow (p : Fin 4 → ℝ) :
    (∑ i : Fin 2, (C - B) i * (stokesTriangularPairP2P1PressureRows A B C D ha hd *ᵥ p) i) =
      ((|(triangleJacobian A B C).det| + |(triangleJacobian D B C).det|) / 6) * (p 3 - p 1) := by
  rw [trianglePairDirection, triangleCellPressureDirection, triangleCellPressureDirection]
  obtain ⟨ha₀, ha₁⟩ := triangleCoordinate_tangent A B C ha
  obtain ⟨hd₀, hd₁⟩ := triangleCoordinate_tangent D B C hd
  rw [ha₀, ha₁, hd₀, hd₁]
  ring

private theorem trianglePair_normalRow (hA : 0 < (triangleJacobian A B C).det)
    (hD : (triangleJacobian D B C).det < 0) (p : Fin 4 → ℝ) (he : p 1 = p 3) (z : V) :
    (∑ i : Fin 2, z i * (stokesTriangularPairP2P1PressureRows A B C D ha hd *ᵥ p) i) =
      ((p 2 - p 0) / 6) * ((C 1 - B 1) * z 0 + (B 0 - C 0) * z 1) := by
  rw [trianglePairDirection, triangleCellPressureDirection, triangleCellPressureDirection,
    abs_of_pos hA, abs_of_neg hD, ← he]
  have hA' := triangleCoordinate_normal A B C ha z
  have hD' := triangleCoordinate_normal D B C hd z
  linear_combination (-((p 0 + 3 * p 1) / 6)) * hA' + ((p 2 + 3 * p 1) / 6) * hD'

set_option maxHeartbeats 2600000 in
-- Testing along the common edge and its normal separates the two pressure differences.
/-- On any two nondegenerate triangles with off-edge vertices on opposite
sides of the common edge, the midpoint tests force equality of the two
off-edge pressures and equality of the two endpoint pressures. -/
theorem stokesTriangularPairP2P1PressureRows_kernel
    (hA : 0 < (triangleJacobian A B C).det)
    (hD : (triangleJacobian D B C).det < 0) (p : Fin 4 → ℝ) :
    stokesTriangularPairP2P1PressureRows A B C D ha hd *ᵥ p = 0 ↔
      p 0 = p 2 ∧ p 1 = p 3 := by
  let R := stokesTriangularPairP2P1PressureRows A B C D ha hd
  constructor
  · intro hrows
    have ht := trianglePair_tangentialRow A B C D ha hd p
    change (∑ i : Fin 2, (C - B) i * (R *ᵥ p) i) = _ at ht
    change R *ᵥ p = 0 at hrows
    simp only [hrows, Pi.zero_apply, mul_zero, Finset.sum_const_zero] at ht
    have hpos : 0 < (|(triangleJacobian A B C).det| + |(triangleJacobian D B C).det|) / 6 :=
      div_pos (add_pos_of_pos_of_nonneg (abs_pos.mpr hA.ne') (abs_nonneg _)) (by norm_num)
    have he : p 1 = p 3 := (sub_eq_zero.mp
      ((mul_eq_zero.mp ht.symm).resolve_left hpos.ne')).symm
    refine ⟨?_, he⟩
    let n : V := WithLp.toLp 2 ![C 1 - B 1, B 0 - C 0]
    have hn : 0 < (C 1 - B 1) ^ 2 + (B 0 - C 0) ^ 2 := by
      by_contra! h
      have h₁ : C 1 = B 1 := by
        have hsq : (C 1 - B 1) ^ 2 = 0 := by nlinarith only [h, sq_nonneg (B 0 - C 0)]
        exact sub_eq_zero.mp ((pow_eq_zero_iff (by decide : 2 ≠ 0)).mp hsq)
      have h₀ : B 0 = C 0 := by
        have hsq : (B 0 - C 0) ^ 2 = 0 := by nlinarith only [h, sq_nonneg (C 1 - B 1)]
        exact sub_eq_zero.mp ((pow_eq_zero_iff (by decide : 2 ≠ 0)).mp hsq)
      rw [triangleJacobian_det, h₁, ← h₀] at hA
      linarith only [hA]
    have hh := trianglePair_normalRow A B C D ha hd hA hD p he n
    change (∑ i : Fin 2, n i * (R *ᵥ p) i) =
      (p 2 - p 0) / 6 * ((C 1 - B 1) * (C 1 - B 1) + (B 0 - C 0) * (B 0 - C 0)) at hh
    rw [← pow_two, ← pow_two] at hh
    simp only [hrows, Pi.zero_apply, mul_zero, Finset.sum_const_zero] at hh
    have hzero := (mul_eq_zero.mp hh.symm).resolve_right hn.ne'
    linarith only [hzero]
  · rintro ⟨ho, he⟩
    funext i
    have hh := trianglePair_normalRow A B C D ha hd hA hD p he (EuclideanSpace.single i 1)
    rw [ho, sub_self, zero_div, zero_mul] at hh
    simpa [PiLp.single_apply] using hh

/-- Attaching a triangle along the side from (A) to (C) of the first
triangle removes the remaining alternating mode in Figure 3.17. -/
theorem stokesTriangularTripleP2P1_kernel_alongAC
    (E : V) (he : LinearIndependent ℝ ![A - E, C - E])
    (hb : LinearIndependent ℝ ![A - B, C - B])
    (hA : 0 < (triangleJacobian A B C).det)
    (hD : (triangleJacobian D B C).det < 0)
    (hE : 0 < (triangleJacobian E A C).det)
    (hB : (triangleJacobian B A C).det < 0)
    (p : Fin 5 → ℝ) :
    (stokesTriangularPairP2P1PressureRows A B C D ha hd *ᵥ
        (![p 0, p 1, p 2, p 3] : Fin 4 → ℝ) = 0 ∧
      stokesTriangularPairP2P1PressureRows E A C B he hb *ᵥ
        (![p 4, p 0, p 1, p 3] : Fin 4 → ℝ) = 0) ↔
      ∃ c : ℝ, ∀ j, p j = c := by
  rw [stokesTriangularPairP2P1PressureRows_kernel A B C D ha hd hA hD,
    stokesTriangularPairP2P1PressureRows_kernel E A C B he hb hE hB]
  constructor
  · rintro ⟨⟨h02, h13⟩, ⟨h41, h03⟩⟩
    change p 0 = p 2 at h02
    change p 1 = p 3 at h13
    change p 4 = p 1 at h41
    change p 0 = p 3 at h03
    refine ⟨p 0, fun j => ?_⟩
    fin_cases j
    · rfl
    · exact h13.trans h03.symm
    · exact h02.symm
    · exact h03.symm
    · exact h41.trans (h13.trans h03.symm)
  · rintro ⟨c, hc⟩
    simp [hc]

/-- A triangle attached along the side from (A) to (B) gives the
same constant pressure kernel by the other midpoint constraint. -/
theorem stokesTriangularTripleP2P1_kernel_alongAB
    (E : V) (hc : LinearIndependent ℝ ![A - C, B - C])
    (he : LinearIndependent ℝ ![A - E, B - E])
    (hA : 0 < (triangleJacobian A B C).det)
    (hD : (triangleJacobian D B C).det < 0)
    (hC : 0 < (triangleJacobian C A B).det)
    (hE : (triangleJacobian E A B).det < 0)
    (p : Fin 5 → ℝ) :
    (stokesTriangularPairP2P1PressureRows A B C D ha hd *ᵥ
        (![p 0, p 1, p 2, p 3] : Fin 4 → ℝ) = 0 ∧
      stokesTriangularPairP2P1PressureRows C A B E hc he *ᵥ
        (![p 3, p 0, p 4, p 1] : Fin 4 → ℝ) = 0) ↔
      ∃ c : ℝ, ∀ j, p j = c := by
  rw [stokesTriangularPairP2P1PressureRows_kernel A B C D ha hd hA hD,
    stokesTriangularPairP2P1PressureRows_kernel C A B E hc he hC hE]
  constructor
  · rintro ⟨⟨h02, h13⟩, ⟨h34, h01⟩⟩
    change p 0 = p 2 at h02
    change p 1 = p 3 at h13
    change p 3 = p 4 at h34
    change p 0 = p 1 at h01
    refine ⟨p 0, fun j => ?_⟩
    fin_cases j
    · rfl
    · exact h01.symm
    · exact h02.symm
    · exact h13.symm.trans h01.symm
    · exact h34.symm.trans (h13.symm.trans h01.symm)
  · rintro ⟨c, hc⟩
    simp [hc]

end
end ElmanSilvesterWathen.Chapter03
