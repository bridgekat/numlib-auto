/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.RectangularQ2Q1PressureRows
import NumlibSurface.ElmanSilvesterWathen.Chapter01.RectangleLocalQ1Bounds

/-!
# Elman, Silvester and Wathen, Chapter 3: Quantitative pressure control by center and tangential midpoint rows

This module accompanies Chapter 3 of [elman2014finite]. Arithmetic mean of the four pressure values
of a rectangular cell.
-/

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 Matrix
open scoped Matrix

noncomputable section

/-- Arithmetic mean of the four pressure values of a rectangular cell. -/
def q2q1CornerAverage (p : Fin 4 → ℝ) : ℝ := (p 0 + p 1 + p 2 + p 3) / 4

/-- The one-cell weight in a tangential midpoint row is the length of
the cell in the direction normal to the side. -/
def q2q1SideTransverseLength (T : PoissonRectangle) (e : Fin 4) : ℝ :=
  if poissonRectangleSideTangent e = 0 then T.height else T.width

/-- The midpoint row on a shared side, with a common directed pressure
difference and both incident transverse lengths. -/
def q2q1SharedTangentialRow (T S : PoissonRectangle) (e f : Fin 4) (p : Fin 4 → ℝ) : ℝ :=
  ((q2q1SideTransverseLength T e + q2q1SideTransverseLength S f) / 9) *
    (p (PoissonRectangle.edgeEnd e) - p (PoissonRectangle.edgeStart e))

private theorem pressure_square_scaling {A d w q m ρ : ℝ}
    (hw : 0 ≤ w) (hwd : w ≤ d) (hA : A ≤ ρ * w ^ 2) (hρ : 0 ≤ ρ)
    (hm : m = d * q) : A * q ^ 2 ≤ ρ * m ^ 2 := by
  calc
    _ ≤ (ρ * w ^ 2) * q ^ 2 := mul_le_mul_of_nonneg_right hA (sq_nonneg q)
    _ ≤ (ρ * d ^ 2) * q ^ 2 :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left ((sq_le_sq₀ hw (hw.trans hwd)).mpr hwd) hρ) (sq_nonneg q)
    _ = _ := by rw [hm]; ring

set_option maxHeartbeats 1600000 in
-- The four choices of side and vertex use the same centered coefficients.
/-- Two center rows and any incident tangential midpoint row control the
area-weighted square of every local nodal deviation. The incident cell
may have a different transverse length. -/
theorem q2q1CornerDeviation_sq_le (T S : PoissonRectangle) (e f : Fin 4)
    {ρ : ℝ} (hρ : T.aspect ≤ ρ) (p : Fin 4 → ℝ) (k : Fin 4) :
    (T.width * T.height) * (p k - q2q1CornerAverage p) ^ 2 ≤
      128 * ρ * (((q2q1CenterPressureRows T.width T.height *ᵥ p) 0) ^ 2 +
        ((q2q1CenterPressureRows T.width T.height *ᵥ p) 1) ^ 2 +
        (q2q1SharedTangentialRow T S e f p) ^ 2) := by
  let A := T.width * T.height
  let x := -p 0 + p 1 + p 2 - p 3
  let y := -p 0 - p 1 + p 2 + p 3
  let z := p 0 - p 1 + p 2 - p 3
  let t := p (PoissonRectangle.edgeEnd e) - p (PoissonRectangle.edgeStart e)
  let w := q2q1SideTransverseLength T e
  let v := q2q1SideTransverseLength S f
  let mx := (q2q1CenterPressureRows T.width T.height *ᵥ p) 0
  let my := (q2q1CenterPressureRows T.width T.height *ᵥ p) 1
  let mt := q2q1SharedTangentialRow T S e f p
  have hA : 0 ≤ A := mul_nonneg T.width_pos.le T.height_pos.le
  have hρ₀ : 0 ≤ ρ := zero_le_one.trans (T.one_le_aspect.trans hρ)
  have hw : 0 ≤ w := by
    unfold w q2q1SideTransverseLength
    split
    · exact T.height_pos.le
    · exact T.width_pos.le
  have hv : 0 ≤ v := by
    unfold v q2q1SideTransverseLength
    split
    · exact S.height_pos.le
    · exact S.width_pos.le
  have hAx : A ≤ ρ * T.height ^ 2 := by
    have h := (div_le_iff₀ T.height_pos).mp ((le_max_left _ _).trans hρ)
    calc
      _ ≤ (ρ * T.height) * T.height := mul_le_mul_of_nonneg_right h T.height_pos.le
      _ = _ := by ring
  have hAy : A ≤ ρ * T.width ^ 2 := by
    have h := (div_le_iff₀ T.width_pos).mp ((le_max_right _ _).trans hρ)
    calc
      _ ≤ T.width * (ρ * T.width) := mul_le_mul_of_nonneg_left h T.width_pos.le
      _ = _ := by ring
  have hx : mx = 2 / 9 * (T.height * x) := by
    simp [mx, x, q2q1CenterPressureRows, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
    ring
  have hy : my = 2 / 9 * (T.width * y) := by
    simp [my, y, q2q1CenterPressureRows, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
    ring
  have hmt : 9 * mt = (w + v) * t := by
    dsimp only [mt, w, v, t, q2q1SharedTangentialRow]
    ring
  have hAt : A ≤ ρ * w ^ 2 := by
    unfold w q2q1SideTransverseLength
    split
    · exact hAx
    · exact hAy
  have hpx : A * x ^ 2 ≤ (81 / 4) * ρ * mx ^ 2 := by
    have h := pressure_square_scaling T.height_pos.le le_rfl hAx hρ₀
      (rfl : T.height * x = T.height * x)
    rw [hx]
    convert h using 1; ring
  have hpy : A * y ^ 2 ≤ (81 / 4) * ρ * my ^ 2 := by
    have h := pressure_square_scaling T.width_pos.le le_rfl hAy hρ₀
      (rfl : T.width * y = T.width * y)
    rw [hy]
    convert h using 1; ring
  have hpt : A * t ^ 2 ≤ 81 * ρ * mt ^ 2 := by
    have h := pressure_square_scaling hw (le_add_of_nonneg_right hv) hAt hρ₀ hmt
    convert h using 1; ring
  have hz : z ^ 2 ≤ 8 * t ^ 2 + 2 * (x ^ 2 + y ^ 2) := by
    have h (a b : ℝ) : (a - b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
      nlinarith only [sq_nonneg (a + b)]
    have h0 := h x (2 * (p 1 - p 0))
    have h1 := h y (2 * (p 2 - p 1))
    have h2 := h x (2 * (p 2 - p 3))
    have h3 := h y (2 * (p 3 - p 0))
    have hx₀ := sq_nonneg x
    have hy₀ := sq_nonneg y
    dsimp [x, y] at h0 h1 h2 h3 hx₀ hy₀
    fin_cases e <;>
      norm_num [z, t, x, y, PoissonRectangle.edgeStart, PoissonRectangle.edgeEnd] <;>
      nlinarith only [h0, h1, h2, h3, hx₀, hy₀]
  have hdev : (p k - q2q1CornerAverage p) ^ 2 ≤ (3 / 16) * (x ^ 2 + y ^ 2 + z ^ 2) := by
    have h (a b c : ℝ) :
        (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
      nlinarith only [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (b - c)]
    fin_cases k
    · convert (mul_le_mul_of_nonneg_right (h (-x) (-y) z) (by norm_num : (0 : ℝ) ≤ 1 / 16))
        using 1 <;> dsimp [x, y, z, q2q1CornerAverage] <;> ring
    · convert (mul_le_mul_of_nonneg_right (h x (-y) (-z)) (by norm_num : (0 : ℝ) ≤ 1 / 16))
        using 1 <;> dsimp [x, y, z, q2q1CornerAverage] <;> ring
    · convert (mul_le_mul_of_nonneg_right (h x y z) (by norm_num : (0 : ℝ) ≤ 1 / 16))
        using 1 <;> dsimp [x, y, z, q2q1CornerAverage] <;> ring
    · convert (mul_le_mul_of_nonneg_right (h (-x) y (-z)) (by norm_num : (0 : ℝ) ≤ 1 / 16))
        using 1 <;> dsimp [x, y, z, q2q1CornerAverage] <;> ring
  have hAz := mul_le_mul_of_nonneg_left hz hA
  have hAd := mul_le_mul_of_nonneg_left hdev hA
  change A * (p k - q2q1CornerAverage p) ^ 2 ≤ 128 * ρ * (mx ^ 2 + my ^ 2 + mt ^ 2)
  nlinarith only [hpx, hpy, hpt, hAz, hAd,
    mul_nonneg hρ₀ (sq_nonneg mx), mul_nonneg hρ₀ (sq_nonneg my), mul_nonneg hρ₀ (sq_nonneg mt)]

end
end ElmanSilvesterWathen.Chapter03
