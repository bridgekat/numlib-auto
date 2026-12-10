/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Matrix.ToEuclideanLin
import Numlib.Analysis.Variational.Inequality.AffineUniqueSolvability
import Numlib.Analysis.Variational.Inequality.Existence

/-!
# Natural-map bijectivity and uniqueness under all shifts

The natural-map fibers test only shifts in the range of $M-I$. For the triangle
with vertices $(-1,2),(0,1),(1,2)$ and $M=\operatorname{diag}(-1/2,1)$, all
horizontal shifts have unique solutions. The shift $(0,-2)$ has a solution
at each endpoint of the top edge.
-/

open Set ConvexAnalysis

namespace FacchineiPang.Chapter04

local notation "E" => EuclideanSpace ℝ (Fin 2)

private def pair (u v : ℝ) : E := WithLp.toLp 2 ![u, v]

private def naturalTriangle : Set E := {x | 1 + x 0 ≤ x 1 ∧ 1 - x 0 ≤ x 1 ∧ x 1 ≤ 2}

private noncomputable def triangleMatrix : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![-1 / 2, 1]

private theorem triangleMatrix_apply₀ (x : E) :
    (triangleMatrix.toEuclideanLin x) 0 = -x 0 / 2 := by
  change (triangleMatrix.mulVec (WithLp.ofLp x)) 0 = -x 0 / 2
  simp [triangleMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two, div_eq_mul_inv, mul_comm]

private theorem triangleMatrix_apply₁ (x : E) : (triangleMatrix.toEuclideanLin x) 1 = x 1 := by
  change (triangleMatrix.mulVec (WithLp.ofLp x)) 1 = x 1
  simp [triangleMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private theorem mem_naturalTriangle_pair (u v : ℝ) :
    pair u v ∈ naturalTriangle ↔ 1 + u ≤ v ∧ 1 - u ≤ v ∧ v ≤ 2 := Iff.rfl

private theorem naturalTriangle_coords {x : E} (h : x ∈ naturalTriangle) :
    1 + x 0 ≤ x 1 ∧ 1 - x 0 ≤ x 1 ∧ x 1 ≤ 2 := h

private theorem naturalTriangle_bounds {x : E} (h : x ∈ naturalTriangle) :
    -1 ≤ x 0 ∧ x 0 ≤ 1 ∧ 1 ≤ x 1 ∧ x 1 ≤ 2 := by
  obtain ⟨ha, hb, hc⟩ := naturalTriangle_coords h
  exact ⟨by linarith, by linarith, by linarith, hc⟩

private theorem naturalTriangle_polyhedral : Polyhedral naturalTriangle := by
  let c₀ := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).toLinearMap
  let c₁ := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).toLinearMap
  have he : naturalTriangle =
      {x : E | (c₀ - c₁) x ≤ -1} ∩ ({x : E | (-c₀ - c₁) x ≤ -1} ∩ {x : E | c₁ x ≤ 2}) := by
    ext x
    change (1 + x 0 ≤ x 1 ∧ 1 - x 0 ≤ x 1 ∧ x 1 ≤ 2) ↔
      (x 0 - x 1 ≤ -1 ∧ -x 0 - x 1 ≤ -1 ∧ x 1 ≤ 2)
    constructor <;> rintro ⟨h₀, h₁, h₂⟩ <;> exact ⟨by linarith, by linarith, h₂⟩
  rw [he]
  exact (polyhedral_halfSpace (c₀ - c₁) (-1)).inter
    ((polyhedral_halfSpace (-c₀ - c₁) (-1)).inter (polyhedral_halfSpace c₁ 2))

private theorem naturalTriangle_compact : IsCompact naturalTriangle := by
  apply Metric.isCompact_iff_isClosed_bounded.mpr
  refine ⟨naturalTriangle_polyhedral.isClosed, isBounded_iff_forall_norm_le.mpr ⟨3, ?_⟩⟩
  intro x hx
  obtain ⟨ha, hb, hc, hd⟩ := naturalTriangle_bounds hx
  rw [← sq_le_sq₀ (norm_nonneg x) (by norm_num : (0 : ℝ) ≤ 3),
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  have h₀ := mul_nonneg (show 0 ≤ x 0 + 1 by linarith) (show 0 ≤ 1 - x 0 by linarith)
  have h₁ := mul_nonneg (show 0 ≤ x 1 + 2 by linarith) (show 0 ≤ 2 - x 1 by linarith)
  nlinarith only [h₀, h₁]

private theorem triangleVI_iff (q x : E) :
    IsVariationalInequalitySolution (fun y => q + triangleMatrix.toEuclideanLin y)
      0 0 naturalTriangle x ↔
    x ∈ naturalTriangle ∧ ∀ y ∈ naturalTriangle,
      0 ≤ (y 0 - x 0) * (q 0 - x 0 / 2) + (y 1 - x 1) * (q 1 + x 1) := by
  rw [isVariationalInequalitySolution_zero_zero_iff]
  refine and_congr_right fun _ => forall_congr' fun y => forall_congr' fun _ => ?_
  simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]
  change 0 ≤ (y 0 - x 0) * (q + triangleMatrix.toEuclideanLin x) 0 +
    (y 1 - x 1) * (q + triangleMatrix.toEuclideanLin x) 1 ↔ _
  rw [PiLp.add_apply, PiLp.add_apply, triangleMatrix_apply₀, triangleMatrix_apply₁,
    neg_div, ← sub_eq_add_neg]

private theorem triangleVI_active_lower {q x : E} (hq : q 1 = 0)
    (hx : IsVariationalInequalitySolution (fun y => q + triangleMatrix.toEuclideanLin y)
      0 0 naturalTriangle x) : x 1 = 1 + |x 0| := by
  obtain ⟨hxK, htest⟩ := (triangleVI_iff q x).mp hx
  obtain ⟨h₀, h₁, h₂⟩ := naturalTriangle_coords hxK
  have hy : pair (x 0) (1 + |x 0|) ∈ naturalTriangle := by
    rw [mem_naturalTriangle_pair]
    exact ⟨by linarith [le_abs_self (x 0)], by linarith [neg_le_abs (x 0)], by
      obtain ⟨hla, hlb, _, _⟩ := naturalTriangle_bounds hxK
      have h := abs_le.mpr ⟨hla, hlb⟩
      linarith⟩
  have ht := htest _ hy
  change 0 ≤ (x 0 - x 0) * (q 0 - x 0 / 2) + (1 + |x 0| - x 1) * (q 1 + x 1) at ht
  rw [sub_self, zero_mul, zero_add, hq, zero_add] at ht
  have hpos : 0 < x 1 := by linarith
  have hlower := nonneg_of_mul_nonneg_left ht hpos
  have habs : |x 0| ≤ x 1 - 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  linarith

private theorem triangleVI_unique_horizontal {q x y : E} (hq : q 1 = 0)
    (hx : IsVariationalInequalitySolution (fun z => q + triangleMatrix.toEuclideanLin z)
      0 0 naturalTriangle x)
    (hy : IsVariationalInequalitySolution (fun z => q + triangleMatrix.toEuclideanLin z)
      0 0 naturalTriangle y) : x = y := by
  have hxb := triangleVI_active_lower hq hx
  have hyb := triangleVI_active_lower hq hy
  obtain ⟨hxK, htestx⟩ := (triangleVI_iff q x).mp hx
  obtain ⟨hyK, htesty⟩ := (triangleVI_iff q y).mp hy
  have ha := htestx y hyK
  have hb := htesty x hxK
  have hsame : x 0 = y 0 → x = y := by
    intro he
    have hv : x 1 = y 1 := by rw [hxb, hyb, he]
    apply WithLp.ofLp_injective 2
    funext i
    fin_cases i <;> first | exact he | exact hv
  by_cases hp : 0 ≤ x 0 ∧ 0 ≤ y 0
  · rw [hxb, hyb, abs_of_nonneg hp.1, abs_of_nonneg hp.2] at ha hb
    apply hsame
    nlinarith only [ha, hb, sq_nonneg (x 0 - y 0)]
  by_cases hn : x 0 ≤ 0 ∧ y 0 ≤ 0
  · rw [hxb, hyb, abs_of_nonpos hn.1, abs_of_nonpos hn.2] at ha hb
    apply hsame
    nlinarith only [ha, hb, sq_nonneg (x 0 - y 0)]
  have hv : pair 0 1 ∈ naturalTriangle := by norm_num [mem_naturalTriangle_pair]
  have hpos {z : E} (hz : 0 < z 0) (hzb : z 1 = 1 + |z 0|)
      (htest : ∀ w ∈ naturalTriangle, 0 ≤ (w 0 - z 0) * (q 0 - z 0 / 2) +
        (w 1 - z 1) * (q 1 + z 1)) : q 0 ≤ -1 := by
    have hc := htest _ hv
    change 0 ≤ (0 - z 0) * (q 0 - z 0 / 2) + (1 - z 1) * (q 1 + z 1) at hc
    rw [hzb, abs_of_pos hz, hq] at hc
    have hfac : 0 ≤ z 0 * (-q 0 - 1 - z 0 / 2) := by linarith only [hc]
    linarith [nonneg_of_mul_nonneg_right hfac hz]
  have hneg {z : E} (hz : z 0 < 0) (hzb : z 1 = 1 + |z 0|)
      (htest : ∀ w ∈ naturalTriangle, 0 ≤ (w 0 - z 0) * (q 0 - z 0 / 2) +
        (w 1 - z 1) * (q 1 + z 1)) : 1 ≤ q 0 := by
    have hc := htest _ hv
    change 0 ≤ (0 - z 0) * (q 0 - z 0 / 2) + (1 - z 1) * (q 1 + z 1) at hc
    rw [hzb, abs_of_neg hz, hq] at hc
    have hfac : 0 ≤ (-z 0) * (q 0 - 1 + z 0 / 2) := by linarith only [hc]
    linarith [nonneg_of_mul_nonneg_right hfac (neg_pos.mpr hz)]
  have hor : (0 < x 0 ∧ y 0 < 0) ∨ (0 < y 0 ∧ x 0 < 0) := by grind
  rcases hor with ⟨hpx, hny⟩ | ⟨hpy, hnx⟩
  · exact False.elim (by linarith [hpos hpx hxb htestx, hneg hny hyb htesty])
  · exact False.elim (by linarith [hpos hpy hyb htesty, hneg hnx hxb htestx])

/-- The natural map in Theorem 4.3.2(a) of [facchinei2003finite] can be bijective
while global unique solvability fails. -/
theorem counterexample_4_3_2_natural_bijective :
    ∃ (K : Set E) (M : Matrix (Fin 2) (Fin 2) ℝ), K.Nonempty ∧ Polyhedral K ∧
      Function.Bijective (variationalInequalityNaturalMap K M.toEuclideanLin) ∧
      ¬ (∀ q, ∃! x, IsVariationalInequalitySolution (fun y => q + M.toEuclideanLin y) 0 0 K x) := by
  have hne : naturalTriangle.Nonempty := ⟨pair 0 1, by norm_num [mem_naturalTriangle_pair]⟩
  let A := triangleMatrix.toEuclideanLin
  refine ⟨naturalTriangle, triangleMatrix, hne, naturalTriangle_polyhedral, ?_, ?_⟩
  · refine AffineVI.naturalMap_bijective_of_range_unique A hne naturalTriangle_polyhedral.isClosed
      naturalTriangle_polyhedral.convex fun r => ?_
    let q := A r - r
    have hq : q 1 = 0 := by
      change (A r) 1 - r 1 = 0
      rw [show (A r) 1 = r 1 from triangleMatrix_apply₁ r, sub_self]
    have hcont : Continuous (fun y => q + A y) :=
      continuous_const.add A.toContinuousLinearMap.continuous
    obtain ⟨x, hx⟩ := (compact_nonempty_setOf_isVariationalInequalitySolution hne
      naturalTriangle_compact naturalTriangle_polyhedral.convex hcont.continuousOn).1
    exact ⟨x, hx, fun _ hy => triangleVI_unique_horizontal hq hy hx⟩
  · intro h
    let q := pair 0 (-2)
    have hl : IsVariationalInequalitySolution (fun y => q + triangleMatrix.toEuclideanLin y)
        0 0 naturalTriangle (pair (-1) 2) := by
      refine (triangleVI_iff q _).mpr ⟨by norm_num [mem_naturalTriangle_pair], fun y hy => ?_⟩
      change 0 ≤ (y 0 - (-1)) * (0 - (-1) / 2) + (y 1 - 2) * (-2 + 2)
      linarith [(naturalTriangle_bounds hy).1]
    have hr : IsVariationalInequalitySolution (fun y => q + triangleMatrix.toEuclideanLin y)
        0 0 naturalTriangle (pair 1 2) := by
      refine (triangleVI_iff q _).mpr ⟨by norm_num [mem_naturalTriangle_pair], fun y hy => ?_⟩
      change 0 ≤ (y 0 - 1) * (0 - 1 / 2) + (y 1 - 2) * (-2 + 2)
      linarith [(naturalTriangle_bounds hy).2.1]
    have he : (-1 : ℝ) = 1 := congrArg (fun x : E => x 0) ((h q).unique hl hr)
    norm_num at he

end FacchineiPang.Chapter04
