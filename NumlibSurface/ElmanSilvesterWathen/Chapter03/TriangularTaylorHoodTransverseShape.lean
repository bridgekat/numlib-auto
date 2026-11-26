/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter01.Section05
import NumlibSurface.ElmanSilvesterWathen.Chapter03.TriangularTaylorHoodCoarseTransfer

/-!
# Shape bounds for the transverse Taylor–Hood midpoint test

A common positive lower bound on the minimum angles of the two triangles at
an interior edge bounds the energy of the normalized transverse test and
bounds its positive flux below by a multiple of the physical edge length.
Writing $A_L$ and $A_R$ for twice the areas of the two cells, the normalized
transverse flux is $(2/3)A_L/\sqrt{A_L+A_R}$.
-/

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 EuclideanSpace TopologicalSpace

noncomputable section

local notation "V" => FlowSpace 2

variable {Ω : Opens V} {T : Triangulation Ω} {θ : ℝ}

private abbrev cellSize (i : T.elems) : ℝ :=
  poissonTriangleSize (poissonTriangleSimplex T i)

private theorem sin_pos_of_minAngle_le (i : T.elems) (hθ : 0 < θ)
    (hangle : θ ≤ poissonTriangleMinAngle (poissonTriangleSimplex T i)) :
    0 < Real.sin θ :=
  Real.sin_pos_of_pos_of_lt_pi hθ
    ((hangle.trans (poissonTriangleMinAngle_le_pi_div_three _)).trans_lt
      (by linarith [Real.pi_pos]))

private theorem twiceArea_eq (i : T.elems) :
    stokesTriangleTwiceArea T i = 2 * poissonTriangleArea (poissonTriangleSimplex T i) :=
  triangleJacobian_area _ _ _ (T.li i)

private theorem twiceArea_lower (i : T.elems) (hθ : 0 < θ)
    (hangle : θ ≤ poissonTriangleMinAngle (poissonTriangleSimplex T i)) :
    cellSize i ^ 2 * Real.sin θ / 2 ≤ stokesTriangleTwiceArea T i := by
  let K := poissonTriangleSimplex T i
  have hsin : Real.sin θ ≤ Real.sin (poissonTriangleMinAngle K) :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
      ((poissonTriangleMinAngle_le_pi_div_three K).trans (by linarith [Real.pi_pos])) hangle
  have h := (mul_le_mul_of_nonneg_left hsin
    (show 0 ≤ cellSize i ^ 2 / 4 by positivity)).trans (proposition_1_14 K).1
  rw [twiceArea_eq]
  calc
    _ = 2 * (cellSize i ^ 2 / 4 * Real.sin θ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h two_pos.le

private theorem twiceArea_le_edgeLength_mul_size (i : T.elems) {a b : Fin 3}
    (hab : a ≠ b) :
    stokesTriangleTwiceArea T i ≤ dist (i.val b) (i.val a) * cellSize i := by
  let K := poissonTriangleSimplex T i
  have h : stokesTriangleTwiceArea T i ≤
      dist (i.val (a + 1)) (i.val a) * dist (i.val (a + 2)) (i.val a) := by
    rw [twiceArea_eq, poissonTriangle_area_sine]
    exact (mul_le_mul_of_nonneg_right (Real.sin_le_one _)
      (mul_nonneg dist_nonneg dist_nonneg)).trans_eq (one_mul _)
  have he : ∀ a b : Fin 3, a ≠ b → b = a + 1 ∨ b = a + 2 := by decide
  rcases he a b hab with rfl | rfl
  · exact h.trans (mul_le_mul_of_nonneg_left (K.dist_le_diam (a + 2) a) dist_nonneg)
  · rw [mul_comm] at h
    exact h.trans (mul_le_mul_of_nonneg_left (K.dist_le_diam (a + 1) a) dist_nonneg)

private theorem cellSize_le_of_minAngle (i : T.elems) {a b : Fin 3} (hab : a ≠ b)
    (hθ : 0 < θ) (hangle : θ ≤ poissonTriangleMinAngle (poissonTriangleSimplex T i)) :
    cellSize i ≤ 2 * dist (i.val b) (i.val a) / Real.sin θ := by
  have hmul : (cellSize i * Real.sin θ / 2) * cellSize i ≤
      dist (i.val b) (i.val a) * cellSize i := calc
    _ = cellSize i ^ 2 * Real.sin θ / 2 := by ring
    _ ≤ _ := (twiceArea_lower i hθ hangle).trans (twiceArea_le_edgeLength_mul_size i hab)
  have h := le_of_mul_le_mul_right hmul (poissonTriangleSimplex T i).diam_pos
  exact (le_div_iff₀ (sin_pos_of_minAngle_le i hθ hangle)).2 (by linarith only [h])

/-- The cell diameter times the inverse affine chart norm is at most
three divided by the sine of a common positive lower angle bound. -/
theorem stokesTriangle_size_mul_inverseNorm_le_of_minAngle (i : T.elems) (hθ : 0 < θ)
    (hangle : θ ≤ poissonTriangleMinAngle (poissonTriangleSimplex T i)) :
    poissonTriangleSize (poissonTriangleSimplex T i) *
      ‖(T.linearPart i).symm.toContinuousLinearMap‖ ≤ 3 / Real.sin θ := by
  let K := poissonTriangleSimplex T i
  let d := cellSize i
  let A := stokesTriangleTwiceArea T i
  let N := ‖(T.linearPart i).symm.toContinuousLinearMap‖
  have hd : 0 < d := K.diam_pos
  have hA : 0 < A := stokesTriangleTwiceArea_pos T i
  have hN : N ≤ (3 * d) / (2 * A) := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ (3 * d) / (2 * A))).mp
    have h := (poissonTriangle_affine_norm_bounds K).2
    change N ^ 2 ≤ 2 * d ^ 2 / (2 * poissonTriangleArea K) ^ 2 at h
    rw [← twiceArea_eq] at h
    refine h.trans ?_
    rw [div_pow]
    exact (div_le_div_iff₀ (sq_pos_of_pos hA) (sq_pos_of_pos (by positivity))).2
      (by nlinarith only [mul_nonneg (sq_nonneg d) (sq_nonneg A)])
  have harea : d ^ 2 * Real.sin θ / 2 ≤ A := twiceArea_lower i hθ hangle
  change d * N ≤ _
  calc
    _ ≤ d * ((3 * d) / (2 * A)) := mul_le_mul_of_nonneg_left hN hd.le
    _ ≤ _ := by
      rw [← mul_div_assoc]
      exact (div_le_div_iff₀ (by positivity : 0 < 2 * A)
        (sin_pos_of_minAngle_le i hθ hangle)).2 (by linarith only [harea])

/-- A common minimum-angle bound controls the product of the triangle diameter
and the norm of its inverse affine chart. -/
theorem stokesTriangle_size_mul_inverseNorm_le (i : T.elems) (hθ : 0 < θ)
    (hangle : θ ≤ poissonTriangleMinAngle (poissonTriangleSimplex T i)) :
    poissonTriangleSize (poissonTriangleSimplex T i) *
      ‖(T.linearPart i).symm.toContinuousLinearMap‖ ≤ 3 / Real.sin θ :=
  stokesTriangle_size_mul_inverseNorm_le_of_minAngle i hθ hangle

namespace StokesTriangleInteriorEdge

variable (e : StokesTriangleInteriorEdge T)

private theorem tangent_norm_eq_left :
    ‖e.tangent‖ = dist (e.left.val e.leftEnd) (e.left.val e.leftStart) :=
  (dist_eq_norm _ _).symm

private theorem tangent_norm_eq_right :
    ‖e.tangent‖ = dist (e.right.val e.rightEnd) (e.right.val e.rightStart) := by
  rw [e.end_eq, e.start_eq, e.tangent_norm_eq_left]

/-- The diameter of the right cell is bounded by its shared edge length
times two divided by the sine of its lower angle bound. -/
theorem rightSize_le_tangent_of_minAngle (hθ : 0 < θ)
    (hright : θ ≤ poissonTriangleMinAngle (poissonTriangleSimplex T e.right)) :
    poissonTriangleSize (poissonTriangleSimplex T e.right) ≤ 2 * ‖e.tangent‖ / Real.sin θ := by
  rw [e.tangent_norm_eq_right]
  exact cellSize_le_of_minAngle e.right e.right_ne hθ hright

/-- The left area is at most $4/\sin^2\theta$ times the right area when
both cells have minimum angle at least $\theta>0$. -/
theorem left_twiceArea_le_right_of_minAngle (hθ : 0 < θ)
    (hleft : θ ≤ poissonTriangleMinAngle (poissonTriangleSimplex T e.left))
    (hright : θ ≤ poissonTriangleMinAngle (poissonTriangleSimplex T e.right)) :
    stokesTriangleTwiceArea T e.left ≤
      (4 / Real.sin θ ^ 2) * stokesTriangleTwiceArea T e.right := by
  let s := Real.sin θ
  let ℓ := ‖e.tangent‖
  have hs : 0 < s := sin_pos_of_minAngle_le e.left hθ hleft
  have h₁ : stokesTriangleTwiceArea T e.left ≤ ℓ * cellSize e.left := by
    rw [show ℓ = _ from e.tangent_norm_eq_left]
    exact twiceArea_le_edgeLength_mul_size e.left e.left_ne
  have h₂ : cellSize e.left ≤ 2 * ℓ / s := by
    rw [show ℓ = _ from e.tangent_norm_eq_left]
    exact cellSize_le_of_minAngle e.left e.left_ne hθ hleft
  have h₃ : ℓ ≤ cellSize e.right := by
    rw [show ℓ = _ from e.tangent_norm_eq_right]
    exact (poissonTriangleSimplex T e.right).dist_le_diam _ _
  have h₄ : ℓ ^ 2 * s / 2 ≤ stokesTriangleTwiceArea T e.right :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) h₃ 2) hs.le) (by norm_num)).trans
      (twiceArea_lower e.right hθ hright)
  calc
    _ ≤ ℓ * (2 * ℓ / s) := h₁.trans (mul_le_mul_of_nonneg_left h₂ (norm_nonneg _))
    _ = (4 / s ^ 2) * (ℓ ^ 2 * s / 2) := by
      field_simp [hs.ne']
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h₄ (by positivity)

private theorem transverseDirection_norm_le :
    ‖e.transverseDirection‖ ≤ cellSize e.left := by
  rw [transverseDirection, ← dist_eq_norm]
  exact (poissonTriangleSimplex T e.left).dist_le_diam _ _

private theorem transverseDirection_mul_inverseNorm_le (i : T.elems) (hθ : 0 < θ)
    (hleft : θ ≤ poissonTriangleMinAngle (poissonTriangleSimplex T e.left))
    (hangle : θ ≤ poissonTriangleMinAngle (poissonTriangleSimplex T i))
    (hedge : ‖e.tangent‖ ≤ cellSize i) :
    ‖e.transverseDirection‖ * ‖(T.linearPart i).symm.toContinuousLinearMap‖ ≤
      6 / Real.sin θ ^ 2 := by
  let s := Real.sin θ
  have hs : 0 < s := sin_pos_of_minAngle_le e.left hθ hleft
  have hsize : cellSize e.left ≤ 2 * ‖e.tangent‖ / s := by
    rw [e.tangent_norm_eq_left]
    exact cellSize_le_of_minAngle e.left e.left_ne hθ hleft
  have hdir : ‖e.transverseDirection‖ ≤ (2 / s) * cellSize i := calc
    _ ≤ _ := e.transverseDirection_norm_le.trans hsize
    _ = (2 / s) * ‖e.tangent‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hedge (by positivity)
  calc
    _ ≤ ((2 / s) * cellSize i) * ‖(T.linearPart i).symm.toContinuousLinearMap‖ :=
      mul_le_mul_of_nonneg_right hdir (norm_nonneg _)
    _ ≤ (2 / s) * (3 / s) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (stokesTriangle_size_mul_inverseNorm_le_of_minAngle i hθ hangle) (by positivity)
    _ = _ := by ring

/-- Every area-normalized midpoint velocity whose direction has length
at most the shared edge length has energy at most $512(3/\sin\theta)^2$
when both incident minimum angles are at least $\theta>0$. -/
theorem normalizedMidpointVelocity_energy_le_of_minAngle
    (hfront : T.FrontierSubsetEdges) (direction : V) (hd : ‖direction‖ ≤ ‖e.tangent‖)
    (hθ : 0 < θ)
    (hleft : θ ≤ poissonTriangleMinAngle (poissonTriangleSimplex T e.left))
    (hright : θ ≤ poissonTriangleMinAngle (poissonTriangleSimplex T e.right)) :
    stokesVelocityForm Ω (e.normalizedMidpointVelocity hfront direction).val
      (e.normalizedMidpointVelocity hfront direction).val ≤
        512 * (3 / Real.sin θ) ^ 2 := by
  have hs := sin_pos_of_minAngle_le e.left hθ hleft
  have hshape (i : T.elems) (hi : θ ≤ poissonTriangleMinAngle (poissonTriangleSimplex T i))
      (hsize : ‖e.tangent‖ ≤ cellSize i) :
      ‖direction‖ * ‖(T.linearPart i).symm.toContinuousLinearMap‖ ≤ 3 / Real.sin θ :=
    (mul_le_mul_of_nonneg_right (hd.trans hsize) (norm_nonneg _)).trans
      (stokesTriangle_size_mul_inverseNorm_le_of_minAngle i hθ hi)
  refine e.normalizedMidpointVelocity_energy_le hfront direction (by positivity)
    (hshape e.left hleft ?_) (hshape e.right hright ?_)
  · rw [e.tangent_norm_eq_left]
    exact (poissonTriangleSimplex T e.left).dist_le_diam _ _
  · rw [e.tangent_norm_eq_right]
    exact (poissonTriangleSimplex T e.right).dist_le_diam _ _

/-- The normalized transverse midpoint test on an actual interior edge has
viscous energy at most $512(6/sin^2\theta)^2$ when $\theta>0$ bounds both
incident triangles' minimum angles below.
-/
theorem transverseTest_energy_le_of_minAngle (hfront : T.FrontierSubsetEdges) (hθ : 0 < θ)
    (hleft : θ ≤ poissonTriangleMinAngle (poissonTriangleSimplex T e.left))
    (hright : θ ≤ poissonTriangleMinAngle (poissonTriangleSimplex T e.right)) :
    stokesVelocityForm Ω (e.transverseTest hfront).val (e.transverseTest hfront).val ≤
      512 * (6 / Real.sin θ ^ 2) ^ 2 := by
  refine e.normalizedMidpointVelocity_energy_le hfront e.transverseDirection
    (by positivity) (e.transverseDirection_mul_inverseNorm_le e.left hθ hleft hleft ?_)
    (e.transverseDirection_mul_inverseNorm_le e.right hθ hleft hright ?_)
  · rw [e.tangent_norm_eq_left]
    exact (poissonTriangleSimplex T e.left).dist_le_diam _ _
  · rw [e.tangent_norm_eq_right]
    exact (poissonTriangleSimplex T e.right).dist_le_diam _ _

/-- For an actual interior edge with a common positive minimum-angle bound
$\theta$ on both cells, its transverse flux dominates its physical length
times $sin\theta\sqrt{sin\theta}/6$.
-/
theorem transverseFlux_ge_of_minAngle (hθ : 0 < θ)
    (hleft : θ ≤ poissonTriangleMinAngle (poissonTriangleSimplex T e.left))
    (hright : θ ≤ poissonTriangleMinAngle (poissonTriangleSimplex T e.right)) :
    (Real.sin θ * Real.sqrt (Real.sin θ) / 6) * ‖e.tangent‖ ≤ e.transverseFlux := by
  let s := Real.sin θ
  let ℓ := ‖e.tangent‖
  have hs : 0 < s := sin_pos_of_minAngle_le e.left hθ hleft
  have hℓ : 0 ≤ ℓ := norm_nonneg _
  have harea (i : T.elems) {a b : Fin 3} (hab : a ≠ b)
      (hlen : ℓ = dist (i.val b) (i.val a))
      (hangle : θ ≤ poissonTriangleMinAngle (poissonTriangleSimplex T i)) :
      stokesTriangleTwiceArea T i ≤ ℓ * (2 * ℓ / s) := by
    rw [hlen]
    exact (twiceArea_le_edgeLength_mul_size i hab).trans
      (mul_le_mul_of_nonneg_left (cellSize_le_of_minAngle i hab hθ hangle) dist_nonneg)
  have hl := harea e.left e.left_ne e.tangent_norm_eq_left hleft
  have hr := harea e.right e.right_ne e.tangent_norm_eq_right hright
  have hw : s * e.weight ≤ 4 * ℓ ^ 2 := calc
    _ ≤ s * (2 * (ℓ * (2 * ℓ / s))) := by
      apply mul_le_mul_of_nonneg_left _ hs.le
      rw [weight]
      linarith only [hl, hr]
    _ = _ := by
      field_simp
      ring
  have hroot : Real.sqrt s * Real.sqrt e.weight ≤ 2 * ℓ := by
    rw [← Real.sqrt_mul hs.le]
    exact (Real.sqrt_le_left (by positivity : 0 ≤ 2 * ℓ)).2 (by linarith only [hw])
  have hlen : ℓ ≤ cellSize e.left := by
    change ‖e.tangent‖ ≤ _
    rw [e.tangent_norm_eq_left]
    exact (poissonTriangleSimplex T e.left).dist_le_diam _ _
  have hlow : ℓ ^ 2 * s / 2 ≤ stokesTriangleTwiceArea T e.left :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hℓ hlen 2) hs.le) (by norm_num)).trans (twiceArea_lower e.left hθ hleft)
  rw [transverseFlux, ← div_eq_inv_mul]
  apply (le_div_iff₀ (Real.sqrt_pos.2 e.weight_pos)).2
  change (s * Real.sqrt s / 6) * ℓ * Real.sqrt e.weight ≤
    2 * stokesTriangleTwiceArea T e.left / 3
  calc
    _ = (s * ℓ / 6) * (Real.sqrt s * Real.sqrt e.weight) := by ring
    _ ≤ (s * ℓ / 6) * (2 * ℓ) := mul_le_mul_of_nonneg_left hroot (by positivity)
    _ ≤ _ := by linarith only [hlow]

end StokesTriangleInteriorEdge

end

end ElmanSilvesterWathen.Chapter03
