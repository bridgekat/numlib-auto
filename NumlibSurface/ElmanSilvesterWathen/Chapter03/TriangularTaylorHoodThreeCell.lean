/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.TriangularTaylorHoodMidpointMoments
import NumlibSurface.ElmanSilvesterWathen.Chapter03.TriangularTaylorHoodTransverseShape

/-!
# Local triangular Taylor–Hood stability on three cells

Two distinct interior sides of a triangle detect its two affine pressure
derivatives. The two physical midpoint moments also recover the affine
derivative on each neighboring triangle. The lower angle bound controls
the area and diameter ratios needed for a scale-independent estimate
on the three cells in Figure 3.17 of [elman2014finite].
-/

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 EuclideanSpace MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped ENNReal InnerProductSpace RealInnerProductSpace

noncomputable section

local notation "V" => FlowSpace 2

variable {Ω : Opens V} {T : Triangulation Ω}

local notation "A[" i "]" => stokesTriangleTwiceArea T i
local notation "d[" i "]" => poissonTriangleSize (poissonTriangleSimplex T i)
local notation "D[" w "," i "]" => stokesTriangleP1CellDerivative T w i

/-- The norm of the physical affine pressure derivative multiplied by the
cell diameter and the square root of twice its area. -/
def stokesTriangleP1ScaledDerivativeNorm (w : T.polySpace 2 1) (i : T.elems) : ℝ :=
  Real.sqrt A[i] * d[i] * ‖D[w, i]‖

private theorem norm_derivative_eq_sqrt (F : V →L[ℝ] ℝ) :
    ‖F‖ = Real.sqrt (∑ a : Fin 2, (F (EuclideanSpace.single a 1)) ^ 2) := by
  let g : V := WithLp.toLp 2 fun a => F (EuclideanSpace.single a 1)
  have hg : innerSL ℝ g = F := by
    ext z
    have hz : ∑ a : Fin 2, z a • EuclideanSpace.single a (1 : ℝ) = z := by
      ext a
      fin_cases a <;> simp [Fin.sum_univ_two, PiLp.smul_apply]
    simp only [innerSL_apply_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    change (∑ a : Fin 2, z a * F (EuclideanSpace.single a 1)) = F z
    calc
      _ = F (∑ a : Fin 2, z a • EuclideanSpace.single a (1 : ℝ)) := by
        simp only [map_sum, map_smul, smul_eq_mul]
      _ = _ := congrArg F hz
  rw [← hg, innerSL_apply_norm, PiLp.norm_eq_of_L2]
  simp only [g, Real.norm_eq_abs, sq_abs, hg]

/-- The scaled affine derivative is the physical cell gradient norm
times the cell diameter and $sqrt{2}$. The factor $sqrt{2}$ comes
from using twice the cell area. -/
theorem stokesTriangleP1ScaledDerivativeNorm_eq_gradNorm (w : T.polySpace 2 1) (i : T.elems) :
    stokesTriangleP1ScaledDerivativeNorm w i =
      Real.sqrt 2 * d[i] *
        gradNorm (restrictL ℝ (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
          1 2 volume (T.Kopens_le i) (w : SobolevEuclidean 2 1 2 Ω)) := by
  let v := restrictL ℝ (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    1 2 volume (T.Kopens_le i) (w : SobolevEuclidean 2 1 2 Ω)
  have hsq (a : Fin 2) : ‖weakDeriv v (MultiIndexLE.single a)‖ ^ 2 =
      volume.real (T.K i) * (D[w, i] (EuclideanSpace.single a 1)) ^ 2 := by
    have hd := (weakDeriv_restrictL (T.Kopens_le i) (w : SobolevEuclidean 2 1 2 Ω)
      (MultiIndexLE.single a)).trans (stokesTriangleP1CellDerivative_ae T w i a)
    rw [L2.norm_sq_eq_integral_sq]
    change (∫ x in T.K i, (weakDeriv v (MultiIndexLE.single a) x) ^ 2) = _
    calc
      _ = ∫ _ in T.K i, (D[w, i] (EuclideanSpace.single a 1)) ^ 2 :=
        integral_congr_ae (hd.mono fun _ hx => congrArg (· ^ 2) hx)
      _ = _ := by rw [integral_const, smul_eq_mul, measureReal_restrict_apply_univ]
  have hgrad : gradNorm v = Real.sqrt (volume.real (T.K i)) * ‖D[w, i]‖ := by
    rw [Elliptic.gradNorm_eq_sqrt]
    simp_rw [hsq, ← Finset.mul_sum, Real.sqrt_mul measureReal_nonneg,
      ← norm_derivative_eq_sqrt]
  change stokesTriangleP1ScaledDerivativeNorm w i = Real.sqrt 2 * d[i] * gradNorm v
  rw [stokesTriangleP1ScaledDerivativeNorm, hgrad, stokesTriangleTwiceArea_eq_measure,
    Real.sqrt_mul (by norm_num : 0 ≤ (2 : ℝ))]
  ring

namespace StokesTriangleInteriorEdge

variable (e : StokesTriangleInteriorEdge T) (w : T.polySpace 2 1)

/-- The squared length-scaled norm of the physical midpoint moment is the
sum of its squared values on the two length-scaled Cartesian unit directions. -/
theorem midpointPressureMoment_length_mul_norm_sq :
    (‖e.tangent‖ * ‖e.midpointPressureMoment w‖) ^ 2 =
      ∑ a : Fin 2, (e.midpointPressureMoment w (‖e.tangent‖ • EuclideanSpace.single a 1)) ^ 2 := by
  rw [mul_pow, norm_derivative_eq_sqrt, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    Finset.mul_sum]
  simp only [map_smul, smul_eq_mul, mul_pow]

private theorem sqrtArea_mul_tangent_le :
    Real.sqrt A[e.left] * |D[w, e.left] e.tangent| ≤
      6 * (‖e.tangent‖ * ‖e.midpointPressureMoment w‖) := by
  have h := (e.midpointPressureMoment w).le_opNorm e.tangent
  rw [e.midpointPressureMoment_tangent, Real.norm_eq_abs, abs_mul, abs_neg,
    abs_of_nonneg (by positivity : 0 ≤ Real.sqrt e.weight / 6)] at h
  have hroot : Real.sqrt A[e.left] ≤ Real.sqrt e.weight :=
    Real.sqrt_le_sqrt (le_add_of_nonneg_right (stokesTriangleTwiceArea_pos T _).le)
  calc
    _ ≤ Real.sqrt e.weight * |D[w, e.left] e.tangent| :=
      mul_le_mul_of_nonneg_right hroot (abs_nonneg _)
    _ ≤ _ := by linarith only [h]

private theorem rightDerivative_mul_area_le :
    A[e.right] * ‖D[w, e.right]‖ ≤
      6 * Real.sqrt e.weight * ‖e.midpointPressureMoment w‖ +
        A[e.left] * ‖D[w, e.left]‖ := by
  have hsum : A[e.right] • D[w, e.right] =
      -(6 * Real.sqrt e.weight) • e.midpointPressureMoment w - A[e.left] • D[w, e.left] := by
    ext z
    have hm := e.midpointPressureMoment_apply w z
    have hpos : 0 < 6 * Real.sqrt e.weight := mul_pos (by norm_num)
      (Real.sqrt_pos.2 e.weight_pos)
    have he := (eq_div_iff hpos.ne').mp hm
    simp only [smul_apply, sub_apply, smul_eq_mul]
    nlinarith only [he]
  have hn := norm_sub_le (-(6 * Real.sqrt e.weight) • e.midpointPressureMoment w)
    (A[e.left] • D[w, e.left])
  rw [← hsum] at hn
  simpa only [norm_smul, Real.norm_eq_abs, abs_neg,
    abs_of_pos (stokesTriangleTwiceArea_pos T e.right),
    abs_of_pos (stokesTriangleTwiceArea_pos T e.left),
    abs_of_nonneg (show 0 ≤ 6 * Real.sqrt e.weight by positivity)] using hn

private theorem rightScaledDerivative_le_of_shape {K : ℝ} (hK : 1 ≤ K)
    (hsize : d[e.right] ≤ K * ‖e.tangent‖) (harea : A[e.left] ≤ K * A[e.right]) :
    stokesTriangleP1ScaledDerivativeNorm w e.right ≤
      6 * K * (K + 1) * (‖e.tangent‖ * ‖e.midpointPressureMoment w‖) +
        K ^ 2 * stokesTriangleP1ScaledDerivativeNorm w e.left := by
  let l := Real.sqrt A[e.left]
  let r := Real.sqrt A[e.right]
  let L := d[e.left]
  let R := d[e.right]
  let M := ‖e.midpointPressureMoment w‖
  have hK₀ : 0 ≤ K := by linarith
  have hr : 0 < r := Real.sqrt_pos.2 (stokesTriangleTwiceArea_pos T _)
  have hR : 0 ≤ R := (poissonTriangleSimplex T e.right).diam_pos.le
  have hM : 0 ≤ M := norm_nonneg _
  have hℓ : ‖e.tangent‖ ≤ L := by
    change ‖e.left.val e.leftEnd - e.left.val e.leftStart‖ ≤ L
    rw [← dist_eq_norm]
    exact (poissonTriangleSimplex T e.left).dist_le_diam _ _
  have hRL : R ≤ K * L := hsize.trans (mul_le_mul_of_nonneg_left hℓ hK₀)
  have hl₂ : l ^ 2 = A[e.left] := Real.sq_sqrt (stokesTriangleTwiceArea_pos T _).le
  have hr₂ : r ^ 2 = A[e.right] := Real.sq_sqrt (stokesTriangleTwiceArea_pos T _).le
  have hlr : l ≤ K * r := by
    apply (Real.sqrt_le_left (mul_nonneg hK₀ hr.le)).2
    rw [mul_pow, hr₂]
    exact harea.trans (mul_le_mul_of_nonneg_right
      (by nlinarith [mul_nonneg (sub_nonneg.mpr hK) hK₀])
      (stokesTriangleTwiceArea_pos T _).le)
  have hw : Real.sqrt e.weight ≤ (K + 1) * r := by
    apply (Real.sqrt_le_left (by positivity : 0 ≤ (K + 1) * r)).2
    rw [mul_pow, hr₂]
    change A[e.left] + A[e.right] ≤ (K + 1) ^ 2 * A[e.right]
    have h : K + 1 ≤ (K + 1) ^ 2 := by nlinarith
    calc
      _ ≤ K * A[e.right] + A[e.right] := add_le_add harea (le_refl _)
      _ = (K + 1) * A[e.right] := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h (stokesTriangleTwiceArea_pos T _).le
  have hlr' : l / r ≤ K := (div_le_iff₀ hr).2 hlr
  have hw' : Real.sqrt e.weight / r ≤ K + 1 := (div_le_iff₀ hr).2 hw
  have hOne :
      6 * (Real.sqrt e.weight / r) * (R * M) ≤
        6 * K * (K + 1) * (‖e.tangent‖ * M) := by
    calc
      _ ≤ (6 * (K + 1)) * ((K * ‖e.tangent‖) * M) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hw' (by norm_num))
          (mul_le_mul_of_nonneg_right hsize hM) (mul_nonneg hR hM) (by positivity)
      _ = _ := by ring
  have hTwo :
      l / r * (R * (l * ‖D[w, e.left]‖)) ≤ K ^ 2 * (l * L * ‖D[w, e.left]‖) := by
    calc
      _ ≤ K * ((K * L) * (l * ‖D[w, e.left]‖)) :=
        mul_le_mul hlr' (mul_le_mul_of_nonneg_right hRL (by positivity)) (by positivity) hK₀
      _ = _ := by ring
  change r * R * ‖D[w, e.right]‖ ≤ _
  calc
    _ = R / r * (A[e.right] * ‖D[w, e.right]‖) := by
      rw [← hr₂]
      field_simp
    _ ≤ R / r * (6 * Real.sqrt e.weight * M + A[e.left] * ‖D[w, e.left]‖) :=
      mul_le_mul_of_nonneg_left (e.rightDerivative_mul_area_le w) (div_nonneg hR hr.le)
    _ = 6 * (Real.sqrt e.weight / r) * (R * M) + l / r * (R * (l * ‖D[w, e.left]‖)) := by
      rw [← hl₂]
      ring
    _ ≤ _ := add_le_add hOne hTwo

end StokesTriangleInteriorEdge

private theorem middleScaledDerivative_le_of_shape
    (e f : StokesTriangleInteriorEdge T) (w : T.polySpace 2 1)
    (hleft : e.left = f.left)
    (hsides : ({e.leftStart, e.leftEnd} : Finset (Fin 3)) ≠ {f.leftStart, f.leftEnd})
    {K : ℝ} (hK : 0 ≤ K)
    (hmid : d[e.left] * ‖(T.linearPart e.left).symm.toContinuousLinearMap‖ ≤ K) :
    stokesTriangleP1ScaledDerivativeNorm w e.left ≤
      12 * K * (‖e.tangent‖ * ‖e.midpointPressureMoment w‖ +
        ‖f.tangent‖ * ‖f.midpointPressureMoment w‖) := by
  let r := Real.sqrt A[e.left]
  let S := ‖(T.linearPart e.left).symm.toContinuousLinearMap‖
  let d₀ := d[e.left]
  let v := |D[w, e.left] e.tangent|
  let u := |D[w, e.left] f.tangent|
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hd : 0 ≤ d₀ := (poissonTriangleSimplex T e.left).diam_pos.le
  have ht : f.tangent = e.left.val f.leftEnd - e.left.val f.leftStart := by
    rw [StokesTriangleInteriorEdge.tangent, hleft]
  have hm : ‖D[w, e.left]‖ ≤ 2 * S * (v + u) := by
    dsimp only [v, u]
    rw [ht]
    exact stokesTriangleP1CellDerivative_norm_le_twoSides T w e.left e.left_ne f.left_ne hsides
  have he := e.sqrtArea_mul_tangent_le w
  have hf := f.sqrtArea_mul_tangent_le w
  rw [← hleft] at hf
  change r * d₀ * ‖D[w, e.left]‖ ≤ _
  calc
    _ ≤ r * d₀ * (2 * S * (v + u)) := mul_le_mul_of_nonneg_left hm (mul_nonneg hr hd)
    _ = 2 * (d₀ * S) * (r * v + r * u) := by ring
    _ ≤ (2 * K) * (6 * (‖e.tangent‖ * ‖e.midpointPressureMoment w‖) +
        6 * (‖f.tangent‖ * ‖f.midpointPressureMoment w‖)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hmid (by norm_num))
        (add_le_add he hf) (by positivity) (by positivity)
    _ = _ := by ring

/-- On a three-cell chain with a common positive minimum-angle bound,
the two normalized midpoint pressure moments control the diameter-scaled
$L^2$ sizes of the three affine pressure derivatives. The two interior
edges have the same left cell and distinct sides there. The operator
norms on the right are taken over Euclidean directions, and each is
multiplied by the length of its edge. -/
theorem stokesTriangleP1ScaledDerivativeNorm_le_chain
    (e f : StokesTriangleInteriorEdge T) (w : T.polySpace 2 1)
    (hleft : e.left = f.left)
    (hsides : ({e.leftStart, e.leftEnd} : Finset (Fin 3)) ≠ {f.leftStart, f.leftEnd})
    {θ : ℝ} (hθ : 0 < θ)
    (hmid : θ ≤ poissonTriangleMinAngle (poissonTriangleSimplex T e.left))
    (he : θ ≤ poissonTriangleMinAngle (poissonTriangleSimplex T e.right))
    (hf : θ ≤ poissonTriangleMinAngle (poissonTriangleSimplex T f.right)) :
    let K := 4 / Real.sin θ ^ 2
    stokesTriangleP1ScaledDerivativeNorm w e.left +
        stokesTriangleP1ScaledDerivativeNorm w e.right +
        stokesTriangleP1ScaledDerivativeNorm w f.right ≤
      (12 * K * (1 + 2 * K ^ 2) + 6 * K * (K + 1)) *
        (‖e.tangent‖ * ‖e.midpointPressureMoment w‖ +
          ‖f.tangent‖ * ‖f.midpointPressureMoment w‖) := by
  let s := Real.sin θ
  let K := 4 / s ^ 2
  have hs : 0 < s := Real.sin_pos_of_pos_of_lt_pi hθ
    ((hmid.trans (poissonTriangleMinAngle_le_pi_div_three _)).trans_lt
      (by linarith [Real.pi_pos]))
  have hs₁ : s ≤ 1 := Real.sin_le_one _
  have hK : 1 ≤ K := (le_div_iff₀ (sq_pos_of_pos hs)).2 (by nlinarith)
  have hK₀ : 0 ≤ K := by linarith
  have hchart : 3 / s ≤ K := by
    apply (div_le_div_iff₀ hs (sq_pos_of_pos hs)).2
    nlinarith [mul_nonneg hs.le (sub_nonneg.mpr hs₁)]
  have hsize (g : StokesTriangleInteriorEdge T)
      (hg : θ ≤ poissonTriangleMinAngle (poissonTriangleSimplex T g.right)) :
      d[g.right] ≤ K * ‖g.tangent‖ := by
    calc
      _ ≤ 2 * ‖g.tangent‖ / s := g.rightSize_le_tangent_of_minAngle hθ hg
      _ = (2 / s) * ‖g.tangent‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        ((div_le_div_of_nonneg_right (by norm_num : (2 : ℝ) ≤ 3) hs.le).trans hchart)
        (norm_nonneg _)
  let mid := stokesTriangleP1ScaledDerivativeNorm w e.left
  let le := stokesTriangleP1ScaledDerivativeNorm w e.right
  let ri := stokesTriangleP1ScaledDerivativeNorm w f.right
  let E := ‖e.tangent‖ * ‖e.midpointPressureMoment w‖
  let F := ‖f.tangent‖ * ‖f.midpointPressureMoment w‖
  have hm : mid ≤ 12 * K * (E + F) :=
    middleScaledDerivative_le_of_shape e f w hleft hsides hK₀
      ((stokesTriangle_size_mul_inverseNorm_le_of_minAngle e.left hθ hmid).trans hchart)
  have h₁ : le ≤ 6 * K * (K + 1) * E + K ^ 2 * mid :=
    e.rightScaledDerivative_le_of_shape w hK (hsize e he)
      (e.left_twiceArea_le_right_of_minAngle hθ hmid he)
  have hmf : θ ≤ poissonTriangleMinAngle (poissonTriangleSimplex T f.left) := hleft ▸ hmid
  have h₂ := f.rightScaledDerivative_le_of_shape w hK (hsize f hf)
    (f.left_twiceArea_le_right_of_minAngle hθ hmf hf)
  rw [← hleft] at h₂
  change mid + le + ri ≤ (12 * K * (1 + 2 * K ^ 2) + 6 * K * (K + 1)) * (E + F)
  calc
    _ ≤ mid + (6 * K * (K + 1) * E + K ^ 2 * mid) +
        (6 * K * (K + 1) * F + K ^ 2 * mid) :=
      add_le_add (add_le_add (le_refl _) h₁) h₂
    _ = (1 + 2 * K ^ 2) * mid + 6 * K * (K + 1) * (E + F) := by ring
    _ ≤ (1 + 2 * K ^ 2) * (12 * K * (E + F)) + 6 * K * (K + 1) * (E + F) :=
      add_le_add (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 1 + 2 * K ^ 2)) (le_refl _)
    _ = _ := by ring

end

end ElmanSilvesterWathen.Chapter03
