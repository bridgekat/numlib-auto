/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.TriangularTaylorHoodEnergy

/-!
# Directed pressure moments of triangular Taylor–Hood midpoint tests

For a conforming affine pressure, the pressure-divergence pairing of a
quadratic midpoint hat times a constant vector is the negative
area-weighted sum of the two incident pressure derivatives in that
direction. This is the physical directed form of the midpoint rows in
§3.3.3 of [elman2014finite].

## Deviations from the source

In the attachment argument of §3.3.3 the kernel equation is $B^T p=0$.
The negative of the positive-divergence pairing below gives the source
row in $B^T$.
-/

namespace ElmanSilvesterWathen.Chapter03

open Approximation.SimplexLagrange Chapter01 EuclideanSpace Filter
open MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped ENNReal InnerProductSpace Matrix RealInnerProductSpace

noncomputable section

local notation "V" => FlowSpace 2
local notation "H[" Ω "]" => SobolevEuclidean 2 1 2 Ω

variable {Ω : Opens V} (T : Triangulation Ω)

private def referencePressureDerivative (c : Fin 3 → ℝ) : V →L[ℝ] ℝ :=
  (c 1 - c 0) • EuclideanSpace.proj 0 + (c 2 - c 0) • EuclideanSpace.proj 1

/-- The derivative of a continuous piecewise affine pressure on one
physical triangle, viewed as a linear functional of a direction. -/
def stokesTriangleP1CellDerivative (w : T.polySpace 2 1) (i : T.elems) : V →L[ℝ] ℝ :=
  (referencePressureDerivative (fun a => T.polySpaceRep 2 w (i.val a))).comp
    (T.linearPart i).symm.toContinuousLinearMap

/-- The affine pressure piece is its value at vertex zero plus its
physical directional derivative applied to the displacement from that vertex. -/
theorem stokesTriangleP1Pressure_cell_affine (w : T.polySpace 2 1) (i : T.elems) {x : V}
    (hx : x ∈ T.closedK i) :
    T.polySpaceRep 2 w x =
      T.polySpaceRep 2 w (i.val 0) + stokesTriangleP1CellDerivative T w i (x - i.val 0) := by
  rw [stokesTriangleP1Pressure_cell T w i hx]
  simp [stokesTriangleP1CellDerivative, referencePressureDerivative,
    stokesTriangleLocalBarycentric, baryCoord, Fin.sum_univ_three]
  ring

/-- The pressure derivative along an oriented side equals the difference of
the two physical endpoint pressures. -/
theorem stokesTriangleP1CellDerivative_edge (w : T.polySpace 2 1) (i : T.elems) (a b : Fin 3) :
    stokesTriangleP1CellDerivative T w i (i.val b - i.val a) =
      T.polySpaceRep 2 w (i.val b) - T.polySpaceRep 2 w (i.val a) := by
  have ha := stokesTriangleP1Pressure_cell_affine T w i (T.vertex_mem_closedK i a)
  have hb := stokesTriangleP1Pressure_cell_affine T w i (T.vertex_mem_closedK i b)
  rw [show i.val b - i.val a = (i.val b - i.val 0) - (i.val a - i.val 0) by abel, map_sub]
  linarith only [ha, hb]

private abbrev SameTriangleSide (a b c d : Fin 3) : Prop :=
  (a = c ∧ b = d) ∨ (a = d ∧ b = c)

private theorem vertexDifferences_le_twoSides (p : Fin 3 → ℝ)
    {a b c d : Fin 3} (hab : a ≠ b) (hcd : c ≠ d)
    (hside : ({a, b} : Finset (Fin 3)) ≠ {c, d}) (j : Fin 3) :
    |p j - p 0| ≤ |p b - p a| + |p d - p c| := by
  have hcases : ∀ a b c d j : Fin 3, a ≠ b → c ≠ d →
      ({a, b} : Finset (Fin 3)) ≠ {c, d} →
      j = 0 ∨ SameTriangleSide 0 j a b ∨ SameTriangleSide 0 j c d ∨
        ∃ k, (SameTriangleSide 0 k a b ∧ SameTriangleSide k j c d) ∨
          (SameTriangleSide 0 k c d ∧ SameTriangleSide k j a b) := by decide
  have hsame {a b c d : Fin 3} (h : SameTriangleSide a b c d) :
      |p b - p a| = |p d - p c| := by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact abs_sub_comm _ _
  rcases hcases a b c d j hab hcd hside with rfl | h | h | ⟨k, ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩⟩
  · rw [sub_self, abs_zero]
    positivity
  · rw [hsame h]
    exact le_add_of_nonneg_right (abs_nonneg _)
  · rw [hsame h]
    exact le_add_of_nonneg_left (abs_nonneg _)
  · simpa only [hsame h₀, hsame h₁, add_comm] using abs_sub_le (p j) (p k) (p 0)
  · simpa only [hsame h₀, hsame h₁] using abs_sub_le (p j) (p k) (p 0)

/-- Two distinct sides of a triangle control the operator norm of its affine
pressure derivative, with a factor given by the inverse physical chart. -/
theorem stokesTriangleP1CellDerivative_norm_le_twoSides (w : T.polySpace 2 1) (i : T.elems)
    {a b c d : Fin 3} (hab : a ≠ b) (hcd : c ≠ d)
    (hside : ({a, b} : Finset (Fin 3)) ≠ {c, d}) :
    ‖stokesTriangleP1CellDerivative T w i‖ ≤
      2 * ‖(T.linearPart i).symm.toContinuousLinearMap‖ *
        (|stokesTriangleP1CellDerivative T w i (i.val b - i.val a)| +
          |stokesTriangleP1CellDerivative T w i (i.val d - i.val c)|) := by
  let p (j : Fin 3) := T.polySpaceRep 2 w (i.val j)
  let L := (T.linearPart i).symm.toContinuousLinearMap
  let B := |p b - p a| + |p d - p c|
  have hp (j : Fin 2) :
      ‖(p j.succ - p 0) • (EuclideanSpace.proj j : V →L[ℝ] ℝ)‖ ≤ B := by
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _) (EuclideanSpace.norm_proj_le j)).trans
      (vertexDifferences_le_twoSides p hab hcd hside j.succ)
  have hRef : ‖referencePressureDerivative p‖ ≤ B + B :=
    (norm_add_le _ _).trans (add_le_add (hp 0) (hp 1))
  simp only [stokesTriangleP1CellDerivative_edge]
  change ‖(referencePressureDerivative p).comp L‖ ≤ 2 * ‖L‖ * B
  calc
    _ ≤ ‖referencePressureDerivative p‖ * ‖L‖ := (referencePressureDerivative p).opNorm_comp_le L
    _ ≤ (B + B) * ‖L‖ := mul_le_mul_of_nonneg_right hRef (norm_nonneg _)
    _ = _ := by ring

/-- Almost everywhere on the cell, each global weak partial derivative
equals the corresponding component of the physical affine derivative. -/
theorem stokesTriangleP1CellDerivative_ae (w : T.polySpace 2 1) (i : T.elems) (a : Fin 2) :
    (weakDeriv (w : H[Ω]) (MultiIndexLE.single a) : V → ℝ)
      =ᵐ[volume.restrict (T.K i)]
        fun _ => stokesTriangleP1CellDerivative T w i (EuclideanSpace.single a 1) := by
  let g (x : V) := T.polySpaceRep 2 w (i.val 0) +
    stokesTriangleP1CellDerivative T w i (x - i.val 0)
  have hg : ContDiff ℝ 1 g := by
    dsimp only [g]
    fun_prop
  have hw : SobolevMultiIndex.fn (w : H[Ω]) =ᵐ[volume.restrict (T.K i)] g := by
    refine ((T.fn_ae_eq_polySpaceRep 2 w).filter_mono
      (ae_mono (Measure.restrict_mono (T.K_subset i) le_rfl))).trans ?_
    filter_upwards [ae_restrict_mem (T.isOpen_K i).measurableSet] with x hx
    exact stokesTriangleP1Pressure_cell_affine T w i (T.K_subset_closedK i hx)
  refine ((StokesElementPartition.ofTriangulation T).weakDeriv_eq_fderiv
    i (w : H[Ω]) hg.contDiffOn hw a).trans ?_
  filter_upwards with x
  have hd : HasFDerivAt g (stokesTriangleP1CellDerivative T w i) x := by
    simpa only [g, Function.comp_def, id_eq, ContinuousLinearMap.comp_id] using
      (((stokesTriangleP1CellDerivative T w i).hasFDerivAt.comp x
        ((hasFDerivAt_id x).sub_const (i.val 0))).const_add
          (T.polySpaceRep 2 w (i.val 0)))
  rw [hd.fderiv]

private theorem weakPressure_integrationByParts (u v : H[Ω])
    (hv : v ∈ SobolevEuclideanZero 2 1 2 Ω) (a : Fin 2) :
    ⟪weakDeriv u 0, weakDeriv v (MultiIndexLE.single a)⟫_ℝ =
      -⟪weakDeriv u (MultiIndexLE.single a), weakDeriv v 0⟫_ℝ := by
  let I := ContinuousLinearMap.id ℝ (StokesPressure Ω)
  let B : H[Ω] →L[ℝ] ℝ := Elliptic.pairing Ω I 0 (MultiIndexLE.single a) u +
    Elliptic.pairing Ω I (MultiIndexLE.single a) 0 u
  have hB (z : H[Ω]) : B z =
      ⟪weakDeriv u 0, weakDeriv z (MultiIndexLE.single a)⟫_ℝ +
      ⟪weakDeriv u (MultiIndexLE.single a), weakDeriv z 0⟫_ℝ := rfl
  obtain ⟨z, φ, hφ, hz⟩ := SobolevMultiIndexZero.exists_seq_testFunction_tendsto hv
  have hzero (n : ℕ) : B (z n) = 0 := by
    rw [hB, L2.inner_eq_integral_mul, L2.inner_eq_integral_mul]
    have hweak := ((hasWeakIteratedLineDerivOn u (MultiIndexLE.single a)).of_perm
      (multiIndexTuple_single_perm ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis : Fin 2 → V) a)
      ).integral_smul_eq (φ n)
    simp only [iteratedFDeriv_one_apply, Matrix.cons_val_zero,
      EuclideanSpace.basisFun_toBasis_apply, pow_one, smul_eq_mul, neg_one_mul] at hweak
    have hfirst : (∫ x in (Ω : Set V), weakDeriv u 0 x *
        weakDeriv (z n) (MultiIndexLE.single a) x) =
        ∫ x in (Ω : Set V), fderiv ℝ (φ n) x (EuclideanSpace.single a 1) * fn u x := by
      apply integral_congr_ae
      filter_upwards [SobolevMultiIndexZero.weakDeriv_single_ae_eq_testFunction (hφ n) a]
        with x hx
      rw [hx, EuclideanSpace.basisFun_toBasis_apply, weakDeriv_zero, mul_comm]
    have hsecond : (∫ x in (Ω : Set V), weakDeriv u (MultiIndexLE.single a) x *
        weakDeriv (z n) 0 x) =
        ∫ x in (Ω : Set V), φ n x * weakDeriv u (MultiIndexLE.single a) x := by
      apply integral_congr_ae
      filter_upwards [hφ n] with x hx
      rw [weakDeriv_zero, hx, mul_comm]
    rw [hfirst, hsecond, hweak, neg_add_cancel]
  have hlim : B v = 0 := by
    apply tendsto_nhds_unique ((B.continuous.tendsto v).comp hz)
    rw [show B ∘ z = fun _ => (0 : ℝ) by funext n; exact hzero n]
    exact tendsto_const_nhds
  exact eq_neg_of_add_eq_zero_left ((hB v).symm.trans hlim)

private theorem stokesTriangleMidpoint_integral (i : T.elems) {a b : Fin 3} (hab : a ≠ b) :
    (∫ x in T.K i, stokesTriangleMidpointShape T i a b x) = stokesTriangleTwiceArea T i / 6 := by
  rw [show (∫ x in T.K i, stokesTriangleMidpointShape T i a b x) =
    4 * triangleP1Mass (i.val 0) (i.val 1) (i.val 2) (T.li i) a b by
      simp only [stokesTriangleMidpointShape, stokesTriangleLocalBarycentric_eq, integral_const_mul]
      rfl, triangleP1Mass_apply, ite_eq_right hab, mul_one, stokesTriangleTwiceArea]
  ring

namespace StokesTriangleInteriorEdge

variable {T} (e : StokesTriangleInteriorEdge T)

/-- The signed directional pressure moment of the area-normalized midpoint
hat. Each incident affine derivative is weighted by one third of the cell
area, and the sum is divided by the square root of the two-cell weight. -/
def midpointPressureMoment (w : T.polySpace 2 1) : V →L[ℝ] ℝ :=
  (-(6 * Real.sqrt e.weight)⁻¹ : ℝ) •
    (stokesTriangleTwiceArea T e.left • stokesTriangleP1CellDerivative T w e.left +
      stokesTriangleTwiceArea T e.right • stokesTriangleP1CellDerivative T w e.right)

/-- The action of the moment on a direction is the sum of the two
directional derivatives with their signed physical area factors. -/
theorem midpointPressureMoment_apply (w : T.polySpace 2 1) (d : V) :
    e.midpointPressureMoment w d =
      -(stokesTriangleTwiceArea T e.left * stokesTriangleP1CellDerivative T w e.left d +
        stokesTriangleTwiceArea T e.right * stokesTriangleP1CellDerivative T w e.right d) /
        (6 * Real.sqrt e.weight) := by
  simp only [midpointPressureMoment, smul_apply, add_apply, smul_eq_mul, div_eq_mul_inv]
  ring

/-- On the common edge both affine derivatives have the same tangential
component, since the continuous pressure has common endpoint values. -/
theorem pressureDerivative_tangent_eq (w : T.polySpace 2 1) :
    stokesTriangleP1CellDerivative T w e.left e.tangent =
      stokesTriangleP1CellDerivative T w e.right e.tangent := by
  have ht : e.tangent = e.right.val e.rightEnd - e.right.val e.rightStart := by
    rw [e.start_eq, e.end_eq, tangent]
  calc
    _ = T.polySpaceRep 2 w (e.left.val e.leftEnd) -
        T.polySpaceRep 2 w (e.left.val e.leftStart) :=
      stokesTriangleP1CellDerivative_edge T w e.left _ _
    _ = _ := by
      rw [ht, stokesTriangleP1CellDerivative_edge, e.start_eq, e.end_eq]

/-- In the tangent direction the signed midpoint moment is the common
directional derivative times the negative square root of the weight over six. -/
theorem midpointPressureMoment_tangent (w : T.polySpace 2 1) :
    e.midpointPressureMoment w e.tangent =
      -(Real.sqrt e.weight / 6) * stokesTriangleP1CellDerivative T w e.left e.tangent := by
  rw [midpointPressureMoment_apply, ← e.pressureDerivative_tangent_eq, ← add_mul, ← weight]
  have hs := Real.sqrt_pos.2 e.weight_pos
  have h := Real.mul_self_sqrt e.weight_pos.le
  calc
    _ = -(Real.sqrt e.weight * Real.sqrt e.weight *
        stokesTriangleP1CellDerivative T w e.left e.tangent) / (6 * Real.sqrt e.weight) := by
      rw [h]
    _ = _ := by
      field_simp [hs.ne']

private theorem derivative_inner_hat (hfront : T.FrontierSubsetEdges)
    (w : T.polySpace 2 1) (a : Fin 2) :
    ⟪weakDeriv (w : H[Ω]) (MultiIndexLE.single a), weakDeriv (e.hat hfront).val 0⟫_ℝ =
      stokesTriangleTwiceArea T e.left / 6 *
        stokesTriangleP1CellDerivative T w e.left (EuclideanSpace.single a 1) +
      stokesTriangleTwiceArea T e.right / 6 *
        stokesTriangleP1CellDerivative T w e.right (EuclideanSpace.single a 1) := by
  classical
  let p := weakDeriv (w : H[Ω]) (MultiIndexLE.single a)
  let q := weakDeriv (e.hat hfront).val 0
  let M := StokesElementPartition.ofTriangulation T
  have hcell (i : T.elems) {j k : Fin 3} (hjk : j ≠ k)
      (hh : (q : V → ℝ) =ᵐ[volume.restrict (T.K i)] stokesTriangleMidpointShape T i j k) :
      (∫ x in T.K i, p x * q x) = stokesTriangleTwiceArea T i / 6 *
        stokesTriangleP1CellDerivative T w i (EuclideanSpace.single a 1) := by
    calc
      _ = ∫ x in T.K i, stokesTriangleP1CellDerivative T w i (EuclideanSpace.single a 1) *
          stokesTriangleMidpointShape T i j k x :=
        integral_congr_ae ((stokesTriangleP1CellDerivative_ae T w i a).mul hh)
      _ = _ := by
        rw [integral_const_mul, stokesTriangleMidpoint_integral T i hjk, mul_comm]
  change ⟪p, q⟫_ℝ = _
  rw [L2.inner_eq_integral_mul, M.integral_mul_eq_sum p q,
    ← Finset.sum_subset (Finset.subset_univ ({e.left, e.right} : Finset T.elems))]
  · rw [Finset.sum_insert (by simpa only [Finset.mem_singleton] using e.ne_cells),
      Finset.sum_singleton]
    change (∫ x in T.K e.left, p x * q x) + (∫ x in T.K e.right, p x * q x) = _
    rw [hcell _ e.left_ne (e.hat_ae_left hfront), hcell _ e.right_ne (e.hat_ae_right hfront)]
  · intro i _ hi
    have hq := e.hat_ae_zero hfront i (fun h => hi (by simp [h])) (fun h => hi (by simp [h]))
    exact (integral_congr_ae (hq.mono fun x hx => congrArg (p x * ·) hx)).trans (by simp)

/-- The physical pressure-divergence pairing of an area-normalized midpoint
velocity agrees with the signed pressure moment in every direction. -/
theorem normalizedMidpointVelocity_row (hfront : T.FrontierSubsetEdges)
    (w : T.polySpace 2 1) (d : V) :
    stokesPressureForm Ω (weakDeriv (w : H[Ω]) 0) (e.normalizedMidpointVelocity hfront d).val =
      e.midpointPressureMoment w d := by
  let v := (e.midpointVelocity hfront d).val
  have hzero (a : Fin 2) : v a ∈ SobolevEuclideanZero 2 1 2 Ω :=
    (stokesTriangleP2Velocity_le_zeroBoundary T hfront (e.midpointVelocity hfront d).property) a
  have hd : ∑ a : Fin 2, d a • EuclideanSpace.single a (1 : ℝ) = d := by
    ext a
    fin_cases a <;> simp [Fin.sum_univ_two, PiLp.smul_apply]
  have hinner (a : Fin 2) :
      ⟪weakDeriv (w : H[Ω]) 0, weakDeriv (v a) (MultiIndexLE.single a)⟫_ℝ =
        -(d a * ⟪weakDeriv (w : H[Ω]) (MultiIndexLE.single a),
          weakDeriv (e.hat hfront).val 0⟫_ℝ) := by
    have hh : weakDeriv (d a • (e.hat hfront).val) 0 =
        d a • weakDeriv (e.hat hfront).val 0 :=
      map_smul (weakDerivL ℝ (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis 1 2 Ω volume 0)
        (d a) (e.hat hfront).val
    rw [weakPressure_integrationByParts _ _ (hzero a), show v a = d a • (e.hat hfront).val
      from e.midpointVelocity_component hfront d a, hh, real_inner_smul_right]
  change stokesPressureForm Ω (weakDeriv (w : H[Ω]) 0) ((Real.sqrt e.weight)⁻¹ • v) = _
  rw [map_smul, smul_eq_mul]
  change (Real.sqrt e.weight)⁻¹ * ⟪weakDeriv (w : H[Ω]) 0, stokesDivergence Ω v⟫_ℝ = _
  rw [stokesDivergence_apply, inner_sum]
  simp_rw [hinner, e.derivative_inner_hat hfront]
  rw [Finset.sum_neg_distrib]
  have he (i : T.elems) :
      (∑ a : Fin 2, d a * (stokesTriangleTwiceArea T i / 6 *
        stokesTriangleP1CellDerivative T w i (EuclideanSpace.single a 1))) =
      stokesTriangleTwiceArea T i / 6 * stokesTriangleP1CellDerivative T w i d := by
    simp_rw [mul_left_comm (d _), ← smul_eq_mul (d _), ← map_smul]
    rw [← Finset.mul_sum, ← map_sum, hd]
  simp only [mul_add (d _), Finset.sum_add_distrib, he, midpointPressureMoment,
    smul_apply, add_apply, smul_eq_mul]
  rw [mul_inv]
  ring

end StokesTriangleInteriorEdge

end

end ElmanSilvesterWathen.Chapter03
