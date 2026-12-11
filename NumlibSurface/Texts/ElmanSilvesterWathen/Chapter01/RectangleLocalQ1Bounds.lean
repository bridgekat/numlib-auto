/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.RectangleNodalEnergy

/-!
# Elman, Silvester and Wathen, Chapter 1: Cell estimates for rectangular nodal interpolation

Nonnegative weights sum to one. The maximum nodal discrepancy from a constant controls the pointwise
value and the local gradient norm. This material accompanies Chapter 1 of [elman2014finite].
-/

open Approximation EuclideanSpace MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped BigOperators

namespace ElmanSilvesterWathen.Chapter01

noncomputable section

local notation "V" => FlowSpace 2
local notation "H[" T "]" => SobolevEuclidean 2 1 2 T

/-- The four elementary weights of rectangular nodal interpolation sum to one. -/
theorem rectangleQ1Shape_sum_eq_one (T : PoissonRectangle) (x : V) :
    ∑ i, rectangleQ1Shape T i x = 1 := by
  let z : Fin 2 → ℝ := fun k => T.linearPart.symm (x - T.center) k
  have h := TensorLagrange.sum_shape q1Axis_injective z
  let e := Equiv.ofBijective quadrilateralVertexIndex (by decide)
  exact (e.sum_comp (fun a => TensorLagrange.shape q1Axis a z)).trans h

/-- The physical nodal weights are nonnegative on an open rectangular cell. -/
theorem rectangleQ1Shape_nonneg_on_cell (T : PoissonRectangle) (i : Fin 4) {x : V}
    (hx : x ∈ (T.cell : Set V)) : 0 ≤ rectangleQ1Shape T i x := by
  rw [← T.image_ref] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  change y ∈ (EuclideanSpace.rect (-1) 1 (-1) 1 : Set V) at hy
  rw [EuclideanSpace.mem_rect] at hy
  have ha (k : Fin 2) : -1 ≤ y k ∧ y k ≤ 1 := by
    fin_cases k
    · exact ⟨hy.1.le, hy.2.1.le⟩
    · exact ⟨hy.2.2.1.le, hy.2.2.2.le⟩
  unfold rectangleQ1Shape
  simp only [add_sub_cancel_right, ContinuousLinearEquiv.symm_apply_apply]
  rw [show (fun k : Fin 2 => y k) = ![y 0, y 1] from by funext k; fin_cases k <;> rfl,
    equation_1_26]
  have h0 : 0 ≤ y 0 + 1 := by linarith [(ha 0).1]
  have h1 : 0 ≤ y 1 + 1 := by linarith [(ha 1).1]
  have h0' : y 0 - 1 ≤ 0 := sub_nonpos.mpr (ha 0).2
  have h1' : y 1 - 1 ≤ 0 := sub_nonpos.mpr (ha 1).2
  fin_cases i
  · exact div_nonneg (mul_nonneg_of_nonpos_of_nonpos h0' h1') (by norm_num)
  · exact div_nonneg (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr h0) h1') (by norm_num)
  · exact div_nonneg (mul_nonneg h0 h1) (by norm_num)
  · exact div_nonneg (mul_nonneg (neg_nonneg.mpr h0') h1) (by norm_num)

/-- A rectangular nodal interpolant stays within the largest nodal
deviation from a fixed constant. -/
theorem poissonRectangle_interpolate_norm_sub_const_le (T : PoissonRectangle) (u : V → ℝ)
    (c : ℝ) {E : ℝ} (hu : ∀ i, ‖u (T.vertex i) - c‖ ≤ E)
    {x : V} (hx : x ∈ (T.cell : Set V)) :
    ‖T.interpolate u x - c‖ ≤ E := by
  have he : T.interpolate u x - c =
      ∑ i, rectangleQ1Shape T i x * (u (T.vertex i) - c) := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, rectangleQ1Shape_sum_eq_one,
      one_mul, rectangle_interp_sum]
  rw [he]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ i, rectangleQ1Shape T i x * E := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hi := rectangleQ1Shape_nonneg_on_cell T i hx
      rw [norm_mul, Real.norm_of_nonneg hi]
      exact mul_le_mul_of_nonneg_left (hu i) hi
    _ = _ := by rw [← Finset.sum_mul, rectangleQ1Shape_sum_eq_one, one_mul]

open scoped InnerProductSpace RealInnerProductSpace

private theorem rectangleNodalShape_sobolev (T : PoissonRectangle) (i : Fin 4) :
    ∃ φ : H[T.cell], fn φ =ᵐ[volume.restrict (T.cell : Set V)] rectangleQ1Shape T i := by
  have hc : ContDiff ℝ 1 (rectangleQ1Shape T i) :=
    (referenceTensorShape_contDiff q1Axis (quadrilateralVertexIndex i) 1).comp
      (T.linearPart.symm.contDiff.comp (contDiff_id.sub contDiff_const))
  exact ((hc.contDiffOn.contDiffOnClosure T.cell.isOpen).memSobolevMultiIndex_of_isBounded_of_le
    T.cell (Metric.isBounded_closedBall.subset (EuclideanSpace.rect_subset_closedBall _ _ _ _)) 2
    (by norm_num : ((1 : ℕ) : WithTop ℕ∞) ≤ 1)).exists_sobolevMultiIndex

private theorem rectangleNodalShape_gradNorm_sq (T : PoissonRectangle) (i : Fin 4)
    (φ : H[T.cell]) (hφ : fn φ =ᵐ[volume.restrict (T.cell : Set V)] rectangleQ1Shape T i) :
    gradNorm φ ^ 2 = rectangleQ1Stiffness T i i := by
  let μ := volume.restrict (T.cell : Set V)
  let d (j : Fin 2) := weakDeriv φ (MultiIndexLE.single j)
  have hc : ContDiff ℝ 1 (rectangleQ1Shape T i) :=
    (referenceTensorShape_contDiff q1Axis (quadrilateralVertexIndex i) 1).comp
      (T.linearPart.symm.contDiff.comp (contDiff_id.sub contDiff_const))
  have hr (j : Fin 2) : (d j : V → ℝ) =ᵐ[μ]
      fun x => fderiv ℝ (rectangleQ1Shape T i) x (EuclideanSpace.single j 1) :=
    Elliptic.weakDeriv_single_ae_eq_fderiv_of_contDiffOn T.cell hc.contDiffOn hφ j
  have hi (j : Fin 2) : Integrable (fun x => d j x * d j x) μ := by
    simpa only [RCLike.inner_apply, conj_trivial] using L2.integrable_inner (𝕜 := ℝ) (d j) (d j)
  rw [← Elliptic.dirichletForm_self_eq_gradNorm_sq, Elliptic.dirichletForm_apply_inner]
  simp_rw [L2.inner_eq_integral_mul]
  rw [← integral_finsetSum _ (fun j _ => hi j)]
  apply integral_congr_ae
  filter_upwards [ae_all_iff.2 hr] with x hx
  exact Finset.sum_congr rfl fun j _ => congrArg₂ (· * ·) (hx j) (hx j)

set_option maxHeartbeats 800000 in
-- The four local shape representatives are combined in the Sobolev norm.
/-- The local difference from a cell constant has gradient bounded by the
maximum nodal discrepancy and the square root of the aspect ratio. -/
theorem exists_poissonRectangle_interpolate_sub_const_gradNorm_le
    (T : PoissonRectangle) (f : V → ℝ) (c : ℝ) {E : ℝ}
    (hE : 0 ≤ E) (h : ∀ j, ‖f (T.vertex j) - c‖ ≤ E) :
    ∃ e : H[T.cell], fn e =ᵐ[volume.restrict (T.cell : Set V)] (fun x => T.interpolate f x - c) ∧
      gradNorm e ≤ 4 * Real.sqrt ((2 / 3) * T.aspect) * E := by
  classical
  choose φ hφ using rectangleNodalShape_sobolev T
  let w (i : Fin 4) := (f (T.vertex i) - c) • φ i
  let e := ∑ i : Fin 4, w i
  have ha : 0 ≤ (2 / 3) * T.aspect :=
    mul_nonneg (by norm_num) (zero_le_one.trans T.one_le_aspect)
  have hG (i : Fin 4) : gradNorm (φ i) ≤ Real.sqrt ((2 / 3) * T.aspect) := by
    apply (sq_le_sq₀ (gradNorm_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt ha, rectangleNodalShape_gradNorm_sq T i (φ i) (hφ i)]
    exact rectangleQ1Stiffness_diagonal_le T i
  have hFn (i : Fin 4) : fn (w i) =ᵐ[volume.restrict (T.cell : Set V)] fun x =>
      (f (T.vertex i) - c) * rectangleQ1Shape T i x :=
    (fn_smul _ _).trans ((hφ i).mono fun _ hx => congrArg ((f (T.vertex i) - c) * ·) hx)
  refine ⟨e, ?_, ?_⟩
  · let L := fnL ℝ (basisFun (Fin 2) ℝ).toBasis 1 2 T.cell volume
    change ((L e : Lp ℝ 2 (volume.restrict (T.cell : Set V))) : V → ℝ) =ᵐ[_] _
    rw [show L e = ∑ i, L (w i) from map_sum L w Finset.univ]
    refine (Lp.coeFn_fun_finsetSum Finset.univ (fun i => L (w i))).trans ?_
    filter_upwards [ae_all_iff.2 hFn] with x hx
    change (∑ i, L (w i) x) = T.interpolate f x - c
    calc
      _ = ∑ i, rectangleQ1Shape T i x * (f (T.vertex i) - c) :=
        Finset.sum_congr rfl fun i _ => (hx i).trans (by ring)
      _ = _ := by
        simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, rectangleQ1Shape_sum_eq_one,
          one_mul, rectangle_interp_sum]
  · let L : H[T.cell] →ₗ[ℝ] PiLp 2 (fun _ : Fin 2 => Lp ℝ 2
        (volume.restrict (T.cell : Set V))) :=
      ⟨⟨grad, grad_add⟩, grad_smul⟩
    change ‖L e‖ ≤ _
    rw [show L e = ∑ i, L (w i) from map_sum L w Finset.univ]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ i : Fin 4, E * Real.sqrt ((2 / 3) * T.aspect) := by
        refine Finset.sum_le_sum fun i _ => ?_
        change gradNorm ((f (T.vertex i) - c) • φ i) ≤ _
        rw [gradNorm_smul]
        exact mul_le_mul (by simpa only [Real.norm_eq_abs] using h i) (hG i)
          (gradNorm_nonneg _) hE
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

end
end ElmanSilvesterWathen.Chapter01
