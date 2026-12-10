/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.Section06
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter06.Section05

/-!
# Elman, Silvester and Wathen, Chapter 6: Rectangular convection and streamline diffusion assembly

This module accompanies Chapter 6 of [elman2014finite]. The classical directional derivative of a
rectangular shape function, evaluated with the physical wind in the two Cartesian directions.
-/

open Filter Matrix MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped ENNReal InnerProductSpace RealInnerProductSpace

namespace ElmanSilvesterWathen.Chapter06

open Chapter01

noncomputable section

local notation "V" => FlowSpace 2

variable {Ω : Opens V} {E : Type*} [Fintype E] (M : PoissonRectangleQ1Mesh Ω E)

attribute [local instance] PoissonRectangleQ1Mesh.vertexFintype

local notation "H" => SobolevEuclidean 2 1 2 Ω
local notation "μ" => volume.restrict (Ω : Set V)
local notation "T" e => PoissonRectangle.cell (M.cells e)
local notation "φ" i => (poissonQ1MassBasis M i : H)

/-- The classical directional derivative of a rectangular shape function,
evaluated with the physical wind in the two Cartesian directions. -/
def rectangularQ1WindDerivative (R : PoissonRectangle) (w : V → V) (j : Fin 4) (x : V) : ℝ :=
  ∑ a : Fin 2, w x a * fderiv ℝ (rectangleQ1Shape R j) x (EuclideanSpace.single a 1)

/-- The four-by-four physical convection and streamline block of the
rectangular element. The trial slot is the column. -/
def rectangularQ1Transport (R : PoissonRectangle) (w : V → V) (δ : ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j => ∫ x in (R.cell : Set V),
    rectangularQ1WindDerivative R w j x * rectangleQ1Shape R i x +
      δ * (rectangularQ1WindDerivative R w j x * rectangularQ1WindDerivative R w i x)

omit [Fintype E] in
private theorem rectangleNode_injective (e : E) : Function.Injective (poissonQ1MassNode M e) := by
  intro i j h
  let R := M.cells e
  have hv : R.vertex i = R.vertex j := congrArg Subtype.val h
  have hnode := R.linearPart.injective (add_right_cancel hv)
  apply (show Function.Injective quadrilateralVertexIndex from by decide)
  funext k
  exact q1Axis_injective (congrArg (fun x : V => x k) hnode)

omit [Fintype E] in
private theorem rectangularQ1Shape_smooth (e : E) (j : Fin 4) :
    ContDiff ℝ 1 (rectangleQ1Shape (M.cells e) j) := by
  exact (referenceTensorShape_contDiff q1Axis (quadrilateralVertexIndex j) 1).comp
    ((M.cells e).linearPart.symm.contDiff.comp (contDiff_id.sub contDiff_const))

private theorem rectangularQ1NodalBasis_onCell (e : E) (j : Fin 4) :
    fn (φ (poissonQ1MassNode M e j)) =ᵐ[volume.restrict (T e : Set V)]
      rectangleQ1Shape (M.cells e) j := by
  classical
  refine (poissonQ1NodalBasis_ae_eq_cell M e _).trans (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hk
    simp [Pi.single_eq_of_ne (fun he => hk (rectangleNode_injective M e he))]
  · simp

private theorem rectangularQ1NodalBasis_offCell (e : E) (i : M.Vertex)
    (hi : i ∉ Set.range (poissonQ1MassNode M e)) :
    fn (φ i) =ᵐ[volume.restrict (T e : Set V)] 0 := by
  classical
  refine (poissonQ1NodalBasis_ae_eq_cell M e i).trans (Eventually.of_forall fun x => ?_)
  exact Finset.sum_eq_zero fun j _ => by
    simp [Pi.single_eq_of_ne (show poissonQ1MassNode M e j ≠ i from fun h => hi ⟨j, h⟩)]

omit [Fintype E] in
private theorem windDerivative_ae_eq_cell (w : Lp V ⊤ μ) (u : H) (e : E) {f : V → ℝ}
    (hf : fn u =ᵐ[volume.restrict (T e : Set V)] f)
    (hc : ContDiffOn ℝ 1 f (T e : Set V)) :
    (windDerivative Ω w u : V → ℝ) =ᵐ[volume.restrict (T e : Set V)]
      fun x => ∑ a : Fin 2, w x a * fderiv ℝ f x (EuclideanSpace.single a 1) := by
  let A := restrictL ℝ (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis 1 2 volume (M.cell_le e) u
  have hrep : fn A =ᵐ[volume.restrict (T e : Set V)] f :=
    (fn_restrictL (M.cell_le e) u).trans hf
  have hd (a : Fin 2) : (weakDeriv u (MultiIndexLE.single a) : V → ℝ)
      =ᵐ[volume.restrict (T e : Set V)] fun x => fderiv ℝ f x (EuclideanSpace.single a 1) :=
    (weakDeriv_restrictL (M.cell_le e) u (MultiIndexLE.single a)).symm.trans
      (Elliptic.weakDeriv_single_ae_eq_fderiv_of_contDiffOn (T e) hc hrep a)
  have hw := ae_mono (Measure.restrict_mono (M.cell_le e) le_rfl) (coeFn_windDerivative Ω w u)
  filter_upwards [hw, ae_all_iff.2 hd] with x hx hdx
  rw [hx, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial, gradFn_apply, hdx a, mul_comm]

/-- The cell streamline derivative is the restriction of the global physical
weak directional derivative to that cell's Lebesgue measure. -/
def rectangularQ1CellWindDerivative (w : Lp V ⊤ μ) (e : E) :
    H →L[ℝ] Lp ℝ 2 (volume.restrict (T e : Set V)) :=
  (Lp.monoMeasureL (Measure.restrict_mono (M.cell_le e) le_rfl)).comp (windDerivative Ω w)

private theorem rectangularQ1Transport_scatter
    (w : Lp V ⊤ μ) (δ : E → ℝ) (e : E) (i j : M.Vertex) :
    let P : Matrix M.Vertex (Fin 4) ℝ := connectivity (poissonQ1MassNode M e)
    (P * rectangularQ1Transport (M.cells e) w (δ e) * Pᵀ) i j =
      ∫ x in (T e : Set V), windDerivative Ω w (φ j) x * fn (φ i) x +
        δ e * (windDerivative Ω w (φ j) x * windDerivative Ω w (φ i) x) := by
  classical
  intro P
  have hder (a : Fin 4) : (windDerivative Ω w (φ (poissonQ1MassNode M e a)) : V → ℝ)
      =ᵐ[volume.restrict (T e : Set V)] rectangularQ1WindDerivative (M.cells e) w a :=
    windDerivative_ae_eq_cell M w _ e (rectangularQ1NodalBasis_onCell M e a)
      (rectangularQ1Shape_smooth M e a).contDiffOn
  have hzero (k : M.Vertex) (hk : k ∉ Set.range (poissonQ1MassNode M e)) :
      (windDerivative Ω w (φ k) : V → ℝ) =ᵐ[volume.restrict (T e : Set V)] 0 :=
    (windDerivative_ae_eq_cell M w _ e (rectangularQ1NodalBasis_offCell M e k hk)
      contDiffOn_const).trans (Eventually.of_forall fun x => by simp)
  by_cases hi : i ∈ Set.range (poissonQ1MassNode M e)
  · obtain ⟨a, rfl⟩ := hi
    by_cases hj : j ∈ Set.range (poissonQ1MassNode M e)
    · obtain ⟨b, rfl⟩ := hj
      simp only [P, Matrix.mul_apply, transpose_apply, connectivity_apply,
        (rectangleNode_injective M e).eq_iff]
      simp only [mul_ite, ite_mul, one_mul, zero_mul, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      apply integral_congr_ae
      filter_upwards [hder a, hder b, rectangularQ1NodalBasis_onCell M e a] with x ha hb hfa
      rw [ha, hb, hfa]
    · have hj' (a : Fin 4) : j ≠ poissonQ1MassNode M e a := fun h => hj ⟨a, h.symm⟩
      have hz : ∀ᵐ x ∂volume.restrict (T e : Set V),
          windDerivative Ω w (φ j) x * fn (φ (poissonQ1MassNode M e a)) x +
            δ e * (windDerivative Ω w (φ j) x *
              windDerivative Ω w (φ (poissonQ1MassNode M e a)) x) = 0 := by
        filter_upwards [hzero j hj] with x hx
        simp [hx]
      rw [integral_eq_zero_of_ae hz]
      simp only [P, Matrix.mul_apply, transpose_apply, connectivity_apply, hj', ite_false,
        mul_zero, Finset.sum_const_zero]
  · have hi' (a : Fin 4) : i ≠ poissonQ1MassNode M e a := fun h => hi ⟨a, h.symm⟩
    have hz : ∀ᵐ x ∂volume.restrict (T e : Set V),
        windDerivative Ω w (φ j) x * fn (φ i) x +
          δ e * (windDerivative Ω w (φ j) x * windDerivative Ω w (φ i) x) = 0 := by
      filter_upwards [hzero i hi, rectangularQ1NodalBasis_offCell M e i hi] with x hx hy
      simp [hx, hy]
    rw [integral_eq_zero_of_ae hz]
    simp only [P, Matrix.mul_apply, transpose_apply, connectivity_apply, hi', ite_false,
      zero_mul, Finset.sum_const_zero]

set_option maxHeartbeats 1800000 in
-- Transport the actual volume representatives through both the convection and stabilization terms.
/-- **Equations (6.67) and (6.71)** of [elman2014finite]. The conforming
rectangular $Q_1$ streamline diffusion matrix assembles from the physical
stiffness and transport cell blocks with their common nodal connectivity. -/
theorem rectangularQ1_streamlineDiffusion_assembly (ε : ℝ) (w : Lp V ⊤ μ) (δ : E → ℝ) :
    streamlineDiffusionMatrix ε w δ (rectangularQ1CellWindDerivative M w) (fun i => φ i) =
      ∑ e, connectivity (poissonQ1MassNode M e) *
        (ε • rectangleQ1Stiffness (M.cells e) + rectangularQ1Transport (M.cells e) w (δ e)) *
        (connectivity (poissonQ1MassNode M e))ᵀ := by
  classical
  have hstiff :
      (Elliptic.dirichletForm Ω).gramMatrix (fun i => φ i) =
        ∑ e, connectivity (poissonQ1MassNode M e) * rectangleQ1Stiffness (M.cells e) *
          (connectivity (poissonQ1MassNode M e))ᵀ :=
    poissonQ1Stiffness_assembly M
  rw [streamlineDiffusionMatrix, convectionDiffusionMatrix_eq, hstiff]
  ext i j
  have hi : IntegrableOn (fun x => windDerivative Ω w (φ j) x * fn (φ i) x)
      (Ω : Set V) := (Lp.memLp _).integrable_mul (SobolevMultiIndex.memLp _)
  have hconv :
      convectionMatrix w (fun i => φ i) i j =
        ∑ e, ∫ x in (T e : Set V), windDerivative Ω w (φ j) x * fn (φ i) x := by
    rw [convectionMatrix, SesqForm.gramMatrix_apply, convectionForm_apply]
    have hdir := coeFn_windDerivative Ω w (φ j)
    rw [show (∫ x in (Ω : Set V), ⟪w x, gradFn (φ j) x⟫_ℝ * fn (φ i) x) =
      ∫ x in (Ω : Set V), windDerivative Ω w (φ j) x * fn (φ i) x
      from integral_congr_ae (hdir.symm.mul EventuallyEq.rfl)]
    rw [← setIntegral_congr_set M.ae_union]
    exact integral_iUnion_fintype (fun e => (T e).isOpen.measurableSet) M.pairwise_disjoint
      (fun e => hi.mono_set (M.cell_le e))
  have hstream (e : E) :
      ⟪rectangularQ1CellWindDerivative M w e (φ j),
        rectangularQ1CellWindDerivative M w e (φ i)⟫_ℝ =
        ∫ x in (T e : Set V), windDerivative Ω w (φ j) x * windDerivative Ω w (φ i) x := by
    rw [L2.inner_eq_integral_mul]
    let h := Measure.restrict_mono (M.cell_le e) (le_rfl : (volume : Measure V) ≤ volume)
    exact integral_congr_ae ((Lp.coeFn_monoMeasureL h (windDerivative Ω w (φ j))).mul
      (Lp.coeFn_monoMeasureL h (windDerivative Ω w (φ i))))
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply,
    streamlineDiffusionStabilization, Matrix.of_apply, hconv, hstream, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul, rectangularQ1Transport_scatter]
  have hj : IntegrableOn (fun x => windDerivative Ω w (φ j) x * windDerivative Ω w (φ i) x)
      (T e : Set V) := by
    have h : Integrable (fun x => windDerivative Ω w (φ j) x * windDerivative Ω w (φ i) x) μ :=
      (Lp.memLp (windDerivative Ω w (φ j))).integrable_mul (Lp.memLp (windDerivative Ω w (φ i)))
    exact h.mono_measure (Measure.restrict_mono (M.cell_le e) le_rfl)
  rw [integral_add (hi.mono_set (M.cell_le e)) (hj.const_mul _), integral_const_mul]
  ring

/-- Deleting prescribed nodes restricts the physical streamline matrix to
exactly the rows and columns of the free nodal space. -/
theorem rectangularQ1_streamlineDiffusion_free_assembly
    {J : Type*} (ip : J ↪ M.Vertex)
    (ε : ℝ) (w : Lp V ⊤ μ) (δ : E → ℝ) :
    streamlineDiffusionMatrix ε w δ (rectangularQ1CellWindDerivative M w) (fun i => φ (ip i)) =
      (∑ e, connectivity (poissonQ1MassNode M e) *
        (ε • rectangleQ1Stiffness (M.cells e) + rectangularQ1Transport (M.cells e) w (δ e)) *
        (connectivity (poissonQ1MassNode M e))ᵀ).submatrix ip ip := by
  rw [← rectangularQ1_streamlineDiffusion_assembly M ε w δ]
  ext i j
  simp only [streamlineDiffusionMatrix, Matrix.submatrix_apply, Matrix.add_apply,
    convectionDiffusionMatrix, SesqForm.gramMatrix_apply, streamlineDiffusionStabilization,
    Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply]

end
end ElmanSilvesterWathen.Chapter06
