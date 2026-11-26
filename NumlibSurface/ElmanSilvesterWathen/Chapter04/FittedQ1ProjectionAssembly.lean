/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter04.FittedQ1ProjectionMatrix
import NumlibSurface.ElmanSilvesterWathen.Chapter04.FittedTaylorHoodUngauged

/-!
# Exact cell assembly of the fitted pressure projection

In physical vertex coordinates the pressure projection matrix is assembled
from the four-corner matrices of (3.94) in [elman2014finite]. Each cell
contribution is its consistent bilinear mass minus the cell area times the
rank-one product of the two arithmetic vertex averages.
-/

namespace ElmanSilvesterWathen.Chapter04

open Approximation Chapter01 Chapter03 EuclideanSpace Matrix MeasureTheory Module
open Set SobolevMultiIndex TopologicalSpace

noncomputable section

local notation "V" => FlowSpace 2

/-- The bilinear pressure on a physical cell with four given cyclic corner values. -/
def stokesRectangleQ1CellNodalPressure (T : PoissonRectangle) (q : Fin 4 → ℝ) (x : V) : ℝ :=
  ∑ i, rectangleQ1Shape T i x * q i

local notation "μ[" T "]" => volume.restrict (PoissonRectangle.cell T : Set V)

private theorem continuous_rectangleShape (T : PoissonRectangle) (i : Fin 4) :
    Continuous (rectangleQ1Shape T i) :=
  ((referenceTensorShape_contDiff q1Axis (quadrilateralVertexIndex i) 1).comp
    (T.linearPart.symm.contDiff.comp (contDiff_id.sub contDiff_const))).continuous

private theorem rectangleCell_isBounded (T : PoissonRectangle) :
    Bornology.IsBounded (T.cell : Set V) :=
  Metric.isBounded_closedBall.subset (EuclideanSpace.rect_subset_closedBall _ _ _ _)

private theorem integrable_cell_continuous (T : PoissonRectangle) {f : V → ℝ}
    (hf : Continuous f) : Integrable f μ[T] :=
  (hf.continuousOn.integrableOn_compact (rectangleCell_isBounded T).isCompact_closure).mono_set
    subset_closure

private theorem rectangleShape_integral (T : PoissonRectangle) (i : Fin 4) :
    (∫ x, rectangleQ1Shape T i x ∂μ[T]) = T.width * T.height / 4 := by
  calc
    _ = ∫ x, ∑ j, rectangleQ1Shape T i x * rectangleQ1Shape T j x ∂μ[T] := by
      simp_rw [← Finset.mul_sum, rectangleQ1Shape_sum_eq_one, mul_one]
    _ = ∑ j, rectangleQ1Mass T i j := by
      rw [integral_finsetSum]
      · rfl
      · intro j _
        exact integrable_cell_continuous T ((continuous_rectangleShape T i).mul
          (continuous_rectangleShape T j))
    _ = _ := by
      rw [rectangleQ1Mass_eq]
      fin_cases i <;> simp [Fin.sum_univ_four, smul_eq_mul] <;> ring

private theorem cellNodalPressure_mean (T : PoissonRectangle) (q : Fin 4 → ℝ) :
    stokesCellPressureMean μ[T] (stokesRectangleQ1CellNodalPressure T q) = (∑ i, q i) / 4 := by
  have hA : T.width * T.height ≠ 0 := mul_ne_zero T.width_pos.ne' T.height_pos.ne'
  rw [stokesCellPressureMean, poissonRectangle_measureReal_cell]
  have hi : (∫ x, stokesRectangleQ1CellNodalPressure T q x ∂μ[T]) =
      (T.width * T.height / 4) * ∑ i, q i := by
    unfold stokesRectangleQ1CellNodalPressure
    rw [integral_finsetSum]
    · simp_rw [integral_mul_const, rectangleShape_integral, Finset.mul_sum]
    · intro i _
      exact (integrable_cell_continuous T (continuous_rectangleShape T i)).mul_const (q i)
  rw [hi]
  calc
    _ = ((∑ i, q i) / 4) * ((T.width * T.height) / (T.width * T.height)) := by ring
    _ = _ := by rw [div_self hA, mul_one]

private theorem cellNodalPressure_mass (T : PoissonRectangle) (q r : Fin 4 → ℝ) :
    (∫ x, stokesRectangleQ1CellNodalPressure T q x *
      stokesRectangleQ1CellNodalPressure T r x ∂μ[T]) =
      r ⬝ᵥ (q1RectPressureMass T.width T.height *ᵥ q) := by
  have H (i j : Fin 4) : Continuous (fun x => rectangleQ1Shape T i x * rectangleQ1Shape T j x) :=
    (continuous_rectangleShape T i).mul (continuous_rectangleShape T j)
  have he :
      (fun x => stokesRectangleQ1CellNodalPressure T q x *
        stokesRectangleQ1CellNodalPressure T r x) =
      fun x => ∑ i, r i * ∑ j, q j * (rectangleQ1Shape T i x * rectangleQ1Shape T j x) := by
    funext x
    unfold stokesRectangleQ1CellNodalPressure
    rw [mul_comm, Finset.sum_mul]
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [he, integral_finsetSum]
  · have hM : q1RectPressureMass T.width T.height = rectangleQ1Mass T := by
      rw [rectangleQ1Mass_eq, q1RectPressureMass]
    simp only [Matrix.mulVec, dotProduct, hM]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_const_mul, integral_finsetSum]
    · congr 1
      exact Finset.sum_congr rfl fun j _ => by
        rw [integral_const_mul, mul_comm (q j)]
        rfl
    · intro j _
      exact (integrable_cell_continuous T (H i j)).const_mul _
  · intro i _
    exact (integrable_cell_continuous T
      (continuous_finsetSum _ fun j _ => (H i j).const_mul _)).const_mul _

private theorem cellNodalPressure_continuous (T : PoissonRectangle) (q : Fin 4 → ℝ) :
    Continuous (stokesRectangleQ1CellNodalPressure T q) :=
  continuous_finsetSum _ fun i _ => (continuous_rectangleShape T i).mul_const _

/-- The local matrix of (3.94) represents the two mean-free pressures on
the actual open cell in cyclic vertex coordinates. -/
theorem stokesFittedRectangleQ1Cell_projection_bilinear (T : PoissonRectangle)
    (q r : Fin 4 → ℝ) :
    r ⬝ᵥ (q1RectPressureProjectionMatrix T.width T.height *ᵥ q) =
      stokesCellPressureProjection μ[T] (stokesRectangleQ1CellNodalPressure T q)
        (stokesRectangleQ1CellNodalPressure T r) := by
  let : IsFiniteMeasure μ[T] :=
    isFiniteMeasure_restrict.mpr (rectangleCell_isBounded T).measure_lt_top.ne
  have hμ : μ[T].real Set.univ ≠ 0 := by
    rw [poissonRectangle_measureReal_cell]
    exact mul_ne_zero T.width_pos.ne' T.height_pos.ne'
  have hq := cellNodalPressure_continuous T q
  have hr := cellNodalPressure_continuous T r
  rw [stokesCellPressureProjection_eq_sub μ[T] hμ
    (integrable_cell_continuous T hq) (integrable_cell_continuous T hr)
    (integrable_cell_continuous T (hq.mul hr)), cellNodalPressure_mass,
    cellNodalPressure_mean, cellNodalPressure_mean, poissonRectangle_measureReal_cell,
    q1RectPressureProjectionMatrix, sub_mulVec, dotProduct_sub]
  simp [smul_mulVec, vecMulVec_mulVec,
    q1RectPressureAverageWeights, dotProduct, Fin.sum_univ_four, smul_eq_mul]
  ring

variable {Ω : Opens V} {I : Type*} [Fintype I]
variable (M : PoissonRectangleQ1Mesh Ω I)

attribute [local instance] PoissonRectangleQ1Mesh.vertexFintype

private theorem cellPressure_of_nodalData (q : M.Vertex → ℝ) (i : I) :
    ((stokesFittedTaylorHoodFullPressureBasis M).equivFun.symm q : StokesPressure Ω) =ᵐ[
      μ[M.cells i]] stokesRectangleQ1CellNodalPressure (M.cells i) (q ∘ poissonQ1MassNode M i) := by
  obtain ⟨g, hg, hfn, hnodes⟩ := M.q1NodalInterpolation_hasRepresentative q
  obtain ⟨u, hu⟩ := (M.q1NodalInterpolation q).property
  change M.q1Interp u = (M.q1NodalInterpolation q).val at hu
  have hrep : M.glued u =ᵐ[volume.restrict (Ω : Set V)] g :=
    (M.fn_q1Interp u).symm.trans (hu.symm ▸ hfn)
  have he := (M.continuousOn_glued u).eqOn_closure_of_ae_eq Ω.isOpen hg hrep
  have hn (j : Fin 4) : u ((M.cells i).vertex j) = q (poissonQ1MassNode M i j) := by
    have hx := closure_mono (M.cell_le i) ((M.cells i).vertex_mem_closure_cell j)
    exact (M.glued_vertex u i j).symm.trans ((he hx).trans (hnodes (poissonQ1MassNode M i j)))
  rw [stokesFittedTaylorHoodFullPressureBasis, Basis.equivFun_ofEquivFun, LinearEquiv.symm_symm]
  change fn (M.q1NodalInterpolation q).val =ᵐ[μ[M.cells i]] _
  rw [← hu]
  refine (M.fn_q1Interp_on_cell u i).trans (Filter.EventuallyEq.of_eq ?_)
  funext x
  rw [rectangle_interp_sum, stokesRectangleQ1CellNodalPressure]
  simp only [hn, Function.comp_apply]

private theorem cellProjection_congr {μ : Measure V} {p q f g : V → ℝ}
    (hp : p =ᵐ[μ] f) (hq : q =ᵐ[μ] g) :
    stokesCellPressureProjection μ p q = stokesCellPressureProjection μ f g := by
  have hmean {a b : V → ℝ} (h : a =ᵐ[μ] b) :
      stokesCellPressureMean μ a = stokesCellPressureMean μ b := by
    rw [stokesCellPressureMean, stokesCellPressureMean, integral_congr_ae h]
  unfold stokesCellPressureProjection
  rw [hmean hp, hmean hq]
  apply integral_congr_ae
  filter_upwards [hp, hq] with x hx hy
  rw [hx, hy]

open scoped Classical in
/-- The exact Gram matrix in physical nodal coordinates equals the
assembly of the four-corner projection matrices with unit cell weights. -/
theorem stokesFittedQ1Q1ProjectionMatrix_nodal_assembly :
    stokesFittedQ1Q1ProjectionMatrix M (stokesFittedTaylorHoodFullPressureBasis M) =
      assembleQ1PressureProjection (poissonQ1MassNode M) (fun i => (M.cells i).width)
        (fun i => (M.cells i).height) (fun _ => 1) := by
  let ψ := stokesFittedTaylorHoodFullPressureBasis M
  have h (q r : M.Vertex → ℝ) :
      r ⬝ᵥ (stokesFittedQ1Q1ProjectionMatrix M ψ *ᵥ q) =
        r ⬝ᵥ (assembleQ1PressureProjection (poissonQ1MassNode M) (fun i => (M.cells i).width)
          (fun i => (M.cells i).height) (fun _ => 1) *ᵥ q) := by
    rw [stokesFittedQ1Q1ProjectionMatrix_pairing,
      stokesRectanglePressureProjectionForm_eq_integrals,
      assembleQ1PressureProjection, assembleQ1PressureMatrix_bilinear]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [one_smul, stokesFittedRectangleQ1Cell_projection_bilinear]
    exact cellProjection_congr (cellPressure_of_nodalData M q i) (cellPressure_of_nodalData M r i)
  ext i j
  simpa [mulVec_single_one, dotProduct_comm (Pi.single i 1), dotProduct_single_one] using
    h (Pi.single j 1) (Pi.single i 1)

variable [IsFiniteMeasure (volume.restrict (Ω : Set V))]

/-- In physical nodal coordinates the full projection kernel is the line
spanned by the all-ones vector. -/
theorem stokesFittedQ1Q1ProjectionMatrix_nodal_kernel (hΩ : IsConnected (Ω : Set V)) :
    (stokesFittedQ1Q1ProjectionMatrix M (stokesFittedTaylorHoodFullPressureBasis M)).mulVecLin.ker =
      ℝ ∙ (1 : M.Vertex → ℝ) := by
  let ψ := stokesFittedTaylorHoodFullPressureBasis M
  ext q
  change (stokesFittedQ1Q1ProjectionMatrix M ψ *ᵥ q = 0) ↔ _
  rw [stokesFittedQ1Q1ProjectionMatrix_mulVec_eq_zero_iff M hΩ, Submodule.mem_span_singleton]
  have hOne : (ψ.equivFun.symm (1 : M.Vertex → ℝ) : StokesPressure Ω) =
      stokesConstantPressure Ω := stokesFittedTaylorHoodFullPressureBasis_one M
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨t, ψ.equivFun.symm.injective (Subtype.ext ?_)⟩
    rw [map_smul, Submodule.coe_smul, hOne]
    exact ht.symm
  · rintro ⟨t, ht⟩
    refine ⟨t, ?_⟩
    rw [← ht, map_smul, Submodule.coe_smul, hOne]

end
end ElmanSilvesterWathen.Chapter04
