/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.CompactMacroelementMatrices
import NumlibSurface.ElmanSilvesterWathen.Chapter03.BilinearStokesAssembly
import NumlibSurface.ElmanSilvesterWathen.Chapter03.Section03
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Normalized matrix rows on fitted quadrilateral macroelements -/

namespace ElmanSilvesterWathen.Chapter03

open Approximation Chapter01 Chapter08 EuclideanSpace Filter Matrix MeasureTheory
  MvPolynomial Set SobolevMultiIndex TopologicalSpace
open scoped InnerProductSpace RealInnerProductSpace

noncomputable section

local notation "V" => FlowSpace 2
local notation "LP" => Fin 2 → Fin 2
local notation "LV" => Fin 2 → Fin 3
local notation "μL" => OrthogonalPolynomial.legendreMeasure

section PressureMean

variable {D : Opens V} {I : Type*} [Finite I] (M : PoissonConvexQuadrilateralMesh D I)
  [IsFiniteMeasure (volume.restrict (D : Set V))]

local instance pressureNodesFintype : Fintype M.q1Assembly.nodes := Fintype.ofFinite _

local notation "ψ" => stokesQuadrilateralQ1NodalPressure M

/-- The physical conforming bilinear pressure hats reproduce the constant-one pressure. -/
theorem stokesQuadrilateralQ1NodalPressure_sum : ∑ i, ψ i = stokesConstantPressure D := by
  classical
  apply Lp.ext
  refine (Lp.coeFn_fun_finsetSum Finset.univ ψ).trans ?_
  refine EventuallyEq.trans ?_ ((memLp_const (μ := volume.restrict (D : Set V))
    (p := 2) (1 : ℝ)).coeFn_toLp.symm)
  let K (e : I) : Set V := M.partition.cell e
  have hcov : (⋃ e, K e) =ᵐ[volume] (D : Set V) := M.partition.iUnion_cell_ae_eq
  apply (ae_restrict_congr_set hcov).mp
  apply (ae_restrict_iUnion_iff _ _).2
  intro e
  let N := M.q1Assembly.nodeIndex e
  have hOn := ae_all_iff.2 (stokesQuadrilateralQ1NodalPressure_onCell M e)
  have hOff : ∀ᵐ x ∂volume.restrict (K e), ∀ i, i ∉ range N → ψ i x = 0 := by
    apply ae_all_iff.2
    intro i
    by_cases hi : i ∈ range N
    · exact Eventually.of_forall fun _ hh => (hh hi).elim
    · exact (stokesQuadrilateralQ1NodalPressure_offCell M e i hi).mono fun _ hx _ => hx
  filter_upwards [hOn, hOff] with x hx hzero
  change (∑ i, ψ i x) = 1
  calc
    _ = ∑ i ∈ Finset.univ.image N, ψ i x := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i _ hi
      apply hzero i
      simpa only [Finset.mem_image, Finset.mem_univ, true_and, mem_range] using hi
    _ = ∑ j, ψ (N j) x :=
      Finset.sum_image (fun _ _ _ _ he => M.q1Assembly.nodeIndex_injective e he)
    _ = 1 := by
      have he (i : LP) : ψ (N i) x =
          TensorLagrange.shape q1Axis i (quadrilateralReferenceCoords (M.strictConvex e) x).ofLp :=
        (hx i).trans (by simp only [quadrilateralMappedPolynomial, Function.comp_apply,
          evalBasis_basisFun, eval_quadrilateralTensorPolynomial])
      simp_rw [he]
      exact TensorLagrange.sum_shape q1Axis_injective _

/-- The actual pressure mean vector is the row sum of the physical mass matrix. -/
theorem stokesQuadrilateralQ1NodalPressure_mean_eq_mass_row (i : M.q1Assembly.nodes) :
    ⟪stokesConstantPressure D, ψ i⟫_ℝ = ∑ l, stokesPressureMass ψ i l := by
  rw [← stokesQuadrilateralQ1NodalPressure_sum M, real_inner_comm, inner_sum]
  rfl

end PressureMean

section Geometry

variable {J : Type*} [TopologicalSpace J] {S : Set J} {g : J → Fin 4 → V}
  {n : ℕ} (w z : Fin n → ℝ)

private theorem continuousOn_jacobian_family (hg : ContinuousOn g S) {x : J → V}
    (hx : ContinuousOn x S) : ContinuousOn (fun j => quadrilateralJacobian (g j) (x j)) S := by
  change ContinuousOn (fun j => fun i k => quadrilateralJacobian (g j) (x j) i k) S
  refine continuousOn_pi.2 fun i => continuousOn_pi.2 fun k => ?_
  simp_rw [quadrilateralJacobian_apply]
  refine continuousOn_finsetSum _ fun l _ => ?_
  have hvertex : ContinuousOn (fun j => g j l) S :=
    (continuous_apply l).comp_continuousOn' hg
  let f : V → ℝ := fun y => quadrilateralShape l (WithLp.ofLp y)
  have hf : ContDiff ℝ 1 f :=
    referenceTensorShape_contDiff q1Axis (quadrilateralVertexIndex l) 1
  have hderiv : Continuous (fun y : V => fderiv ℝ f y (EuclideanSpace.single i 1)) :=
    (hf.continuous_fderiv (by decide)).clm_apply continuous_const
  exact ((EuclideanSpace.proj k).continuous.comp_continuousOn' hvertex).mul
    (hderiv.comp_continuousOn' hx)

private theorem continuous_matrix_det₂ :
    Continuous (Matrix.det : Matrix (Fin 2) (Fin 2) ℝ → ℝ) :=
  continuous_id.matrix_det

private theorem continuousOn_matrixInv₂ {T : Type*} [TopologicalSpace T] {U : Set T}
    {A : T → Matrix (Fin 2) (Fin 2) ℝ} (hA : ContinuousOn A U)
    (hdet : ∀ t ∈ U, (A t).det ≠ 0) :
    ContinuousOn (fun t => (A t)⁻¹) U := by
  intro t ht
  have hinv : ContinuousAt Inv.inv (A t) :=
    continuousAt_matrix_inv (A t) (by
      simpa only [Ring.inverse_eq_inv'] using continuousAt_inv₀ (hdet t ht))
  exact hinv.comp_continuousWithinAt (hA t ht)

private theorem continuousOn_elementMass (hg : ContinuousOn g S) (i l : LP) :
    ContinuousOn (fun j => stokesBilinearQ1MassGauss (g j) w z i l) S := by
  simp only [stokesBilinearQ1MassGauss, Matrix.of_apply, quadrilateralGaussRule_apply]
  apply continuousOn_finsetSum
  intro b _
  apply continuousOn_finsetSum
  intro c _
  let x : V := WithLp.toLp 2 ![z b, z c]
  have hJA := continuousOn_jacobian_family hg (continuousOn_const (c := x))
  have hd : ContinuousOn (fun j => |(quadrilateralJacobian (g j) x).det|) S :=
    (continuous_matrix_det₂.comp_continuousOn' hJA).abs
  exact (continuousOn_const (c := w b * w c)).mul (hd.mul continuousOn_const)

set_option maxHeartbeats 1200000 in
-- Inverse Jacobians are formed at the two reference quadrature coordinates.
private theorem continuousOn_elementDivergence (hg : ContinuousOn g S)
    (hs : ∀ j ∈ S, IsCyclicStrictConvexQuadrilateral (g j))
    (hz : ∀ l, z l ∈ Icc (-1 : ℝ) 1) (a : Fin 2) (i : LP) (k : LV) :
    ContinuousOn (fun j => stokesBilinearQ2Q1DivergenceGauss (g j) a w z i k) S := by
  simp only [stokesBilinearQ2Q1DivergenceGauss, Matrix.of_apply, quadrilateralGaussRule_apply]
  apply ContinuousOn.neg
  apply continuousOn_finsetSum
  intro b _
  apply continuousOn_finsetSum
  intro c _
  let x : V := WithLp.toLp 2 ![z b, z c]
  have hx : x ∈ quadrilateralReferenceCell := by
    change ∀ i, (![z b, z c] : Fin 2 → ℝ) i ∈ Icc (-1 : ℝ) 1
    intro i
    fin_cases i
    · exact hz b
    · exact hz c
  let A (j : J) := quadrilateralJacobian (g j) x
  have hA : ContinuousOn A S := continuousOn_jacobian_family hg (continuousOn_const (c := x))
  have hi := continuousOn_matrixInv₂ hA fun j hj =>
    quadrilateralJacobian_det_ne_zero_of_convex_vertices (hs j hj) x hx
  have hgrad : ContinuousOn (fun j => eval x.ofLp (triangleGradientPolynomial
      (A j)⁻¹ (quadrilateralTensorPolynomial q2Axis k) a)) S := by
    simp only [triangleGradientPolynomial, map_sum, map_mul, eval_C]
    exact continuousOn_finsetSum _ fun r _ =>
      (((continuous_apply_apply a r).continuousOn).comp hi (mapsTo_univ _ _)).mul
        continuousOn_const
  have hd : ContinuousOn (fun j => |(A j).det|) S :=
    (continuous_matrix_det₂.comp_continuousOn' hA).abs
  exact (continuousOn_const (c := w b * w c)).mul
    (hd.mul (continuousOn_const.mul hgrad))

end Geometry

section AssembledRows

variable {J I ι κ : Type*} [TopologicalSpace J] [Finite I] [Finite ι] {S : Set J}
  {D : J → Opens V} (M : ∀ j, PoissonConvexQuadrilateralMesh (D j) I)
  [∀ j, IsFiniteMeasure (volume.restrict (D j : Set V))]
  (pnode : ∀ j, ι ≃ (M j).q1Assembly.nodes)
  (vnode : ∀ j, κ ↪ (M j).q2Assembly.nodes)
  (π : I → LP → ι) (adjacent : I → κ → LV → Prop)

local notation "ψ" => fun j i => stokesQuadrilateralQ1NodalPressure (M j) (pnode j i)
local notation "φ" => fun (j : J) (a : Fin 2) (k : κ) =>
  (PiLp.single 2 a (stokesQuadrilateralQ2NodalVelocity (M j) (vnode j k)) :
    StokesVelocity (D j))

variable {n : ℕ} {w z : Fin n → ℝ}
  (hQ : Quadrature.IsExactOnMeasure μL w z 3) (hz : ∀ l, z l ∈ Icc (-1 : ℝ) 1)
  (hvertex : ∀ e, ContinuousOn (fun j => (M j).vertex e) S)
  (hp : ∀ j e i, (M j).q1Assembly.nodeIndex e i = pnode j (π e i))
  (hv : ∀ j e k r, vnode j k = (M j).q2Assembly.nodeIndex e r ↔ adjacent e k r)

private theorem scatter_entry {α β α' β' : Type*} [Fintype α] [Fintype β]
    [DecidableEq α'] [DecidableEq β']
    (p : α → α') (v : β → β') (A : Matrix α β ℝ) (i : α') (k : β') :
    (connectivity p * A * (connectivity v)ᵀ : Matrix α' β' ℝ) i k =
      ∑ r, (∑ l, (if i = p l then 1 else 0) * A l r) * (if k = v r then 1 else 0) := by
  simp only [Matrix.mul_apply, transpose_apply, connectivity_apply]

omit [TopologicalSpace J] [Finite ι] [∀ j, IsFiniteMeasure (volume.restrict (D j : Set V))] in
include hQ hz hp in
open Classical in
/-- Physical pressure mass in common nodal labels is the scatter sum of the local Gauss entries. -/
theorem stokesBilinearMacroelement_pressureMass_eq_gauss [Fintype I] (j : J) (i l : ι) :
    ⟪(ψ) j i, (ψ) j l⟫_ℝ =
      ∑ e : I, ∑ r : LP, (∑ t : LP, (if i = π e t then 1 else 0) *
          stokesBilinearQ1MassGauss ((M j).vertex e) w z t r) *
        (if l = π e r then 1 else 0) := by
  let : Fintype (M j).q1Assembly.nodes := Fintype.ofFinite _
  change stokesPressureMass (stokesQuadrilateralQ1NodalPressure (M j))
    (pnode j i) (pnode j l) = _
  rw [stokesBilinearQuadrilateralMappedPressureMassAssembly (M j) hQ hz, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun e _ => ?_
  refine (scatter_entry ((M j).q1Assembly.nodeIndex e) ((M j).q1Assembly.nodeIndex e)
    (stokesBilinearQ1MassGauss ((M j).vertex e) w z) (pnode j i) (pnode j l)).trans ?_
  simp only [hp, Equiv.apply_eq_iff_eq]

omit [Finite ι] [∀ j, IsFiniteMeasure (volume.restrict (D j : Set V))] in
include hQ hz hvertex hp in
/-- The actual physical pressure mass entries vary continuously for fixed pressure incidence. -/
theorem stokesBilinearMacroelement_continuousOn_pressureMass (i l : ι) :
    ContinuousOn (fun j => ⟪(ψ) j i, (ψ) j l⟫_ℝ) S := by
  classical
  let : Fintype I := Fintype.ofFinite I
  have he (j : J) := stokesBilinearMacroelement_pressureMass_eq_gauss M pnode π hQ hz hp j i l
  simp_rw [he]
  refine continuousOn_finsetSum _ fun e _ => continuousOn_finsetSum _ fun r _ => ?_
  exact (continuousOn_finsetSum _ fun t _ =>
    continuousOn_const.mul (continuousOn_elementMass w z (hvertex e) t r)).mul continuousOn_const

include hQ hz hvertex hp in
/-- The actual physical pressure means vary continuously for fixed pressure incidence. -/
theorem stokesBilinearMacroelement_continuousOn_pressureMean (i : ι) :
    ContinuousOn (fun j => ⟪stokesConstantPressure (D j), (ψ) j i⟫_ℝ) S := by
  let : Fintype ι := Fintype.ofFinite ι
  have he (j : J) : ⟪stokesConstantPressure (D j), (ψ) j i⟫_ℝ = ∑ l, ⟪(ψ) j i, (ψ) j l⟫_ℝ := by
    let : Fintype (M j).q1Assembly.nodes := Fintype.ofFinite _
    rw [stokesQuadrilateralQ1NodalPressure_mean_eq_mass_row]
    exact ((pnode j).sum_comp (fun l =>
      stokesPressureMass (stokesQuadrilateralQ1NodalPressure (M j)) (pnode j i) l)).symm
  simp_rw [he]
  exact continuousOn_finsetSum _ fun l _ =>
    stokesBilinearMacroelement_continuousOn_pressureMass M pnode π hQ hz hvertex hp i l

omit [TopologicalSpace J] [Finite ι] [∀ j, IsFiniteMeasure (volume.restrict (D j : Set V))] in
include hQ hz hp hv in
open Classical in
/-- The physical pairing is the negative of the assembled signed component Gauss entries. -/
theorem stokesBilinearMacroelement_pressureDivergence_eq_gauss [Fintype I]
    (j : J) (a : Fin 2) (i : ι) (k : κ) :
    stokesPressureForm (D j) ((ψ) j i) ((φ) j a k) =
      -(∑ e : I, ∑ r : LV, (∑ t : LP, (if i = π e t then 1 else 0) *
          stokesBilinearQ2Q1DivergenceGauss ((M j).vertex e) a w z t r) *
        (if adjacent e k r then 1 else 0)) := by
  let : Fintype (M j).q1Assembly.nodes := Fintype.ofFinite _
  let : Fintype (M j).q2Assembly.nodes := Fintype.ofFinite _
  have h := congrArg (fun A : Matrix (M j).q1Assembly.nodes (M j).q2Assembly.nodes ℝ =>
    A (pnode j i) (vnode j k))
    (stokesBilinearQuadrilateralMappedBasisAssembly (M j) a hQ hz)
  change -stokesPressureForm (D j) ((ψ) j i) ((φ) j a k) = _ at h
  have hh := congrArg Neg.neg h
  rw [neg_neg, Matrix.sum_apply] at hh
  refine hh.trans (congrArg Neg.neg (Finset.sum_congr rfl fun e _ => ?_))
  refine (scatter_entry ((M j).q1Assembly.nodeIndex e) ((M j).q2Assembly.nodeIndex e)
    (stokesBilinearQ2Q1DivergenceGauss ((M j).vertex e) a w z)
    (pnode j i) (vnode j k)).trans ?_
  simp only [hp, Equiv.apply_eq_iff_eq, hv]

omit [Finite ι] [∀ j, IsFiniteMeasure (volume.restrict (D j : Set V))] in
include hQ hz hvertex hp hv in
/-- The physical pressure/velocity pairing entries vary continuously for fixed incidences
of the pressure and free velocity nodes. -/
theorem stokesBilinearMacroelement_continuousOn_pressureDivergence (a : Fin 2) (i : ι) (k : κ) :
    ContinuousOn (fun j => stokesPressureForm (D j) ((ψ) j i) ((φ) j a k)) S := by
  classical
  let : Fintype I := Fintype.ofFinite I
  have he (j : J) := stokesBilinearMacroelement_pressureDivergence_eq_gauss
    M pnode vnode π adjacent hQ hz hp hv j a i k
  simp_rw [he]
  refine (continuousOn_finsetSum _ fun e _ => continuousOn_finsetSum _ fun r _ => ?_).neg
  exact (continuousOn_finsetSum _ fun t _ => continuousOn_const.mul
    (continuousOn_elementDivergence w z (hvertex e) (fun j _ => (M j).strictConvex e)
      hz a t r)).mul continuousOn_const

end AssembledRows

section AssembledEnergy

open scoped Gradient

variable {J I κ : Type*} [TopologicalSpace J] [Finite I]
  {S : Set J} (hS : IsCompact S) {D : J → Opens V}
  (M : ∀ j, PoissonConvexQuadrilateralMesh (D j) I)
  (vnode : ∀ j, κ ↪ (M j).q2Assembly.nodes)
  (adjacent : I → κ → LV → Prop)
  (hvertex : ∀ e, ContinuousOn (fun j => (M j).vertex e) S)
  (hv : ∀ j e k r, vnode j k = (M j).q2Assembly.nodeIndex e r ↔ adjacent e k r)

open Classical in
/-- The reference restriction of a labeled velocity hat from its local node incidence. -/
def stokesBilinearMacroelement_referenceVelocity (e : I) (k : κ) (x : V) : ℝ :=
  ∑ r : LV, (if adjacent e k r then 1 else 0) *
    TensorLagrange.shape q2Axis r (fun a => x a)

omit [Finite I] in
private theorem referenceVelocity_contDiff (e : I) (k : κ) :
    ContDiff ℝ 1 (stokesBilinearMacroelement_referenceVelocity adjacent e k) :=
  ContDiff.sum fun r _ => contDiff_const.mul (referenceTensorShape_contDiff q2Axis r 1)

local notation "G₂" => PoissonRectangleNodalGrid.evenlySpaced (k := 2) (by decide)
local notation "rev₂" => PoissonRectangleNodalGrid.evenlySpaced_axis_rev (k := 2) (by decide)
private def velocityData (j : J) (k : κ) : V → ℝ :=
  (M j).q2Assembly.nodeData (Pi.basisFun ℝ (M j).q2Assembly.nodes (vnode j k))

omit [TopologicalSpace J] in
include hv in
private theorem referenceInterpolate_eq_referenceVelocity (j : J) (e : I) (k : κ) :
    (M j).referenceInterpolate G₂ e (velocityData M vnode j k) =
      stokesBilinearMacroelement_referenceVelocity adjacent e k := by
  classical
  funext x
  simp only [PoissonConvexQuadrilateralMesh.referenceInterpolate, poissonReferenceTensor,
    nodalInterp_apply, Function.comp_apply, stokesBilinearMacroelement_referenceVelocity]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hh : (velocityData M vnode j k) ((M j).node G₂ e r) = if adjacent e k r then 1 else 0 := by
    change (velocityData M vnode j k) (↑((M j).q2Assembly.nodeIndex e r) : V) = _
    rw [velocityData, (M j).q2Assembly.nodeData_at]
    simp only [Pi.basisFun_apply, Pi.single_apply]
    exact if_congr (eq_comm.trans (hv j e k r)) rfl rfl
  change _ • velocityData M vnode j k ((M j).node G₂ e r) = _
  rw [hh, PoissonRectangleNodalGrid.evenlySpaced_two_axis, smul_eq_mul, mul_comm]

private def geometryEnergy (g : J → Fin 4 → V) (u v : V → ℝ) (p : J × V) : ℝ :=
  let A := quadrilateralJacobian (g p.1) p.2
  |A.det| * ⟪A⁻¹.toEuclideanLin (gradient u p.2), A⁻¹.toEuclideanLin (gradient v p.2)⟫_ℝ

set_option maxHeartbeats 1200000 in
-- Joint continuity is on the compact product with the closed reference cell.
private theorem continuousOn_geometryEnergy {g : J → Fin 4 → V} (hg : ContinuousOn g S)
    (hgeom : ∀ j ∈ S, IsCyclicStrictConvexQuadrilateral (g j)) {u v : V → ℝ}
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) :
    ContinuousOn (geometryEnergy g u v) (S ×ˢ quadrilateralReferenceCell) := by
  let A (p : J × V) := quadrilateralJacobian (g p.1) p.2
  have hmaps : MapsTo (Prod.fst : J × V → J) (S ×ˢ quadrilateralReferenceCell) S :=
    fun _ hp => hp.1
  have hg₁ : ContinuousOn (fun p : J × V => g p.1)
      (S ×ˢ quadrilateralReferenceCell) := hg.comp' continuous_fst.continuousOn hmaps
  have hA : ContinuousOn A (S ×ˢ quadrilateralReferenceCell) :=
    continuousOn_jacobian_family hg₁ continuous_snd.continuousOn
  have hi := continuousOn_matrixInv₂ hA fun p hp =>
    quadrilateralJacobian_det_ne_zero_of_convex_vertices (hgeom p.1 hp.1) p.2 hp.2
  have hgrad (f : V → ℝ) (hf : ContDiff ℝ 1 f) (a : Fin 2) :
      ContinuousOn (fun p => ((A p)⁻¹.toEuclideanLin (gradient f p.2)) a)
        (S ×ˢ quadrilateralReferenceCell) := by
    simp only [Matrix.toEuclideanLin_apply, PiLp.toLp_apply, mulVec, dotProduct]
    exact continuousOn_finsetSum _ fun r _ =>
      (((continuous_apply_apply a r).continuousOn).comp hi (mapsTo_univ _ _)).mul
        (((EuclideanSpace.proj r).continuous.comp ((continuous_gradient hf).comp
          continuous_snd)).continuousOn)
  change ContinuousOn (fun p : J × V =>
    |(A p).det| * ⟪(A p)⁻¹.toEuclideanLin (gradient u p.2),
      (A p)⁻¹.toEuclideanLin (gradient v p.2)⟫_ℝ) _
  simp only [EuclideanSpace.real_inner_eq_sum]
  exact (continuous_matrix_det₂.comp_continuousOn' hA).abs.mul
    (continuousOn_finsetSum (Finset.univ : Finset (Fin 2)) fun a _ =>
      (hgrad u hu a).mul (hgrad v hv a))

variable [FirstCountableTopology J]

include hS in
private theorem continuousOn_integral_reference {F : J × V → ℝ}
    (hF : ContinuousOn F (S ×ˢ quadrilateralReferenceCell)) :
    ContinuousOn (fun j => ∫ x in quadrilateralReferenceCell, F (j, x)) S := by
  have hK := isCompact_quadrilateralReferenceCell
  let μ := volume.restrict quadrilateralReferenceCell
  let : IsFiniteMeasure μ :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
  obtain ⟨C, hC⟩ := (hS.prod hK).bddAbove_image hF.norm
  intro j hj
  apply tendsto_integral_filter_of_norm_le_const
  · filter_upwards [self_mem_nhdsWithin] with y hy
    have hf : ContinuousOn (fun x => F (y, x)) quadrilateralReferenceCell :=
      hF.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hx => ⟨hy, hx⟩)
    exact (hf.integrableOn_compact hK).aestronglyMeasurable
  · refine ⟨C, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with y hy
    filter_upwards [ae_restrict_mem hK.isClosed.measurableSet] with x hx
    exact hC ⟨(y, x), ⟨hy, hx⟩, rfl⟩
  · filter_upwards [ae_restrict_mem hK.isClosed.measurableSet] with x hx
    exact hF.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun _ hy => ⟨hy, hx⟩) j hj

omit [TopologicalSpace J] [FirstCountableTopology J] in
include hv in
/-- The physical gradient pairing of two velocity hats is its reference-cell scatter integral. -/
theorem stokesBilinearMacroelement_velocityEnergy_eq_reference [Fintype I]
    (j : J) (k l : κ) :
    Elliptic.dirichletForm (D j)
      (stokesQuadrilateralQ2NodalVelocity (M j) (vnode j k))
      (stokesQuadrilateralQ2NodalVelocity (M j) (vnode j l)) =
      ∑ e, ∫ x in quadrilateralReferenceCell,
        |(quadrilateralJacobian ((M j).vertex e) x).det| *
          ⟪(quadrilateralJacobian ((M j).vertex e) x)⁻¹.toEuclideanLin
              (gradient (stokesBilinearMacroelement_referenceVelocity adjacent e k) x),
            (quadrilateralJacobian ((M j).vertex e) x)⁻¹.toEuclideanLin
              (gradient (stokesBilinearMacroelement_referenceVelocity adjacent e l) x)⟫_ℝ := by
  have hf (r : κ) : fn (stokesQuadrilateralQ2NodalVelocity (M j) (vnode j r))
      =ᵐ[volume.restrict (D j : Set V)] (M j).q2Assembly.interpolate (velocityData M vnode j r) :=
    (M j).q2Assembly.fn_sobolevInterpolate (by decide) 2 _
  rw [(M j).quadrilateralMappedShapeStiffness G₂ rev₂ _ _ (hf k) (hf l)]
  simp only [referenceInterpolate_eq_referenceVelocity M vnode adjacent hv]

include hS hvertex hv in
/-- The actual mapped velocity energies vary continuously on a compact family
of strictly convex geometries with fixed free-node incidence. -/
theorem stokesBilinearMacroelement_continuousOn_velocityEnergy (k l : κ) :
    ContinuousOn (fun j => Elliptic.dirichletForm (D j)
      (stokesQuadrilateralQ2NodalVelocity (M j) (vnode j k))
      (stokesQuadrilateralQ2NodalVelocity (M j) (vnode j l))) S := by
  let : Fintype I := Fintype.ofFinite I
  have he (j : J) := stokesBilinearMacroelement_velocityEnergy_eq_reference
    M vnode adjacent hv j k l
  simp_rw [he]
  refine continuousOn_finsetSum _ fun e _ => ?_
  exact continuousOn_integral_reference hS
    (continuousOn_geometryEnergy (hvertex e) (fun j _ => (M j).strictConvex e)
      (referenceVelocity_contDiff adjacent e k) (referenceVelocity_contDiff adjacent e l))

end AssembledEnergy

section PhysicalTest

/-- An exact two-node tensor rule can use nodes in the closed reference interval. -/
theorem exists_stokesMacroelement_twoPointLegendreRule :
    ∃ w z : Fin 2 → ℝ,
      Quadrature.IsExactOnMeasure μL w z 3 ∧
      ∀ l, z l ∈ Icc (-1 : ℝ) 1 := by
  let weight := OrthogonalPolynomial.isWeight_legendreMeasure
  obtain ⟨z, w, hzinj, hw, h⟩ := Quadrature.exists_gauss weight 2
  have hQ : Quadrature.IsExactOnMeasure μL w z 3 :=
    fun p hp => h p (hp.trans_lt (by norm_num))
  refine ⟨w, z, hQ, fun l => ?_⟩
  let P : Polynomial ℝ := (Polynomial.X - Polynomial.C (z l.rev)) ^ 2
  have hP (t : ℝ) : P.eval t = (t - z l.rev) ^ 2 := by
    simp [P]
  have hne : ∀ a : Fin 2, a ≠ a.rev := by decide
  have hother : ∀ a b : Fin 2, a ≠ b → a = b.rev := by decide
  refine Quadrature.mem_Icc_of_isExactOnMeasure OrthogonalPolynomial.legendreMeasure_compl_Icc
    weight.integrable_eval hQ (P := P) ?_ (fun t _ => (hP t).symm ▸ sq_nonneg _) ?_ ?_
  · simp [P, Polynomial.natDegree_pow]
  · intro i hi
    rw [hother i l hi, hP, sub_self, zero_pow (by decide : 2 ≠ 0)]
  · rw [hP]
    exact mul_pos (hw l) (sq_pos_of_ne_zero (sub_ne_zero.mpr (hzinj.ne (hne l))))

variable {J I ι κ : Type*} [TopologicalSpace J] [T2Space J] [FirstCountableTopology J]
  [Finite I] [Finite ι] [Finite κ] {S : Set J}
  {D : J → Opens V} (M : ∀ j, PoissonConvexQuadrilateralMesh (D j) I)
  [∀ j, IsFiniteMeasure (volume.restrict (D j : Set V))]
  (pnode : ∀ j, ι ≃ (M j).q1Assembly.nodes)
  (vnode : ∀ j, κ ↪ (M j).q2Assembly.nodes)
  (π : I → LP → ι) (adjacent : I → κ → LV → Prop)

set_option maxHeartbeats 1200000 in
-- Basis values live in different Sobolev and volume spaces at each parameter.
/-- **Lemma 3.7** of [elman2014finite] for compact normalized families of
fitted strictly convex bilinear quadrilateral patches with fixed labeled incidence.
The actual nodal bases are used for continuous $Q_1$ pressure and selected
$Q_2$ velocity nodes. For an enclosed patch use the free velocity nodes.
Pointwise macroelement stability on the compact family gives a common
physical velocity test with the pressure norm and the gradient norm. -/
theorem stokesBilinearMacroelement_uniform_localDivergenceTest (hS : IsCompact S)
    (hvertex : ∀ e, ContinuousOn (fun j => (M j).vertex e) S)
    (hp : ∀ j e i, (M j).q1Assembly.nodeIndex e i = pnode j (π e i))
    (hv : ∀ j e k r, vnode j k = (M j).q2Assembly.nodeIndex e r ↔ adjacent e k r)
    (X : ∀ j, Submodule ℝ (StokesVelocity (D j)))
    (Q : ∀ j, Submodule ℝ (StokesPressure (D j)))
    (velocity : ∀ j, Module.Basis (Fin 2 × κ) ℝ (X j))
    (pressure : ∀ j, Module.Basis ι ℝ (Q j))
    (hpressure : ∀ j i, (pressure j i : StokesPressure (D j)) =
      stokesQuadrilateralQ1NodalPressure (M j) (pnode j i))
    (hvelocity : ∀ j a k, (velocity j (a, k) : StokesVelocity (D j)) =
      PiLp.single 2 a (stokesQuadrilateralQ2NodalVelocity (M j) (vnode j k)))
    (hstable : ∀ j ∈ S, macroelementStability (D j) (X j) (Q j)) :
    ∃ β > 0, ∀ j ∈ S, ∀ q : ↥(Q j ⊓ stokesMeanZeroPressure (D j)), ∃ v : X j,
      stokesVelocityGradientNorm (v : StokesVelocity (D j)) ≤ ‖q‖ ∧
      β * ‖q‖ ^ 2 ≤ stokesPressureForm (D j) (q : StokesPressure (D j)) v := by
  obtain ⟨w, z, hQ, hz⟩ := exists_stokesMacroelement_twoPointLegendreRule
  refine macroelementStability_uniform_localDivergenceTest_of_compact_matrices
    D X Q velocity pressure S hS hstable ?_ ?_ ?_ ?_
  · intro i
    simpa only [hpressure] using
      stokesBilinearMacroelement_continuousOn_pressureMean M pnode π hQ hz hvertex hp i
  · rintro i ⟨a, k⟩
    simpa only [hpressure, hvelocity] using
      stokesBilinearMacroelement_continuousOn_pressureDivergence
        M pnode vnode π adjacent hQ hz hvertex hp hv a i k
  · intro i l
    simpa only [hpressure] using
      stokesBilinearMacroelement_continuousOn_pressureMass M pnode π hQ hz hvertex hp i l
  · rintro ⟨a, k⟩ ⟨b, l⟩
    simp only [hvelocity, stokesVelocityForm_single]
    by_cases hab : a = b
    · simpa only [ite_eq_left hab] using
        stokesBilinearMacroelement_continuousOn_velocityEnergy hS M vnode adjacent hvertex hv k l
    · simpa only [ite_eq_right hab] using (continuousOn_const (c := (0 : ℝ)) (s := S))

end PhysicalTest

end
end ElmanSilvesterWathen.Chapter03
