/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter01.QuadrilateralNodalAssembly
import NumlibSurface.ElmanSilvesterWathen.Chapter01.ConformingNodalMassMatrix
import Numlib.NumericalAnalysis.FiniteElement.Interpolation.NodalInverse
import Numlib.NumericalAnalysis.FiniteElement.Assembly.NodalMass
import Numlib.NumericalAnalysis.FiniteElement.Assembly.NodalMassAssembly
import Numlib.Analysis.Calculus.VectorField.Gradient
import NumlibSurface.ElmanSilvesterWathen.Chapter01.PlanarStiffness

/-!
# Elman, Silvester and Wathen, Chapter 1: Uniform matrix bounds for mapped quadrilateral elements

Uniform bounds on the scaled Jacobian determinant and inverse give the reference-mass comparison and
the inverse estimate in the weak Dirichlet form. Together with homogeneous Poincaré coercivity,
these imply the Rayleigh and condition-number bounds of Theorem 1.33 of [elman2014finite] for mapped
Q₁ meshes and of Remark 1.34 for higher fixed tensor orders with symmetric nodes.

## Deviations from the source

* The mapped shape regularity and quasi-uniformity hypotheses are expressed by explicit scaled
  Jacobian bounds throughout each cell. The free space imposes homogeneous conditions on the entire
  boundary.
-/

namespace ElmanSilvesterWathen.Chapter01

open Approximation EuclideanSpace Filter Matrix MeasureTheory Metric Set
open SobolevMultiIndex TopologicalSpace
open scoped ContDiff ENNReal Gradient InnerProductSpace Matrix

noncomputable section

local notation "V" => FlowSpace 2
local notation "H[" Ω "]" => SobolevEuclidean 2 1 2 Ω
local notation "μ[" Ω "]" => volume.restrict (Ω : Set V)

private def refCell : Opens V := ⟨interior quadrilateralReferenceCell, isOpen_interior⟩

private theorem closure_refCell : closure (refCell : Set V) = quadrilateralReferenceCell :=
  (convex_quadrilateralReferenceCell.closure_interior_eq_closure_of_nonempty_interior
    nonempty_interior_quadrilateralReferenceCell).trans
      isCompact_quadrilateralReferenceCell.isClosed.closure_eq

private theorem volume_restrict_refCell : μ[refCell] = μ[quadrilateralReferenceCell] :=
  volume_restrict_quadrilateralReferenceInterior

private theorem volume_reference_pos :
    0 < (volume (quadrilateralReferenceCell : Set V)).toReal := by
  have hb : (Set.Nonempty (refCell : Set V)) := nonempty_interior_quadrilateralReferenceCell
  have hpos : 0 < volume (refCell : Set V) := refCell.isOpen.measure_pos volume hb
  have he := congrArg (fun μ : Measure V => μ Set.univ) volume_restrict_refCell
  simp only [Measure.restrict_apply_univ] at he
  rw [← he]
  exact ENNReal.toReal_pos hpos.ne' ((isCompact_quadrilateralReferenceCell.isBounded.subset
    interior_subset).measure_lt_top.ne)

private def referenceShape {k : ℕ} (G : PoissonRectangleNodalGrid k)
    (j : Fin 2 → Fin (k + 1)) (x : V) : ℝ := TensorLagrange.shape G.axis j (fun i => x i)

private def referenceExpansion {k : ℕ} (G : PoissonRectangleNodalGrid k)
    (a : (Fin 2 → Fin (k + 1)) → ℝ) (x : V) : ℝ := ∑ j, a j * referenceShape G j x

private theorem referenceShape_contDiff {k : ℕ} (G : PoissonRectangleNodalGrid k)
    (j : Fin 2 → Fin (k + 1)) : ContDiff ℝ 1 (referenceShape G j) :=
  referenceTensorShape_contDiff G.axis j 1

private theorem referenceExpansion_contDiff {k : ℕ} (G : PoissonRectangleNodalGrid k)
    (a : (Fin 2 → Fin (k + 1)) → ℝ) : ContDiff ℝ 1 (referenceExpansion G a) :=
  ContDiff.sum fun j _ => contDiff_const.mul (referenceShape_contDiff G j)

private theorem referenceExpansion_mass {k : ℕ} (G : PoissonRectangleNodalGrid k) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ a : (Fin 2 → Fin (k + 1)) → ℝ,
      c * (∑ i, a i ^ 2) ≤ (∫ x in quadrilateralReferenceCell, referenceExpansion G a x ^ 2) ∧
      (∫ x in quadrilateralReferenceCell, referenceExpansion G a x ^ 2) ≤ C * ∑ i, a i ^ 2 := by
  let n := poissonReferenceTensorNode G.axis
  have hnodal : IsNodalBasis n (referenceShape G) := ⟨
    (TensorLagrange.isNodalBasis G.injective).eval_self,
    (TensorLagrange.isNodalBasis G.injective).eval_of_ne⟩
  have hpoint (j : Fin 2 → Fin (k + 1)) : n j ∈ closure (refCell : Set V) := by
    rw [closure_refCell]
    exact fun i => G.mem_interval (j i)
  have hb : Bornology.IsBounded (refCell : Set V) :=
    isCompact_quadrilateralReferenceCell.isBounded.subset interior_subset
  obtain ⟨c, C, hc, hC, h⟩ := FiniteElement.referenceNodalMass_bounds n (referenceShape G)
    hnodal hpoint (fun i => (referenceShape_contDiff G i).continuous)
    (fun i => (show MemSobolev (referenceShape G i) 1 2 refCell volume from
      (referenceShape_contDiff G i).memSobolev_of_isBounded hb 2).memLp)
  refine ⟨c, C, hc, hC, fun a => ?_⟩
  simpa only [volume_restrict_refCell, referenceExpansion] using h a

private theorem dirichletForm_self_eq_integral_gradient {Ω : Opens V} (u : H[Ω])
    {f : V → ℝ} (hf : ContDiff ℝ 1 f) (hu : fn u =ᵐ[μ[Ω]] f) :
    Elliptic.dirichletForm Ω u u = ∫ x in (Ω : Set V), ‖gradient f x‖ ^ 2 := by
  rw [poissonPlanarDirichletForm_eq_integral_gradient u u hf hf hu hu]
  simp only [real_inner_self_eq_norm_sq]

private theorem referenceExpansion_energy_le_mass {k : ℕ} (G : PoissonRectangleNodalGrid k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a : (Fin 2 → Fin (k + 1)) → ℝ,
      (∫ x in quadrilateralReferenceCell, ‖gradient (referenceExpansion G a) x‖ ^ 2) ≤
        C * ∫ x in quadrilateralReferenceCell, referenceExpansion G a x ^ 2 := by
  have hb : Bornology.IsBounded (refCell : Set V) :=
    isCompact_quadrilateralReferenceCell.isBounded.subset interior_subset
  obtain ⟨C, hC, hinv⟩ := FiniteElement.referenceNodalSpan_inverse (K := refCell)
    (referenceShape G) (fun j => (referenceShape_contDiff G j).memSobolev_of_isBounded hb 2)
  refine ⟨C ^ 2, sq_nonneg _, fun a => ?_⟩
  let g := referenceExpansion G a
  have hg : ContDiff ℝ 1 g := referenceExpansion_contDiff G a
  have hMg : MemSobolev g 1 2 refCell volume := hg.memSobolev_of_isBounded hb 2
  obtain ⟨u, hu⟩ := (hMg.memSobolevMultiIndex
    (b := (basisFun (Fin 2) ℝ).toBasis)).exists_sobolevMultiIndex
  have hn : gradNorm u ≤ C * ‖poissonVolumeValue u‖ := by
    have hp := hinv a
    change sobolevSeminorm g 1 2 refCell volume ≤
      ENNReal.ofReal C * sobolevSeminorm g 0 2 refCell volume at hp
    rw [← sobolevSeminorm_congr_ae (k := 1) hu, ← sobolevSeminorm_congr_ae (k := 0) hu] at hp
    have hf := (memSobolev_fn u).mono_order (by decide : (0 : ℕ∞) ≤ 1)
    have hbnd := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf.sobolevSeminorm_ne_top) hp
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC,
      SobolevEuclidean.sobolevSeminorm_fn_one_toReal_eq_gradNorm,
      SobolevEuclidean.sobolevSeminorm_fn_zero_toReal_eq_norm] at hbnd
  have h2 := pow_le_pow_left₀ (gradNorm_nonneg u) hn 2
  have hm : ‖poissonVolumeValue u‖ ^ 2 = ∫ x in (refCell : Set V), g x ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_eq_integral_mul]
    apply integral_congr_ae
    filter_upwards [hu] with x hx
    change fn u x * fn u x = _
    rw [hx, pow_two]
  rw [mul_pow, hm, ← Elliptic.dirichletForm_self_eq_gradNorm_sq,
    dirichletForm_self_eq_integral_gradient u hg hu] at h2
  simpa only [volume_restrict_refCell, g] using h2

private theorem integral_weighted_reference_bounds (v : Fin 4 → V) {f : V → ℝ}
    (hf : Continuous f) (hf₀ : ∀ x ∈ quadrilateralReferenceCell, 0 ≤ f x) {l L : ℝ}
    (hl : ∀ x ∈ quadrilateralReferenceCell, l ≤ |(quadrilateralJacobian v x).det|)
    (hL : ∀ x ∈ quadrilateralReferenceCell, |(quadrilateralJacobian v x).det| ≤ L) :
    l * (∫ x in quadrilateralReferenceCell, f x) ≤
      (∫ x in quadrilateralReferenceCell, |(quadrilateralJacobian v x).det| * f x) ∧
    (∫ x in quadrilateralReferenceCell, |(quadrilateralJacobian v x).det| * f x) ≤
      L * ∫ x in quadrilateralReferenceCell, f x := by
  have hd := continuous_quadrilateralJacobian_det v
  have ht := (hd.abs.mul hf).continuousOn.integrableOn_compact
    (μ := volume) isCompact_quadrilateralReferenceCell
  have hc := isCompact_quadrilateralReferenceCell.isClosed.measurableSet
  rw [← integral_const_mul, ← integral_const_mul]
  exact ⟨setIntegral_mono_on ((continuous_const.mul hf).continuousOn.integrableOn_compact
    isCompact_quadrilateralReferenceCell) ht hc
      (fun x hx => mul_le_mul_of_nonneg_right (hl x hx) (hf₀ x hx)),
    setIntegral_mono_on ht ((continuous_const.mul hf).continuousOn.integrableOn_compact
      isCompact_quadrilateralReferenceCell) hc
      (fun x hx => mul_le_mul_of_nonneg_right (hL x hx) (hf₀ x hx))⟩

private theorem quadrilateralVolume_bounds {v : Fin 4 → V}
    (hv : IsCyclicStrictConvexQuadrilateral v) {l L : ℝ}
    (hl : ∀ x ∈ quadrilateralReferenceCell, l ≤ |(quadrilateralJacobian v x).det|)
    (hL : ∀ x ∈ quadrilateralReferenceCell, |(quadrilateralJacobian v x).det| ≤ L) :
    l * (volume quadrilateralReferenceCell).toReal ≤
      (volume (quadrilateralOpenCell v : Set V)).toReal ∧
    (volume (quadrilateralOpenCell v : Set V)).toReal ≤
      L * (volume quadrilateralReferenceCell).toReal := by
  have he := quadrilateralElement_integral v (quadrilateralMap_injOn_of_convex_vertices hv)
    (fun _ => (1 : ℝ))
  have hb := integral_weighted_reference_bounds v (f := fun _ => (1 : ℝ))
    continuous_const (fun _ _ => zero_le_one) hl hL
  have hvol := congrArg (fun μ : Measure V => μ Set.univ) (volume_restrict_quadrilateralOpenCell hv)
  simp only [Measure.restrict_apply_univ] at hvol
  have hEq : (volume (quadrilateralCell v)).toReal =
      ∫ x in quadrilateralReferenceCell, |(quadrilateralJacobian v x).det| := by
    simpa only [setIntegral_const, Measure.real_def, smul_eq_mul, mul_one] using he
  rw [hvol, hEq]
  simpa only [setIntegral_const, Measure.real_def, smul_eq_mul, mul_one] using hb

namespace PoissonConvexQuadrilateralMesh

variable {Ω : Opens V} {I : Type*} {k : ℕ}
variable (M : PoissonConvexQuadrilateralMesh Ω I) (G : PoissonRectangleNodalGrid k)
variable (hrev : ∀ b, G.axis b.rev = -G.axis b) [Finite I]

omit [Finite I] in
private theorem referenceInterpolate_eq_expansion (i : I) (a : V → ℝ) :
    M.referenceInterpolate G i a = referenceExpansion G (fun j => a (M.node G i j)) := by
  funext x
  simp only [referenceInterpolate, poissonReferenceTensor, nodalInterp_apply, smul_eq_mul,
    Function.comp_apply, referenceExpansion, referenceShape, node, mul_comm]

include hrev in
private theorem interpolate_pullback (i : I) (a : V → ℝ) {x : V}
    (hx : x ∈ quadrilateralReferenceCell) :
    (M.assembly G hrev).interpolate a (quadrilateralElementMap (M.vertex i) x) =
      M.referenceInterpolate G i a x := by
  let F := quadrilateralElementMap (M.vertex i)
  have hcell : F x ∈ quadrilateralCell (M.vertex i) := ⟨x, hx, rfl⟩
  rw [M.referenceInterpolate_on_cell G hrev i a hcell, Function.comp_apply,
    quadrilateralReferenceCoords_leftInvOn (M.strictConvex i) hx]

include hrev in
private theorem cell_mass_integral (i : I) (a : V → ℝ) :
    (∫ x in (quadrilateralOpenCell (M.vertex i) : Set V), (M.assembly G hrev).interpolate a x ^ 2) =
      ∫ x in quadrilateralReferenceCell, |(quadrilateralJacobian (M.vertex i) x).det| *
        (M.referenceInterpolate G i a x) ^ 2 := by
  rw [volume_restrict_quadrilateralOpenCell (M.strictConvex i),
    quadrilateralElement_integral (M.vertex i)
      (quadrilateralMap_injOn_of_convex_vertices (M.strictConvex i))]
  refine setIntegral_congr_fun isCompact_quadrilateralReferenceCell.isClosed.measurableSet ?_
  intro x hx
  dsimp only
  rw [M.interpolate_pullback G hrev i a hx]

end PoissonConvexQuadrilateralMesh

namespace PoissonConvexQuadrilateralMesh

variable {Ω : Opens V} {I : Type*} {k : ℕ}
variable (M : PoissonConvexQuadrilateralMesh Ω I) (G : PoissonRectangleNodalGrid k)
variable (hrev : ∀ b, G.axis b.rev = -G.axis b) [Finite I]

private theorem cell_mass_compare (i : I) (a : V → ℝ) {l L : ℝ}
    (hl : ∀ x ∈ quadrilateralReferenceCell, l ≤ |(quadrilateralJacobian (M.vertex i) x).det|)
    (hL : ∀ x ∈ quadrilateralReferenceCell, |(quadrilateralJacobian (M.vertex i) x).det| ≤ L) :
    l * (∫ x in quadrilateralReferenceCell, (M.referenceInterpolate G i a x) ^ 2) ≤
      (∫ x in (quadrilateralOpenCell (M.vertex i) : Set V),
        (M.assembly G hrev).interpolate a x ^ 2) ∧
    (∫ x in (quadrilateralOpenCell (M.vertex i) : Set V), (M.assembly G hrev).interpolate a x ^ 2) ≤
      L * ∫ x in quadrilateralReferenceCell, (M.referenceInterpolate G i a x) ^ 2 := by
  rw [M.cell_mass_integral G hrev]
  have hc := ((referenceExpansion_contDiff G (fun j => a (M.node G i j))).continuous).pow 2
  rw [← M.referenceInterpolate_eq_expansion] at hc
  exact integral_weighted_reference_bounds (M.vertex i) hc (fun _ _ => sq_nonneg _) hl hL

private theorem integrable_squared_interpolate (a : V → ℝ) :
    Integrable (fun x => (M.assembly G hrev).interpolate a x ^ 2) μ[Ω] := by
  have h : MemLp ((M.assembly G hrev).interpolate a) 2 μ[Ω] :=
    ((M.assembly G hrev).interpolate_memSobolev (by decide) a 2).memLp
  have hm := h.integrable_mul h
  change Integrable (fun x => (M.assembly G hrev).interpolate a x *
    (M.assembly G hrev).interpolate a x) μ[Ω] at hm
  simpa only [pow_two] using hm

private theorem toReal_volume_planar_closedBall (x : V) {h : ℝ} (hh : 0 ≤ h) :
    (volume (closedBall x h)).toReal = Real.pi * h ^ 2 := by
  rw [EuclideanSpace.volume_closedBall_fin_two, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hh, ENNReal.toReal_ofReal Real.pi_pos.le, mul_comm]

open scoped Classical in
/-- The physical homogeneous mass matrix is comparable to $h^2 I$ for
uniformly scaled determinants and bounded nodal patch diameters. -/
theorem mappedQuadrilateralMass_bounds {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ {Ω : Opens V} {I : Type*} [Fintype I] (M : PoissonConvexQuadrilateralMesh Ω I)
        {h : ℝ}, 0 < h →
        (∀ i, diam (quadrilateralOpenCell (M.vertex i) : Set V) ≤ 2 * h) →
        (∀ i x, x ∈ quadrilateralReferenceCell →
          α * h ^ 2 ≤ |(quadrilateralJacobian (M.vertex i) x).det| ∧
            |(quadrilateralJacobian (M.vertex i) x).det| ≤ β * h ^ 2) →
        letI : Fintype (M.assembly G hrev).freeNodes := Fintype.ofFinite _
        ∀ a : (M.assembly G hrev).freeNodes → ℝ,
          let B := (M.assembly G hrev).basis (by decide)
          c * h ^ 2 * (a ⬝ᵥ a) ≤ a ⬝ᵥ (poissonHomogeneousMassMatrix B *ᵥ a) ∧
            a ⬝ᵥ (poissonHomogeneousMassMatrix B *ᵥ a) ≤ C * h ^ 2 * (a ⬝ᵥ a) := by
  obtain ⟨c, C, hc, hC, hRef⟩ := referenceExpansion_mass G
  let V₀ := (volume quadrilateralReferenceCell).toReal
  have hV₀ : 0 < V₀ := volume_reference_pos
  let lo := c * α / (β * V₀)
  let hi := max C 1 * β / (α * V₀)
  have hlo : 0 < lo := by dsimp [lo]; positivity
  have hhi : 0 < hi := by
    have hmax : 0 < max C 1 := zero_lt_one.trans_le (le_max_right _ _)
    dsimp [hi]
    positivity
  refine ⟨lo * (α * V₀), hi * (4 * Real.pi), by positivity, by positivity, ?_⟩
  intro Ω I _ M h hh hdiam hJ
  let _ : Fintype (M.assembly G hrev).freeNodes := Fintype.ofFinite _
  intro a B
  let A := M.assembly G hrev
  let P := M.partition
  let coeff := A.freeData a
  let f := A.interpolate coeff
  have hVol (i : I) : α * h ^ 2 * V₀ ≤ (volume (P.cell i : Set V)).toReal ∧
      (volume (P.cell i : Set V)).toReal ≤ β * h ^ 2 * V₀ :=
    quadrilateralVolume_bounds (M.strictConvex i)
      (fun x hx => (hJ i x hx).1) (fun x hx => (hJ i x hx).2)
  have hLoc (i : I) :
      lo * (volume (P.cell i : Set V)).toReal * (∑ j, coeff (A.node i j) ^ 2) ≤
          ∫ x in (P.cell i : Set V), f x ^ 2 ∧
        (∫ x in (P.cell i : Set V), f x ^ 2) ≤
          hi * (volume (P.cell i : Set V)).toReal * ∑ j, coeff (A.node i j) ^ 2 := by
    have hcmp := M.cell_mass_compare G hrev i coeff
      (fun x hx => (hJ i x hx).1) (fun x hx => (hJ i x hx).2)
    rw [M.referenceInterpolate_eq_expansion] at hcmp
    let s := ∑ j, coeff (A.node i j) ^ 2
    have hs : 0 ≤ s := Finset.sum_nonneg fun _ _ => sq_nonneg _
    obtain ⟨hloRef, hhiRef⟩ := hRef (fun j => coeff (A.node i j))
    constructor
    · calc
        _ ≤ lo * (β * h ^ 2 * V₀) * s :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hVol i).2 hlo.le) hs
        _ = α * h ^ 2 * (c * s) := by dsimp [lo]; field_simp
        _ ≤ _ := (mul_le_mul_of_nonneg_left hloRef (by positivity : 0 ≤ α * h ^ 2)).trans hcmp.1
    · calc
        _ ≤ β * h ^ 2 * (C * s) :=
          hcmp.2.trans (mul_le_mul_of_nonneg_left hhiRef (by positivity))
        _ ≤ β * h ^ 2 * (max C 1 * s) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (le_max_left _ _) hs) (by positivity)
        _ = hi * (α * h ^ 2 * V₀) * s := by dsimp [hi]; field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hVol i).1 hhi.le) hs
  have hBound : ∀ i, Bornology.IsBounded (P.cell i : Set V) :=
    fun i => P.bounded.subset (SetLike.coe_subset_coe.2 (P.cell_le i))
  have hcover (x : A.freeNodes) : ∃ i j, A.node i j = (x : V) := by
    obtain ⟨⟨i, j⟩, h⟩ := x.property.1
    exact ⟨i, j, h⟩
  have hball (x : A.freeNodes) : (volume (closedBall (x : V) (2 * h))).toReal ≤
      (4 * Real.pi) * h ^ 2 := by
    rw [toReal_volume_planar_closedBall _ (by positivity)]
    ring_nf
    rfl
  have h₀ := FiniteElement.nodalMass_bounds_of_local P.cell P.volume_restrict_eq_sum
    hBound P.cell_disjoint A.node A.node_injective A.node_mem hcover hlo.le hhi.le hdiam
    (fun i => (hVol i).1) hball a coeff f (A.freeData_at a) (A.freeData_eqOn_zero a)
    (M.integrable_squared_interpolate G hrev coeff) (fun i => (hLoc i).1) (fun i => (hLoc i).2)
  rw [poissonHomogeneousMassMatrix_quadratic B (A.freeExpansion (by decide))
    (A.basis_apply (by decide)) a f (A.freeExpansion_ae_eq (by decide) a)]
  have ha2 : a ⬝ᵥ a = ∑ z, a z ^ 2 := Finset.sum_congr rfl (fun _ _ => (pow_two _).symm)
  rw [ha2]
  constructor
  · convert h₀.1 using 1
    ring
  · convert h₀.2 using 1
    ring

end PoissonConvexQuadrilateralMesh

private theorem mapped_energy_compare (v : Fin 4 → V) {g : V → ℝ} (hg : ContDiff ℝ 1 g)
    {β γ h : ℝ} (hβ : 0 ≤ β) (hh : 0 < h)
    (hdet : ∀ x ∈ quadrilateralReferenceCell, |(quadrilateralJacobian v x).det| ≤ β * h ^ 2)
    (hInv : ∀ x ∈ quadrilateralReferenceCell,
      ‖(quadrilateralJacobian v x)⁻¹.toEuclideanLin.toContinuousLinearMap‖ ≤ γ / h) :
    (∫ x in quadrilateralReferenceCell, |(quadrilateralJacobian v x).det| *
      ⟪(quadrilateralJacobian v x)⁻¹.toEuclideanLin (gradient g x),
        (quadrilateralJacobian v x)⁻¹.toEuclideanLin (gradient g x)⟫_ℝ) ≤
      β * γ ^ 2 * ∫ x in quadrilateralReferenceCell, ‖gradient g x‖ ^ 2 := by
  have hCont : Continuous (fun x : V => β * γ ^ 2 * ‖gradient g x‖ ^ 2) :=
    continuous_const.mul ((continuous_gradient hg).norm.pow 2)
  have hC := hCont.continuousOn.integrableOn_compact (μ := volume)
    isCompact_quadrilateralReferenceCell
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (.of_forall fun x =>
    mul_nonneg (abs_nonneg _) real_inner_self_nonneg) hC ?_
  filter_upwards [ae_restrict_mem isCompact_quadrilateralReferenceCell.isClosed.measurableSet]
    with x hx
  let J := (quadrilateralJacobian v x)⁻¹.toEuclideanLin.toContinuousLinearMap
  have hNorm : ‖J (gradient g x)‖ ≤ (γ / h) * ‖gradient g x‖ :=
    (J.le_opNorm _).trans (mul_le_mul_of_nonneg_right (hInv x hx) (norm_nonneg _))
  change |(quadrilateralJacobian v x).det| * ⟪J (gradient g x), J (gradient g x)⟫_ℝ ≤
    β * γ ^ 2 * ‖gradient g x‖ ^ 2
  rw [real_inner_self_eq_norm_sq]
  calc
    _ ≤ (β * h ^ 2) * ((γ / h) * ‖gradient g x‖) ^ 2 :=
      mul_le_mul (hdet x hx) (pow_le_pow_left₀ (norm_nonneg _) hNorm 2)
        (sq_nonneg _) (by positivity)
    _ = _ := by field_simp [hh.ne']

namespace PoissonConvexQuadrilateralMesh

variable {k : ℕ} (G : PoissonRectangleNodalGrid k)
variable (hrev : ∀ b, G.axis b.rev = -G.axis b)

open scoped Classical in
/-- The weak gradient norm on the fitted mapped nodal space has the
inverse bound of order $h^{-1}$ under uniform scaled Jacobian bounds. -/
theorem mappedQuadrilateralInverse_bound {α β γ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) :
    ∃ K : ℝ, 0 < K ∧ ∀ {Ω : Opens V} {I : Type*} [Fintype I]
      (M : PoissonConvexQuadrilateralMesh Ω I) {h : ℝ}, 0 < h →
      (∀ i x, x ∈ quadrilateralReferenceCell →
        α * h ^ 2 ≤ |(quadrilateralJacobian (M.vertex i) x).det| ∧
          |(quadrilateralJacobian (M.vertex i) x).det| ≤ β * h ^ 2) →
      (∀ i x, x ∈ quadrilateralReferenceCell →
        ‖(quadrilateralJacobian (M.vertex i) x)⁻¹.toEuclideanLin.toContinuousLinearMap‖ ≤ γ / h) →
      ∀ a : (M.assembly G hrev).freeNodes → ℝ,
        let u := ((M.assembly G hrev).freeExpansion (by decide) a).val
        gradNorm u ^ 2 ≤ (K / h ^ 2) * ‖poissonVolumeValue u‖ ^ 2 := by
  obtain ⟨C, hC, hRef⟩ := referenceExpansion_energy_le_mass G
  let K := β * γ ^ 2 * max C 1 / α
  have hCmax : 0 < max C 1 := zero_lt_one.trans_le (le_max_right _ _)
  refine ⟨K, by dsimp [K]; positivity, ?_⟩
  intro Ω I _ M h hh hJ hInv a u
  let E := M.assembly G hrev
  let P := M.partition
  let c := E.freeData a
  let f := E.interpolate c
  have hrep : fn u =ᵐ[μ[Ω]] f := E.freeExpansion_ae_eq (by decide) a
  have hn : ‖poissonVolumeValue u‖ ^ 2 = ∫ x in (Ω : Set V), f x ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_eq_integral_mul]
    apply integral_congr_ae
    filter_upwards [hrep] with x hx
    change fn u x * fn u x = f x ^ 2
    rw [hx, pow_two]
  have hf := M.integrable_squared_interpolate G hrev c
  have hfSum :
      (∫ x in (Ω : Set V), f x ^ 2) = ∑ i, ∫ x in (P.cell i : Set V), f x ^ 2 := by
    have hμ := congrArg (fun μ : Measure V => ∫ x, f x ^ 2 ∂μ) P.volume_restrict_eq_sum
    exact hμ.trans (integral_finsetSum_measure (fun i _ =>
      hf.mono_measure (Measure.restrict_mono (P.cell_le i) le_rfl)))
  rw [← Elliptic.dirichletForm_self_eq_gradNorm_sq,
    M.quadrilateralMappedShapeStiffness G hrev u u hrep hrep, hn, hfSum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  let g := M.referenceInterpolate G i c
  have he := M.referenceInterpolate_eq_expansion G i c
  have hg : ContDiff ℝ 1 g := by
    rw [show g = referenceExpansion G (fun j => c (M.node G i j)) from he]
    exact referenceExpansion_contDiff G _
  have hRefi : (∫ x in quadrilateralReferenceCell, ‖gradient g x‖ ^ 2) ≤
      C * ∫ x in quadrilateralReferenceCell, g x ^ 2 := by
    rw [show g = referenceExpansion G (fun j => c (M.node G i j)) from he]
    exact hRef _
  have hg_nonneg : 0 ≤ ∫ x in quadrilateralReferenceCell, g x ^ 2 :=
    integral_nonneg (fun _ => sq_nonneg _)
  have hM := (M.cell_mass_compare G hrev i c
    (fun x hx => (hJ i x hx).1) (fun x hx => (hJ i x hx).2)).1
  calc
    _ ≤ β * γ ^ 2 * ∫ x in quadrilateralReferenceCell, ‖gradient g x‖ ^ 2 :=
      mapped_energy_compare (M.vertex i) hg hβ.le hh
        (fun x hx => (hJ i x hx).2) (hInv i)
    _ ≤ β * γ ^ 2 * (C * ∫ x in quadrilateralReferenceCell, g x ^ 2) :=
      mul_le_mul_of_nonneg_left hRefi (by positivity)
    _ ≤ β * γ ^ 2 * (max C 1 * ∫ x in quadrilateralReferenceCell, g x ^ 2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_max_left _ _) hg_nonneg)
        (by positivity)
    _ = (K / h ^ 2) * (α * h ^ 2 * ∫ x in quadrilateralReferenceCell, g x ^ 2) := by
      dsimp [K]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hM (by dsimp [K]; positivity)

end PoissonConvexQuadrilateralMesh

private theorem quadrilateralOpenCell_diam_le_of_sides {v : Fin 4 → V}
    (hv : IsCyclicStrictConvexQuadrilateral v) {h : ℝ} (hh : 0 ≤ h)
    (he : ∀ j, dist (v j) (v (j + 1)) ≤ h) :
    diam (quadrilateralOpenCell v : Set V) ≤ 2 * h := by
  rw [← diam_closure, closure_quadrilateralOpenCell hv, quadrilateralCell_eq_convexHull hv,
    convexHull_diam]
  apply diam_le_of_forall_dist_le (by positivity)
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
  have h₀₁ : dist (v 0) (v 1) ≤ 2 * h := (he 0).trans (by linarith)
  have h₁₂ : dist (v 1) (v 2) ≤ 2 * h := (he 1).trans (by linarith)
  have h₂₃ : dist (v 2) (v 3) ≤ 2 * h := (he 2).trans (by linarith)
  have h₃₀ : dist (v 3) (v 0) ≤ 2 * h := (he 3).trans (by linarith)
  have h₀₂ : dist (v 0) (v 2) ≤ 2 * h := (dist_triangle _ (v 1) _).trans (by
    have h := add_le_add (he 0) (he 1)
    exact h.trans_eq (by ring))
  have h₁₃ : dist (v 1) (v 3) ≤ 2 * h := (dist_triangle _ (v 2) _).trans (by
    have h := add_le_add (he 1) (he 2)
    exact h.trans_eq (by ring))
  fin_cases i <;> fin_cases j
  all_goals first
    | rw [dist_self]; positivity
    | exact h₀₁
    | exact h₀₂
    | exact h₃₀
    | exact h₁₂
    | exact h₁₃
    | exact h₂₃
    | rw [dist_comm]; exact h₀₁
    | rw [dist_comm]; exact h₀₂
    | rw [dist_comm]; exact h₃₀
    | rw [dist_comm]; exact h₁₂
    | rw [dist_comm]; exact h₁₃
    | rw [dist_comm]; exact h₂₃

private theorem mappedHomogeneousPoincare {Ω : Opens V} {R : ℝ} (hR : 0 ≤ R)
    (hΩ : (Ω : Set V) ⊆ Metric.ball 0 R) (u : SobolevEuclideanZero 2 1 2 Ω) :
    ‖poissonVolumeValue u.val‖ ≤ Real.sqrt (1 + (2 * R) ^ 2) * gradNorm u.val := by
  apply le_of_pow_le_pow_left₀ (n := 2) two_ne_zero
    (mul_nonneg (Real.sqrt_nonneg _) (gradNorm_nonneg _))
  have hu : ‖poissonVolumeValue u.val‖ ≤ ‖u.val‖ := norm_fnL_apply_le _
  have hp := Elliptic.norm_sq_le_dirichletForm_self hR hΩ u.property
  rw [Elliptic.dirichletForm_self_eq_gradNorm_sq] at hp
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  exact (pow_le_pow_left₀ (norm_nonneg _) hu 2).trans hp

open scoped Classical in
/-- **Theorem 1.33** and **Remark 1.34** of [elman2014finite] for
homogeneous conforming mapped quadrilateral meshes. Positive Rayleigh
bounds and the $O(h^{-2})$ Euclidean condition number hold uniformly
for each fixed symmetric tensor grid and domain. -/
theorem theorem_1_33_mappedQuadrilaterals {k : ℕ} (G : PoissonRectangleNodalGrid k)
    (hrev : ∀ b, G.axis b.rev = -G.axis b) {Ω : Opens V} {R α β γ : ℝ}
    (hR : 0 ≤ R) (hΩ : (Ω : Set V) ⊆ Metric.ball 0 R)
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ {I : Type*} [Fintype I]
      (M : PoissonConvexQuadrilateralMesh Ω I) {h : ℝ}, 0 < h →
      (∀ i j, dist (M.vertex i j) (M.vertex i (j + 1)) ≤ h) →
      (∀ i x, x ∈ quadrilateralReferenceCell →
        α * h ^ 2 ≤ |(quadrilateralJacobian (M.vertex i) x).det| ∧
          |(quadrilateralJacobian (M.vertex i) x).det| ≤ β * h ^ 2) →
      (∀ i x, x ∈ quadrilateralReferenceCell →
        ‖(quadrilateralJacobian (M.vertex i) x)⁻¹.toEuclideanLin.toContinuousLinearMap‖ ≤ γ / h) →
      Nonempty (M.assembly G hrev).freeNodes →
      letI : Fintype (M.assembly G hrev).freeNodes := Fintype.ofFinite _
      PlanarStiffnessBounds
        (poissonStiffness (poissonHomogeneousBasis ((M.assembly G hrev).basis (by decide))))
        c C h := by
  obtain ⟨c, C, hc, hC, hMass⟩ := PoissonConvexQuadrilateralMesh.mappedQuadrilateralMass_bounds
    G hrev hα hβ
  obtain ⟨K, hK, hInverse⟩ := PoissonConvexQuadrilateralMesh.mappedQuadrilateralInverse_bound
    G hrev hα hβ hγ
  let p := Real.sqrt (1 + (2 * R) ^ 2)
  have hp : 0 < p := Real.sqrt_pos.2 (by positivity)
  refine ⟨c / p ^ 2, K * C, by positivity, by positivity, ?_⟩
  intro I _ M h hh hEdge hJ hJinv hN
  let _ := hN
  let E := M.assembly G hrev
  let _ : Fintype E.freeNodes := Fintype.ofFinite _
  let B := E.basis (by decide)
  let φ := poissonHomogeneousBasis B
  let F := E.freeExpansion (by decide)
  have hP (u : SobolevEuclideanZero 2 1 2 Ω) :
      ‖poissonVolumeValue u.val‖ ≤ p * gradNorm u.val :=
    mappedHomogeneousPoincare hR hΩ u
  have hPD : (poissonStiffness φ).PosDef :=
    poissonStiffness_posDef_of_poincare φ p fun u => by
      obtain ⟨v, _, he⟩ := Submodule.mem_map.1 u.property
      rw [← he]
      exact hP v
  have hq (a : E.freeNodes → ℝ) :
      (c / p ^ 2) * h ^ 2 * (a ⬝ᵥ a) ≤ a ⬝ᵥ (poissonStiffness φ *ᵥ a) ∧
        a ⬝ᵥ (poissonStiffness φ *ᵥ a) ≤ (K * C) * (a ⬝ᵥ a) := by
    have he := poissonHomogeneousBasis_sum B F (E.basis_apply (by decide)) a
    rw [poissonStiffness_quadratic, he]
    have hm := hMass M hh
      (fun i => quadrilateralOpenCell_diam_le_of_sides (M.strictConvex i) hh.le (hEdge i)) hJ a
    change c * h ^ 2 * (a ⬝ᵥ a) ≤ a ⬝ᵥ (poissonHomogeneousMassMatrix B *ᵥ a) ∧
      a ⬝ᵥ (poissonHomogeneousMassMatrix B *ᵥ a) ≤ C * h ^ 2 * (a ⬝ᵥ a) at hm
    rw [poissonHomogeneousMassMatrix, poissonMassMatrix_quadratic, he] at hm
    have hi := hInverse M hh hJ hJinv a
    constructor
    · have hs := pow_le_pow_left₀ (norm_nonneg _) (hP (F a)) 2
      rw [mul_pow] at hs
      calc
        _ = (c * h ^ 2 * (a ⬝ᵥ a)) / p ^ 2 := by ring
        _ ≤ _ := (div_le_iff₀ (by positivity)).2 (by
          rw [mul_comm _ (p ^ 2)]
          exact hm.1.trans hs)
    · refine hi.trans ((mul_le_mul_of_nonneg_left hm.2 (by positivity)).trans_eq ?_)
      field_simp
  refine ⟨hPD, hq, (poissonMatrixConditionNumber_le_of_rayleigh hPD (by positivity)
    (by positivity) hq).trans_eq ?_⟩
  field_simp [hc.ne', hp.ne', hh.ne']

end
end ElmanSilvesterWathen.Chapter01
