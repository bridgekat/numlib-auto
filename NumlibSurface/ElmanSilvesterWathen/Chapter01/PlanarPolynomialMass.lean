/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.NumericalAnalysis.FiniteElement.Assembly.NodalMass
import Numlib.NumericalAnalysis.FiniteElement.Assembly.NodalMassAssembly
import NumlibSurface.ElmanSilvesterWathen.Chapter01.RectangularTensorAssembly
import NumlibSurface.ElmanSilvesterWathen.Chapter01.Section06
import NumlibSurface.ElmanSilvesterWathen.Chapter01.TriangularPolynomialError

/-!
# Elman, Silvester and Wathen, Chapter 1: Higher-order mass bounds on planar Poisson meshes

Affine transport of the fixed reference nodal basis supplies a mass bound on each cell. The sum uses
the volumes of the patches of physical nodes, including edge and interior nodes. Shape regularity
and quasi-uniformity then yield the two-sided quadratic-form bounds of Remark 1.32. This material
accompanies Chapter 1 of [elman2014finite].
-/

namespace ElmanSilvesterWathen.Chapter01

open Approximation EuclideanSpace Matrix MeasureTheory Metric Set SobolevMultiIndex
open TopologicalSpace
open scoped ContDiff ENNReal

noncomputable section

local notation "Plane" => FlowSpace 2
local notation "H[" D "]" => SobolevEuclidean 2 1 2 D

variable {D : Opens Plane} {k : ℕ}

private theorem disk_volume (c : Plane) {r : ℝ} (hr : 0 ≤ r) :
    (volume (closedBall c r)).toReal = Real.pi * r ^ 2 := by
  rw [EuclideanSpace.volume_closedBall_fin_two, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hr, ENNReal.toReal_ofReal Real.pi_pos.le]
  ring

private theorem volume_restrict_eq_cells {I : Type*} [Fintype I] (cell : I → Opens Plane)
    (hdisj : Pairwise (Function.onFun Disjoint (fun i => (cell i : Set Plane))))
    (hcover : (⋃ i, (cell i : Set Plane)) =ᵐ[volume] (D : Set Plane)) :
    volume.restrict (D : Set Plane) = ∑ i, volume.restrict (cell i : Set Plane) := by
  rw [Measure.restrict_congr_set hcover.symm,
    Measure.restrict_iUnion hdisj (fun i => (cell i).isOpen.measurableSet), Measure.sum_fintype]

private theorem massQuadratic_eq_integral {I : Type*} [Fintype I]
    {S : Submodule ℝ H[D]} (φ : Module.Basis I ℝ S) (a : I → ℝ)
    (v : Plane → ℝ)
    (hv : fn (φ.equivFun.symm a : H[D]) =ᵐ[volume.restrict (D : Set Plane)] v) :
    a ⬝ᵥ (poissonMassMatrix φ *ᵥ a) = ∫ x in (D : Set Plane), v x ^ 2 := by
  classical
  have hsum : (φ.equivFun.symm a : H[D]) = ∑ i, a i • (φ i : H[D]) := by
    change S.subtype (φ.equivFun.symm a) = _
    rw [φ.equivFun_symm_apply, map_sum]
    simp
  rw [poissonMassMatrix_quadratic, ← hsum, ← real_inner_self_eq_norm_sq,
    MeasureTheory.L2.inner_eq_integral_mul]
  apply integral_congr_ae
  filter_upwards [hv] with x hx
  change fn (φ.equivFun.symm a : H[D]) x * fn (φ.equivFun.symm a : H[D]) x = v x ^ 2
  rw [hx, pow_two]

private theorem integrable_sq_of_ae_rep (u : H[D]) {v : Plane → ℝ}
    (hv : fn u =ᵐ[volume.restrict (D : Set Plane)] v) :
    Integrable (fun x => v x ^ 2) (volume.restrict (D : Set Plane)) := by
  have hm := ((memSobolev_fn u).congr_ae hv).memLp
  have he : (fun x => v x ^ 2) = v * v := by
    funext x
    simp only [pow_two, Pi.mul_apply]
  rw [he]
  exact hm.integrable_mul hm

private theorem dot_self_eq_sum_sq {I : Type*} [Fintype I] (a : I → ℝ) :
    a ⬝ᵥ a = ∑ i, a i ^ 2 := by simp only [dotProduct, pow_two]

/-- At fixed degree the conforming triangular mass matrix has the
quasi-uniform $h^2$ bounds of Remark 1.32. -/
theorem quasiUniformMassBounds_pk (hk : 1 ≤ k) {θ ρ : ℝ} (hθ : 0 < θ)
    (hθ' : θ ≤ Real.pi / 3) (hρ : 0 < ρ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ {D : Opens Plane} (M : Triangulation D),
      (∀ i, θ ≤ poissonTriangleMinAngle (poissonTriangleSimplex M i)) →
      (∀ i, ρ * M.meshSize ≤ diam (M.K i)) →
      ∀ a : TriangleGlobalNode M (conformingTrianglePk M hk).node → ℝ,
      let Q := poissonMassMatrix (globalNodalBasis (conformingTrianglePk M hk))
      c * M.meshSize ^ 2 * (a ⬝ᵥ a) ≤ a ⬝ᵥ (Q *ᵥ a) ∧
        a ⬝ᵥ (Q *ᵥ a) ≤ C * M.meshSize ^ 2 * (a ⬝ᵥ a) := by
  classical
  let x := LagrangeElement.node k
  let φ := LagrangeElement.shape k
  have hvol : 0 < (volume (referenceTriangle : Set Plane)).toReal := by
    have hne : (referenceTriangle : Set Plane).Nonempty :=
      ⟨WithLp.toLp 2 ![(1 : ℝ) / 4, 1 / 4],
        closedBall_subset_referenceTriangle (mem_closedBall_self (by norm_num))⟩
    exact ENNReal.toReal_pos (referenceTriangle.isOpen.measure_pos volume hne).ne'
      isBounded_referenceTriangle.measure_lt_top.ne
  obtain ⟨c₀, C₀, hc₀, hC₀, hloc⟩ := FiniteElement.affineNodalMass_bounds x φ
    (LagrangeElement.isNodalBasis hk) (LagrangeElement.node_mem_closure hk)
    (fun i => (LagrangeElement.contDiff_shape k i).continuous)
    (fun i => by
      have hs : MemSobolev (φ i) 0 2 referenceTriangle volume :=
        ((LagrangeElement.contDiff_shape k i).of_le (by simp)).memSobolev_of_isBounded
          isBounded_referenceTriangle 2
      exact hs.memLp)
    hvol
  let volScale := Real.pi * (ρ * Real.sin θ / 32) ^ 2
  have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ (by linarith [Real.pi_pos])
  refine ⟨c₀ * volScale, (C₀ + 1) * Real.pi, by positivity, by positivity, ?_⟩
  intro D M ha hh a
  let E := conformingTrianglePk M hk
  let coeff := triangleNodalData E a
  let v := poissonPkInterpolant M hk coeff
  let f := M.polySpaceRep 2 v
  let B := globalNodalBasis E
  have hcoeff (i : TriangleGlobalNode M E.node) : coeff i.val = a i := by
    obtain ⟨⟨T, j⟩, h⟩ := i.property
    have hi : triangleGlobalNode M E.node T j = i := Subtype.ext h
    rw [← hi]
    exact triangleNodalData_apply_node E a T j
  have hzero : EqOn coeff 0 (TriangleGlobalNode M E.node : Set Plane)ᶜ := by
    intro y hy
    exact dite_eq_right hy
  have hB : B.equivFun.symm a = v := by
    change (globalSimplicialNodalSpaces E).symm a =
      (globalSimplicialNodalSpaces E).symm (fun i => coeff i.val)
    exact congrArg (globalSimplicialNodalSpaces E).symm (funext hcoeff).symm
  have hfun : fn v.val =ᵐ[volume.restrict (D : Set Plane)] f :=
    M.fn_ae_eq_polySpaceRep 2 v
  have hmass := massQuadratic_eq_integral B a f (hB.symm ▸ hfun)
  have hbound (i : M.elems) : Bornology.IsBounded (M.K i) :=
    M.isBounded.subset (M.K_subset i)
  have hmeasure := volume_restrict_eq_cells (D := D) M.Kopens M.pairwise_disjoint_K M.ae_eq_iUnion_K
  have hcell (i : M.elems) :
      volScale * M.meshSize ^ 2 ≤ (volume (M.K i)).toReal := by
    obtain ⟨z, hz⟩ := poissonTriangle_exists_closedBall M i hθ (ha i)
    have hfinit : (volume : Measure Plane) (M.K i) ≠ ⊤ :=
      ((hbound i).measure_lt_top (μ := volume)).ne
    have hv := ENNReal.toReal_mono hfinit (measure_mono hz)
    rw [disk_volume _ (by positivity)] at hv
    refine le_trans ?_ hv
    have hr : ρ * Real.sin θ / 32 * M.meshSize ≤ diam (M.K i) * Real.sin θ / 32 := by
      calc
        _ = (ρ * M.meshSize) * Real.sin θ / 32 := by ring
        _ ≤ _ := by gcongr; exact hh i
    calc
      _ = Real.pi * (ρ * Real.sin θ / 32 * M.meshSize) ^ 2 := by dsimp [volScale]; ring
      _ ≤ _ := by
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
          (by positivity [M.meshSize_nonneg]) hr 2) Real.pi_pos.le
  have hrep (i : M.elems) :
      (∫ y in (M.Kopens i : Set Plane), f y ^ 2) =
        ∫ y in (M.Kopens i : Set Plane), (∑ j, coeff (trianglePhysicalNode M x i j) *
          φ j ((M.linearPart i).symm (y - i.val 0))) ^ 2 := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (M.isOpen_K i).measurableSet] with y hy
    rw [show f y = _ from poissonPkInterpolant_eqOn_cell M hk coeff i (M.K_subset_closedK i hy)]
    simp [Triangulation.localInterp, nodalInterp_apply, smul_eq_mul, mul_comm,
      trianglePhysicalNode, x, φ]
  have hloc' (i : M.elems) :=
    hloc (M.linearPart i) (i.val 0) (M.Kopens i) (M.image_referenceTriangle i)
      (fun j => coeff (trianglePhysicalNode M x i j))
  have hg := FiniteElement.nodalMass_bounds_of_local M.Kopens hmeasure hbound M.pairwise_disjoint_K
    (trianglePhysicalNode M x)
    (fun i => fun j l hjl => (triangleGlobalNode_injective E i) (Subtype.ext hjl))
    (fun i j => by
      change trianglePhysicalNode M x i j ∈ closure (M.K i)
      rw [M.closure_K]
      exact M.node_mem_closedK x (LagrangeElement.node_mem_closure hk) i j)
    (fun i => by obtain ⟨⟨T,j⟩, hh⟩ := i.property; exact ⟨T,j,hh⟩)
    hc₀.le hC₀ M.diam_le_meshSize hcell
    (fun i => (disk_volume i.val M.meshSize_nonneg).le) a coeff f hcoeff hzero
    (integrable_sq_of_ae_rep _ hfun)
    (fun i => by rw [hrep i]; exact (hloc' i).1)
    (fun i => by rw [hrep i]; exact (hloc' i).2)
  change c₀ * volScale * M.meshSize ^ 2 * (a ⬝ᵥ a) ≤ a ⬝ᵥ (poissonMassMatrix B *ᵥ a) ∧
    a ⬝ᵥ (poissonMassMatrix B *ᵥ a) ≤ (C₀ + 1) * Real.pi * M.meshSize ^ 2 * (a ⬝ᵥ a)
  rw [hmass, dot_self_eq_sum_sq]
  refine ⟨?_, hg.2.trans ?_⟩
  · simpa only [mul_assoc] using hg.1
  · calc
      _ = C₀ * Real.pi * M.meshSize ^ 2 * ∑ i, a i ^ 2 := by ring
      _ ≤ _ := by gcongr; linarith

/-- An open rectangle has diameter at most twice its longest edge. -/
theorem poissonRectangle_diam_cell_le (T : PoissonRectangle) :
    diam (T.cell : Set Plane) ≤ 2 * T.size := by
  have hw : T.width ≤ T.size := le_max_left _ _
  have hh : T.height ≤ T.size := le_max_right _ _
  have hn : 0 ≤ T.size := T.width_pos.le.trans hw
  apply Metric.diam_le_of_forall_dist_le (by positivity)
  intro x hx y hy
  change x ∈ (EuclideanSpace.rect _ _ _ _ : Set Plane) at hx
  change y ∈ (EuclideanSpace.rect _ _ _ _ : Set Plane) at hy
  rw [EuclideanSpace.mem_rect] at hx hy
  have hx₀ : |x 0 - y 0| ≤ T.size := abs_le.mpr ⟨by linarith [hx.1, hy.2.1],
    by linarith [hx.2.1, hy.1]⟩
  have hx₁ : |x 1 - y 1| ≤ T.size := abs_le.mpr ⟨by linarith [hx.2.2.1, hy.2.2.2],
    by linarith [hx.2.2.2, hy.2.2.1]⟩
  rw [dist_eq_norm]
  have h := (EuclideanSpace.norm_le_abs_add_abs (x - y)).trans (add_le_add hx₀ hx₁)
  linarith

/-- A common aspect bound supplies an interior ball whose radius is a fixed fraction
of the longest rectangular edge. -/
theorem poissonRectangle_closedBall_subset_cell (T : PoissonRectangle) {β : ℝ} (hβ : 0 < β)
    (ha : T.aspect ≤ β) :
    closedBall T.center (T.size / (4 * β)) ⊆ (T.cell : Set Plane) := by
  have hw : T.width ≤ T.size := le_max_left _ _
  have hh : T.height ≤ T.size := le_max_right _ _
  have hs : 0 < T.size := T.width_pos.trans_le hw
  have hprod : T.size ^ 2 ≤ T.width * T.height * β := by
    rw [T.size_sq_eq_area_mul_aspect]
    exact mul_le_mul_of_nonneg_left ha (mul_nonneg T.width_pos.le T.height_pos.le)
  have hminW : T.size / β ≤ T.width := by
    apply (div_le_iff₀ hβ).2
    apply (mul_le_mul_iff_right₀ hs).mp
    calc
      _ = T.size ^ 2 := by ring
      _ ≤ _ := hprod.trans (by
        have h := mul_le_mul_of_nonneg_left hh (mul_nonneg T.width_pos.le hβ.le)
        nlinarith only [h])
  have hminH : T.size / β ≤ T.height := by
    apply (div_le_iff₀ hβ).2
    apply (mul_le_mul_iff_right₀ hs).mp
    calc
      _ = T.size ^ 2 := by ring
      _ ≤ _ := hprod.trans (by
        have h := mul_le_mul_of_nonneg_left hw (mul_nonneg T.height_pos.le hβ.le)
        nlinarith only [h])
  intro y hy
  have hy' : ‖y - T.center‖ ≤ T.size / (4 * β) := by
    simpa only [mem_closedBall, dist_eq_norm] using hy
  have hc (i : Fin 2) : |y i - T.center i| ≤ T.size / (4 * β) := by
    have hp := (PiLp.norm_apply_le (y - T.center) i).trans hy'
    simpa only [PiLp.sub_apply, Real.norm_eq_abs] using hp
  have hscale : T.size / (4 * β) = (T.size / β) / 4 := by ring
  have h₀ := abs_le.mp (hc 0)
  have h₁ := abs_le.mp (hc 1)
  have hw' := T.width_pos
  have hh' := T.height_pos
  rw [hscale] at h₀ h₁
  change y ∈ (EuclideanSpace.rect _ _ _ _ : Set Plane)
  rw [EuclideanSpace.mem_rect]
  exact ⟨by linarith [h₀.1], by linarith [h₀.2],
    by linarith [h₁.1], by linarith [h₁.2]⟩

section Rectangles

attribute [local instance] PoissonRectangleQ1Mesh.tensorNodeFintype

variable {I : Type*} [Finite I] (M : PoissonRectangleQ1Mesh D I)
  (G : PoissonRectangleNodalGrid k)

private theorem tensorNodalBasis_expand (a : M.TensorNode G → ℝ) :
    ((M.tensorNodalBasis G).equivFun.symm a : H[D]) =
      M.tensorInterp G (M.tensorNodalData G a) := by
  rw [PoissonRectangleQ1Mesh.tensorNodalBasis, Module.Basis.equivFun_ofEquivFun,
    LinearEquiv.symm_symm]
  rfl

/-- For a fixed tensor grid the conforming rectangular mass matrix has the
quasi-uniform $h^2$ bounds of Remark 1.32. -/
theorem quasiUniformMassBounds_qk {β ρ : ℝ} (hβ : 0 < β) (hρ : 0 < ρ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ {D : Opens Plane} {I : Type*} [Fintype I] [Nonempty I]
      (M : PoissonRectangleQ1Mesh D I),
      (∀ i, (M.cells i).aspect ≤ β) → (∀ i, ρ * M.meshSize ≤ (M.cells i).size) →
      ∀ a : M.TensorNode G → ℝ,
      let Q := poissonMassMatrix (M.tensorNodalBasis G)
      c * M.meshSize ^ 2 * (a ⬝ᵥ a) ≤ a ⬝ᵥ (Q *ᵥ a) ∧
        a ⬝ᵥ (Q *ᵥ a) ≤ C * M.meshSize ^ 2 * (a ⬝ᵥ a) := by
  classical
  let x := poissonReferenceTensorNode G.axis
  let φ (i : Fin 2 → Fin (k + 1)) (p : Plane) := TensorLagrange.shape G.axis i (fun j => p j)
  have hb : Bornology.IsBounded (poissonReferenceSquare : Set Plane) :=
    Metric.isBounded_closedBall.subset (EuclideanSpace.rect_subset_closedBall _ _ _ _)
  have hne : (poissonReferenceSquare : Set Plane).Nonempty :=
    ⟨0, by exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  have hvol : 0 < (volume (poissonReferenceSquare : Set Plane)).toReal :=
    ENNReal.toReal_pos (poissonReferenceSquare.isOpen.measure_pos volume hne).ne'
      hb.measure_lt_top.ne
  have hnodal : IsNodalBasis x φ :=
    ⟨fun i => (TensorLagrange.isNodalBasis G.injective).eval_self i,
      fun i j hij => (TensorLagrange.isNodalBasis G.injective).eval_of_ne i j hij⟩
  obtain ⟨c₀, C₀, hc₀, hC₀, hloc⟩ := FiniteElement.affineNodalMass_bounds x φ hnodal
    (fun i => referenceSquare_mem_closure (fun j => G.mem_interval (i j)))
    (fun i => (referenceTensorShape_contDiff G.axis i 0).continuous)
    (fun i => ((referenceTensorShape_contDiff G.axis i 0).memSobolev_of_isBounded hb 2).memLp)
    hvol
  let volScale := Real.pi * (ρ / (4 * β)) ^ 2
  refine ⟨c₀ * volScale, (C₀ + 1) * (4 * Real.pi), by positivity, by positivity, ?_⟩
  intro D I _ _ M ha hh a
  let coeff := M.tensorNodalData G a
  let f := M.tensorGlued G coeff
  let B := M.tensorNodalBasis G
  let u := M.tensorInterp G coeff
  have hfun : fn u =ᵐ[volume.restrict (D : Set Plane)] f := M.fn_tensorInterp G coeff
  have hmass := massQuadratic_eq_integral B a f ((tensorNodalBasis_expand M G a).symm ▸ hfun)
  have hsize : 0 ≤ M.meshSize := by
    obtain ⟨i⟩ := (inferInstance : Nonempty I)
    exact ((M.cells i).width_pos.le.trans (le_max_left _ _)).trans (M.size_le_meshSize i)
  let cell (i : I) := (M.cells i).cell
  let node (i : I) := (M.cells i).tensorNode G
  have hmeasure := volume_restrict_eq_cells (D := D) cell M.pairwise_disjoint M.ae_union
  have hbound (i : I) : Bornology.IsBounded (cell i : Set Plane) :=
    Metric.isBounded_closedBall.subset (EuclideanSpace.rect_subset_closedBall _ _ _ _)
  have hcell (i : I) : volScale * M.meshSize ^ 2 ≤ (volume (cell i : Set Plane)).toReal := by
    let T := M.cells i
    have hsub := poissonRectangle_closedBall_subset_cell T hβ (ha i)
    have hfinit : (volume : Measure Plane) (cell i) ≠ ⊤ :=
      ((hbound i).measure_lt_top (μ := volume)).ne
    have hv := ENNReal.toReal_mono hfinit (measure_mono hsub)
    have hsizeT : 0 ≤ T.size := T.width_pos.le.trans (le_max_left _ _)
    rw [disk_volume _ (by positivity)] at hv
    refine le_trans ?_ hv
    have hr : (ρ / (4 * β)) * M.meshSize ≤ T.size / (4 * β) := by
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (hh i) (by positivity)
    calc
      _ = Real.pi * ((ρ / (4 * β)) * M.meshSize) ^ 2 := by dsimp [volScale]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hr 2) Real.pi_pos.le
  have hdiam (i : I) : diam (cell i : Set Plane) ≤ 2 * M.meshSize :=
    (poissonRectangle_diam_cell_le (M.cells i)).trans
      (mul_le_mul_of_nonneg_left (M.size_le_meshSize i) (by norm_num))
  have hrep (i : I) :
      (∫ y in (cell i : Set Plane), f y ^ 2) =
        ∫ y in (cell i : Set Plane), (∑ j, coeff (node i j) *
          φ j ((M.cells i).linearPart.symm (y - (M.cells i).center))) ^ 2 := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (cell i).isOpen.measurableSet] with y hy
    rw [show f y = _ from M.tensorGlued_on_cell G coeff i (subset_closure hy)]
    simp [PoissonRectangle.tensorInterpolate, poissonReferenceTensor, nodalInterp_apply,
      smul_eq_mul, φ, node, PoissonRectangle.tensorNode, PoissonRectangle.pullback, mul_comm]
  have hloc' (i : I) := hloc (M.cells i).linearPart (M.cells i).center (cell i)
    (M.cells i).image_ref (fun j => coeff (node i j))
  have hinj (i : I) : Function.Injective (node i) := by
    intro j l h
    have h' := (M.cells i).linearPart.injective (add_right_cancel h)
    funext p
    apply G.injective
    exact congrArg (fun q : Plane => q p) h'
  have hzero : EqOn coeff 0 (M.tensorNodeSet G)ᶜ := by
    intro p hp
    exact dite_eq_right hp
  have hg := FiniteElement.nodalMass_bounds_of_local cell hmeasure hbound M.pairwise_disjoint
    node hinj (fun i => (M.cells i).tensorNode_mem_closure_cell G)
    (fun j => by obtain ⟨⟨i, a⟩, h⟩ := j.property; exact ⟨i, a, h⟩)
    hc₀.le hC₀ hdiam hcell (fun i => (disk_volume i.val (by positivity : 0 ≤ 2 * M.meshSize)).le)
    a coeff f (M.tensorNodalData_apply G a) hzero (integrable_sq_of_ae_rep u hfun)
    (fun i => by rw [hrep i]; exact (hloc' i).1)
    (fun i => by rw [hrep i]; exact (hloc' i).2)
  change c₀ * volScale * M.meshSize ^ 2 * (a ⬝ᵥ a) ≤ a ⬝ᵥ (poissonMassMatrix B *ᵥ a) ∧
    a ⬝ᵥ (poissonMassMatrix B *ᵥ a) ≤ (C₀ + 1) * (4 * Real.pi) * M.meshSize ^ 2 * (a ⬝ᵥ a)
  rw [hmass, dot_self_eq_sum_sq]
  refine ⟨?_, hg.2.trans ?_⟩
  · simpa only [mul_assoc] using hg.1
  · calc
      _ = C₀ * (4 * Real.pi) * M.meshSize ^ 2 * ∑ i, a i ^ 2 := by ring
      _ ≤ _ := by gcongr; linarith

end Rectangles

/-- The coefficient quadratic form is comparable to the scaled Euclidean norm. -/
def PlanarMassBounds {J : Type*} [Fintype J] (c C h : ℝ) (Q : Matrix J J ℝ) : Prop :=
  ∀ a : J → ℝ, c * h ^ 2 * (a ⬝ᵥ a) ≤ a ⬝ᵥ (Q *ᵥ a) ∧
    a ⬝ᵥ (Q *ᵥ a) ≤ C * h ^ 2 * (a ⬝ᵥ a)

private theorem PlanarMassBounds.mono {J : Type*} [Fintype J] {c C c' C' h : ℝ}
    {Q : Matrix J J ℝ} (hQ : PlanarMassBounds c C h Q) (hc : c' ≤ c) (hC : C ≤ C') :
    PlanarMassBounds c' C' h Q := by
  intro a
  obtain ⟨h₁, h₂⟩ := hQ a
  have ha : 0 ≤ a ⬝ᵥ a := by
    rw [dot_self_eq_sum_sq]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  exact ⟨(mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (sq_nonneg h)) ha).trans h₁,
    h₂.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC (sq_nonneg h)) ha)⟩

/-- Restricting to free nodal coefficients preserves the planar mass constants. -/
theorem PlanarMassBounds.submatrix {I J : Type*} [Fintype I] [Fintype J]
    {Q : Matrix I I ℝ} {c C h : ℝ} (hQ : PlanarMassBounds c C h Q) (ip : J ↪ I) :
    PlanarMassBounds c C h (Q.submatrix ip ip) :=
  planarMassScaling_submatrix Q ip hQ

attribute [local instance] PoissonRectangleQ1Mesh.tensorNodeFintype

/-- **Remark 1.32** of [elman2014finite], (1.116) for arbitrary fixed polynomial
degree on conforming triangular and fitted rectangular meshes. The constants are
uniform along each shape-regular quasi-uniform family. -/
theorem remark_1_32 {J : Type*} {I : J → Type*} [∀ j, Fintype (I j)] [∀ j, Nonempty (I j)]
    (hk : 2 ≤ k) (G : PoissonRectangleNodalGrid k)
    (T : J → Triangulation D) (R : ∀ j, PoissonRectangleQ1Mesh D (I j))
    (hT : definition_1_15 T) (hTρ : definition_1_31 T)
    (hR : definition_1_18 (fun j => (R j).cells))
    {ρR : ℝ} (hρR : 0 < ρR) (hRq : ∀ j i, ρR * (R j).meshSize ≤ ((R j).cells i).size) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      (∀ j, PlanarMassBounds c C (T j).meshSize
        (poissonMassMatrix (globalNodalBasis (conformingTrianglePk (k := k) (T j) (by omega))))) ∧
      (∀ j, PlanarMassBounds c C (R j).meshSize
        (poissonMassMatrix ((R j).tensorNodalBasis G))) := by
  obtain ⟨θ₀, hθ₀, hangle⟩ := hT
  obtain ⟨ρT, hρT, hTq⟩ := hTρ
  obtain ⟨β₀, hβ₀⟩ := hR
  let θ := min θ₀ (Real.pi / 3)
  let β := max β₀ 1
  have hθ : 0 < θ := lt_min hθ₀ (by positivity)
  have hθ' : θ ≤ Real.pi / 3 := min_le_right _ _
  have hβ : 0 < β := zero_lt_one.trans_le (le_max_right _ _)
  obtain ⟨ct, Ct, hct, hCt, ht⟩ := quasiUniformMassBounds_pk (k := k) (by omega) hθ hθ' hρT
  obtain ⟨cr, Cr, hcr, _, hr⟩ := quasiUniformMassBounds_qk G hβ hρR
  refine ⟨min ct cr, max Ct Cr, lt_min hct hcr, hCt.trans_le (le_max_left _ _), ?_, ?_⟩
  · intro j
    have hb : PlanarMassBounds ct Ct (T j).meshSize
        (poissonMassMatrix (globalNodalBasis (conformingTrianglePk (k := k) (T j) (by omega)))) :=
      ht (T j) (fun i => (min_le_left _ _).trans (hangle j i)) (hTq j)
    exact hb.mono (min_le_left _ _) (le_max_left _ _)
  · intro j
    have hb : PlanarMassBounds cr Cr (R j).meshSize
        (poissonMassMatrix ((R j).tensorNodalBasis G)) :=
      hr (R j) (fun i => ((hβ₀ j i).2).trans (le_max_left _ _)) (hRq j)
    exact hb.mono (min_le_right _ _) (le_max_right _ _)

end
end ElmanSilvesterWathen.Chapter01
