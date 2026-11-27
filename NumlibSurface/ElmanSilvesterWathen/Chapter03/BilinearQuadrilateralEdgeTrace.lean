/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Sobolev.Boundary.TraceComparison
import NumlibSurface.ElmanSilvesterWathen.Chapter01.BilinearH2Continuity

/-! # Weak traces on the physical sides of strictly convex bilinear quadrilaterals

A triangle formed by three consecutive vertices lies in the physical cell.
Restriction to that triangle realizes the edge trace in actual arclength.
On a whole shared side the two cell traces agree for an ambient Sobolev
test, by smooth density on the mesh domain.
-/

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 EuclideanSpace Filter MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace

noncomputable section

local notation "V" => FlowSpace 2
local notation "H[" k "," D "]" => SobolevEuclidean 2 k 2 D
local notation "μ[" D "]" => volume.restrict (D : Set V)
local notation "Basis2" => OrthonormalBasis.toBasis (basisFun (Fin 2) ℝ)
local notation "p₂" => ENNReal.ofNat_ne_top (n := 2)

namespace BilinearQuadrilateral

variable {v : Fin 4 → V} (hv : IsCyclicStrictConvexQuadrilateral v)

local notation "K" => quadrilateralOpenCell v

/-- Physical arclength of the straight side from one vertex to the next. -/
def sideMeasure (v : Fin 4 → V) (a : Fin 4) : Measure V := edgeMeasure (v a) (v (a + 1))

private abbrev sideTriangle (a : Fin 4) :=
  openTriangleOpens (v a) (v (a + 1)) (v (a + 2))
    (quadrilateralSideTriangle_linearIndependent hv a)

private theorem sideTriangle_le (a : Fin 4) : sideTriangle hv a ≤ K :=
  openTriangle_subset_quadrilateralOpenCell hv (quadrilateralSideTriangle_linearIndependent hv a)

private abbrev sideTriangleBoundary (a : Fin 4) : BoundaryData (sideTriangle hv a) :=
  triangleBoundaryData (v a) (v (a + 1)) (v (a + 2))
    (quadrilateralSideTriangle_linearIndependent hv a)

private abbrev sideTriangleTraceFamily (a : Fin 4) : (sideTriangleBoundary hv a).TraceFamily :=
  triangleTraceFamily (v a) (v (a + 1)) (v (a + 2))
    (quadrilateralSideTriangle_linearIndependent hv a)

private theorem sideMeasure_le_triangle (a : Fin 4) :
    sideMeasure v a ≤ (sideTriangleBoundary hv a).σ := by
  exact edgeMeasure_le_triangleBoundaryMeasure (![v a, v (a + 1), v (a + 2)] : Fin 3 → V) 0

/-- The genuine scalar weak trace on a physical quadrilateral side with
arclength measure, obtained from a triangle inside the cell. -/
def sideTraceL (a : Fin 4) : H[1,K] →L[ℝ] Lp ℝ 2 (sideMeasure v a) :=
  (Lp.monoMeasureL (sideMeasure_le_triangle hv a)).comp
    (((sideTriangleTraceFamily hv a).traceL 2 p₂).comp
      (restrictL ℝ Basis2 1 2 volume (sideTriangle_le hv a)))

private theorem sideTraceL_ae_eq_triangle (a : Fin 4) (u : H[1,K]) :
    (sideTraceL hv a u : V → ℝ) =ᵐ[sideMeasure v a]
    (sideTriangleTraceFamily hv a).traceL 2 p₂
      (restrictL ℝ Basis2 1 2 volume (sideTriangle_le hv a) u) :=
  Lp.coeFn_monoMeasureL (sideMeasure_le_triangle hv a) _

/-- The weak side trace of a continuous representative equals its restriction
to the physical edge almost everywhere for actual arclength. -/
theorem sideTraceL_ae_eq_of_continuousOn (a : Fin 4) (u : H[1,K]) (f : V → ℝ)
    (hu : fn u =ᵐ[μ[K]] f) (hf : ContinuousOn f (quadrilateralCell v)) :
    (sideTraceL hv a u : V → ℝ) =ᵐ[sideMeasure v a] f := by
  let T := sideTriangle hv a
  let w := restrictL ℝ Basis2 1 2 volume (sideTriangle_le hv a) u
  have hmem : μ[T] ≤ μ[K] := Measure.restrict_mono (sideTriangle_le hv a) le_rfl
  have hw : fn w =ᵐ[μ[T]] f :=
    (fn_restrictL (sideTriangle_le hv a) u).trans (hu.filter_mono (ae_mono hmem))
  have hcl : closure (T : Set V) ⊆ quadrilateralCell v := by
    change closure (openTriangle (v a) (v (a + 1)) (v (a + 2))) ⊆ _
    rw [closure_openTriangle]
    exact closedTriangle_subset_quadrilateralCell hv _ _ _
  exact (sideTraceL_ae_eq_triangle hv a u).trans
    (((sideTriangleTraceFamily hv a).traceL_ae_eq 2 p₂ w f hw (hf.mono hcl)).filter_mono
      (ae_mono (sideMeasure_le_triangle hv a)))

/-- The weak physical derivative has its classical edge trace when the
physical H² field has a C² representative on the cell. -/
theorem sideTraceL_partialDeriv_ae_eq (a : Fin 4) (u : H[2,K]) (f : V → ℝ)
    (hf : ContDiff ℝ 2 f) (hu : fn u =ᵐ[μ[K]] f) (k : Fin 2) :
    (sideTraceL hv a (partialDeriv ℝ Basis2 2 K volume k u) : V → ℝ)
      =ᵐ[sideMeasure v a] fun x => fderiv ℝ f x (single k 1) := by
  have hC : ContDiff ℝ 1 f := hf.of_le (by decide)
  have hw : fn (poissonH2ToH1 u) =ᵐ[μ[K]] f := hu
  have hd := Elliptic.weakDeriv_single_ae_eq_fderiv_of_contDiffOn K hC.contDiffOn hw k
  apply sideTraceL_ae_eq_of_continuousOn hv a
  · rw [fn_partialDeriv]
    exact hd
  · exact ((hf.continuous_fderiv (by decide)).clm_apply continuous_const).continuousOn

variable {Ω : Opens V} {I : Type*} (M : PoissonConvexQuadrilateralMesh Ω I)

/-- A whole shared side has the same arclength measure in either cyclic ordering. -/
theorem sideMeasure_eq_of_shared {i j : I} {a b : Fin 4} (h : M.IsSharedSide i j a b) :
    sideMeasure (M.vertex i) a = sideMeasure (M.vertex j) b := by
  rcases h.2 with ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩
  · rw [sideMeasure, sideMeasure, h₀, h₁]
  · rw [sideMeasure, sideMeasure, h₀, h₁, edgeMeasure_symm]

private theorem restrictL_restrictL_eq {U K' : Opens V} (h₀ : U ≤ K') (h₁ : K' ≤ Ω)
    (u : H[1,Ω]) :
    restrictL ℝ Basis2 1 2 volume h₀ (restrictL ℝ Basis2 1 2 volume h₁ u) =
      restrictL ℝ Basis2 1 2 volume (h₀.trans h₁) u := by
  apply ext_of_fn_ae_eq
  have hle : μ[U] ≤ μ[K'] := Measure.restrict_mono h₀ le_rfl
  exact (fn_restrictL h₀ _).trans (((fn_restrictL h₁ u).filter_mono (ae_mono hle)).trans
    (fn_restrictL (h₀.trans h₁) u).symm)

set_option maxHeartbeats 2100000 in
-- Compare the restrictions on the same actual arclength measure.
/-- The two incident bilinear cells have the same weak test trace on a whole
shared side, for a global Sobolev field on a smooth-density domain. -/
theorem sideTraceL_ae_eq_of_shared (hd : SobolevEuclidean.HasSmoothDensity 2 2 Ω)
    {i j : I} {a b : Fin 4} (h : M.IsSharedSide i j a b) (u : H[1,Ω]) :
    (sideTraceL (M.strictConvex i) a (restrictL ℝ Basis2 1 2 volume (M.cell_le i) u) : V → ℝ)
      =ᵐ[sideMeasure (M.vertex i) a]
      sideTraceL (M.strictConvex j) b (restrictL ℝ Basis2 1 2 volume (M.cell_le j) u) := by
  let σ := sideMeasure (M.vertex i) a
  let iT := sideTriangleTraceFamily (M.strictConvex i) a
  let jT := sideTriangleTraceFamily (M.strictConvex j) b
  let hi := sideTriangle_le (M.strictConvex i) a
  let hj := sideTriangle_le (M.strictConvex j) b
  have hμ : σ = sideMeasure (M.vertex j) b := sideMeasure_eq_of_shared M h
  have hσj : σ ≤ (sideTriangleBoundary (M.strictConvex j) b).σ :=
    hμ.symm ▸ sideMeasure_le_triangle (M.strictConvex j) b
  have ht := BoundaryData.TraceFamily.traces_match_of_smoothDensity hd
    (hi.trans (M.cell_le i)) (hj.trans (M.cell_le j)) iT jT
    (sideMeasure_le_triangle (M.strictConvex i) a) hσj u
  dsimp only at ht
  rw [← restrictL_restrictL_eq hi (M.cell_le i) u,
    ← restrictL_restrictL_eq hj (M.cell_le j) u] at ht
  refine (sideTraceL_ae_eq_triangle (M.strictConvex i) a _).trans (ht.trans ?_)
  rw [sideMeasure_eq_of_shared M h]
  exact (sideTraceL_ae_eq_triangle (M.strictConvex j) b _).symm

/-- The physical outward unit normal to the straight side of a convex quadrilateral. -/
def sideNormal (v : Fin 4 → V) (a : Fin 4) : V :=
  edgeNormal (v a) (v (a + 1)) (v (a + 2))

include hv in
private theorem sideHeight_ne_zero (a : Fin 4) :
    ⟪perp (v (a + 1) - v a), v (a + 2) - v a⟫_ℝ ≠ 0 :=
  (linearIndependent_pair_iff_inner_perp_ne_zero _ _).1
    (quadrilateralSideTriangle_linearIndependent hv a)

include hv in
/-- The physical side normal has unit length. -/
theorem norm_sideNormal (a : Fin 4) : ‖sideNormal v a‖ = 1 :=
  norm_edgeNormal (sideHeight_ne_zero hv a)

private theorem inner_perp_vertex_eq_neg_det (a b : Fin 4) :
    ⟪perp (v (a + 1) - v a), v b - v a⟫_ℝ =
      -(triangleJacobian (v a) (v (a + 1)) (v b)).det := by
  rw [inner_perp_eq, triangleJacobian_det]
  simp only [PiLp.sub_apply]
  ring

include hv in
/-- The normal points out of the whole closed physical cell, as witnessed
by the supporting half-space inequality. -/
theorem inner_sideNormal_sub_nonpos (a : Fin 4) {x : V} (hx : x ∈ quadrilateralCell v) :
    ⟪sideNormal v a, x - v a⟫_ℝ ≤ 0 := by
  let L : V →ₗ[ℝ] ℝ := ((InnerProductSpace.toDual ℝ V) (sideNormal v a)).toLinearMap
  have hconv : Convex ℝ (L ⁻¹' Iic (L (v a))) := (convex_Iic _).linear_preimage L
  have hvertices : range v ⊆ L ⁻¹' Iic (L (v a)) := by
    rintro _ ⟨k, rfl⟩
    change L (v k) ≤ L (v a)
    rw [← sub_nonpos, ← map_sub]
    change ⟪sideNormal v a, v k - v a⟫_ℝ ≤ 0
    by_cases hk : k = a
    · simp [hk]
    by_cases hk' : k = a + 1
    · rw [hk']
      exact (inner_edgeNormal_sub _ _ _).le
    have hthird : a + 2 ≠ a ∧ a + 2 ≠ a + 1 := by fin_cases a <;> decide
    have hprod : 0 < ⟪perp (v (a + 1) - v a), v (a + 2) - v a⟫_ℝ *
        ⟪perp (v (a + 1) - v a), v k - v a⟫_ℝ := by
      rw [inner_perp_vertex_eq_neg_det, inner_perp_vertex_eq_neg_det, neg_mul_neg]
      rcases hv with h | h
      · exact mul_pos (h a _ hthird.1 hthird.2) (h a k hk hk')
      · exact mul_pos_of_neg_of_neg (h a _ hthird.1 hthird.2) (h a k hk hk')
    rw [sideNormal, ← edgeNormal_eq_of_mul_pos hprod]
    exact (inner_edgeNormal_third_neg (right_ne_zero_of_mul hprod.ne')).le
  rw [quadrilateralCell_eq_convexHull hv] at hx
  have hL : L x ≤ L (v a) := convexHull_min hvertices hconv hx
  change L (x - v a) ≤ 0
  rw [map_sub]
  exact sub_nonpos.2 hL

private theorem edgeNormal_eq_neg_of_disjoint {P Q R S : V}
    (hr : ⟪perp (Q - P), R - P⟫_ℝ ≠ 0) (hs : ⟪perp (Q - P), S - P⟫_ℝ ≠ 0)
    (hd : Disjoint (openTriangle P Q R) (openTriangle P Q S)) :
    edgeNormal P Q S = -edgeNormal P Q R := by
  apply edgeNormal_eq_neg_of_mul_neg
  refine lt_of_le_of_ne (le_of_not_gt ?_) (mul_ne_zero hr hs)
  intro hp
  obtain ⟨x, hx, hy⟩ := openTriangle_inter_nonempty_of_same_side hp
  exact Set.disjoint_left.1 hd hx hy

/-- On a shared whole physical side the two incident outward normals oppose,
including for reversed reference ordering. -/
theorem sideNormal_eq_neg_of_shared {Ω : Opens V} {I : Type*}
    (M : PoissonConvexQuadrilateralMesh Ω I)
    {i j : I} {a b : Fin 4} (h : M.IsSharedSide i j a b) :
    sideNormal (M.vertex j) b = -sideNormal (M.vertex i) a := by
  have hi := sideHeight_ne_zero (M.strictConvex i) a
  have hj := sideHeight_ne_zero (M.strictConvex j) b
  have hsubi : (sideTriangle (M.strictConvex i) a : Set V) ⊆
      quadrilateralOpenCell (M.vertex i) := sideTriangle_le (M.strictConvex i) a
  have hsubj : (sideTriangle (M.strictConvex j) b : Set V) ⊆
      quadrilateralOpenCell (M.vertex j) := sideTriangle_le (M.strictConvex j) b
  have hd : Disjoint
      (openTriangle (M.vertex i a) (M.vertex i (a + 1)) (M.vertex i (a + 2)))
      (openTriangle (M.vertex j b) (M.vertex j (b + 1)) (M.vertex j (b + 2))) :=
    (M.cell_disjoint h.1).mono hsubi hsubj
  unfold sideNormal
  rcases h.2 with ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩
  · rw [h₀, h₁] at hi hd ⊢
    exact edgeNormal_eq_neg_of_disjoint hi hj hd
  · rw [h₀, h₁, openTriangle_swap] at hd
    rw [h₀, h₁] at hi ⊢
    rw [inner_perp_swap, neg_ne_zero] at hi
    rw [edgeNormal_symm hi]
    exact edgeNormal_eq_neg_of_disjoint hi hj hd

end BilinearQuadrilateral

end

end ElmanSilvesterWathen.Chapter03
