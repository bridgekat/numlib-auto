/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.LinearAlgebra.CrossProduct
import Numlib.Analysis.Sobolev.Boundary.HausdorffGraphMeasure
import Numlib.Approximation.TetrahedronQuadrature
import NumlibSurface.ElmanSilvesterWathen.Chapter01.TetrahedralNodalSpaces
import NumlibSurface.ElmanSilvesterWathen.Chapter03.Section04
import NumlibSurface.ElmanSilvesterWathen.Chapter03.SimplexVelocityBubbles
import NumlibSurface.ElmanSilvesterWathen.Chapter03.StokesBogovskiiRightInverse
import NumlibSurface.ElmanSilvesterWathen.Chapter03.StokesZeroBoundaryVelocity
import NumlibSurface.ElmanSilvesterWathen.Chapter03.TriangularP2StarBubbles

/-!
# Elman, Silvester and Wathen, §3.3.4: the tetrahedral face velocity bubble

In §3.3.4 of [elman2014finite], printed p. 153, each tetrahedral face is
enriched by a cubic bubble. Its affine pullbacks have the same values on the
shared face under any local numbering and vanish on the three other facets of
either incident cell. The section uses the physical partition to extend by zero
and construct a velocity in the homogeneous Sobolev space. Direct tetrahedral
polynomial integration and the affine triangular surface measure give the exact
outward flux of the weak divergence.

## Main definitions

* `ElmanSilvesterWathen.Chapter03.StokesTetrahedronInteriorFace` specifies a
  whole shared facet, with relative interior in the domain and two incident cells.
* `ElmanSilvesterWathen.Chapter03.StokesTetrahedronInteriorFace.velocity` is
  the homogeneous velocity with the chosen constant physical amplitude.
* `ElmanSilvesterWathen.Chapter03.stokesTetrahedronFaceMeasure` uses the Gram
  density of the affine triangular chart.

## Main results

* `ElmanSilvesterWathen.Chapter03.StokesTetrahedronInteriorFace.localBubble_eqOn_shared_face`
  identifies the pointwise traces across the whole closed facet.
* `ElmanSilvesterWathen.Chapter03.stokesTetrahedronLocalFaceBubble_integral_face`
  gives the coefficient $9/20$ times physical face area.
* `ElmanSilvesterWathen.Chapter03.StokesTetrahedronInteriorFace.exists_of_openFace_intersects`
  recovers the whole two-cell incidence from a local facet meeting the open domain.
* `ElmanSilvesterWathen.Chapter03.StokesTetrahedronInteriorFace.faceMeasure_eq` and
  `ElmanSilvesterWathen.Chapter03.StokesTetrahedronInteriorFace.outwardNormal_eq_neg`
  identify the intrinsic surface measures and the opposite outward normals.
* `ElmanSilvesterWathen.Chapter03.StokesTetrahedronInteriorFace.pressureForm_outwardNormal`
  gives the corresponding pressure jump action in the positive divergence convention.

* The classical scalar Gauss–Green formula holds on each affine
  tetrahedron with the four physical facet measures and outward normals.

## Not formalized

* §3.3.4. A mesh-wide coarse pressure lift with a family-uniform energy bound
  and the uniform inf-sup bound for the enriched tetrahedral pair.
-/

namespace ElmanSilvesterWathen.Chapter03

open Approximation Approximation.SimplexLagrange Chapter01 EuclideanSpace Filter MeasureTheory
  MvPolynomial Set SobolevMultiIndex TopologicalSpace
open scoped ContDiff Distributions ENNReal InnerProductSpace Matrix Topology

noncomputable section

local notation "V" => FlowSpace 3
local notation "Kref" => EuclideanSpace.referenceTetrahedron
local notation "facet" r:arg => Finset.erase (Finset.univ : Finset (Fin 4)) r

variable {Ω : Opens V} {I : Type*} (M : PoissonTetrahedralMesh Ω I)

local notation "K" i:arg => (M.partition.cell i : Set V)
local notation "face(" i ", " r ")" => poissonTetrahedronFace (M.linear i) (M.origin i) (facet r)
local notation "vertex(" i ", " r ")" => poissonTetrahedronVertex (M.linear i) (M.origin i) r

/-- A barycentric coordinate pulled back from the reference simplex to a physical cell. -/
def stokesTetrahedronPhysicalBarycentric (i : I) (r : Fin 4) (x : V) : ℝ :=
  eval (fun k => (M.linear i).symm (x - M.origin i) k) (bary r)

/-- The cubic face degree of freedom pulled back to a physical tetrahedron. -/
def stokesTetrahedronLocalFaceBubble (i : I) (r : Fin 4) (x : V) : ℝ :=
  eval (fun k => (M.linear i).symm (x - M.origin i) k)
    (stokesTetrahedronP2StarBubble (some r))

local notation "λₚ(" i ", " r ")" => stokesTetrahedronPhysicalBarycentric M i r
local notation "β(" i ", " r ")" => stokesTetrahedronLocalFaceBubble M i r

/-- The physical face shape is 27 times the product of its three vertex coordinates. -/
theorem stokesTetrahedronLocalFaceBubble_apply (i : I) (r : Fin 4) (x : V) :
    β(i, r) x = 27 * ∏ k ∈ facet r, λₚ(i, k) x := by
  rw [stokesTetrahedronLocalFaceBubble, stokesTetrahedronP2StarBubble,
    stokesSimplexFaceBubble, map_mul, eval_C, map_prod]
  norm_num [Finset.card_erase_of_mem (Finset.mem_univ r), stokesTetrahedronPhysicalBarycentric]

/-- The local cubic has zero trace on every other closed face of its tetrahedron. -/
theorem stokesTetrahedronLocalFaceBubble_zero_on_other_face (i : I) {r s : Fin 4}
    (hrs : r ≠ s) : EqOn (β(i, r)) 0 (face(i, s)) := by
  intro x hx
  exact stokesSimplexFaceBubble_zero_on_face (fun h => by
    have hs : s ∈ facet r := Finset.mem_erase.2 ⟨Ne.symm hrs, Finset.mem_univ _⟩
    exact (Finset.notMem_erase s _) (h hs)) hx

/-- The local cubic has value one at the affine image of its reference face centroid. -/
theorem stokesTetrahedronLocalFaceBubble_at_centroid (i : I) (r : Fin 4) :
    β(i, r) (M.linear i (WithLp.toLp 2 (stokesReferenceFaceCentroid (facet r))) +
      M.origin i) = 1 := by
  rw [stokesTetrahedronLocalFaceBubble, add_sub_cancel_right,
    ContinuousLinearEquiv.symm_apply_apply]
  simpa using stokesTetrahedronP2StarBubble_at_faceCentroid (some r) r

private theorem vertex_injective (i : I) :
    Function.Injective (poissonTetrahedronVertex (M.linear i) (M.origin i)) := by
  intro r s hrs
  have h : p1Node r = p1Node s :=
    WithLp.toLp_injective 2 ((M.linear i).injective (add_right_cancel hrs))
  have he := congrArg (fun v => eval v (bary r)) h
  by_contra hn
  simp [eval_bary_p1Node, hn] at he

private theorem barycentric_eq_nodalInterp (i : I) (r : Fin 4) (v : V)
    (hv : vertex(i, r) = v) :
    λₚ(i, r) = poissonTetrahedronP1Interpolate (M.linear i) (M.origin i)
      (fun x => if x = v then 1 else 0) := by
  classical
  funext x
  change _ = ∑ s : Fin 4, λₚ(i, s) x • (if vertex(i, s) = v then (1 : ℝ) else 0)
  rw [Finset.sum_eq_single r]
  · simp [hv]
  · intro s _ hsr
    have hne : vertex(i, s) ≠ v := fun h => hsr (vertex_injective M i (h.trans hv.symm))
    simp [hne]
  · simp

private theorem barycentric_eq_on_overlap {i j : I} {r s : Fin 4}
    (h : vertex(i, r) = vertex(j, s)) :
    EqOn (λₚ(i, r)) (λₚ(j, s)) (closure (K i) ∩ closure (K j)) := by
  classical
  rw [barycentric_eq_nodalInterp M i r _ h, barycentric_eq_nodalInterp M j s _ rfl]
  exact M.p1_compatible _ i j

/-- Two local face bubbles agree pointwise on the closed overlap whenever their
three vertices correspond, including every permutation of the local numbering. -/
theorem stokesTetrahedronLocalFaceBubble_eqOn_overlap {i j : I} {r s : Fin 4}
    (e : (facet r : Type) ≃ (facet s : Type))
    (he : ∀ k : (facet r : Type), vertex(i, k) = vertex(j, e k)) :
    EqOn (β(i, r)) (β(j, s)) (closure (K i) ∩ closure (K j)) := by
  intro x hx
  rw [stokesTetrahedronLocalFaceBubble_apply, stokesTetrahedronLocalFaceBubble_apply,
    ← Finset.prod_coe_sort (facet r) (fun k => λₚ(i, k) x),
    ← Finset.prod_coe_sort (facet s) (fun k => λₚ(j, k) x)]
  congr 1
  exact Fintype.prod_equiv e _ _ fun k => barycentric_eq_on_overlap M (he k) hx

private theorem eval_bary_zero (x : V) :
    eval (fun k => x k) (bary (0 : Fin 4)) = 1 - (x 0 + x 1 + x 2) := by
  change eval (fun k : Fin 3 => x k) (1 - ∑ k : Fin 3, X k) = _
  simp [Fin.sum_univ_three]

private theorem eval_bary_succ (x : V) (k : Fin 3) :
    eval (fun l => x l) (bary k.succ) = x k := by
  simp [bary]

private theorem barycentric_nonneg (i : I) {x : V} (hx : x ∈ closure (K i)) (r : Fin 4) :
    0 ≤ λₚ(i, r) x := by
  let y := (M.linear i).symm (x - M.origin i)
  obtain ⟨hcoord, hsum⟩ := mem_closure_referenceTetrahedron_iff.1
    ((mem_poissonAffineTetrahedron_closure (M.linear i) (M.origin i) x).1 hx)
  change 0 ≤ eval (fun l => y l) (bary r)
  refine Fin.cases ?_ (fun k => ?_) r
  · rw [eval_bary_zero]
    exact sub_nonneg.2 hsum
  · rw [eval_bary_succ]
    exact hcoord k

private theorem mem_cell_of_barycentric_pos (i : I) {x : V} (h : ∀ r, 0 < λₚ(i, r) x) :
    x ∈ K i := by
  let y := (M.linear i).symm (x - M.origin i)
  have hpos : y ∈ Kref := by
    refine mem_referenceTetrahedron.2 ⟨fun k => ?_, ?_⟩
    · simpa only [stokesTetrahedronPhysicalBarycentric, eval_bary_succ] using h k.succ
    · have h₀ := h 0
      rw [stokesTetrahedronPhysicalBarycentric, eval_bary_zero] at h₀
      exact sub_pos.1 h₀
  change (M.linear i).symm x + -(M.linear i).symm (M.origin i) ∈ Kref
  rwa [← sub_eq_add_neg, ← map_sub]

/-- The relative interior of a physical face, specified by positivity of the three
barycentric coordinates of the face vertices. -/
def stokesTetrahedronOpenFace (i : I) (r : Fin 4) : Set V :=
  {x ∈ face(i, r) | ∀ k ≠ r, 0 < λₚ(i, k) x}

local notation "openFace(" i ", " r ")" => stokesTetrahedronOpenFace M i r

private theorem poissonFace_subset_closure (i : I) (s : Finset (Fin 4)) :
    poissonTetrahedronFace (M.linear i) (M.origin i) s ⊆ closure (K i) := by
  intro x hx
  apply (mem_poissonAffineTetrahedron_closure (M.linear i) (M.origin i) x).2
  apply mem_closure_referenceTetrahedron_iff.2
  refine ⟨fun k => ?_, ?_⟩
  · simpa only [stokesTetrahedronPhysicalBarycentric, eval_bary_succ] using hx.1 k.succ
  · apply sub_nonneg.1
    simpa only [stokesTetrahedronPhysicalBarycentric, eval_bary_zero] using hx.1 0

/-- Every point of the relative interior of a facet lies in the closed tetrahedron. -/
theorem stokesTetrahedronOpenFace_subset_closure (i : I) (r : Fin 4) :
    openFace(i, r) ⊆ closure (K i) :=
  fun _ hx => poissonFace_subset_closure M i _ hx.1

/-- Distinct relative-open facet slots of a tetrahedron are disjoint. -/
theorem stokesTetrahedronOpenFace_disjoint (i : I) {r s : Fin 4} (hrs : r ≠ s) :
    Disjoint (openFace(i, r)) (openFace(i, s)) :=
  Set.disjoint_left.2 fun _ hxr hxs => (hxs.2 r hrs).ne' (hxr.1.2 r (Finset.notMem_erase _ _))

private theorem localFaceBubble_ne_zero_iff_of_frontier (i : I) (r : Fin 4) {x : V}
    (hx : x ∈ frontier (K i)) : β(i, r) x ≠ 0 ↔ x ∈ openFace(i, r) := by
  rw [(M.partition.cell i).isOpen.frontier_eq] at hx
  rw [stokesTetrahedronLocalFaceBubble_apply]
  constructor
  · intro hn
    have hp (k : Fin 4) (hk : k ≠ r) : 0 < λₚ(i, k) x := by
      refine lt_of_le_of_ne (barycentric_nonneg M i hx.1 k) (fun hz => hn ?_)
      rw [Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hk, Finset.mem_univ _⟩) hz.symm, mul_zero]
    have hr : λₚ(i, r) x = 0 := by
      by_contra hh
      apply hx.2 (mem_cell_of_barycentric_pos M i (fun k => ?_))
      by_cases hkr : k = r
      · subst k
        exact lt_of_le_of_ne (barycentric_nonneg M i hx.1 r) (Ne.symm hh)
      · exact hp k hkr
    refine ⟨⟨?_, fun k hk => ?_⟩, hp⟩
    · exact barycentric_nonneg M i hx.1
    · have hkr : k = r := by simpa using hk
      subst k
      exact hr
  · intro h
    exact mul_ne_zero (by norm_num) (Finset.prod_ne_zero_iff.2
      (fun k hk => ne_of_gt (h.2 k (Finset.mem_erase.1 hk).1)))

private theorem frontier_of_mem_closed_inter {i j : I} (hij : i ≠ j) {x : V}
    (hx : x ∈ closure (K i) ∩ closure (K j)) : x ∈ frontier (K i) := by
  have hj : K j ⊆ (K i)ᶜ := (M.partition.cell_disjoint (Ne.symm hij)).subset_compl_right
  rw [(M.partition.cell i).isOpen.frontier_eq]
  exact ⟨hx.1, closure_minimal hj (M.partition.cell i).isOpen.isClosed_compl hx.2⟩

/-- Two distinct tetrahedra incident to a whole interior face, with the vertex
correspondence and the relative interior incidence conditions of that face. -/
structure StokesTetrahedronInteriorFace where
  left : I
  right : I
  distinct : left ≠ right
  leftOpposite : Fin 4
  rightOpposite : Fin 4
  left_face : closure (K left) ∩ closure (K right) = face(left, leftOpposite)
  right_face : closure (K left) ∩ closure (K right) = face(right, rightOpposite)
  vertexEquiv : (facet leftOpposite : Type) ≃ (facet rightOpposite : Type)
  vertex_eq : ∀ k : (facet leftOpposite : Type), vertex(left, k) = vertex(right, vertexEquiv k)
  interior : openFace(left, leftOpposite) ⊆ (Ω : Set V)
  only_incident : ∀ j, j ≠ left → j ≠ right →
    Disjoint (openFace(left, leftOpposite)) (closure (K j))


/-! ### Directional divergence and the reference face moment -/

private def referenceBarycentric (r : Fin 4) (x : V) : ℝ :=
  eval (fun k => x k) (bary r)

private def referenceBarycentricDerivative (r : Fin 4) : V →L[ℝ] ℝ :=
  Fin.cases (-(EuclideanSpace.proj 0 + EuclideanSpace.proj 1 + EuclideanSpace.proj 2))
    (fun k : Fin 3 => EuclideanSpace.proj k) r

private theorem referenceBarycentric_hasFDerivAt (r : Fin 4) (x : V) :
    HasFDerivAt (referenceBarycentric r) (referenceBarycentricDerivative r) x := by
  let proj (k : Fin 3) : V →L[ℝ] ℝ := EuclideanSpace.proj k
  refine Fin.cases ?_ (fun k => ?_) r
  · have he : referenceBarycentric 0 = fun y : V => 1 - (proj 0 y + proj 1 y + proj 2 y) :=
      funext eval_bary_zero
    rw [he]
    exact (((proj 0).hasFDerivAt.add (proj 1).hasFDerivAt).add
      (proj 2).hasFDerivAt).const_sub 1
  · have he : referenceBarycentric k.succ = proj k :=
      funext fun y => eval_bary_succ y k
    rw [he]
    exact (proj k).hasFDerivAt

private theorem referenceBarycentric_continuous (r : Fin 4) :
    Continuous (referenceBarycentric r) :=
  continuous_iff_continuousAt.2 fun x => (referenceBarycentric_hasFDerivAt r x).continuousAt

private theorem sum_referenceBarycentricDerivative :
    ∑ r : Fin 4, referenceBarycentricDerivative r = 0 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_three]
  change -(EuclideanSpace.proj 0 + EuclideanSpace.proj 1 + EuclideanSpace.proj 2 : V →L[ℝ] ℝ) +
    (EuclideanSpace.proj 0 + EuclideanSpace.proj 1 + EuclideanSpace.proj 2) = 0
  exact neg_add_cancel _

/-- The constant differential of a physical barycentric coordinate. -/
def stokesTetrahedronPhysicalBarycentricDerivative (i : I) (r : Fin 4) : V →L[ℝ] ℝ :=
  (referenceBarycentricDerivative r).comp (M.linear i).symm.toContinuousLinearMap

local notation "Dλ(" i ", " r ")" => stokesTetrahedronPhysicalBarycentricDerivative M i r

private theorem physicalBarycentric_hasFDerivAt (i : I) (r : Fin 4) (x : V) :
    HasFDerivAt (λₚ(i, r)) (Dλ(i, r)) x :=
  (referenceBarycentric_hasFDerivAt r _).comp x
    ((M.linear i).symm.toContinuousLinearMap.hasFDerivAt.comp x (hasFDerivAt_id x |>.sub_const _))

private theorem localFaceBubble_fderiv_apply (i : I) (r : Fin 4) (x a : V) :
    fderiv ℝ (β(i, r)) x a = 27 * ∑ j ∈ facet r, Dλ(i, j) a *
      ∏ k ∈ (facet r).erase j, λₚ(i, k) x := by
  have h := (HasFDerivAt.finsetProd (u := facet r)
    (fun k _ => physicalBarycentric_hasFDerivAt M i k x)).const_mul (27 : ℝ)
  have hh : HasFDerivAt (β(i, r)) _ x :=
    h.congr_of_eventuallyEq (Eventually.of_forall (stokesTetrahedronLocalFaceBubble_apply M i r))
  rw [hh.fderiv]
  simp only [smul_apply, sum_apply, smul_eq_mul, mul_comm]


private theorem referenceBarycentricDerivative_norm_le (r : Fin 4) :
    ‖referenceBarycentricDerivative r‖ ≤ 3 := by
  let p (k : Fin 3) : V →L[ℝ] ℝ := EuclideanSpace.proj k
  have hp (k : Fin 3) : ‖p k‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    simpa [p] using (PiLp.norm_apply_le x k)
  refine Fin.cases ?_ (fun k => ?_) r
  · change ‖-(p 0 + p 1 + p 2)‖ ≤ 3
    rw [norm_neg]
    calc
      _ ≤ ‖p 0 + p 1‖ + ‖p 2‖ := norm_add_le _ _
      _ ≤ (‖p 0‖ + ‖p 1‖) + ‖p 2‖ := add_le_add (norm_add_le _ _) le_rfl
      _ ≤ 3 := by linarith [hp 0, hp 1, hp 2]
  · change ‖p k‖ ≤ 3
    exact (hp k).trans (by norm_num)

/-- The physical barycentric coordinate has its constant chart derivative. -/
theorem stokesTetrahedronBarycentric_hasFDerivAt (i : I) (r : Fin 4) (x : V) :
    HasFDerivAt (λₚ(i, r)) (Dλ(i, r)) x :=
  physicalBarycentric_hasFDerivAt M i r x

/-- The physical barycentric derivative is bounded by the inverse chart norm
times the reference dimension. -/
theorem stokesTetrahedronBarycentricDerivative_norm_le (i : I) (r : Fin 4) :
    ‖Dλ(i, r)‖ ≤ 3 * ‖(M.linear i).symm.toContinuousLinearMap‖ :=
  (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_right (referenceBarycentricDerivative_norm_le r) (norm_nonneg _))

/-- The physical cubic gradient on a cell is bounded by a fixed constant
times the inverse affine chart norm. -/
theorem stokesTetrahedronLocalFaceBubble_fderiv_norm_le (i : I) (r : Fin 4) {x : V}
    (hx : x ∈ closure (K i)) :
    ‖fderiv ℝ (β(i, r)) x‖ ≤ 243 * ‖(M.linear i).symm.toContinuousLinearMap‖ := by
  let N := ‖(M.linear i).symm.toContinuousLinearMap‖
  have hbary_nonneg (k : Fin 4) : 0 ≤ λₚ(i, k) x := barycentric_nonneg M i hx k
  have hbary_le_one (k : Fin 4) : λₚ(i, k) x ≤ 1 := by
    have hs : (∑ j : Fin 4, λₚ(i, j) x) = 1 := sum_bary _
    rw [← hs]
    exact Finset.single_le_sum (fun j _ => hbary_nonneg j) (Finset.mem_univ k)
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro a
  rw [localFaceBubble_fderiv_apply, Real.norm_eq_abs, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 27)]
  have hprod (j : Fin 4) :
      |∏ k ∈ (facet r).erase j, λₚ(i, k) x| ≤ 1 := by
    rw [abs_of_nonneg (Finset.prod_nonneg fun k _ => hbary_nonneg k)]
    exact Finset.prod_le_one₀ (fun k _ => hbary_nonneg k) (fun k _ => hbary_le_one k)
  have hD (j : Fin 4) : ‖Dλ(i, j)‖ ≤ 3 * N :=
    ((referenceBarycentricDerivative j).opNorm_comp_le _).trans
      (mul_le_mul_of_nonneg_right (referenceBarycentricDerivative_norm_le j) (norm_nonneg _))
  calc
    _ ≤ 27 * ∑ j ∈ facet r, |Dλ(i, j) a * ∏ k ∈ (facet r).erase j, λₚ(i, k) x| :=
      mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by norm_num)
    _ ≤ 27 * ∑ _j ∈ facet r, (3 * N) * ‖a‖ := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) (by norm_num)
      rw [abs_mul]
      have hj : |Dλ(i, j) a| ≤ (3 * N) * ‖a‖ := by
        rw [← Real.norm_eq_abs]
        exact ((Dλ(i, j)).le_opNorm a).trans
          (mul_le_mul_of_nonneg_right (hD j) (norm_nonneg _))
      simpa only [mul_one] using
        mul_le_mul hj (hprod j) (abs_nonneg _) (by dsimp only [N]; positivity)
    _ = _ := by
      simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ r),
        Finset.card_univ, Fintype.card_fin]
      norm_num
      ring

private theorem referenceTetrahedron_ae_eq_closure :
    (Kref : Set V) =ᵐ[volume] closure (Kref : Set V) := by
  rw [ae_eq_set]
  refine ⟨by simp [Set.sdiff_eq_empty.mpr subset_closure], ?_⟩
  rw [← referenceTetrahedron.isOpen.frontier_eq]
  exact convex_referenceTetrahedron.addHaar_frontier volume

private theorem referenceBarycentric_pair_integral {j k : Fin 4} (hjk : j ≠ k) :
    (∫ x in (Kref : Set V), referenceBarycentric j x * referenceBarycentric k x) = 1 / 120 := by
  rw [setIntegral_congr_set referenceTetrahedron_ae_eq_closure]
  have h₀₁ := Quadrature.integral_closedReferenceTetrahedron_barycentric 1 0 0 1
  have h₀₂ := Quadrature.integral_closedReferenceTetrahedron_barycentric 0 1 0 1
  have h₀₃ := Quadrature.integral_closedReferenceTetrahedron_barycentric 0 0 1 1
  have h₁₂ := Quadrature.integral_closedReferenceTetrahedron_barycentric 1 1 0 0
  have h₁₃ := Quadrature.integral_closedReferenceTetrahedron_barycentric 1 0 1 0
  have h₂₃ := Quadrature.integral_closedReferenceTetrahedron_barycentric 0 1 1 0
  norm_num [Nat.factorial] at h₀₁ h₀₂ h₀₃ h₁₂ h₁₃ h₂₃
  have hb (x : V) : referenceBarycentric 0 x = 1 - x 0 - x 1 - x 2 := by
    rw [referenceBarycentric, eval_bary_zero]
    ring
  have hb₁ (x : V) : referenceBarycentric 1 x = x 0 := eval_bary_succ x 0
  have hb₂ (x : V) : referenceBarycentric 2 x = x 1 := eval_bary_succ x 1
  have hb₃ (x : V) : referenceBarycentric 3 x = x 2 := eval_bary_succ x 2
  let moment (a b : Fin 4) : ℝ :=
    ∫ x in closure (Kref : Set V), referenceBarycentric a x * referenceBarycentric b x
  have h₁₀' : moment 1 0 = 1 / 120 := by simpa only [moment, hb₁, hb] using h₀₁
  have h₂₀' : moment 2 0 = 1 / 120 := by simpa only [moment, hb₂, hb] using h₀₂
  have h₃₀' : moment 3 0 = 1 / 120 := by simpa only [moment, hb₃, hb] using h₀₃
  have h₁₂' : moment 1 2 = 1 / 120 := by simpa only [moment, hb₁, hb₂] using h₁₂
  have h₁₃' : moment 1 3 = 1 / 120 := by simpa only [moment, hb₁, hb₃] using h₁₃
  have h₂₃' : moment 2 3 = 1 / 120 := by simpa only [moment, hb₂, hb₃] using h₂₃
  have hcomm (a b : Fin 4) : moment a b = moment b a := by
    simp_rw [moment, mul_comm]
  change moment j k = _
  fin_cases j <;> fin_cases k <;> try contradiction
  · exact (hcomm 0 1).trans h₁₀'
  · exact (hcomm 0 2).trans h₂₀'
  · exact (hcomm 0 3).trans h₃₀'
  · exact h₁₀'
  · exact h₁₂'
  · exact h₁₃'
  · exact h₂₀'
  · exact (hcomm 2 1).trans h₁₂'
  · exact h₂₃'
  · exact h₃₀'
  · exact (hcomm 3 1).trans h₁₃'
  · exact (hcomm 3 2).trans h₂₃'

private theorem referenceBarycentric_erase_integral (r j : Fin 4) (hj : j ∈ facet r) :
    (∫ x in (Kref : Set V), ∏ k ∈ (facet r).erase j, referenceBarycentric k x) = 1 / 120 := by
  have hc : ((facet r).erase j).card = 2 := by
    rw [Finset.card_erase_of_mem hj, Finset.card_erase_of_mem (Finset.mem_univ r)]
    decide
  obtain ⟨a, b, hab, he⟩ := Finset.card_eq_two.1 hc
  rw [he]
  simpa only [Finset.prod_insert (Finset.notMem_singleton.2 hab), Finset.prod_singleton] using
    referenceBarycentric_pair_integral hab

private theorem integral_cell_pullback (i : I) (f : V → ℝ) :
    (∫ x in K i, f x) = |LinearMap.det (M.linear i : V →ₗ[ℝ] V)| *
      ∫ y in (Kref : Set V), f (M.linear i y + M.origin i) := by
  let A := M.linear i
  let c := M.origin i
  have hinj : Function.Injective (fun y : V => A y + c) :=
    fun _ _ h => A.injective (add_right_cancel h)
  have hderiv (y : V) : HasFDerivWithinAt (fun z : V => A z + c)
      A.toContinuousLinearMap (Kref : Set V) y :=
    (A.toContinuousLinearMap.hasFDerivAt.add_const c).hasFDerivWithinAt
  conv_lhs =>
    change ∫ x in (poissonAffineTetrahedron A c : Set V), f x
    rw [← poissonAffineTetrahedron_image A c]
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume
    referenceTetrahedron.isOpen.measurableSet (fun y _ => hderiv y) hinj.injOn, integral_smul]
  rfl

private theorem sum_physicalBarycentricDerivative_erase (i : I) (r : Fin 4) (a : V) :
    ∑ j ∈ facet r, Dλ(i, j) a = -Dλ(i, r) a := by
  have h := congrArg (fun D : V →L[ℝ] ℝ => D ((M.linear i).symm a))
    sum_referenceBarycentricDerivative
  simp only [sum_apply, zero_apply] at h
  apply eq_neg_of_add_eq_zero_left
  change ∑ j ∈ facet r, referenceBarycentricDerivative j ((M.linear i).symm a) +
    referenceBarycentricDerivative r ((M.linear i).symm a) = 0
  rwa [Finset.sum_erase_add _ _ (Finset.mem_univ _)]

/-- The cell integral of the directional derivative is the signed flux in
affine coordinates. The opposite barycentric gradient points inward. -/
theorem stokesTetrahedronLocalFaceBubble_integral_fderiv (i : I) (r : Fin 4) (a : V) :
    (∫ x in K i, fderiv ℝ (β(i, r)) x a) =
      -(9 / 40) * |LinearMap.det (M.linear i : V →ₗ[ℝ] V)| * Dλ(i, r) a := by
  rw [integral_cell_pullback M i]
  have he (y : V) (k : Fin 4) :
      λₚ(i, k) (M.linear i y + M.origin i) = referenceBarycentric k y := by
    rw [stokesTetrahedronPhysicalBarycentric, add_sub_cancel_right,
      ContinuousLinearEquiv.symm_apply_apply]
    rfl
  simp_rw [localFaceBubble_fderiv_apply M i r, he]
  rw [integral_const_mul, integral_finsetSum]
  · have hsum :
        (∑ j ∈ facet r, ∫ x in (Kref : Set V), Dλ(i, j) a *
          ∏ k ∈ (facet r).erase j, referenceBarycentric k x) =
          ∑ j ∈ facet r, Dλ(i, j) a * (1 / 120) := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [integral_const_mul, referenceBarycentric_erase_integral r j hj]
    rw [hsum, ← Finset.sum_mul, sum_physicalBarycentricDerivative_erase M i r a]
    ring
  · intro j _
    have hcont : Continuous (fun x : V => Dλ(i, j) a *
        ∏ k ∈ (facet r).erase j, referenceBarycentric k x) :=
      continuous_const.mul (continuous_finsetProd _ fun k _ => referenceBarycentric_continuous k)
    exact (hcont.continuousOn.integrableOn_compact
      isBounded_referenceTetrahedron.isCompact_closure).mono_set subset_closure

private theorem localBubble_contDiff (i : I) (r : Fin 4) : ContDiff ℝ 1 (β(i, r)) := by
  let A := (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toContinuousLinearEquiv
  exact (((MvPolynomial.contDiff_eval _).comp A.contDiff).of_le (by simp)).comp
    ((M.linear i).symm.contDiff.comp (contDiff_id.sub contDiff_const))


/-! ### The physical triangular surface measure -/

local notation "W" => FlowSpace 2
local notation "Tref" => EuclideanSpace.referenceTriangle

private def referenceVertex (r : Fin 4) : V := WithLp.toLp 2 (p1Node r)

private def referenceFaceEdge (r : Fin 4) (k : Fin 2) : V :=
  referenceVertex (r.succAbove k.succ) - referenceVertex (r.succAbove 0)

private def faceEdge (i : I) (r : Fin 4) (k : Fin 2) : V :=
  vertex(i, r.succAbove k.succ) - vertex(i, r.succAbove 0)

private theorem faceEdge_eq_map (i : I) (r : Fin 4) (k : Fin 2) :
    faceEdge M i r k = M.linear i (referenceFaceEdge r k) := by
  simp [faceEdge, referenceFaceEdge, referenceVertex, poissonTetrahedronVertex]

private def faceLinear (i : I) (r : Fin 4) : W →L[ℝ] V :=
  (ContinuousLinearMap.toSpanSingleton ℝ (faceEdge M i r 0)).comp (EuclideanSpace.proj 0) +
  (ContinuousLinearMap.toSpanSingleton ℝ (faceEdge M i r 1)).comp (EuclideanSpace.proj 1)

private def faceChart (i : I) (r : Fin 4) (t : W) : V :=
  vertex(i, r.succAbove 0) + faceLinear M i r t

private theorem faceChart_continuous (i : I) (r : Fin 4) : Continuous (faceChart M i r) :=
  continuous_const.add (faceLinear M i r).continuous

private theorem referenceBarycentric_eq_add (j : Fin 4) (x : V) :
    referenceBarycentric j x = referenceBarycentric j 0 + referenceBarycentricDerivative j x := by
  refine Fin.cases ?_ (fun k => ?_) j
  · change eval (fun k => x k) (bary (0 : Fin 4)) =
      eval (fun k : Fin 3 => (0 : V) k) (bary 0) + referenceBarycentricDerivative 0 x
    rw [eval_bary_zero, eval_bary_zero]
    simp [referenceBarycentricDerivative, sub_eq_add_neg]
  · change eval (fun k => x k) (bary k.succ) =
      eval (fun j : Fin 3 => (0 : V) j) (bary k.succ) + referenceBarycentricDerivative k.succ x
    rw [eval_bary_succ, eval_bary_succ]
    simp [referenceBarycentricDerivative]

private theorem physicalBarycentric_sub (i : I) (j : Fin 4) (x y : V) :
    λₚ(i, j) x - λₚ(i, j) y = Dλ(i, j) (x - y) := by
  change referenceBarycentric j ((M.linear i).symm (x - M.origin i)) -
    referenceBarycentric j ((M.linear i).symm (y - M.origin i)) = _
  rw [referenceBarycentric_eq_add j ((M.linear i).symm (x - M.origin i)),
    referenceBarycentric_eq_add j ((M.linear i).symm (y - M.origin i)),
    stokesTetrahedronPhysicalBarycentricDerivative, ContinuousLinearMap.comp_apply]
  change _ = referenceBarycentricDerivative j ((M.linear i).symm (x - y))
  simp only [map_sub]
  ring

private theorem physicalBarycentric_vertex (i : I) (j k : Fin 4) :
    λₚ(i, j) (vertex(i, k)) = if j = k then 1 else 0 := by
  rw [stokesTetrahedronPhysicalBarycentric, poissonTetrahedronVertex, add_sub_cancel_right,
    ContinuousLinearEquiv.symm_apply_apply]
  exact eval_bary_p1Node j k

/-- The barycentric derivative on a chord of two vertices is their nodal
coordinate difference. -/
theorem stokesTetrahedronBarycentricDerivative_vertex_sub (i : I) (r s t : Fin 4) :
    Dλ(i, r) (vertex(i, s) - vertex(i, t)) =
      (if r = s then 1 else 0) - (if r = t then 1 else 0) := by
  rw [← physicalBarycentric_sub, physicalBarycentric_vertex, physicalBarycentric_vertex]

private theorem physicalBarycentric_faceChart (i : I) (r j : Fin 4) (t : W) :
    λₚ(i, j) (faceChart M i r t) =
      (if j = r.succAbove 0 then 1 - t 0 - t 1 else 0) +
      (if j = r.succAbove 1 then t 0 else 0) + (if j = r.succAbove 2 then t 1 else 0) := by
  have h := physicalBarycentric_sub M i j (faceChart M i r t) (vertex(i, r.succAbove 0))
  have he (k : Fin 2) : Dλ(i, j) (faceEdge M i r k) =
      λₚ(i, j) (vertex(i, r.succAbove k.succ)) - λₚ(i, j) (vertex(i, r.succAbove 0)) :=
    (physicalBarycentric_sub M i j _ _).symm
  rw [faceChart, add_sub_cancel_left] at h
  change λₚ(i, j) (faceChart M i r t) - λₚ(i, j) (vertex(i, r.succAbove 0)) = _ at h
  change _ = Dλ(i, j) (t 0 • faceEdge M i r 0 + t 1 • faceEdge M i r 1) at h
  simp only [map_add, map_smul, smul_eq_mul, he, physicalBarycentric_vertex] at h
  rw [eq_add_of_sub_eq h]
  rw [show (0 : Fin 2).succ = (1 : Fin 3) from rfl,
    show (1 : Fin 2).succ = (2 : Fin 3) from rfl]
  by_cases h₀ : j = r.succAbove 0 <;> by_cases h₁ : j = r.succAbove 1 <;>
    by_cases h₂ : j = r.succAbove 2 <;> simp [h₀, h₁, h₂] <;> ring

private theorem facet_eq_map (r : Fin 4) :
    facet r = Finset.univ.map r.succAboveEmb := by
  ext k
  simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_map, true_and,
    Fin.succAboveEmb_apply]
  change k ≠ r ↔ k ∈ Set.range r.succAbove
  rw [Fin.range_succAbove, mem_compl_iff, mem_singleton_iff]

private theorem localFaceBubble_faceChart (i : I) (r : Fin 4) (t : W) :
    β(i, r) (faceChart M i r t) = stokesTriangleReferenceBubble t := by
  rw [stokesTetrahedronLocalFaceBubble_apply, facet_eq_map, Finset.prod_map, Fin.prod_univ_three,
    stokesTriangleReferenceBubble_apply]
  have hn {a b : Fin 3} (h : a ≠ b) : r.succAbove a ≠ r.succAbove b :=
    Fin.succAbove_right_injective.ne h
  simp [Fin.succAboveEmb_apply, physicalBarycentric_faceChart, hn (by decide : (0 : Fin 3) ≠ 1),
    hn (by decide : (0 : Fin 3) ≠ 2), hn (by decide : (1 : Fin 3) ≠ 0),
    hn (by decide : (1 : Fin 3) ≠ 2), hn (by decide : (2 : Fin 3) ≠ 0),
    hn (by decide : (2 : Fin 3) ≠ 1), mul_assoc]

private theorem faceChart_image (i : I) (r : Fin 4) :
    faceChart M i r '' (Tref : Set W) = openFace(i, r) := by
  have hz (t : W) : λₚ(i, r) (faceChart M i r t) = 0 := by
    simp [physicalBarycentric_faceChart, Ne.symm (Fin.succAbove_ne r (0 : Fin 3)),
      Ne.symm (Fin.succAbove_ne r (1 : Fin 3)), Ne.symm (Fin.succAbove_ne r (2 : Fin 3))]
  have h₀ (t : W) : λₚ(i, r.succAbove 0) (faceChart M i r t) = 1 - t 0 - t 1 := by
    simp [physicalBarycentric_faceChart]
  have h₁ (t : W) : λₚ(i, r.succAbove 1) (faceChart M i r t) = t 0 := by
    simp [physicalBarycentric_faceChart]
  have h₂ (t : W) : λₚ(i, r.succAbove 2) (faceChart M i r t) = t 1 := by
    simp [physicalBarycentric_faceChart]
  have covers {j : Fin 4} (hj : j ≠ r) : ∃ k, r.succAbove k = j := by
    change j ∈ Set.range r.succAbove
    simpa only [Fin.range_succAbove, mem_compl_iff, mem_singleton_iff] using hj
  ext x
  constructor
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨hp, hq, hs⟩ := mem_referenceTriangle.1 ht
    have hpos (j : Fin 4) (hj : j ≠ r) : 0 < λₚ(i, j) (faceChart M i r t) := by
      obtain ⟨k, rfl⟩ := covers hj
      fin_cases k
      · have he := h₀ t
        change 0 < λₚ(i, r.succAbove 0) (faceChart M i r t)
        rw [he]
        linarith
      · exact (h₁ t).symm ▸ hp
      · exact (h₂ t).symm ▸ hq
    refine ⟨⟨fun j => ?_, fun j hj => ?_⟩, hpos⟩
    · by_cases hj : j = r
      · subst j
        exact (hz t).symm ▸ le_rfl
      · exact (hpos j hj).le
    · have h : j = r := by simpa using hj
      subst j
      exact hz t
  · intro hx
    let t : W := !₂[λₚ(i, r.succAbove 1) x, λₚ(i, r.succAbove 2) x]
    have hsum : (∑ j : Fin 4, λₚ(i, j) x) = 1 := sum_bary _
    have hr : λₚ(i, r) x = 0 := hx.1.2 r (Finset.notMem_erase _ _)
    have hsum' : λₚ(i, r.succAbove 0) x + t 0 + t 1 = 1 := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ r), facet_eq_map, Finset.sum_map,
        Fin.sum_univ_three, hr, add_zero] at hsum
      exact hsum
    have ht₁ : 0 < t 0 := hx.2 _ (Fin.succAbove_ne _ _)
    have ht₂ : 0 < t 1 := hx.2 _ (Fin.succAbove_ne _ _)
    have ht₀ : 0 < λₚ(i, r.succAbove 0) x := hx.2 _ (Fin.succAbove_ne _ _)
    refine ⟨t, mem_referenceTriangle.2 ⟨ht₁, ht₂, by linarith⟩, ?_⟩
    have hcoord (j : Fin 4) : λₚ(i, j) (faceChart M i r t) = λₚ(i, j) x := by
      by_cases hj : j = r
      · subst j
        exact (hz t).trans hr.symm
      obtain ⟨k, rfl⟩ := covers hj
      fin_cases k
      · have h := h₀ t
        change λₚ(i, r.succAbove 0) (faceChart M i r t) = λₚ(i, r.succAbove 0) x
        rw [h]
        linarith
      · exact h₁ t
      · exact h₂ t
    apply (sub_left_inj : faceChart M i r t - M.origin i = x - M.origin i ↔ _).1
    apply (M.linear i).symm.injective
    ext k
    simpa only [stokesTetrahedronPhysicalBarycentric, eval_bary_succ] using hcoord k.succ

/-- Euclidean surface measure on the whole physical facet, given by the affine
triangle chart with its Gram area density. The edges have zero surface measure. -/
def stokesTetrahedronFaceMeasure (i : I) (r : Fin 4) : Measure V :=
  ENNReal.ofReal (gram (faceLinear M i r)) •
    Measure.map (faceChart M i r) (volume.restrict (Tref : Set W))

private theorem hausdorff_faceChart (i : I) (r : Fin 4) (t : Set W) :
    (μHE[2] : Measure V) (faceChart M i r '' t) =
      ENNReal.ofReal (gram (faceLinear M i r)) * volume t := by
  let c := vertex(i, r.succAbove 0)
  have himage : faceChart M i r '' t =
      (fun x : V => c + x) '' (faceLinear M i r '' t) :=
    (image_image (fun x : V => c + x) (faceLinear M i r) t).symm
  have hc : Isometry (fun x : V => c + x) := by
    apply Isometry.of_dist_eq
    intro x y
    simp only [dist_eq_norm, add_sub_add_left_eq_sub]
  rw [himage, hc.euclideanHausdorffMeasure_image, gram_eq_normDet]
  have h := (faceLinear M i r).toLinearMap.euclideanHausdorffMeasure_image_eq_normDet_mul_volume t
  simpa only [finrank_euclideanSpace_fin, ContinuousLinearMap.coe_coe] using h

/-- The Gram-weighted affine chart measure is the intrinsic normalized two-dimensional
Hausdorff measure restricted to the relative interior of the physical facet. -/
theorem stokesTetrahedronFaceMeasure_eq_hausdorff (i : I) (r : Fin 4) :
    stokesTetrahedronFaceMeasure M i r = (μHE[2] : Measure V).restrict (openFace(i, r)) := by
  refine Measure.ext fun s hs => ?_
  have hpre := (faceChart_continuous M i r).measurable hs
  calc
    stokesTetrahedronFaceMeasure M i r s =
        ENNReal.ofReal (gram (faceLinear M i r)) *
          volume (faceChart M i r ⁻¹' s ∩ (Tref : Set W)) := by
      rw [stokesTetrahedronFaceMeasure, Measure.smul_apply, smul_eq_mul,
        Measure.map_apply (faceChart_continuous M i r).measurable hs, Measure.restrict_apply hpre]
    _ = (μHE[2] : Measure V) (faceChart M i r '' (faceChart M i r ⁻¹' s ∩ (Tref : Set W))) :=
      (hausdorff_faceChart M i r _).symm
    _ = _ := by rw [image_preimage_inter, faceChart_image, Measure.restrict_apply hs]

/-- Physical area of the triangular facet, measured using its affine surface chart. -/
def stokesTetrahedronFaceArea (i : I) (r : Fin 4) : ℝ :=
  (stokesTetrahedronFaceMeasure M i r).real univ

/-- The affine surface measure is carried by the relative interior of the physical facet. -/
theorem stokesTetrahedronFaceMeasure_compl_openFace (i : I) (r : Fin 4) :
    stokesTetrahedronFaceMeasure M i r (openFace(i, r))ᶜ = 0 := by
  have hm : MeasurableSet (openFace(i, r)) := by
    rw [← faceChart_image M i r]
    have hi : Function.Injective (faceChart M i r) := by
      intro x y he
      ext k
      have h₁ : x 0 = y 0 := by
        simpa [physicalBarycentric_faceChart] using congrArg (λₚ(i, r.succAbove 1)) he
      have h₂ : x 1 = y 1 := by
        simpa [physicalBarycentric_faceChart] using congrArg (λₚ(i, r.succAbove 2)) he
      fin_cases k
      · exact h₁
      · exact h₂
    exact ((faceChart_continuous M i r).measurable.measurableEmbedding hi).measurableSet_image.2
      referenceTriangle.isOpen.measurableSet
  rw [stokesTetrahedronFaceMeasure_eq_hausdorff, Measure.restrict_apply hm.compl,
    compl_inter_self, measure_empty]

private theorem referenceTriangle_volume_real : volume.real (Tref : Set W) = 1 / 2 := by
  calc
    _ = ∫ _ : W in (Tref : Set W), (1 : ℝ) := by rw [setIntegral_const, smul_eq_mul, mul_one]
    _ = _ := by
      rw [integral_referenceTriangle_eq
        (continuous_const.continuousOn.integrableOn_compact
          isBounded_referenceTriangle.isCompact_closure |>.mono_set subset_closure)]
      simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
      have hd (x : ℝ) : HasDerivAt (fun y : ℝ => y - y ^ 2 / 2) (1 - x) x := by
        convert (hasDerivAt_id x).sub (((hasDerivAt_id x).pow 2).div_const 2) using 1
        · funext y
          simp [id]
        · simp
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
        ((continuous_const.sub continuous_id).intervalIntegrable _ _)]
      norm_num

/-- The area is half the Gram density of the standard affine facet chart. -/
private theorem faceArea_eq_gram (i : I) (r : Fin 4) :
    stokesTetrahedronFaceArea M i r = gram (faceLinear M i r) / 2 := by
  rw [stokesTetrahedronFaceArea, stokesTetrahedronFaceMeasure, measureReal_def, Measure.smul_apply,
    smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (gram_nonneg _),
    Measure.map_apply (faceChart_continuous M i r).measurable MeasurableSet.univ,
    preimage_univ, Measure.restrict_apply_univ, ← measureReal_def, referenceTriangle_volume_real]
  ring

/-- The exact cubic bubble surface integral is nine twentieths of the physical face area. -/
theorem stokesTetrahedronLocalFaceBubble_integral_face (i : I) (r : Fin 4) :
    (∫ x, β(i, r) x ∂stokesTetrahedronFaceMeasure M i r) =
      (9 / 20) * stokesTetrahedronFaceArea M i r := by
  rw [stokesTetrahedronFaceMeasure, integral_smul_measure,
    ENNReal.toReal_ofReal (gram_nonneg _), smul_eq_mul,
    integral_map (faceChart_continuous M i r).aemeasurable
      (localBubble_contDiff M i r).continuous.aestronglyMeasurable,
    faceArea_eq_gram]
  simp_rw [localFaceBubble_faceChart, stokesTriangleReferenceBubble_integral]
  ring


/-! ### Orientation of the physical face flux -/

private def barycentricGradient (i : I) (r : Fin 4) : V :=
  (InnerProductSpace.toDual ℝ V).symm (Dλ(i, r))

private theorem barycentricGradient_inner (i : I) (r : Fin 4) (a : V) :
    ⟪barycentricGradient M i r, a⟫_ℝ = Dλ(i, r) a :=
  InnerProductSpace.toDual_symm_apply

private theorem barycentricDerivative_across (i : I) (r : Fin 4) :
    Dλ(i, r) (vertex(i, r) - vertex(i, r.succAbove 0)) = 1 := by
  rw [← physicalBarycentric_sub, physicalBarycentric_vertex, physicalBarycentric_vertex]
  simp [Ne.symm (Fin.succAbove_ne r (0 : Fin 3))]

private theorem vertex_mem_poissonFace (i : I) (s : Finset (Fin 4)) (k : Fin 4) :
    vertex(i, k) ∈ poissonTetrahedronFace (M.linear i) (M.origin i) s ↔ k ∈ s := by
  change (fun j : Fin 3 => (M.linear i).symm
    (vertex(i, k) - M.origin i) j) ∈ referenceFace s ↔ _
  rw [poissonTetrahedronVertex, add_sub_cancel_right, ContinuousLinearEquiv.symm_apply_apply]
  exact p1Node_mem_face_iff s k

private theorem facet_subset_vertices_of_mem (i : I) (r : Fin 4)
    {u : Finset (Fin 4)} {x : V} (hx : x ∈ openFace(i, r))
    (hu : x ∈ poissonTetrahedronFace (M.linear i) (M.origin i) u) : facet r ⊆ u := by
  intro k hk
  by_contra hn
  exact (hx.2 k (Finset.mem_erase.1 hk).1).ne' (hu.2 k hn)

private theorem shared_face_is_facet (i j : I) (r : Fin 4) (hij : i ≠ j)
    {x : V} (hx : x ∈ openFace(i, r)) (hj : x ∈ closure (K j)) :
    ∃ s : Fin 4, closure (K i) ∩ closure (K j) = face(i, r) ∧
      closure (K i) ∩ closure (K j) = face(j, s) ∧
      (fun k => vertex(i, k)) '' (facet r : Set (Fin 4)) =
        (fun k => vertex(j, k)) '' (facet s : Set (Fin 4)) := by
  classical
  obtain ⟨u, v, huv, hv⟩ := M.shared_faces i j
  change closure (K i) ∩ closure (K j) =
    poissonTetrahedronFace (M.linear i) (M.origin i) u at huv
  obtain ⟨u', v', huv', _⟩ := M.shared_faces j i
  change closure (K j) ∩ closure (K i) =
    poissonTetrahedronFace (M.linear j) (M.origin j) u' at huv'
  rw [inter_comm] at huv'
  have proper {a b : I} {w : Finset (Fin 4)} (hab : a ≠ b)
      (hw : closure (K a) ∩ closure (K b) =
        poissonTetrahedronFace (M.linear a) (M.origin a) w) : w ≠ Finset.univ := by
    intro he
    let z : V := WithLp.toLp 2 (fun _ : Fin 3 => (1 / 4 : ℝ))
    have hz : z ∈ Kref := mem_referenceTetrahedron.2 (by
      constructor <;> norm_num [z])
    let y := M.linear a z + M.origin a
    have hy : y ∈ K a := (poissonAffineTetrahedron_image (M.linear a) (M.origin a)) ▸
      (mem_image_of_mem _ hz)
    have hyc := subset_closure hy
    have hyw : y ∈ poissonTetrahedronFace (M.linear a) (M.origin a) w := by
      refine ⟨fun k => barycentric_nonneg M a hyc k, ?_⟩
      simp [he]
    exact ((M.partition.cell a).isOpen.frontier_eq ▸
      frontier_of_mem_closed_inter M hab (hw ▸ hyw)).2 hy
  have hru : facet r = u := by
    have hsub := facet_subset_vertices_of_mem M i r hx
      (huv ▸ (show x ∈ closure (K i) ∩ closure (K j) from
        ⟨stokesTetrahedronOpenFace_subset_closure M i r hx, hj⟩))
    apply Finset.Subset.antisymm hsub
    intro k hk
    by_contra hn
    have hkr : k = r := by simpa using hn
    subst k
    apply proper hij huv
    exact Finset.eq_univ_of_forall fun a => by
      by_cases har : a = r
      · exact har ▸ hk
      · exact hsub (Finset.mem_erase.2 ⟨har, Finset.mem_univ _⟩)
  have hsub : v ⊆ u' := by
    intro k hk
    have hmem : vertex(j, k) ∈ (fun l => vertex(j, l)) '' (v : Set (Fin 4)) :=
      mem_image_of_mem _ hk
    rw [← hv] at hmem
    obtain ⟨l, hl, he⟩ := hmem
    apply (vertex_mem_poissonFace M j u' k).1
    rw [← he, ← huv', huv]
    exact (vertex_mem_poissonFace M i u l).2 hl
  have hcard : u.card = v.card := by
    have h := congrArg Set.ncard hv
    simpa only [Set.ncard_image_of_injective _ (vertex_injective M _), Set.ncard_coe_finset]
      using h
  have hvc : v.card = 3 := by
    rw [← hcard, ← hru, Finset.card_erase_of_mem (Finset.mem_univ r)]
    decide
  have hproper := proper hij.symm (inter_comm _ _ ▸ huv')
  have hu'c : u'.card ≤ 3 := by
    have hn := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2
      ⟨Finset.subset_univ u', hproper⟩)
    simpa using Nat.le_of_lt_succ hn
  have hvu' : v = u' := Finset.eq_of_subset_of_card_le hsub (hvc ▸ hu'c)
  obtain ⟨s, hs⟩ : ∃ s : Fin 4, s ∉ u' := by
    by_contra! he
    exact hproper (Finset.eq_univ_of_forall he)
  have hsu' : u' = facet s := by
    apply Finset.eq_of_subset_of_card_le
    · exact fun k hk => Finset.mem_erase.2 ⟨fun h => hs (h ▸ hk), Finset.mem_univ _⟩
    · rw [← hvu', hvc, Finset.card_erase_of_mem (Finset.mem_univ s)]
      decide
  refine ⟨s, hru ▸ huv, hsu' ▸ huv', ?_⟩
  rw [hru, ← hsu', ← hvu', hv]

private theorem mem_openFace_of_shared {i j : I} {r s : Fin 4} {x : V}
    (hi : closure (K i) ∩ closure (K j) = face(i, r))
    (hj : closure (K i) ∩ closure (K j) = face(j, s))
    (hv : (fun k => vertex(i, k)) '' (facet r : Set (Fin 4)) =
      (fun k => vertex(j, k)) '' (facet s : Set (Fin 4)))
    (hx : x ∈ openFace(i, r)) : x ∈ openFace(j, s) := by
  have hcommon : x ∈ closure (K i) ∩ closure (K j) := hi.symm ▸ hx.1
  refine ⟨hj ▸ hcommon, fun k hk => ?_⟩
  have hmem : vertex(j, k) ∈ (fun l => vertex(j, l)) '' (facet s : Set (Fin 4)) :=
    mem_image_of_mem _ (Finset.mem_erase.2 ⟨hk, Finset.mem_univ _⟩)
  rw [← hv] at hmem
  obtain ⟨l, hl, he⟩ := hmem
  exact (barycentric_eq_on_overlap M he hcommon) ▸ hx.2 l (Finset.mem_erase.1 hl).1

private theorem barycentric_along (i : I) (r : Fin 4) (x a : V) (t : ℝ) :
    λₚ(i, r) (x + t • a) = λₚ(i, r) x + t * Dλ(i, r) a := by
  have h := physicalBarycentric_sub M i r (x + t • a) x
  rw [add_sub_cancel_left, map_smul, smul_eq_mul] at h
  linarith

private theorem eventually_barycentric_pos (i : I) (r : Fin 4) {x : V}
    (hx : x ∈ openFace(i, r)) (a : V) :
    ∀ᶠ t : ℝ in 𝓝 0, ∀ k ≠ r, 0 < λₚ(i, k) (x + t • a) := by
  apply Filter.eventually_all.2
  intro k
  by_cases hk : k = r
  · exact Filter.Eventually.of_forall (fun _ h => (h hk).elim)
  have hc : Continuous (fun t : ℝ => λₚ(i, k) x + t * Dλ(i, k) a) :=
    continuous_const.add (continuous_id.mul continuous_const)
  have h : ∀ᶠ t : ℝ in 𝓝 0, 0 < λₚ(i, k) x + t * Dλ(i, k) a :=
    hc.continuousAt (Ioi_mem_nhds (by simpa using hx.2 k hk))
  exact h.mono fun t ht _ => (barycentric_along M i k x a t).symm ▸ ht

private theorem exists_pos_of_eventually_zero {p : ℝ → Prop} (h : ∀ᶠ t in 𝓝 0, p t) :
    ∃ t > 0, p t := by
  have hh : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Ioi 0 := self_mem_nhdsWithin
  exact (hh.and (h.filter_mono nhdsWithin_le_nhds)).exists

private theorem barycentricDerivative_to_opposite (i : I) (r : Fin 4) {x : V}
    (hx : x ∈ openFace(i, r)) : Dλ(i, r) (vertex(i, r) - x) = 1 := by
  have hz : λₚ(i, r) x = 0 := hx.1.2 r (Finset.notMem_erase _ _)
  rw [← physicalBarycentric_sub, physicalBarycentric_vertex, hz, sub_zero]
  simp

private theorem inward_step_mem_cell (i : I) (r : Fin 4) {x a : V} {t : ℝ}
    (hx : x ∈ openFace(i, r)) (ht : 0 < t) (ha : 0 < Dλ(i, r) a)
    (hnear : ∀ k ≠ r, 0 < λₚ(i, k) (x + t • a)) : x + t • a ∈ K i := by
  apply mem_cell_of_barycentric_pos M i
  intro k
  by_cases hk : k = r
  · subst k
    have hz : λₚ(i, r) x = 0 := hx.1.2 r (Finset.notMem_erase _ _)
    simpa only [barycentric_along, hz, zero_add] using mul_pos ht ha
  · exact hnear k hk

private theorem derivative_opposes_of_shared_facet {i j : I} {r s : Fin 4} {x : V}
    (hij : i ≠ j) (hface : face(i, r) = face(j, s))
    (hxi : x ∈ openFace(i, r)) (hxj : x ∈ openFace(j, s)) :
    ∃ c : ℝ, c < 0 ∧ Dλ(j, s) = c • Dλ(i, r) := by
  have hzi : λₚ(i, r) x = 0 := hxi.1.2 r (Finset.notMem_erase _ _)
  have hzj : λₚ(j, s) x = 0 := hxj.1.2 s (Finset.notMem_erase _ _)
  have hker (a : V) (ha : Dλ(i, r) a = 0) : Dλ(j, s) a = 0 := by
    obtain ⟨t, ht, hnear⟩ := exists_pos_of_eventually_zero
      (eventually_barycentric_pos M i r hxi a)
    have hi : λₚ(i, r) (x + t • a) = 0 := by
      rw [barycentric_along, hzi, ha, mul_zero, add_zero]
    have hm : x + t • a ∈ face(i, r) := by
      refine ⟨fun k => ?_, fun k hk => ?_⟩
      · change 0 ≤ λₚ(i, k) (x + t • a)
        by_cases hk : k = r
        · simpa only [hk, hi] using (le_refl (0 : ℝ))
        · exact (hnear k hk).le
      · change λₚ(i, k) (x + t • a) = 0
        have hkr : k = r := by simpa using hk
        simpa only [hkr] using hi
    rw [hface] at hm
    have hz := hm.2 s (Finset.notMem_erase _ _)
    change λₚ(j, s) (x + t • a) = 0 at hz
    rw [barycentric_along, hzj, zero_add] at hz
    exact (mul_eq_zero.1 hz).resolve_left ht.ne'
  let a := vertex(i, r) - x
  have ha : Dλ(i, r) a = 1 := barycentricDerivative_to_opposite M i r hxi
  let c := Dλ(j, s) a
  have hc : Dλ(j, s) = c • Dλ(i, r) := by
    ext b
    have hk := hker (b - Dλ(i, r) b • a) (by
      rw [map_sub, map_smul, smul_eq_mul, ha, mul_one, sub_self])
    rw [map_sub, map_smul, smul_eq_mul] at hk
    change Dλ(j, s) b = c * Dλ(i, r) b
    change Dλ(j, s) b - Dλ(i, r) b * c = 0 at hk
    linarith
  refine ⟨c, ?_, hc⟩
  have hc0 : c ≠ 0 := by
    intro hz
    rw [hz, zero_smul] at hc
    have h := barycentricDerivative_across M j s
    rw [hc, zero_apply] at h
    exact zero_ne_one h
  by_contra! hnonneg
  have hpos := lt_of_le_of_ne hnonneg (Ne.symm hc0)
  obtain ⟨t, ht, hi, hj⟩ := exists_pos_of_eventually_zero
    ((eventually_barycentric_pos M i r hxi a).and (eventually_barycentric_pos M j s hxj a))
  have hdi : 0 < Dλ(i, r) a := by rw [ha]; exact zero_lt_one
  exact Set.disjoint_left.1 (M.partition.cell_disjoint hij)
    (inward_step_mem_cell M i r hxi ht hdi hi) (inward_step_mem_cell M j s hxj ht hpos hj)

private theorem exists_other_closed_cell_of_openFace [Finite I] {i : I} {r : Fin 4}
    {x : V} (hx : x ∈ openFace(i, r)) (hΩ : x ∈ (Ω : Set V)) :
    ∃ j ≠ i, x ∈ closure (K j) := by
  classical
  by_contra! hn
  let rival := ⋃ j : {j : I // j ≠ i}, closure (K j.val)
  let N := (Ω : Set V) \ rival
  have hopen : IsOpen N := Ω.isOpen.sdiff (isClosed_iUnion_of_finite (fun _ => isClosed_closure))
  have hxN : x ∈ N := ⟨hΩ, fun h => by
    obtain ⟨j, hj⟩ := mem_iUnion.1 h
    exact hn j.val j.property hj⟩
  have hN : N ⊆ closure (K i) := by
    intro y hy
    have hcl : y ∈ closure (Ω : Set V) := subset_closure hy.1
    rw [M.partition.closure_eq] at hcl
    obtain ⟨j, hj⟩ := mem_iUnion.1 hcl
    by_cases hji : j = i
    · exact hji ▸ hj
    · exact (hy.2 (mem_iUnion.2 ⟨⟨j, hji⟩, hj⟩)).elim
  let a := vertex(i, r) - x
  have ha : Dλ(i, r) a = 1 := barycentricDerivative_to_opposite M i r hx
  have hc : Continuous (fun t : ℝ => x + t • (-a)) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have ht : ∀ᶠ t : ℝ in 𝓝 0, x + t • (-a) ∈ N :=
    hc.continuousAt (hopen.mem_nhds (by simpa using hxN))
  obtain ⟨t, hp, htN⟩ := exists_pos_of_eventually_zero ht
  have hnonneg := barycentric_nonneg M i (hN htN) r
  have hz : λₚ(i, r) x = 0 := hx.1.2 r (Finset.notMem_erase _ _)
  rw [barycentric_along, hz, map_neg, ha] at hnonneg
  linarith

private theorem only_two_of_shared_facet {i j : I} {r s : Fin 4}
    (hij : i ≠ j) (hi : closure (K i) ∩ closure (K j) = face(i, r))
    (hj : closure (K i) ∩ closure (K j) = face(j, s))
    (hv : (fun k => vertex(i, k)) '' (facet r : Set (Fin 4)) =
      (fun k => vertex(j, k)) '' (facet s : Set (Fin 4)))
    (l : I) (hli : l ≠ i) (hlj : l ≠ j) :
    Disjoint (openFace(i, r)) (closure (K l)) := by
  refine Set.disjoint_left.2 fun x hxi hxl => ?_
  have hxj := mem_openFace_of_shared M hi hj hv hxi
  obtain ⟨w, hi', hl, hv'⟩ := shared_face_is_facet M i l r hli.symm hxi hxl
  have hxw := mem_openFace_of_shared M hi' hl hv' hxi
  obtain ⟨c, hc, he⟩ := derivative_opposes_of_shared_facet M hij (hi.symm.trans hj) hxi hxj
  obtain ⟨d, hd, he'⟩ := derivative_opposes_of_shared_facet M hli.symm (hi'.symm.trans hl) hxi hxw
  let a := -(vertex(i, r) - x)
  have ha : Dλ(i, r) a = -1 := by
    rw [show a = -(vertex(i, r) - x) from rfl, map_neg, barycentricDerivative_to_opposite M i r hxi]
  have hja : 0 < Dλ(j, s) a := by
    rw [he, smul_apply, smul_eq_mul, ha, mul_neg_one]
    exact neg_pos.2 hc
  have hla : 0 < Dλ(l, w) a := by
    rw [he', smul_apply, smul_eq_mul, ha, mul_neg_one]
    exact neg_pos.2 hd
  obtain ⟨t, ht, hnearj, hnearl⟩ := exists_pos_of_eventually_zero
    ((eventually_barycentric_pos M j s hxj a).and (eventually_barycentric_pos M l w hxw a))
  exact Set.disjoint_left.1 (M.partition.cell_disjoint hlj)
    (inward_step_mem_cell M l w hxw ht hla hnearl) (inward_step_mem_cell M j s hxj ht hja hnearj)

private theorem barycentricGradient_ne_zero (i : I) (r : Fin 4) :
    barycentricGradient M i r ≠ 0 := by
  intro h
  have he := barycentricGradient_inner M i r (vertex(i, r) - vertex(i, r.succAbove 0))
  rw [h, inner_zero_left, barycentricDerivative_across M i r] at he
  exact zero_ne_one he

/-- The outward unit normal of the facet, directed away from its opposite vertex. -/
def stokesTetrahedronFaceOutwardNormal (i : I) (r : Fin 4) : V :=
  -(‖barycentricGradient M i r‖⁻¹ • barycentricGradient M i r)

local notation "normal(" i ", " r ")" => stokesTetrahedronFaceOutwardNormal M i r

private theorem outwardNormal_inner (i : I) (r : Fin 4) (a : V) :
    ⟪normal(i, r), a⟫_ℝ = -(‖barycentricGradient M i r‖⁻¹ * Dλ(i, r) a) := by
  rw [stokesTetrahedronFaceOutwardNormal, inner_neg_left, real_inner_smul_left,
    barycentricGradient_inner M i r]

/-- The outward vector has unit length, is normal to all face chords, and points
away from the opposite vertex. -/
theorem stokesTetrahedronFaceOutwardNormal_geometry (i : I) (r : Fin 4) :
    ‖normal(i, r)‖ = 1 ∧
      (∀ x ∈ face(i, r), ∀ y ∈ face(i, r), ⟪normal(i, r), x - y⟫_ℝ = 0) ∧
      ⟪normal(i, r), vertex(i, r) - vertex(i, r.succAbove 0)⟫_ℝ < 0 := by
  have hp : 0 < ‖barycentricGradient M i r‖ := norm_pos_iff.2
    (barycentricGradient_ne_zero M i r)
  refine ⟨?_, ?_, ?_⟩
  · rw [stokesTetrahedronFaceOutwardNormal, norm_neg, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.2 hp.le), inv_mul_cancel₀ hp.ne']
  · intro x hx y hy
    have h (z : V) (hz : z ∈ face(i, r)) : λₚ(i, r) z = 0 :=
      hz.2 r (Finset.notMem_erase _ _)
    rw [outwardNormal_inner M i r, ← physicalBarycentric_sub, h x hx, h y hy]
    simp
  · rw [outwardNormal_inner M i r, barycentricDerivative_across M i r, mul_one]
    exact neg_lt_zero.2 (inv_pos.2 hp)

/-- The perpendicular height of a tetrahedron over the specified facet. -/
def stokesTetrahedronFaceHeight (i : I) (r : Fin 4) : ℝ :=
  ‖barycentricGradient M i r‖⁻¹

/-- Each height is positive since its physical barycentric derivative is nonzero. -/
theorem stokesTetrahedronFaceHeight_pos (i : I) (r : Fin 4) :
    0 < stokesTetrahedronFaceHeight M i r :=
  inv_pos.2 (norm_pos_iff.2 (barycentricGradient_ne_zero M i r))

/-- The reciprocal height is bounded by three times the inverse chart norm. -/
theorem stokesTetrahedronFaceHeight_inv_le (i : I) (r : Fin 4) :
    (stokesTetrahedronFaceHeight M i r)⁻¹ ≤ 3 * ‖(M.linear i).symm.toContinuousLinearMap‖ := by
  rw [stokesTetrahedronFaceHeight, inv_inv,
    show ‖barycentricGradient M i r‖ = ‖Dλ(i, r)‖ from
      (InnerProductSpace.toDual ℝ V).symm.norm_map _]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_right (referenceBarycentricDerivative_norm_le r) (norm_nonneg _))

/-- The radial vector from vertex `r` has normal component equal to the height
on the opposite facet, and is tangent to each facet containing that vertex. -/
theorem stokesTetrahedron_inner_outward_sub_vertex (i : I) (r s : Fin 4) {x : V}
    (hx : x ∈ openFace(i, s)) :
    ⟪normal(i, s), x - vertex(i, r)⟫_ℝ =
      if s = r then stokesTetrahedronFaceHeight M i r else 0 := by
  have hz : λₚ(i, s) x = 0 := hx.1.2 s (Finset.notMem_erase _ _)
  rw [outwardNormal_inner, ← physicalBarycentric_sub, hz, physicalBarycentric_vertex]
  by_cases h : s = r
  · subst s
    simp [stokesTetrahedronFaceHeight]
  · simp [h]

/-- A point of the open cell is at distance at most twice the forward chart
norm from each of its vertices. -/
theorem stokesTetrahedron_norm_sub_vertex_le (i : I) (r : Fin 4) {x : V} (hx : x ∈ K i) :
    ‖x - vertex(i, r)‖ ≤ 2 * ‖(M.linear i).toContinuousLinearMap‖ := by
  let y := (M.linear i).symm (x - M.origin i)
  have hy : y ∈ Kref := by
    change (M.linear i).symm x + -(M.linear i).symm (M.origin i) ∈ Kref at hx
    simpa only [y, map_sub, sub_eq_add_neg] using hx
  obtain ⟨hnonneg, hsum⟩ := mem_referenceTetrahedron.1 hy
  have hsum' : ∑ k, y k ≤ 1 := by
    simpa only [Fin.sum_univ_three] using hsum.le
  have hy₁ (k : Fin 3) : y k ≤ 1 :=
    (Finset.single_le_sum (f := fun j : Fin 3 => y j) (fun j _ => (hnonneg j).le)
      (Finset.mem_univ k)).trans hsum'
  have hnormy : ‖y‖ ≤ 1 := by
    rw [PiLp.norm_eq_of_L2]
    apply Real.sqrt_le_one.2
    calc
      (∑ k : Fin 3, ‖y k‖ ^ 2) ≤ ∑ k : Fin 3, y k := by
        apply Finset.sum_le_sum
        intro k _
        rw [Real.norm_of_nonneg (hnonneg k).le, sq]
        exact (mul_le_mul_of_nonneg_left (hy₁ k) (hnonneg k).le).trans_eq (mul_one _)
      _ ≤ 1 := hsum'
  have hnormv : ‖referenceVertex r‖ ≤ 1 := by
    refine Fin.cases ?_ (fun k => ?_) r
    · have he : referenceVertex 0 = 0 := by
        ext k
        simp [referenceVertex, p1Node, point]
      simp [he]
    · have he : referenceVertex k.succ = single k 1 := by
        ext l
        simp [referenceVertex, p1Node, point, eq_comm]
      simp [he, PiLp.norm_single]
  have hmap : x - vertex(i, r) = M.linear i (y - referenceVertex r) := by
    simp [poissonTetrahedronVertex, y, referenceVertex, map_sub]
    abel
  rw [hmap]
  calc
    ‖M.linear i (y - referenceVertex r)‖ ≤
        ‖(M.linear i).toContinuousLinearMap‖ * ‖y - referenceVertex r‖ :=
      (M.linear i).toContinuousLinearMap.le_opNorm _
    _ ≤ 2 * ‖(M.linear i).toContinuousLinearMap‖ := by
      rw [mul_comm 2]
      exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (by linarith)) (norm_nonneg _)

private def crossVector (u v : V) : V := WithLp.toLp 2 (u.ofLp ⨯₃ v.ofLp)

private theorem cross_inner_eq_det (u v a : V) :
    ⟪crossVector u v, a⟫_ℝ = Matrix.det (Matrix.of ![a.ofLp, u.ofLp, v.ofLp]) := by
  rw [inner_eq_star_dotProduct, star_trivial]
  exact triple_product_eq_det a.ofLp u.ofLp v.ofLp

private theorem cross_inner_map (A : V →L[ℝ] V) (u v a : V) :
    ⟪crossVector (A u) (A v), A a⟫_ℝ =
      LinearMap.det A.toLinearMap * ⟪crossVector u v, a⟫_ℝ := by
  let basis := (basisFun (Fin 3) ℝ).toBasis
  have hrepr (w : V) : (basis.repr w : Fin 3 → ℝ) = w.ofLp := by
    funext k
    rfl
  have hrow (w : V) : w.ofLp ᵥ* (stdMatrix A)ᵀ = (A w).ofLp := by
    rw [Matrix.vecMul_transpose]
    rw [← hrepr w, ← hrepr (A w)]
    exact A.toLinearMap.toMatrix_mulVec_repr basis basis w
  have hm : Matrix.of ![(A a).ofLp, (A u).ofLp, (A v).ofLp] =
      Matrix.of ![a.ofLp, u.ofLp, v.ofLp] * (stdMatrix A)ᵀ := by
    ext j k
    fin_cases j
    · exact (congrFun (hrow a) k).symm
    · exact (congrFun (hrow u) k).symm
    · exact (congrFun (hrow v) k).symm
  rw [cross_inner_eq_det, cross_inner_eq_det, hm, Matrix.det_mul, Matrix.det_transpose,
    det_stdMatrix, mul_comm]

private theorem reference_cross_inner (r : Fin 4) (a : V) :
    ⟪crossVector (referenceFaceEdge r 0) (referenceFaceEdge r 1), a⟫_ℝ =
      (-1 : ℝ) ^ (r.val + 1) * referenceBarycentricDerivative r a := by
  have h₀ : referenceVertex 0 = !₂[0, 0, 0] := by
    ext k
    fin_cases k <;> rfl
  have h₁ : referenceVertex 1 = !₂[1, 0, 0] := by
    ext k
    fin_cases k <;> rfl
  have h₂ : referenceVertex 2 = !₂[0, 1, 0] := by
    ext k
    fin_cases k <;> rfl
  have h₃ : referenceVertex 3 = !₂[0, 0, 1] := by
    ext k
    fin_cases k <;> rfl
  fin_cases r
  · change ⟪crossVector (referenceVertex 2 - referenceVertex 1)
        (referenceVertex 3 - referenceVertex 1), a⟫_ℝ =
      (-1 : ℝ) ^ 1 * referenceBarycentricDerivative 0 a
    rw [cross_inner_eq_det, Matrix.det_fin_three, h₁, h₂, h₃]
    norm_num [Matrix.of_apply, PiLp.sub_apply, referenceBarycentricDerivative]
  · change ⟪crossVector (referenceVertex 2 - referenceVertex 0)
        (referenceVertex 3 - referenceVertex 0), a⟫_ℝ =
      (-1 : ℝ) ^ 2 * referenceBarycentricDerivative 1 a
    rw [cross_inner_eq_det, Matrix.det_fin_three, h₀, h₂, h₃]
    norm_num [Matrix.of_apply, PiLp.sub_apply, referenceBarycentricDerivative]
    rfl
  · change ⟪crossVector (referenceVertex 1 - referenceVertex 0)
        (referenceVertex 3 - referenceVertex 0), a⟫_ℝ =
      (-1 : ℝ) ^ 3 * referenceBarycentricDerivative 2 a
    rw [cross_inner_eq_det, Matrix.det_fin_three, h₀, h₁, h₃]
    norm_num [Matrix.of_apply, PiLp.sub_apply, referenceBarycentricDerivative]
    rfl
  · change ⟪crossVector (referenceVertex 1 - referenceVertex 0)
        (referenceVertex 2 - referenceVertex 0), a⟫_ℝ =
      (-1 : ℝ) ^ 4 * referenceBarycentricDerivative 3 a
    rw [cross_inner_eq_det, Matrix.det_fin_three, h₀, h₁, h₂]
    norm_num [Matrix.of_apply, PiLp.sub_apply, referenceBarycentricDerivative]
    rfl

private theorem faceCross_eq_gradient (i : I) (r : Fin 4) :
    crossVector (faceEdge M i r 0) (faceEdge M i r 1) =
      (LinearMap.det (M.linear i : V →ₗ[ℝ] V) * (-1 : ℝ) ^ (r.val + 1)) •
        barycentricGradient M i r := by
  apply ext_inner_right ℝ
  intro a
  let A := (M.linear i).toContinuousLinearMap
  calc
    _ = ⟪crossVector (A (referenceFaceEdge r 0)) (A (referenceFaceEdge r 1)),
        A ((M.linear i).symm a)⟫_ℝ := by
      rw [faceEdge_eq_map, faceEdge_eq_map]
      exact congrArg (fun y => ⟪crossVector (A (referenceFaceEdge r 0))
        (A (referenceFaceEdge r 1)), y⟫_ℝ) ((M.linear i).apply_symm_apply a).symm
    _ = LinearMap.det A.toLinearMap *
        ⟪crossVector (referenceFaceEdge r 0) (referenceFaceEdge r 1),
          (M.linear i).symm a⟫_ℝ := cross_inner_map A _ _ _
    _ = _ := by
      rw [reference_cross_inner, real_inner_smul_left, barycentricGradient_inner,
        stokesTetrahedronPhysicalBarycentricDerivative, ContinuousLinearMap.comp_apply]
      change LinearMap.det A.toLinearMap * ((-1 : ℝ) ^ (r.val + 1) *
          referenceBarycentricDerivative r ((M.linear i).symm a)) =
        (LinearMap.det A.toLinearMap * (-1 : ℝ) ^ (r.val + 1)) *
          referenceBarycentricDerivative r ((M.linear i).symm a)
      exact (mul_assoc _ _ _).symm

private theorem faceGram_eq_cross_norm (i : I) (r : Fin 4) :
    gram (faceLinear M i r) = ‖crossVector (faceEdge M i r 0) (faceEdge M i r 1)‖ := by
  have h₀ : faceLinear M i r (single 0 1) = faceEdge M i r 0 := by simp [faceLinear]
  have h₁ : faceLinear M i r (single 1 1) = faceEdge M i r 1 := by simp [faceLinear]
  rw [gram, gramDet_eq_det_of_inner, Matrix.det_fin_two, norm_eq_sqrt_real_inner]
  simp only [Matrix.of_apply, h₀, h₁, crossVector, inner_eq_star_dotProduct, star_trivial,
    cross_dot_cross]
  congr 1
  ring

private theorem faceGram_eq_det_mul_gradient (i : I) (r : Fin 4) :
    gram (faceLinear M i r) =
      |LinearMap.det (M.linear i : V →ₗ[ℝ] V)| * ‖barycentricGradient M i r‖ := by
  rw [faceGram_eq_cross_norm, faceCross_eq_gradient, norm_smul, Real.norm_eq_abs, abs_mul, abs_pow]
  simp


private def insertCoordinate (k : Fin 3) (y : W) (t : ℝ) : V :=
  WithLp.toLp 2 (k.insertNth t y.ofLp)

private def sliceCoordinates (k : Fin 3) : V ≃ᵐ ℝ × W :=
  (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) k).trans
      ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))))

private theorem sliceCoordinates_symm_apply (k : Fin 3) (z : ℝ × W) :
    (sliceCoordinates k).symm z = insertCoordinate k z.2 z.1 := rfl

private theorem sliceCoordinates_measurePreserving (k : Fin 3) :
    MeasurePreserving (sliceCoordinates k) := by
  let e₀ := (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm
  let e₁ := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) k
  let e₂ := (MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))
  have h₀ : MeasurePreserving e₀ := PiLp.volume_preserving_ofLp (Fin 3)
  have h₁ : MeasurePreserving e₁ := volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) k
  have h₂ : MeasurePreserving e₂ := by
    simp only [Measure.volume_eq_prod]
    change MeasurePreserving (Prod.map id (WithLp.toLp 2 : (Fin 2 → ℝ) → W))
      ((volume : Measure ℝ).prod (volume : Measure (Fin 2 → ℝ)))
      ((volume : Measure ℝ).prod (volume : Measure W))
    exact (MeasurePreserving.id (volume : Measure ℝ)).prod
      ((PiLp.volume_preserving_ofLp (Fin 2)).symm (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm)
  change MeasurePreserving (e₀.trans (e₁.trans e₂))
  exact h₀.trans (h₁.trans h₂)

private theorem mem_referenceTetrahedron_insertCoordinate (k : Fin 3) (y : W) (t : ℝ) :
    insertCoordinate k y t ∈ (referenceTetrahedron : Set V) ↔
      y ∈ (referenceTriangle : Set W) ∧ t ∈ Ioo 0 (1 - y 0 - y 1) := by
  have he : (∑ i : Fin 3, insertCoordinate k y t i) = t + y 0 + y 1 := by
    rw [Fin.sum_univ_succAbove _ k, Fin.sum_univ_two]
    simp only [insertCoordinate, WithLp.ofLp_toLp, Fin.insertNth_apply_same,
      Fin.insertNth_apply_succAbove]
    ring
  have hp : (∀ i : Fin 3, 0 < insertCoordinate k y t i) ↔ 0 < t ∧ ∀ i, 0 < y i := by
    rw [k.forall_iff_succAbove]
    simp only [insertCoordinate, WithLp.ofLp_toLp, Fin.insertNth_apply_same,
      Fin.insertNth_apply_succAbove]
  change ((∀ i : Fin 3, 0 < insertCoordinate k y t i) ∧
    insertCoordinate k y t 0 + insertCoordinate k y t 1 + insertCoordinate k y t 2 < 1) ↔
    (0 < y 0 ∧ 0 < y 1 ∧ y 0 + y 1 < 1) ∧ 0 < t ∧ t < 1 - y 0 - y 1
  rw [← Fin.sum_univ_three, he, hp]
  constructor
  · rintro ⟨⟨ht, hy⟩, hs⟩
    exact ⟨⟨hy 0, hy 1, by linarith⟩, ht, by linarith⟩
  · rintro ⟨⟨h₀, h₁, _⟩, ht₀, ht₁⟩
    refine ⟨⟨ht₀, fun i => ?_⟩, by linarith⟩
    fin_cases i
    · exact h₀
    · exact h₁

private theorem integral_referenceTetrahedron_eq_slice (k : Fin 3) {f : V → ℝ}
    (hf : IntegrableOn f (referenceTetrahedron : Set V)) :
    (∫ x in (referenceTetrahedron : Set V), f x) =
      ∫ y in (referenceTriangle : Set W), ∫ t in Ioo 0 (1 - y 0 - y 1),
        f (insertCoordinate k y t) := by
  classical
  let e := (sliceCoordinates k).symm
  let A := e ⁻¹' (referenceTetrahedron : Set V)
  let g : ℝ × W → ℝ := f ∘ e
  have he := (sliceCoordinates_measurePreserving k).symm (sliceCoordinates k)
  have hA : MeasurableSet A := e.measurable referenceTetrahedron.isOpen.measurableSet
  have hg : IntegrableOn g A :=
    (he.integrableOn_comp_preimage e.measurableEmbedding).2 hf
  have hi : Integrable (A.indicator g) volume := (integrable_indicator_iff hA).2 hg
  have h := he.setIntegral_preimage_emb e.measurableEmbedding f (referenceTetrahedron : Set V)
  rw [← h]
  change (∫ z in A, g z) = _
  rw [← integral_indicator hA, Measure.volume_eq_prod,
    integral_prod_symm _ (by rwa [← Measure.volume_eq_prod])]
  have hslice (y : W) : (∫ t : ℝ, A.indicator g (t, y)) =
      (referenceTriangle : Set W).indicator
        (fun y => ∫ t in Ioo 0 (1 - y 0 - y 1), f (insertCoordinate k y t)) y := by
    have heq : (fun t : ℝ => A.indicator g (t, y)) =
        if y ∈ (referenceTriangle : Set W) then
          (Ioo 0 (1 - y 0 - y 1)).indicator (fun t => f (insertCoordinate k y t)) else 0 := by
      funext t
      have hmem : (t, y) ∈ A ↔ y ∈ (referenceTriangle : Set W) ∧ t ∈ Ioo 0 (1 - y 0 - y 1) :=
        by simpa only [A, mem_preimage, e, sliceCoordinates_symm_apply] using
          mem_referenceTetrahedron_insertCoordinate k y t
      by_cases hy : y ∈ (referenceTriangle : Set W) <;> by_cases ht : t ∈ Ioo 0 (1 - y 0 - y 1) <;>
        simp [indicator, hmem, hy, ht, g, e, sliceCoordinates_symm_apply]
    rw [heq]
    by_cases hy : y ∈ (referenceTriangle : Set W)
    · rw [ite_eq_left hy, integral_indicator measurableSet_Ioo, indicator_of_mem hy]
    · simp [hy, indicator_of_notMem]
  simp_rw [hslice]
  rw [integral_indicator referenceTriangle.isOpen.measurableSet]

private theorem hasDerivAt_insertCoordinate (k : Fin 3) (y : W) (t : ℝ) :
    HasDerivAt (insertCoordinate k y) (single k 1) t := by
  have he : insertCoordinate k y = fun s : ℝ => s • (single k 1 : V) + insertCoordinate k y 0 := by
    funext s
    ext i
    refine k.succAboveCases ?_ (fun j => ?_) i
    · simp [insertCoordinate]
    · have h := Fin.succAbove_ne k j
      simp [insertCoordinate, h]
  rw [he]
  simpa only [one_smul, id_eq] using
    ((hasDerivAt_id t).smul_const (single k 1 : V)).add_const (insertCoordinate k y 0)

/-- Directly integrating a coordinate derivative on the reference tetrahedron
gives the difference of its two endpoint restrictions on the reference triangle. -/
private theorem stokesReferenceTetrahedron_integral_fderiv_eq_slices (k : Fin 3)
    {f : V → ℝ} (hf : ContDiff ℝ 1 f) :
    (∫ x in (referenceTetrahedron : Set V), fderiv ℝ f x (single k 1)) =
      ∫ y in (referenceTriangle : Set W),
        f (insertCoordinate k y (1 - y 0 - y 1)) - f (insertCoordinate k y 0) := by
  have hd : Continuous (fun x => fderiv ℝ f x (single k 1)) :=
    (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hi : IntegrableOn (fun x => fderiv ℝ f x (single k 1))
      (referenceTetrahedron : Set V) := (hd.continuousOn.integrableOn_compact
    isBounded_referenceTetrahedron.isCompact_closure).mono_set subset_closure
  rw [integral_referenceTetrahedron_eq_slice k hi]
  apply setIntegral_congr_fun referenceTriangle.isOpen.measurableSet
  intro y hy
  have hp : 0 < 1 - y 0 - y 1 := by linarith [(mem_referenceTriangle.1 hy).2.2]
  change (∫ t : ℝ in Ioo 0 (1 - y 0 - y 1), fderiv ℝ f (insertCoordinate k y t) (single k 1)) =
    f (insertCoordinate k y (1 - y 0 - y 1)) - f (insertCoordinate k y 0)
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hp.le]
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => f (insertCoordinate k y t))
    (f' := fun t => fderiv ℝ f (insertCoordinate k y t) (single k 1))
  · intro t _
    exact ((hf.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_insertCoordinate k y t))
  · exact (hd.comp (continuous_iff_continuousAt.2 fun t =>
      (hasDerivAt_insertCoordinate k y t).continuousAt)).intervalIntegrable _ _


private def refFacetChart (r : Fin 4) (y : W) : V :=
  referenceVertex (r.succAbove 0) +
    y 0 • referenceFaceEdge r 0 + y 1 • referenceFaceEdge r 1

private theorem faceChart_eq_affine_refFacetChart (i : I) (r : Fin 4) (y : W) :
    faceChart M i r y = M.linear i (refFacetChart r y) + M.origin i := by
  have he : faceLinear M i r y = y 0 • faceEdge M i r 0 + y 1 • faceEdge M i r 1 := rfl
  rw [faceChart, he, faceEdge_eq_map, faceEdge_eq_map, refFacetChart,
    poissonTetrahedronVertex]
  simp only [referenceVertex, map_add, map_smul]
  abel

private theorem rv0 : referenceVertex (0 : Fin 4) = !₂[0, 0, 0] := by
  ext k
  fin_cases k <;> rfl

private theorem rv1 : referenceVertex (1 : Fin 4) = !₂[1, 0, 0] := by
  ext k
  fin_cases k <;> rfl

private theorem rv2 : referenceVertex (2 : Fin 4) = !₂[0, 1, 0] := by
  ext k
  fin_cases k <;> rfl

private theorem rv3 : referenceVertex (3 : Fin 4) = !₂[0, 0, 1] := by
  ext k
  fin_cases k <;> rfl

private theorem refFacetChart_zero (y : W) : refFacetChart 0 y = !₂[1 - y 0 - y 1, y 0, y 1] := by
  change referenceVertex 1 + y 0 • (referenceVertex 2 - referenceVertex 1) +
    y 1 • (referenceVertex 3 - referenceVertex 1) = _
  rw [rv1, rv2, rv3]
  ext k
  fin_cases k <;> norm_num [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply]
  ring

private theorem insertCoordinate_zero (y : W) (t : ℝ) :
    insertCoordinate 0 y t = !₂[t, y 0, y 1] := by
  ext k
  fin_cases k <;> rfl

private theorem insertCoordinate_one (y : W) (t : ℝ) :
    insertCoordinate 1 y t = !₂[y 0, t, y 1] := by
  ext k
  fin_cases k <;> rfl

private theorem insertCoordinate_two (y : W) (t : ℝ) :
    insertCoordinate 2 y t = !₂[y 0, y 1, t] := by
  ext k
  fin_cases k <;> rfl

private theorem refFacetChart_succ (k : Fin 3) (y : W) :
    refFacetChart k.succ y = insertCoordinate k y 0 := by
  fin_cases k
  · change referenceVertex 0 + y 0 • (referenceVertex 2 - referenceVertex 0) +
      y 1 • (referenceVertex 3 - referenceVertex 0) = insertCoordinate 0 y 0
    rw [rv0, rv2, rv3, insertCoordinate_zero]
    ext j
    fin_cases j <;> norm_num [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply]
  · change referenceVertex 0 + y 0 • (referenceVertex 1 - referenceVertex 0) +
      y 1 • (referenceVertex 3 - referenceVertex 0) = insertCoordinate 1 y 0
    rw [rv0, rv1, rv3, insertCoordinate_one]
    ext j
    fin_cases j <;> norm_num [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply]
  · change referenceVertex 0 + y 0 • (referenceVertex 1 - referenceVertex 0) +
      y 1 • (referenceVertex 2 - referenceVertex 0) = insertCoordinate 2 y 0
    rw [rv0, rv1, rv2, insertCoordinate_two]
    ext j
    fin_cases j <;> norm_num [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply]

private theorem triangle_integrable_of_continuous {g : W → ℝ} (hg : Continuous g) :
    IntegrableOn g (Tref : Set W) :=
  (hg.continuousOn.integrableOn_compact isBounded_referenceTriangle.isCompact_closure)
    |>.mono_set subset_closure

private theorem integral_triangle_reflect {g : W → ℝ} (hg : Continuous g) :
    (∫ y in (Tref : Set W), g !₂[1 - y 0 - y 1, y 1]) = ∫ y in (Tref : Set W), g y := by
  let g' : W → ℝ := fun y => g !₂[1 - y 0 - y 1, y 1]
  have hg' : Continuous g' := by
    unfold g'
    fun_prop
  change (∫ y in (Tref : Set W), g' y) = _
  rw [integral_referenceTriangle_eq' (triangle_integrable_of_continuous hg'),
    integral_referenceTriangle_eq' (triangle_integrable_of_continuous hg)]
  apply intervalIntegral.integral_congr
  intro y _
  change (∫ x in (0 : ℝ)..1 - y, g !₂[1 - x - y, y]) = _
  simp_rw [show ∀ x : ℝ, 1 - x - y = (1 - y) - x by intro x; ring]
  rw [intervalIntegral.integral_comp_sub_left (fun x : ℝ => g !₂[x, y]), sub_self, sub_zero]

private theorem integral_triangle_swap {g : W → ℝ} (hg : Continuous g) :
    (∫ y in (Tref : Set W), g !₂[y 1, y 0]) = ∫ y in (Tref : Set W), g y := by
  let g' : W → ℝ := fun y => g !₂[y 1, y 0]
  have hg' : Continuous g' := by
    unfold g'
    fun_prop
  change (∫ y in (Tref : Set W), g' y) = _
  rw [integral_referenceTriangle_eq (triangle_integrable_of_continuous hg'),
    integral_referenceTriangle_eq' (triangle_integrable_of_continuous hg)]
  rfl

private theorem refFacetChart_zero_integral (k : Fin 3) {f : V → ℝ} (hf : Continuous f) :
    (∫ y in (Tref : Set W), f (insertCoordinate k y (1 - y 0 - y 1))) =
      ∫ y in (Tref : Set W), f (refFacetChart 0 y) := by
  let g : W → ℝ := fun y => f !₂[1 - y 0 - y 1, y 0, y 1]
  have hg : Continuous g := by
    unfold g
    fun_prop
  simp_rw [refFacetChart_zero]
  change (∫ y in (Tref : Set W), f (insertCoordinate k y (1 - y 0 - y 1))) =
    ∫ y in (Tref : Set W), g y
  fin_cases k
  · exact integral_congr_ae (Eventually.of_forall fun y =>
      congrArg f (insertCoordinate_zero y (1 - y 0 - y 1)))
  · change (∫ y in (Tref : Set W), f (insertCoordinate 1 y (1 - y 0 - y 1))) =
      ∫ y in (Tref : Set W), g y
    simp_rw [show ∀ y : W, insertCoordinate (1 : Fin 3) y (1 - y 0 - y 1) =
      !₂[y 0, 1 - y 0 - y 1, y 1] from fun y => insertCoordinate_one y _]
    rw [← integral_triangle_reflect hg]
    apply integral_congr_ae
    filter_upwards with y
    apply congrArg f
    ext j
    fin_cases j <;> simp
    ring
  · change (∫ y in (Tref : Set W), f (insertCoordinate 2 y (1 - y 0 - y 1))) =
      ∫ y in (Tref : Set W), g y
    simp_rw [show ∀ y : W, insertCoordinate (2 : Fin 3) y (1 - y 0 - y 1) =
      !₂[y 0, y 1, 1 - y 0 - y 1] from fun y => insertCoordinate_two y _]
    let g' : W → ℝ := fun y => g !₂[y 1, y 0]
    have hg' : Continuous g' := by unfold g'; fun_prop
    rw [← integral_triangle_swap hg, ← integral_triangle_reflect (g := g') hg']
    apply integral_congr_ae
    filter_upwards with y
    change f _ = f _
    apply congrArg f
    ext j
    fin_cases j <;> simp

private theorem referenceTetrahedron_integral_fderiv_eq_facets {f : V → ℝ}
    (hf : ContDiff ℝ 1 f) (v : V) :
    (∫ x in (Kref : Set V), fderiv ℝ f x v) =
      ∑ r : Fin 4, -referenceBarycentricDerivative r v *
        (∫ y in (Tref : Set W), f (refFacetChart r y)) := by
  let S (r : Fin 4) := ∫ y in (Tref : Set W), f (refFacetChart r y)
  have hcoord (k : Fin 3) :
      (∫ x in (Kref : Set V), fderiv ℝ f x (single k 1)) =
        ∑ r : Fin 4, -referenceBarycentricDerivative r (single k 1) * S r := by
    rw [stokesReferenceTetrahedron_integral_fderiv_eq_slices k hf]
    have hc (r : Fin 4) : Continuous (fun y => f (refFacetChart r y)) := by
      unfold refFacetChart
      fun_prop
    rw [integral_sub]
    · rw [refFacetChart_zero_integral k hf.continuous]
      simp_rw [← refFacetChart_succ k]
      change S 0 - S k.succ = _
      rw [Fin.sum_univ_succ]
      have hz : referenceBarycentricDerivative 0 (single k (1 : ℝ)) = -1 := by
        fin_cases k <;> norm_num [referenceBarycentricDerivative]
      have hh (j : Fin 3) : referenceBarycentricDerivative j.succ
          (single k (1 : ℝ)) = if j = k then 1 else 0 := by
        simp [referenceBarycentricDerivative, PiLp.single_apply, eq_comm]
      simp only [hz, neg_neg, one_mul, hh, neg_ite, neg_one_mul, neg_zero, ite_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      ring
    · apply triangle_integrable_of_continuous
      apply hf.continuous.comp
      fin_cases k
      · change Continuous (fun y : W => insertCoordinate 0 y (1 - y 0 - y 1))
        simp only [insertCoordinate_zero]
        fun_prop
      · change Continuous (fun y : W => insertCoordinate 1 y (1 - y 0 - y 1))
        simp only [insertCoordinate_one]
        fun_prop
      · change Continuous (fun y : W => insertCoordinate 2 y (1 - y 0 - y 1))
        simp only [insertCoordinate_two]
        fun_prop
    · simp_rw [← refFacetChart_succ k]
      exact triangle_integrable_of_continuous (hc _)
  have hv : (∑ k : Fin 3, v k • single k (1 : ℝ)) = v := by
    simpa only [basisFun_repr, basisFun_apply] using (basisFun (Fin 3) ℝ).sum_repr v
  have hD (x : V) : fderiv ℝ f x v = ∑ k : Fin 3, v k * fderiv ℝ f x (single k 1) := by
    conv_lhs => rw [← hv]
    simp only [map_sum, map_smul, smul_eq_mul]
  simp_rw [hD]
  rw [integral_finsetSum]
  · simp_rw [integral_const_mul, hcoord, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro r _
    simp_rw [← mul_assoc]
    rw [← Finset.sum_mul]
    congr 1
    conv_rhs => rw [← hv]
    simp only [map_sum, map_smul, smul_eq_mul, ← Finset.sum_neg_distrib, mul_neg]
  · intro k _
    have hD := (hf.continuous_fderiv one_ne_zero).clm_apply
      (continuous_const (y := (single k (1 : ℝ) : V)))
    exact (((continuous_const.mul hD).continuousOn.integrableOn_compact
      isBounded_referenceTetrahedron.isCompact_closure).mono_set subset_closure)


/-- The classical scalar Gauss–Green formula on a physical tetrahedron,
with the outward component of any constant direction on each actual facet. -/
theorem stokesTetrahedron_integral_fderiv_eq_facetFlux (i : I)
    {f : V → ℝ} (hf : ContDiff ℝ 1 f) (a : V) :
    (∫ x in K i, fderiv ℝ f x a) =
      ∑ r : Fin 4, ∫ x, f x * ⟪normal(i, r), a⟫_ℝ ∂stokesTetrahedronFaceMeasure M i r := by
  let A := M.linear i
  let c := M.origin i
  let g := fun y : V => f (A y + c)
  have hg : ContDiff ℝ 1 g := hf.comp (A.contDiff.add contDiff_const)
  have hD (y : V) : fderiv ℝ f (A y + c) a = fderiv ℝ g y (A.symm a) := by
    have he : HasFDerivAt g ((fderiv ℝ f (A y + c)).comp A.toContinuousLinearMap) y :=
      ((hf.differentiable one_ne_zero _).hasFDerivAt.comp y
        (A.toContinuousLinearMap.hasFDerivAt.add_const c))
    rw [he.fderiv, ContinuousLinearMap.comp_apply]
    change _ = fderiv ℝ f (A y + c) (A (A.symm a))
    rw [ContinuousLinearEquiv.apply_symm_apply]
  rw [integral_cell_pullback M i]
  change |LinearMap.det (A : V →ₗ[ℝ] V)| *
    (∫ y in (Kref : Set V), fderiv ℝ f (A y + c) a) = _
  simp_rw [hD]
  rw [referenceTetrahedron_integral_fderiv_eq_facets hg, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  have he (y : W) : g (refFacetChart r y) = f (faceChart M i r y) :=
    congrArg f (faceChart_eq_affine_refFacetChart M i r y).symm
  simp_rw [he]
  have hnorm : ‖barycentricGradient M i r‖ ≠ 0 :=
    norm_ne_zero_iff.2 (barycentricGradient_ne_zero M i r)
  rw [integral_mul_const, stokesTetrahedronFaceMeasure, integral_smul_measure, smul_eq_mul,
    ENNReal.toReal_ofReal (gram_nonneg _),
    integral_map (faceChart_continuous M i r).aemeasurable hf.continuous.aestronglyMeasurable,
    faceGram_eq_det_mul_gradient, outwardNormal_inner]
  change |LinearMap.det (A : V →ₗ[ℝ] V)| *
      (-referenceBarycentricDerivative r (A.symm a) * _) =
    |LinearMap.det (A : V →ₗ[ℝ] V)| * ‖barycentricGradient M i r‖ * _ *
      -(‖barycentricGradient M i r‖⁻¹ * referenceBarycentricDerivative r (A.symm a))
  field_simp [hnorm]


/-- Continuous scalar functions are integrable on the bounded physical facet
with its affine-chart surface measure. -/
theorem stokesTetrahedronFaceMeasure_integrable_of_continuous (i : I) (r : Fin 4)
    {f : V → ℝ} (hf : Continuous f) : Integrable f (stokesTetrahedronFaceMeasure M i r) := by
  rw [stokesTetrahedronFaceMeasure]
  apply Integrable.smul_measure _ ENNReal.ofReal_ne_top
  apply (integrable_map_measure hf.aestronglyMeasurable
    (faceChart_continuous M i r).aemeasurable).2
  exact (hf.comp (faceChart_continuous M i r)).continuousOn.integrableOn_compact
    isBounded_referenceTriangle.isCompact_closure |>.mono_set subset_closure

private theorem cellVolume_real (i : I) :
    volume.real (K i) = |LinearMap.det (M.linear i : V →ₗ[ℝ] V)| / 6 := by
  have hvol : (∫ _ : V in (Kref : Set V), (1 : ℝ)) = 1 / 6 := by
    rw [setIntegral_congr_set referenceTetrahedron_ae_eq_closure]
    simpa [Nat.factorial] using Quadrature.integral_closedReferenceTetrahedron_barycentric 0 0 0 0
  have he := integral_cell_pullback M i (fun _ => 1)
  rw [hvol, setIntegral_const, smul_eq_mul, mul_one] at he
  exact he.trans (by ring)

/-- The physical tetrahedron has volume one sixth of its absolute chart determinant. -/
theorem stokesTetrahedronCell_volume_real (i : I) :
    volume.real (K i) = |LinearMap.det (M.linear i : V →ₗ[ℝ] V)| / 6 :=
  cellVolume_real M i

/-- The physical product of two distinct barycentric coordinates integrates
to one twentieth of the cell volume. -/
theorem stokesTetrahedronBarycentric_pair_integral (i : I) {r s : Fin 4} (hrs : r ≠ s) :
    (∫ x in K i, stokesTetrahedronPhysicalBarycentric M i r x *
      stokesTetrahedronPhysicalBarycentric M i s x) = volume.real (K i) / 20 := by
  rw [cellVolume_real, integral_cell_pullback]
  change |LinearMap.det (M.linear i : V →ₗ[ℝ] V)| *
    (∫ x in (Kref : Set V), referenceBarycentric r ((M.linear i).symm
      (M.linear i x + M.origin i - M.origin i)) * referenceBarycentric s ((M.linear i).symm
        (M.linear i x + M.origin i - M.origin i))) = _
  simp_rw [add_sub_cancel_right, ContinuousLinearEquiv.symm_apply_apply]
  rw [referenceBarycentric_pair_integral hrs]
  ring

/-- Physical facet area equals three times the cell volume times the
norm of the opposite barycentric derivative. -/
theorem stokesTetrahedronFaceArea_eq_cellVolume_mul_derivative (i : I) (r : Fin 4) :
    stokesTetrahedronFaceArea M i r =
      3 * volume.real (K i) * ‖stokesTetrahedronPhysicalBarycentricDerivative M i r‖ := by
  rw [cellVolume_real M i, faceArea_eq_gram, faceGram_eq_det_mul_gradient]
  have he : ‖barycentricGradient M i r‖ = ‖Dλ(i, r)‖ :=
    (InnerProductSpace.toDual ℝ V).symm.norm_map _
  rw [he]
  ring

private theorem one_le_barycentricDerivative_mul_chartNorm (i : I) (r : Fin 4) :
    1 ≤ ‖Dλ(i, r)‖ * ‖(M.linear i).toContinuousLinearMap‖ := by
  have href : ∃ k : Fin 3, |referenceBarycentricDerivative r (single k 1)| = 1 := by
    refine Fin.cases ?_ (fun k => ?_) r
    · refine ⟨0, ?_⟩
      simp [referenceBarycentricDerivative]
    · refine ⟨k, ?_⟩
      simp [referenceBarycentricDerivative]
  obtain ⟨k, hk⟩ := href
  let e : V := single k 1
  have he : ‖e‖ = 1 := by simp [e]
  have ha : ‖M.linear i e‖ ≤ ‖(M.linear i).toContinuousLinearMap‖ := by
    have h := (M.linear i).toContinuousLinearMap.le_opNorm e
    rw [he, mul_one] at h
    exact h
  have hd : |Dλ(i, r) (M.linear i e)| = 1 := by
    simpa only [stokesTetrahedronPhysicalBarycentricDerivative, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply] using hk
  rw [← hd, ← Real.norm_eq_abs]
  exact ((Dλ(i, r)).le_opNorm _).trans (mul_le_mul_of_nonneg_left ha (norm_nonneg _))

/-- Physical cell volume is bounded by one third of facet area times the
forward affine chart norm. -/
theorem stokesTetrahedronCell_volume_le_faceArea_mul_chartNorm (i : I) (r : Fin 4) :
    volume.real (K i) ≤
      stokesTetrahedronFaceArea M i r * ‖(M.linear i).toContinuousLinearMap‖ / 3 := by
  rw [cellVolume_real M i, faceArea_eq_gram, faceGram_eq_det_mul_gradient]
  have he : ‖barycentricGradient M i r‖ = ‖Dλ(i, r)‖ :=
    (InnerProductSpace.toDual ℝ V).symm.norm_map _
  rw [he]
  have hh := mul_le_mul_of_nonneg_left (one_le_barycentricDerivative_mul_chartNorm M i r)
    (abs_nonneg (LinearMap.det (M.linear i : V →ₗ[ℝ] V)))
  linarith only [hh]

/-- The physical affine-chart facet measure has finite total mass. -/
theorem stokesTetrahedronFaceMeasure_isFinite (i : I) (r : Fin 4) :
    IsFiniteMeasure (stokesTetrahedronFaceMeasure M i r) := by
  constructor
  rw [stokesTetrahedronFaceMeasure, Measure.smul_apply, smul_eq_mul,
    Measure.map_apply (faceChart_continuous M i r).measurable MeasurableSet.univ,
    preimage_univ, Measure.restrict_apply_univ]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (isBounded_referenceTriangle.measure_lt_top (μ := volume))

/-- The physical divergence integral of the cell polynomial equals the outward
surface flux of the actual cubic trace. -/
theorem stokesTetrahedronLocalFaceBubble_integral_fderiv_eq_flux (i : I) (r : Fin 4) (a : V) :
    (∫ x in K i, fderiv ℝ (β(i, r)) x a) =
      ∫ x, β(i, r) x * ⟪normal(i, r), a⟫_ℝ ∂stokesTetrahedronFaceMeasure M i r := by
  rw [stokesTetrahedronLocalFaceBubble_integral_fderiv, integral_mul_const,
    stokesTetrahedronLocalFaceBubble_integral_face, faceArea_eq_gram,
    faceGram_eq_det_mul_gradient, outwardNormal_inner]
  have hn : ‖barycentricGradient M i r‖ ≠ 0 :=
    norm_ne_zero_iff.2 (barycentricGradient_ne_zero M i r)
  field_simp
  ring


/-- The area is strictly positive for every invertible tetrahedral chart. -/
theorem stokesTetrahedronFaceArea_pos (i : I) (r : Fin 4) :
    0 < stokesTetrahedronFaceArea M i r := by
  rw [faceArea_eq_gram, faceGram_eq_det_mul_gradient]
  exact div_pos
    (mul_pos (abs_pos.2 (M.linear i).toLinearEquiv.isUnit_det'.ne_zero)
      (norm_pos_iff.2 (barycentricGradient_ne_zero M i r))) (by norm_num)

private theorem normal_eq_neg_of_shared_facet {i j : I} {r s : Fin 4} (hij : i ≠ j)
    (he : face(i, r) = face(j, s)) {x : V} (hi : x ∈ openFace(i, r))
    (hj : x ∈ openFace(j, s)) : normal(j, s) = -normal(i, r) := by
  obtain ⟨c, hc, hder⟩ := derivative_opposes_of_shared_facet M hij he hi hj
  have hg : barycentricGradient M j s = c • barycentricGradient M i r := by
    apply ext_inner_right ℝ
    intro a
    rw [barycentricGradient_inner, real_inner_smul_left, barycentricGradient_inner, hder]
    rfl
  have hn : ‖barycentricGradient M i r‖ ≠ 0 := norm_ne_zero_iff.2
    (barycentricGradient_ne_zero M i r)
  have hneg : ((-c) * ‖barycentricGradient M i r‖)⁻¹ * c =
      -‖barycentricGradient M i r‖⁻¹ := by
    field_simp [hc.ne, hn]
  simp only [stokesTetrahedronFaceOutwardNormal, hg, norm_smul, Real.norm_eq_abs,
    abs_of_neg hc, smul_smul, hneg, neg_smul, neg_neg]

/-- Relative-open facets of distinct cells that have a point in common are
the same whole physical facet. Their area measures agree and their outward
normals are opposite. -/
theorem stokesTetrahedronFacets_match_of_intersects {i j : I} {r s : Fin 4}
    (hij : i ≠ j) {x : V} (hx : x ∈ openFace(i, r)) (hy : x ∈ openFace(j, s)) :
    closure (K i) ∩ closure (K j) = face(i, r) ∧
      closure (K i) ∩ closure (K j) = face(j, s) ∧
      openFace(i, r) = openFace(j, s) ∧
      stokesTetrahedronFaceMeasure M j s = stokesTetrahedronFaceMeasure M i r ∧
      normal(j, s) = -normal(i, r) := by
  obtain ⟨t, hi, hj, hv⟩ := shared_face_is_facet M i j r hij hx
    (stokesTetrahedronOpenFace_subset_closure M j s hy)
  have ht : t = s := by
    by_contra hn
    exact Set.disjoint_left.1 (stokesTetrahedronOpenFace_disjoint M j hn)
      (mem_openFace_of_shared M hi hj hv hx) hy
  subst t
  have hopen : openFace(i, r) = openFace(j, s) := by
    apply Set.Subset.antisymm
    · intro y hy'
      exact mem_openFace_of_shared M hi hj hv hy'
    · intro y hy'
      exact mem_openFace_of_shared M ((inter_comm _ _).trans hj)
        ((inter_comm _ _).trans hi) hv.symm hy'
  refine ⟨hi, hj, hopen, ?_, normal_eq_neg_of_shared_facet M hij (hi.symm.trans hj) hx hy⟩
  rw [stokesTetrahedronFaceMeasure_eq_hausdorff, stokesTetrahedronFaceMeasure_eq_hausdorff,
    hopen]

namespace StokesTetrahedronInteriorFace

/-- Construct the two-cell incidence data from equality of the physical vertex
sets. The correspondence is determined by the physical points. -/
def ofVertexImages (i j : I) (hij : i ≠ j) (r s : Fin 4)
    (hi : closure (K i) ∩ closure (K j) = face(i, r))
    (hj : closure (K i) ∩ closure (K j) = face(j, s))
    (hvertices : (fun k => vertex(i, k)) '' (facet r : Set (Fin 4)) =
      (fun k => vertex(j, k)) '' (facet s : Set (Fin 4)))
    (hinterior : openFace(i, r) ⊆ (Ω : Set V))
    (hincident : ∀ k, k ≠ i → k ≠ j →
      Disjoint (openFace(i, r)) (closure (K k))) : StokesTetrahedronInteriorFace M := by
  let f : (facet r : Type) → V := fun k => vertex(i, k)
  let g : (facet s : Type) → V := fun k => vertex(j, k)
  have hf : Function.Injective f := fun _ _ h => Subtype.ext (vertex_injective M i h)
  have hg : Function.Injective g := fun _ _ h => Subtype.ext (vertex_injective M j h)
  have h₁ : range f = (fun k => vertex(i, k)) '' (facet r : Set (Fin 4)) := by
    ext x
    exact ⟨fun ⟨⟨k, hk⟩, he⟩ => ⟨k, hk, he⟩, fun ⟨k, hk, he⟩ => ⟨⟨k, hk⟩, he⟩⟩
  have h₂ : range g = (fun k => vertex(j, k)) '' (facet s : Set (Fin 4)) := by
    ext x
    exact ⟨fun ⟨⟨k, hk⟩, he⟩ => ⟨k, hk, he⟩, fun ⟨k, hk, he⟩ => ⟨⟨k, hk⟩, he⟩⟩
  let e₁ := Equiv.ofInjective f hf
  let e₂ := Equiv.ofInjective g hg
  let e := e₁.trans ((Set.equivOfEq (h₁.trans (hvertices.trans h₂.symm))).trans e₂.symm)
  refine ⟨i, j, hij, r, s, hi, hj, e, ?_, hinterior, hincident⟩
  intro k
  have he : (e₂ (e k)).val = (e₁ k).val := by simp [e]
  exact he.symm

/-- A local facet whose relative interior meets the open domain has exactly
two cells along its whole physical face. This supplies its actual shared
vertices and excludes every third incident cell from the relative interior. -/
theorem exists_of_openFace_intersects [Finite I] (i : I) (r : Fin 4)
    (hx : (openFace(i, r) ∩ (Ω : Set V)).Nonempty) :
    ∃ F : StokesTetrahedronInteriorFace M, F.left = i ∧ F.leftOpposite = r := by
  obtain ⟨x, hxi, hxΩ⟩ := hx
  obtain ⟨j, hji, hxj⟩ := exists_other_closed_cell_of_openFace M hxi hxΩ
  obtain ⟨s, hi, hj, hv⟩ := shared_face_is_facet M i j r hji.symm hxi hxj
  have only_two := only_two_of_shared_facet M hji.symm hi hj hv
  have hΩ : openFace(i, r) ⊆ (Ω : Set V) := by
    intro y hy
    by_contra hyΩ
    have hyf : y ∈ frontier (Ω : Set V) :=
      Ω.isOpen.frontier_eq ▸ ⟨closure_mono (M.cell_le i)
        (stokesTetrahedronOpenFace_subset_closure M i r hy), hyΩ⟩
    obtain ⟨k, w, hykw, hw⟩ := M.boundary_faces y hyf
    have hk : k = i ∨ k = j := by
      by_contra! hn
      exact Set.disjoint_left.1 (only_two k hn.1 hn.2) hy (poissonFace_subset_closure M k w hykw)
    have x_on_frontier (a : I) (b : Fin 4) (hyab : y ∈ openFace(a, b))
        (hxab : x ∈ openFace(a, b))
        (hyw : y ∈ poissonTetrahedronFace (M.linear a) (M.origin a) w)
        (hboundary : poissonTetrahedronFace (M.linear a) (M.origin a) w ⊆ frontier (Ω : Set V)) :
        x ∈ frontier (Ω : Set V) := by
      have hs := facet_subset_vertices_of_mem M a b hyab hyw
      apply hboundary
      exact ⟨hxab.1.1, fun l hl => hxab.1.2 l (fun hh => hl (hs hh))⟩
    have hxf : x ∈ frontier (Ω : Set V) := by
      rcases hk with rfl | rfl
      · exact x_on_frontier k r hy hxi hykw hw
      · exact x_on_frontier k s (mem_openFace_of_shared M hi hj hv hy)
          (mem_openFace_of_shared M hi hj hv hxi) hykw hw
    exact (Ω.isOpen.frontier_eq ▸ hxf).2 hxΩ
  exact ⟨ofVertexImages M i j hji.symm r s hi hj hv hΩ only_two, rfl, rfl⟩

variable {M} (F : StokesTetrahedronInteriorFace M)

local notation "L" => F.left
local notation "R" => F.right
local notation "rL" => F.leftOpposite
local notation "rR" => F.rightOpposite

/-- The two cubic pullbacks have the same actual trace on their whole physical shared face. -/
theorem localBubble_eqOn_shared_face :
    EqOn (β(L, rL)) (β(R, rR)) (face(L, rL)) := by
  rw [← F.left_face]
  exact stokesTetrahedronLocalFaceBubble_eqOn_overlap M F.vertexEquiv F.vertex_eq

/-- Both cell numberings specify the same relative interior of the whole shared face. -/
theorem openFace_eq : openFace(L, rL) = openFace(R, rR) := by
  have hface := F.left_face.symm.trans F.right_face
  ext x
  by_cases hx : x ∈ face(L, rL)
  · have hi : x ∈ closure (K L) ∩ closure (K R) := F.left_face ▸ hx
    rw [← localFaceBubble_ne_zero_iff_of_frontier M L rL
        (frontier_of_mem_closed_inter M F.distinct hi),
      ← localFaceBubble_ne_zero_iff_of_frontier M R rR
        (frontier_of_mem_closed_inter M F.distinct.symm ⟨hi.2, hi.1⟩),
      F.localBubble_eqOn_shared_face hx]
  · exact ⟨fun h => (hx h.1).elim, fun h => (hx (hface ▸ h.1)).elim⟩

/-- The two incident charts induce the same physical surface measure on the shared facet. -/
theorem faceMeasure_eq :
    stokesTetrahedronFaceMeasure M R rR = stokesTetrahedronFaceMeasure M L rL := by
  rw [stokesTetrahedronFaceMeasure_eq_hausdorff, stokesTetrahedronFaceMeasure_eq_hausdorff,
    F.openFace_eq]

/-- The outward unit normals of two tetrahedra on a common facet are opposite.
The cells lie on opposite sides of their common affine facet plane. -/
theorem outwardNormal_eq_neg :
    normal(R, rR) = -normal(L, rL) := by
  have hnonempty : (openFace(L, rL)).Nonempty := by
    rw [← faceChart_image M L rL]
    let t : W := WithLp.toLp 2 (fun _ : Fin 2 => (1 / 3 : ℝ))
    have ht : t ∈ Tref := mem_referenceTriangle.2 (by norm_num [t])
    exact ⟨_, mem_image_of_mem _ ht⟩
  obtain ⟨x, hx⟩ := hnonempty
  exact normal_eq_neg_of_shared_facet M F.distinct
    (F.left_face.symm.trans F.right_face) hx (F.openFace_eq ▸ hx)

/-- A whole shared facet has the same physical area in either cell ordering, and
opposite outward unit normals. -/
theorem area_eq_and_normal_eq_neg :
    stokesTetrahedronFaceArea M R rR = stokesTetrahedronFaceArea M L rL ∧
      normal(R, rR) = -normal(L, rL) := by
  exact ⟨by rw [stokesTetrahedronFaceArea, stokesTetrahedronFaceArea, F.faceMeasure_eq],
    F.outwardNormal_eq_neg⟩

private def piece (i : I) : V → ℝ := by
  classical
  exact if i = L then β(L, rL) else if i = R then β(R, rR) else 0

private theorem piece_left : F.piece L = β(L, rL) := by
  classical
  simp [piece]

private theorem piece_right : F.piece R = β(R, rR) := by
  classical
  simp [piece, F.distinct.symm]

private theorem piece_other {i : I} (hi : i ≠ L) (hj : i ≠ R) : F.piece i = 0 := by
  classical
  simp [piece, hi, hj]

private theorem localBubble_eq_zero_on_overlap {i j : I} {r : Fin 4}
    (hij : i ≠ j) (h : Disjoint (openFace(i, r)) (closure (K j))) :
    EqOn (β(i, r)) 0 (closure (K i) ∩ closure (K j)) := by
  intro x hx
  rw [Pi.zero_apply, ← not_ne_iff,
    localFaceBubble_ne_zero_iff_of_frontier M i r (frontier_of_mem_closed_inter M hij hx)]
  exact fun ho => Set.disjoint_left.1 h ho hx.2

private theorem piece_compatible : M.partition.Compatible F.piece := by
  intro i j
  have left (k : I) : EqOn (F.piece L) (F.piece k) (closure (K L) ∩ closure (K k)) := by
    by_cases hk : k = L
    · subst k
      exact Set.eqOn_refl _ _
    by_cases hj : k = R
    · subst k
      rw [F.piece_left, F.piece_right, F.left_face]
      exact F.localBubble_eqOn_shared_face
    · rw [F.piece_left, F.piece_other hk hj]
      exact localBubble_eq_zero_on_overlap (Ne.symm hk) (F.only_incident k hk hj)
  have right (k : I) : EqOn (F.piece R) (F.piece k) (closure (K R) ∩ closure (K k)) := by
    by_cases hk : k = R
    · subst k
      exact Set.eqOn_refl _ _
    by_cases hj : k = L
    · subst k
      intro x hx
      exact (left R ⟨hx.2, hx.1⟩).symm
    · rw [F.piece_right, F.piece_other hj hk]
      apply localBubble_eq_zero_on_overlap (Ne.symm hk)
      rw [← F.openFace_eq]
      exact F.only_incident k hj hk
  by_cases hi : i = L
  · subst i
    exact left j
  by_cases hir : i = R
  · subst i
    exact right j
  by_cases hj : j = L
  · subst j
    intro x hx
    exact (left i ⟨hx.2, hx.1⟩).symm
  by_cases hjr : j = R
  · subst j
    intro x hx
    exact (right i ⟨hx.2, hx.1⟩).symm
  rw [F.piece_other hi hir, F.piece_other hj hjr]
  exact Set.eqOn_refl _ _

private theorem piece_contDiff (i : I) : ContDiff ℝ 1 (F.piece i) := by
  by_cases hl : i = L
  · subst i
    rw [F.piece_left]
    exact localBubble_contDiff M L rL
  by_cases hr : i = R
  · subst i
    rw [F.piece_right]
    exact localBubble_contDiff M R rR
  rw [F.piece_other hl hr]
  exact contDiff_const

/-- The physical cubic, glued across its two incident tetrahedra and extended by zero. -/
def bubble : V → ℝ := M.partition.glue F.piece

/-- The glued shape agrees pointwise with the left cubic on the closed left cell. -/
theorem bubble_eqOn_left : EqOn F.bubble (β(L, rL)) (closure (K L)) := by
  rw [← F.piece_left]
  exact M.partition.glue_eqOn F.piece_compatible L

/-- The glued shape agrees pointwise with the right cubic on the closed right cell. -/
theorem bubble_eqOn_right : EqOn F.bubble (β(R, rR)) (closure (K R)) := by
  rw [← F.piece_right]
  exact M.partition.glue_eqOn F.piece_compatible R

/-- The glued shape is zero on every other closed tetrahedron. -/
theorem bubble_eqOn_other {i : I} (hl : i ≠ L) (hr : i ≠ R) :
    EqOn F.bubble 0 (closure (K i)) := by
  rw [← F.piece_other hl hr]
  exact M.partition.glue_eqOn F.piece_compatible i

/-- The actual pointwise representative vanishes outside the two closed cells. -/
theorem bubble_eqOn_zero : EqOn F.bubble 0 ((closure (K L) ∪ closure (K R))ᶜ) := by
  intro x hx
  change x ∉ closure (K L) ∪ closure (K R) at hx
  unfold bubble AffineCellPartition.glue
  split
  · rename_i h
    have hc := h.choose_spec
    have hl : h.choose ≠ L := fun he => hx (Or.inl (he ▸ hc))
    have hr : h.choose ≠ R := fun he => hx (Or.inr (he ▸ hc))
    rw [F.piece_other hl hr]
  · rfl

/-- The pointwise representative satisfies the homogeneous boundary condition on the domain. -/
theorem bubble_eqOn_frontier : EqOn F.bubble 0 (frontier (Ω : Set V)) := by
  intro x hx
  have ho : x ∉ (Ω : Set V) := (Ω.isOpen.frontier_eq ▸ hx).2
  have on_frontier (i : I) (hi : x ∈ closure (K i)) : x ∈ frontier (K i) := by
    rw [(M.partition.cell i).isOpen.frontier_eq]
    exact ⟨hi, fun h => ho (M.cell_le i h)⟩
  by_cases hl : x ∈ closure (K L)
  · rw [F.bubble_eqOn_left hl, Pi.zero_apply, ← not_ne_iff,
      localFaceBubble_ne_zero_iff_of_frontier M L rL (on_frontier L hl)]
    exact fun h => ho (F.interior h)
  by_cases hr : x ∈ closure (K R)
  · rw [F.bubble_eqOn_right hr, Pi.zero_apply, ← not_ne_iff,
      localFaceBubble_ne_zero_iff_of_frontier M R rR (on_frontier R hr), ← F.openFace_eq]
    exact fun h => ho (F.interior h)
  exact F.bubble_eqOn_zero (fun h => h.elim hl hr)

variable [Finite I]

private theorem exists_bubbleSobolev :
    ∃ u : SobolevEuclideanZero 3 1 2 Ω,
      fn u.val =ᵐ[volume.restrict (Ω : Set V)] F.bubble := by
  let _ := Fintype.ofFinite I
  have hmem : MemSobolev F.bubble 1 2 Ω volume :=
    M.partition.memSobolev_glue (by decide) F.piece_compatible F.piece_contDiff 2
  obtain ⟨u, hu⟩ := (hmem.memSobolevMultiIndex
    (b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis)).exists_sobolevMultiIndex
  refine ⟨⟨u, SobolevEuclideanZero.mem_of_continuousOn_closure_of_eqOn_frontier
    ENNReal.ofNat_ne_top u hu ?_ F.bubble_eqOn_frontier⟩, hu⟩
  exact M.partition.continuousOn_glue F.piece_compatible
    (fun i => (F.piece_contDiff i).continuous.continuousOn)

/-- The glued scalar face bubble in the homogeneous Sobolev space. -/
def bubbleSobolev : SobolevEuclideanZero 3 1 2 Ω := F.exists_bubbleSobolev.choose

/-- The homogeneous Sobolev scalar is represented by the pointwise glued shape. -/
theorem bubbleSobolev_ae_eq :
    fn F.bubbleSobolev.val =ᵐ[volume.restrict (Ω : Set V)] F.bubble :=
  F.exists_bubbleSobolev.choose_spec

/-- A constant vector direction times the face bubble gives a homogeneous Stokes velocity. -/
def velocity (a : V) : stokesZeroBoundaryVelocity Ω :=
  ⟨WithLp.toLp 2 (fun k => a k • F.bubbleSobolev.val),
    fun k => (SobolevEuclideanZero 3 1 2 Ω).smul_mem (a k) F.bubbleSobolev.property⟩

/-- Each component is represented by its amplitude times the two-cell cubic. -/
theorem velocity_ae_eq (a : V) (k : Fin 3) :
    fn ((F.velocity a).val k) =ᵐ[volume.restrict (Ω : Set V)] fun x => a k * F.bubble x :=
  (fn_smul _ _).trans (F.bubbleSobolev_ae_eq.const_smul (a k))

/-- The physical face velocity has zero full trace for any available boundary trace family. -/
theorem velocity_fullTrace {B : BoundaryData Ω} (tr : B.TraceFamily) (a : V) :
    stokesBoundaryTrace Ω tr univ (F.velocity a).val = 0 :=
  (stokesFullTrace_eq_zero_iff Ω tr _).2 fun k =>
    tr.traceL_eq_zero_of_mem_zero ENNReal.ofNat_ne_top ((F.velocity a).property k)


/-- Every velocity component restricts to the affine pullback of an enriched
reference polynomial on each cell. -/
theorem velocity_cellPolynomial (a : V) (k : Fin 3) (i : I) :
    ∃ p ∈ stokesTetrahedronP2Star,
      fn ((F.velocity a).val k) =ᵐ[volume.restrict (K i)]
        fun x => eval (fun j => (M.linear i).symm (x - M.origin i) j) p := by
  have hle : volume.restrict (K i) ≤ volume.restrict (Ω : Set V) :=
    Measure.restrict_mono (M.cell_le i) le_rfl
  have h := ae_mono hle (F.velocity_ae_eq a k)
  have hm := ae_restrict_mem (μ := volume) (M.partition.cell i).isOpen.measurableSet
  have hshape (r : Fin 4) (he : EqOn F.bubble (β(i, r)) (closure (K i))) :
      ∃ p ∈ stokesTetrahedronP2Star,
        fn ((F.velocity a).val k) =ᵐ[volume.restrict (K i)]
          fun x => eval (fun j => (M.linear i).symm (x - M.origin i) j) p := by
    let p := stokesTetrahedronP2StarBubble (some r)
    have hp : p ∈ stokesTetrahedronP2Star :=
      (show Submodule.span ℝ (range stokesTetrahedronP2StarBubble) ≤
        stokesTetrahedronP2Star from le_sup_right) (Submodule.subset_span ⟨some r, rfl⟩)
    refine ⟨a k • p, stokesTetrahedronP2Star.smul_mem (a k) hp, ?_⟩
    filter_upwards [h, hm] with x hx hi
    rw [hx, he (subset_closure hi), smul_eq_C_mul, map_mul, eval_C]
    rfl
  by_cases hl : i = L
  · subst i
    exact hshape rL F.bubble_eqOn_left
  by_cases hr : i = R
  · subst i
    exact hshape rR F.bubble_eqOn_right
  refine ⟨0, stokesTetrahedronP2Star.zero_mem, ?_⟩
  filter_upwards [h, hm] with x hx hi
  rw [hx, F.bubble_eqOn_other hl hr (subset_closure hi), Pi.zero_apply, mul_zero, map_zero]

private abbrev stokesPartition : StokesElementPartition Ω I where
  cell := M.partition.cell
  cell_le := M.cell_le
  cover := M.partition.iUnion_cell_ae_eq
  disjoint := fun _ _ hij => (M.partition.cell_disjoint hij).aedisjoint

private theorem velocity_weakDeriv_on_piece (a : V) (i : I) (k l : Fin 3) :
    (weakDeriv ((F.velocity a).val k) (MultiIndexLE.single l) : V → ℝ)
      =ᵐ[volume.restrict (K i)] fun x => a k * fderiv ℝ (F.piece i) x (single l 1) := by
  let f := fun x => a k * F.piece i x
  have hf : ContDiff ℝ 1 f := contDiff_const.mul (F.piece_contDiff i)
  have hle : volume.restrict (K i) ≤ volume.restrict (Ω : Set V) :=
    Measure.restrict_mono (M.cell_le i) le_rfl
  have hrep : fn ((F.velocity a).val k) =ᵐ[volume.restrict (K i)] f := by
    filter_upwards [ae_mono hle (F.velocity_ae_eq a k),
      ae_restrict_mem (M.partition.cell i).isOpen.measurableSet] with x hx hi
    exact hx.trans (congrArg (a k * ·)
      (M.partition.glue_eqOn F.piece_compatible i (subset_closure hi)))
  refine ((stokesPartition (M := M)).weakDeriv_eq_fderiv i _ hf.contDiffOn hrep l).mono
    fun x hx => ?_
  rw [hx]
  exact congrArg (fun D : V →L[ℝ] ℝ => D (single l 1))
    (((F.piece_contDiff i).differentiable one_ne_zero x).hasFDerivAt.const_mul (a k)).fderiv


/-- Each weak gradient component of the two-cell velocity is bounded on any
cell by the corresponding inverse chart norm times its amplitude norm. -/
theorem velocity_weakDeriv_abs_le (a : V) (i : I) (k l : Fin 3) :
    ∀ᵐ x ∂volume.restrict (K i),
      |weakDeriv ((F.velocity a).val k) (MultiIndexLE.single l) x| ≤
        243 * ‖(M.linear i).symm.toContinuousLinearMap‖ * ‖a‖ := by
  have h (r : Fin 4) (x : V) (hx : x ∈ K i) :
      |a k * fderiv ℝ (β(i, r)) x (single l 1)| ≤
        243 * ‖(M.linear i).symm.toContinuousLinearMap‖ * ‖a‖ := by
    have he : ‖(single l (1 : ℝ) : V)‖ = 1 := by simp
    have hd := (fderiv ℝ (β(i, r)) x).le_opNorm (single l 1)
    rw [he, mul_one] at hd
    rw [abs_mul, ← Real.norm_eq_abs, ← Real.norm_eq_abs, mul_comm]
    exact mul_le_mul (hd.trans (stokesTetrahedronLocalFaceBubble_fderiv_norm_le M i r
      (subset_closure hx))) (PiLp.norm_apply_le a k) (norm_nonneg _) (by positivity)
  filter_upwards [F.velocity_weakDeriv_on_piece a i k l,
    ae_restrict_mem (M.partition.cell i).isOpen.measurableSet] with x hx hi
  rw [hx]
  by_cases hl : i = L
  · subst i
    rw [F.piece_left]
    exact h rL x hi
  by_cases hr : i = R
  · subst i
    rw [F.piece_right]
    exact h rR x hi
  simp only [F.piece_other hl hr, Pi.zero_def, fderiv_const_apply, zero_apply, mul_zero,
    abs_zero]
  positivity

/-- All weak gradient components vanish off the two incident cells. -/
theorem velocity_weakDeriv_ae_zero (a : V) {i : I} (hl : i ≠ L) (hr : i ≠ R)
    (k l : Fin 3) :
    (weakDeriv ((F.velocity a).val k) (MultiIndexLE.single l) : V → ℝ)
      =ᵐ[volume.restrict (K i)] 0 := by
  simpa only [F.piece_other hl hr, Pi.zero_def, fderiv_const_apply, zero_apply, mul_zero] using
    F.velocity_weakDeriv_on_piece a i k l


private theorem sum_direction (D : V →L[ℝ] ℝ) (a : V) :
    (∑ k : Fin 3, a k * D (single k 1)) = D a := by
  have ha : (∑ k : Fin 3, a k • single k (1 : ℝ)) = a := by
    simpa only [basisFun_repr, basisFun_apply] using (basisFun (Fin 3) ℝ).sum_repr a
  simp only [← smul_eq_mul, ← map_smul, ← map_sum, ha]

private theorem velocity_divergence_on_piece (a : V) (i : I) :
    (stokesDivergence Ω (F.velocity a).val : V → ℝ)
      =ᵐ[volume.restrict (K i)] fun x => fderiv ℝ (F.piece i) x a := by
  rw [stokesDivergence_apply]
  let d (k : Fin 3) := weakDeriv ((F.velocity a).val k) (MultiIndexLE.single k)
  have hle : volume.restrict (K i) ≤ volume.restrict (Ω : Set V) :=
    Measure.restrict_mono (M.cell_le i) le_rfl
  change (↑↑(∑ k, d k) : V → ℝ) =ᵐ[_] _
  filter_upwards [ae_mono hle (Lp.coeFn_fun_finsetSum Finset.univ d),
    ae_all_iff.2 (fun k => F.velocity_weakDeriv_on_piece a i k k)] with x hx hk
  rw [hx, ← sum_direction]
  exact Finset.sum_congr rfl fun k _ => hk k

/-- The actual weak divergence has the left-cell flux in physical affine coordinates. -/
theorem velocity_integral_divergence_left (a : V) :
    (∫ x in K L, stokesDivergence Ω (F.velocity a).val x) =
      -(9 / 40) * |LinearMap.det (M.linear L : V →ₗ[ℝ] V)| * Dλ(L, rL) a := by
  rw [integral_congr_ae (F.velocity_divergence_on_piece a L), F.piece_left,
    stokesTetrahedronLocalFaceBubble_integral_fderiv]

/-- The actual weak divergence has the right-cell flux in physical affine coordinates. -/
theorem velocity_integral_divergence_right (a : V) :
    (∫ x in K R, stokesDivergence Ω (F.velocity a).val x) =
      -(9 / 40) * |LinearMap.det (M.linear R : V →ₗ[ℝ] V)| * Dλ(R, rR) a := by
  rw [integral_congr_ae (F.velocity_divergence_on_piece a R), F.piece_right,
    stokesTetrahedronLocalFaceBubble_integral_fderiv]

/-- The actual weak divergence vanishes on every tetrahedron off the two-cell support. -/
theorem velocity_divergence_ae_zero (a : V) {i : I} (hl : i ≠ L) (hr : i ≠ R) :
    (stokesDivergence Ω (F.velocity a).val : V → ℝ) =ᵐ[volume.restrict (K i)] 0 := by
  simpa [F.piece_other hl hr, Pi.zero_def] using F.velocity_divergence_on_piece a i


omit [Finite I] in
private theorem sum_incident_cells [Fintype I] (f : I → ℝ)
    (hf : ∀ i, i ≠ L → i ≠ R → f i = 0) :
    ∑ i, f i = f L + f R := by
  classical
  rw [← Finset.sum_subset (Finset.subset_univ ({L, R} : Finset I))]
  · rw [Finset.sum_insert (Finset.notMem_singleton.2 F.distinct), Finset.sum_singleton]
  · intro i _ hi
    exact hf i (fun h => hi (by simp [h])) (fun h => hi (by simp [h]))

/-- The two cell divergence integrals have opposite signs for every physical amplitude. -/
theorem velocity_integral_divergence_balance (a : V) :
    (∫ x in K R, stokesDivergence Ω (F.velocity a).val x) =
      -(∫ x in K L, stokesDivergence Ω (F.velocity a).val x) := by
  let _ := Fintype.ofFinite I
  have : IsFiniteMeasure (volume.restrict (Ω : Set V)) :=
    isFiniteMeasure_restrict.2 M.bounded.measure_lt_top.ne
  let d := stokesDivergence Ω (F.velocity a).val
  let f (i : I) := ∫ x in K i, d x
  have hz : (∫ x in (Ω : Set V), d x) = 0 := by
    rw [← stokesConstantPressure_inner]
    exact (mem_stokesMeanZeroPressure_iff_inner Ω d).1
      (stokesDivergence_mem_meanZero_of_zeroBoundary (d := 1) (F.velocity a))
  have hi : Integrable d (volume.restrict (Ω : Set V)) :=
    (Lp.memLp d).integrable (by norm_num)
  have hd : (∫ x in (Ω : Set V), d x) = ∑ i, f i := by
    have h := congrArg (fun μ : Measure V => ∫ x, d x ∂μ) M.partition.volume_restrict_eq_sum
    exact h.trans (integral_finsetSum_measure fun i _ =>
      hi.mono_measure (Measure.restrict_mono (M.cell_le i) le_rfl))
  rw [hd] at hz
  rw [F.sum_incident_cells f (fun i hl hr => by
    simpa [f, d] using integral_congr_ae (F.velocity_divergence_ae_zero a hl hr))] at hz
  exact eq_neg_of_add_eq_zero_right hz

/-- In the positive pressure–divergence convention, a piecewise constant
pressure couples through its left minus right value times the left-cell flux. -/
theorem pressureForm_piecewiseConstant (a : V) (q : StokesPressure Ω) (c : I → ℝ)
    (hq : ∀ i, (q : V → ℝ) =ᵐ[volume.restrict (K i)] fun _ => c i) :
    stokesPressureForm Ω q (F.velocity a).val =
      (c L - c R) * (∫ x in K L, stokesDivergence Ω (F.velocity a).val x) := by
  let _ := Fintype.ofFinite I
  let d := stokesDivergence Ω (F.velocity a).val
  change ⟪q, d⟫_ℝ = _
  rw [L2.inner_eq_integral_mul, (stokesPartition (M := M)).integral_mul_eq_sum]
  have he (i : I) : (∫ x in K i, q x * d x) = c i * (∫ x in K i, d x) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hq i] with x hx
    rw [hx]
  simp_rw [he]
  rw [F.sum_incident_cells _ (fun i hl hr => by
    rw [integral_congr_ae (F.velocity_divergence_ae_zero a hl hr)]
    simp), F.velocity_integral_divergence_balance]
  ring


omit [Finite I] in
private theorem bubble_ae_eq_on_faceMeasure (i : I) (r : Fin 4)
    (hcell : face(i, r) ⊆ closure (K i))
    (hshape : EqOn F.bubble (β(i, r)) (closure (K i))) :
    F.bubble =ᵐ[stokesTetrahedronFaceMeasure M i r] β(i, r) := by
  have hi : ∀ᵐ x ∂stokesTetrahedronFaceMeasure M i r, x ∈ openFace(i, r) :=
    ae_iff.2 (stokesTetrahedronFaceMeasure_compl_openFace M i r)
  exact hi.mono fun x hx => hshape (hcell hx.1)

omit [Finite I] in
private theorem bubble_ae_eq_on_leftFaceMeasure :
    F.bubble =ᵐ[stokesTetrahedronFaceMeasure M L rL] β(L, rL) :=
  F.bubble_ae_eq_on_faceMeasure L rL (F.left_face ▸ inter_subset_left)
    F.bubble_eqOn_left

omit [Finite I] in
private theorem bubble_ae_eq_on_rightFaceMeasure :
    F.bubble =ᵐ[stokesTetrahedronFaceMeasure M R rR] β(R, rR) :=
  F.bubble_ae_eq_on_faceMeasure R rR (F.right_face ▸ inter_subset_right)
    F.bubble_eqOn_right

/-- Left-cell integrated weak divergence equals the outward flux of the glued trace. -/
theorem velocity_integral_divergence_eq_leftSurfaceFlux (a : V) :
    (∫ x in K L, stokesDivergence Ω (F.velocity a).val x) =
      ∫ x, F.bubble x * ⟪normal(L, rL), a⟫_ℝ ∂stokesTetrahedronFaceMeasure M L rL := by
  rw [integral_congr_ae (F.velocity_divergence_on_piece a L), F.piece_left,
    stokesTetrahedronLocalFaceBubble_integral_fderiv_eq_flux]
  rw [integral_mul_const, integral_mul_const, integral_congr_ae F.bubble_ae_eq_on_leftFaceMeasure]

/-- Right-cell integrated weak divergence equals the outward flux of the glued trace. -/
theorem velocity_integral_divergence_eq_rightSurfaceFlux (a : V) :
    (∫ x in K R, stokesDivergence Ω (F.velocity a).val x) =
      ∫ x, F.bubble x * ⟪normal(R, rR), a⟫_ℝ ∂stokesTetrahedronFaceMeasure M R rR := by
  rw [integral_congr_ae (F.velocity_divergence_on_piece a R), F.piece_right,
    stokesTetrahedronLocalFaceBubble_integral_fderiv_eq_flux]
  rw [integral_mul_const, integral_mul_const, integral_congr_ae F.bubble_ae_eq_on_rightFaceMeasure]

/-- For arbitrary amplitude, the left flux is $9/20$ times area times the outward component. -/
theorem velocity_integral_divergence_left_eq_area (a : V) :
    (∫ x in K L, stokesDivergence Ω (F.velocity a).val x) =
      (9 / 20) * stokesTetrahedronFaceArea M L rL * ⟪normal(L, rL), a⟫_ℝ := by
  rw [F.velocity_integral_divergence_eq_leftSurfaceFlux, integral_mul_const,
    integral_congr_ae F.bubble_ae_eq_on_leftFaceMeasure,
    stokesTetrahedronLocalFaceBubble_integral_face]

/-- For arbitrary amplitude, the right flux is $9/20$ times area times the outward component. -/
theorem velocity_integral_divergence_right_eq_area (a : V) :
    (∫ x in K R, stokesDivergence Ω (F.velocity a).val x) =
      (9 / 20) * stokesTetrahedronFaceArea M R rR * ⟪normal(R, rR), a⟫_ℝ := by
  rw [F.velocity_integral_divergence_eq_rightSurfaceFlux, integral_mul_const,
    integral_congr_ae F.bubble_ae_eq_on_rightFaceMeasure,
    stokesTetrahedronLocalFaceBubble_integral_face]

/-- The left outward normal test pairs with the cellwise constant pressure
jump using the exact strictly positive coefficient $9/20$ times physical face area. -/
theorem pressureForm_outwardNormal (q : StokesPressure Ω) (c : I → ℝ)
    (hq : ∀ i, (q : V → ℝ) =ᵐ[volume.restrict (K i)] fun _ => c i) :
    stokesPressureForm Ω q (F.velocity (normal(L, rL))).val =
      (9 / 20) * stokesTetrahedronFaceArea M L rL * (c L - c R) := by
  rw [F.pressureForm_piecewiseConstant _ q c hq, F.velocity_integral_divergence_left_eq_area,
    real_inner_self_eq_norm_sq, (stokesTetrahedronFaceOutwardNormal_geometry M L rL).1]
  ring

end StokesTetrahedronInteriorFace
end
end ElmanSilvesterWathen.Chapter03
