/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter01.PlanarStiffness
import NumlibSurface.ElmanSilvesterWathen.Chapter01.PlanarPolynomialMass
import Numlib.NumericalAnalysis.FiniteElement.Interpolation.NodalInverse

/-!
# Elman, Silvester and Wathen, Chapter 1: Higher-order stiffness bounds on planar Poisson meshes

A fixed reference nodal span has a uniform inverse estimate. The minimum angle and aspect conditions
supply the inscribed diameter needed to map it to mesh cells. Together with the planar mass estimate
and homogeneous trace coercivity, this gives the stiffness and condition-number bounds of Remark
1.34. This material accompanies Chapter 1 of [elman2014finite].
-/

open Approximation EuclideanSpace Elliptic Matrix MeasureTheory Metric MvPolynomial Set
open SobolevMultiIndex TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace

namespace ElmanSilvesterWathen.Chapter01

noncomputable section

local notation "V" => FlowSpace 2
local notation "H[" D "]" => SobolevEuclidean 2 1 2 D
local notation "μ[" D "]" => volume.restrict (D : Set V)

variable {D : Opens V}

private abbrev restrictH1 {U : Opens V} (hU : U ≤ D) (u : H[D]) : H[U] :=
  restrictL ℝ (basisFun (Fin 2) ℝ).toBasis 1 2 volume hU u

private theorem planarInverse_of_affineNodalSpan {Kref : Opens V} {J : Type*} [Fintype J]
    (φ : J → V → ℝ) (hφ : ∀ j, ContDiff ℝ 1 (φ j)) (hb : Bornology.IsBounded (Kref : Set V))
    {z : V} {r : ℝ} (hr : 0 < r) (hball : closedBall z (r / 2) ⊆ Kref) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {D : Opens V} {I : Type*} [Finite I]
      (cell : I → Opens V) (_hcell : ∀ i, cell i ≤ D)
      (_hcover : (⋃ i, (cell i : Set V)) =ᵐ[volume] (D : Set V))
      (_hdisj : Pairwise (fun i i' => AEDisjoint volume (cell i : Set V) (cell i' : Set V)))
      (T : I → V ≃L[ℝ] V) (b : I → V)
      (_himage : ∀ i, (fun x => T i x + b i) '' (Kref : Set V) = cell i)
      {s : ℝ}, 0 < s → (∀ i, ∃ w : V, closedBall w (s / 2) ⊆ cell i) →
      ∀ u : H[D], (∀ i, ∃ a : J → ℝ,
        fn u =ᵐ[μ[cell i]] fun x => ∑ j, a j * φ j ((T i).symm (x - b i))) →
      gradNorm u ^ 2 ≤ (C / s) ^ 2 * ‖poissonVolumeValue u‖ ^ 2 := by
  obtain ⟨C, hC, hlocal⟩ := FiniteElement.affineNodalSpan_inverse φ hφ hb hr hball
  refine ⟨C, hC, fun {D I} _ cell hcell hcover hdisj T b hT s hs hballs u hrep => ?_⟩
  apply planarGradNorm_sq_le_of_local_inverse cell hcell hcover hdisj
  intro i
  let v := restrictH1 (hcell i) u
  obtain ⟨w, hw⟩ := hballs i
  obtain ⟨a, ha⟩ := hrep i
  have hae : fn v =ᵐ[μ[cell i]] fun x => ∑ j, a j * φ j ((T i).symm (x - b i)) :=
    (fn_restrictL (hcell i) u).trans ha
  exact poissonGradNorm_le_of_seminorm_inverse v hae (div_nonneg hC hs.le)
    (hlocal (T i) (b i) (cell i) (hT i) ((hT i) ▸ isBounded_image_affine (T i) (b i) hb) hs hw a)

private theorem poissonPk_cell_shape_span {k : ℕ} (hk : 0 < k)
    (M : Triangulation D) (v : M.polySpace 2 k) (i : M.elems) :
    ∃ a : Fin (Fintype.card (LagrangeElement.LatticeNode k)) → ℝ,
      fn v.val =ᵐ[volume.restrict (M.K i)] fun x =>
        ∑ j, a j * LagrangeElement.shape k j ((M.linearPart i).symm (x - i.val 0)) := by
  obtain ⟨q, hq, he⟩ := M.isPiecewisePoly_polySpaceRep 2 v i
  refine ⟨fun j => MvPolynomial.eval (fun l => LagrangeElement.node k j l) q, ?_⟩
  have hv : fn v.val =ᵐ[volume.restrict (M.K i)] M.polySpaceRep 2 v :=
    ae_restrict_of_ae_restrict_of_subset (M.K_subset i) (M.fn_ae_eq_polySpaceRep 2 v)
  filter_upwards [hv, ae_restrict_mem (M.isOpen_K i).measurableSet] with x hx hmem
  rw [hx, he x (M.K_subset_closedK i hmem)]
  simpa only [nodalInterp_apply, smul_eq_mul, mul_comm] using
    (LagrangeElement.nodalInterp_eval hk q hq ((M.linearPart i).symm (x - i.val 0))).symm

/-- On shape-regular quasi-uniform triangular meshes, every weak Pₖ function
satisfies the mesh-wide gradient inverse estimate. -/
theorem poissonPk_inverse_family {k : ℕ} (hk : 0 < k) {G : Type*} (M : G → Triangulation D)
    [∀ g, Nonempty (M g).elems] (hs : definition_1_15 M) (hq : definition_1_31 M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g (u : (M g).polySpace 2 k),
      gradNorm u.val ^ 2 ≤ (C / (M g).meshSize) ^ 2 * ‖poissonVolumeValue u.val‖ ^ 2 := by
  obtain ⟨θ₀, hθ₀, hθall⟩ := hs
  obtain ⟨ρ, hρ, hq⟩ := hq
  let θ := min θ₀ (Real.pi / 3)
  have hθ : 0 < θ := lt_min hθ₀ (by positivity)
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ
    ((min_le_right _ _).trans_lt (by linarith [Real.pi_pos]))
  let scale := ρ * Real.sin θ / 16
  have hscale : 0 < scale := by dsimp [scale]; positivity
  obtain ⟨C, hC, hInv⟩ := planarInverse_of_affineNodalSpan (LagrangeElement.shape k)
    (fun i => (LagrangeElement.contDiff_shape k i).of_le (by simp))
    isBounded_referenceTriangle (by norm_num : (0 : ℝ) < 1 / 4) closedBall_subset_referenceTriangle
  refine ⟨C / scale, by positivity, fun g u => ?_⟩
  let T := M g
  have hh : 0 < T.meshSize := poissonTriangleMeshSize_pos T
  have hinball (i : T.elems) : ∃ z : V, closedBall z (scale * T.meshSize / 2) ⊆ T.Kopens i := by
    obtain ⟨z, hz⟩ := poissonTriangle_exists_closedBall T i hθ ((min_le_left _ _).trans (hθall g i))
    refine ⟨z, (closedBall_subset_closedBall ?_).trans hz⟩
    calc
      _ = (ρ * T.meshSize) * Real.sin θ / 32 := by dsimp [scale]; ring
      _ ≤ _ := by gcongr; exact hq g i
  have hb := hInv T.Kopens T.Kopens_le T.ae_eq_iUnion_K T.pairwise_disjoint_K.aedisjoint
    T.linearPart (fun i => i.val 0) T.image_referenceTriangle (mul_pos hscale hh) hinball
    u.val (poissonPk_cell_shape_span hk T u)
  rwa [← div_div] at hb

private theorem poissonQk_cell_shape_span {I : Type*} {k : ℕ}
    (G : PoissonRectangleNodalGrid k) (M : PoissonRectangleQ1Mesh D I)
    (u : M.tensorSpace G) (i : I) :
    ∃ a : (Fin 2 → Fin (k + 1)) → ℝ,
      fn u.val =ᵐ[μ[(M.cells i).cell]] fun x =>
        ∑ j, a j * TensorLagrange.shape G.axis j
          (fun d => (M.cells i).linearPart.symm (x - (M.cells i).center) d) := by
  obtain ⟨v, hv⟩ := u.property
  change M.tensorInterp G v = u.val at hv
  refine ⟨fun j => v ((M.cells i).tensorNode G j), ?_⟩
  rw [← hv]
  refine (M.fn_tensorInterp_on_cell G v i).trans (.of_forall fun x => ?_)
  simp only [PoissonRectangle.tensorInterpolate, poissonReferenceTensor, nodalInterp_apply,
    Function.comp_apply, PoissonRectangle.pullback, PoissonRectangle.tensorNode,
    smul_eq_mul, mul_comm]

/-- On fitted quasi-uniform rectangles, every weak Qₖ function satisfies a
mesh-wide gradient inverse estimate under the common aspect bound. -/
theorem poissonQk_inverse_family {k : ℕ} (A : PoissonRectangleNodalGrid k)
    {G : Type*} {I : G → Type*} [∀ g, Fintype (I g)] [∀ g, Nonempty (I g)]
    (M : ∀ g, PoissonRectangleQ1Mesh D (I g))
    (hs : definition_1_18 (fun g => (M g).cells)) {ρ : ℝ} (hρ : 0 < ρ)
    (hq : ∀ g i, ρ * (M g).meshSize ≤ ((M g).cells i).size) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g (u : (M g).tensorSpace A),
      gradNorm u.val ^ 2 ≤ (C / (M g).meshSize) ^ 2 * ‖poissonVolumeValue u.val‖ ^ 2 := by
  obtain ⟨β₀, hβ₀⟩ := hs
  let β := max β₀ 1
  have hβ : 0 < β := zero_lt_one.trans_le (le_max_right _ _)
  let scale := ρ / (2 * β)
  have hscale : 0 < scale := by dsimp [scale]; positivity
  let φ (j : Fin 2 → Fin (k + 1)) (x : V) := TensorLagrange.shape A.axis j (fun d => x d)
  have hbounded : Bornology.IsBounded (poissonReferenceSquare : Set V) :=
    Metric.isBounded_closedBall.subset (EuclideanSpace.rect_subset_closedBall _ _ _ _)
  have hball : closedBall (0 : V) ((1 : ℝ) / 2) ⊆ poissonReferenceSquare := by
    intro x hx
    have hn : ‖x‖ ≤ (1 : ℝ) / 2 := by simpa only [Metric.mem_closedBall, dist_zero_right] using hx
    have hc (i : Fin 2) : |x i| ≤ (1 : ℝ) / 2 := by
      simpa only [Real.norm_eq_abs] using (PiLp.norm_apply_le x i).trans hn
    change x ∈ (EuclideanSpace.rect _ _ _ _ : Set V)
    rw [EuclideanSpace.mem_rect]
    exact ⟨by linarith [(abs_le.mp (hc 0)).1], by linarith [(abs_le.mp (hc 0)).2],
      by linarith [(abs_le.mp (hc 1)).1], by linarith [(abs_le.mp (hc 1)).2]⟩
  obtain ⟨C, hC, hInv⟩ := planarInverse_of_affineNodalSpan φ
    (fun i => referenceTensorShape_contDiff A.axis i 1) hbounded zero_lt_one hball
  refine ⟨C / scale, by positivity, fun g u => ?_⟩
  let T := M g
  have hh : 0 < T.meshSize := poissonRectangleMeshSize_pos T
  have hinball (i : I g) : ∃ z : V, closedBall z (scale * T.meshSize / 2) ⊆ (T.cells i).cell := by
    let R := T.cells i
    have hb : R.aspect ≤ β := ((hβ₀ g i).2).trans (le_max_left β₀ 1)
    refine ⟨R.center, (closedBall_subset_closedBall ?_).trans
      (poissonRectangle_closedBall_subset_cell R hβ hb)⟩
    calc
      _ = (ρ * T.meshSize) / (4 * β) := by dsimp [scale]; ring
      _ ≤ _ := div_le_div_of_nonneg_right (hq g i) (by positivity)
  have hb := hInv (fun i => (T.cells i).cell) T.cell_le T.ae_union T.pairwise_disjoint.aedisjoint
    (fun i => (T.cells i).linearPart) (fun i => (T.cells i).center) (fun i => (T.cells i).image_ref)
    (mul_pos hscale hh) hinball u.val (poissonQk_cell_shape_span A T u)
  rwa [← div_div] at hb

/-- A triangular nodal function at a free lattice node has the homogeneous
trace on the selected whole edges. -/
theorem poissonPkNodalBasis_mem_traceKer {B : BoundaryData D} (tr : B.TraceFamily)
    {k : ℕ} (hk : 1 ≤ k) (M : Triangulation D) (edges : Finset (M.elems × Fin 3))
    (i : TriangleGlobalNode M (conformingTrianglePk M hk).node)
    (hi : i.val ∉ triangleEssentialEdgeUnion M edges) :
    (globalNodalBasis (conformingTrianglePk M hk) i : H[D]) ∈
      (poissonBoundaryTrace tr (triangleEssentialEdgeUnion M edges)).ker := by
  classical
  let P := conformingTrianglePk M hk
  apply triangleFreeNodalSpace_le_traceKer P tr (measurableSet_triangleEssentialEdgeUnion M edges)
    (triangleEssentialEdgeUnion_cover M edges) (LagrangeElement.isEdgeUnisolvent hk)
  refine ⟨globalNodalBasis P i, ?_, rfl⟩
  intro j hj
  have hne : j ≠ i := fun hij => hi (hij ▸ hj)
  rw [globalSimplicialNodalSpaces_apply, globalNodalBasis_eval, ite_eq_right hne]

attribute [local instance] PoissonRectangleQ1Mesh.tensorNodeFintype

/-- A rectangular tensor nodal function at a free Cartesian node has
homogeneous trace on the selected sides. -/
theorem poissonQkNodalBasis_mem_traceKer {I : Type*} [Finite I]
    {B : BoundaryData D} (tr : B.TraceFamily) {k : ℕ} (G : PoissonRectangleNodalGrid k)
    (M : PoissonRectangleQ1Mesh D I) (sides : Finset (I × Fin 4)) (i : M.TensorNode G)
    (hi : i.val ∉ M.essentialSides sides) :
    (M.tensorNodalBasis G i : H[D]) ∈ (poissonBoundaryTrace tr (M.essentialSides sides)).ker := by
  classical
  let a : M.TensorNode G → ℝ := Pi.single i 1
  let f := M.tensorNodalData G a
  have hbasis : (M.tensorNodalBasis G i : H[D]) = M.tensorInterp G f := by
    change (Module.Basis.ofEquivFun (M.tensorNodalInterpolation G).symm i : H[D]) = _
    rw [Module.Basis.coe_ofEquivFun, LinearEquiv.symm_symm]
    rfl
  have hz : M.AgreeOnSideNodes G sides f 0 := by
    intro e he j
    let p := (M.cells e.1).sideNode G e.2 j
    obtain ⟨l, h⟩ := (M.cells e.1).exists_tensorNode_eq_sideNode G e.2 j
    let x : M.TensorNode G := ⟨p, ⟨(e.1, l), h⟩⟩
    have hΓ : p ∈ M.essentialSides sides :=
      mem_iUnion₂.mpr ⟨e, he, (M.cells e.1).sideNode_mem_edge G e.2 j⟩
    have hne : x ≠ i := fun hxi => hi (congrArg Subtype.val hxi ▸ hΓ)
    exact (M.tensorNodalData_apply G a x).trans (Pi.single_eq_of_ne hne 1)
  rw [hbasis, LinearMap.mem_ker]
  change poissonBoundaryTrace tr (M.essentialSides sides) (M.tensorInterp G f) = 0
  have hzero : M.tensorInterp G (0 : V → ℝ) = 0 := map_zero (M.tensorInterpLinear G)
  simpa only [hzero, map_zero] using M.tensorInterp_trace_eq_of_agree G tr sides hz

open Classical in
/-- **Remark 1.34** of [elman2014finite], equation (1.119) for both higher-order
planar families. The Galerkin stiffness matrices use the physical free nodes
obtained by deleting precisely the nodes on the fixed Dirichlet part. -/
theorem remark_1_34 {k : ℕ} (hk : 2 ≤ k) (A : PoissonRectangleNodalGrid k)
    {G : Type*} {I : G → Type*} [∀ g, Fintype (I g)] [∀ g, Nonempty (I g)]
    (M : G → Triangulation D) [∀ g, Nonempty (M g).elems]
    (R : ∀ g, PoissonRectangleQ1Mesh D (I g))
    (hM : definition_1_15 M) (hMq : definition_1_31 M)
    (hR : definition_1_18 (fun g => (R g).cells))
    {ρ : ℝ} (hρ : 0 < ρ) (hRq : ∀ g i, ρ * (R g).meshSize ≤ ((R g).cells i).size)
    {B : BoundaryData D} (tr : B.TraceFamily) {Γ : Set V} (hΓ : B.σ Γ ≠ 0)
    (hD : IsPreconnected (D : Set V))
    (hcpt : IsCompactEmbedding (poissonVolumeValue : H[D] →L[ℝ] poissonL2 D).toLinearMap)
    (edges : ∀ g, Finset ((M g).elems × Fin 3)) (sides : ∀ g, Finset (I g × Fin 4))
    (he : ∀ g, triangleEssentialEdgeUnion (M g) (edges g) = Γ)
    (hs : ∀ g, (R g).essentialSides (sides g) = Γ)
    (hT : ∀ g, Nonempty {i : TriangleGlobalNode (M g) (conformingTrianglePk (k := k) (M g)
      (by omega)).node // i.val ∉ Γ})
    (hQ : ∀ g, Nonempty {i : (R g).TensorNode A // i.val ∉ Γ}) :
    let hk' : 1 ≤ k := by omega
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      (∀ g, PlanarStiffnessBounds (poissonStiffness (poissonFreeNodalBasis
        (globalNodalBasis (conformingTrianglePk (M g) hk'))
        (Function.Embedding.subtype fun i => i.val ∉ Γ))) c C (M g).meshSize) ∧
      (∀ g, PlanarStiffnessBounds (poissonStiffness (poissonFreeNodalBasis
        ((R g).tensorNodalBasis A)
        (Function.Embedding.subtype fun i => i.val ∉ Γ))) c C (R g).meshSize) := by
  classical
  let _ := hT
  let _ := hQ
  let hk' : 1 ≤ k := by omega
  obtain ⟨a, b, ha, hb, hm, hr⟩ := remark_1_32 hk A M R hM hMq hR hρ hRq
  obtain ⟨p, hp, hP⟩ := lemma_1_2 tr hΓ hD hcpt
  obtain ⟨KT, hKT, hIt⟩ := poissonPk_inverse_family (k := k) hk' M hM hMq
  obtain ⟨KR, hKR, hIr⟩ := poissonQk_inverse_family A R hR hρ hRq
  let K := max KT KR
  refine ⟨a / p ^ 2, max (K ^ 2) 1 * b, by positivity, by positivity, ?_, ?_⟩
  · intro g
    let T := M g
    have hh : 0 < T.meshSize := poissonTriangleMeshSize_pos T
    have ht (j : {i : TriangleGlobalNode T (conformingTrianglePk T hk').node //
        i.val ∉ Γ}) :
        (globalNodalBasis (conformingTrianglePk T hk') j.val : H[D]) ∈
          (poissonBoundaryTrace tr Γ).ker := by
      have hj : j.val.val ∉ triangleEssentialEdgeUnion T (edges g) :=
        fun h => j.property (he g ▸ h)
      have h := poissonPkNodalBasis_mem_traceKer tr hk' T (edges g) j.val hj
      rwa [he g] at h
    have hInv (v : T.polySpace 2 k) :
        gradNorm v.val ^ 2 ≤ (K / T.meshSize) ^ 2 * ‖poissonVolumeValue v.val‖ ^ 2 :=
      (hIt g v).trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right (le_max_left _ _) hh.le) 2)
        (sq_nonneg _))
    obtain ⟨hp, hq, hc⟩ := planarStiffness_of_mass_and_inverse
      (globalNodalBasis (conformingTrianglePk T hk'))
      (Function.Embedding.subtype fun i => i.val ∉ Γ)
      tr hp ha hb hh hP ht (hm g) hInv
    exact ⟨hp, hq, hc⟩
  · intro g
    let T := R g
    have hh : 0 < T.meshSize := poissonRectangleMeshSize_pos T
    have ht (j : {i : T.TensorNode A // i.val ∉ Γ}) :
        (T.tensorNodalBasis A j.val : H[D]) ∈ (poissonBoundaryTrace tr Γ).ker := by
      have hj : j.val.val ∉ T.essentialSides (sides g) := fun h => j.property (hs g ▸ h)
      have h := poissonQkNodalBasis_mem_traceKer tr A T (sides g) j.val hj
      rwa [hs g] at h
    have hInv (v : T.tensorSpace A) :
        gradNorm v.val ^ 2 ≤ (K / T.meshSize) ^ 2 * ‖poissonVolumeValue v.val‖ ^ 2 :=
      (hIr g v).trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right (le_max_right _ _) hh.le) 2)
        (sq_nonneg _))
    obtain ⟨hp, hq, hc⟩ := planarStiffness_of_mass_and_inverse
      (T.tensorNodalBasis A) (Function.Embedding.subtype fun i => i.val ∉ Γ)
      tr hp ha hb hh hP ht (hr g) hInv
    exact ⟨hp, hq, hc⟩

end
end ElmanSilvesterWathen.Chapter01
