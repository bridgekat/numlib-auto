/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter02.UniformSquareTriangles
import NumlibSurface.ElmanSilvesterWathen.Chapter01.TriangularMassLumping

/-!
# Elman, Silvester and Wathen, Chapter 7: Free nodal reconstruction and mass on the fitted square triangulation

This module accompanies Chapter 7 of [elman2014finite]. The physical global P₁ vertex set and the
fitted square Q₁ vertex set have the same indexing by spatial points.
-/

open Matrix MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace Kronecker Matrix

namespace ElmanSilvesterWathen.Chapter07

open Chapter01 Chapter02 EuclideanSpace

noncomputable section

local notation "V" => FlowSpace 2
local notation "T[" n "," hh "]" => poissonUniformSquareTriangulation n hh
local notation "Q[" n "," hh "]" =>
  PoissonUniformSquareMesh.mesh (poissonUniformSquareMesh n hh)

private theorem triangleP1PhysicalNode_eq_vertex {D : Opens V} (T : Triangulation D)
    (t : T.elems) (a : Fin 3) :
    trianglePhysicalNode T (conformingTriangleP1 T).node t a = t.val a :=
  T.affine_referenceTriangleVertex t a

/-- The physical global P₁ vertex set and the fitted square Q₁ vertex set
have the same indexing by spatial points. -/
def squareP1NodeEquiv {n : ℕ} {h : ℝ} (hh : 0 < h) :
    TriangleGlobalNode (T[n,hh]) (conformingTriangleP1 (T[n,hh])).node ≃ (Q[n,hh]).Vertex := by
  let T := T[n,hh]
  let Q := Q[n,hh]
  change ↥(Set.range (fun q : T.elems × Fin 3 =>
    trianglePhysicalNode T (conformingTriangleP1 T).node q.1 q.2)) ≃ ↥Q.vertexSet
  refine Equiv.subtypeEquivRight fun x => ?_
  change x ∈ Set.range (fun q : T.elems × Fin 3 =>
    trianglePhysicalNode T (conformingTriangleP1 T).node q.1 q.2) ↔
    x ∈ (poissonUniformSquareMesh n hh).mesh.vertexSet
  rw [← poissonUniformSquareTriangulation_vertices_eq n hh]
  constructor
  · rintro ⟨⟨t, a⟩, rfl⟩
    change trianglePhysicalNode T (conformingTriangleP1 T).node t a ∈ (T.vertices : Set V)
    rw [triangleP1PhysicalNode_eq_vertex]
    exact T.vertex_mem_vertices t a
  · intro hx
    obtain ⟨t, a, ha⟩ := T.exists_vertex_of_mem_vertices hx
    exact ⟨(t, a), (triangleP1PhysicalNode_eq_vertex T t a).trans ha⟩

/-- A local triangular vertex corresponds to the matching vertex of its square cell. -/
theorem squareP1NodeEquiv_local {n : ℕ} {h : ℝ} (hh : 0 < h)
    (e : Fin (n + 1) × Fin (n + 1)) (b : Bool) (a : Fin 3) :
    squareP1NodeEquiv hh (triangleGlobalNode (T[n,hh]) (conformingTriangleP1 (T[n,hh])).node
      (poissonUniformSquareTriangulationIndex n hh (e, b)) a) =
      poissonQ1MassNode (Q[n,hh]) e (poissonSquareTriangleSlot b a) := by
  apply Subtype.ext
  change trianglePhysicalNode (T[n,hh]) (conformingTriangleP1 (T[n,hh])).node
      (poissonUniformSquareTriangulationIndex n hh (e, b)) a =
      ((Q[n,hh]).cells e).vertex (poissonSquareTriangleSlot b a)
  rw [triangleP1PhysicalNode_eq_vertex, (poissonUniformSquareMesh n hh).cells_eq e]
  exact poissonUniformSquareTriangulation_vertex hh e b a

/-- Embed the free square interior indices into the actual P₁ nodal space. -/
def squareP1InteriorEmbedding {n : ℕ} {h : ℝ} (hh : 0 < h) :
    (Fin n × Fin n) ↪ TriangleGlobalNode (T[n,hh]) (conformingTriangleP1 (T[n,hh])).node :=
  (poissonUniformSquareMesh n hh).interiorEmbedding.trans (squareP1NodeEquiv hh).symm.toEmbedding

/-- Exactly the vertices away from the physical boundary are free P₁ vertices. -/
theorem range_squareP1InteriorEmbedding {n : ℕ} {h : ℝ} (hh : 0 < h) :
    Set.range (squareP1InteriorEmbedding (n := n) hh) =
      {v | v.val ∉ frontier (poissonUniformSquareDomain n h : Set V)} := by
  let E := squareP1NodeEquiv (n := n) hh
  let M := poissonUniformSquareMesh n hh
  ext v
  change (∃ i, E.symm (M.interiorEmbedding i) = v) ↔ v.val ∉ _
  simp only [Equiv.symm_apply_eq]
  change E v ∈ Set.range M.interiorEmbedding ↔ _
  rw [M.range_interiorEmbedding]
  exact Iff.rfl

private def squareP1PolyMap {n : ℕ} {h : ℝ} (hh : 0 < h) :
    (Fin n × Fin n → ℝ) →ₗ[ℝ] (T[n,hh]).polySpace 2 1 :=
  let φ := globalNodalBasis (conformingTriangleP1 (T[n,hh]))
  ∑ i, (LinearMap.proj i).smulRight (φ (squareP1InteriorEmbedding hh i))

/-- Reconstruct a free P₁ coefficient array as an actual conforming Sobolev function. -/
def squareP1NodalMap {n : ℕ} {h : ℝ} (hh : 0 < h) :
    (Fin n × Fin n → ℝ) →ₗ[ℝ] SobolevEuclidean 2 1 2 (poissonUniformSquareDomain n h) :=
  ((T[n,hh]).polySpace 2 1).subtype.comp (squareP1PolyMap hh)

/-- The physical reconstruction is the expansion in the interior nodal basis. -/
theorem squareP1NodalMap_eq_sum {n : ℕ} {h : ℝ} (hh : 0 < h) (a : Fin n × Fin n → ℝ) :
    squareP1NodalMap hh a = ∑ i, a i •
      (globalNodalBasis (conformingTriangleP1 (T[n,hh])) (squareP1InteriorEmbedding hh i)).val := by
  simp only [squareP1NodalMap, squareP1PolyMap, LinearMap.comp_apply, LinearMap.sum_apply,
    LinearMap.smulRight_apply, LinearMap.proj_apply, map_sum, map_smul, Submodule.subtype_apply]

/-- The free P₁ reconstruction is injective by nodal evaluation. -/
theorem squareP1NodalMap_injective {n : ℕ} {h : ℝ} (hh : 0 < h) :
    Function.Injective (squareP1NodalMap (n := n) hh) := by
  classical
  let T := T[n,hh]
  let I := squareP1InteriorEmbedding (n := n) hh
  let E := conformingTriangleP1 T
  let F := squareP1PolyMap (n := n) hh
  intro u v huv
  have he : F u = F v := by
    apply Subtype.ext
    exact huv
  funext i
  have hn (a : Fin n × Fin n → ℝ) :
      globalSimplicialNodalSpaces E (F a) (I i) = a i := by
    simp only [F, squareP1PolyMap, LinearMap.sum_apply, LinearMap.smulRight_apply,
      LinearMap.proj_apply, map_sum, Finset.sum_apply, map_smul, Pi.smul_apply]
    simp only [globalSimplicialNodalSpaces_apply, globalNodalBasis_eval, I.injective.eq_iff,
      smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, I]
  rw [← hn u, he, hn]

/-- Interior P₁ nodal data reconstruct to a conforming function in (H^1_0). -/
theorem squareP1NodalMap_mem_zero {n : ℕ} {h : ℝ} (hh : 0 < h)
    (a : Fin n × Fin n → ℝ) :
    squareP1NodalMap hh a ∈ SobolevEuclideanZero 2 1 2 (poissonUniformSquareDomain n h) := by
  classical
  let T := T[n,hh]
  let D := poissonUniformSquareDomain n h
  let E := conformingTriangleP1 T
  let I := squareP1InteriorEmbedding (n := n) hh
  let φ := globalNodalBasis E
  let H₀ := SobolevEuclideanZero 2 1 2 D
  have hzero (i : Fin n × Fin n) : (φ (I i)).val ∈ H₀ := by
    let g := triangleNodalData E (Pi.single (I i) 1)
    have hg : EqOn g 0 (frontier (D : Set V)) := by
      intro x hx
      unfold g triangleNodalData
      split
      · rename_i hv
        change Pi.single (I i) 1 ⟨x, hv⟩ = 0
        apply Pi.single_eq_of_ne
        intro he
        have hfree : (I i).val ∉ frontier (D : Set V) := by
          have hi : I i ∈ Set.range (squareP1InteriorEmbedding (n := n) hh) := ⟨i, rfl⟩
          rwa [range_squareP1InteriorEmbedding] at hi
        apply hfree
        exact (congrArg Subtype.val he) ▸ hx
      · rfl
    let f := T.polySpaceRep 2 (φ (I i))
    have hf (x) (hx : x ∈ closure (D : Set V)) :
        f x = T.globalInterp E.node E.shape g x := by
      obtain ⟨t, ht⟩ := Set.mem_iUnion.1 ((T.closure_eq_iUnion_closedK).subset hx)
      have he : f = T.polySpaceRep 2 ((globalSimplicialNodalSpaces E).symm
          (Pi.single (I i) 1)) := by
        simp only [f, φ, globalNodalBasis, Module.Basis.coe_ofEquivFun]
      rw [he, globalNodalInterp_on_cell E _ t ht,
        T.globalInterp_eq_of_mem_closedK E.node E.shape E.conforming t g ht,
        T.localInterp_apply]
      apply Finset.sum_congr rfl
      intro j _
      congr 1
      exact (triangleNodalData_apply_node E _ t j).symm
    have hz : EqOn f 0 (frontier (D : Set V)) := fun x hx =>
      (hf x (frontier_subset_closure hx)).trans (T.globalInterp_eqOn_frontier E.node E.shape
        (poissonUniformSquareTriangulation_frontierSubsetEdges hh) E.conforming
        poissonP1_isEdgeUnisolvent hg hx)
    exact SobolevEuclideanZero.mem_of_continuousOn_closure_of_eqOn_frontier
      (by norm_num) (φ (I i)).val (T.fn_ae_eq_polySpaceRep 2 _)
      (T.continuousOn_polySpaceRep 2 _) hz
  rw [squareP1NodalMap_eq_sum]
  exact Submodule.sum_mem H₀ fun i _ => H₀.smul_mem (a i) (hzero i)

/-- The physical homogeneous Dirichlet P₁ coefficient map. -/
def squareP1DirichletNodalMap {n : ℕ} {h : ℝ} (hh : 0 < h) :
    (Fin n × Fin n → ℝ) →ₗ[ℝ]
      SobolevEuclideanZero 2 1 2 (poissonUniformSquareDomain n h) :=
  (squareP1NodalMap hh).codRestrict _ (squareP1NodalMap_mem_zero hh)

/-- Dirichlet reconstruction preserves the independence of the interior hat functions. -/
theorem squareP1DirichletNodalMap_injective {n : ℕ} {h : ℝ} (hh : 0 < h) :
    Function.Injective (squareP1DirichletNodalMap (n := n) hh) :=
  fun _ _ he => squareP1NodalMap_injective hh
    (congrArg (fun u : SobolevEuclideanZero 2 1 2 (poissonUniformSquareDomain n h) =>
      (u : SobolevEuclidean 2 1 2 (poissonUniformSquareDomain n h))) he)


/-- Sampling a datum that vanishes on the boundary gives
its physical P₁ interpolant through the free Dirichlet reconstruction. -/
theorem squareP1DirichletNodalMap_interpolate {n : ℕ} {h : ℝ} (hh : 0 < h) (f : V → ℝ)
    (hf : EqOn f 0 (frontier (poissonUniformSquareDomain n h : Set V))) :
    (squareP1DirichletNodalMap hh (fun i : Fin n × Fin n =>
      f (squareP1InteriorEmbedding hh i).val)).val = (poissonP1Interpolant (T[n,hh]) f).val := by
  classical
  let T := T[n,hh]
  let E := conformingTriangleP1 T
  let I := squareP1InteriorEmbedding (n := n) hh
  let F := squareP1PolyMap (n := n) hh
  let a (i : Fin n × Fin n) := f (I i).val
  change (F a).val = (poissonP1Interpolant T f).val
  apply congrArg Subtype.val
  apply (globalSimplicialNodalSpaces E).injective
  funext v
  have hfit : globalSimplicialNodalSpaces E (poissonP1Interpolant T f) v = f v.val :=
    poissonP1Interpolant_apply_node T f v
  rw [hfit]
  have hev :
      globalSimplicialNodalSpaces E (F a) v =
        ∑ i, a i * (if v = I i then 1 else 0) := by
    simp only [F, squareP1PolyMap, LinearMap.sum_apply, LinearMap.smulRight_apply,
      LinearMap.proj_apply, map_sum, Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
    simp only [globalSimplicialNodalSpaces_apply, globalNodalBasis_eval, E, I]
  rw [hev]
  by_cases hv : v ∈ Set.range I
  · obtain ⟨i, rfl⟩ := hv
    simp only [I.injective.eq_iff, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, a]
  · have hneq (i : Fin n × Fin n) : v ≠ I i := fun he => hv ⟨i, he.symm⟩
    have hb : v.val ∈ frontier (poissonUniformSquareDomain n h : Set V) := by
      by_contra ht
      apply hv
      change v ∈ Set.range (squareP1InteriorEmbedding (n := n) hh)
      rwa [range_squareP1InteriorEmbedding]
    simp only [hneq, ite_false, mul_zero, Finset.sum_const_zero, hf hb, Pi.zero_apply]

local notation "N[" n "," hh "]" =>
  TriangleGlobalNode (T[n,hh]) (ConformingTriangleElement.node (conformingTriangleP1 (T[n,hh])))

private theorem connectivity_comp_square {I J K : Type*} [Fintype J] [DecidableEq I] [DecidableEq J]
    (f : J → I) (g : K → J) :
    (connectivity (f ∘ g) : Matrix I K ℝ) = connectivity f * connectivity g := by
  classical
  ext i k
  simp only [Matrix.mul_apply, connectivity_apply, Function.comp_apply]
  rw [Finset.sum_eq_single (g k)]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

open scoped Classical in
/-- Scatter the two triangles in a square into its four corners before
assembling the mesh, with the same free nodal restriction. -/
theorem squareP1Scatter_to_cells {n : ℕ} {h : ℝ} (hh : 0 < h)
    (A : (T[n,hh]).elems → Matrix (Fin 3) (Fin 3) ℝ) :
    let E := poissonUniformSquareTriangulationIndex n hh
    let Q := Q[n,hh]
    let m (t) := triangleGlobalNode (T[n,hh]) (conformingTriangleP1 (T[n,hh])).node t
    let I := squareP1InteriorEmbedding (n := n) hh
    (∑ t, connectivity (m t) * A t * (connectivity (m t))ᵀ).submatrix I I =
      (∑ e, connectivity (poissonQ1MassNode Q e) *
        (∑ b : Bool, (connectivity (poissonSquareTriangleSlot b)) * A (E (e, b)) *
          (connectivity (poissonSquareTriangleSlot b))ᵀ) *
        (connectivity (poissonQ1MassNode Q e))ᵀ).submatrix
        (poissonUniformSquareMesh n hh).interiorEmbedding
        (poissonUniformSquareMesh n hh).interiorEmbedding := by
  intro E Q m I
  let W := squareP1NodeEquiv (n := n) hh
  let J := (poissonUniformSquareMesh n hh).interiorEmbedding
  have hm (e) (b) :
      (connectivity (m (E (e, b))) : Matrix N[n,hh] (Fin 3) ℝ).submatrix I id =
        (connectivity (poissonQ1MassNode Q e ∘ poissonSquareTriangleSlot b) :
          Matrix Q.Vertex (Fin 3) ℝ).submatrix J id := by
    ext i a
    simp only [Matrix.submatrix_apply, connectivity_apply, id_eq, Function.comp_apply]
    have hi : W (I i) = J i := W.apply_symm_apply (J i)
    have ha : W (m (E (e, b)) a) = poissonQ1MassNode Q e (poissonSquareTriangleSlot b a) :=
      squareP1NodeEquiv_local hh e b a
    have he : (I i = m (E (e, b)) a) ↔
        J i = poissonQ1MassNode Q e (poissonSquareTriangleSlot b a) := by
      rw [← hi, ← ha, W.injective.eq_iff]
    simp only [he]
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.sum_apply]
  let F (t : (T[n,hh]).elems) :=
    let P : Matrix N[n,hh] (Fin 3) ℝ := connectivity (m t)
    (P * A t * Pᵀ) (I i) (I j)
  change (∑ t, F t) = _
  rw [← E.sum_comp F, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro e _
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro b _
  let U : Matrix N[n,hh] (Fin 3) ℝ := connectivity (m (E (e, b)))
  let P : Matrix Q.Vertex (Fin 4) ℝ := connectivity (poissonQ1MassNode Q e)
  let G : Matrix (Fin 4) (Fin 3) ℝ := connectivity (poissonSquareTriangleSlot b)
  have hR : U.submatrix I id = (P * G).submatrix J id := by
    simpa only [U, P, G, ← connectivity_comp_square] using hm e b
  have hB {X : Type} (U : Matrix X (Fin 3) ℝ) (I : (Fin n × Fin n) → X) :
      (U * A (E (e, b)) * Uᵀ).submatrix I I =
        U.submatrix I id * A (E (e, b)) * (U.submatrix I id)ᵀ := by
    rw [Matrix.submatrix_mul _ _ _ id _ Function.bijective_id,
      Matrix.submatrix_mul _ _ _ id _ Function.bijective_id, ← Matrix.transpose_submatrix]
    rfl
  have he : (U * A (E (e, b)) * Uᵀ).submatrix I I =
      (P * (G * A (E (e, b)) * Gᵀ) * Pᵀ).submatrix J J := by
    have he : (P * G) * A (E (e, b)) * (P * G)ᵀ =
        P * (G * A (E (e, b)) * Gᵀ) * Pᵀ := by
      rw [Matrix.transpose_mul]
      simp only [Matrix.mul_assoc]
    rw [← he, hB U (⇑I), hB (P * G) (⇑J), hR]
  exact congrArg (fun B : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ => B i j) he

open scoped Classical in
/-- Assemble the row-summed P₁ element masses and delete the boundary unknowns. -/
def squareP1LumpedMass {n : ℕ} {h : ℝ} (hh : 0 < h) :
    Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ :=
  let T := T[n,hh]
  let m := triangleGlobalNode T (conformingTriangleP1 T).node
  let I := squareP1InteriorEmbedding (n := n) hh
  (∑ t : T.elems, connectivity (m t) *
    triangleP1LumpedMass (t.val 0) (t.val 1) (t.val 2) (T.li t) *
    (connectivity (m t))ᵀ).submatrix I I

private def intervalEndpointMass (p : Fin 2) : Matrix (Fin 2) (Fin 2) ℝ :=
  diagonal (Pi.single p 1)

private theorem assemble_intervalEndpointMass (n : ℕ) (p : Fin 2) :
    (∑ c : Fin (n + 1), poissonInteriorAxisScatter n c * intervalEndpointMass p *
      (poissonInteriorAxisScatter n c)ᵀ) = (1 : Matrix (Fin n) (Fin n) ℝ) := by
  ext i j
  rw [poissonAxisScatter_entry]
  fin_cases p <;> simp [intervalEndpointMass, Matrix.one_apply]

private theorem assemble_intervalIdentity (n : ℕ) :
    (∑ c : Fin (n + 1), poissonInteriorAxisScatter n c *
      (1 : Matrix (Fin 2) (Fin 2) ℝ) * (poissonInteriorAxisScatter n c)ᵀ) =
        (2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  ext i j
  rw [poissonAxisScatter_entry]
  by_cases hij : i = j <;> norm_num [hij]

private theorem squareP1LumpedMass_cell {n : ℕ} {h : ℝ} (hh : 0 < h)
    (e : Fin (n + 1) × Fin (n + 1)) :
    let T := T[n,hh]
    let t (b : Bool) := poissonUniformSquareTriangulationIndex n hh (e, b)
    let G (b : Bool) : Matrix (Fin 4) (Fin 3) ℝ := connectivity (poissonSquareTriangleSlot b)
    let I : Matrix (Fin 2) (Fin 2) ℝ := 1
    let D₀ := intervalEndpointMass 0
    let D₁ := intervalEndpointMass 1
    (∑ b, G b * triangleP1LumpedMass ((t b).val 0) ((t b).val 1) ((t b).val 2) (T.li (t b)) *
      (G b)ᵀ) =
      ((h ^ 2 / 6) • (I ⊗ₖ I + D₀ ⊗ₖ D₁ + D₁ ⊗ₖ D₀)).submatrix
        poissonSquareCorner poissonSquareCorner := by
  intro T t G I D₀ D₁
  have hd (b : Bool) :
      |(triangleJacobian ((t b).val 0) ((t b).val 1) ((t b).val 2)).det| = h ^ 2 := by
    rw [poissonUniformSquareTriangulation_jacobian_det hh e b, abs_of_nonneg (sq_nonneg h)]
  simp only [triangleP1LumpedMass_eq, hd, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, ← Finset.smul_sum, Matrix.submatrix_smul]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [G, I, D₀, D₁, intervalEndpointMass,
    Matrix.sum_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply,
    connectivity_apply,
    poissonSquareTriangleSlot, Fin.sum_univ_three, Fintype.sum_bool, Matrix.kroneckerMap_apply,
    Matrix.submatrix_apply, poissonSquareCorner, quadrilateralVertexIndex, Pi.single_apply,
    Matrix.diagonal_apply]

/-- Each free P₁ vertex receives exactly one square cell's area in lumped mass. -/
theorem squareP1LumpedMass_eq {n : ℕ} {h : ℝ} (hh : 0 < h) :
    squareP1LumpedMass (n := n) hh =
      (h ^ 2) • (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ) := by
  let M := poissonUniformSquareMesh n hh
  let I : Matrix (Fin 2) (Fin 2) ℝ := 1
  let D₀ := intervalEndpointMass 0
  let D₁ := intervalEndpointMass 1
  unfold squareP1LumpedMass
  rw [squareP1Scatter_to_cells hh]
  simp_rw [squareP1LumpedMass_cell hh]
  rw [M.submatrix_scatter_eq]
  simp only [Matrix.mul_smul, Matrix.smul_mul, ← Finset.smul_sum, Matrix.mul_add, Matrix.add_mul,
    Finset.sum_add_distrib, poissonSquareQ1Assemble_tensor, assemble_intervalEndpointMass,
    assemble_intervalIdentity, ← Matrix.one_kronecker_one, Matrix.kronecker_smul,
    Matrix.smul_kronecker, smul_smul]
  module


/-- The consistent finite element mass on the free physical triangular basis. -/
def squareP1Mass {n : ℕ} {h : ℝ} (hh : 0 < h) :
    Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ :=
  poissonMassMatrix (poissonFreeNodalBasis
    (globalNodalBasis (conformingTriangleP1 (T[n,hh]))) (squareP1InteriorEmbedding hh))

set_option maxHeartbeats 1000000 in
-- Elaborate the common ambient Sobolev type of the two nodal expansions.
/-- The consistent mass pairs the volume functions represented by free P₁ data. -/
theorem squareP1Mass_bilinear {n : ℕ} {h : ℝ} (hh : 0 < h)
    (x y : Fin n × Fin n → ℝ) :
    y ⬝ᵥ (squareP1Mass hh *ᵥ x) =
      ⟪poissonVolumeValue (squareP1NodalMap hh x),
        poissonVolumeValue (squareP1NodalMap hh y)⟫_ℝ := by
  let T := T[n,hh]
  let φ := globalNodalBasis (conformingTriangleP1 T)
  let I := squareP1InteriorEmbedding (n := n) hh
  let ψ := poissonFreeNodalBasis φ I
  have hφ (i : Fin n × Fin n) : (ψ i : SobolevEuclidean 2 1 2 (poissonUniformSquareDomain n h)) =
      (φ (I i)).val := Module.Basis.coe_span_apply _ i
  change y ⬝ᵥ (poissonMassMatrix ψ *ᵥ x) = _
  have hU (a : Fin n × Fin n → ℝ) :
      squareP1NodalMap hh a = ∑ i, a i •
        (ψ i : SobolevEuclidean 2 1 2 (poissonUniformSquareDomain n h)) := by
    rw [squareP1NodalMap_eq_sum]
    simp only [hφ, φ, T, I]
  rw [hU x, hU y]
  exact poissonMassMatrix_bilinear ψ x y

open scoped Classical in
/-- A bilinear pairing with a free assembled matrix equals the sum of the
element pairings after extending the nodal vectors by zero on the boundary. -/
theorem squareP1Scatter_bilinear {n : ℕ} {h : ℝ} (hh : 0 < h)
    (A : (T[n,hh]).elems → Matrix (Fin 3) (Fin 3) ℝ)
    (x y : Fin n × Fin n → ℝ) :
    let T := T[n,hh]
    let I := squareP1InteriorEmbedding (n := n) hh
    let P : Matrix N[n,hh] (Fin n × Fin n) ℝ := connectivity I
    let m := triangleGlobalNode T (conformingTriangleP1 T).node
    y ⬝ᵥ (((∑ t, connectivity (m t) * A t * (connectivity (m t))ᵀ).submatrix I I) *ᵥ x) =
      ∑ t, ((P *ᵥ y) ∘ m t) ⬝ᵥ (A t *ᵥ ((P *ᵥ x) ∘ m t)) := by
  intro T I P m
  have hsub (B : Matrix N[n,hh] N[n,hh] ℝ) : (Pᵀ * B * P) = B.submatrix I I := by
    ext i j
    simp [P, Matrix.mul_apply, Matrix.transpose_apply, mul_ite, ite_mul]
  rw [← hsub, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_transpose_mulVec, dotProduct_comm]
  rw [Matrix.sum_mulVec, dotProduct_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← mulVec_mulVec, ← mulVec_mulVec, ← dotProduct_transpose_mulVec,
    transpose_connectivity_mulVec, transpose_connectivity_mulVec]
  exact dotProduct_comm _ _

/-- The consistent P₁ mass controls the lumped coefficient norm uniformly
with the local factor (1/4). -/
theorem squareP1Mass_lower {n : ℕ} {h : ℝ} (hh : 0 < h) (x : Fin n × Fin n → ℝ) :
    h ^ 2 * (x ⬝ᵥ x) ≤ 4 * ‖poissonVolumeValue (squareP1NodalMap hh x)‖ ^ 2 := by
  let T := T[n,hh]
  let I := squareP1InteriorEmbedding (n := n) hh
  let P : Matrix N[n,hh] (Fin n × Fin n) ℝ := connectivity I
  let v (t : T.elems) := (P *ᵥ x) ∘ triangleGlobalNode T (conformingTriangleP1 T).node t
  let L (t : T.elems) := triangleP1LumpedMass (t.val 0) (t.val 1) (t.val 2) (T.li t)
  let M (t : T.elems) := triangleP1Mass (t.val 0) (t.val 1) (t.val 2) (T.li t)
  have hL : x ⬝ᵥ (squareP1LumpedMass hh *ᵥ x) = ∑ t, (v t) ⬝ᵥ (L t *ᵥ v t) :=
    squareP1Scatter_bilinear hh L x x
  have hM : x ⬝ᵥ (squareP1Mass hh *ᵥ x) = ∑ t, (v t) ⬝ᵥ (M t *ᵥ v t) := by
    rw [squareP1Mass, poissonFreeNodalMass_eq_submatrix, poissonP1Mass_assembly]
    exact squareP1Scatter_bilinear hh M x x
  have hcmp (t : T.elems) : v t ⬝ᵥ (L t *ᵥ v t) ≤ 4 * (v t ⬝ᵥ (M t *ᵥ v t)) := by
    have h := (triangleP1Mass_scaling (t.val 0) (t.val 1) (t.val 2) (T.li t) (v t)).1
    simp only [L, triangleP1LumpedMass_eq, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]
    dsimp only [M]
    linarith only [h]
  have h := Finset.sum_le_sum (s := Finset.univ) (fun t _ => hcmp t)
  rw [← Finset.mul_sum, ← hL, ← hM, squareP1LumpedMass_eq, smul_mulVec, one_mulVec,
    dotProduct_smul, smul_eq_mul, squareP1Mass_bilinear, real_inner_self_eq_norm_sq] at h
  exact h


end
end ElmanSilvesterWathen.Chapter07
