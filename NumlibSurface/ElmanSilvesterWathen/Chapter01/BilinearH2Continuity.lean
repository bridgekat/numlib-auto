/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Sobolev.Boundary.Polygon.SharedTriangleTrace
import NumlibSurface.ElmanSilvesterWathen.Chapter01.BilinearWeakInterpolation

/-!
# Elman, Silvester and Wathen, Chapter 1: Continuous physical $H^2$ representatives on fitted bilinear meshes

Weak polygon traces identify the continuous representatives along each shared side whose relative
interior lies in the domain. Chains of such sides identify the values at vertices. The resulting
representative supplies the common nodal data in the isoparametric case of Remark 1.20. This
material accompanies Chapter 1 of [elman2014finite].
-/

namespace ElmanSilvesterWathen.Chapter01

open EuclideanSpace MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped ENNReal InnerProductSpace

noncomputable section

local notation "V" => FlowSpace 2
local notation "H₁[" D "]" => SobolevEuclidean 2 1 2 D
local notation "H₂[" D "]" => SobolevEuclidean 2 2 2 D
local notation "K[" v "]" => quadrilateralOpenCell v
local notation "μ[" D "]" => volume.restrict (D : Set V)
local notation "Basis2" => OrthonormalBasis.toBasis (basisFun (Fin 2) ℝ)

/-- Three consecutive vertices give a nondegenerate triangle along an actual quadrilateral side. -/
theorem quadrilateralSideTriangle_linearIndependent {v : Fin 4 → V}
    (hv : IsCyclicStrictConvexQuadrilateral v) (a : Fin 4) :
    LinearIndependent ℝ ![v (a + 1) - v a, v (a + 2) - v a] := by
  have hne : a + 2 ≠ a ∧ a + 2 ≠ a + 1 := by fin_cases a <;> decide
  have hdet : (triangleJacobian (v a) (v (a + 1)) (v (a + 2))).det ≠ 0 := by
    rcases hv with h | h
    · exact (h a (a + 2) hne.1 hne.2).ne'
    · exact (h a (a + 2) hne.1 hne.2).ne
  apply (linearIndependent_pair_iff_inner_perp_ne_zero _ _).2
  have he : ⟪perp (v (a + 1) - v a), v (a + 2) - v a⟫_ℝ =
      -(triangleJacobian (v a) (v (a + 1)) (v (a + 2))).det := by
    rw [inner_perp_eq, triangleJacobian_det]
    simp only [PiLp.sub_apply]
    ring
  exact he ▸ neg_ne_zero.mpr hdet

private theorem linearIndependent_swap_base {P Q R : V}
    (h : LinearIndependent ℝ ![Q - P, R - P]) :
    LinearIndependent ℝ ![P - Q, R - Q] := by
  have hs := (linearIndependent_pair_iff_inner_perp_ne_zero _ _).1 h
  apply (linearIndependent_pair_iff_inner_perp_ne_zero _ _).2
  have he : ⟪perp (P - Q), R - Q⟫_ℝ = -⟪perp (Q - P), R - P⟫_ℝ := by
    simp only [inner_perp_eq, PiLp.sub_apply]
    ring
  rw [he]
  exact neg_ne_zero.mpr hs

private theorem closedTriangle_subset_convex {P Q R : V} {s : Set V}
    (hc : Convex ℝ s) (hP : P ∈ s) (hQ : Q ∈ s) (hR : R ∈ s) :
    closedTriangle P Q R ⊆ s := by
  intro x hx
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := mem_closedTriangle.1 hx
  let w : Fin 3 → ℝ := ![1 - a - b, a, b]
  let v : Fin 3 → V := ![P, Q, R]
  have hw (i : Fin 3) : 0 ≤ w i := by
    fin_cases i
    · change 0 ≤ 1 - a - b
      linarith
    · exact ha
    · exact hb
  have hw₁ : ∑ i, w i = 1 := by
    rw [Fin.sum_univ_three]
    change (1 - a - b) + a + b = 1
    ring
  have hv (i : Fin 3) : v i ∈ s := by fin_cases i <;> assumption
  have hmem := hc.sum_mem (fun i _ => hw i) hw₁ (fun i _ => hv i)
  rw [Fin.sum_univ_three] at hmem
  change (1 - a - b) • P + a • Q + b • R ∈ s at hmem
  rw [show P + a • (Q - P) + b • (R - P) = (1 - a - b) • P + a • Q + b • R by module]
  exact hmem

/-- A triangle with vertices of the physical quadrilateral lies in its closed cell. -/
theorem closedTriangle_subset_quadrilateralCell {v : Fin 4 → V}
    (hv : IsCyclicStrictConvexQuadrilateral v) (a b c : Fin 4) :
    closedTriangle (v a) (v b) (v c) ⊆ quadrilateralCell v := by
  rw [quadrilateralCell_eq_convexHull hv]
  apply closedTriangle_subset_convex (convex_convexHull ℝ _)
  · exact subset_convexHull ℝ _ (mem_range_self a)
  · exact subset_convexHull ℝ _ (mem_range_self b)
  · exact subset_convexHull ℝ _ (mem_range_self c)

/-- The nondegenerate triangle interior lies in the physical open quadrilateral. -/
theorem openTriangle_subset_quadrilateralOpenCell {v : Fin 4 → V}
    (hv : IsCyclicStrictConvexQuadrilateral v) {a b c : Fin 4}
    (hl : LinearIndependent ℝ ![v b - v a, v c - v a]) :
    openTriangle (v a) (v b) (v c) ⊆ K[v] :=
  interior_maximal ((openTriangle_subset_closedTriangle _ _ _).trans
    (closedTriangle_subset_quadrilateralCell hv a b c)) (isOpen_openTriangle _ _ _ hl)

namespace PoissonConvexQuadrilateralMesh

variable {Ω : Opens V} {I : Type*} (M : PoissonConvexQuadrilateralMesh Ω I)

/-- Whole sides shared by distinct cells may have either relative orientation. -/
def IsSharedSide (i j : I) (a b : Fin 4) : Prop :=
  i ≠ j ∧
    ((M.vertex i a = M.vertex j b ∧ M.vertex i (a + 1) = M.vertex j (b + 1)) ∨
     (M.vertex i a = M.vertex j (b + 1) ∧ M.vertex i (a + 1) = M.vertex j b))

/-- The closed physical side is independent of which incident cell parametrizes it. -/
theorem IsSharedSide.segment_eq {i j : I} {a b : Fin 4} (h : M.IsSharedSide i j a b) :
    segment ℝ (M.vertex i a) (M.vertex i (a + 1)) =
      segment ℝ (M.vertex j b) (M.vertex j (b + 1)) := by
  rcases h.2 with ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩
  · rw [h₀, h₁]
  · rw [h₀, h₁, segment_symm]

/-- The relative interior of each shared side lies in the physical domain. -/
def SharedOpenSidesInDomain : Prop :=
  ∀ ⦃i j : I⦄ ⦃a b : Fin 4⦄, M.IsSharedSide i j a b →
    openSegment ℝ (M.vertex i a) (M.vertex i (a + 1)) ⊆ Ω

/-- Two distinct cells are adjacent at a vertex if they share a whole side
with that vertex as an endpoint. -/
def VertexSideAdjacent (x : V) (i j : I) : Prop :=
  ∃ a b : Fin 4, M.IsSharedSide i j a b ∧ (x = M.vertex i a ∨ x = M.vertex i (a + 1))

/-- Any two cells incident at a common vertex are joined by a chain of whole
shared sides incident at that vertex. -/
def ConnectedVertexStars : Prop :=
  ∀ (x : V) (i j : I), (∃ a, x = M.vertex i a) → (∃ b, x = M.vertex j b) →
    Relation.ReflTransGen (M.VertexSideAdjacent x) i j

private theorem sharedSide_neighborTriangle {i j : I} {a b : Fin 4}
    (he : M.IsSharedSide i j a b) :
    let P := M.vertex i a
    let Q := M.vertex i (a + 1)
    let S := M.vertex j (b + 2)
    LinearIndependent ℝ ![Q - P, S - P] ∧
      closedTriangle P Q S ⊆ quadrilateralCell (M.vertex j) := by
  change LinearIndependent ℝ ![M.vertex i (a + 1) - M.vertex i a,
    M.vertex j (b + 2) - M.vertex i a] ∧
      closedTriangle (M.vertex i a) (M.vertex i (a + 1)) (M.vertex j (b + 2)) ⊆ _
  rcases he.2 with ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩
  · rw [h₀, h₁]
    exact ⟨quadrilateralSideTriangle_linearIndependent (M.strictConvex j) b,
      closedTriangle_subset_quadrilateralCell (M.strictConvex j) b (b + 1) (b + 2)⟩
  · rw [h₀, h₁]
    exact ⟨linearIndependent_swap_base
      (quadrilateralSideTriangle_linearIndependent (M.strictConvex j) b),
      closedTriangle_subset_quadrilateralCell (M.strictConvex j) (b + 1) b (b + 2)⟩

/-- If the domain equals the interior of its closure, the open part of each
shared whole side lies in the domain. -/
theorem sharedOpenSidesInDomain_of_interior_closure
    (hΩ : interior (closure (Ω : Set V)) = (Ω : Set V)) :
    M.SharedOpenSidesInDomain := by
  intro i j a b he
  let P := M.vertex i a
  let Q := M.vertex i (a + 1)
  let R := M.vertex i (a + 2)
  let S := M.vertex j (b + 2)
  have hR : LinearIndependent ℝ ![Q - P, R - P] :=
    quadrilateralSideTriangle_linearIndependent (M.strictConvex i) a
  obtain ⟨hS, hcl₂⟩ := M.sharedSide_neighborTriangle he
  have hcl₁ := closedTriangle_subset_quadrilateralCell (M.strictConvex i) a (a + 1) (a + 2)
  have hK₁ : openTriangle P Q R ⊆ K[M.vertex i] :=
    openTriangle_subset_quadrilateralOpenCell (M.strictConvex i) hR
  have hK₂ : openTriangle P Q S ⊆ K[M.vertex j] :=
    interior_maximal ((openTriangle_subset_closedTriangle _ _ _).trans hcl₂)
      (isOpen_openTriangle _ _ _ hS)
  have hU : closedTriangle P Q R ∪ closedTriangle P Q S ⊆ closure (Ω : Set V) := by
    have hcell (k : I) : quadrilateralCell (M.vertex k) ⊆ closure (Ω : Set V) := by
      rw [← closure_quadrilateralOpenCell (M.strictConvex k)]
      exact closure_mono (M.cell_le k)
    exact union_subset (hcl₁.trans (hcell i)) (hcl₂.trans (hcell j))
  rw [← hΩ]
  exact (openSegment_subset_interior_union_closedTriangles hR hS
    ((M.cell_disjoint he.1).mono hK₁ hK₂)).trans (interior_mono hU)

/-- Continuous cell representatives of one weak physical function agree
pointwise along a whole interior side, including both vertices. -/
theorem eqOn_sharedSide_of_cellRepresentatives
    (hinside : M.SharedOpenSidesInDomain) (u : H₁[Ω]) (f : I → V → ℝ)
    (hf : ∀ i, fn u =ᵐ[μ[K[M.vertex i]]] f i)
    (hc : ∀ i, ContinuousOn (f i) (quadrilateralCell (M.vertex i)))
    {i j : I} {a b : Fin 4} (he : M.IsSharedSide i j a b) :
    EqOn (f i) (f j) (segment ℝ (M.vertex i a) (M.vertex i (a + 1))) := by
  let P := M.vertex i a
  let Q := M.vertex i (a + 1)
  let R := M.vertex i (a + 2)
  let S := M.vertex j (b + 2)
  have hR : LinearIndependent ℝ ![Q - P, R - P] :=
    quadrilateralSideTriangle_linearIndependent (M.strictConvex i) a
  obtain ⟨hS, hcl₂⟩ := M.sharedSide_neighborTriangle he
  have hK₁ : openTriangle P Q R ⊆ K[M.vertex i] :=
    openTriangle_subset_quadrilateralOpenCell (M.strictConvex i) hR
  have hK₂ : openTriangle P Q S ⊆ K[M.vertex j] :=
    interior_maximal ((openTriangle_subset_closedTriangle _ _ _).trans hcl₂)
      (isOpen_openTriangle _ _ _ hS)
  have hcl₁ := closedTriangle_subset_quadrilateralCell (M.strictConvex i) a (a + 1) (a + 2)
  exact eqOn_segment_of_memSobolev_of_two_triangles hR hS
    (hK₁.trans (M.cell_le i)) (hK₂.trans (M.cell_le j))
    ((M.cell_disjoint he.1).mono hK₁ hK₂) (hinside he) u
    (ae_restrict_of_ae_restrict_of_subset hK₁ (hf i))
    (ae_restrict_of_ae_restrict_of_subset hK₂ (hf j)) ((hc i).mono hcl₁) ((hc j).mono hcl₂)

/-- The side agreements propagate along each connected vertex star, so all
closed-cell intersections have equal values. -/
theorem eqOn_inter_of_cellRepresentatives
    (hinside : M.SharedOpenSidesInDomain) (hstars : M.ConnectedVertexStars)
    (u : H₁[Ω]) (f : I → V → ℝ) (hf : ∀ i, fn u =ᵐ[μ[K[M.vertex i]]] f i)
    (hc : ∀ i, ContinuousOn (f i) (quadrilateralCell (M.vertex i))) (i j : I) :
    EqOn (f i) (f j) (quadrilateralCell (M.vertex i) ∩ quadrilateralCell (M.vertex j)) := by
  intro x hx
  by_cases hij : i = j
  · rw [hij]
  have hside {i j a b} (h : M.IsSharedSide i j a b) :=
    M.eqOn_sharedSide_of_cellRepresentatives hinside u f hf hc h
  rcases M.shared_faces hij x hx with ⟨a, b, hi, hj⟩ | ⟨a, b, hs, he⟩
  · have hchain {k l : I} (path : Relation.ReflTransGen (M.VertexSideAdjacent x) k l) :
        f k x = f l x := by
      induction path with
      | refl => rfl
      | tail _ hstep ih =>
          obtain ⟨a, b, he, hxe | hxe⟩ := hstep
          · exact ih.trans (hside he (hxe ▸ left_mem_segment ℝ _ _))
          · exact ih.trans (hside he (hxe ▸ right_mem_segment ℝ _ _))
    exact hchain (hstars x i j ⟨a, hi⟩ ⟨b, hj⟩)
  · exact hside ⟨hij, he⟩ hs

/-- Every physical $H^2$ function on the mesh has a continuous representative
on the closure if all shared open sides are in the domain and the vertex
stars are connected. -/
theorem h2_exists_continuous_representative [Finite I]
    (hinside : M.SharedOpenSidesInDomain) (hstars : M.ConnectedVertexStars)
    (u : H₂[Ω]) :
    ∃ g : V → ℝ, fn u =ᵐ[μ[Ω]] g ∧ ContinuousOn g (closure (Ω : Set V)) := by
  classical
  let P := M.partition
  let w (i : I) : H₂[K[M.vertex i]] := restrictL ℝ Basis2 2 2 volume (M.cell_le i) u
  choose f hfc hfw _ using fun i =>
    exists_quadrilateralCell_h2_representative_uniformly (M.strictConvex i) (w i)
  have hf (i : I) : fn u =ᵐ[μ[K[M.vertex i]]] f i :=
    (fn_restrictL (M.cell_le i) u).symm.trans (hfw i)
  have hcompat : P.Compatible f := by
    intro i j
    change EqOn (f i) (f j) (closure (K[M.vertex i] : Set V) ∩
      closure (K[M.vertex j] : Set V))
    rw [closure_quadrilateralOpenCell (M.strictConvex i),
      closure_quadrilateralOpenCell (M.strictConvex j)]
    exact M.eqOn_inter_of_cellRepresentatives hinside hstars (poissonH2ToH1 u) f hf hfc i j
  refine ⟨P.glue f, ?_, P.continuousOn_glue hcompat fun i => ?_⟩
  · rw [← Measure.restrict_congr_set P.iUnion_cell_ae_eq]
    apply (ae_restrict_iUnion_iff _ _).2
    intro i
    refine (hf i).trans ((ae_restrict_mem (P.cell i).isOpen.measurableSet).mono ?_)
    intro x hx
    exact (P.glue_eqOn hcompat i (subset_closure hx)).symm
  · change ContinuousOn (f i) (closure (K[M.vertex i] : Set V))
    rw [closure_quadrilateralOpenCell (M.strictConvex i)]
    exact hfc i

end PoissonConvexQuadrilateralMesh

/-- **Remark 1.20** of [elman2014finite] for mixed Poisson data on a fitted
bilinear mesh. Shared interior sides and connected vertex stars give the
continuous representative from cellwise $H^2$ data. The weak physical
Hessian controls the energy error under uniform bilinear chart bounds. -/
theorem remark_1_20_bilinear_mixed_of_connectedVertexStars {α β γ A B : ℝ}
    (hα : 0 < α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Opens V} {I : Type*} [Finite I]
      (M : PoissonConvexQuadrilateralMesh Ω I) {h : ℝ}, M.BilinearBounds h α β γ A B →
      ∀ (D : M.EssentialBoundarySides) {Bd : BoundaryData Ω} (tr : Bd.TraceFamily),
        D.vertices ⊆ (Bd.σ.restrict D.carrier).support →
        M.SharedOpenSidesInDomain → M.ConnectedVertexStars →
        ∀ (u : H₂[Ω]) (g : V → ℝ), ContinuousOn g D.carrier →
        ∀ {gD : Lp ℝ 2 (Bd.σ.restrict D.carrier)} {gN : Lp ℝ 2 (Bd.σ.restrict D.carrierᶜ)}
          {f : poissonL2 Ω} {uh : H₁[Ω]},
          (gD : V → ℝ) =ᵐ[Bd.σ.restrict D.carrier] g →
          isWeakPoissonSolution Ω (poissonBoundaryTrace tr D.carrier)
            (poissonBoundaryTrace tr D.carrierᶜ) gD gN f (poissonH2ToH1 u) →
          isPoissonGalerkinSolution (M.q1EssentialTestSpace D) (M.q1EssentialLift D g)
            (poissonLoad (poissonBoundaryTrace tr D.carrierᶜ) f gN) uh →
          gradNorm (poissonH2ToH1 u - uh) ≤ C * h * Real.sqrt (poissonHessianSq u) := by
  obtain ⟨C, hC, hrate⟩ :=
    poissonBilinearQ1Interpolation_gradNorm_le_of_cellDensity hα hβ hγ hA hB
  refine ⟨C, hC, fun {Ω I} _ M h hM D {Bd} tr hσ hside hstars u g hg
    {gD gN f uh} hgD hu huh => ?_⟩
  obtain ⟨v, hv, hcv⟩ := M.h2_exists_continuous_representative hside hstars u
  have htrace : poissonBoundaryTrace tr D.carrier (poissonH2ToH1 u) = gD :=
    (mem_poissonEssentialTraceSpaces Ω).mp hu.1
  have hnodes := M.agreeOn_essentialVertices_of_trace tr D hσ (poissonH2ToH1 u)
    hv hcv hg (htrace.symm ▸ hgD)
  have htrial := M.q1SobolevInterpolate_mem_trial D hnodes
  have hbest := (theorem_1_3 (M.q1EssentialTestSpace_le_traceKer tr D) hu huh).2
    ⟨M.q1SobolevInterpolate v, htrial, rfl⟩
  exact hbest.trans (hrate M hM u v hv hcv)

end
end ElmanSilvesterWathen.Chapter01
