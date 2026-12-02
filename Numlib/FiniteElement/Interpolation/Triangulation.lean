/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Approximation.Interpolation.Nodal
import Numlib.Geometry.Euclidean.Triangulation

/-!
# Nodal interpolation on a triangulation of a plane domain

Let $\mathcal{T}_h = \{K\}$ be a triangulation of an open set $\Omega \subseteq \mathbb{R}^2$, and
let $F_K(\hat{x}) = T_K \hat{x} + b_K$ carry the reference triangle onto the element $K$. For a
reference element with nodes $\hat{x}_i$ and shape functions $\hat{\varphi}_i$, this module defines
the local interpolant $\Pi_K v = \sum_i v(F_K \hat{x}_i)\, \hat{\varphi}_i \circ F_K^{-1}$ and the
global interpolant $\Pi_h v$ with $\Pi_h v|_K = \Pi_K v$, following [han2009theoretical],
§10.2–10.3. It proves that the linear element is conforming, and that on a polygonal domain the
global interpolant of a function that vanishes on $\partial\Omega$ vanishes on $\partial\Omega$.

## Main definitions

* `EuclideanSpace.IsEdgeUnisolvent`: a reference element is edge unisolvent if an interpolant that
  vanishes at the nodes on a reference edge vanishes on that whole edge.
* `Triangulation.localInterp` and `Triangulation.globalInterp`: the local interpolant $\Pi_K$ and
  the global interpolant $\Pi_h$.
* `Triangulation.IsConformingElement`: the local interpolants of every function are compatible.

## Main results

* `Triangulation.localInterp_eq_nodalInterp_comp`: $\Pi_K v = \hat{\Pi}(v \circ F_K) \circ
  F_K^{-1}$.
* `Triangulation.continuousOn_globalInterp`: for a conforming element with continuous shape
  functions, $\Pi_h v$ is continuous on $\overline{\Omega}$.
* `Triangulation.globalInterp_eqOn_frontier`: if $\partial\Omega$ is a union of edges and the
  element is conforming and edge unisolvent, then $\Pi_h v = 0$ on $\partial\Omega$ whenever $v = 0$
  on $\partial\Omega$.
* `Triangulation.isConformingElement_linear`: the linear element is conforming.

## Implementation notes

* The geometry of a triangulation is in `Numlib.Geometry.Euclidean.Triangulation`.
* `Triangulation.globalInterp_eqOn_frontier` assumes `Triangulation.FrontierSubsetEdges`, which does
  not follow from the definition of a triangulation.
-/

open EuclideanSpace Function Set Topology MeasureTheory TopologicalSpace

noncomputable section

local notation "𝔼₂" => EuclideanSpace ℝ (Fin 2)

namespace EuclideanSpace

/-- **Edge unisolvence** of a reference element. Let $\hat{x}_i$ be nodes and $\hat{\varphi}_i$ be
shape functions on the reference triangle, and let $\hat{\Pi} v = \sum_i v(\hat{x}_i)\,
\hat{\varphi}_i$ be the interpolant. The element is **edge unisolvent** if, for each edge
$[\hat{a}_j, \hat{a}_k]$ between two distinct vertices of the reference triangle and each
function $v$ that vanishes at the nodes on that edge, $\hat{\Pi} v$ vanishes on the whole edge.

This property makes the interpolant of a function that vanishes on the boundary of a polygon
vanish on that boundary (`Triangulation.globalInterp_eqOn_frontier`). The Lagrange elements are
edge unisolvent, by unisolvence in one variable along the edge ([han2009theoretical], Example
10.2.3). The interpolant is `Approximation.nodalInterp`. -/
def IsEdgeUnisolvent {I : ℕ} (xhat : Fin I → 𝔼₂) (φhat : Fin I → 𝔼₂ → ℝ) : Prop :=
  ∀ a b : Fin 3, a ≠ b → ∀ v : 𝔼₂ → ℝ,
    (∀ i, xhat i ∈ segment ℝ (referenceTriangleVertex a) (referenceTriangleVertex b) →
      v (xhat i) = 0) →
    ∀ y ∈ segment ℝ (referenceTriangleVertex a) (referenceTriangleVertex b),
      Approximation.nodalInterp xhat φhat v y = 0

end EuclideanSpace

namespace Triangulation

variable {Ω : Opens 𝔼₂} (𝒯 : Triangulation Ω)

/-! ### The global nodal interpolant -/

section Interpolant

variable {I : ℕ} (xhat : Fin I → 𝔼₂) (φhat : Fin I → 𝔼₂ → ℝ)

/-- The **local interpolation operator** $\Pi_K$ of an element $K$ ([han2009theoretical], (10.3.2)).
Let $\hat{x}_i$ be nodes and $\hat{\varphi}_i$ be shape functions on the reference triangle, and
let $F_K(\hat{x}) = T_K \hat{x} + b_K$ carry the reference triangle onto $K$, with $T_K$ the
linear part and $b_K$ the first vertex. Then $\Pi_K v$ is the nodal interpolant of $v$ at the
nodes $x_i^K = F_K(\hat{x}_i)$ with the shape functions
$\varphi_i^K = \hat{\varphi}_i \circ F_K^{-1}$:
$$\Pi_K v = \sum_i v(x_i^K)\, \varphi_i^K.$$
-/
def localInterp (T : 𝒯.elems) (v : 𝔼₂ → ℝ) : 𝔼₂ → ℝ :=
  Approximation.nodalInterp ((fun x ↦ 𝒯.linearPart T x + T.1 0) ∘ xhat)
    (fun i ↦ φhat i ∘ fun y ↦ (𝒯.linearPart T).symm (y - T.1 0)) v

/-- The local interpolant at a point $x$:
$$\Pi_K v(x) = \sum_i \hat{\varphi}_i(F_K^{-1} x)\, v(F_K \hat{x}_i).$$
-/
theorem localInterp_apply (T : 𝒯.elems) (v : 𝔼₂ → ℝ) (x : 𝔼₂) :
    𝒯.localInterp xhat φhat T v x
      = ∑ i, φhat i ((𝒯.linearPart T).symm (x - T.1 0)) * v (𝒯.linearPart T (xhat i) + T.1 0) := by
  simp [localInterp, Approximation.nodalInterp_apply]

/-- If the shape functions $\hat{\varphi}_i$ are nodal for the nodes $\hat{x}_i$, then on every
element the shape functions $\varphi_i^K = \hat{\varphi}_i \circ F_K^{-1}$ are nodal for the
nodes $x_i^K = F_K(\hat{x}_i)$, that is, $\varphi_i^K(x_j^K) = \delta_{ij}$
([han2009theoretical], §10.2.2). -/
theorem isNodalBasis_local (h : Approximation.IsNodalBasis xhat φhat) (T : 𝒯.elems) :
    Approximation.IsNodalBasis ((fun x ↦ 𝒯.linearPart T x + T.1 0) ∘ xhat)
      (fun i ↦ φhat i ∘ fun y ↦ (𝒯.linearPart T).symm (y - T.1 0)) :=
  h.comp fun x ↦ by simp

/-- If the shape functions $\hat{\varphi}_i$ are nodal for the nodes $\hat{x}_i$, then the local
interpolant reproduces the values at the nodes of the element: $\Pi_K v(x_i^K) = v(x_i^K)$ for
every $i$. -/
theorem localInterp_apply_node (h : Approximation.IsNodalBasis xhat φhat) (T : 𝒯.elems)
    (v : 𝔼₂ → ℝ) (i : Fin I) :
    𝒯.localInterp xhat φhat T v (𝒯.linearPart T (xhat i) + T.1 0)
      = v (𝒯.linearPart T (xhat i) + T.1 0) :=
  (𝒯.isNodalBasis_local xhat φhat h T).nodalInterp_apply_node v i

/-- If every shape function $\hat{\varphi}_i$ is of class $C^n$ on $\mathbb{R}^2$, where $n$ is a
natural number, $\infty$ or $\omega$, then for every function $v$ the local interpolant
$\Pi_K v$ is of class $C^n$ on $\mathbb{R}^2$. -/
theorem contDiff_localInterp {n : WithTop ℕ∞} (hφ : ∀ i, ContDiff ℝ n (φhat i)) (T : 𝒯.elems)
    (v : 𝔼₂ → ℝ) : ContDiff ℝ n (𝒯.localInterp xhat φhat T v) := by
  unfold localInterp Approximation.nodalInterp
  refine ContDiff.sum fun i _ ↦ ?_
  exact ((hφ i).comp ((𝒯.linearPart T).symm.contDiff.comp (contDiff_id.sub contDiff_const)))
    |>.smul contDiff_const

/-- Suppose that every shape function $\hat{\varphi}_i$ is affine along lines: $\hat{\varphi}_i(P +
s (Q - P)) = \hat{\varphi}_i(P) + s (\hat{\varphi}_i(Q) - \hat{\varphi}_i(P))$ for all
$P, Q \in \mathbb{R}^2$ and $s \in \mathbb{R}$. Then for every element $K$ and every function
$v$, the local interpolant $\Pi_K v$ is affine along lines in the same sense. -/
theorem localInterp_lineMap
    (hφ : ∀ i (P Q : 𝔼₂) (s : ℝ), φhat i (P + s • (Q - P)) = φhat i P + s * (φhat i Q - φhat i P))
    (T : 𝒯.elems) (v : 𝔼₂ → ℝ) (P Q : 𝔼₂) (s : ℝ) :
    𝒯.localInterp xhat φhat T v (P + s • (Q - P))
      = 𝒯.localInterp xhat φhat T v P
        + s * (𝒯.localInterp xhat φhat T v Q - 𝒯.localInterp xhat φhat T v P) := by
  have hF : (𝒯.linearPart T).symm (P + s • (Q - P) - T.1 0)
      = (𝒯.linearPart T).symm (P - T.1 0)
        + s • ((𝒯.linearPart T).symm (Q - T.1 0) - (𝒯.linearPart T).symm (P - T.1 0)) := by
    simp only [map_add, map_sub, map_smul]
    module
  simp only [localInterp_apply, hF, hφ, add_mul, sub_mul, mul_assoc, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, ← Finset.mul_sum]

/-- A **conforming element**: the reference element with nodes $\hat{x}_i$ and shape functions
$\hat{\varphi}_i$ is conforming on the triangulation if, for every function $v$, the local
interpolants $\Pi_K v$ form a compatible family, that is, they agree at every point common to
two closed elements.

Then the local interpolants glue to a function that is continuous on $\overline{\Omega}$. This
is the condition (10.2.6) of [han2009theoretical], §10.2.3. -/
def IsConformingElement : Prop :=
  ∀ v : 𝔼₂ → ℝ, 𝒯.Compatible fun T ↦ 𝒯.localInterp xhat φhat T v

/-- The **global interpolant** $\Pi_h v$ ([han2009theoretical], §10.3.4): the function glued from
the local interpolants $\Pi_K v$, so that $\Pi_h v|_K = \Pi_K v$ for a conforming element. -/
def globalInterp (v : 𝔼₂ → ℝ) : 𝔼₂ → ℝ :=
  𝒯.glue fun T ↦ 𝒯.localInterp xhat φhat T v

/-- For a conforming element, the global interpolant equals the local one on each closed element:
$\Pi_h v(x) = \Pi_K v(x)$ for $x \in \overline{K}$. -/
theorem globalInterp_eq_of_mem_closedK (h : 𝒯.IsConformingElement xhat φhat) (T : 𝒯.elems)
    (v : 𝔼₂ → ℝ) {x : 𝔼₂} (hx : x ∈ 𝒯.closedK T) :
    𝒯.globalInterp xhat φhat v x = 𝒯.localInterp xhat φhat T v x :=
  𝒯.glue_eq_of_mem_closedK (h v) T hx

/-- For a conforming element, the global interpolant equals the local one on each open element:
$\Pi_h v(x) = \Pi_K v(x)$ for $x \in K$. -/
theorem globalInterp_eq_of_mem_K (h : 𝒯.IsConformingElement xhat φhat) (T : 𝒯.elems)
    (v : 𝔼₂ → ℝ) {x : 𝔼₂} (hx : x ∈ 𝒯.K T) :
    𝒯.globalInterp xhat φhat v x = 𝒯.localInterp xhat φhat T v x :=
  𝒯.glue_eq_of_mem_K (h v) T hx

/-- **The global interpolant of a conforming element with continuous shape functions is continuous
on the closure of the domain.** If the element is conforming and every $\hat{\varphi}_i$ is
continuous, then $\Pi_h v$ is continuous on $\overline{\Omega}$ for every function $v$. -/
theorem continuousOn_globalInterp (h : 𝒯.IsConformingElement xhat φhat)
    (hφ : ∀ i, Continuous (φhat i)) (v : 𝔼₂ → ℝ) :
    ContinuousOn (𝒯.globalInterp xhat φhat v) (closure (Ω : Set 𝔼₂)) :=
  𝒯.continuousOn_glue (h v) fun T ↦ by
    unfold localInterp Approximation.nodalInterp
    refine (continuous_finsetSum _ fun i _ ↦ ?_).continuousOn
    exact ((hφ i).comp ((𝒯.linearPart T).symm.continuous.comp
      (continuous_id.sub continuous_const))).smul continuous_const

end Interpolant

/-! ### The interpolant on the edges and on the boundary -/

section Edges

variable {I : ℕ} (xhat : Fin I → 𝔼₂) (φhat : Fin I → 𝔼₂ → ℝ)

/-- If every node $\hat{x}_i$ lies in the closed reference triangle, then every transported node
$F_K(\hat{x}_i)$ lies in the closed element $\overline{K}$. -/
theorem node_mem_closedK (hx : ∀ i, xhat i ∈ closure (referenceTriangle : Set 𝔼₂)) (T : 𝒯.elems)
    (i : Fin I) : 𝒯.linearPart T (xhat i) + T.1 0 ∈ 𝒯.closedK T := by
  rw [← 𝒯.image_closedReferenceTriangle, ← closure_referenceTriangle_eq]
  exact ⟨xhat i, hx i, rfl⟩

/-- **The local interpolant is the reference interpolant read through $F_K$:** for every function
$v$ and every $x \in \mathbb{R}^2$,
$$\Pi_K v(x) = \hat{\Pi}(v \circ F_K)(F_K^{-1} x),$$
where $\hat{\Pi}$ is the interpolant on the reference triangle. This is the relation $\Pi_K v =
\hat{\Pi}(v \circ F_K) \circ F_K^{-1}$ of [han2009theoretical], Theorem 10.3.1. -/
theorem localInterp_eq_nodalInterp_comp (T : 𝒯.elems) (v : 𝔼₂ → ℝ) (x : 𝔼₂) :
    𝒯.localInterp xhat φhat T v x
      = Approximation.nodalInterp xhat φhat (fun y ↦ v (𝒯.linearPart T y + T.1 0))
        ((𝒯.linearPart T).symm (x - T.1 0)) := by
  simp [localInterp_apply, Approximation.nodalInterp_apply]

/-- The global interpolant depends only on the values at the nodes of the elements: if
$v(F_K \hat{x}_i) = w(F_K \hat{x}_i)$ for every element $K$ and every $i$, then
$\Pi_h v = \Pi_h w$. -/
theorem globalInterp_congr {v w : 𝔼₂ → ℝ}
    (h : ∀ (T : 𝒯.elems) (i : Fin I),
      v (𝒯.linearPart T (xhat i) + T.1 0) = w (𝒯.linearPart T (xhat i) + T.1 0)) :
    𝒯.globalInterp xhat φhat v = 𝒯.globalInterp xhat φhat w := by
  unfold globalInterp
  congr 1
  funext T x
  simp only [localInterp_apply, h]

/-- The global interpolant of the zero function is zero: $\Pi_h 0 = 0$. -/
theorem globalInterp_zero : 𝒯.globalInterp xhat φhat 0 = 0 := by
  funext x
  simp only [globalInterp, glue, localInterp_apply, Pi.zero_apply, mul_zero, Finset.sum_const_zero]
  split_ifs <;> rfl

/-- **Edge unisolvence along an element edge.** Suppose that the reference element is edge
unisolvent. Let $a_j$ and $a_k$ be two distinct vertices of an element $K$, and let $v$ vanish
on the segment $[a_j, a_k]$. Then $\Pi_K v$ vanishes on $[a_j, a_k]$.

The edge $[a_j, a_k]$ is the image under $F_K$ of the reference edge $[\hat{a}_j, \hat{a}_k]$,
with the same parameter (`Triangulation.affine_vertex_lineMap`). So the nodes on the edge are
the images of the reference nodes on the reference edge. -/
theorem localInterp_eq_zero_of_mem_segment (hunis : IsEdgeUnisolvent xhat φhat) (T : 𝒯.elems)
    {a b : Fin 3} (hab : a ≠ b) {v : 𝔼₂ → ℝ} (hv : ∀ x ∈ segment ℝ (T.1 a) (T.1 b), v x = 0)
    {x : 𝔼₂} (hx : x ∈ segment ℝ (T.1 a) (T.1 b)) : 𝒯.localInterp xhat φhat T v x = 0 := by
  rw [localInterp_eq_nodalInterp_comp]
  rw [segment_eq_image'] at hx
  obtain ⟨s, hs, rfl⟩ := hx
  have hF : (𝒯.linearPart T).symm (T.1 a + s • (T.1 b - T.1 a) - T.1 0)
      = referenceTriangleVertex a
        + s • (referenceTriangleVertex b - referenceTriangleVertex a) := by
    rw [← 𝒯.affine_vertex_lineMap T a b s, 𝒯.affine_symm]
  rw [hF]
  refine hunis a b hab _ (fun i hi ↦ ?_) _ ?_
  · rw [segment_eq_image'] at hi
    obtain ⟨t, ht, hti⟩ := hi
    rw [← hti, 𝒯.affine_vertex_lineMap]
    refine hv _ ?_
    rw [segment_eq_image']
    exact ⟨t, ht, rfl⟩
  · rw [segment_eq_image']
    exact ⟨s, hs, rfl⟩

/-- **A piecewise polynomial that vanishes at the boundary nodes vanishes on the boundary.** Suppose
that $\partial\Omega$ is a union of element edges (`Triangulation.FrontierSubsetEdges`), and
that the reference element is conforming and edge unisolvent. If $v = 0$ on $\partial\Omega$,
then $\Pi_h v = 0$ on $\partial\Omega$.

A boundary point lies on an edge contained in $\partial\Omega$. On that edge the global
interpolant is the local one, and the nodes on the edge are boundary points, where $v$ vanishes.
This is the boundary half of the inclusion $V_h \subseteq H_0^1(\Omega)$ ([han2009theoretical],
Example 10.4.2; [quarteroni2000numerical], (12.94)). -/
theorem globalInterp_eqOn_frontier (hedge : 𝒯.FrontierSubsetEdges)
    (hconf : 𝒯.IsConformingElement xhat φhat) (hunis : IsEdgeUnisolvent xhat φhat) {v : 𝔼₂ → ℝ}
    (hv : EqOn v 0 (frontier (Ω : Set 𝔼₂))) :
    EqOn (𝒯.globalInterp xhat φhat v) 0 (frontier (Ω : Set 𝔼₂)) := by
  intro x hx
  obtain ⟨T, a, b, hab, hxs, hseg⟩ := hedge x hx
  rw [𝒯.globalInterp_eq_of_mem_closedK xhat φhat hconf T v (𝒯.segment_subset_closedK T a b hxs),
    Pi.zero_apply]
  exact 𝒯.localInterp_eq_zero_of_mem_segment xhat φhat hunis T hab (fun y hy ↦ hv (hseg hy)) hxs

end Edges

/-! ### The linear element -/

section Linear

/-- The barycentric coordinates $\lambda_0 = 1 - x - y$, $\lambda_1 = x$, $\lambda_2 = y$ of the
reference triangle are nodal for its vertices $(0, 0)$, $(1, 0)$, $(0, 1)$:
$\lambda_i(\hat{a}_j) = \delta_{ij}$. -/
theorem _root_.EuclideanSpace.isNodalBasis_baryCoord :
    Approximation.IsNodalBasis referenceTriangleVertex baryCoord where
  eval_self i := by rw [baryCoord_apply_vertex, ite_eq_left rfl]
  eval_of_ne i j hij := by rw [baryCoord_apply_vertex, ite_eq_right hij]

/-- The barycentric coordinates of the reference triangle are affine along lines: $\lambda_i(P + s
(Q - P)) = \lambda_i(P) + s (\lambda_i(Q) - \lambda_i(P))$ for all $P, Q \in \mathbb{R}^2$ and
$s \in \mathbb{R}$. -/
theorem _root_.EuclideanSpace.baryCoord_lineMap (i : Fin 3) (P Q : 𝔼₂) (s : ℝ) :
    baryCoord i (P + s • (Q - P)) = baryCoord i P + s * (baryCoord i Q - baryCoord i P) := by
  fin_cases i
  · simp [baryCoord]; ring
  · simp [baryCoord]
  · simp [baryCoord]

/-- The local interpolant of the linear element reproduces the values at the vertices:
$\Pi_K v(a_j) = v(a_j)$ for every vertex $a_j$ of $K$. -/
theorem localInterp_linear_vertex (T : 𝒯.elems) (v : 𝔼₂ → ℝ) (a : Fin 3) :
    𝒯.localInterp referenceTriangleVertex baryCoord T v (T.1 a) = v (T.1 a) := by
  have := 𝒯.localInterp_apply_node referenceTriangleVertex baryCoord isNodalBasis_baryCoord T v a
  rwa [𝒯.affine_referenceTriangleVertex T a] at this

/-- **The linear element is conforming** ([han2009theoretical], Example 10.2.3): the reference
element with the vertices of the reference triangle as nodes and the barycentric coordinates as
shape functions is conforming on every triangulation. That is, its local interpolants agree at
every point common to two closed elements.

At a common vertex both interpolants take the value of $v$ there. Along a common edge both are
affine functions of one variable that agree at the two ends of the edge, so they are equal. -/
theorem isConformingElement_linear :
    𝒯.IsConformingElement referenceTriangleVertex baryCoord := by
  intro v T T' x hx hx'
  dsimp only
  by_cases hTT' : T = T'
  · subst hTT'; rfl
  rcases 𝒯.conforming' hTT' hx hx' with ⟨a, b, rfl, hab⟩ | ⟨a, b, a', b', -, ha, hb, hseg⟩
  · rw [𝒯.localInterp_linear_vertex, hab, 𝒯.localInterp_linear_vertex]
  · rw [segment_eq_image'] at hseg
    obtain ⟨s, -, rfl⟩ := hseg
    rw [𝒯.localInterp_lineMap _ _ baryCoord_lineMap, 𝒯.localInterp_lineMap _ _ baryCoord_lineMap,
      𝒯.localInterp_linear_vertex, 𝒯.localInterp_linear_vertex, ha, hb,
      𝒯.localInterp_linear_vertex, 𝒯.localInterp_linear_vertex]

end Linear

end Triangulation

end
