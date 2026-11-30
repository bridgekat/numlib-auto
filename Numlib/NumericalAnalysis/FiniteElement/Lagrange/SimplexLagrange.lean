/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.MvPolynomial.CommRing
import Numlib.Approximation.Polynomial.MvPolynomial
import Numlib.Approximation.Interpolation.NodalInterpolation
import Numlib.RingTheory.MvPolynomial.TotalDegree

/-!
# Linear and quadratic Lagrange shapes on a simplex

The reference simplex in dimension $d$ has vertices at the origin and the coordinate unit
vectors. Its linear shape polynomials are the barycentric coordinates. The quadratic
shape polynomials use the vertices and the edge midpoints as nodes.

## Main definitions

* `Approximation.SimplexLagrange.bary` gives the reference barycentric coordinate polynomials.
* `Approximation.SimplexLagrange.p2Shape` gives the quadratic vertex and edge polynomials.
* `Approximation.SimplexLagrange.p1Evaluation` and `Approximation.SimplexLagrange.p2Evaluation`
  identify the polynomial spaces with their nodal data.

## Main results

* `Approximation.SimplexLagrange.p1_face_unique` and
  `Approximation.SimplexLagrange.p2_face_unique` give uniqueness on reference faces.
* `Approximation.SimplexLagrange.p1_affineFace_unique` and
  `Approximation.SimplexLagrange.p2_affineFace_unique` give uniqueness after affine pullback.
-/

namespace Approximation.SimplexLagrange

open MvPolynomial

variable {d : ℕ}

/-- The barycentric coordinate polynomials of the reference $d$-simplex. -/
noncomputable def bary (i : Fin (d + 1)) : MvPolynomial (Fin d) ℝ :=
  Fin.cases (1 - ∑ j : Fin d, X j) X i

/-- Every barycentric coordinate polynomial is affine. -/
theorem totalDegree_bary (i : Fin (d + 1)) : (bary i).totalDegree ≤ 1 := by
  refine Fin.cases ?_ (fun j => ?_) i
  · change (1 - ∑ j : Fin d, X j : MvPolynomial (Fin d) ℝ).totalDegree ≤ 1
    exact (totalDegree_sub _ _).trans
      (max_le (by simp) (totalDegree_finsetSum_le fun j _ => by simp))
  · change (X j : MvPolynomial (Fin d) ℝ).totalDegree ≤ 1
    simp

/-- The Cartesian point of a barycentric weight vector consists of its last $d$ entries. -/
def point (w : Fin (d + 1) → ℝ) : Fin d → ℝ := fun j => w j.succ

/-- Weights summing to one are recovered by evaluation of the barycentric polynomials. -/
theorem eval_bary_point {w : Fin (d + 1) → ℝ} (hw : ∑ i, w i = 1) (i : Fin (d + 1)) :
    eval (point w) (bary i) = w i := by
  refine Fin.cases ?_ (fun j => ?_) i
  · change eval (point w) (1 - ∑ j : Fin d, X j) = w 0
    rw [Fin.sum_univ_succ] at hw
    simp [point]
    linarith
  · exact eval_X j

/-- The closed reference simplex is the set of points with nonnegative barycentric coordinates. -/
def referenceSimplex (d : ℕ) : Set (Fin d → ℝ) :=
  {x | ∀ i : Fin (d + 1), 0 ≤ eval x (bary i)}

/-- A node of the linear element is a vertex of the reference simplex. -/
def p1Node (i : Fin (d + 1)) : Fin d → ℝ := point fun j => if j = i then 1 else 0

/-- The edges are the unordered pairs of distinct vertices. -/
abbrev Edge (d : ℕ) :=
  ↥((Finset.univ : Finset (Fin (d + 1))).powersetCard 2)

/-- An edge contains exactly two distinct vertices. -/
theorem Edge.card (e : Edge d) : e.val.card = 2 := (Finset.mem_powersetCard.mp e.property).2

/-- The quadratic nodes are indexed by vertices and edges. -/
abbrev P2Index (d : ℕ) := Fin (d + 1) ⊕ Edge d

/-- The node of a quadratic vertex shape is the vertex. The node of an edge shape is
the point whose two endpoint weights are one half. -/
noncomputable def p2Node : P2Index d → Fin d → ℝ
  | .inl i => p1Node i
  | .inr e => point fun j => if j ∈ e.val then (1 / 2 : ℝ) else 0

/-- Barycentric coordinates at a vertex are the Kronecker delta. -/
theorem eval_bary_p1Node (i j : Fin (d + 1)) :
    eval (p1Node j) (bary i) = if i = j then 1 else 0 :=
  eval_bary_point (by simp) i

/-- At an edge midpoint the endpoint barycentric coordinates are one half and the others zero. -/
theorem eval_bary_p2Node_edge (i : Fin (d + 1)) (e : Edge d) :
    eval (p2Node (.inr e)) (bary i) = if i ∈ e.val then 1 / 2 else 0 := by
  have hw : ∑ j : Fin (d + 1), (if j ∈ e.val then (1 / 2 : ℝ) else 0) = 1 := by
    have hs : Finset.univ.filter (fun j => j ∈ e.val) = e.val := by ext j; simp
    rw [← Finset.sum_filter, hs, Finset.sum_const, e.card]
    norm_num
  exact eval_bary_point (w := fun j => if j ∈ e.val then (1 / 2 : ℝ) else 0) hw i

/-- The point associated to the edge with endpoints $i$ and $j$ is their midpoint. -/
theorem p2Node_edge_eq_midpoint (e : Edge d) {i j : Fin (d + 1)} (hij : i ≠ j)
    (he : e.val = {i, j}) :
    p2Node (.inr e) = (1 / 2 : ℝ) • (p1Node i + p1Node j) := by
  funext a
  by_cases hi : a.succ = i
  · have hj : a.succ ≠ j := hi ▸ hij
    norm_num [p2Node, p1Node, point, he, hi, hj, hij, Ne.symm hij]
  · by_cases hj : a.succ = j <;> norm_num [p2Node, p1Node, point, he, hi, hj, hij, Ne.symm hij]

/-- All linear nodes lie in the closed reference simplex. -/
theorem p1Node_mem (i : Fin (d + 1)) : p1Node i ∈ referenceSimplex d := by
  intro j
  rw [eval_bary_p1Node]
  split <;> norm_num

/-- All quadratic nodes lie in the closed reference simplex. -/
theorem p2Node_mem (a : P2Index d) : p2Node a ∈ referenceSimplex d := by
  rcases a with i | e
  · exact p1Node_mem i
  · intro j
    rw [eval_bary_p2Node_edge]
    split <;> norm_num

/-- A quadratic vertex shape is $lambda_i(2lambda_i-1)$ and a quadratic edge shape is
$4lambda_ilambda_j$ for the endpoints $i,j$. -/
noncomputable def p2Shape : P2Index d → MvPolynomial (Fin d) ℝ
  | .inl i => bary i * (C 2 * bary i - 1)
  | .inr e => C 4 * ∏ i ∈ e.val, bary i

/-- All quadratic shapes have total degree at most two. -/
theorem totalDegree_p2Shape (a : P2Index d) : (p2Shape a).totalDegree ≤ 2 := by
  have hC (r : ℝ) (p : MvPolynomial (Fin d) ℝ) :
      (C r * p).totalDegree ≤ p.totalDegree := by
    simpa only [totalDegree_C, zero_add] using totalDegree_mul (C r) p
  rcases a with i | e
  · have ha : (C 2 * bary i - 1).totalDegree ≤ 1 :=
      (totalDegree_sub _ _).trans (max_le ((hC 2 _).trans (totalDegree_bary i)) (by simp))
    exact (totalDegree_mul _ _).trans (add_le_add (totalDegree_bary i) ha)
  · refine (hC 4 _).trans ((totalDegree_finsetProd _ _).trans ?_)
    calc
      ∑ i ∈ e.val, (bary i).totalDegree ≤ ∑ _i ∈ e.val, 1 :=
        Finset.sum_le_sum fun i _ => totalDegree_bary i
      _ = 2 := by simp [e.card]

/-- The linear barycentric shapes satisfy delta nodality at the vertices. -/
theorem p1_isNodal (d : ℕ) : IsNodalBasis (@p1Node d) (fun i x => eval x (bary i)) := by
  constructor
  · intro i
    simp [eval_bary_p1Node]
  · intro i j hij
    simp [eval_bary_p1Node, hij]

private theorem eval_p2Shape_edge (e : Edge d) (x : Fin d → ℝ) :
    eval x (p2Shape (.inr e)) = 4 * ∏ i ∈ e.val, eval x (bary i) := by
  simp [p2Shape]

/-- The quadratic shapes satisfy delta nodality at the vertices and edge midpoints. -/
theorem p2_isNodal (d : ℕ) : IsNodalBasis (@p2Node d) (fun a x => eval x (p2Shape a)) := by
  constructor
  · intro a
    rcases a with i | e
    · norm_num [p2Shape, p2Node, eval_bary_p1Node]
    · rw [eval_p2Shape_edge]
      simp_rw [eval_bary_p2Node_edge]
      rw [Finset.prod_congr rfl (fun i hi => ite_eq_left hi), Finset.prod_const, e.card]
      norm_num
  · intro a b hab
    rcases a with i | e <;> rcases b with j | f
    · have hij : i ≠ j := fun h => hab (congrArg Sum.inl h)
      simp [p2Shape, p2Node, eval_bary_p1Node, hij]
    · simp only [p2Shape, map_mul, map_sub, map_one, eval_C, eval_bary_p2Node_edge]
      split <;> norm_num
    · rw [eval_p2Shape_edge]
      rcases Finset.card_eq_two.mp e.card with ⟨i, k, hik, he⟩
      have h : ∃ a ∈ e.val, a ≠ j := by
        by_cases h : i = j
        · exact ⟨k, by simp [he], by simpa [h] using hik.symm⟩
        · exact ⟨i, by simp [he], h⟩
      obtain ⟨a, ha, haj⟩ := h
      rw [Finset.prod_eq_zero ha (by simp [p2Node, eval_bary_p1Node, haj]), mul_zero]
    · have hef : ¬ e.val ⊆ f.val := by
        intro h
        apply hab
        have hcard : f.val.card ≤ e.val.card := by simp [e.card, f.card]
        exact congrArg Sum.inr (Subtype.ext (Finset.eq_of_subset_of_card_le h hcard))
      obtain ⟨i, hi, hif⟩ := Finset.not_subset.mp hef
      rw [eval_p2Shape_edge, Finset.prod_eq_zero hi (by simp [eval_bary_p2Node_edge, hif]),
        mul_zero]

/-- The space of real polynomials in $d$ Cartesian coordinates of total degree at most $k$. -/
noncomputable abbrev space (d k : ℕ) := MvPolynomial.restrictTotalDegree (Fin d) ℝ k

/-- The dimension of the linear polynomial space is the number of vertices. -/
theorem finrank_space_one (d : ℕ) : Module.finrank ℝ (space d 1) = d + 1 := by
  rw [MvPolynomial.finrank_restrictTotalDegree]
  simp [Nat.add_comm 1 d]

/-- The dimension of the quadratic polynomial space is the number of vertices and edges. -/
theorem finrank_space_two (d : ℕ) :
    Module.finrank ℝ (space d 2) = d + 1 + (d + 1).choose 2 := by
  rw [MvPolynomial.finrank_restrictTotalDegree, Fintype.card_fin]
  rw [Nat.choose_symm_of_eq_add (Nat.add_comm 2 d)]
  simpa [show 2 + d = (d + 1) + 1 by omega] using Nat.choose_succ_succ' (d + 1) 1

/-- A $d$-simplex has $\binom{d+1}{2}$ edges. -/
theorem card_edge (d : ℕ) : Fintype.card (Edge d) = (d + 1).choose 2 := by
  simp [Edge]

private theorem card_p2Index (d : ℕ) :
    Fintype.card (P2Index d) = d + 1 + (d + 1).choose 2 := by
  rw [Fintype.card_sum, card_edge, Fintype.card_fin]

private noncomputable def evaluate {ι : Type*} {k : ℕ} (node : ι → Fin d → ℝ) :
    space d k →ₗ[ℝ] (ι → ℝ) where
  toFun p i := eval (node i) p.val
  map_add' p q := by ext i; simp
  map_smul' a p := by ext i; simp

private noncomputable def linearCombination {ι : Type*} [Fintype ι] {k : ℕ}
    (φ : ι → MvPolynomial (Fin d) ℝ) (hφ : ∀ i, (φ i).totalDegree ≤ k)
    (c : ι → ℝ) : space d k :=
  ∑ i, c i • ⟨φ i, (mem_restrictTotalDegree _ _ _).mpr (hφ i)⟩

private theorem eval_linearCombination {ι : Type*} [Fintype ι] {k : ℕ}
    (φ : ι → MvPolynomial (Fin d) ℝ) (hφ : ∀ i, (φ i).totalDegree ≤ k)
    (c : ι → ℝ) (x : Fin d → ℝ) :
    eval x (linearCombination φ hφ c).val = ∑ i, c i * eval x (φ i) := by
  unfold linearCombination
  rw [← Submodule.coe_subtype, map_sum, map_sum]
  simp

private theorem evaluate_linearCombination {ι : Type*} [Fintype ι] {k : ℕ}
    {node : ι → Fin d → ℝ} {φ : ι → MvPolynomial (Fin d) ℝ}
    (hφ : ∀ i, (φ i).totalDegree ≤ k)
    (hn : IsNodalBasis node (fun i x => eval x (φ i))) (c : ι → ℝ) :
    evaluate node (linearCombination φ hφ c) = c := by
  funext j
  change eval (node j) (linearCombination φ hφ c).val = c j
  rw [eval_linearCombination]
  simpa only [smul_eq_mul, mul_comm] using hn.sum_smul_apply_node c j

private theorem bijective_evaluate {ι : Type*} [Fintype ι] {k : ℕ}
    {node : ι → Fin d → ℝ} {φ : ι → MvPolynomial (Fin d) ℝ}
    (hφ : ∀ i, (φ i).totalDegree ≤ k)
    (hn : IsNodalBasis node (fun i x => eval x (φ i)))
    (hdim : Module.finrank ℝ (space d k) = Fintype.card ι) :
    Function.Bijective (evaluate (k := k) node) := by
  have hsurj : Function.Surjective (evaluate node) :=
    fun c => ⟨linearCombination φ hφ c, evaluate_linearCombination hφ hn c⟩
  have heq : Module.finrank ℝ (space d k) = Module.finrank ℝ (ι → ℝ) := by
    rwa [Module.finrank_fintype_fun_eq_card]
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank heq).2 hsurj, hsurj⟩

/-- The vertex values determine a linear polynomial and can be prescribed arbitrarily. -/
noncomputable def p1Evaluation (d : ℕ) : space d 1 ≃ₗ[ℝ] (Fin (d + 1) → ℝ) :=
  LinearEquiv.ofBijective (evaluate p1Node)
    (bijective_evaluate totalDegree_bary (p1_isNodal d) (by simp [finrank_space_one]))

/-- The vertex and midpoint values determine a quadratic polynomial and can be prescribed
arbitrarily. -/
noncomputable def p2Evaluation (d : ℕ) : space d 2 ≃ₗ[ℝ] (P2Index d → ℝ) :=
  LinearEquiv.ofBijective (evaluate p2Node)
    (bijective_evaluate totalDegree_p2Shape (p2_isNodal d) ((finrank_space_two d).trans
      (card_p2Index d).symm))

/-- Evaluation for the linear element returns its values at the vertices. -/
@[simp] theorem p1Evaluation_apply (p : space d 1) (i : Fin (d + 1)) :
    p1Evaluation d p i = eval (p1Node i) p.val := rfl

/-- Evaluation for the quadratic element returns its values at the vertices and midpoints. -/
@[simp] theorem p2Evaluation_apply (p : space d 2) (a : P2Index d) :
    p2Evaluation d p a = eval (p2Node a) p.val := rfl

private theorem eval_eq_nodalInterp {ι : Type*} [Fintype ι] {k : ℕ}
    {node : ι → Fin d → ℝ} {φ : ι → MvPolynomial (Fin d) ℝ}
    (hφ : ∀ i, (φ i).totalDegree ≤ k)
    (hn : IsNodalBasis node (fun i x => eval x (φ i)))
    (hinj : Function.Injective (evaluate (k := k) node))
    (p : space d k) (x : Fin d → ℝ) :
    eval x p.val = nodalInterp node (fun i y => eval y (φ i)) (fun y => eval y p.val) x := by
  have hh := hinj (evaluate_linearCombination hφ hn (evaluate node p))
  have he := (congrArg (fun q : space d k => eval x q.val) hh).symm
  rw [eval_linearCombination] at he
  simpa [nodalInterp, evaluate, mul_comm] using he

/-- Linear nodal interpolation reproduces polynomials of total degree at most one. -/
theorem p1_eval_eq_nodalInterp (p : space d 1) (x : Fin d → ℝ) :
    eval x p.val = nodalInterp p1Node (fun i y => eval y (bary i)) (fun y => eval y p.val) x :=
  eval_eq_nodalInterp totalDegree_bary (p1_isNodal d) (p1Evaluation d).injective p x

/-- Quadratic nodal interpolation reproduces polynomials of total degree at most two. -/
theorem p2_eval_eq_nodalInterp (p : space d 2) (x : Fin d → ℝ) :
    eval x p.val = nodalInterp p2Node (fun i y => eval y (p2Shape i)) (fun y => eval y p.val) x :=
  eval_eq_nodalInterp totalDegree_p2Shape (p2_isNodal d) (p2Evaluation d).injective p x

/-- The linear shape functions sum to one. -/
theorem sum_bary (x : Fin d → ℝ) : ∑ i : Fin (d + 1), eval x (bary i) = 1 := by
  simpa using (p1_eval_eq_nodalInterp
    (⟨1, (mem_restrictTotalDegree _ _ _).mpr (by simp)⟩ : space d 1) x).symm

/-- The quadratic shape functions sum to one. -/
theorem sum_p2Shape (x : Fin d → ℝ) : ∑ a : P2Index d, eval x (p2Shape a) = 1 := by
  simpa using (p2_eval_eq_nodalInterp
    (⟨1, (mem_restrictTotalDegree _ _ _).mpr (by simp)⟩ : space d 2) x).symm


/-- The reference face spanned by a set of vertices is the subset of the reference simplex
where all other barycentric coordinates vanish. -/
def referenceFace (s : Finset (Fin (d + 1))) : Set (Fin d → ℝ) :=
  {x ∈ referenceSimplex d | ∀ i ∉ s, eval x (bary i) = 0}

/-- A linear node lies on a reference face exactly when its vertex belongs to that face. -/
theorem p1Node_mem_face_iff (s : Finset (Fin (d + 1))) (j : Fin (d + 1)) :
    p1Node j ∈ referenceFace s ↔ j ∈ s := by
  constructor
  · intro h
    by_contra hj
    have hzero := h.2 j hj
    simp [eval_bary_p1Node] at hzero
  · intro hj
    refine ⟨p1Node_mem j, fun i hi => ?_⟩
    have hij : i ≠ j := fun h => hi (h ▸ hj)
    simp [eval_bary_p1Node, hij]

/-- A quadratic node is supported at a single vertex or at the two endpoints of an edge. -/
def nodeSupport : P2Index d → Finset (Fin (d + 1))
  | .inl i => {i}
  | .inr e => e.val

/-- A quadratic node lies on a reference face exactly when its supporting vertices belong
to that face. -/
theorem p2Node_mem_face_iff (s : Finset (Fin (d + 1))) (a : P2Index d) :
    p2Node a ∈ referenceFace s ↔ nodeSupport a ⊆ s := by
  rcases a with j | e
  · exact (p1Node_mem_face_iff s j).trans Finset.singleton_subset_iff.symm
  · change p2Node (.inr e) ∈ referenceFace s ↔ e.val ⊆ s
    constructor
    · intro h i hi
      by_contra hnot
      have hzero := h.2 i hnot
      norm_num [eval_bary_p2Node_edge, hi] at hzero
    · intro h
      refine ⟨p2Node_mem (.inr e), fun i hi => ?_⟩
      have hnot : i ∉ e.val := fun hie => hi (h hie)
      simp [eval_bary_p2Node_edge, hnot]

/-- The quadratic shape of a node outside a reference face vanishes on that face. -/
theorem eval_p2Shape_eq_zero_of_node_notMem_face {s : Finset (Fin (d + 1))}
    {x : Fin d → ℝ} (hx : x ∈ referenceFace s) {a : P2Index d}
    (ha : p2Node a ∉ referenceFace s) : eval x (p2Shape a) = 0 := by
  rw [p2Node_mem_face_iff] at ha
  rcases a with i | e
  · have hnot : i ∉ s := fun hi => ha (Finset.singleton_subset_iff.mpr hi)
    simp [p2Shape, hx.2 i hnot]
  · change ¬ e.val ⊆ s at ha
    obtain ⟨i, hi, hnot⟩ := Finset.not_subset.mp ha
    rw [eval_p2Shape_edge, Finset.prod_eq_zero hi (hx.2 i hnot), mul_zero]

/-- Two linear polynomials agreeing at the vertices of a reference face agree throughout
that face. -/
theorem p1_face_unique {s : Finset (Fin (d + 1))} {p q : space d 1}
    (h : ∀ i ∈ s, eval (p1Node i) p.val = eval (p1Node i) q.val) :
    Set.EqOn (fun x => eval x p.val) (fun x => eval x q.val) (referenceFace s) := by
  intro x hx
  change eval x p.val = eval x q.val
  rw [p1_eval_eq_nodalInterp p x, p1_eval_eq_nodalInterp q x]
  simp only [nodalInterp_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ s
  · rw [h i hi]
  · simp [hx.2 i hi]

/-- Two quadratic polynomials agreeing at the vertices and edge midpoints of a reference
face agree throughout that face. -/
theorem p2_face_unique {s : Finset (Fin (d + 1))} {p q : space d 2}
    (h : ∀ a, p2Node a ∈ referenceFace s → eval (p2Node a) p.val = eval (p2Node a) q.val) :
    Set.EqOn (fun x => eval x p.val) (fun x => eval x q.val) (referenceFace s) := by
  intro x hx
  change eval x p.val = eval x q.val
  rw [p2_eval_eq_nodalInterp p x, p2_eval_eq_nodalInterp q x]
  simp only [nodalInterp_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : p2Node i ∈ referenceFace s
  · rw [h i hi]
  · simp [eval_p2Shape_eq_zero_of_node_notMem_face hx hi]


/-! ### Affine simplex parametrizations -/

private noncomputable def vertexCoordinate {e : ℕ} (v : Fin (d + 1) → Fin e → ℝ)
    (j : Fin e) : MvPolynomial (Fin d) ℝ :=
  ∑ i, C (v i j) * bary i

/-- The affine map from the reference simplex with prescribed vertex images $v_i$ sends
$x$ to $sum_i lambda_i(x) v_i$. -/
noncomputable def mapVertices {e : ℕ} (v : Fin (d + 1) → Fin e → ℝ) (x : Fin d → ℝ) :
    Fin e → ℝ := fun j => eval x (vertexCoordinate v j)

/-- The affine map takes each reference vertex to its prescribed image. -/
@[simp] theorem mapVertices_p1Node {e : ℕ} (v : Fin (d + 1) → Fin e → ℝ) (i : Fin (d + 1)) :
    mapVertices v (p1Node i) = v i := by
  funext j
  simp [mapVertices, vertexCoordinate, eval_bary_p1Node, mul_ite]

/-- The affine map takes a reference edge midpoint to the midpoint of the endpoint images. -/
theorem mapVertices_p2Node_edge {e : ℕ} (v : Fin (d + 1) → Fin e → ℝ) (a : Edge d)
    {i j : Fin (d + 1)} (hij : i ≠ j) (ha : a.val = {i, j}) :
    mapVertices v (p2Node (.inr a)) = (1 / 2 : ℝ) • (v i + v j) := by
  funext k
  simp only [mapVertices, vertexCoordinate, map_sum, map_mul, eval_C, eval_bary_p2Node_edge,
    mul_ite, mul_zero, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  rw [← Finset.sum_filter, show Finset.univ.filter (· ∈ a.val) = a.val by ext b; simp,
    ha, Finset.sum_pair hij]
  ring

/-- Pullback by the affine vertex map preserves the total-degree bound. -/
noncomputable def pullback {e k : ℕ} (v : Fin (d + 1) → Fin e → ℝ) (p : space e k) :
    space d k := by
  refine ⟨bind₁ (vertexCoordinate v) p.val, (mem_restrictTotalDegree _ _ _).mpr ?_⟩
  refine (totalDegree_bind₁_le_of_totalDegree_le_one (fun j => ?_) p.val).trans
    ((mem_restrictTotalDegree _ _ _).mp p.property)
  refine totalDegree_finsetSum_le fun i _ => (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  exact totalDegree_bary i

/-- Evaluating the pullback is evaluation of the original polynomial at the mapped point. -/
@[simp] theorem eval_pullback {e k : ℕ} (v : Fin (d + 1) → Fin e → ℝ) (p : space e k)
    (x : Fin d → ℝ) : eval x (pullback v p).val = eval (mapVertices v x) p.val :=
  eval₂Hom_bind₁ _ _ _ _

/-- Linear traces on two affine charts of a common simplex agree when their values match
at the paired vertices. -/
theorem p1_affineFace_unique {e f : ℕ} {v : Fin (d + 1) → Fin e → ℝ}
    {w : Fin (d + 1) → Fin f → ℝ} {p : space e 1} {q : space f 1}
    (h : ∀ i, eval (mapVertices v (p1Node i)) p.val = eval (mapVertices w (p1Node i)) q.val)
    (x : Fin d → ℝ) :
    eval (mapVertices v x) p.val = eval (mapVertices w x) q.val := by
  have he : pullback v p = pullback w q := (p1Evaluation d).injective
    (funext fun i => by simpa only [p1Evaluation_apply, eval_pullback] using h i)
  simpa only [eval_pullback] using congrArg (fun r : space d 1 => eval x r.val) he

/-- Quadratic traces on two affine charts of a common simplex agree when their values
match at the paired vertices and edge midpoints. -/
theorem p2_affineFace_unique {e f : ℕ} {v : Fin (d + 1) → Fin e → ℝ}
    {w : Fin (d + 1) → Fin f → ℝ} {p : space e 2} {q : space f 2}
    (h : ∀ a, eval (mapVertices v (p2Node a)) p.val = eval (mapVertices w (p2Node a)) q.val)
    (x : Fin d → ℝ) :
    eval (mapVertices v x) p.val = eval (mapVertices w x) q.val := by
  have he : pullback v p = pullback w q := (p2Evaluation d).injective
    (funext fun a => by simpa only [p2Evaluation_apply, eval_pullback] using h a)
  simpa only [eval_pullback] using congrArg (fun r : space d 2 => eval x r.val) he

end Approximation.SimplexLagrange
