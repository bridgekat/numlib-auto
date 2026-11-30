/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter01.TetrahedralMeshGeometry

/-!
# Elman, Silvester and Wathen, Chapter 1: Conforming linear and quadratic nodal spaces on tetrahedral meshes

This module accompanies Chapter 1 of [elman2014finite]. Every physical affine tetrahedral
interpolant is reproduced by the vertex interpolant in any other affine tetrahedral chart.
-/

open MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal

namespace ElmanSilvesterWathen.Chapter01

open Approximation EuclideanSpace MvPolynomial

noncomputable section

local notation "V" => EuclideanSpace ℝ (Fin 3)

private theorem tetraReference_barycentric_sum (x : Fin 3 → ℝ) :
    (∑ i : Fin 4, eval x (SimplexLagrange.bary i) •
      (WithLp.toLp 2 (SimplexLagrange.p1Node i) : V)) = WithLp.toLp 2 x := by
  ext j
  change (∑ i : Fin 4, eval x (SimplexLagrange.bary i) •
    (WithLp.toLp 2 (SimplexLagrange.p1Node i) : V)) j = x j
  simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul,
    SimplexLagrange.p1Node, SimplexLagrange.point, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, SimplexLagrange.bary, Fin.cases_succ, eval_X]

private theorem tetraMapVertices_eq (T : V ≃L[ℝ] V) (c : V) (x : Fin 3 → ℝ) :
    SimplexLagrange.mapVertices (fun i j => poissonTetrahedronVertex T c i j) x =
      fun j => (T (WithLp.toLp 2 x) + c) j := by
  funext j
  change eval x (∑ i : Fin 4, C (poissonTetrahedronVertex T c i j) * SimplexLagrange.bary i) =
    (T (WithLp.toLp 2 x) + c) j
  have he : ∑ i : Fin 4, eval x (SimplexLagrange.bary i) • poissonTetrahedronVertex T c i =
      T (WithLp.toLp 2 x) + c := by
    simp only [poissonTetrahedronVertex, smul_add, Finset.sum_add_distrib,
      ← map_smul, ← _root_.map_sum T, ← Finset.sum_smul, tetraReference_barycentric_sum,
      SimplexLagrange.sum_bary, one_smul]
  simp only [_root_.map_sum, map_mul, eval_C]
  have h := congrArg (fun y : V => y j) he
  simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul] at h
  simpa only [mul_comm] using h

private theorem tetraVertex_inj (T : V ≃L[ℝ] V) (c : V) :
    Function.Injective (poissonTetrahedronVertex T c) := by
  intro i j hij
  have h : SimplexLagrange.p1Node i = SimplexLagrange.p1Node j :=
    WithLp.toLp_injective 2 (T.injective (add_right_cancel hij))
  have he := congrArg (fun v => eval v (SimplexLagrange.bary i)) h
  by_contra hn
  simp [SimplexLagrange.eval_bary_p1Node, hn] at he

private theorem tetraVertex_on_face_match {T S : V ≃L[ℝ] V} {c d : V}
    {s t : Finset (Fin 4)}
    (h : poissonTetrahedronVertex T c '' (s : Set (Fin 4)) =
      poissonTetrahedronVertex S d '' (t : Set (Fin 4)))
    {i : Fin 4} (hi : i ∈ s) :
    ∃ j ∈ t, poissonTetrahedronVertex T c i = poissonTetrahedronVertex S d j := by
  have hx : poissonTetrahedronVertex T c i ∈
      poissonTetrahedronVertex S d '' (t : Set (Fin 4)) :=
    h ▸ ⟨i, hi, rfl⟩
  obtain ⟨j, hj, he⟩ := hx
  exact ⟨j, hj, he.symm⟩

private theorem tetraEdge_node_eq (T : V ≃L[ℝ] V) (c : V)
    (e : SimplexLagrange.Edge 3) {i j : Fin 4} (hij : i ≠ j) (he : e.val = {i, j}) :
    T (WithLp.toLp 2 (SimplexLagrange.p2Node (.inr e))) + c =
      (1 / 2 : ℝ) • (poissonTetrahedronVertex T c i + poissonTetrahedronVertex T c j) := by
  rw [SimplexLagrange.p2Node_edge_eq_midpoint e hij he]
  simp only [poissonTetrahedronVertex, WithLp.toLp_smul, WithLp.toLp_add, map_smul, map_add]
  module

private theorem tetraP2Node_on_face_match {T S : V ≃L[ℝ] V} {c d : V}
    {s t : Finset (Fin 4)}
    (h : poissonTetrahedronVertex T c '' (s : Set (Fin 4)) =
      poissonTetrahedronVertex S d '' (t : Set (Fin 4)))
    {a : SimplexLagrange.P2Index 3}
    (ha : SimplexLagrange.p2Node a ∈ SimplexLagrange.referenceFace s) :
    ∃ b : SimplexLagrange.P2Index 3,
      T (WithLp.toLp 2 (SimplexLagrange.p2Node a)) + c =
        S (WithLp.toLp 2 (SimplexLagrange.p2Node b)) + d := by
  cases a with
  | inl i =>
    have hi : i ∈ s := (SimplexLagrange.p1Node_mem_face_iff s i).1 ha
    obtain ⟨j, _, he⟩ := tetraVertex_on_face_match h hi
    exact ⟨.inl j, he⟩
  | inr e =>
    obtain ⟨i, j, hij, he⟩ := Finset.card_eq_two.mp e.card
    have hs := (SimplexLagrange.p2Node_mem_face_iff s (.inr e)).1 ha
    change e.val ⊆ s at hs
    rw [he] at hs
    obtain ⟨i', _, hi'⟩ := tetraVertex_on_face_match h
      (hs (by simp : i ∈ ({i, j} : Finset (Fin 4))))
    obtain ⟨j', _, hj'⟩ := tetraVertex_on_face_match h
      (hs (by simp : j ∈ ({i, j} : Finset (Fin 4))))
    have hne : i' ≠ j' := fun heq => hij (tetraVertex_inj T c (by rw [hi', hj', heq]))
    let e' : SimplexLagrange.Edge 3 :=
      ⟨{i', j'}, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair hne⟩⟩
    refine ⟨.inr e', ?_⟩
    rw [tetraEdge_node_eq T c e hij he, tetraEdge_node_eq S d e' hne rfl, hi', hj']

private theorem tetraPiecewisePoly_compatible {Ω : Opens V} {I J : Type*}
    (M : PoissonTetrahedralMesh Ω I) {k : ℕ} (node : J → Fin 3 → ℝ)
    (hfaceUnique : ∀ (s : Finset (Fin 4)) (p q : SimplexLagrange.space 3 k),
      (∀ a, node a ∈ SimplexLagrange.referenceFace s → eval (node a) p.val = eval (node a) q.val) →
      EqOn (fun y => eval y p.val) (fun y => eval y q.val) (SimplexLagrange.referenceFace s))
    (hmatch : ∀ {T S : V ≃L[ℝ] V} {c d : V} {s t : Finset (Fin 4)},
      poissonTetrahedronVertex T c '' (s : Set (Fin 4)) =
        poissonTetrahedronVertex S d '' (t : Set (Fin 4)) →
      ∀ a, node a ∈ SimplexLagrange.referenceFace s →
        ∃ b, T (WithLp.toLp 2 (node a)) + c = S (WithLp.toLp 2 (node b)) + d)
    (g : I → V → ℝ) (p : I → SimplexLagrange.space 3 k) (u : V → ℝ)
    (hpoly : ∀ i x, g i x = eval (fun j => (M.linear i).symm (x - M.origin i) j) (p i).val)
    (hnodal : ∀ i a, g i (M.linear i (WithLp.toLp 2 (node a)) + M.origin i) =
      u (M.linear i (WithLp.toLp 2 (node a)) + M.origin i)) :
    M.partition.Compatible g := by
  intro i j x hx
  obtain ⟨s, t, he, hv⟩ := M.shared_faces i j
  change x ∈ closure (poissonAffineTetrahedron (M.linear i) (M.origin i) : Set V) ∩
    closure (poissonAffineTetrahedron (M.linear j) (M.origin j) : Set V) at hx
  rw [he] at hx
  let T := M.linear i
  let S := M.linear j
  let c := M.origin i
  let d := M.origin j
  let v (b : Fin 4) (a : Fin 3) :=
    poissonTetrahedronVertex (T.trans S.symm) (S.symm (c - d)) b a
  let p' := SimplexLagrange.pullback v (p j)
  have htransport (y : Fin 3 → ℝ) :
      eval y p'.val = g j (T (WithLp.toLp 2 y) + c) := by
    rw [hpoly, SimplexLagrange.eval_pullback]
    change eval (SimplexLagrange.mapVertices v y) (p j).val =
      eval (fun a => S.symm (T (WithLp.toLp 2 y) + c - d) a) (p j).val
    rw [show v = (fun b a => poissonTetrahedronVertex (T.trans S.symm) (S.symm (c - d)) b a)
        from rfl, tetraMapVertices_eq]
    have hm : (T.trans S.symm) (WithLp.toLp 2 y) + S.symm (c - d) =
        S.symm (T (WithLp.toLp 2 y) + c - d) := by
      rw [ContinuousLinearEquiv.trans_apply, ← map_add, add_sub_assoc]
    rw [hm]
  have hnodal' (a : J) (ha : node a ∈ SimplexLagrange.referenceFace s) :
      eval (node a) (p i).val = eval (node a) p'.val := by
    obtain ⟨b, hb⟩ := hmatch hv a ha
    have hleft : eval (node a) (p i).val = g i (T (WithLp.toLp 2 (node a)) + c) := by
      rw [hpoly]
      change _ = eval (fun j => T.symm (T (WithLp.toLp 2 (node a)) + c - c) j) (p i).val
      simp
    rw [hleft, htransport, hnodal i a]
    change u (T (WithLp.toLp 2 (node a)) + c) = g j (T (WithLp.toLp 2 (node a)) + c)
    rw [hb]
    exact (hnodal j b).symm
  let y : Fin 3 → ℝ := fun a => T.symm (x - c) a
  have hxy : T (WithLp.toLp 2 y) + c = x := by
    change T (T.symm (x - c)) + c = x
    simp
  have hh := hfaceUnique s (p i) p' hnodal' (show y ∈ SimplexLagrange.referenceFace s from hx)
  change eval y (p i).val = eval y p'.val at hh
  rw [htransport, hxy] at hh
  exact (hpoly i x).trans hh

private theorem tetraAffine_leftInverse (T : V ≃L[ℝ] V) (c : V) :
    Function.LeftInverse (fun x a => T.symm (x - c) a)
      (fun y : Fin 3 → ℝ => T (WithLp.toLp 2 y) + c) := by
  intro y
  simp only [add_sub_cancel_right, ContinuousLinearEquiv.symm_apply_apply, WithLp.ofLp_toLp]

private theorem tetraP1_eval_nodes (T : V ≃L[ℝ] V) (c : V) (u : V → ℝ) (i : Fin 4) :
    poissonTetrahedronP1Interpolate T c u (poissonTetrahedronVertex T c i) =
      u (poissonTetrahedronVertex T c i) :=
  ((SimplexLagrange.p1_isNodal 3).comp (tetraAffine_leftInverse T c)).nodalInterp_apply_node u i

private theorem tetraP2_eval_nodes (T : V ≃L[ℝ] V) (c : V) (u : V → ℝ)
    (a : SimplexLagrange.P2Index 3) :
    poissonTetrahedronP2Interpolate T c u (T (WithLp.toLp 2 (SimplexLagrange.p2Node a)) + c) =
      u (T (WithLp.toLp 2 (SimplexLagrange.p2Node a)) + c) :=
  ((SimplexLagrange.p2_isNodal 3).comp (tetraAffine_leftInverse T c)).nodalInterp_apply_node u a

private theorem tetraP1_eval_poly (T : V ≃L[ℝ] V) (c : V) (u : V → ℝ) (x : V) :
    poissonTetrahedronP1Interpolate T c u x =
      eval (fun j => T.symm (x - c) j)
        ((SimplexLagrange.p1Evaluation 3).symm
          (fun i => u (poissonTetrahedronVertex T c i))).val := by
  let v (i : Fin 4) := u (poissonTetrahedronVertex T c i)
  let p := (SimplexLagrange.p1Evaluation 3).symm v
  have he : ∀ i, eval (SimplexLagrange.p1Node i) p.val = v i := fun i =>
    congrFun ((SimplexLagrange.p1Evaluation 3).apply_symm_apply v) i
  change (∑ i : Fin 4, eval (fun j => T.symm (x - c) j) (SimplexLagrange.bary i) • v i) =
    eval (fun j => T.symm (x - c) j) p.val
  rw [SimplexLagrange.p1_eval_eq_nodalInterp]
  simp only [nodalInterp_apply, he]

/-- Every physical affine tetrahedral interpolant is reproduced by the
vertex interpolant in any other affine tetrahedral chart. -/
theorem poissonTetrahedronP1Interpolate_interpolate (T S : V ≃L[ℝ] V) (c d : V)
    (u : V → ℝ) :
    poissonTetrahedronP1Interpolate T c (poissonTetrahedronP1Interpolate S d u) =
      poissonTetrahedronP1Interpolate S d u := by
  let data (i : Fin 4) := u (poissonTetrahedronVertex S d i)
  let p := (SimplexLagrange.p1Evaluation 3).symm data
  let v (i : Fin 4) (a : Fin 3) :=
    poissonTetrahedronVertex (T.trans S.symm) (S.symm (c - d)) i a
  let q := SimplexLagrange.pullback v p
  have htransport (y : Fin 3 → ℝ) :
      eval y q.val = poissonTetrahedronP1Interpolate S d u (T (WithLp.toLp 2 y) + c) := by
    rw [tetraP1_eval_poly, SimplexLagrange.eval_pullback]
    rw [show v = (fun i a => poissonTetrahedronVertex (T.trans S.symm) (S.symm (c - d)) i a)
        from rfl, tetraMapVertices_eq]
    have hm : (T.trans S.symm) (WithLp.toLp 2 y) + S.symm (c - d) =
        S.symm (T (WithLp.toLp 2 y) + c - d) := by
      rw [ContinuousLinearEquiv.trans_apply, ← map_add, add_sub_assoc]
    rw [hm]
  funext x
  let y : Fin 3 → ℝ := fun a => T.symm (x - c) a
  have hx : T (WithLp.toLp 2 y) + c = x := by
    change T (T.symm (x - c)) + c = x
    simp
  rw [← hx, ← htransport y]
  conv_lhs => rw [show T (WithLp.toLp 2 y) + c = x from hx]
  rw [SimplexLagrange.p1_eval_eq_nodalInterp]
  unfold poissonTetrahedronP1Interpolate poissonTetrahedronNodalInterpolate
  simp only [nodalInterp_apply]
  exact Finset.sum_congr rfl fun i _ =>
    congrArg (_ • ·) (htransport (SimplexLagrange.p1Node i)).symm

private theorem tetraP2_eval_poly (T : V ≃L[ℝ] V) (c : V) (u : V → ℝ) (x : V) :
    poissonTetrahedronP2Interpolate T c u x =
      eval (fun j => T.symm (x - c) j)
        ((SimplexLagrange.p2Evaluation 3).symm
          (fun a => u (T (WithLp.toLp 2 (SimplexLagrange.p2Node a)) + c))).val := by
  let v (a : SimplexLagrange.P2Index 3) := u (T (WithLp.toLp 2 (SimplexLagrange.p2Node a)) + c)
  let p := (SimplexLagrange.p2Evaluation 3).symm v
  have he : ∀ a, eval (SimplexLagrange.p2Node a) p.val = v a := fun a =>
    congrFun ((SimplexLagrange.p2Evaluation 3).apply_symm_apply v) a
  change (∑ i : SimplexLagrange.P2Index 3,
    eval (fun j => T.symm (x - c) j) (SimplexLagrange.p2Shape i) • v i) =
    eval (fun j => T.symm (x - c) j) p.val
  rw [SimplexLagrange.p2_eval_eq_nodalInterp]
  simp only [nodalInterp_apply, he]

namespace PoissonTetrahedralMesh

variable {Ω : Opens V} {I : Type*} (M : PoissonTetrahedralMesh Ω I)

/-- The affine $P_1$ interpolants of common nodal data agree on shared faces. -/
theorem p1_compatible (u : V → ℝ) :
    M.partition.Compatible
      (fun i => poissonTetrahedronP1Interpolate (M.linear i) (M.origin i) u) := by
  refine tetraPiecewisePoly_compatible M SimplexLagrange.p1Node (k := 1)
    (fun s p q h => SimplexLagrange.p1_face_unique (fun i hi =>
      h i ((SimplexLagrange.p1Node_mem_face_iff s i).2 hi))) ?_ _ _ u
    (fun i x => tetraP1_eval_poly (M.linear i) (M.origin i) u x)
    (fun i a => tetraP1_eval_nodes (M.linear i) (M.origin i) u a)
  intro T S c d s t he a ha
  obtain ⟨b, _, hb⟩ := tetraVertex_on_face_match he ((SimplexLagrange.p1Node_mem_face_iff s a).1 ha)
  exact ⟨b, hb⟩

/-- The affine $P_2$ interpolants of common nodal data agree on shared faces. -/
theorem p2_compatible (u : V → ℝ) :
    M.partition.Compatible (fun i => poissonTetrahedronP2Interpolate (M.linear i) (M.origin i) u) :=
  tetraPiecewisePoly_compatible M SimplexLagrange.p2Node (k := 2)
    (fun _ _ _ => SimplexLagrange.p2_face_unique)
    (fun he _ ha => tetraP2Node_on_face_match he ha) _ _ u
    (fun i x => tetraP2_eval_poly (M.linear i) (M.origin i) u x)
    (fun i a => tetraP2_eval_nodes (M.linear i) (M.origin i) u a)

private theorem tetraPolynomial_contDiff {k : ℕ} (T : V ≃L[ℝ] V) (c : V)
    (p : SimplexLagrange.space 3 k) :
    ContDiff ℝ 1 (fun x : V => eval (fun j => T.symm (x - c) j) p.val) := by
  let L := (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toContinuousLinearEquiv
  have hc : ContDiff ℝ 1 (fun x : V => L (T.symm (x - c))) :=
    L.contDiff.comp (T.symm.contDiff.comp (contDiff_id.sub contDiff_const))
  exact ((MvPolynomial.contDiff_eval p.val).of_le (by simp)).comp hc

private theorem tetraP1_contDiff (T : V ≃L[ℝ] V) (c : V) (u : V → ℝ) :
    ContDiff ℝ 1 (poissonTetrahedronP1Interpolate T c u) := by
  have he := funext (tetraP1_eval_poly T c u)
  rw [he]
  exact tetraPolynomial_contDiff T c _

private theorem tetraP2_contDiff (T : V ≃L[ℝ] V) (c : V) (u : V → ℝ) :
    ContDiff ℝ 1 (poissonTetrahedronP2Interpolate T c u) := by
  have he := funext (tetraP2_eval_poly T c u)
  rw [he]
  exact tetraPolynomial_contDiff T c _

private theorem tetrahedronFace_subset_closure (T : V ≃L[ℝ] V) (c : V) (s : Finset (Fin 4)) :
    poissonTetrahedronFace T c s ⊆ closure (poissonAffineTetrahedron T c : Set V) := by
  intro x hx
  apply (mem_poissonAffineTetrahedron_closure T c x).2
  have h : (fun j => T.symm (x - c) j) ∈ SimplexLagrange.referenceFace s := hx
  exact poissonTetrahedronReferencePoint_mem_closure h.1

/-- The global linear interpolant on the physical tetrahedral mesh. -/
def p1Interpolate (u : V → ℝ) : V → ℝ :=
  M.partition.glue (fun i => poissonTetrahedronP1Interpolate (M.linear i) (M.origin i) u)

/-- The global quadratic interpolant on the physical tetrahedral mesh. -/
def p2Interpolate (u : V → ℝ) : V → ℝ :=
  M.partition.glue (fun i => poissonTetrahedronP2Interpolate (M.linear i) (M.origin i) u)

/-- The global linear interpolant equals the physical vertex interpolant on each closed cell. -/
theorem p1Interpolate_eqOn (u : V → ℝ) (i : I) :
    EqOn (M.p1Interpolate u) (poissonTetrahedronP1Interpolate (M.linear i) (M.origin i) u)
      (closure (M.partition.cell i : Set V)) :=
  M.partition.glue_eqOn (M.p1_compatible u) i

/-- The global quadratic interpolant equals the physical nodal interpolant on each closed cell. -/
theorem p2Interpolate_eqOn (u : V → ℝ) (i : I) :
    EqOn (M.p2Interpolate u) (poissonTetrahedronP2Interpolate (M.linear i) (M.origin i) u)
      (closure (M.partition.cell i : Set V)) :=
  M.partition.glue_eqOn (M.p2_compatible u) i

/-- The global linear interpolant is continuous on the closed domain. -/
theorem p1Interpolate_continuousOn [Finite I] (u : V → ℝ) :
    ContinuousOn (M.p1Interpolate u) (closure (Ω : Set V)) :=
  M.partition.continuousOn_glue (M.p1_compatible u)
    (fun i => (tetraP1_contDiff (M.linear i) (M.origin i) u).continuous.continuousOn)

/-- The global quadratic interpolant is continuous on the closed domain. -/
theorem p2Interpolate_continuousOn [Finite I] (u : V → ℝ) :
    ContinuousOn (M.p2Interpolate u) (closure (Ω : Set V)) :=
  M.partition.continuousOn_glue (M.p2_compatible u)
    (fun i => (tetraP2_contDiff (M.linear i) (M.origin i) u).continuous.continuousOn)

/-- The assembled linear function has the cellwise weak derivative in $W^{1,p}$. -/
theorem p1Interpolate_memSobolev [Finite I] (u : V → ℝ) (p : ℝ≥0∞) :
    MemSobolev (M.p1Interpolate u) 1 p Ω volume := by
  let _ : Fintype I := Fintype.ofFinite I
  exact M.partition.memSobolev_glue (by decide) (M.p1_compatible u)
    (fun i => tetraP1_contDiff (M.linear i) (M.origin i) u) p

/-- The assembled quadratic function has the cellwise weak derivative in $W^{1,p}$. -/
theorem p2Interpolate_memSobolev [Finite I] (u : V → ℝ) (p : ℝ≥0∞) :
    MemSobolev (M.p2Interpolate u) 1 p Ω volume := by
  let _ : Fintype I := Fintype.ofFinite I
  exact M.partition.memSobolev_glue (by decide) (M.p2_compatible u)
    (fun i => tetraP2_contDiff (M.linear i) (M.origin i) u) p

/-- Homogeneous vertex data give a linear interpolant vanishing on every boundary face. -/
theorem p1Interpolate_eqOn_frontier (u : V → ℝ) (hu : EqOn u 0 (frontier (Ω : Set V))) :
    EqOn (M.p1Interpolate u) 0 (frontier (Ω : Set V)) := by
  intro x hx
  obtain ⟨i, s, hxs, hs⟩ := M.boundary_faces x hx
  let T := M.linear i
  let c := M.origin i
  let y : Fin 3 → ℝ := fun j => T.symm (x - c) j
  have hy : y ∈ SimplexLagrange.referenceFace s := hxs
  have hxc : x ∈ closure (M.partition.cell i : Set V) := tetrahedronFace_subset_closure T c s hxs
  rw [M.p1Interpolate_eqOn u i hxc]
  change (∑ a : Fin 4, eval y (SimplexLagrange.bary a) • u (poissonTetrahedronVertex T c a)) = 0
  refine Finset.sum_eq_zero fun a _ => ?_
  by_cases ha : a ∈ s
  · have han : poissonTetrahedronVertex T c a ∈ poissonTetrahedronFace T c s := by
      change (fun j => T.symm (T (WithLp.toLp 2 (SimplexLagrange.p1Node a)) + c - c) j)
        ∈ SimplexLagrange.referenceFace s
      simpa only [add_sub_cancel_right, ContinuousLinearEquiv.symm_apply_apply,
        WithLp.ofLp_toLp] using (SimplexLagrange.p1Node_mem_face_iff s a).2 ha
    rw [show u (poissonTetrahedronVertex T c a) = 0 from hu (hs han), smul_zero]
  · rw [hy.2 a ha, zero_smul]

/-- Homogeneous vertex and midpoint data give a quadratic interpolant
vanishing on every boundary face. -/
theorem p2Interpolate_eqOn_frontier (u : V → ℝ) (hu : EqOn u 0 (frontier (Ω : Set V))) :
    EqOn (M.p2Interpolate u) 0 (frontier (Ω : Set V)) := by
  intro x hx
  obtain ⟨i, s, hxs, hs⟩ := M.boundary_faces x hx
  let T := M.linear i
  let c := M.origin i
  let y : Fin 3 → ℝ := fun j => T.symm (x - c) j
  have hy : y ∈ SimplexLagrange.referenceFace s := hxs
  have hxc : x ∈ closure (M.partition.cell i : Set V) := tetrahedronFace_subset_closure T c s hxs
  rw [M.p2Interpolate_eqOn u i hxc]
  change (∑ a : SimplexLagrange.P2Index 3, eval y (SimplexLagrange.p2Shape a) •
    u (T (WithLp.toLp 2 (SimplexLagrange.p2Node a)) + c)) = 0
  refine Finset.sum_eq_zero fun a _ => ?_
  by_cases ha : SimplexLagrange.p2Node a ∈ SimplexLagrange.referenceFace s
  · have han : T (WithLp.toLp 2 (SimplexLagrange.p2Node a)) + c ∈ poissonTetrahedronFace T c s := by
      change (fun j => T.symm (T (WithLp.toLp 2 (SimplexLagrange.p2Node a)) + c - c) j)
        ∈ SimplexLagrange.referenceFace s
      simpa only [add_sub_cancel_right, ContinuousLinearEquiv.symm_apply_apply,
        WithLp.ofLp_toLp] using ha
    rw [show u (T (WithLp.toLp 2 (SimplexLagrange.p2Node a)) + c) = 0 from hu (hs han), smul_zero]
  · rw [SimplexLagrange.eval_p2Shape_eq_zero_of_node_notMem_face hy ha, zero_smul]

/-- A homogeneous global linear interpolant belongs to the zero-trace energy space. -/
theorem p1Interpolate_exists_mem_zero [Finite I] (u : V → ℝ)
    (hu : EqOn u 0 (frontier (Ω : Set V))) :
    ∃ v : SobolevEuclideanZero 3 1 2 Ω,
      SobolevMultiIndex.fn v.val =ᵐ[volume.restrict (Ω : Set V)] M.p1Interpolate u := by
  obtain ⟨v, hv⟩ := ((M.p1Interpolate_memSobolev u 2).memSobolevMultiIndex
    (b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis)).exists_sobolevMultiIndex
  exact ⟨⟨v, SobolevEuclideanZero.mem_of_continuousOn_closure_of_eqOn_frontier
    ENNReal.ofNat_ne_top v hv (M.p1Interpolate_continuousOn u)
      (M.p1Interpolate_eqOn_frontier u hu)⟩, hv⟩

/-- A homogeneous global quadratic interpolant belongs to the zero-trace energy space. -/
theorem p2Interpolate_exists_mem_zero [Finite I] (u : V → ℝ)
    (hu : EqOn u 0 (frontier (Ω : Set V))) :
    ∃ v : SobolevEuclideanZero 3 1 2 Ω,
      SobolevMultiIndex.fn v.val =ᵐ[volume.restrict (Ω : Set V)] M.p2Interpolate u := by
  obtain ⟨v, hv⟩ := ((M.p2Interpolate_memSobolev u 2).memSobolevMultiIndex
    (b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis)).exists_sobolevMultiIndex
  exact ⟨⟨v, SobolevEuclideanZero.mem_of_continuousOn_closure_of_eqOn_frontier
    ENNReal.ofNat_ne_top v hv (M.p2Interpolate_continuousOn u)
      (M.p2Interpolate_eqOn_frontier u hu)⟩, hv⟩

open SobolevMultiIndex

/-- Extend free nodal coefficients by zero outside their node set. -/
def tetraNodalDataL (S : Set V) : (S → ℝ) →ₗ[ℝ] (V → ℝ) := by
  classical
  refine
    { toFun := fun a x => if hx : x ∈ S then a ⟨x, hx⟩ else 0
      map_add' := ?_
      map_smul' := ?_ }
  · intro a b
    funext x
    by_cases hx : x ∈ S <;> simp [hx]
  · intro r a
    funext x
    by_cases hx : x ∈ S <;> simp [hx]

/-- The extended data take their prescribed value at every free node. -/
theorem tetraNodalDataL_at (S : Set V) (a : S → ℝ) (x : S) :
    tetraNodalDataL S a x = a x := by
  classical
  simp [tetraNodalDataL, x.property]

/-- The extended data vanish on sets disjoint from the free nodes. -/
theorem tetraNodalDataL_eqOn_zero {S F : Set V} (h : Disjoint S F) (a : S → ℝ) :
    EqOn (tetraNodalDataL S a) 0 F := by
  classical
  intro x hx
  have hn : x ∉ S := fun hs => Set.disjoint_left.1 h hs hx
  simp [tetraNodalDataL, hn]

private def tetraNodalReconstructionL {Ω : Opens V} {I J : Type*} [Fintype J]
    (M : PoissonTetrahedralMesh Ω I) (node : J → Fin 3 → ℝ)
    (shape : J → MvPolynomial (Fin 3) ℝ) : (V → ℝ) →ₗ[ℝ] (V → ℝ) where
  toFun u := M.partition.glue
    (fun i => poissonTetrahedronNodalInterpolate node shape (M.linear i) (M.origin i) u)
  map_add' u v := by
    funext x
    simp only [AffineCellPartition.glue, Pi.add_apply]
    split
    · simp only [poissonTetrahedronNodalInterpolate, nodalInterp_apply, Pi.add_apply,
        smul_add, Finset.sum_add_distrib]
    · rw [add_zero]
  map_smul' r u := by
    funext x
    simp only [AffineCellPartition.glue, Pi.smul_apply, RingHom.id_apply]
    split
    · simp only [poissonTetrahedronNodalInterpolate, nodalInterp_apply, Pi.smul_apply,
        smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    · exact (smul_zero r).symm

/-- The full physical affine nodal interpolation as a linear map on nodal data. -/
def p1InterpolateL : (V → ℝ) →ₗ[ℝ] (V → ℝ) :=
  tetraNodalReconstructionL M SimplexLagrange.p1Node SimplexLagrange.bary

/-- The linear nodal operator evaluates to the existing fitted interpolant. -/
theorem p1InterpolateL_apply (u : V → ℝ) :
    M.p1InterpolateL u = M.p1Interpolate u := rfl

private def tetraNodalEnergyL {Ω : Opens V} {S : Set V} (F : (S → ℝ) →ₗ[ℝ] (V → ℝ))
    (h : ∀ a, ∃ w : SobolevEuclideanZero 3 1 2 Ω,
      fn w.val =ᵐ[volume.restrict (Ω : Set V)] F a) :
    (S → ℝ) →ₗ[ℝ] SobolevEuclideanZero 3 1 2 Ω where
  toFun a := (h a).choose
  map_add' a b := by
    apply Subtype.ext
    apply SobolevMultiIndex.ext_of_fn_ae_eq
    change fn ((h (a + b)).choose.val) =ᵐ[volume.restrict (Ω : Set V)]
      fn ((h a).choose.val + (h b).choose.val)
    have hab := (h (a + b)).choose_spec
    have he : F (a + b) =ᵐ[volume.restrict (Ω : Set V)] F a + F b :=
      Filter.EventuallyEq.of_eq (map_add F a b)
    exact hab.trans (he.trans ((fn_add _ _).trans ((h a).choose_spec.add (h b).choose_spec)).symm)
  map_smul' r a := by
    apply Subtype.ext
    apply SobolevMultiIndex.ext_of_fn_ae_eq
    change fn ((h (r • a)).choose.val) =ᵐ[volume.restrict (Ω : Set V)]
      fn (r • (h a).choose.val)
    have hra := (h (r • a)).choose_spec
    have he : F (r • a) =ᵐ[volume.restrict (Ω : Set V)] r • F a :=
      Filter.EventuallyEq.of_eq (map_smul F r a)
    exact hra.trans (he.trans ((fn_smul _ _).trans ((h a).choose_spec.const_smul r)).symm)

private theorem tetraNodalEnergyL_injective {Ω : Opens V} {S : Set V}
    (F : (S → ℝ) →ₗ[ℝ] (V → ℝ))
    (h : ∀ a, ∃ w : SobolevEuclideanZero 3 1 2 Ω,
      fn w.val =ᵐ[volume.restrict (Ω : Set V)] F a)
    (hcont : ∀ a, ContinuousOn (F a) (closure (Ω : Set V)))
    (hS : S ⊆ closure (Ω : Set V)) (hval : ∀ a (x : S), F a x = a x) :
    Function.Injective (tetraNodalEnergyL F h) := by
  intro a b he
  have hw : (h a).choose = (h b).choose := he
  have ha := (h a).choose_spec
  rw [hw] at ha
  have hb := (h b).choose_spec
  have hc := (hcont a).eqOn_closure_of_ae_eq Ω.isOpen (hcont b) (ha.symm.trans hb)
  funext x
  exact (hval a x).symm.trans ((hc (hS x.property)).trans (hval b x))

/-- The physical nodes of a tetrahedral mesh for a specified reference node family. -/
def nodes {J : Type*} (node : J → Fin 3 → ℝ) : Set V :=
  Set.range fun ia : I × J => M.linear ia.1 (WithLp.toLp 2 (node ia.2)) + M.origin ia.1

/-- Physical nodes from reference nodes in the simplex lie in the closed domain. -/
theorem nodes_subset_closure {J : Type*} {node : J → Fin 3 → ℝ}
    (hnode : ∀ a, node a ∈ SimplexLagrange.referenceSimplex 3) :
    M.nodes node ⊆ closure (Ω : Set V) := by
  rintro x ⟨⟨i, a⟩, rfl⟩
  apply closure_mono (SetLike.coe_subset_coe.2 (M.cell_le i))
  apply (mem_poissonAffineTetrahedron_closure (M.linear i) (M.origin i) _).2
  rw [add_sub_cancel_right, ContinuousLinearEquiv.symm_apply_apply]
  exact poissonTetrahedronReferencePoint_mem_closure (hnode a)

/-- The free physical nodes are those outside the prescribed homogeneous boundary. -/
def freeNodes {J : Type*} (node : J → Fin 3 → ℝ) : Set V :=
  M.nodes node \ frontier (Ω : Set V)

private theorem freeNodes_disjoint_frontier {J : Type*} (node : J → Fin 3 → ℝ) :
    Disjoint (M.freeNodes node) (frontier (Ω : Set V)) :=
  Set.disjoint_left.2 fun _ hx hy => hx.2 hy

/-- On a finite mesh with finitely many reference nodes the free nodes are finite. -/
theorem finite_freeNodes {J : Type*} [Finite J] [Finite I] (node : J → Fin 3 → ℝ) :
    (M.freeNodes node).Finite :=
  (Set.finite_range (fun ia : I × J => M.linear ia.1 (WithLp.toLp 2 (node ia.2)) +
    M.origin ia.1)).subset Set.sdiff_subset

/-- The assembled linear function takes its prescribed value at every physical vertex. -/
theorem p1Interpolate_node_value (u : V → ℝ) {x : V}
    (hx : x ∈ M.nodes SimplexLagrange.p1Node) : M.p1Interpolate u x = u x := by
  rcases hx with ⟨⟨i, a⟩, rfl⟩
  let T := M.linear i
  let c := M.origin i
  let x := poissonTetrahedronVertex T c a
  have hcl : x ∈ closure (M.partition.cell i : Set V) := by
    apply (mem_poissonAffineTetrahedron_closure T c x).2
    change T.symm (T (WithLp.toLp 2 (SimplexLagrange.p1Node a)) + c - c) ∈ _
    rw [add_sub_cancel_right, ContinuousLinearEquiv.symm_apply_apply]
    exact poissonTetrahedronReferencePoint_mem_closure (SimplexLagrange.p1Node_mem a)
  exact (M.p1Interpolate_eqOn u i hcl).trans (tetraP1_eval_nodes T c u a)

/-- The assembled quadratic function takes its prescribed value at every physical node. -/
theorem p2Interpolate_node_value (u : V → ℝ) {x : V}
    (hx : x ∈ M.nodes SimplexLagrange.p2Node) : M.p2Interpolate u x = u x := by
  rcases hx with ⟨⟨i, a⟩, rfl⟩
  let T := M.linear i
  let c := M.origin i
  let x := T (WithLp.toLp 2 (SimplexLagrange.p2Node a)) + c
  have hcl : x ∈ closure (M.partition.cell i : Set V) := by
    apply (mem_poissonAffineTetrahedron_closure T c x).2
    dsimp only [x]
    rw [add_sub_cancel_right, ContinuousLinearEquiv.symm_apply_apply]
    exact poissonTetrahedronReferencePoint_mem_closure (SimplexLagrange.p2Node_mem a)
  exact (M.p2Interpolate_eqOn u i hcl).trans (tetraP2_eval_nodes T c u a)

local notation "N₁" => M.freeNodes SimplexLagrange.p1Node
local notation "N₂" => M.freeNodes SimplexLagrange.p2Node

private def p1FreeFunctionL : (N₁ → ℝ) →ₗ[ℝ] (V → ℝ) :=
  (tetraNodalReconstructionL M SimplexLagrange.p1Node SimplexLagrange.bary).comp
    (tetraNodalDataL N₁)

private def p2FreeFunctionL : (N₂ → ℝ) →ₗ[ℝ] (V → ℝ) :=
  (tetraNodalReconstructionL M SimplexLagrange.p2Node SimplexLagrange.p2Shape).comp
    (tetraNodalDataL N₂)

private theorem p1FreeFunctionL_lift [Finite I] (a : N₁ → ℝ) :
    ∃ w : SobolevEuclideanZero 3 1 2 Ω,
      fn w.val =ᵐ[volume.restrict (Ω : Set V)] M.p1FreeFunctionL a :=
  M.p1Interpolate_exists_mem_zero (tetraNodalDataL N₁ a)
    (tetraNodalDataL_eqOn_zero (M.freeNodes_disjoint_frontier _) a)

private theorem p2FreeFunctionL_lift [Finite I] (a : N₂ → ℝ) :
    ∃ w : SobolevEuclideanZero 3 1 2 Ω,
      fn w.val =ᵐ[volume.restrict (Ω : Set V)] M.p2FreeFunctionL a :=
  M.p2Interpolate_exists_mem_zero (tetraNodalDataL N₂ a)
    (tetraNodalDataL_eqOn_zero (M.freeNodes_disjoint_frontier _) a)

/-- Assembly from free vertex values into the homogeneous energy space. -/
def p1FreeExpansion [Finite I] : (N₁ → ℝ) →ₗ[ℝ] SobolevEuclideanZero 3 1 2 Ω :=
  tetraNodalEnergyL M.p1FreeFunctionL M.p1FreeFunctionL_lift

/-- Assembly from free vertex and midpoint values into the homogeneous energy space. -/
def p2FreeExpansion [Finite I] : (N₂ → ℝ) →ₗ[ℝ] SobolevEuclideanZero 3 1 2 Ω :=
  tetraNodalEnergyL M.p2FreeFunctionL M.p2FreeFunctionL_lift

private theorem p1FreeExpansion_injective [Finite I] : Function.Injective M.p1FreeExpansion := by
  apply tetraNodalEnergyL_injective M.p1FreeFunctionL M.p1FreeFunctionL_lift
    (fun a => M.p1Interpolate_continuousOn (tetraNodalDataL N₁ a))
    (Set.sdiff_subset.trans (M.nodes_subset_closure SimplexLagrange.p1Node_mem))
  intro a x
  exact (M.p1Interpolate_node_value (tetraNodalDataL N₁ a) x.property.1).trans
    (tetraNodalDataL_at N₁ a x)

/-- The homogeneous quadratic expansion determines every free nodal value. -/
theorem p2FreeExpansion_injective [Finite I] : Function.Injective M.p2FreeExpansion := by
  apply tetraNodalEnergyL_injective M.p2FreeFunctionL M.p2FreeFunctionL_lift
    (fun a => M.p2Interpolate_continuousOn (tetraNodalDataL N₂ a))
    (Set.sdiff_subset.trans (M.nodes_subset_closure SimplexLagrange.p2Node_mem))
  intro a x
  exact (M.p2Interpolate_node_value (tetraNodalDataL N₂ a) x.property.1).trans
    (tetraNodalDataL_at N₂ a x)

/-- The homogeneous conforming linear finite element space. -/
def p1NodalSpace [Finite I] : Submodule ℝ (SobolevEuclideanZero 3 1 2 Ω) :=
  LinearMap.range M.p1FreeExpansion

/-- The homogeneous conforming quadratic finite element space. -/
def p2NodalSpace [Finite I] : Submodule ℝ (SobolevEuclideanZero 3 1 2 Ω) :=
  LinearMap.range M.p2FreeExpansion

/-- The free vertex basis of the homogeneous linear finite element space. -/
def p1NodalBasis [Finite I] : Module.Basis N₁ ℝ M.p1NodalSpace := by
  classical
  letI := (M.finite_freeNodes SimplexLagrange.p1Node).fintype
  exact (Pi.basisFun ℝ N₁).map
    (LinearEquiv.ofInjective M.p1FreeExpansion M.p1FreeExpansion_injective)

/-- The free vertex and midpoint basis of the homogeneous quadratic finite element space. -/
def p2NodalBasis [Finite I] : Module.Basis N₂ ℝ M.p2NodalSpace := by
  classical
  letI := (M.finite_freeNodes SimplexLagrange.p2Node).fintype
  exact (Pi.basisFun ℝ N₂).map
    (LinearEquiv.ofInjective M.p2FreeExpansion M.p2FreeExpansion_injective)

/-- Linear nodal interpolation reproduces constants on the closed mesh. -/
theorem p1Interpolate_const (r : ℝ) :
    EqOn (M.p1Interpolate (fun _ => r)) (fun _ => r) (closure (Ω : Set V)) := by
  intro x hx
  rw [M.closure_eq, Set.mem_iUnion] at hx
  obtain ⟨i, hi⟩ := hx
  rw [M.p1Interpolate_eqOn (fun _ => r) i hi]
  change (∑ a : Fin 4, eval (fun j => (M.linear i).symm (x - M.origin i) j)
    (SimplexLagrange.bary a) • r) = r
  rw [← Finset.sum_smul, SimplexLagrange.sum_bary, one_smul]

/-- Quadratic nodal interpolation reproduces constants on the closed mesh. -/
theorem p2Interpolate_const (r : ℝ) :
    EqOn (M.p2Interpolate (fun _ => r)) (fun _ => r) (closure (Ω : Set V)) := by
  intro x hx
  rw [M.closure_eq, Set.mem_iUnion] at hx
  obtain ⟨i, hi⟩ := hx
  rw [M.p2Interpolate_eqOn (fun _ => r) i hi]
  change (∑ a : SimplexLagrange.P2Index 3, eval (fun j => (M.linear i).symm (x - M.origin i) j)
    (SimplexLagrange.p2Shape a) • r) = r
  rw [← Finset.sum_smul, SimplexLagrange.sum_p2Shape, one_smul]

/-- The closed cell patch of a physical node consists of the cells
which use that node in their local interpolation family. -/
def nodalPatch {J : Type*} (node : J → Fin 3 → ℝ) (z : V) : Set V :=
  ⋃ i ∈ {i | ∃ a, M.linear i (WithLp.toLp 2 (node a)) + M.origin i = z},
    closure (M.partition.cell i : Set V)

private theorem tetraNodalReconstructionL_support {J : Type*} [Fintype J]
    (node : J → Fin 3 → ℝ) (shape : J → MvPolynomial (Fin 3) ℝ)
    (u : V → ℝ) (z : V) (hu : ∀ x, x ≠ z → u x = 0) :
    Function.support (tetraNodalReconstructionL M node shape u) ⊆ M.nodalPatch node z := by
  classical
  intro x hx
  by_contra hn
  apply hx
  change M.partition.glue
    (fun i => poissonTetrahedronNodalInterpolate node shape (M.linear i) (M.origin i) u) x = 0
  unfold AffineCellPartition.glue
  split
  · rename_i h
    let i := h.choose
    change (∑ a : J, eval (fun j => (M.linear i).symm (x - M.origin i) j) (shape a) •
      u (M.linear i (WithLp.toLp 2 (node a)) + M.origin i)) = 0
    refine Finset.sum_eq_zero fun a _ => ?_
    have hne : M.linear i (WithLp.toLp 2 (node a)) + M.origin i ≠ z := by
      intro he
      exact hn (Set.mem_iUnion.2 ⟨i, Set.mem_iUnion.2 ⟨⟨a, he⟩, h.choose_spec⟩⟩)
    rw [hu _ hne, smul_zero]
  · rfl

private theorem tetraNodalDataL_single_zero {S : Set V} (z : S)
    (x : V) (hx : x ≠ (z : V)) :
    tetraNodalDataL S (by classical exact Pi.single z (1 : ℝ)) x = 0 := by
  classical
  by_cases h : x ∈ S
  · have he : (⟨x, h⟩ : S) ≠ z := fun he => hx (congrArg Subtype.val he)
    simp [tetraNodalDataL, h, Pi.single_eq_of_ne he]
  · simp [tetraNodalDataL, h]

/-- The physical linear hat at a free vertex. -/
def p1NodalHat (a : N₁) : V → ℝ := by
  classical
  exact M.p1FreeFunctionL (Pi.single a 1)

/-- The physical linear hat is continuous on the closed domain. -/
theorem p1NodalHat_continuousOn [Finite I] (a : N₁) :
    ContinuousOn (M.p1NodalHat a) (closure (Ω : Set V)) := by
  unfold p1NodalHat
  exact M.p1Interpolate_continuousOn _

/-- The physical quadratic hat at a free vertex or edge midpoint. -/
def p2NodalHat (a : N₂) : V → ℝ := by
  classical
  exact M.p2FreeFunctionL (Pi.single a 1)

/-- The support of the linear nodal hat is contained in its closed vertex patch. -/
theorem p1NodalHat_support (a : N₁) :
    Function.support (M.p1NodalHat a) ⊆ M.nodalPatch SimplexLagrange.p1Node a := by
  classical
  exact M.tetraNodalReconstructionL_support SimplexLagrange.p1Node SimplexLagrange.bary
    (tetraNodalDataL N₁ (Pi.single a 1)) a (tetraNodalDataL_single_zero a)

/-- The support of the quadratic nodal hat is contained in its closed node patch. -/
theorem p2NodalHat_support (a : N₂) :
    Function.support (M.p2NodalHat a) ⊆ M.nodalPatch SimplexLagrange.p2Node a := by
  classical
  exact M.tetraNodalReconstructionL_support SimplexLagrange.p2Node SimplexLagrange.p2Shape
    (tetraNodalDataL N₂ (Pi.single a 1)) a (tetraNodalDataL_single_zero a)

/-- The homogeneous linear expansion has the interpolated
zero-extended data as representative. -/
theorem p1FreeExpansion_ae_eq [Finite I] (a : N₁ → ℝ) :
    fn (M.p1FreeExpansion a).val =ᵐ[volume.restrict (Ω : Set V)]
      M.p1Interpolate (tetraNodalDataL N₁ a) :=
  (M.p1FreeFunctionL_lift a).choose_spec

/-- The linear basis expands the coefficient vector supported on a single vertex node. -/
theorem p1NodalBasis_apply [Finite I] [DecidableEq N₁] (a : N₁) :
    (M.p1NodalBasis a).val = M.p1FreeExpansion (Pi.single a 1) := by
  let _ := (M.finite_freeNodes SimplexLagrange.p1Node).fintype
  change M.p1FreeExpansion (Pi.basisFun ℝ N₁ a) = _
  rw [Pi.basisFun_apply]

/-- The linear Sobolev basis vector has its physical nodal hat as representative. -/
theorem p1NodalBasis_ae_eq [Finite I] (a : N₁) :
    fn (M.p1NodalBasis a).val.val =ᵐ[volume.restrict (Ω : Set V)] M.p1NodalHat a := by
  classical
  rw [M.p1NodalBasis_apply]
  exact (M.p1FreeFunctionL_lift (Pi.single a 1)).choose_spec

/-- The homogeneous quadratic expansion has the interpolated
zero-extended data as representative. -/
theorem p2FreeExpansion_ae_eq [Finite I] (a : N₂ → ℝ) :
    fn (M.p2FreeExpansion a).val =ᵐ[volume.restrict (Ω : Set V)]
      M.p2Interpolate (tetraNodalDataL N₂ a) :=
  (M.p2FreeFunctionL_lift a).choose_spec

/-- The quadratic basis expands the coefficient vector at a single
free vertex or midpoint node. -/
theorem p2NodalBasis_apply [Finite I] [DecidableEq N₂] (a : N₂) :
    (M.p2NodalBasis a).val = M.p2FreeExpansion (Pi.single a 1) := by
  let _ := (M.finite_freeNodes SimplexLagrange.p2Node).fintype
  change M.p2FreeExpansion (Pi.basisFun ℝ N₂ a) = _
  rw [Pi.basisFun_apply]

/-- The quadratic Sobolev basis vector has its physical nodal hat as representative. -/
theorem p2NodalBasis_ae_eq [Finite I] (a : N₂) :
    fn (M.p2NodalBasis a).val.val =ᵐ[volume.restrict (Ω : Set V)] M.p2NodalHat a := by
  classical
  rw [M.p2NodalBasis_apply]
  exact (M.p2FreeFunctionL_lift (Pi.single a 1)).choose_spec

/-- The conforming linear and quadratic homogeneous spaces of the same mesh. -/
def _root_.ElmanSilvesterWathen.Chapter01.globalTetrahedralNodalSpaces [Finite I] :
    Submodule ℝ (SobolevEuclideanZero 3 1 2 Ω) ×
      Submodule ℝ (SobolevEuclideanZero 3 1 2 Ω) :=
  (M.p1NodalSpace, M.p2NodalSpace)

/-- Global face-to-face tetrahedral assembly gives the conforming linear and
quadratic nodal spaces with homogeneous boundary values. Their free nodes
supply bases, their full interpolants reproduce constants, and their basis
functions are supported on the corresponding closed node patches. -/
theorem globalTetrahedralNodalSpaces_properties [Finite I] :
    (∃ basis : Module.Basis N₁ ℝ M.p1NodalSpace, ∀ a,
      fn (basis a).val.val =ᵐ[volume.restrict (Ω : Set V)] M.p1NodalHat a ∧
        Function.support (M.p1NodalHat a) ⊆ M.nodalPatch SimplexLagrange.p1Node a) ∧
    (∃ basis : Module.Basis N₂ ℝ M.p2NodalSpace, ∀ a,
      fn (basis a).val.val =ᵐ[volume.restrict (Ω : Set V)] M.p2NodalHat a ∧
        Function.support (M.p2NodalHat a) ⊆ M.nodalPatch SimplexLagrange.p2Node a) ∧
    (∀ r, EqOn (M.p1Interpolate (fun _ => r)) (fun _ => r) (closure (Ω : Set V))) ∧
    (∀ r, EqOn (M.p2Interpolate (fun _ => r)) (fun _ => r) (closure (Ω : Set V))) :=
  ⟨⟨M.p1NodalBasis, fun a => ⟨M.p1NodalBasis_ae_eq a, M.p1NodalHat_support a⟩⟩,
    ⟨M.p2NodalBasis, fun a => ⟨M.p2NodalBasis_ae_eq a, M.p2NodalHat_support a⟩⟩,
    M.p1Interpolate_const, M.p2Interpolate_const⟩

end PoissonTetrahedralMesh

end
end ElmanSilvesterWathen.Chapter01
