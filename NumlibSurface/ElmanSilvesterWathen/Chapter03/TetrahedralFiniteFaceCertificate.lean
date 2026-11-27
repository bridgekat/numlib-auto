/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter01.TetrahedralMeshGeometry

/-! # Finite vertex certificates for physical tetrahedral face incidence -/

namespace ElmanSilvesterWathen.Chapter03

open Approximation Chapter01 EuclideanSpace MvPolynomial Set

noncomputable section

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "K[" T "," c "]" => (poissonAffineTetrahedron T c : Set V)
local notation "v[" T "," c "," a "]" => poissonTetrahedronVertex T c a

/-- The barycentric coordinate of a point in a physical affine chart. -/
def tetrahedralAffineWeight (T : V ≃L[ℝ] V) (c x : V) (a : Fin 4) : ℝ :=
  eval (fun k => T.symm (x - c) k) (SimplexLagrange.bary a)

local notation "w[" T "," c "," x "," a "]" => tetrahedralAffineWeight T c x a

theorem tetrahedralAffineWeight_zero (T : V ≃L[ℝ] V) (c x : V) :
    w[T,c,x,0] = 1 - (T.symm (x - c) 0 + T.symm (x - c) 1 + T.symm (x - c) 2) := by
  change eval (fun k => T.symm (x - c) k) (1 - ∑ k : Fin 3, X k) = _
  simp only [Fin.sum_univ_three, map_sub, map_one, map_add, eval_X]

theorem tetrahedralAffineWeight_succ (T : V ≃L[ℝ] V) (c x : V) (a : Fin 3) :
    w[T,c,x,a.succ] = T.symm (x - c) a := by
  change eval (fun k => T.symm (x - c) k) (X a) = _
  rw [eval_X]

/-- Closed physical tetrahedra are characterized by nonnegative weights. -/
theorem mem_closedTetrahedron_iff_affineWeight (T : V ≃L[ℝ] V) (c x : V) :
    x ∈ closure K[T,c] ↔ ∀ a, 0 ≤ w[T,c,x,a] := by
  rw [mem_poissonAffineTetrahedron_closure, mem_closure_referenceTetrahedron_iff]
  constructor
  · rintro ⟨hcoord, hsum⟩ a
    refine Fin.cases ?_ (fun j => ?_) a
    · rw [tetrahedralAffineWeight_zero]
      exact sub_nonneg.mpr hsum
    · rw [tetrahedralAffineWeight_succ]
      exact hcoord j
  · intro h
    exact ⟨fun j => (tetrahedralAffineWeight_succ T c x j) ▸ h j.succ,
      sub_nonneg.mp ((tetrahedralAffineWeight_zero T c x) ▸ h 0)⟩

/-- Open physical tetrahedra are characterized by strictly positive weights. -/
theorem mem_openTetrahedron_iff_affineWeight (T : V ≃L[ℝ] V) (c x : V) :
    x ∈ K[T,c] ↔ ∀ a, 0 < w[T,c,x,a] := by
  change T.symm x + -(T.symm c) ∈ referenceTetrahedron ↔ _
  rw [← map_neg, ← map_add, ← sub_eq_add_neg, mem_referenceTetrahedron]
  constructor
  · rintro ⟨hcoord, hsum⟩ a
    refine Fin.cases ?_ (fun j => ?_) a
    · rw [tetrahedralAffineWeight_zero]
      exact sub_pos.mpr hsum
    · rw [tetrahedralAffineWeight_succ]
      exact hcoord j
  · intro h
    exact ⟨fun j => (tetrahedralAffineWeight_succ T c x j) ▸ h j.succ,
      sub_pos.mp ((tetrahedralAffineWeight_zero T c x) ▸ h 0)⟩

/-- A closed face is specified by the vanishing of the omitted weights. -/
theorem mem_tetrahedronFace_iff_affineWeight (T : V ≃L[ℝ] V) (c x : V) (s : Finset (Fin 4)) :
    x ∈ poissonTetrahedronFace T c s ↔ x ∈ closure K[T,c] ∧ ∀ a ∉ s, w[T,c,x,a] = 0 := by
  change ((∀ a, 0 ≤ w[T,c,x,a]) ∧ ∀ a ∉ s, w[T,c,x,a] = 0) ↔ _
  rw [← mem_closedTetrahedron_iff_affineWeight]

/-- A physical tetrahedron vertex belongs to the closure of its cell. -/
theorem tetrahedralAffine_vertex_mem_closure (T : V ≃L[ℝ] V) (c : V) (a : Fin 4) :
    v[T,c,a] ∈ closure K[T,c] := by
  apply (mem_poissonAffineTetrahedron_closure T c _).2
  rw [poissonTetrahedronVertex, add_sub_cancel_right, ContinuousLinearEquiv.symm_apply_apply]
  exact poissonTetrahedronReferencePoint_mem_closure (SimplexLagrange.p1Node_mem a)

/-- The physical chart weights sum to one, including outside the cell. -/
theorem tetrahedralAffine_weight_sum (T : V ≃L[ℝ] V) (c x : V) :
    ∑ a : Fin 4, w[T,c,x,a] = 1 :=
  SimplexLagrange.sum_bary _

private theorem sum_weight_vertices (T : V ≃L[ℝ] V) (c x : V) :
    ∑ a : Fin 4, w[T,c,x,a] • v[T,c,a] = x := by
  let y := T.symm (x - c)
  have hy : (∑ a : Fin 4, w[T,c,x,a] •
      (WithLp.toLp 2 (SimplexLagrange.p1Node a) : V)) = y := by
    ext k
    simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul,
      tetrahedralAffineWeight, SimplexLagrange.p1Node, SimplexLagrange.point, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      SimplexLagrange.bary, Fin.cases_succ, eval_X]
    rfl
  simp only [poissonTetrahedronVertex, smul_add, Finset.sum_add_distrib, ← map_smul,
    ← _root_.map_sum T, ← Finset.sum_smul, tetrahedralAffine_weight_sum, one_smul, hy]
  exact (congrArg (· + c) (T.apply_symm_apply _)).trans (sub_add_cancel _ _)

/-- Each affine scalar is its barycentric linear combination of vertex values. -/
theorem tetrahedralAffine_weighted_affine (T : V ≃L[ℝ] V) (c x : V)
    (L : V →ₗ[ℝ] ℝ) (d : ℝ) :
    ∑ a : Fin 4, w[T,c,x,a] * (L v[T,c,a] + d) = L x + d := by
  calc
    _ = L (∑ a : Fin 4, w[T,c,x,a] • v[T,c,a]) +
        (∑ a : Fin 4, w[T,c,x,a]) * d := by
      rw [Finset.sum_mul, _root_.map_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a _ => by rw [map_smul, smul_eq_mul, mul_add]
    _ = _ := by rw [sum_weight_vertices, tetrahedralAffine_weight_sum, one_mul]

private theorem weight_affine (T : V ≃L[ℝ] V) (c : V) (b : Fin 4) :
    ∃ L : V →ₗ[ℝ] ℝ, ∃ d : ℝ, ∀ x, w[T,c,x,b] = L x + d := by
  let P (a : Fin 3) : V →ₗ[ℝ] ℝ := (EuclideanSpace.proj a).toLinearMap.comp T.symm.toLinearMap
  refine Fin.cases ?_ (fun a => ?_) b
  · refine ⟨-(P 0 + P 1 + P 2), 1 + (P 0 c + P 1 c + P 2 c), fun x => ?_⟩
    rw [tetrahedralAffineWeight_zero]
    change 1 - (P 0 (x - c) + P 1 (x - c) + P 2 (x - c)) =
      -(P 0 x + P 1 x + P 2 x) + (1 + (P 0 c + P 1 c + P 2 c))
    simp only [map_sub]
    ring
  · refine ⟨P a, -P a c, fun x => ?_⟩
    rw [tetrahedralAffineWeight_succ]
    change P a (x - c) = _
    rw [map_sub, sub_eq_add_neg]

/-- Affine weights take the arithmetic mean at the physical midpoint. -/
theorem tetrahedralAffine_weight_midpoint (T : V ≃L[ℝ] V) (c x y : V) (a : Fin 4) :
    w[T,c,((1 / 2 : ℝ) • (x + y)),a] = (w[T,c,x,a] + w[T,c,y,a]) / 2 := by
  obtain ⟨L, d, he⟩ := weight_affine T c a
  simp only [he, map_smul, map_add, smul_eq_mul]
  ring

/-- At a physical vertex the weight is the corresponding Kronecker delta. -/
theorem tetrahedralAffine_weight_vertex (T : V ≃L[ℝ] V) (c : V) (a b : Fin 4) :
    w[T,c,v[T,c,a],b] = if b = a then 1 else 0 := by
  unfold tetrahedralAffineWeight
  rw [poissonTetrahedronVertex, add_sub_cancel_right, ContinuousLinearEquiv.symm_apply_apply]
  exact SimplexLagrange.eval_bary_p1Node b a

/-- A chart weight expands in the barycentric coordinates of any other affine chart. -/
theorem tetrahedralAffine_weighted_weight (T S : V ≃L[ℝ] V) (c d x : V) (b : Fin 4) :
    ∑ a : Fin 4, w[T,c,x,a] * w[S,d,v[T,c,a],b] = w[S,d,x,b] := by
  obtain ⟨L, k, he⟩ := weight_affine S d b
  simp only [he]
  exact tetrahedralAffine_weighted_affine T c x L k

private theorem vertex_in_other_of_pos_weight (T S : V ≃L[ℝ] V) (c d : V)
    (hsep : ∀ a, v[T,c,a] ∉ closure K[S,d] →
      ∃ b, w[S,d,v[T,c,a],b] < 0 ∧ ∀ k, w[S,d,v[T,c,k],b] ≤ 0)
    {x : V} (hx : x ∈ closure K[T,c]) (hy : x ∈ closure K[S,d])
    (a : Fin 4) (ha : 0 < w[T,c,x,a]) :
    v[T,c,a] ∈ closure K[S,d] := by
  by_contra hn
  obtain ⟨b, hneg, hnegAll⟩ := hsep a hn
  have hw := (mem_closedTetrahedron_iff_affineWeight T c x).1 hx
  have hf : (∑ k : Fin 4, w[T,c,x,k] * w[S,d,v[T,c,k],b]) < ∑ _ : Fin 4, (0 : ℝ) :=
    Finset.sum_lt_sum (fun k _ => mul_nonpos_of_nonneg_of_nonpos (hw k) (hnegAll k))
      ⟨a, Finset.mem_univ _, mul_neg_of_pos_of_neg ha hneg⟩
  rw [tetrahedralAffine_weighted_weight, Finset.sum_const_zero] at hf
  exact hf.not_ge ((mem_closedTetrahedron_iff_affineWeight S d x).1 hy b)

private theorem intersection_eq_face (T S : V ≃L[ℝ] V) (c d : V)
    [∀ a : Fin 4, Decidable (v[T,c,a] ∈ closure K[S,d])]
    (hsep : ∀ a, v[T,c,a] ∉ closure K[S,d] →
      ∃ b, w[S,d,v[T,c,a],b] < 0 ∧ ∀ k, w[S,d,v[T,c,k],b] ≤ 0) :
    let s := Finset.univ.filter (fun a : Fin 4 => v[T,c,a] ∈ closure K[S,d])
    closure K[T,c] ∩ closure K[S,d] = poissonTetrahedronFace T c s := by
  intro s
  ext x
  rw [mem_inter_iff, mem_tetrahedronFace_iff_affineWeight]
  have hs (a : Fin 4) : a ∈ s ↔ v[T,c,a] ∈ closure K[S,d] := by simp [s]
  constructor
  · rintro ⟨hx, hy⟩
    refine ⟨hx, fun a ha => le_antisymm ?_
      ((mem_closedTetrahedron_iff_affineWeight T c x).1 hx a)⟩
    exact not_lt.1 fun h => ha ((hs a).2 (vertex_in_other_of_pos_weight T S c d hsep hx hy a h))
  · rintro ⟨hx, hw⟩
    refine ⟨hx, (mem_closedTetrahedron_iff_affineWeight S d _).2 fun b => ?_⟩
    rw [← tetrahedralAffine_weighted_weight T S c d x b]
    refine Finset.sum_nonneg fun a _ => ?_
    by_cases ha : a ∈ s
    · exact mul_nonneg ((mem_closedTetrahedron_iff_affineWeight T c x).1 hx a)
        ((mem_closedTetrahedron_iff_affineWeight S d _).1 ((hs a).1 ha) b)
    · rw [hw a ha, zero_mul]

/-- A finite certificate for face-to-face incidence. Each excluded vertex
has a separating weight of the second cell that is nonpositive on the
whole first vertex set. Each common vertex belongs to both vertex sets. -/
theorem tetrahedralAffine_shared_faces_of_separating_vertices (T S : V ≃L[ℝ] V) (c d : V)
    (hsep : ∀ a, v[T,c,a] ∉ closure K[S,d] →
      ∃ b, w[S,d,v[T,c,a],b] < 0 ∧ ∀ k, w[S,d,v[T,c,k],b] ≤ 0)
    (hmatch : ∀ a, v[T,c,a] ∈ closure K[S,d] → ∃ b, v[S,d,b] = v[T,c,a])
    (hmatch' : ∀ b, v[S,d,b] ∈ closure K[T,c] → ∃ a, v[T,c,a] = v[S,d,b]) :
    ∃ s t : Finset (Fin 4),
      closure K[T,c] ∩ closure K[S,d] = poissonTetrahedronFace T c s ∧
      poissonTetrahedronVertex T c '' (s : Set (Fin 4)) =
        poissonTetrahedronVertex S d '' (t : Set (Fin 4)) := by
  classical
  let s := Finset.univ.filter (fun a : Fin 4 => v[T,c,a] ∈ closure K[S,d])
  let t := Finset.univ.filter (fun b : Fin 4 => v[S,d,b] ∈ closure K[T,c])
  refine ⟨s, t, intersection_eq_face T S c d hsep, ?_⟩
  apply Subset.antisymm
  · rintro _ ⟨a, ha, rfl⟩
    obtain ⟨b, hb⟩ := hmatch a (Finset.mem_filter.1 ha).2
    refine ⟨b, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, hb⟩
    rw [hb]
    exact tetrahedralAffine_vertex_mem_closure T c a
  · rintro _ ⟨b, hb, rfl⟩
    obtain ⟨a, ha⟩ := hmatch' b (Finset.mem_filter.1 hb).2
    refine ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, ha⟩
    rw [ha]
    exact tetrahedralAffine_vertex_mem_closure S d b

/-- If every weight has one sign on the other vertex set, the shared
face certificate needs only the exact matching of common vertices. -/
theorem tetrahedralAffine_shared_faces_of_vertex_certificate (T S : V ≃L[ℝ] V) (c d : V)
    (hsign : ∀ b, (∀ a, 0 ≤ w[S,d,v[T,c,a],b]) ∨ (∀ a, w[S,d,v[T,c,a],b] ≤ 0))
    (hmatch : ∀ a, v[T,c,a] ∈ closure K[S,d] → ∃ b, v[S,d,b] = v[T,c,a])
    (hmatch' : ∀ b, v[S,d,b] ∈ closure K[T,c] → ∃ a, v[T,c,a] = v[S,d,b]) :
    ∃ s t : Finset (Fin 4),
      closure K[T,c] ∩ closure K[S,d] = poissonTetrahedronFace T c s ∧
      poissonTetrahedronVertex T c '' (s : Set (Fin 4)) =
        poissonTetrahedronVertex S d '' (t : Set (Fin 4)) := by
  apply tetrahedralAffine_shared_faces_of_separating_vertices _ _ _ _ ?_ hmatch hmatch'
  intro a ha
  rw [mem_closedTetrahedron_iff_affineWeight] at ha
  obtain ⟨b, hb⟩ := not_forall.mp ha
  have hn := not_le.mp hb
  exact ⟨b, hn, (hsign b).resolve_left (fun h => hn.not_ge (h a))⟩

/-- A nonnegative affine function exposes a closed tetrahedral face at
each zero of the function in the closed cell. -/
theorem tetrahedralAffine_supporting_face (T : V ≃L[ℝ] V) (c x : V)
    (hx : x ∈ closure K[T,c]) (L : V →ₗ[ℝ] ℝ) (d : ℝ)
    (hpos : ∀ a : Fin 4, 0 ≤ L v[T,c,a] + d) (hzero : L x + d = 0) :
    ∃ s : Finset (Fin 4), x ∈ poissonTetrahedronFace T c s ∧
      ∀ y ∈ poissonTetrahedronFace T c s, L y + d = 0 := by
  classical
  let s := Finset.univ.filter (fun a : Fin 4 => L v[T,c,a] + d = 0)
  have hs (a : Fin 4) : a ∈ s ↔ L v[T,c,a] + d = 0 := by simp [s]
  refine ⟨s, (mem_tetrahedronFace_iff_affineWeight T c x s).2 ⟨hx, fun a ha => ?_⟩,
    fun y hy => ?_⟩
  · have hw := (mem_closedTetrahedron_iff_affineWeight T c x).1 hx
    have hv : 0 < L v[T,c,a] + d := lt_of_le_of_ne (hpos a) (fun h => ha ((hs a).2 h.symm))
    have ht : w[T,c,x,a] * (L v[T,c,a] + d) ≤ ∑ b : Fin 4, w[T,c,x,b] * (L v[T,c,b] + d) :=
      Finset.single_le_sum (fun b _ => mul_nonneg (hw b) (hpos b)) (Finset.mem_univ a)
    rw [tetrahedralAffine_weighted_affine, hzero] at ht
    exact le_antisymm (nonpos_of_mul_nonpos_left ht hv) (hw a)
  · have hw := ((mem_tetrahedronFace_iff_affineWeight T c y s).1 hy).2
    rw [← tetrahedralAffine_weighted_affine T c y L d]
    apply Finset.sum_eq_zero
    intro a _
    by_cases ha : a ∈ s
    · rw [(hs a).1 ha, mul_zero]
    · rw [hw a ha, zero_mul]

end
end ElmanSilvesterWathen.Chapter03
