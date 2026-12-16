/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Convex.Polyhedral.NormalCone
import Numlib.Analysis.Convex.Polyhedral.Piecewise
import Numlib.Analysis.Variational.Inequality.AffineKernel

/-!
# Polyhedral structure of affine variational inequalities

On a polyhedron, the graph of affine VI solutions over all constant shifts
is a finite union of polyhedra. A piece enforces the tight constraints at a
solution and places the negative affine field in the cone of the corresponding
normals. Linear projections and affine fibers give the range and solution sets.
-/

open Bornology ConvexAnalysis Set

namespace AffineVI

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {K : Set V} {A : V →ₗ[ℝ] V} {q : V}

private theorem normalCone_eq_hull_active {ι : Type*} [Finite ι]
    (a : ι → V) (b : ι → ℝ) {x : V} (hx : ∀ i, inner ℝ x (a i) ≤ b i) :
    normalCone (innerₗ V) {y | ∀ i, inner ℝ y (a i) ≤ b i} x =
      (PointedCone.hull ℝ (a '' {i | inner ℝ x (a i) = b i}) : Set V) := by
  let := Fintype.ofFinite ι
  have := FiniteDimensional.completeSpace ℝ V
  have : IsCompatiblePairing (innerₗ V).flip := by rw [flip_innerₗ]; infer_instance
  ext v
  constructor
  · intro hv
    obtain ⟨l, hl, rfl, hs⟩ := (mem_normalCone_halfspaces_iff
      (B := innerₗ V) (fun i => show (innerₗ V) x (a i) ≤ b i from hx i)).mp hv
    apply Submodule.sum_mem
    intro i _
    by_cases hi : inner ℝ x (a i) = b i
    · exact Submodule.smul_mem _ (⟨l i, hl i⟩ : Nonneg ℝ)
        (PointedCone.subset_hull (mem_image_of_mem _ hi))
    · have hz : l i = 0 :=
        (mul_eq_zero.mp (hs i)).resolve_right (sub_ne_zero.mpr (Ne.symm hi))
      rw [hz, zero_smul]
      exact (PointedCone.hull ℝ _).zero_mem
  · have hsub : PointedCone.hull ℝ (a '' {i | inner ℝ x (a i) = b i}) ≤
        normalPointedCone (innerₗ V) {y | ∀ i, inner ℝ y (a i) ≤ b i} x := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, hi, rfl⟩ y hy
      change inner ℝ x (a i) = b i at hi
      change inner ℝ (y - x) (a i) ≤ 0
      rw [inner_sub_left, hi, sub_nonpos]
      exact hy i
    exact fun hv => hsub hv

/-- For a polyhedral feasible set, the graph pairing each constant shift with the
solutions of the affine VI is piecewise polyhedral. -/
theorem piecewisePolyhedral_graph (hK : Polyhedral K) (A : V →ₗ[ℝ] V) :
    PiecewisePolyhedral
      {p : V × V | IsVariationalInequalitySolution (fun y => p.1 + A y) 0 0 K p.2} := by
  have := FiniteDimensional.completeSpace ℝ V
  classical
  obtain ⟨s, hs⟩ := hK
  let a (i : s) := (InnerProductSpace.toDual ℝ V).symm i.1.1.toContinuousLinearMap
  let b (i : s) := i.1.2
  have ha (i : s) (x : V) : inner ℝ x (a i) = i.1.1 x := by
    rw [real_inner_comm]
    exact InnerProductSpace.toDual_symm_apply
  have hK : Polyhedral K := ⟨s, hs⟩
  have heq : K = {x | ∀ i : s, inner ℝ x (a i) ≤ b i} := by
    rw [hs]
    ext x
    simp only [mem_ofPred_eq, ha, b, Subtype.forall]
  let C (I : Finset s) : Set V := (PointedCone.hull ℝ (a '' (I : Set s)) : Set V)
  let D (I : Finset s) := K ∩ ⋂ i ∈ I, {x | inner ℝ x (a i) = b i}
  let L : V × V →ₗ[ℝ] V := -(LinearMap.fst ℝ V V + A.comp (LinearMap.snd ℝ V V))
  let P (I : Finset s) := (LinearMap.snd ℝ V V) ⁻¹' D I ∩ L ⁻¹' C I
  have hC (I : Finset s) : Polyhedral (C I) := by
    have hfg : FinitelyGeneratedCone (C I) := ⟨I.image a, by simp [C]⟩
    exact hfg.polyhedralCone.polyhedral
  have hD (I : Finset s) : Polyhedral (D I) :=
    hK.inter (polyhedral_biInter
      (fun i => (polyhedral_singleton (b i)).comap ((innerₗ V).flip (a i))) I)
  have hP (I : Finset s) : Polyhedral (P I) :=
    ((hD I).comap _).inter ((hC I).comap L)
  have hGraph :
      {p : V × V | IsVariationalInequalitySolution (fun y => p.1 + A y) 0 0 K p.2} =
        ⋃ I : Finset s, P I := by
    ext p
    rw [mem_ofPred_eq, isVariationalInequalitySolution_zero_zero_iff_neg_mem_normalCone]
    simp only [mem_iUnion, P, mem_inter_iff, mem_preimage, LinearMap.snd_apply,
      D, mem_iInter, mem_ofPred_eq, L, LinearMap.neg_apply, LinearMap.add_apply,
      LinearMap.fst_apply, LinearMap.comp_apply]
    constructor
    · rintro ⟨hx, hv⟩
      let I := Finset.univ.filter (fun i : s => inner ℝ p.2 (a i) = b i)
      have hI : (I : Set s) = {i | inner ℝ p.2 (a i) = b i} := by ext i; simp [I]
      have hx' : ∀ i : s, inner ℝ p.2 (a i) ≤ b i := by rwa [heq] at hx
      have hv' : -(p.1 + A p.2) ∈ C I := by
        rw [heq, normalCone_eq_hull_active a b hx'] at hv
        simpa only [C, hI] using hv
      exact ⟨I, ⟨hx, fun i hi => show i ∈ _ from hI ▸ (show i ∈ (I : Set s) from hi)⟩, hv'⟩
    · rintro ⟨I, ⟨hx, hactive⟩, hv⟩
      refine ⟨hx, ?_⟩
      have hx' : ∀ i : s, inner ℝ p.2 (a i) ≤ b i := by rwa [heq] at hx
      rw [heq, normalCone_eq_hull_active a b hx']
      exact Submodule.span_mono (image_mono fun i hi => hactive i hi) hv
  rw [hGraph]
  exact piecewisePolyhedral_iUnion hP

/-- Every solution set of an affine VI on a polyhedron is piecewise polyhedral. -/
theorem piecewisePolyhedral_solutions (hK : Polyhedral K) (q : V) (A : V →ₗ[ℝ] V) :
    PiecewisePolyhedral {x | IsVariationalInequalitySolution (fun y => q + A y) 0 0 K x} := by
  have h := (piecewisePolyhedral_graph hK A).comap_affine (LinearMap.inr ℝ V V) (q, 0)
  simpa only [preimage_ofPred_eq, Prod.fst_add, Prod.snd_add, LinearMap.inr_apply,
    add_zero, zero_add] using h

/-- The range of a polyhedral affine VI is piecewise polyhedral. -/
theorem piecewisePolyhedral_range (hK : Polyhedral K) (A : V →ₗ[ℝ] V) :
    PiecewisePolyhedral (range K A) := by
  have h := (piecewisePolyhedral_graph hK A).image (LinearMap.fst ℝ V V)
  have heq : (LinearMap.fst ℝ V V) ''
      {p : V × V | IsVariationalInequalitySolution (fun y => p.1 + A y) 0 0 K p.2} =
      range K A := by
    ext q
    exact ⟨fun ⟨⟨_, x⟩, hx, rfl⟩ => ⟨x, hx⟩, fun ⟨x, hx⟩ => ⟨(q, x), hx, rfl⟩⟩
  rwa [heq] at h

/-- The affine VI on a polyhedron has bounded solutions if and only if it has no
solution ray with a nonzero direction. -/
theorem isBounded_solutions_iff_no_nonzero_ray (hK : Polyhedral K) (q : V) (A : V →ₗ[ℝ] V) :
    let S := {x | IsVariationalInequalitySolution (fun y => q + A y) 0 0 K x}
    IsBounded S ↔ ∀ d ∈ rayDirections S, d = 0 := by
  dsimp only
  set S := {x | IsVariationalInequalitySolution (fun y => q + A y) 0 0 K x} with hS
  obtain ⟨n, C, hC, hSC⟩ := piecewisePolyhedral_solutions hK q A
  have hSC' : S = ⋃ i, C i := hS.trans hSC
  constructor
  · intro h d hd
    obtain ⟨x, hx⟩ := hd
    obtain ⟨r, hr⟩ := h.subset_closedBall (0 : V)
    by_contra hn
    have hnorm := norm_pos_iff.mpr hn
    let t := (max 0 (r + ‖x‖) + 1) / ‖d‖
    have ht : 0 ≤ t := by dsimp only [t]; positivity
    have hball := mem_closedBall_zero_iff.mp (hr (hx t ht))
    have htriangle := norm_sub_le (x + t • d) x
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht] at htriangle
    have htprod : t * ‖d‖ = max 0 (r + ‖x‖) + 1 := div_mul_cancel₀ _ hnorm.ne'
    linarith only [hball, htriangle, htprod, le_max_right 0 (r + ‖x‖)]
  · intro hray
    suffices h : ∀ i, IsBounded (C i) by
      rw [hSC']
      exact isBounded_iUnion.mpr h
    intro i
    by_contra hb
    have hne : (C i).Nonempty := by
      by_contra h
      exact hb (by simp [not_nonempty_iff_eq_empty.mp h])
    obtain ⟨d, hd, hd₀⟩ := exists_ne_zero_mem_recessionCone_of_not_isBounded
      (hC i).convex (hC i).isClosed hne hb
    obtain ⟨x, hx⟩ := hne
    exact hd₀ (hray d ⟨x, fun t ht => hSC'.symm ▸ mem_iUnion.mpr ⟨i, hd x hx t ht⟩⟩)

end AffineVI
