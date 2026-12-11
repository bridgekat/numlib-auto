/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Convex.Polyhedral.ConeDual
import Numlib.Analysis.Variational.Inequality.Complementarity
import NumlibSurface.Texts.FacchineiPang.Chapter06.Section04.QuadraticGapBound

/-!
# A global gap estimate for affine complementarity

Separate distances to the primal and dual cones control the distance
to the feasible set of the associated quadratic program.
-/

open Set Metric ConvexAnalysis

namespace FacchineiPang.Chapter06

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private theorem distance_affine_inter {K D : Set E} (hK : Polyhedral K) (hD : Polyhedral D)
    (A : E →ₗ[ℝ] E) (q : E) (hne : (K ∩ (fun x => q + A x) ⁻¹' D).Nonempty) :
    ∃ C ≥ (1 : ℝ), ∀ x,
      infDist x (K ∩ (fun x => q + A x) ⁻¹' D) ≤ C * (infDist x K + infDist (q + A x) D) := by
  obtain ⟨m, a, b, hkeq⟩ := hK.exists_inner_halfspaces
  obtain ⟨n, c, d, hdeq⟩ := hD.exists_inner_halfspaces
  let a' : Fin m ⊕ Fin n → E := Sum.elim a (fun i => A.adjoint (c i))
  let b' : Fin m ⊕ Fin n → ℝ := Sum.elim b (fun i => d i - inner ℝ q (c i))
  let S := K ∩ (fun x => q + A x) ⁻¹' D
  have he : S = {x | ∀ i, inner ℝ x (a' i) ≤ b' i} := by
    ext x
    simp only [S, hkeq, hdeq, mem_inter_iff, mem_preimage, mem_ofPred_eq, Sum.forall,
      a', b', Sum.elim_inl, Sum.elim_inr, A.adjoint_inner_right, inner_add_left]
    refine and_congr_right fun _ => forall_congr' fun i => ?_
    constructor <;> intro h <;> linarith only [h]
  obtain ⟨u, hu⟩ := hne
  have huK : u ∈ K := hu.1
  have huD : q + A u ∈ D := hu.2
  obtain ⟨L, hL, hbound⟩ := exists_pos_infDist_halfspaces_le a'
  let M := 1 + (∑ i, ‖a i‖) + ∑ j, ‖c j‖
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  let C := 1 + L * M
  have hC : 1 ≤ C := le_add_of_nonneg_right (mul_nonneg hL.le hM)
  refine ⟨C, hC, fun x => ?_⟩
  let δ := infDist x K
  let ε := infDist (q + A x) D
  have hδε : 0 ≤ δ + ε := add_nonneg infDist_nonneg infDist_nonneg
  obtain ⟨y, hy, hdy⟩ := hK.isClosed.exists_infDist_eq_dist ⟨u, huK⟩ x
  obtain ⟨z, hz, hdz⟩ := hD.isClosed.exists_infDist_eq_dist ⟨q + A u, huD⟩ (q + A x)
  have ha (i : Fin m) : ‖a i‖ ≤ M := by
    dsimp only [M]
    have hi := Finset.single_le_sum (s := Finset.univ) (fun j _ => norm_nonneg (a j))
      (Finset.mem_univ i)
    linarith only [hi, Finset.sum_nonneg (fun j (_ : j ∈ Finset.univ) => norm_nonneg (c j))]
  have hc (i : Fin n) : ‖c i‖ ≤ M := by
    dsimp only [M]
    have hi := Finset.single_le_sum (s := Finset.univ) (fun j _ => norm_nonneg (c j))
      (Finset.mem_univ i)
    linarith only [hi, Finset.sum_nonneg (fun j (_ : j ∈ Finset.univ) => norm_nonneg (a j))]
  have h := hbound b' (he ▸ (show S.Nonempty from ⟨u, hu⟩)) x (M * (δ + ε))
    (mul_nonneg hM hδε) (fun i => ?_)
  · rw [← he] at h
    exact h.trans (by dsimp only [C]; nlinarith only [hδε])
  · cases i with
    | inl i =>
      have hrow := (hkeq ▸ hy) i
      have hres := real_inner_le_norm (x - y) (a i)
      rw [inner_sub_left, ← dist_eq_norm, ← hdy] at hres
      have hcmp := mul_le_mul (ha i) (le_add_of_nonneg_right (show 0 ≤ ε from infDist_nonneg))
        (show 0 ≤ δ from infDist_nonneg) hM
      dsimp only [a', b', Sum.elim_inl]
      nlinarith only [hrow, hres, hcmp]
    | inr i =>
      have hrow := (hdeq ▸ hz) i
      have hres := real_inner_le_norm (q + A x - z) (c i)
      rw [inner_sub_left, inner_add_left, ← dist_eq_norm, ← hdz] at hres
      have hcmp := mul_le_mul (hc i) (le_add_of_nonneg_left (show 0 ≤ δ from infDist_nonneg))
        (show 0 ≤ ε from infDist_nonneg) hM
      dsimp only [a', b', Sum.elim_inr]
      rw [A.adjoint_inner_right]
      nlinarith only [hrow, hres, hcmp]

set_option maxHeartbeats 1500000 in
-- The result identifies complementarity with the minimizers of the quadratic program.
/-- **Corollary 6.4.11** of [facchinei2003finite]. Distances to the primal
and dual cones and the positive complementarity product, together with
their square roots, give a global bound for a solvable monotone affine
complementarity problem on a polyhedral cone. -/
theorem corollary_6_4_11 {K : Set E} (hK : PolyhedralCone K) (A : E →ₗ[ℝ] E) (q : E)
    (hA : ∀ d, 0 ≤ inner ℝ (A d) d)
    (hne : {x | Complementarity.IsSolution K (fun x => q + A x) x}.Nonempty) :
    let F := fun x => q + A x
    let D : Set E := PointedCone.dual (innerₗ E) K
    ∃ c > (0 : ℝ), ∀ x,
      infDist x {y | Complementarity.IsSolution K F y} ≤
        c * (infDist x K + Real.sqrt (infDist x K) +
          infDist (F x) D + Real.sqrt (infDist (F x) D) +
          max 0 (inner ℝ x (F x)) + Real.sqrt (max 0 (inner ℝ x (F x)))) := by
  let F := fun x => q + A x
  let D : Set E := PointedCone.dual (innerₗ E) K
  let P := Complementarity.feasibleSet K F
  let S := {y | Complementarity.IsSolution K F y}
  let f := fun x => inner ℝ (A x) x + inner ℝ q x
  have hf (x : E) : f x = inner ℝ x (F x) := by
    rw [← real_inner_comm x (F x)]
    simp only [F, f, inner_add_left, add_comm]
  have hDpoly : Polyhedral D := polyhedral_dual_of_polyhedralCone hK
  have hP : Polyhedral P := by
    apply hK.polyhedral.inter
    simpa only [F, add_comm] using hDpoly.comap_affine A q
  obtain ⟨u, hu⟩ := hne
  change Complementarity.IsSolution K F u at hu
  have huP : u ∈ P := hu.1
  have huf : f u = 0 := (hf u).trans hu.2
  have hnonneg {x : E} (hx : x ∈ P) : 0 ≤ f x := by
    rw [hf]
    exact PointedCone.mem_dual.mp hx.2 hx.1
  have hmin : IsMinOn f P u := fun x hx => huf.trans_le (hnonneg hx)
  have hS : {x ∈ P | IsMinOn f P x} = S := by
    ext x
    constructor
    · rintro ⟨hx, hopt⟩
      exact ⟨hx, (hf x).symm.trans (le_antisymm ((hopt huP).trans_eq huf) (hnonneg hx))⟩
    · intro hx
      exact ⟨hx.1, fun y hy => ((hf x).trans hx.2).trans_le (hnonneg hy)⟩
  obtain ⟨C, hC, hdist⟩ := distance_affine_inter hK.polyhedral hDpoly A q ⟨u, huP⟩
  obtain ⟨L, hL, hbound⟩ := proposition_6_4_10 hP A q hA huP hmin
  refine ⟨L * C, mul_pos hL (zero_lt_one.trans_le hC), fun x => ?_⟩
  let δ := infDist x K
  let ε := infDist (F x) D
  let s := max 0 (f x)
  have hnδ : 0 ≤ δ := infDist_nonneg
  have hnε : 0 ≤ ε := infDist_nonneg
  have hs : 0 ≤ s := le_max_left _ _
  have hc₀ : 0 ≤ C := zero_le_one.trans hC
  have hd : infDist x P ≤ C * (δ + ε) := hdist x
  have hds : Real.sqrt (infDist x P) ≤ C * (Real.sqrt δ + Real.sqrt ε) := by
    have hsq : δ + ε ≤ (Real.sqrt δ + Real.sqrt ε) ^ 2 := by
      nlinarith only [Real.sq_sqrt hnδ, Real.sq_sqrt hnε,
        mul_nonneg (Real.sqrt_nonneg δ) (Real.sqrt_nonneg ε)]
    have hC₂ : C ≤ C ^ 2 := by nlinarith only [mul_le_mul_of_nonneg_right hC hc₀]
    have hcmp := mul_le_mul hC₂ hsq (add_nonneg hnδ hnε) (sq_nonneg C)
    have he : infDist x P ≤ (C * (Real.sqrt δ + Real.sqrt ε)) ^ 2 := by
      nlinarith only [hd, hcmp]
    exact (Real.sqrt_le_left (by positivity)).mpr he
  have hb := hbound x
  change infDist x {x ∈ P | IsMinOn f P x} ≤
    L * (infDist x P + Real.sqrt (infDist x P) + max 0 (f x - f u) +
      Real.sqrt (max 0 (f x - f u))) at hb
  rw [hS, huf, sub_zero] at hb
  have hr : infDist x P + Real.sqrt (infDist x P) + s + Real.sqrt s ≤
      C * (δ + Real.sqrt δ + ε + Real.sqrt ε + s + Real.sqrt s) := by
    nlinarith only [hd, hds, mul_le_mul_of_nonneg_right hC hs,
      mul_le_mul_of_nonneg_right hC (Real.sqrt_nonneg s)]
  rw [← hf]
  rw [mul_assoc]
  exact hb.trans (mul_le_mul_of_nonneg_left hr hL.le)

end FacchineiPang.Chapter06
