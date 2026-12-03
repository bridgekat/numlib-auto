/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.AffineResidual
import Numlib.Analysis.Variational.Inequality.Complementarity.Coercivity
import Numlib.LinearAlgebra.Matrix.PrincipalMinors
import Numlib.Topology.Degree.Linear
import Numlib.Topology.Degree.Perturbation

/-!
# Connected fibers of linear complementarity problems

At a strictly complementary orthant sign cell, the normal map has a
linear branch whose determinant is the corresponding principal minor.
If the solutions are connected, a nonsingular branch produces the
unique solution for its shift. A trivial homogeneous kernel makes the
global normal-map degree independent of the constant shift.
-/

open Bornology ConvexAnalysis Matrix Metric Set
open scoped BigOperators

namespace Complementarity

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "V" => EuclideanSpace ℝ ι
local notation "Mat" => Matrix ι ι ℝ

/-- The nonnegative orthant as a pointed convex cone containing zero. -/
def nonnegOrthantCone (ι : Type*) [Fintype ι] : PointedCone ℝ (EuclideanSpace ℝ ι) where
  carrier := nonnegOrthant ι
  zero_mem' i := by simp
  add_mem' hx hy i := add_nonneg (hx i) (hy i)
  smul_mem' c x hx i := mul_nonneg c.2 (hx i)

omit [DecidableEq ι] in
private theorem orthant_isClosed : IsClosed (nonnegOrthant ι) := by
  have he : nonnegOrthant ι = ⋂ i : ι, {x : V | 0 ≤ x i} := by ext x; simp
  rw [he]
  exact isClosed_iInter fun i => isClosed_le continuous_const (PiLp.continuous_apply 2 _ i)

omit [DecidableEq ι] in
private theorem orthant_convex : Convex ℝ (nonnegOrthant ι) :=
  (nonnegOrthantCone ι : ConvexCone ℝ V).convex

private theorem continuous_normalMap_orthant (M : Mat) :
    Continuous (variationalInequalityNormalMap (nonnegOrthant ι) M.toEuclideanLin) := by
  have hp := (lipschitzWith_bestApprox ⟨0, (nonnegOrthantCone ι).zero_mem⟩
    orthant_isClosed orthant_convex).continuous
  exact ((M.toEuclideanLin.continuous_of_finiteDimensional.comp hp).add continuous_id).sub hp

omit [DecidableEq ι] in
/-- Euclidean projection onto the nonnegative orthant takes the positive part
coordinatewise. -/
theorem bestApprox_nonnegOrthant (z : V) :
    bestApprox (nonnegOrthant ι) z = WithLp.toLp 2 (fun i => max 0 (z i)) := by
  let p : V := WithLp.toLp 2 fun i => max 0 (z i)
  refine (bestApprox_eq_iff ⟨0, (nonnegOrthantCone ι).zero_mem⟩ orthant_isClosed
    orthant_convex).mpr ⟨fun i => le_max_left _ _, fun x hx => ?_⟩
  rw [PiLp.inner_apply]
  refine Finset.sum_nonpos fun i _ => ?_
  simp only [PiLp.sub_apply, Real.inner_apply]
  change (z i - max 0 (z i)) * (x i - max 0 (z i)) ≤ 0
  by_cases hi : 0 ≤ z i
  · simp [max_eq_right hi]
  · have hni : z i ≤ 0 := le_of_not_ge hi
    simpa only [max_eq_left hni, sub_zero] using mul_nonpos_of_nonpos_of_nonneg hni (hx i)

private noncomputable def normalCellMatrix (M : Mat) (s : Finset ι) : Mat :=
  (Matrix.of <| s.piecewise M.transpose.row (1 : Mat).row).transpose

private theorem det_normalCellMatrix (M : Mat) (s : Finset ι) :
    (normalCellMatrix M s).det = (M.submatrix (Subtype.val : s → ι) Subtype.val).det := by
  unfold normalCellMatrix
  rw [det_transpose, det_piecewise_one_eq_submatrix_det, ← transpose_submatrix, det_transpose]

private def signCell (s : Finset ι) : Set V :=
  {x | ∀ i, if i ∈ s then 0 < x i else x i < 0}

omit [Fintype ι] in
private theorem isOpen_signCell [Finite ι] (s : Finset ι) : IsOpen (signCell s) := by
  have he : signCell s = ⋂ i : ι, {x : V | if i ∈ s then 0 < x i else x i < 0} := by
    ext x
    simp [signCell]
  rw [he]
  apply isOpen_iInter_of_finite
  intro i
  by_cases hi : i ∈ s
  · simpa only [hi, ite_true] using
      isOpen_lt continuous_const (PiLp.continuous_apply 2 (fun _ : ι => ℝ) i)
  · simpa only [hi, ite_false] using
      isOpen_lt (PiLp.continuous_apply 2 (fun _ : ι => ℝ) i) continuous_const

private theorem normalMap_eq_cell (M : Mat) (s : Finset ι) {x : V} (hx : x ∈ signCell s) :
    variationalInequalityNormalMap (nonnegOrthant ι) M.toEuclideanLin x =
      (normalCellMatrix M s).toEuclideanLin x := by
  let u (i : ι) : ℝ := if i ∈ s then (1 : ℝ) else 0
  have hB : normalCellMatrix M s = M * diagonal u + (1 - diagonal u) := by
    ext i j
    have he : normalCellMatrix M s i j = if j ∈ s then M i j else (1 : Mat) j i := by
      unfold normalCellMatrix
      rw [Matrix.transpose_apply, Matrix.of_apply, Finset.piecewise]
      split <;> rfl
    rw [he, Matrix.add_apply, Matrix.sub_apply, Matrix.mul_diagonal]
    by_cases hj : j ∈ s <;> by_cases hij : i = j
    · subst j; simp [hj, u]
    · simp [hj, u, diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
    · subst j; simp [hj, u]
    · simp [hj, u, diagonal_apply_ne _ hij, Matrix.one_apply_ne hij,
        Matrix.one_apply_ne (Ne.symm hij)]
  have hp : bestApprox (nonnegOrthant ι) x = (diagonal u).toEuclideanLin x := by
    rw [bestApprox_nonnegOrthant]
    ext i
    change max 0 (x i) = ((diagonal u) *ᵥ x.ofLp) i
    rw [mulVec_diagonal]
    by_cases hi : i ∈ s
    · have hh : 0 < x i := by simpa only [hi, ite_true] using hx i
      simp [u, hi, max_eq_right hh.le]
    · have hh : x i < 0 := by simpa only [hi, ite_false] using hx i
      simp [u, hi, max_eq_left hh.le]
  rw [variationalInequalityNormalMap, hp, hB]
  apply WithLp.ofLp_injective 2
  change M *ᵥ (diagonal u *ᵥ x.ofLp) + x.ofLp - diagonal u *ᵥ x.ofLp =
    (M * diagonal u + (1 - diagonal u)) *ᵥ x.ofLp
  rw [add_mulVec, sub_mulVec, one_mulVec, mulVec_mulVec, add_sub_assoc]

private theorem normalMap_fiber_eq_image (M : Mat) (p : V) :
    variationalInequalityNormalMap (nonnegOrthant ι) M.toEuclideanLin ⁻¹' {p} =
      (fun x => x - (M.toEuclideanLin x - p)) ''
        {x | IsNonlinearSolution (fun y => M.toEuclideanLin y - p) x} := by
  let N := variationalInequalityNormalMap (nonnegOrthant ι) M.toEuclideanLin
  let F (x : V) := M.toEuclideanLin x - p
  have hN (x : V) : variationalInequalityNormalMap (nonnegOrthant ι) F x = N x - p := by
    dsimp only [N, variationalInequalityNormalMap, F]
    abel
  have hne : (nonnegOrthant ι).Nonempty := ⟨0, (nonnegOrthantCone ι).zero_mem⟩
  ext z
  constructor
  · intro hz
    have hz0 : variationalInequalityNormalMap (nonnegOrthant ι) F z = 0 := by
      rw [hN, sub_eq_zero]
      exact hz
    obtain ⟨hs, hz'⟩ := (variationalInequalityNormalMap_eq_zero_iff
      hne orthant_isClosed orthant_convex).mp hz0
    exact ⟨bestApprox (nonnegOrthant ι) z,
      isVariationalInequalitySolution_iff_isNonlinearSolution.mp hs, hz'.symm⟩
  · rintro ⟨x, hx, rfl⟩
    have hs := isVariationalInequalitySolution_iff_isNonlinearSolution.mpr hx
    obtain ⟨z, hz, hz0⟩ := (isVariationalInequalitySolution_iff_exists_normalMap_eq_zero
      hne orthant_isClosed orthant_convex).mp hs
    have he := (variationalInequalityNormalMap_eq_zero_iff
      hne orthant_isClosed orthant_convex).mp hz0
    rw [← hz] at he
    change N (x - F x) = p
    rw [← he.2, ← sub_eq_zero, ← hN]
    exact hz0

private theorem eq_singleton_of_preconnected_and_relativeOpen {X : Type*}
    [TopologicalSpace X] [T1Space X] {S : Set X} {z : X} (hz : z ∈ S)
    (hS : IsPreconnected S) (ho : IsOpen ((Subtype.val : S → X) ⁻¹' {z})) :
    S = {z} := by
  let : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.mp hS
  have hcl : IsClopen ((Subtype.val : S → X) ⁻¹' {z}) :=
    ⟨isClosed_singleton.preimage continuous_subtype_val, ho⟩
  have hnon : ((Subtype.val : S → X) ⁻¹' {z}).Nonempty := ⟨⟨z, hz⟩, rfl⟩
  have hU := (isClopen_iff.mp hcl).resolve_left hnon.ne_empty
  exact subset_antisymm (fun x hx => (show (⟨x, hx⟩ : S) ∈
    (Subtype.val : S → X) ⁻¹' {z} from hU ▸ mem_univ _)) (singleton_subset_iff.mpr hz)

private theorem normalFiber_eq_singleton (M : Mat) (s : Finset ι)
    (hconn : ∀ q : V, IsPreconnected {x | IsNonlinearSolution (fun y => q + M.toEuclideanLin y) x})
    (hdet : (normalCellMatrix M s).det ≠ 0) {z : V} (hz : z ∈ signCell s) :
    let N := variationalInequalityNormalMap (nonnegOrthant ι) M.toEuclideanLin
    N ⁻¹' {N z} = {z} := by
  let N := variationalInequalityNormalMap (nonnegOrthant ι) M.toEuclideanLin
  let p := N z
  let S := N ⁻¹' {p}
  have hzS : z ∈ S := rfl
  have hS : IsPreconnected S := by
    change IsPreconnected
      (variationalInequalityNormalMap (nonnegOrthant ι) M.toEuclideanLin ⁻¹' {p})
    rw [normalMap_fiber_eq_image]
    have hc : IsPreconnected {x | IsNonlinearSolution (fun y => M.toEuclideanLin y - p) x} := by
      simpa only [sub_eq_add_neg, add_comm] using hconn (-p)
    exact hc.image _ (continuous_id.sub
      (M.toEuclideanLin.continuous_of_finiteDimensional.sub continuous_const)).continuousOn
  change S = {z}
  apply eq_singleton_of_preconnected_and_relativeOpen hzS hS
  have he : (Subtype.val : S → V) ⁻¹' {z} = (Subtype.val : S → V) ⁻¹' signCell s := by
    ext x
    constructor
    · intro hx
      have h : (x : V) = z := hx
      change (x : V) ∈ signCell s
      exact h.symm ▸ hz
    · intro hx
      have ht : variationalInequalityNormalMap (nonnegOrthant ι) M.toEuclideanLin x =
          variationalInequalityNormalMap (nonnegOrthant ι) M.toEuclideanLin z := x.property
      rw [normalMap_eq_cell M s hx, normalMap_eq_cell M s hz] at ht
      have : (normalCellMatrix M s).toEuclideanLin ((x : V) - z) = 0 := by
        rw [map_sub, ht, sub_self]
      have hv := eq_zero_of_mulVec_eq_zero hdet (congrArg WithLp.ofLp this)
      exact sub_eq_zero.mp (WithLp.ofLp_injective 2 hv)
  rw [he]
  exact (isOpen_signCell s).preimage continuous_subtype_val

private theorem index_normalMap_eq_branch (degree : BrouwerDegree V) (M : Mat) (s : Finset ι)
    (hdet : (normalCellMatrix M s).det ≠ 0) {z : V} (hz : z ∈ signCell s) :
    degree.index (variationalInequalityNormalMap (nonnegOrthant ι) M.toEuclideanLin) z =
      if 0 < (normalCellMatrix M s).det then 1 else -1 := by
  let N := variationalInequalityNormalMap (nonnegOrthant ι) M.toEuclideanLin
  let L := (normalCellMatrix M s).toEuclideanLin
  obtain ⟨r, hr, hrS⟩ := Metric.isOpen_iff.mp (isOpen_signCell s) z hz
  let U := ball z (r / 2)
  have hU : closure U ⊆ signCell s :=
    closure_ball_subset_closedBall.trans
      ((closedBall_subset_ball (half_lt_self hr)).trans hrS)
  have hLinj : Function.Injective L := by
    intro x y hxy
    have hl : L (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    exact sub_eq_zero.mp (WithLp.ofLp_injective 2
      (eq_zero_of_mulVec_eq_zero hdet (congrArg WithLp.ofLp hl)))
  have he : EqOn N L (closure U) := fun x hx => normalMap_eq_cell M s (hU hx)
  have ho : IsOpen U := isOpen_ball
  have hzU : z ∈ U := mem_ball_self (half_pos hr)
  have hNz : N z = L z := he (subset_closure hzU)
  have hadL : BrouwerDegree.Admissible L U (N z) := by
    refine ⟨isOpen_ball, isBounded_ball, L.continuous_of_finiteDimensional.continuousOn, ?_⟩
    rintro ⟨x, hx, hxz⟩
    exact hx.2 (ho.interior_eq.symm ▸ (hLinj (hxz.trans hNz)).symm ▸ hzU)
  have hNc : Continuous N := continuous_normalMap_orthant M
  have hadN : BrouwerDegree.Admissible N U (N z) := by
    refine ⟨isOpen_ball, isBounded_ball, hNc.continuousOn, ?_⟩
    rintro ⟨x, hx, hxz⟩
    exact hadL.2.2.2 ⟨x, hx, (he (frontier_subset_closure hx)).symm.trans hxz⟩
  have hIso : BrouwerDegree.IsIsolatingNeighborhood N z U :=
    ⟨hadN, hzU, fun x hx h => hLinj ((he (subset_closure hx)).symm.trans (h.trans hNz))⟩
  rw [degree.index_eq_value hIso, degree.congr hadN hadL he]
  have harg : ((fun x : V => x + z) ⁻¹' U) = ball 0 (r / 2) := by
    ext x
    simp only [U, mem_preimage, mem_ball, dist_eq_norm, add_sub_cancel_right, sub_zero]
  have htrans := degree.value_translate_domain hadL z
  have hsub := degree.value_sub_target (hadL.translate_domain z)
  rw [harg] at htrans hsub
  have hfun : (fun x => L (x + z) - N z) = L := by
    funext x
    rw [hNz, L.map_add, add_sub_cancel_right]
  rw [hfun] at hsub
  exact htrans.symm.trans (hsub.trans
    (degree.value_matrix_eq_det_sign hdet isOpen_ball isBounded_ball (mem_ball_self (half_pos hr))))

/-- For an R₀ matrix, connected solution sets for all linear complementarity
shifts force all its principal minors to be nonnegative. -/
theorem hasNonnegPrincipalMinors_of_connected_lcp_solutions (degree : BrouwerDegree V)
    (M : Mat) (hR : AffineVI.IsRZero (nonnegOrthant ι) M.toEuclideanLin)
    (hconn : ∀ q : V,
      IsPreconnected {x | IsNonlinearSolution (fun y => q + M.toEuclideanLin y) x}) :
    M.HasNonnegPrincipalMinors := by
  let N := variationalInequalityNormalMap (nonnegOrthant ι) M.toEuclideanLin
  let C := nonnegOrthantCone ι
  obtain ⟨c, hc, hC⟩ := AffineVI.exists_pos_normalMap_lower_bound_of_isRZero C
    orthant_isClosed hR
  have hP (s : Finset ι) :
      ∃ z ∈ signCell s, ∀ U : Set V, IsOpen U → IsBounded U →
        (∀ x ∈ frontier U, N x ≠ N z) → z ∈ U →
        (normalCellMatrix M s).det ≠ 0 →
        degree.value N U (N z) = if 0 < (normalCellMatrix M s).det then 1 else -1 := by
    let z : V := WithLp.toLp 2 (fun i => if i ∈ s then 1 else -1)
    have hz : z ∈ signCell s := by
      intro i
      by_cases hi : i ∈ s <;> simp [z, hi]
    refine ⟨z, hz, fun U ho hb hne hzU hdet => ?_⟩
    have hfib := normalFiber_eq_singleton M s hconn hdet hz
    have hNc : Continuous N := continuous_normalMap_orthant M
    have hIso : BrouwerDegree.IsIsolatingNeighborhood N z U := by
      refine ⟨⟨ho, hb, hNc.continuousOn, ?_⟩, hzU, fun x _ hx => ?_⟩
      · rintro ⟨x, hx, he⟩
        exact hne x hx he
      · exact Set.mem_singleton_iff.mp (hfib ▸ (show x ∈ N ⁻¹' {N z} from hx))
    exact (degree.index_eq_value hIso).symm.trans (index_normalMap_eq_branch degree M s hdet hz)
  intro s
  by_contra! hn
  have hb : (normalCellMatrix M s).det < 0 := (det_normalCellMatrix M s).trans_lt hn
  have h0 : (normalCellMatrix M ∅).det = 1 := by rw [det_normalCellMatrix]; simp
  obtain ⟨u, _, hu⟩ := hP ∅
  obtain ⟨z, _, hz⟩ := hP s
  let R := (‖N u‖ + ‖N z‖) / c + ‖u‖ + ‖z‖ + 1
  let U := ball (0 : V) R
  have ho : IsOpen U := isOpen_ball
  have hqn : 0 ≤ (‖N u‖ + ‖N z‖) / c := by positivity
  have hUu : u ∈ U := mem_ball_zero_iff.mpr (by unfold R; linarith only [hqn, norm_nonneg z])
  have hUz : z ∈ U := mem_ball_zero_iff.mpr (by unfold R; linarith only [hqn, norm_nonneg u])
  have hbig (x : V) (hx : x ∈ frontier U) : ‖N u‖ + ‖N z‖ < ‖N x‖ := by
    have hge : R ≤ ‖x‖ := le_of_not_gt (fun h => hx.2
      (ho.interior_eq.symm ▸ mem_ball_zero_iff.mpr h))
    have hnorm := (mul_le_mul_of_nonneg_left hge hc.le).trans (hC x)
    have hp : ‖N u‖ + ‖N z‖ < c * R := by
      have he : c * ((‖N u‖ + ‖N z‖) / c) = ‖N u‖ + ‖N z‖ := mul_div_cancel₀ _ hc.ne'
      have hpos := mul_pos hc (by positivity : 0 < ‖u‖ + ‖z‖ + 1)
      change ‖N u‖ + ‖N z‖ < c * ((‖N u‖ + ‖N z‖) / c + ‖u‖ + ‖z‖ + 1)
      nlinarith only [he, hpos]
    exact hp.trans_le hnorm
  have hBU : IsBounded U := isBounded_ball
  have hNu (x : V) (hx : x ∈ frontier U) : N x ≠ N u := by
    intro h
    have hh := hbig x hx
    rw [h] at hh
    linarith only [hh, norm_nonneg (N z)]
  have hNz (x : V) (hx : x ∈ frontier U) : N x ≠ N z := by
    intro h
    have hh := hbig x hx
    rw [h] at hh
    linarith only [hh, norm_nonneg (N u)]
  have hval₀ := hu U ho hBU hNu hUu (by rw [h0]; exact one_ne_zero)
  have hval₁ := hz U ho hBU hNz hUz hb.ne
  have hNc : Continuous N := continuous_normalMap_orthant M
  have had : BrouwerDegree.Admissible N U 0 := by
    refine ⟨ho, hBU, hNc.continuousOn, ?_⟩
    rintro ⟨x, hx, he⟩
    have hh := hbig x hx
    rw [he, norm_zero] at hh
    exact (add_nonneg (norm_nonneg _) (norm_nonneg _)).not_gt hh
  have hEq (p : V) (hp : ‖p‖ ≤ ‖N u‖ + ‖N z‖) :
      degree.value N U 0 = degree.value N U p := degree.value_eq_at_nearby_target had
    (fun x hx => by simpa only [dist_zero_left, dist_zero_right] using hp.trans_lt (hbig x hx))
  rw [h0, ite_eq_left one_pos] at hval₀
  rw [ite_eq_right (not_lt_of_ge hb.le)] at hval₁
  linarith only [hval₀, hval₁, hEq (N u) (le_add_of_nonneg_right (norm_nonneg _)),
    hEq (N z) (le_add_of_nonneg_left (norm_nonneg _))]

end Complementarity
