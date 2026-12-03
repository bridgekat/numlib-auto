/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Convex.Polyhedral.FiberErrorBound
import Numlib.Analysis.Variational.Inequality.Affine
import Numlib.Analysis.Variational.Inequality.Merit

/-!
# The primal gap error bound for monotone affine VIs

The affine inequalities in a point-and-ray description are controlled by
the gap. The symmetric-part invariant is controlled by its square root.
-/

open Set Metric ConvexAnalysis InnerProductSpace
open scoped Pointwise

namespace FacchineiPang.Chapter06

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private theorem symmPart_inner (A : E →ₗ[ℝ] E) (x : E) :
    inner ℝ ((A + A.adjoint) x) x = 2 * inner ℝ (A x) x := by
  rw [LinearMap.add_apply, inner_add_left, A.adjoint_inner_left, real_inner_comm x (A x)]
  ring

private theorem exists_symmPart_norm_bound (A : E →ₗ[ℝ] E) (hA : ∀ d, 0 ≤ inner ℝ (A d) d) :
    ∃ C ≥ (0 : ℝ), ∀ d, ‖(A + A.adjoint) d‖ ≤ C * Real.sqrt (inner ℝ (A d) d) := by
  let T := A + A.adjoint
  have hp : T.toContinuousLinearMap.IsPositive := by
    refine ⟨fun x y => ?_, fun x => ?_⟩
    · change inner ℝ (T x) y = inner ℝ x (T y)
      simp only [T, LinearMap.add_apply, inner_add_left, inner_add_right,
        A.adjoint_inner_left, A.adjoint_inner_right, add_comm]
    · change 0 ≤ inner ℝ (T x) x
      rw [symmPart_inner]
      exact mul_nonneg (by norm_num) (hA x)
  obtain ⟨m, a, ha⟩ := ContinuousLinearMap.isPositive_iff_eq_sum_rankOne.mp hp
  let C := (∑ i, ‖a i‖) * Real.sqrt 2
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  refine ⟨C, hC, fun d => ?_⟩
  have hTd : T d = ∑ i, inner ℝ (a i) d • a i := by
    change T.toContinuousLinearMap d = _
    rw [ha]
    simp only [_root_.sum_apply, rankOne_apply]
  have hs : ∑ i, inner ℝ (a i) d ^ 2 = 2 * inner ℝ (A d) d := by
    rw [← symmPart_inner, show (A + A.adjoint) d = T d from rfl, hTd, sum_inner]
    apply Finset.sum_congr rfl
    intro i _
    rw [real_inner_smul_left, pow_two]
  have hcoord (i : Fin m) : |inner ℝ (a i) d| ≤ Real.sqrt (2 * inner ℝ (A d) d) := by
    have hi := Finset.single_le_sum (s := Finset.univ) (fun j _ => sq_nonneg (inner ℝ (a j) d))
      (Finset.mem_univ i)
    rw [hs] at hi
    simpa only [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt hi
  change ‖T d‖ ≤ _
  rw [hTd]
  calc
    _ ≤ ∑ i, ‖inner ℝ (a i) d • a i‖ := norm_sum_le _ _
    _ ≤ ∑ i, Real.sqrt (2 * inner ℝ (A d) d) * ‖a i‖ := by
      exact Finset.sum_le_sum fun i _ => by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hcoord i) (norm_nonneg _)
    _ = _ := by
      rw [← Finset.mul_sum, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      dsimp only [C]
      ring

private theorem affine_gap_frozenQuadratic (A : E →ₗ[ℝ] E) (q u x : E) :
    inner ℝ (q + A x) x - (inner ℝ (q + (A + A.adjoint) u) x - inner ℝ (A u) u) =
      inner ℝ (A (x - u)) (x - u) := by
  simp only [LinearMap.add_apply, map_sub, inner_add_left, inner_sub_left, inner_sub_right,
    A.adjoint_inner_left, real_inner_comm u (A x)]
  ring

set_option maxHeartbeats 4000000 in
-- The Hoffman system combines the polyhedron, point and ray inequalities, and the invariant.
private theorem monotoneAffine_gap_le (A : E →ₗ[ℝ] E) (q : E) {K : Set E}
    (hA : ∀ d, 0 ≤ inner ℝ (A d) d) (hK : Polyhedral K)
    (hne : {x | IsVariationalInequalitySolution (fun y => q + A y) 0 0 K x}.Nonempty) :
    ∃ L > (0 : ℝ), ∀ x ∈ K, variationalInequalityGap K (fun y => q + A y) x ≠ ⊤ →
      infDist x {x | IsVariationalInequalitySolution (fun y => q + A y) 0 0 K x} ≤
        L * ((variationalInequalityGap K (fun y => q + A y) x).toReal +
          Real.sqrt (variationalInequalityGap K (fun y => q + A y) x).toReal) := by
  classical
  let F := fun y => q + A y
  let T := A + A.adjoint
  let S := {x | IsVariationalInequalitySolution F 0 0 K x}
  obtain ⟨u, hu⟩ := hne
  change IsVariationalInequalitySolution F 0 0 K u at hu
  have huK := (isVariationalInequalitySolution_zero_zero_iff.mp hu).1
  have huVI := (isVariationalInequalitySolution_zero_zero_iff.mp hu).2
  obtain ⟨P, D, hpd⟩ := hK.finitelyGenerated
  let R := (PointedCone.hull ℝ (D : Set E) : Set E)
  let H := convexHull ℝ (P : Set E)
  change K = H + R at hpd
  have hPP (p : P) : (p : E) ∈ H := subset_convexHull ℝ _ p.prop
  have hDD (d : D) : (d : E) ∈ R := PointedCone.subset_hull d.prop
  have hPk (p : P) : (p : E) ∈ K := by
    rw [hpd]
    exact ⟨p, hPP p, 0, (PointedCone.hull ℝ (D : Set E)).zero_mem, add_zero _⟩
  have hRay (d : D) {t : ℝ} (ht : 0 ≤ t) : u + t • (d : E) ∈ K := by
    obtain ⟨p, hp, z, hz, hpz⟩ := hpd ▸ huK
    rw [hpd, ← hpz, add_assoc]
    exact ⟨p, hp, z + t • (d : E), (PointedCone.hull ℝ (D : Set E)).add_mem hz
      ((PointedCone.hull ℝ (D : Set E)).smul_mem ht (hDD d)), rfl⟩
  let σ := inner ℝ (A u) u
  let aP (p : P) := q + T u - A.adjoint (p : E)
  let bP (p : P) := inner ℝ q (p : E) + σ
  let aD (d : D) := -A.adjoint (d : E)
  let bD (d : D) := inner ℝ q (d : E)
  have hPcalc (p : P) (x : E) :
      inner ℝ x (aP p) - bP p = inner ℝ (F x) (x - (p : E)) -
        inner ℝ (A (x - u)) (x - u) := by
    rw [← affine_gap_frozenQuadratic A q u x]
    simp only [aP, bP, σ, T, F, inner_sub_right, inner_add_left, A.adjoint_inner_right]
    rw [← real_inner_comm x (q + (A + A.adjoint) u), inner_add_left]
    ring
  have hDcalc (d : D) (x : E) : inner ℝ x (aD d) - bD d = -inner ℝ (F x) (d : E) := by
    simp only [aD, bD, F, inner_neg_right, A.adjoint_inner_right, inner_add_left,
      real_inner_comm (d : E) (A x)]
    ring
  have hSchar (x : E) : x ∈ S ↔ x ∈ K ∧ T x = T u ∧
      (∀ p, inner ℝ x (aP p) ≤ bP p) ∧ ∀ d, inner ℝ x (aD d) ≤ bD d := by
    change IsVariationalInequalitySolution F 0 0 K x ↔ _
    rw [isVariationalInequalitySolution_affine_iff hA hu]
    refine and_congr_right fun hx => and_congr_right fun hT => ?_
    have hQ : inner ℝ (A (x - u)) (x - u) = 0 := by
      have heq := symmPart_inner A (x - u)
      change inner ℝ (T (x - u)) (x - u) = _ at heq
      rw [map_sub, hT, sub_self, inner_zero_left] at heq
      linarith only [heq]
    have hval : inner ℝ q x + σ = inner ℝ (F x) x := by
      dsimp only [σ, F]
      rw [inner_add_left, affine_quadratic_eq_of_symm_eq hT]
    constructor
    · intro h
      refine ⟨fun p => sub_nonpos.mp ?_, fun d => sub_nonpos.mp ?_⟩
      · rw [hPcalc, hQ, sub_zero, inner_sub_right]
        exact sub_nonpos.mpr (hval ▸ h _ (hPk p))
      · rw [hDcalc, neg_nonpos]
        have he := h _ (hRay d (t := 1) zero_le_one)
        rw [hval, one_smul, inner_add_right] at he
        have hxu : inner ℝ (F x) x = inner ℝ (F x) u := by
          have hxVI : IsVariationalInequalitySolution F 0 0 K x :=
            (isVariationalInequalitySolution_affine_iff hA hu).mpr ⟨hx, hT, h⟩
          have hh := (inner_solution_sub_eq_zero_of_pseudoMonotoneOn
            (isMonotoneOperatorOn_add_linearMap (K := K) (q := q) hA).isPseudoMonotoneOn
            hxVI hu).1
          change inner ℝ (F x) (x - u) = 0 at hh
          rw [inner_sub_right] at hh
          linarith only [hh]
        linarith only [he, hxu]
    · rintro ⟨hP, hD⟩ y hy
      let L := (innerSL ℝ (F x)).toLinearMap
      obtain ⟨p, hp, d, hd, rfl⟩ := hpd ▸ hy
      have hhp : inner ℝ (F x) x ≤ L p := by
        apply convexHull_min (fun w hw => ?_) (convex_halfSpace_ge L.isLinear _) hp
        have h := sub_nonpos.mpr (hP ⟨w, hw⟩)
        rw [hPcalc, hQ, sub_zero, inner_sub_right] at h
        exact sub_nonpos.mp h
      have hhd : 0 ≤ L d := by
        have hsub : PointedCone.hull ℝ (D : Set E) ≤
            (PointedCone.positive ℝ ℝ).comap L :=
          Submodule.span_le.mpr fun e he => by
            have hh := sub_nonpos.mpr (hD ⟨e, he⟩)
            rw [hDcalc] at hh
            exact neg_nonpos.mp hh
        exact hsub hd
      rw [hval]
      change inner ℝ (F x) x ≤ L (p + d)
      rw [map_add]
      linarith only [hhp, hhd]
  obtain ⟨m, a, b, hk⟩ := hK.exists_inner_halfspaces
  let aI : Fin m ⊕ (P ⊕ D) → E := Sum.elim a (Sum.elim aP aD)
  let bI : Fin m ⊕ (P ⊕ D) → ℝ := Sum.elim b (Sum.elim bP bD)
  let B := stdOrthonormalBasis ℝ E
  let c := fun i => T.adjoint (B i)
  let e := fun i => inner ℝ (T u) (B i)
  have hSys : S = {x | (∀ i, inner ℝ x (aI i) ≤ bI i) ∧ ∀ j, inner ℝ x (c j) = e j} := by
    ext x
    rw [hSchar, hk]
    simp only [mem_ofPred_eq, Sum.forall, aI, bI, Sum.elim_inl, Sum.elim_inr, c, e,
      T.adjoint_inner_right]
    have htest : (∀ j, inner ℝ (T x) (B j) = inner ℝ (T u) (B j)) ↔ T x = T u := by
      refine ⟨fun h => ?_, fun h j => h ▸ rfl⟩
      apply B.repr.injective
      apply WithLp.ofLp_injective 2
      funext j
      simpa only [B.repr_apply_apply, real_inner_comm (B j)] using h j
    rw [htest]
    tauto
  obtain ⟨L, hL, hbound⟩ := exists_pos_infDist_linearConstraints_le aI c
  obtain ⟨C, hC, hsymbound⟩ := exists_symmPart_norm_bound A hA
  refine ⟨L * (1 + C), mul_pos hL (by linarith only [hC]), fun x hx hgTop => ?_⟩
  let g := (variationalInequalityGap K F x).toReal
  have hgn : 0 ≤ g := EReal.toReal_nonneg (variationalInequalityGap_nonneg hx)
  have hgcoe : (g : EReal) = variationalInequalityGap K F x :=
    EReal.coe_toReal hgTop (ne_bot_of_le_ne_bot (by simp) (variationalInequalityGap_nonneg hx))
  have hg (y : E) (hy : y ∈ K) : inner ℝ (F x) (x - y) ≤ g := by
    apply EReal.coe_le_coe_iff.mp
    rw [hgcoe, variationalInequalityGap_apply]
    exact le_iSup₂ (f := fun y _ => (inner ℝ (F x) (x - y) : EReal)) y hy
  have hin : ∀ d : D, 0 ≤ inner ℝ (F x) (d : E) := by
    intro d
    by_contra! hd
    let t := (g - inner ℝ (F x) (x - u) + 1) / (-inner ℝ (F x) (d : E))
    have hpos : 0 < -inner ℝ (F x) (d : E) := neg_pos.mpr hd
    have ht : 0 ≤ t := div_nonneg (by linarith only [hg u huK]) hpos.le
    have hh := hg _ (hRay d ht)
    rw [sub_add_eq_sub_sub, inner_sub_right, real_inner_smul_right] at hh
    have he := div_mul_cancel₀ (g - inner ℝ (F x) (x - u) + 1) hpos.ne'
    change t * (-inner ℝ (F x) (d : E)) = _ at he
    linarith only [hh, he]
  have hq : inner ℝ (A (x - u)) (x - u) ≤ g := by
    have he : A (x - u) = F x - F u := by simp only [map_sub, F]; abel
    rw [he, inner_sub_left]
    linarith only [hg u huK, huVI x hx]
  have hTnorm : ‖T x - T u‖ ≤ C * Real.sqrt g := by
    rw [← map_sub]
    exact (hsymbound (x - u)).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hq) hC)
  have hr : 0 ≤ g + C * Real.sqrt g := by positivity
  have hSn : S.Nonempty := ⟨u, hu⟩
  have hH := hbound bI e (hSys ▸ hSn) x _ hr
    (fun i => ?_) (fun j => ?_)
  · rw [← hSys] at hH
    apply hH.trans
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hL.le
    nlinarith only [mul_nonneg hC hgn, Real.sqrt_nonneg g]
  · cases i with
    | inl i =>
      exact (sub_nonpos.mpr ((hk ▸ hx) i)).trans hr
    | inr i =>
      cases i with
      | inl p =>
        dsimp only [aI, bI, Sum.elim_inr, Sum.elim_inl]
        rw [hPcalc]
        linarith only [hg p (hPk p), hA (x - u), mul_nonneg hC (Real.sqrt_nonneg g)]
      | inr d =>
        dsimp only [aI, bI, Sum.elim_inr]
        rw [hDcalc]
        exact (neg_nonpos.mpr (hin d)).trans hr
  · dsimp only [c, e]
    rw [T.adjoint_inner_right, ← inner_sub_left]
    have hj := abs_real_inner_le_norm (T x - T u) (B j)
    rw [B.orthonormal.norm_eq_one, mul_one] at hj
    exact hj.trans (hTnorm.trans (le_add_of_nonneg_left hgn))

/-- **Theorem 6.4.1** of [facchinei2003finite]. The gap plus its square
root controls distance to the solution set of a solvable monotone affine
VI on a polyhedron. The extended-real right-hand side is infinite when the
primal gap is infinite. -/
theorem theorem_6_4_1 (A : E →ₗ[ℝ] E) (q : E) {K : Set E}
    (hA : ∀ d, 0 ≤ inner ℝ (A d) d) (hK : Polyhedral K)
    (hne : {x | IsVariationalInequalitySolution (fun y => q + A y) 0 0 K x}.Nonempty) :
    ∃ L > (0 : ℝ), ∀ x ∈ K,
      (infDist x {x | IsVariationalInequalitySolution (fun y => q + A y) 0 0 K x} : EReal) ≤
        (L : EReal) * (variationalInequalityGap K (fun y => q + A y) x +
          if variationalInequalityGap K (fun y => q + A y) x = ⊤ then ⊤ else
            (Real.sqrt (variationalInequalityGap K (fun y => q + A y) x).toReal : EReal)) := by
  obtain ⟨L, hL, hbound⟩ := monotoneAffine_gap_le A q hA hK hne
  refine ⟨L, hL, fun x hx => ?_⟩
  let g := variationalInequalityGap K (fun y => q + A y) x
  change (infDist x _ : EReal) ≤ (L : EReal) * (g + if g = ⊤ then ⊤ else
    (Real.sqrt g.toReal : EReal))
  by_cases hg : g = ⊤
  · rw [hg, ite_eq_left rfl, EReal.top_add_top, EReal.coe_mul_top_of_pos hL]
    exact le_top
  · have hg₀ := variationalInequalityGap_nonneg (F := fun y => q + A y) hx
    have hg' := EReal.coe_toReal hg (ne_bot_of_le_ne_bot (by simp) hg₀)
    have hr := EReal.coe_le_coe_iff.mpr (hbound x hx hg)
    rw [EReal.coe_mul, EReal.coe_add, hg'] at hr
    simpa only [ite_eq_right hg] using hr

end FacchineiPang.Chapter06
