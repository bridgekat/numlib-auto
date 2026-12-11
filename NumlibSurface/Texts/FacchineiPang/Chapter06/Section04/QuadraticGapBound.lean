/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Convex.Function.Gateaux
import Numlib.Analysis.Convex.Polyhedral.FiberErrorBound
import Numlib.Analysis.InnerProductSpace.Energy

/-!
# A global error bound for a convex quadratic program

The objective excess and distance to the feasible polyhedron control
distance to the optimizers, at arbitrary test points.
-/

open Set Metric ConvexAnalysis InnerProductSpace

namespace FacchineiPang.Chapter06

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- Positivity controls the square of the operator residual by the quadratic
form times the operator norm. -/
private theorem positive_opNorm_bound {T : E →L[ℝ] E} (hT : T.IsPositive) (d : E) :
    ‖T d‖ ^ 2 ≤ ‖T‖ * inner ℝ (T d) d := by
  let a := inner ℝ (T d) (T d)
  let b := inner ℝ (T (T d)) (T d)
  let q := inner ℝ (T d) d
  have ha : a = ‖T d‖ ^ 2 := real_inner_self_eq_norm_sq _
  have hb : 0 ≤ b := hT.inner_nonneg_left _
  have hq : 0 ≤ q := hT.inner_nonneg_left _
  have hp (t : ℝ) : 0 ≤ q + 2 * t * a + t ^ 2 * b := by
    have h := hT.inner_nonneg_left (d + t • T d)
    have hs : inner ℝ (T (T d)) d = a := hT.isSymmetric (T d) d
    simp only [map_add, map_smul, inner_add_left, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, hs] at h
    change 0 ≤ q + t * a + (t * a + t * (t * b)) at h
    linarith only [h]
  by_cases hd : T d = 0
  · rw [hd, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]
    rw [inner_zero_left, mul_zero]
  have ha₀ : 0 < a := by rw [ha]; exact sq_pos_of_pos (norm_pos_iff.mpr hd)
  have hb₀ : 0 < b := by
    by_contra hn
    have hzero := le_antisymm (le_of_not_gt hn) hb
    have hs := hp (-(q + 1) / (2 * a))
    rw [hzero, mul_zero, add_zero] at hs
    have he : 2 * (-(q + 1) / (2 * a)) * a = -(q + 1) := by field_simp
    rw [he] at hs
    linarith only [hs]
  have hs := hp (-a / b)
  have he : q + 2 * (-a / b) * a + (-a / b) ^ 2 * b = q - a ^ 2 / b := by
    field_simp
    ring
  rw [he] at hs
  have hmul := (div_le_iff₀ hb₀).mp (sub_nonneg.mp hs)
  have hbnd : b ≤ ‖T‖ * a := by
    have hh := (real_inner_le_norm (T (T d)) (T d)).trans
      (mul_le_mul_of_nonneg_right (T.le_opNorm (T d)) (norm_nonneg _))
    dsimp only [b]
    rw [ha]
    nlinarith only [hh]
  have hprod := mul_le_mul_of_nonneg_left hbnd hq
  have hh : a * a ≤ a * (‖T‖ * q) := by nlinarith only [hmul, hprod]
  rw [← ha]
  exact le_of_mul_le_mul_left hh ha₀

private theorem quadraticGap_taylor (A : E →ₗ[ℝ] E) (p u x : E) :
    (inner ℝ (A x) x + inner ℝ p x) - (inner ℝ (A u) u + inner ℝ p u) =
      inner ℝ (p + (A + A.adjoint) u) (x - u) + inner ℝ (A (x - u)) (x - u) := by
  simp only [map_sub, LinearMap.add_apply, inner_add_left, inner_sub_left, inner_sub_right,
    A.adjoint_inner_left, real_inner_comm u (A x), real_inner_comm u (A u)]
  ring

set_option maxHeartbeats 3000000 in
-- The proof combines two independent residual estimates with Hoffman's bound.
/-- **Proposition 6.4.10** of [facchinei2003finite]. For a convex quadratic
with a minimizer on a polyhedron, its positive objective excess and the
distance to that polyhedron, together with their square roots, bound
the distance to the minimizers at every point. The source's Hessian is
the symmetric part of the linear map used in the quadratic form here. -/
theorem proposition_6_4_10 {K : Set E} (hK : Polyhedral K) (A : E →ₗ[ℝ] E)
    (p : E) (hA : ∀ d, 0 ≤ inner ℝ (A d) d) {u : E} (hu : u ∈ K)
    (hmin : IsMinOn (fun x => inner ℝ (A x) x + inner ℝ p x) K u) :
    let f := fun x => inner ℝ (A x) x + inner ℝ p x
    ∃ L > (0 : ℝ), ∀ x,
      infDist x {y ∈ K | IsMinOn f K y} ≤
        L * (infDist x K + Real.sqrt (infDist x K) +
          max 0 (f x - f u) + Real.sqrt (max 0 (f x - f u))) := by
  classical
  let f := fun x => inner ℝ (A x) x + inner ℝ p x
  let T := A + A.adjoint
  let G := p + T u
  let S := {y ∈ K | IsMinOn f K y}
  have htay (x : E) :
      f x - f u = inner ℝ G (x - u) + inner ℝ (A (x - u)) (x - u) :=
    quadraticGap_taylor A p u x
  have hTinner (d : E) : inner ℝ (T d) d = 2 * inner ℝ (A d) d := by
    simp only [T, LinearMap.add_apply, inner_add_left, A.adjoint_inner_left,
      real_inner_comm d (A d)]
    ring
  have hT : T.toContinuousLinearMap.IsPositive := by
    refine ⟨fun x y => ?_, fun x => ?_⟩
    · change inner ℝ (T x) y = inner ℝ x (T y)
      simp only [T, LinearMap.add_apply, inner_add_left, inner_add_right,
        A.adjoint_inner_left, A.adjoint_inner_right, add_comm]
    · change 0 ≤ inner ℝ (T x) x
      rw [hTinner]
      exact mul_nonneg (by norm_num) (hA x)
  have hvariation (x : E) (hx : x ∈ K) : 0 ≤ inner ℝ G (x - u) := by
    by_contra! hneg
    let a := -inner ℝ G (x - u)
    let b := inner ℝ (A (x - u)) (x - u)
    let t := min 1 (a / (b + 1))
    have hb : 0 ≤ b := hA _
    have hden : 0 < b + 1 := by linarith only [hb]
    have ht : t ∈ Ioc (0 : ℝ) 1 :=
      ⟨lt_min zero_lt_one (div_pos (neg_pos.mpr hneg) hden), min_le_left _ _⟩
    have hmem := hK.convex.add_smul_sub_mem hu hx ⟨ht.1.le, ht.2⟩
    have hs : f u ≤ f (u + t • (x - u)) := hmin hmem
    have he := htay (u + t • (x - u))
    rw [show u + t • (x - u) - u = t • (x - u) by abel,
      real_inner_smul_right, map_smul, real_inner_smul_left, real_inner_smul_right] at he
    have hh : 0 ≤ t * (-a + t * b) := by
      dsimp only [a, b]
      nlinarith only [he, hs]
    have hlow := nonneg_of_mul_nonneg_right hh ht.1
    have hup := (le_div_iff₀ hden).mp (min_le_right (1 : ℝ) (a / (b + 1)))
    nlinarith only [hlow, hup, ht.1]
  have hS : S = {x ∈ K | T x = T u ∧ inner ℝ G x = inner ℝ G u} := by
    ext x
    refine and_congr_right fun hx => ?_
    constructor
    · intro hy
      have hval : f x = f u := le_antisymm (hy hu) (hmin hx)
      have hv := hvariation x hx
      have hb := hA (x - u)
      have hG : inner ℝ G (x - u) = 0 := by linarith only [htay x, hval, hv, hb]
      have hq : inner ℝ (A (x - u)) (x - u) = 0 := by linarith only [htay x, hval, hv, hb]
      have hzero := hT.toLinearMap.apply_eq_zero_of_inner_eq_zero
        (d := x - u) (show inner ℝ (T (x - u)) (x - u) = 0 by rw [hTinner, hq, mul_zero])
      change T (x - u) = 0 at hzero
      rw [map_sub] at hzero
      rw [inner_sub_right] at hG
      exact ⟨sub_eq_zero.mp hzero, sub_eq_zero.mp hG⟩
    · rintro ⟨h₁, h₂⟩ y hy
      have hq := hTinner (x - u)
      rw [map_sub, h₁, sub_self, inner_zero_left] at hq
      have ht := htay x
      rw [inner_sub_right, h₂, sub_self, zero_add] at ht
      have hy' : f u ≤ f y := hmin hy
      change f x ≤ f y
      linarith only [ht, hq, hy']
  obtain ⟨m, a, b, hK'⟩ := hK.exists_inner_halfspaces
  let B := stdOrthonormalBasis ℝ E
  let c := Sum.elim (fun i => T.adjoint (B i)) (fun (_ : Unit) => G)
  let d := Sum.elim (fun i => inner ℝ (T u) (B i)) (fun (_ : Unit) => inner ℝ G u)
  have hSys : S = {x | (∀ i, inner ℝ x (a i) ≤ b i) ∧ ∀ j, inner ℝ x (c j) = d j} := by
    ext x
    rw [hS, hK']
    simp only [mem_ofPred_eq, Sum.forall, c, d, Sum.elim_inl, Sum.elim_inr, T.adjoint_inner_right]
    refine and_congr_right fun _ => ?_
    have htest : T x = T u ↔ ∀ j, inner ℝ (T x) (B j) = inner ℝ (T u) (B j) := by
      refine ⟨fun h j => h ▸ rfl, fun h => ?_⟩
      apply B.repr.injective
      apply WithLp.ofLp_injective 2
      funext j
      simpa only [B.repr_apply_apply, real_inner_comm (B j)] using h j
    simp only [htest, real_inner_comm x G, forall_const]
  obtain ⟨L, hL, hbound⟩ := exists_pos_infDist_linearConstraints_le a c
  let C := 1 + ‖G‖ + ‖T.toContinuousLinearMap‖ +
    (∑ i, ‖a i‖) + 2 * ‖T.toContinuousLinearMap‖ * (1 + ‖G‖)
  have hC : 0 < C := by dsimp only [C]; positivity
  have hCnorm : 2 * ‖T.toContinuousLinearMap‖ * (1 + ‖G‖) ≤ C := by
    dsimp only [C]
    have hsum : 0 ≤ ∑ i, ‖a i‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    linarith only [hsum, norm_nonneg T.toContinuousLinearMap, norm_nonneg G]
  have hCΓ : ‖G‖ ≤ C := by
    dsimp only [C]
    have hs : 0 ≤ ∑ i, ‖a i‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    have hp : 0 ≤ 2 * ‖T.toContinuousLinearMap‖ * (1 + ‖G‖) := by positivity
    linarith only [hs, hp, norm_nonneg T.toContinuousLinearMap]
  have hC₁ : 1 ≤ C := by
    have h : 0 ≤ ‖G‖ + ‖T.toContinuousLinearMap‖ + (∑ i, ‖a i‖) +
        2 * ‖T.toContinuousLinearMap‖ * (1 + ‖G‖) := by positivity
    dsimp only [C]
    linarith only [h]
  have hCa (i : Fin m) : ‖a i‖ ≤ C := by
    dsimp only [C]
    have hs := Finset.single_le_sum (s := Finset.univ)
      (fun j _ => norm_nonneg (a j)) (Finset.mem_univ i)
    have hp : 0 ≤ 2 * ‖T.toContinuousLinearMap‖ * (1 + ‖G‖) := by positivity
    linarith only [hs, hp, norm_nonneg T.toContinuousLinearMap, norm_nonneg G]
  refine ⟨L * C, mul_pos hL hC, fun x => ?_⟩
  let δ := infDist x K
  let s := max 0 (f x - f u)
  let R := δ + Real.sqrt δ + s + Real.sqrt s
  have hnδ : 0 ≤ δ := infDist_nonneg
  have hns : 0 ≤ s := le_max_left _ _
  have hr : 0 ≤ R := by dsimp only [R]; positivity
  obtain ⟨y, hy, hdist⟩ := hK.isClosed.exists_infDist_eq_dist ⟨u, hu⟩ x
  have hnorm : ‖x - y‖ = δ := by rw [← dist_eq_norm, ← hdist]
  have hneg : -inner ℝ G (x - u) ≤ ‖G‖ * δ := by
    have he : inner ℝ G (x - u) = inner ℝ G (x - y) + inner ℝ G (y - u) := by
      rw [← inner_add_right, sub_add_sub_cancel]
    have hb := neg_le_of_abs_le (abs_real_inner_le_norm G (x - y))
    rw [hnorm] at hb
    linarith only [he, hb, hvariation y hy]
  have hlin : |inner ℝ G (x - u)| ≤ C * R := by
    have hp : inner ℝ G (x - u) ≤ s := by
      linarith only [htay x, hA (x - u), le_max_right (0 : ℝ) (f x - f u)]
    have hR₁ : s ≤ R := by dsimp only [R]; linarith [Real.sqrt_nonneg s, Real.sqrt_nonneg δ]
    have hR₂ : δ ≤ R := by dsimp only [R]; linarith [Real.sqrt_nonneg s, Real.sqrt_nonneg δ]
    have hc := mul_le_mul hCΓ hR₂ hnδ hC.le
    have hCR := mul_le_mul_of_nonneg_right hC₁ hr
    exact abs_le.mpr ⟨by linarith only [hneg, hc], hp.trans (hR₁.trans (by simpa using hCR))⟩
  have hQ : inner ℝ (A (x - u)) (x - u) ≤ s + ‖G‖ * δ := by
    linarith only [htay x, hneg, le_max_right (0 : ℝ) (f x - f u)]
  have hTbd : ‖T (x - u)‖ ≤ C * R := by
    have hh := positive_opNorm_bound hT (x - u)
    change ‖T (x - u)‖ ^ 2 ≤ ‖T.toContinuousLinearMap‖ * inner ℝ (T (x - u)) (x - u) at hh
    rw [hTinner] at hh
    have hq : s + ‖G‖ * δ ≤ (1 + ‖G‖) * (s + δ) := by
      nlinarith only [hnδ, mul_nonneg (norm_nonneg G) hns]
    have hbase := hh.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hQ.trans hq) (by norm_num : (0 : ℝ) ≤ 2))
      (norm_nonneg _))
    have hsq : s + δ ≤ R ^ 2 := by
      have hR : Real.sqrt s + Real.sqrt δ ≤ R := by dsimp only [R]; linarith only [hnδ, hns]
      have hR' := mul_le_mul hR hR (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hr
      nlinarith only [hR', Real.sq_sqrt hns, Real.sq_sqrt hnδ,
        mul_nonneg (Real.sqrt_nonneg s) (Real.sqrt_nonneg δ)]
    have hnsδ : 0 ≤ s + δ := add_nonneg hns hnδ
    have hC₂ : C ≤ C ^ 2 := by nlinarith only [mul_le_mul_of_nonneg_right hC₁ hC.le]
    have he : ‖T (x - u)‖ ^ 2 ≤ (C * R) ^ 2 := by
      have hcmp := mul_le_mul (hCnorm.trans hC₂) hsq hnsδ (sq_nonneg C)
      nlinarith only [hbase, hcmp]
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC.le hr)).mp he
  have hSn : S.Nonempty := ⟨u, hu, hmin⟩
  have hH := hbound b d (hSys ▸ hSn) x (C * R) (mul_nonneg hC.le hr)
    (fun i => ?_) (fun j => ?_)
  · rw [← hSys] at hH
    rw [mul_assoc]
    exact hH
  · have hy' := (hK' ▸ hy) i
    have hh := (le_abs_self (inner ℝ (x - y) (a i))).trans (abs_real_inner_le_norm _ _)
    rw [inner_sub_left, hnorm] at hh
    have hδR : δ ≤ R := by
      dsimp only [R]
      linarith [Real.sqrt_nonneg δ, Real.sqrt_nonneg s]
    have hb := mul_le_mul hδR (hCa i) (norm_nonneg _) hr
    nlinarith only [hh, hy', hb]
  · cases j with
    | inl j =>
      dsimp only [c, d, Sum.elim_inl]
      rw [T.adjoint_inner_right, ← inner_sub_left, ← map_sub]
      exact ((abs_real_inner_le_norm _ _).trans_eq
        (by rw [B.orthonormal.norm_eq_one, mul_one])).trans hTbd
    | inr j =>
      dsimp only [c, d, Sum.elim_inr]
      rw [← real_inner_comm x G, ← inner_sub_right]
      exact hlin

end FacchineiPang.Chapter06
