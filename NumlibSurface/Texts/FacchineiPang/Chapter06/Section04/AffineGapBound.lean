/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Convex.Polyhedral.ConeDual
import Numlib.Analysis.Convex.Polyhedral.FiberErrorBound
import Numlib.Analysis.Variational.Inequality.Affine
import Numlib.Analysis.Variational.Inequality.CriticalCone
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

/-- The frozen lower-bound set (6.4.7) of [facchinei2003finite].
The universal bound is equivalent to comparison with the infimum of
the tested linear objective. -/
def affineVIFrozenSet (A : E →ₗ[ℝ] E) (q u : E) (K : Set E) : Set E :=
  {x ∈ K | ∀ y ∈ K, inner ℝ (q + (A + A.adjoint) u) x - inner ℝ (A u) u ≤
    inner ℝ (q + A x) y}

omit [FiniteDimensional ℝ E] in
/-- The linear primal-gap error bound in (6.4.8) of [facchinei2003finite]. -/
def IsLinearPrimalGapErrorBound (K : Set E) (F : E → E) : Prop :=
  ∃ L > (0 : ℝ), ∀ x ∈ K,
    (infDist x {y | IsVariationalInequalitySolution F 0 0 K y} : EReal) ≤
      (L : EReal) * variationalInequalityGap K F x

private theorem affineVIFrozenSet_inter_symm (A : E →ₗ[ℝ] E) (q : E) {K : Set E} {u : E}
    (hA : ∀ d, 0 ≤ inner ℝ (A d) d)
    (hu : IsVariationalInequalitySolution (fun x => q + A x) 0 0 K u) :
    {x | IsVariationalInequalitySolution (fun x => q + A x) 0 0 K x} =
      affineVIFrozenSet A q u K ∩ {x | (A + A.adjoint) x = (A + A.adjoint) u} := by
  ext x
  rw [mem_ofPred_eq, isVariationalInequalitySolution_affine_iff hA hu]
  change _ ↔ (x ∈ K ∧ _) ∧ _
  refine ⟨fun ⟨hx, hT, hi⟩ => ⟨⟨hx, fun y hy => ?_⟩, hT⟩, ?_⟩
  · have he : inner ℝ (q + (A + A.adjoint) u) x - inner ℝ (A u) u =
        inner ℝ q x + inner ℝ (A u) u := by
      rw [← affine_quadratic_eq_of_symm_eq hT, ← hT, inner_add_left, symmPart_inner]
      ring
    rw [he]
    exact hi y hy
  · rintro ⟨⟨hx, hi⟩, hT⟩
    refine ⟨hx, hT, fun y hy => ?_⟩
    have hh := hi y hy
    rw [← hT, inner_add_left, symmPart_inner] at hh
    linarith only [hh, affine_quadratic_eq_of_symm_eq hT]

/-- Theorem 6.4.6(a)⇒(b) of [facchinei2003finite]. A nondegenerate
reference solution makes the frozen lower bound characterize all solutions. -/
theorem affineVIFrozenSet_eq_of_nondegenerate (A : E →ₗ[ℝ] E) (q : E) {K : Set E}
    (hA : ∀ d, 0 ≤ inner ℝ (A d) d) (hK : Convex ℝ K) {u : E}
    (hu : IsNondegenerateVISolution K (fun x => q + A x) u) :
    {x | IsVariationalInequalitySolution (fun x => q + A x) 0 0 K x} =
      affineVIFrozenSet A q u K := by
  let F := fun x => q + A x
  let σ := inner ℝ (A u) u
  let T := A + A.adjoint
  have ⟨huK, huVI⟩ := isVariationalInequalitySolution_zero_zero_iff.mp hu.1
  have ⟨S, hS⟩ := (isNondegenerateVISolution_iff_criticalConeAt_submodule hK hu.1).1.mp hu
  apply subset_antisymm
  · rw [affineVIFrozenSet_inter_symm A q hA hu.1]
    exact inter_subset_left
  · intro x hx
    obtain ⟨hx, hi⟩ := hx
    have he : inner ℝ (q + T u) x - σ - inner ℝ (F x) u = inner ℝ (F u) (x - u) := by
      simp only [T, σ, F, LinearMap.add_apply, inner_add_left, inner_sub_right,
        A.adjoint_inner_left, real_inner_comm u (A x)]
      ring
    have hzero : inner ℝ (F u) (x - u) = 0 := by
      linarith only [he, hi u huK, huVI x hx]
    have hd : x - u ∈ criticalConeAt K u (-F u) := by
      refine ⟨sub_mem_posTangentConeAt_of_segment_subset (hK.segment_subset huK hx), ?_⟩
      change inner ℝ (x - u) (-F u) = 0
      rw [inner_neg_right, ← real_inner_comm (x - u) (F u), hzero, neg_zero]
    change criticalConeAt K u (-F u) = (S : Set E) at hS
    have hneg : -(x - u) ∈ criticalConeAt K u (-F u) := by
      rw [hS] at hd ⊢
      exact S.neg_mem hd
    have hlinear (y : E) (hy : y ∈ K) : 0 ≤ inner ℝ (F x) (y - u) := by
      have h := hi y hy
      change inner ℝ (q + T u) x - σ ≤ inner ℝ (F x) y at h
      rw [inner_sub_right]
      linarith only [he, hzero, h]
    have hᵣ := inner_nonneg_on_posTangentConeAt (hlinear) hneg.1
    rw [inner_neg_right] at hᵣ
    exact isVariationalInequalitySolution_zero_zero_iff.mpr ⟨hx, fun y hy => by
      rw [inner_sub_right]
      have hy' := hlinear y hy
      rw [inner_sub_right] at hy' hᵣ
      linarith only [hy', hᵣ]⟩

set_option maxHeartbeats 4000000 in
-- Use the same finite point and ray inequalities with or without the invariant equations.
private theorem affineGap_polyhedral_bound (A : E →ₗ[ℝ] E) (q : E) {K : Set E}
    (hA : ∀ d, 0 ≤ inner ℝ (A d) d) (hK : Polyhedral K) {u : E}
    (hu : IsVariationalInequalitySolution (fun y => q + A y) 0 0 K u) (symm : Bool) :
    let F := fun y => q + A y
    let T := A + A.adjoint
    let S := affineVIFrozenSet A q u K ∩ {x | symm = true → T x = T u}
    ∃ L > (0 : ℝ), ∀ x ∈ K, variationalInequalityGap K F x ≠ ⊤ →
      infDist x S ≤ L * ((variationalInequalityGap K F x).toReal +
        if symm = true then ‖T x - T u‖ else 0) := by
  classical
  let F := fun y => q + A y
  let T := A + A.adjoint
  let S := affineVIFrozenSet A q u K ∩ {x | symm = true → T x = T u}
  have huK := (isVariationalInequalitySolution_zero_zero_iff.mp hu).1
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
  have hRays (x : E) (bound : ℝ) (h : ∀ y ∈ K, bound ≤ inner ℝ (F x) y) (d : D) :
      0 ≤ inner ℝ (F x) (d : E) := by
    by_contra! hd
    let t := (inner ℝ (F x) u - bound + 1) / (-inner ℝ (F x) (d : E))
    have hpos : 0 < -inner ℝ (F x) (d : E) := neg_pos.mpr hd
    have ht : 0 ≤ t := div_nonneg (by linarith only [h u huK]) hpos.le
    have hh := h _ (hRay d ht)
    rw [inner_add_right, real_inner_smul_right] at hh
    have he := div_mul_cancel₀ (inner ℝ (F x) u - bound + 1) hpos.ne'
    change t * (-inner ℝ (F x) (d : E)) = _ at he
    linarith only [hh, he]
  have hSchar (x : E) : x ∈ S ↔ x ∈ K ∧ (symm = true → T x = T u) ∧
      (∀ p, inner ℝ x (aP p) ≤ bP p) ∧ ∀ d, inner ℝ x (aD d) ≤ bD d := by
    let b₀ := inner ℝ (q + T u) x - σ
    have hp₀ (p : P) : inner ℝ x (aP p) - bP p = b₀ - inner ℝ (F x) (p : E) := by
      rw [hPcalc, ← affine_gap_frozenQuadratic A q u x, inner_sub_right]
      dsimp only [b₀, T, σ, F]
      ring
    change (x ∈ K ∧ (∀ y ∈ K, b₀ ≤ inner ℝ (F x) y)) ∧ _ ↔ _
    constructor
    · rintro ⟨⟨hx, h⟩, hT⟩
      refine ⟨hx, hT, fun p => sub_nonpos.mp ?_, fun d => sub_nonpos.mp ?_⟩
      · rw [hp₀]
        exact sub_nonpos.mpr (h p (hPk p))
      · rw [hDcalc, neg_nonpos]
        exact hRays x b₀ h d
    · rintro ⟨hx, hT, hP, hD⟩
      refine ⟨⟨hx, ?_⟩, hT⟩
      intro y hy
      let L := (innerSL ℝ (F x)).toLinearMap
      obtain ⟨p, hp, d, hd, rfl⟩ := hpd ▸ hy
      have hhp : b₀ ≤ L p := by
        apply convexHull_min (fun w hw => ?_) (convex_halfSpace_ge L.isLinear _) hp
        have h := sub_nonpos.mpr (hP ⟨w, hw⟩)
        rw [hp₀] at h
        exact sub_nonpos.mp h
      have hhd : 0 ≤ L d := by
        have hsub : PointedCone.hull ℝ (D : Set E) ≤
            (PointedCone.positive ℝ ℝ).comap L :=
          Submodule.span_le.mpr fun e he => by
            have hh := sub_nonpos.mpr (hD ⟨e, he⟩)
            rw [hDcalc] at hh
            exact neg_nonpos.mp hh
        exact hsub hd
      change b₀ ≤ L (p + d)
      rw [map_add]
      linarith only [hhp, hhd]
  obtain ⟨m, a, b, hk⟩ := hK.exists_inner_halfspaces
  let aI : Fin m ⊕ (P ⊕ D) → E := Sum.elim a (Sum.elim aP aD)
  let bI : Fin m ⊕ (P ⊕ D) → ℝ := Sum.elim b (Sum.elim bP bD)
  let B := stdOrthonormalBasis ℝ E
  let c := fun i => if symm = true then T.adjoint (B i) else 0
  let e := fun i => if symm = true then inner ℝ (T u) (B i) else 0
  have hSys : S = {x | (∀ i, inner ℝ x (aI i) ≤ bI i) ∧ ∀ j, inner ℝ x (c j) = e j} := by
    ext x
    rw [hSchar, hk]
    simp only [mem_ofPred_eq, Sum.forall, aI, bI, Sum.elim_inl, Sum.elim_inr]
    have htest : (∀ j, inner ℝ x (c j) = e j) ↔ (symm = true → T x = T u) := by
      cases symm
      · simp [c, e]
      · simp only [c, e, ite_true, true_implies, T.adjoint_inner_right]
        refine ⟨fun h => ?_, fun h j => h ▸ rfl⟩
        apply B.repr.injective
        apply WithLp.ofLp_injective 2
        funext j
        simpa only [B.repr_apply_apply, real_inner_comm (B j)] using h j
    rw [htest]
    tauto
  obtain ⟨L, hL, hbound⟩ := exists_pos_infDist_linearConstraints_le aI c
  refine ⟨L, hL, fun x hx hgTop => ?_⟩
  let g := (variationalInequalityGap K F x).toReal
  have hgn : 0 ≤ g := EReal.toReal_nonneg (variationalInequalityGap_nonneg hx)
  have hgcoe : (g : EReal) = variationalInequalityGap K F x :=
    EReal.coe_toReal hgTop (ne_bot_of_le_ne_bot (by simp) (variationalInequalityGap_nonneg hx))
  have hg (y : E) (hy : y ∈ K) : inner ℝ (F x) (x - y) ≤ g := by
    apply EReal.coe_le_coe_iff.mp
    rw [hgcoe, variationalInequalityGap_apply]
    exact le_iSup₂ (f := fun y _ => (inner ℝ (F x) (x - y) : EReal)) y hy
  have hin (d : D) : 0 ≤ inner ℝ (F x) (d : E) := hRays x (inner ℝ (F x) x - g)
    (fun y hy => by simpa only [inner_sub_right, sub_le_iff_le_add, add_comm] using hg y hy) d
  let r := g + if symm = true then ‖T x - T u‖ else 0
  have hr' : g ≤ r := by dsimp only [r]; split <;> simp
  have hr : 0 ≤ r := hgn.trans hr'
  have huS : u ∈ {x | IsVariationalInequalitySolution F 0 0 K x} := hu
  rw [affineVIFrozenSet_inter_symm A q hA hu] at huS
  have hSn : S.Nonempty := ⟨u, huS.1, fun _ => rfl⟩
  have hH := hbound bI e (hSys ▸ hSn) x _ hr (fun i => ?_) (fun j => ?_)
  · rwa [← hSys] at hH
  · cases i with
    | inl i =>
      exact (sub_nonpos.mpr ((hk ▸ hx) i)).trans hr
    | inr i =>
      cases i with
      | inl p =>
        dsimp only [aI, bI, Sum.elim_inr, Sum.elim_inl]
        rw [hPcalc]
        linarith only [hg p (hPk p), hA (x - u), hr']
      | inr d =>
        dsimp only [aI, bI, Sum.elim_inr]
        rw [hDcalc]
        exact (neg_nonpos.mpr (hin d)).trans hr
  · cases symm
    · simpa [c, e] using hr
    · simp only [c, e, r, ite_true, T.adjoint_inner_right, ← inner_sub_left]
      have hj := abs_real_inner_le_norm (T x - T u) (B j)
      rw [B.orthonormal.norm_eq_one, mul_one] at hj
      exact hj.trans (le_add_of_nonneg_left hgn)

/-- Theorem 6.4.6(b)⇒(c) of [facchinei2003finite]. If the frozen system
already characterizes solutions, Hoffman gives a linear error bound. -/
theorem isLinearPrimalGapErrorBound_of_affineVIFrozenSet_eq (A : E →ₗ[ℝ] E) (q : E)
    {K : Set E} (hA : ∀ d, 0 ≤ inner ℝ (A d) d) (hK : Polyhedral K) {u : E}
    (hu : IsVariationalInequalitySolution (fun x => q + A x) 0 0 K u)
    (hS : {x | IsVariationalInequalitySolution (fun x => q + A x) 0 0 K x} =
      affineVIFrozenSet A q u K) :
    IsLinearPrimalGapErrorBound K (fun x => q + A x) := by
  obtain ⟨L, hL, h⟩ := affineGap_polyhedral_bound A q hA hK hu false
  refine ⟨L, hL, fun x hx => ?_⟩
  let g := variationalInequalityGap K (fun x => q + A x) x
  change (infDist x _ : EReal) ≤ (L : EReal) * g
  by_cases hg : g = ⊤
  · rw [hg, EReal.coe_mul_top_of_pos hL]
    exact le_top
  · have h' := h x hx hg
    have he : affineVIFrozenSet A q u K ∩ {x | false = true →
        (A + A.adjoint) x = (A + A.adjoint) u} = affineVIFrozenSet A q u K := by simp
    rw [he, ← hS] at h'
    simp only [Bool.false_eq_true, ite_false, add_zero] at h'
    have hge : (g.toReal : EReal) = g := EReal.coe_toReal hg
      (ne_bot_of_le_ne_bot (by simp) (variationalInequalityGap_nonneg hx))
    have h'' := EReal.coe_le_coe_iff.mpr h'
    rw [EReal.coe_mul, hge] at h''
    exact h''

private theorem monotoneAffine_gap_le (A : E →ₗ[ℝ] E) (q : E) {K : Set E}
    (hA : ∀ d, 0 ≤ inner ℝ (A d) d) (hK : Polyhedral K)
    (hne : {x | IsVariationalInequalitySolution (fun y => q + A y) 0 0 K x}.Nonempty) :
    ∃ L > (0 : ℝ), ∀ x ∈ K, variationalInequalityGap K (fun y => q + A y) x ≠ ⊤ →
      infDist x {x | IsVariationalInequalitySolution (fun y => q + A y) 0 0 K x} ≤
        L * ((variationalInequalityGap K (fun y => q + A y) x).toReal +
          Real.sqrt (variationalInequalityGap K (fun y => q + A y) x).toReal) := by
  let F := fun y => q + A y
  let T := A + A.adjoint
  obtain ⟨u, hu⟩ := hne
  change IsVariationalInequalitySolution F 0 0 K u at hu
  have ⟨huK, huVI⟩ := isVariationalInequalitySolution_zero_zero_iff.mp hu
  obtain ⟨L, hL, h⟩ := affineGap_polyhedral_bound A q hA hK hu true
  obtain ⟨C, hC, hsymbound⟩ := exists_symmPart_norm_bound A hA
  refine ⟨L * (1 + C), mul_pos hL (by linarith only [hC]), fun x hx hgTop => ?_⟩
  let g := (variationalInequalityGap K F x).toReal
  have hgn : 0 ≤ g := EReal.toReal_nonneg (variationalInequalityGap_nonneg hx)
  have hgcoe : (g : EReal) = variationalInequalityGap K F x :=
    EReal.coe_toReal hgTop (ne_bot_of_le_ne_bot (by simp) (variationalInequalityGap_nonneg hx))
  have hg : inner ℝ (F x) (x - u) ≤ g := by
    apply EReal.coe_le_coe_iff.mp
    rw [hgcoe, variationalInequalityGap_apply]
    exact le_iSup₂ (f := fun y _ => (inner ℝ (F x) (x - y) : EReal)) u huK
  have hq : inner ℝ (A (x - u)) (x - u) ≤ g := by
    have he : A (x - u) = F x - F u := by simp only [map_sub, F]; abel
    rw [he, inner_sub_left]
    linarith only [hg, huVI x hx]
  have hTnorm : ‖T x - T u‖ ≤ C * Real.sqrt g := by
    rw [← map_sub]
    exact (hsymbound (x - u)).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hq) hC)
  have h' := h x hx hgTop
  simp only [ite_true, true_implies] at h'
  rw [← affineVIFrozenSet_inter_symm A q hA hu] at h'
  apply h'.trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hL.le
  nlinarith only [hTnorm, mul_nonneg hC hgn, Real.sqrt_nonneg g]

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

/-- **Corollary 6.4.8** of [facchinei2003finite]. A nondegenerate affine
complementarity solution gives a linear bound in the primal and dual
cone distances and the positive complementarity product. -/
theorem corollary_6_4_8 {K : Set E} (hK : PolyhedralCone K) (A : E →ₗ[ℝ] E) (q : E)
    (hA : ∀ d, 0 ≤ inner ℝ (A d) d) {u : E}
    (hu : IsNondegenerateVISolution K (fun x => q + A x) u) :
    let F := fun x => q + A x
    let D : Set E := PointedCone.dual (innerₗ E) K
    ∃ c > (0 : ℝ), ∀ x,
      infDist x {y | Complementarity.IsSolution K F y} ≤
        c * (infDist x K + infDist (F x) D + max 0 (inner ℝ x (F x))) := by
  let F := fun x => q + A x
  let D : Set E := PointedCone.dual (innerₗ E) K
  let S := {y | Complementarity.IsSolution K F y}
  let G := q + (A + A.adjoint) u
  let σ := inner ℝ (A u) u
  obtain ⟨huK, huVI⟩ := isVariationalInequalitySolution_zero_zero_iff.mp hu.1
  have hzero : (0 : E) ∈ K := hK.zero_mem
  have hc : ConvexAnalysis.IsCone K := by
    obtain ⟨s, hs⟩ := hK
    intro a ha x hx
    rw [hs] at hx ⊢
    intro φ hφ
    rw [map_smul, smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos ha.le (hx φ hφ)
  have hS : S = affineVIFrozenSet A q u K := by
    rw [← affineVIFrozenSet_eq_of_nondegenerate A q hA hK.polyhedral.convex hu]
    ext x
    exact (Complementarity.isVariationalInequalitySolution_iff hc hzero).symm
  have hFrozen : affineVIFrozenSet A q u K = {x ∈ K | F x ∈ D ∧ inner ℝ G x ≤ σ} := by
    ext x
    change (x ∈ K ∧ (∀ y ∈ K, inner ℝ G x - σ ≤ inner ℝ (F x) y)) ↔ _
    refine and_congr_right fun _ => ?_
    constructor
    · intro h
      have hzero' := h 0 hzero
      rw [inner_zero_right] at hzero'
      refine ⟨PointedCone.mem_dual.mpr (fun {y} hy => ?_), sub_nonpos.mp hzero'⟩
      rw [innerₗ_apply_apply, ← real_inner_comm y (F x)]
      by_contra! hn
      let t := (σ - inner ℝ G x + 1) / (-inner ℝ (F x) y)
      have hden : 0 < -inner ℝ (F x) y := neg_pos.mpr hn
      have ht : 0 < t := div_pos (by linarith only [hzero']) hden
      have hh := h _ (hc ht hy)
      rw [real_inner_smul_right] at hh
      have he := div_mul_cancel₀ (σ - inner ℝ G x + 1) hden.ne'
      change t * (-inner ℝ (F x) y) = _ at he
      linarith only [hh, he]
    · rintro ⟨hdual, hG⟩ y hy
      have hip := PointedCone.mem_dual.mp hdual hy
      rw [innerₗ_apply_apply, ← real_inner_comm y (F x)] at hip
      linarith only [hip, hG]
  have hD : Polyhedral D := polyhedral_dual_of_polyhedralCone hK
  obtain ⟨m, a, b, hk⟩ := hK.polyhedral.exists_inner_halfspaces
  obtain ⟨n, w, e, he⟩ := hD.exists_inner_halfspaces
  let c : Fin m ⊕ (Fin n ⊕ Unit) → E := Sum.elim a (Sum.elim (fun i => A.adjoint (w i)) fun _ => G)
  let d : Fin m ⊕ (Fin n ⊕ Unit) → ℝ :=
    Sum.elim b (Sum.elim (fun i => e i - inner ℝ q (w i)) fun _ => σ)
  have hSys : S = {x | ∀ i, inner ℝ x (c i) ≤ d i} := by
    rw [hS, hFrozen]
    ext x
    simp only [hk, he, mem_ofPred_eq, Sum.forall, c, d, Sum.elim_inl, Sum.elim_inr,
      A.adjoint_inner_right, forall_const]
    refine and_congr_right fun _ => and_congr ?_ (by rw [real_inner_comm x G])
    apply forall_congr' fun i => ?_
    dsimp only [F]
    rw [inner_add_left]
    constructor <;> intro h <;> linarith only [h]
  obtain ⟨L, hL, hbound⟩ := exists_pos_infDist_halfspaces_le c
  let N := 1 + (∑ i, ‖a i‖) + ∑ j, ‖w j‖
  have hN : 0 < N := by dsimp only [N]; positivity
  have hN₁ : 1 ≤ N := by
    dsimp only [N]
    have ha₀ : 0 ≤ ∑ i, ‖a i‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    have hw₀ : 0 ≤ ∑ i, ‖w i‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    linarith only [ha₀, hw₀]
  have hNa (i : Fin m) : ‖a i‖ ≤ N := by
    dsimp only [N]
    have ht := Finset.single_le_sum (s := Finset.univ) (fun j _ => norm_nonneg (a j))
      (Finset.mem_univ i)
    have hn : 0 ≤ ∑ i, ‖w i‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    linarith only [ht, hn]
  have hNw (i : Fin n) : ‖w i‖ ≤ N := by
    dsimp only [N]
    have ht := Finset.single_le_sum (s := Finset.univ) (fun j _ => norm_nonneg (w j))
      (Finset.mem_univ i)
    have hn : 0 ≤ ∑ i, ‖a i‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    linarith only [ht, hn]
  have huS : u ∈ S := (Complementarity.isVariationalInequalitySolution_iff hc hzero).mp hu.1
  have huD : F u ∈ D := huS.1.2
  refine ⟨L * N, mul_pos hL hN, fun x => ?_⟩
  let δ := infDist x K
  let ε := infDist (F x) D
  let g := max 0 (inner ℝ x (F x))
  let r := δ + ε + g
  have hnδ : 0 ≤ δ := infDist_nonneg
  have hnε : 0 ≤ ε := infDist_nonneg
  have hng : 0 ≤ g := le_max_left _ _
  have hr : 0 ≤ r := by dsimp only [r]; positivity
  obtain ⟨y, hy, hdy⟩ := hK.polyhedral.isClosed.exists_infDist_eq_dist ⟨u, huK⟩ x
  obtain ⟨z, hz, hdz⟩ := hD.isClosed.exists_infDist_eq_dist ⟨F u, huD⟩ (F x)
  have hH := hbound d (hSys ▸ (show S.Nonempty from ⟨u, huS⟩)) x (N * r)
    (mul_nonneg hN.le hr) (fun i => ?_)
  · rw [← hSys] at hH
    rw [mul_assoc]
    exact hH
  · rcases i with i | i
    · have hrow := (hk ▸ hy) i
      have hd := real_inner_le_norm (x - y) (a i)
      rw [inner_sub_left, ← dist_eq_norm, ← hdy] at hd
      have hh : δ ≤ r := by dsimp only [r]; linarith only [hnε, hng]
      have hm := mul_le_mul hh (hNa i) (norm_nonneg _) hr
      dsimp only [c, d, Sum.elim_inl]
      nlinarith only [hrow, hd, hm]
    · rcases i with i | i
      · have hrow := (he ▸ hz) i
        have hd := real_inner_le_norm (F x - z) (w i)
        rw [inner_sub_left, ← dist_eq_norm, ← hdz] at hd
        have hh : ε ≤ r := by dsimp only [r]; linarith only [hnδ, hng]
        have hm := mul_le_mul hh (hNw i) (norm_nonneg _) hr
        dsimp only [c, d, Sum.elim_inr, Sum.elim_inl]
        rw [A.adjoint_inner_right]
        dsimp only [F] at hd
        rw [inner_add_left] at hd
        nlinarith only [hrow, hd, hm]
      · have hh := affine_gap_frozenQuadratic A q u x
        change inner ℝ (F x) x - (inner ℝ G x - σ) = _ at hh
        have hle : inner ℝ G x - σ ≤ g := by
          linarith only [hh, hA (x - u), le_max_right (0 : ℝ) (inner ℝ x (F x)),
            real_inner_comm x (F x)]
        have hg : g ≤ r := by dsimp only [r]; linarith only [hnδ, hnε]
        have hNr := mul_le_mul_of_nonneg_right hN₁ hr
        dsimp only [c, d, Sum.elim_inr]
        rw [← real_inner_comm x G]
        exact hle.trans (hg.trans (by simpa using hNr))

end FacchineiPang.Chapter06
