/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.AffineRecession
import Numlib.Analysis.Variational.Inequality.Product.Semicopositive

/-!
# Existence for semicopositive product problems

Strict semicopositivity gives quadratic growth of the positive block pairings
on a closed product cone. The growth controls the blockwise radial sublevel
under a constant shift and any perturbation with nonnegative block pairings.
-/

open Bornology Metric Set
open scoped BigOperators

namespace ProductVI

variable {ι : Type*} [Fintype ι] {E : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
  [∀ i, FiniteDimensional ℝ (E i)]

local notation "V" => PiLp 2 E

omit [Fintype ι] [∀ i, InnerProductSpace ℝ (E i)] [∀ i, FiniteDimensional ℝ (E i)] in
/-- The cone of feasible profiles in a product of pointed cones. -/
def feasibleCone (K : ∀ i, PointedCone ℝ (E i)) : PointedCone ℝ V where
  carrier := feasible fun i => (K i : Set (E i))
  zero_mem' i := by simp
  add_mem' hx hy i := (K i).add_mem (hx i) (hy i)
  smul_mem' c _ hx i := by exact (K i).smul_mem c.2 (hx i)

local notation "D(" K ")" => feasible (fun i => (K i : Set (E i)))

private theorem exists_pos_mul_norm_sq_le_sum {K : ∀ i, PointedCone ℝ (E i)}
    {A : V →ₗ[ℝ] V} (hA : IsStrictlySemicopositiveOn A D(K))
    (hcl : ∀ i, IsClosed (K i : Set (E i))) :
    ∃ δ > (0 : ℝ), ∀ x ∈ D(K),
      δ * ‖x‖ ^ 2 ≤ ∑ i, max 0 (inner ℝ (A x i) (x i)) := by
  let U : Set V := D(K) ∩ sphere 0 1
  let φ (x : V) := ∑ i, max 0 (inner ℝ (A x i) (x i))
  have hAc : Continuous A := A.continuous_of_finiteDimensional
  have hφc : Continuous φ := continuous_finsetSum _ fun i _ =>
    continuous_const.max (((PiLp.continuous_apply 2 E i).comp hAc).inner
      (PiLp.continuous_apply 2 E i))
  have hφ (x : V) (hx : x ∈ U) : 0 < φ x := by
    have hx0 : x ≠ 0 := by
      have hn := mem_sphere_zero_iff_norm.mp hx.2
      intro hx0
      simp [hx0] at hn
    obtain ⟨i, hi⟩ := hA hx.1 hx0
    exact hi.trans_le ((le_max_right _ _).trans
      (Finset.single_le_sum (f := fun j => max 0 (inner ℝ (A x j) (x j)))
        (fun j _ => le_max_left _ _) (Finset.mem_univ i)))
  obtain ⟨δ, hδ, hδU⟩ := ((isCompact_sphere (0 : V) 1).inter_left
    (isClosed_feasible hcl)).exists_forall_le' hφc.continuousOn hφ
  refine ⟨δ, hδ, fun x hx => ?_⟩
  by_cases hx0 : x = 0
  · simp [hx0]
  have hp := norm_pos_iff.mpr hx0
  let a : ℝ := ‖x‖⁻¹
  have ha : 0 < a := inv_pos.mpr hp
  have hnorm : a • x ∈ U := by
    refine ⟨?_, mem_sphere_zero_iff_norm.mpr ?_⟩
    · exact (feasibleCone K).smul_mem ha.le hx
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha, inv_mul_cancel₀ hp.ne']
  have hscale : φ (a • x) = a ^ 2 * φ x := by
    simp only [φ, A.map_smul, PiLp.smul_apply, real_inner_smul_left, real_inner_smul_right,
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    set b := inner ℝ (A x i) (x i)
    calc
      max 0 (a * (a * b)) = max 0 (a ^ 2 * b) := by congr 1; ring
      _ = a ^ 2 * max 0 b := by rw [mul_max_of_nonneg _ _ (sq_nonneg a), mul_zero]
  have hp' := hδU (a • x) hnorm
  rw [hscale] at hp'
  apply (mul_le_mul_iff_right₀ (pow_pos ha 2)).mp
  have he : a ^ 2 * (δ * ‖x‖ ^ 2) = δ := calc
    _ = δ * (a * ‖x‖) ^ 2 := by ring
    _ = δ := by rw [inv_mul_cancel₀ hp.ne', one_pow, mul_one]
  rw [he]
  exact hp'

omit [Fintype ι] in
/-- The weak radial sublevel of a strictly semicopositive linear map on a closed
product cone is bounded after a constant shift and any blockwise nonnegative perturbation. -/
theorem IsStrictlySemicopositiveOn.isBounded_weakRadialSublevel [Finite ι]
    {K : ∀ i, PointedCone ℝ (E i)} {A : V →ₗ[ℝ] V}
    (hA : IsStrictlySemicopositiveOn A D(K)) (hcl : ∀ i, IsClosed (K i : Set (E i)))
    (q : V) {H : V → V} (hH : ∀ x ∈ D(K), ∀ i, 0 ≤ inner ℝ (H x i) (x i)) :
    IsBounded (weakRadialSublevel (fun i => (K i : Set (E i))) (fun x => q + A x + H x) 0) := by
  let := Fintype.ofFinite ι
  obtain ⟨δ, hδ, hδK⟩ := exists_pos_mul_norm_sq_le_sum hA hcl
  let C : ℝ := (Fintype.card ι : ℝ) * ‖q‖
  have hC : 0 ≤ C := by unfold C; positivity
  refine isBounded_closedBall.subset (t := closedBall 0 (C / δ)) fun x hx => ?_
  rw [mem_closedBall, dist_zero_right]
  by_cases hx0 : x = 0
  · simpa [hx0] using div_nonneg hC hδ.le
  have hp := norm_pos_iff.mpr hx0
  have hrad (i : ι) := hx.2 i
  simp only [PiLp.add_apply, PiLp.zero_apply, sub_zero, inner_add_left] at hrad
  have hpair (i : ι) : inner ℝ (A x i) (x i) ≤ ‖q‖ * ‖x‖ := calc
    _ ≤ -inner ℝ (q i) (x i) := by linarith only [hrad i, hH x hx.1 i]
    _ ≤ |inner ℝ (q i) (x i)| := neg_le_abs _
    _ ≤ ‖q i‖ * ‖x i‖ := abs_real_inner_le_norm _ _
    _ ≤ _ := mul_le_mul (PiLp.norm_apply_le _ _) (PiLp.norm_apply_le _ _)
      (norm_nonneg _) (norm_nonneg _)
  have hsum : (∑ i, max 0 (inner ℝ (A x i) (x i))) ≤ C * ‖x‖ := by
    calc
      _ ≤ ∑ _i : ι, ‖q‖ * ‖x‖ := Finset.sum_le_sum fun i _ =>
        max_le (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (hpair i)
      _ = _ := by simp [C, mul_assoc]
  have hbound := (hδK x hx.1).trans hsum
  apply (le_div_iff₀ hδ).mpr
  apply (mul_le_mul_iff_left₀ hp).mp
  nlinarith only [hbound]

/-- Strict semicopositivity gives a nonempty compact solution set after every constant
shift and continuous perturbation with nonnegative block pairings on the cone. -/
theorem IsStrictlySemicopositiveOn.compact_nonempty_solutions
    {K : ∀ i, PointedCone ℝ (E i)} {A : V →ₗ[ℝ] V}
    (hA : IsStrictlySemicopositiveOn A D(K)) (hcl : ∀ i, IsClosed (K i : Set (E i)))
    (q : V) {H : V → V} (hHc : ContinuousOn H D(K))
    (hH : ∀ x ∈ D(K), ∀ i, 0 ≤ inner ℝ (H x i) (x i)) :
    let S := {x | IsVariationalInequalitySolution (fun y => q + A y + H y) 0 0 D(K) x}
    S.Nonempty ∧ IsCompact S := by
  have hcont : ContinuousOn (fun x => q + A x + H x) D(K) :=
    (continuous_const.add A.continuous_of_finiteDimensional).continuousOn.add hHc
  exact compact_nonempty_solutions_of_isBounded_weakRadialSublevel hcl
    (fun i => ((K i : ConvexCone ℝ (E i))).convex) hcont (feasibleCone K).zero_mem
    (hA.isBounded_weakRadialSublevel hcl q hH)

omit [∀ i, FiniteDimensional ℝ (E i)] in
/-- A strictly semicopositive map has trivial homogeneous kernel on a closed product cone. -/
theorem IsStrictlySemicopositiveOn.isRZero
    {K : ∀ i, PointedCone ℝ (E i)} {A : V →ₗ[ℝ] V}
    (hA : IsStrictlySemicopositiveOn A D(K)) (hcl : ∀ i, IsClosed (K i : Set (E i))) :
    AffineVI.IsRZero D(K) A := by
  change AffineVI.kernel (feasibleCone K : Set V) A = {0}
  rw [AffineVI.kernel, AffineVI.rayDirections_coe_pointedCone (feasibleCone K)
    (isClosed_feasible hcl)]
  apply eq_singleton_iff_unique_mem.mpr
  refine ⟨isVariationalInequalitySolution_zero_zero_iff.mpr
    ⟨(feasibleCone K).zero_mem, fun _ _ => by simp⟩, fun x hx => ?_⟩
  by_contra hne
  have h0 : (0 : V) ∈ D(K) := (feasibleCone K).zero_mem
  obtain ⟨i, hi⟩ := hA ((isVariationalInequalitySolution_zero_zero_iff.mp hx).1) hne
  have ht := (isVariationalInequalitySolution_zero_zero_pi_iff.mp hx i).2 0
    (by simpa only [PiLp.zero_apply] using h0 i)
  rw [zero_sub, inner_neg_right, neg_nonneg] at ht
  exact hi.not_ge ht

/-- A semicopositive map with a trivial homogeneous kernel and closed affine range
has a nonempty bounded solution set for every constant shift. -/
theorem IsSemicopositiveOn.nonempty_bounded_solutions_of_isRZero_of_isClosed_range
    {K : ∀ i, PointedCone ℝ (E i)} {A : V →ₗ[ℝ] V}
    (hA : IsSemicopositiveOn A D(K)) (hcl : ∀ i, IsClosed (K i : Set (E i)))
    (hR : AffineVI.IsRZero D(K) A) (hRc : IsClosed (AffineVI.range D(K) A)) (q : V) :
    let S := {x | IsVariationalInequalitySolution (fun y => q + A y) 0 0 D(K) x}
    S.Nonempty ∧ IsBounded S := by
  have hcK : IsClosed (feasibleCone K : Set V) := isClosed_feasible hcl
  obtain ⟨c, hc, hnorm⟩ :=
    (AffineVI.isRZero_iff_exists_norm_bound (feasibleCone K) hcK A).mp hR
  have hq : q ∈ AffineVI.range D(K) A := by
    rw [← hRc.closure_eq]
    apply Metric.mem_closure_iff.mpr
    intro r hr
    let L := 2 * c * ‖q‖ + 1
    have hL : 0 < L := by unfold L; positivity
    let ε := min ((2 * c)⁻¹) (r / L)
    have hε : 0 < ε := lt_min (inv_pos.mpr (by positivity)) (div_pos hr hL)
    have hεc : c * ε ≤ 1 / 2 := by
      have he : 0 < 2 * c := by positivity
      calc
        c * ε ≤ c * (2 * c)⁻¹ :=
          mul_le_mul_of_nonneg_left (min_le_left _ _) hc.le
        _ = 1 / 2 := by field_simp
    let B := A + ε • LinearMap.id
    have hB : IsStrictlySemicopositiveOn B D(K) := hA.isStrictlySemicopositiveOn_add_id hε
    obtain ⟨x, hx⟩ := (hB.compact_nonempty_solutions hcl q (H := fun _ => 0)
      continuousOn_const (fun _ _ _ => by simp)).1
    have hx' : IsVariationalInequalitySolution (fun y => (q + ε • x) + A y)
        0 0 (feasibleCone K : Set V) x := by
      change IsVariationalInequalitySolution (fun y => q + B y + 0) 0 0 D(K) x at hx
      rw [isVariationalInequalitySolution_zero_zero_iff] at hx ⊢
      refine ⟨hx.1, fun y hy => ?_⟩
      have he : (q + ε • x) + A x = q + B x + 0 := by
        simp only [B, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, add_zero]
        abel
      rw [he]
      exact hx.2 y hy
    refine ⟨q + ε • x, ⟨x, hx'⟩, ?_⟩
    have hupper : ‖x‖ ≤ c * (‖q‖ + ε * ‖x‖) := by
      refine (hnorm (q + ε • x) x hx').trans (mul_le_mul_of_nonneg_left ?_ hc.le)
      exact (norm_add_le _ _).trans_eq (by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε])
    have hxb : ‖x‖ ≤ 2 * c * ‖q‖ := by
      have hh := mul_le_mul_of_nonneg_right hεc (norm_nonneg x)
      nlinarith only [hupper, hh]
    rw [dist_comm, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hε]
    have hratio : ‖x‖ / L < 1 := (div_lt_iff₀ hL).mpr (by unfold L; linarith only [hxb])
    calc
      ε * ‖x‖ ≤ (r / L) * ‖x‖ := mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)
      _ = r * (‖x‖ / L) := by ring
      _ < r * 1 := mul_lt_mul_of_pos_left hratio hr
      _ = r := mul_one _
  exact ⟨hq, AffineVI.isBounded_solutions_of_isRZero
    (convex_feasible fun i => ((K i : ConvexCone ℝ (E i))).convex) hcK hR⟩

end ProductVI
