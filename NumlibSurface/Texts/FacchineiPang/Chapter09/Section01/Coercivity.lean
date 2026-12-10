/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Complementarity.Connectedness
import Numlib.Analysis.Variational.Inequality.Complementarity.MinSelection
import Numlib.Analysis.Variational.Inequality.Complementarity.Merit.SuperlinearProduct
import Numlib.Analysis.Variational.Inequality.Complementarity.Merit.General
import Numlib.Optimization.FischerBurmeister.Estimates
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import Numlib.LinearAlgebra.Matrix.Semicopositive
import Numlib.Analysis.Variational.Inequality.Product.PFunctions

/-!
# Affine complementarity merit coercivity

Source: [facchinei2003finite], Volume II, Example 9.1.25 and Proposition 9.1.26,
printed page 827.
-/

open Bornology Complementarity Filter Matrix Metric Numlib.Optimization Set Topology

namespace FacchineiPang.Chapter09

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

private theorem tendsto_const_field_fischerBurmeister :
    Tendsto (fun x : ℝ ↦ fischerBurmeister x 1) atTop (𝓝 (-1)) := by
  let r (x : ℝ) := √(x ^ 2 + 1)
  have hden : Tendsto (fun x : ℝ ↦ r x + x) atTop atTop :=
    tendsto_atTop_mono (fun x ↦ le_add_of_nonneg_left (Real.sqrt_nonneg _)) tendsto_id
  have h := (tendsto_inv_atTop_zero.comp hden).sub_const 1
  simp only [zero_sub] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  have hv : 0 < r x + x := add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _)
    (zero_lt_one.trans_le hx)
  have he : (r x + x)⁻¹ = r x - x := by
    rw [← one_div, div_eq_iff hv.ne']
    have hr : (r x) ^ 2 = x ^ 2 + 1 := Real.sq_sqrt (by positivity)
    nlinarith only [hr]
  change (r x + x)⁻¹ - 1 = _
  rw [he]
  simp [r, fischerBurmeister]

/-- Example 9.1.25. The solution is unique but the half-square merit
has an unbounded sublevel. Its limit at positive infinity is one half
under the normalization specified in the chapter. -/
theorem example_9_1_25 :
    (∀ x : ℝ, (0 ≤ x ∧ 0 ≤ (1 : ℝ) ∧ x * 1 = 0) ↔ x = 0) ∧
    Tendsto (fun x : ℝ ↦ fischerBurmeister x 1 ^ 2 / 2) atTop (𝓝 (1 / 2 : ℝ)) ∧
    ¬ IsBounded {x : ℝ | fischerBurmeister x 1 ^ 2 / 2 ≤ 1} := by
  have hlim : Tendsto (fun x : ℝ ↦ fischerBurmeister x 1 ^ 2 / 2) atTop (𝓝 (1 / 2 : ℝ)) := by
    simpa using (tendsto_const_field_fischerBurmeister.pow 2).div_const 2
  refine ⟨fun x ↦ ⟨fun h ↦ by simpa only [mul_one] using h.2.2,
    fun h ↦ by simp [h]⟩, hlim, ?_⟩
  · intro hB
    obtain ⟨C, hC⟩ := hB.exists_norm_le
    have he := hlim.eventually (gt_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num))
    obtain ⟨x, hxC, hxs⟩ := ((eventually_gt_atTop C).and he).exists
    exact hxC.not_ge ((le_abs_self x).trans (hC x hxs.le))

private theorem orthoNaturalMap_eq_min (F : E → E) (x : E) :
    variationalInequalityNaturalMap (nonnegOrthant (Fin n)) F x = minResidual id F x := by
  rw [variationalInequalityNaturalMap, bestApprox_nonnegOrthant]
  ext i
  simp only [PiLp.sub_apply, minResidual_apply, id_eq]
  rcases le_total (x i) (F x i) with h | h
  · rw [max_eq_left (sub_nonpos.mpr h), sub_zero, min_eq_left h]
  · rw [max_eq_right (sub_nonneg.mpr h), sub_sub_cancel, min_eq_right h]

private theorem tendsto_cobounded_iff_isNormCoerciveOn {G : E → E} :
    Tendsto (fun x ↦ ‖G x‖) (cobounded E) atTop ↔ IsNormCoerciveOn G univ := by
  constructor
  · intro h r
    have h' : {x | r + 1 ≤ ‖G x‖} ∈ cobounded E := Filter.tendsto_atTop.mp h (r + 1)
    exact (isBounded_compl_iff.mpr h').subset fun x hx ↦ by
      intro hn
      have hrx : r + 1 ≤ ‖G x‖ := hn
      linarith only [hx.2, hrx]
  · intro h
    apply Filter.tendsto_atTop.mpr
    intro r
    have he : {x : E | r < ‖G x‖} ∈ cobounded E := isBounded_compl_iff.mp (by
      simpa only [mem_univ, true_and, Set.compl_ofPred, not_lt] using h r)
    filter_upwards [he] with x hx
    exact (show r < ‖G x‖ from hx).le

private theorem tendsto_halfSq_atTop_iff {a : E → ℝ} (ha : ∀ x, 0 ≤ a x) :
    Tendsto (fun x ↦ a x ^ 2 / 2) (cobounded E) atTop ↔ Tendsto a (cobounded E) atTop := by
  constructor
  · intro h
    apply Filter.tendsto_atTop.mpr
    intro r
    filter_upwards [Filter.tendsto_atTop.mp h (r ^ 2 / 2)] with x hx
    by_cases hr : 0 ≤ r
    · exact (sq_le_sq₀ hr (ha x)).mp (by linarith only [hx])
    · exact (le_of_not_ge hr).trans (ha x)
  · intro h
    apply (Filter.Tendsto.const_mul_atTop (by norm_num : 0 < (1 / 2 : ℝ))
      ((tendsto_pow_atTop two_ne_zero).comp h)).congr
    intro x
    change (1 / 2 : ℝ) * a x ^ 2 = a x ^ 2 / 2
    ring

private theorem norm_min_fb_comparison (F : E → E) (x : E) :
    2 / (2 + √(2 : ℝ)) * ‖minResidual id F x‖ ≤ ‖fischerBurmeisterResidual F x‖ ∧
      ‖fischerBurmeisterResidual F x‖ ≤ (2 + √(2 : ℝ)) * ‖minResidual id F x‖ := by
  let c : ℝ := 2 / (2 + √(2 : ℝ))
  let C : ℝ := 2 + √(2 : ℝ)
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hcomp {a : ℝ} {u v : E} (ha : 0 ≤ a) (h : ∀ i, a * |u i| ≤ |v i|) :
      a * ‖u‖ ≤ ‖v‖ := by
    rw [← sq_le_sq₀ (mul_nonneg ha (norm_nonneg _)) (norm_nonneg _),
      mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ by
      have hh := pow_le_pow_left₀ (mul_nonneg ha (abs_nonneg _)) (h i) 2
      rwa [mul_pow, sq_abs, sq_abs] at hh
  refine ⟨hcomp hc (fun i ↦ (abs_fischerBurmeister_bounds_min (x i) (F x i)).1), ?_⟩
  have h := hcomp (a := 1) (u := fischerBurmeisterResidual F x)
    (v := C • minResidual id F x) zero_le_one (fun i ↦ ?_)
  · simpa only [one_mul, norm_smul, Real.norm_eq_abs, abs_of_nonneg hC] using h
  · change 1 * |fischerBurmeister (x i) (F x i)| ≤ |C * min (x i) (F x i)|
    rw [one_mul, abs_mul, abs_of_nonneg hC]
    exact (abs_fischerBurmeister_bounds_min (x i) (F x i)).2

/-- Proposition 9.1.26, equivalence. Both affine complementarity
merits are coercive exactly when the matrix is R₀. -/
theorem proposition_9_1_26 (M : Matrix (Fin n) (Fin n) ℝ) (q : E) :
    let F : E → E := fun x ↦ q + M.toEuclideanLin x
    (Tendsto (fun x ↦ ‖minResidual id F x‖ ^ 2 / 2) (cobounded E) atTop ↔
      AffineVI.IsRZero (nonnegOrthant (Fin n)) M.toEuclideanLin) ∧
    (Tendsto (fischerBurmeisterMerit F) (cobounded E) atTop ↔
      AffineVI.IsRZero (nonnegOrthant (Fin n)) M.toEuclideanLin) := by
  intro F
  let c : ℝ := 2 / (2 + √(2 : ℝ))
  let C : ℝ := 2 + √(2 : ℝ)
  have hc : 0 < c := by dsimp [c]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  have hcl : IsClosed (nonnegOrthant (Fin n)) := by
    have he : nonnegOrthant (Fin n) = ⋂ i : Fin n, {x : E | 0 ≤ x i} := by ext x; simp
    rw [he]
    exact isClosed_iInter fun i ↦ isClosed_le continuous_const (PiLp.continuous_apply 2 _ i)
  have hco : IsNormCoerciveOn (minResidual id F) univ ↔
      AffineVI.IsRZero (nonnegOrthant (Fin n)) M.toEuclideanLin := by
    rw [show minResidual id F =
      variationalInequalityNaturalMap (nonnegOrthant (Fin n)) F from
      (funext (orthoNaturalMap_eq_min F)).symm]
    exact AffineVI.isNormCoerciveOn_naturalMap_add_const_iff_isRZero (nonnegOrthantCone (Fin n)) hcl
      (subset_univ _) (A := M.toEuclideanLin) (q := q)
  have hmin := (tendsto_cobounded_iff_isNormCoerciveOn (G := minResidual id F)).trans hco
  refine ⟨(tendsto_halfSq_atTop_iff (fun _ ↦ norm_nonneg _)).trans hmin, ?_⟩
  refine (tendsto_halfSq_atTop_iff (fun _ ↦ norm_nonneg _)).trans (Iff.trans ?_ hmin)
  constructor
  · intro h
    exact (tendsto_const_mul_atTop_of_pos hC).mp
      (tendsto_atTop_mono (fun x ↦ (norm_min_fb_comparison F x).2) h)
  · intro h
    exact tendsto_atTop_mono (fun x ↦ (norm_min_fb_comparison F x).1)
      (Filter.Tendsto.const_mul_atTop hc h)

/-- The three sufficient conditions in Proposition 9.1.26 for the
matrix to be R₀. -/
theorem proposition_9_1_26_sufficient_conditions (M : Matrix (Fin n) (Fin n) ℝ)
    (h : (∀ s : Finset (Fin n),
        IsUnit (M.submatrix (Subtype.val : s → Fin n) Subtype.val : Matrix s s ℝ)) ∨
      M.IsStrictlySemicopositive ∨
      (∀ s : Finset (Fin n), s.Nonempty →
        ∃ y : s → ℝ, ∀ i, 0 < (y ᵥ* (M.submatrix Subtype.val Subtype.val : Matrix s s ℝ)) i)) :
    AffineVI.IsRZero (nonnegOrthant (Fin n)) M.toEuclideanLin := by
  let K := nonnegOrthantCone (Fin n)
  have hcl : IsClosed (K : Set E) := by
    change IsClosed (nonnegOrthant (Fin n))
    have he : nonnegOrthant (Fin n) = ⋂ i : Fin n, {x : E | 0 ≤ x i} := by ext x; simp
    rw [he]
    exact isClosed_iInter fun i ↦ isClosed_le continuous_const (PiLp.continuous_apply 2 _ i)
  change AffineVI.kernel (K : Set E) M.toEuclideanLin = {0}
  rw [AffineVI.kernel_eq_cpKernel K hcl]
  apply subset_antisymm
  · intro x hx
    apply mem_singleton_iff.mpr
    by_contra hn
    have hx' := isNonlinearSolution_iff.mp (show IsNonlinearSolution M.toEuclideanLin x from hx)
    have hxn : (WithLp.ofLp x) ≠ 0 := fun hh ↦ hn (WithLp.ofLp_injective 2 hh)
    have hcom (i : Fin n) : 0 ≤ x i ∧ 0 ≤ (M *ᵥ WithLp.ofLp x) i ∧
        x i * (M *ᵥ WithLp.ofLp x) i = 0 := hx' i
    let s := Finset.univ.filter fun i ↦ 0 < x i
    let u : s → ℝ := fun i ↦ x i
    let P : Matrix s s ℝ := M.submatrix Subtype.val Subtype.val
    have huPos (i : s) : 0 < u i := (Finset.mem_filter.mp i.property).2
    have hne : s.Nonempty := by
      by_contra! hh
      apply hn
      ext i
      have hni : i ∉ s := by simp [hh]
      exact le_antisymm (not_lt.mp (fun hi ↦ hni
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩))) (hcom i).1
    have hM : P *ᵥ u = 0 := by
      ext i
      have hk : (M *ᵥ WithLp.ofLp x) i = 0 :=
        (mul_eq_zero.mp (hcom i).2.2).resolve_left (huPos i).ne'
      change (∑ j : s, M i j * x j) = 0
      rw [← hk, Finset.sum_coe_sort (s := s) (f := fun j ↦ M i j * x j)]
      apply Finset.sum_subset (Finset.subset_univ _)
      intro j _ hj
      have hj' : x j = 0 := le_antisymm (not_lt.mp (fun h ↦ hj
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))) (hcom j).1
      rw [hj', mul_zero]
    rcases h with h | h | h
    · obtain ⟨i, hi⟩ := hne
      have hu0 : u = 0 := (mulVec_injective_iff_isUnit.mpr (h s)) (by simpa using hM)
      exact (huPos ⟨i, hi⟩).ne' (congrFun hu0 ⟨i, hi⟩)
    · obtain ⟨i, hi, hMi⟩ := h _ hxn (fun j ↦ (hcom j).1)
      exact (mul_pos hi hMi).ne' (hcom i).2.2
    · obtain ⟨y, hy⟩ := h s hne
      have hz : (y ᵥ* P) ⬝ᵥ u = 0 := by rw [← dotProduct_mulVec, hM, dotProduct_zero]
      let _ : Nonempty s := hne.to_subtype
      have hp : 0 < (y ᵥ* P) ⬝ᵥ u :=
        Finset.sum_pos (fun i _ ↦ mul_pos (hy i) (huPos i)) Finset.univ_nonempty
      exact hp.ne' hz
  · apply singleton_subset_iff.mpr
    change IsNonlinearSolution M.toEuclideanLin (0 : E)
    exact isNonlinearSolution_iff.mpr (fun i ↦ by simp)

private noncomputable def negativePart (x : E) : E :=
  WithLp.toLp 2 fun i ↦ max 0 (-(x i))

private theorem norm_negativePart_le_norm_minResidual (F : E → E) (x : E) :
    ‖negativePart x‖ ≤ ‖minResidual id F x‖ ∧
      ‖negativePart (F x)‖ ≤ ‖minResidual id F x‖ := by
  constructor <;>
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq]
  · apply Finset.sum_le_sum
    intro i _
    change max 0 (-(x i)) ^ 2 ≤ (min (x i) (F x i)) ^ 2
    apply sq_le_sq.mpr
    rw [abs_of_nonneg (le_max_left _ _)]
    exact max_le (abs_nonneg _) ((neg_le_neg (min_le_left _ _)).trans (neg_le_abs _))
  · apply Finset.sum_le_sum
    intro i _
    change max 0 (-(F x i)) ^ 2 ≤ (min (x i) (F x i)) ^ 2
    apply sq_le_sq.mpr
    rw [abs_of_nonneg (le_max_left _ _)]
    exact max_le (abs_nonneg _) ((neg_le_neg (min_le_right _ _)).trans (neg_le_abs _))

/-- Proposition 9.1.27. Along each escaping sequence with both negative
parts eventually bounded, norm coercivity is equivalent to some fixed
coordinate minimum being frequently arbitrarily large. The eventual
bounds and frequency conditions express the limsup clauses. -/
theorem proposition_9_1_27 (F : E → E) :
    Tendsto (fun x ↦ ‖minResidual id F x‖) (cobounded E) atTop ↔
      ∀ x : ℕ → E, Tendsto (fun k ↦ ‖x k‖) atTop atTop →
        (∃ A : ℝ, ∀ᶠ k in atTop, ‖negativePart (x k)‖ ≤ A) →
        (∃ B : ℝ, ∀ᶠ k in atTop, ‖negativePart (F (x k))‖ ≤ B) →
        ∃ i, ∀ C : ℝ, ∃ᶠ k in atTop, C < min (x k i) (F (x k) i) := by
  constructor
  · intro h x hx hA hB
    obtain ⟨A, hA⟩ := hA
    obtain ⟨B, hB⟩ := hB
    by_contra! hn
    choose C hC using hn
    let D (i : Fin n) := |A| + |B| + |C i|
    have hcoord : ∀ᶠ k in atTop, ∀ i, |min (x k i) (F (x k) i)| ≤ D i := by
      filter_upwards [hA, hB, eventually_all.mpr hC] with k hkA hkB hkC
      intro i
      have hAx : -(x k i) ≤ A :=
        (le_max_right _ _).trans ((le_abs_self (max 0 (-(x k i)))).trans
          ((PiLp.norm_apply_le (negativePart (x k)) i).trans hkA))
      have hBx : -(F (x k) i) ≤ B :=
        (le_max_right _ _).trans ((le_abs_self (max 0 (-(F (x k) i)))).trans
          ((PiLp.norm_apply_le (negativePart (F (x k))) i).trans hkB))
      apply abs_le.mpr
      constructor
      · apply le_min
        · dsimp [D]
          linarith only [hAx, le_abs_self A, abs_nonneg B, abs_nonneg (C i)]
        · dsimp [D]
          linarith only [hBx, le_abs_self B, abs_nonneg A, abs_nonneg (C i)]
      · exact (hkC i).trans ((le_abs_self _).trans (le_add_of_nonneg_left
          (add_nonneg (abs_nonneg _) (abs_nonneg _))))
    let M := Real.sqrt (∑ i, D i ^ 2)
    have hnorm : ∀ᶠ k in atTop, ‖minResidual id F (x k)‖ ≤ M := by
      filter_upwards [hcoord] with k hk
      rw [EuclideanSpace.norm_eq]
      apply Real.sqrt_le_sqrt
      exact Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (abs_nonneg _) (hk i) 2
    have htop := h.comp (tendsto_norm_atTop_iff_cobounded.mp hx)
    obtain ⟨k, hb, ht⟩ := (hnorm.and (htop.eventually_gt_atTop M)).exists
    exact ht.not_ge hb
  · intro h
    by_contra hn
    rw [Filter.tendsto_atTop] at hn
    push Not at hn
    obtain ⟨C, hC⟩ := hn
    let _ : (cobounded E).IsCountablyGenerated := by
      rw [← comap_norm_atTop]
      infer_instance
    obtain ⟨x, hx, hnorm⟩ := exists_seq_forall_of_frequently hC
    have hB (k : ℕ) := norm_negativePart_le_norm_minResidual F (x k)
    obtain ⟨i, hi⟩ := h x (tendsto_norm_atTop_iff_cobounded.mpr hx)
      ⟨C, Eventually.of_forall fun k ↦ (hB k).1.trans (hnorm k).le⟩
      ⟨C, Eventually.of_forall fun k ↦ (hB k).2.trans (hnorm k).le⟩
    obtain ⟨k, hk⟩ := (hi C).exists
    have hnormI : |min (x k i) (F (x k) i)| ≤ ‖minResidual id F (x k)‖ :=
      PiLp.norm_apply_le (minResidual id F (x k)) i
    exact hk.not_ge ((le_abs_self _).trans (hnormI.trans (hnorm k).le))

/-- Corollary 9.1.28. Every Fischer–Burmeister merit sublevel of a
uniformly P field is bounded. -/
theorem corollary_9_1_28 {F : E → E} (hP : ProductVI.IsUniformlyPOn F univ) (η : ℝ) :
    IsBounded {x | fischerBurmeisterMerit F x ≤ η} := by
  obtain ⟨μ, hμ, hP⟩ := hP
  have hm : Tendsto (fun x ↦ ‖minResidual id F x‖) (cobounded E) atTop := by
    apply tendsto_norm_minResidual_of_superlinear_maxProducts
    intro y C
    have hd : Tendsto (fun x ↦ ‖x - y‖) (cobounded E) atTop :=
      tendsto_norm_cobounded_atTop.comp (tendsto_sub_const_cobounded y)
    have hC := ((Filter.Tendsto.const_mul_atTop hμ hd).eventually_gt_atTop C)
    filter_upwards [hC, hd.eventually_gt_atTop 0] with x hx hd'
    obtain ⟨i, hi⟩ := hP (mem_univ x) (mem_univ y)
    refine ⟨i, (lt_div_iff₀ hd').mpr ?_⟩
    change μ * ‖x - y‖ ^ 2 ≤
      inner ℝ (F x i - F y i) (x i - y i) at hi
    have he : C * ‖x - y‖ < μ * ‖x - y‖ ^ 2 := by
      rw [pow_two, ← mul_assoc]
      exact mul_lt_mul_of_pos_right hx hd'
    exact he.trans_le (by simpa [Real.inner_apply] using hi)
  let c : ℝ := 2 / (2 + √(2 : ℝ))
  have hc : 0 < c := by dsimp [c]; positivity
  have hr : Tendsto (fun x ↦ ‖fischerBurmeisterResidual F x‖) (cobounded E) atTop :=
    tendsto_atTop_mono (fun x ↦ (norm_min_fb_comparison F x).1)
      (Filter.Tendsto.const_mul_atTop hc hm)
  have ht : Tendsto (fischerBurmeisterMerit F) (cobounded E) atTop :=
    (tendsto_halfSq_atTop_iff (fun _ ↦ norm_nonneg _)).mpr hr
  have he := isBounded_compl_iff.mpr (Filter.tendsto_atTop.mp ht (η + 1))
  exact he.subset fun x hx hn ↦
    (not_le_of_gt (lt_add_of_pos_right η zero_lt_one))
      ((show η + 1 ≤ fischerBurmeisterMerit F x from hn).trans hx)

end FacchineiPang.Chapter09
