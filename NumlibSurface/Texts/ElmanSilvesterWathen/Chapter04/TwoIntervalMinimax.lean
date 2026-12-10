/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.RingTheory.Polynomial.ChebyshevMinimax
import Numlib.Topology.Order.IntermediateValue

/-!
# Elman, Silvester and Wathen, Chapter 4: The even-degree MINRES minimax polynomial on two intervals

For equal-length intervals $[-a,-b]$ and $[c,d]$ separated by zero, (4.52)–(4.53) of
[elman2014finite] give a normalized Chebyshev polynomial. The quadratic maps each interval onto
$[-1,1]$. Alternation on the two intervals and normalization at zero give the optimal uniform bound.

## Deviations from the source

* **Equation (4.53)** (correction). The reflection center of the quadratic and the composed
  polynomial is $(c-b)/2$.
-/

open Polynomial Polynomial.Chebyshev Set

namespace ElmanSilvesterWathen.Chapter04

/-- The quadratic in (4.53), with the negative interval written $[-a,-b]$. -/
noncomputable def minresTwoIntervalMap (a b c d : ℝ) : ℝ[X] :=
  C (2 / (b * c - a * d)) * ((X + C b) * (X - C c)) + 1

/-- Evaluation of the source quadratic. -/
theorem minresTwoIntervalMap_eval (a b c d t : ℝ) :
    (minresTwoIntervalMap a b c d).eval t = 2 * (t + b) * (t - c) / (b * c - a * d) + 1 := by
  simp only [minresTwoIntervalMap, eval_add, eval_mul, eval_C, eval_X, eval_sub, eval_one,
    div_eq_mul_inv]
  ring

/-- The reflection center is the midpoint of the two inner endpoints. -/
theorem minresTwoIntervalMap_eval_reflection (a b c d t : ℝ) :
    (minresTwoIntervalMap a b c d).eval (2 * ((c - b) / 2) - t) =
      (minresTwoIntervalMap a b c d).eval t := by
  simp only [minresTwoIntervalMap_eval, div_eq_mul_inv]
  ring

private theorem inner_product_lt_outer {a b c d : ℝ}
    (hb : 0 < b) (hba : b < a) (hc : 0 < c) (hcd : c < d) : b * c < a * d :=
  (mul_lt_mul_of_pos_right hba hc).trans (mul_lt_mul_of_pos_left hcd (hb.trans hba))

/-- The expression from Problem 4.6 based at the two outer endpoints. -/
theorem minresTwoIntervalMap_eval_outer {a b c d : ℝ}
    (hden : b * c ≠ a * d) (hlen : a - b = d - c) (t : ℝ) :
    (minresTwoIntervalMap a b c d).eval t =
      2 * (t + a) * (t - d) / (b * c - a * d) - 1 := by
  rw [minresTwoIntervalMap_eval]
  field_simp [sub_ne_zero.mpr hden]
  have h : b - c - a + d = 0 := by linarith
  linear_combination (2 * t) * h

private theorem minresTwoIntervalMap_strict (a b c d : ℝ) (hb : 0 < b) (hc : 0 < c)
    (hprod : b * c < a * d) :
    StrictMonoOn (minresTwoIntervalMap a b c d).eval (Icc (-a) (-b)) ∧
      StrictAntiOn (minresTwoIntervalMap a b c d).eval (Icc c d) := by
  have hscale : 2 / (b * c - a * d) < 0 := div_neg_of_pos_of_neg (by norm_num) (sub_neg.mpr hprod)
  have hdiff (x y : ℝ) : (minresTwoIntervalMap a b c d).eval y -
      (minresTwoIntervalMap a b c d).eval x = 2 / (b * c - a * d) * (y - x) * (y + x + b - c) := by
    simp only [minresTwoIntervalMap_eval, div_eq_mul_inv]
    ring
  constructor
  · intro x hx y hy hxy
    apply sub_pos.mp
    rw [hdiff]
    exact mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos hscale (sub_pos.mpr hxy))
      (by have := hx.2; have := hy.2; linarith)
  · intro x hx y hy hxy
    apply sub_neg.mp
    rw [hdiff]
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hscale (sub_pos.mpr hxy))
      (by have := hx.1; have := hy.1; linarith)

/-- Each of the equal-length physical intervals maps onto the full reference interval. -/
theorem minresTwoIntervalMap_images {a b c d : ℝ}
    (hb : 0 < b) (hba : b < a) (hc : 0 < c) (hcd : c < d) (hlen : a - b = d - c) :
    (minresTwoIntervalMap a b c d).eval '' Icc (-a) (-b) = Icc (-1) 1 ∧
      (minresTwoIntervalMap a b c d).eval '' Icc c d = Icc (-1) 1 := by
  let q := minresTwoIntervalMap a b c d
  have hprod := inner_product_lt_outer hb hba hc hcd
  obtain ⟨hm, ha⟩ := minresTwoIntervalMap_strict a b c d hb hc hprod
  have hl : q.eval (-a) = -1 := by
    rw [minresTwoIntervalMap_eval_outer hprod.ne hlen]
    simp
  have hr : q.eval d = -1 := by
    rw [minresTwoIntervalMap_eval_outer hprod.ne hlen]
    simp
  have hbl : q.eval (-b) = 1 := by rw [minresTwoIntervalMap_eval]; simp
  have hcr : q.eval c = 1 := by rw [minresTwoIntervalMap_eval]; simp
  change q.eval '' _ = _ ∧ q.eval '' _ = _
  constructor
  · rw [q.continuous.continuousOn.image_Icc_of_monotoneOn (neg_le_neg hba.le) hm.monotoneOn,
      hl, hbl]
  · rw [q.continuous.continuousOn.image_Icc_of_antitoneOn hcd.le ha.antitoneOn, hr, hcr]

/-- The value of the quadratic at the normalization point, as in Problem 4.6. -/
theorem minresTwoIntervalMap_eval_zero {a b c d : ℝ}
    (hprod : b * c < a * d) :
    (minresTwoIntervalMap a b c d).eval 0 = (a * d + b * c) / (a * d - b * c) := by
  rw [minresTwoIntervalMap_eval]
  have hden : a * d - b * c ≠ 0 := sub_ne_zero.mpr hprod.ne'
  have hden' : b * c - a * d ≠ 0 := sub_ne_zero.mpr hprod.ne
  field_simp [hden, hden']
  ring

/-- At zero the quadratic lies strictly to the right of the reference interval. -/
theorem minresTwoIntervalMap_one_lt_eval_zero {a b c d : ℝ}
    (hb : 0 < b) (hba : b < a) (hc : 0 < c) (hcd : c < d) :
    1 < (minresTwoIntervalMap a b c d).eval 0 := by
  have hprod := inner_product_lt_outer hb hba hc hcd
  rw [minresTwoIntervalMap_eval_zero hprod, lt_div_iff₀ (sub_pos.mpr hprod), one_mul]
  linarith [mul_pos hb hc]

/-- The polynomial in (4.52), normalized at zero. -/
noncomputable def minresTwoIntervalPolynomial (a b c d : ℝ) (k : ℕ) : ℝ[X] :=
  C ((T ℝ k).eval ((minresTwoIntervalMap a b c d).eval 0))⁻¹ *
    (T ℝ k).comp (minresTwoIntervalMap a b c d)

/-- Evaluation of the normalized composition. -/
theorem minresTwoIntervalPolynomial_eval (a b c d t : ℝ) (k : ℕ) :
    (minresTwoIntervalPolynomial a b c d k).eval t =
      (T ℝ k).eval ((minresTwoIntervalMap a b c d).eval t) /
        (T ℝ k).eval ((minresTwoIntervalMap a b c d).eval 0) := by
  simp only [minresTwoIntervalPolynomial, eval_mul, eval_C, eval_comp, div_eq_mul_inv]
  rw [mul_comm]

private theorem minresTwoInterval_den_pos {a b c d : ℝ}
    (hb : 0 < b) (hba : b < a) (hc : 0 < c) (hcd : c < d) (k : ℕ) :
    0 < (T ℝ k).eval ((minresTwoIntervalMap a b c d).eval 0) :=
  zero_lt_one.trans_le (one_le_eval_T (minresTwoIntervalMap_one_lt_eval_zero hb hba hc hcd).le k)

/-- The competitor is admissible for the even-degree residual problem. -/
theorem minresTwoIntervalPolynomial_eval_zero {a b c d : ℝ}
    (hb : 0 < b) (hba : b < a) (hc : 0 < c) (hcd : c < d) (k : ℕ) :
    (minresTwoIntervalPolynomial a b c d k).eval 0 = 1 := by
  rw [minresTwoIntervalPolynomial_eval, div_self (minresTwoInterval_den_pos hb hba hc hcd k).ne']

/-- The quadratic has degree two on the nondegenerate pair of intervals. -/
theorem minresTwoIntervalMap_natDegree {a b c d : ℝ} (hprod : b * c < a * d) :
    (minresTwoIntervalMap a b c d).natDegree = 2 := by
  have hcoef : 2 / (b * c - a * d) ≠ 0 := div_ne_zero (by norm_num) (sub_neg.mpr hprod).ne
  unfold minresTwoIntervalMap
  have h : ((X + C b) * (X - C c) : ℝ[X]).natDegree = 2 := by
    rw [natDegree_mul (X_add_C_ne_zero b) (X_sub_C_ne_zero c), natDegree_X_add_C, natDegree_X_sub_C]
  rw [natDegree_add_eq_left_of_natDegree_lt, natDegree_C_mul hcoef, h]
  rw [natDegree_C_mul hcoef, h, natDegree_one]
  decide

/-- The normalized composition has exact degree $2k$. -/
theorem minresTwoIntervalPolynomial_natDegree {a b c d : ℝ}
    (hb : 0 < b) (hba : b < a) (hc : 0 < c) (hcd : c < d) (k : ℕ) :
    (minresTwoIntervalPolynomial a b c d k).natDegree = 2 * k := by
  unfold minresTwoIntervalPolynomial
  rw [natDegree_C_mul (inv_ne_zero (minresTwoInterval_den_pos hb hba hc hcd k).ne'),
    natDegree_comp, minresTwoIntervalMap_natDegree (inner_product_lt_outer hb hba hc hcd),
    natDegree_T]
  simp [Nat.mul_comm]

/-- The composition retains the reflection center of its quadratic argument. -/
theorem minresTwoIntervalPolynomial_eval_reflection (a b c d t : ℝ) (k : ℕ) :
    (minresTwoIntervalPolynomial a b c d k).eval (2 * ((c - b) / 2) - t) =
      (minresTwoIntervalPolynomial a b c d k).eval t := by
  rw [minresTwoIntervalPolynomial_eval, minresTwoIntervalMap_eval_reflection,
    minresTwoIntervalPolynomial_eval]

/-- The maximum absolute polynomial value on the two spectral intervals. -/
noncomputable def minresTwoIntervalUniformError (a b c d : ℝ) (p : ℝ[X]) : ℝ :=
  sSup ((fun t => |p.eval t|) '' (Icc (-a) (-b) ∪ Icc c d))

private theorem twoInterval_values_bdd (a b c d : ℝ) (p : ℝ[X]) :
    BddAbove ((fun t => |p.eval t|) '' (Icc (-a) (-b) ∪ Icc c d)) :=
  ((isCompact_Icc.union isCompact_Icc).image p.continuous.abs).bddAbove

/-- The exact uniform error of the normalized polynomial, attained at the
inner endpoints. -/
theorem minresTwoIntervalPolynomial_uniformError {a b c d : ℝ}
    (hb : 0 < b) (hba : b < a) (hc : 0 < c) (hcd : c < d) (hlen : a - b = d - c)
    (k : ℕ) :
    minresTwoIntervalUniformError a b c d (minresTwoIntervalPolynomial a b c d k) =
      1 / (T ℝ k).eval ((minresTwoIntervalMap a b c d).eval 0) := by
  let q := minresTwoIntervalMap a b c d
  let p := minresTwoIntervalPolynomial a b c d k
  have hr := minresTwoInterval_den_pos hb hba hc hcd k
  have hmem : c ∈ Icc (-a) (-b) ∪ Icc c d := Or.inr ⟨le_rfl, hcd.le⟩
  have hval : p.eval c = 1 / (T ℝ k).eval (q.eval 0) := by
    rw [minresTwoIntervalPolynomial_eval]
    have he : q.eval c = 1 := by rw [minresTwoIntervalMap_eval]; simp
    rw [he]
    have ht := eval_T_real_node (n := k) (i := 0) (by simp)
    rw [node_eq_one, pow_zero] at ht
    rw [ht]
  have he := minresTwoIntervalMap_images hb hba hc hcd hlen
  unfold minresTwoIntervalUniformError
  apply le_antisymm
  · refine csSup_le ⟨|p.eval c|, mem_image_of_mem (fun t => |p.eval t|) hmem⟩ ?_
    rintro t ⟨x, hx, rfl⟩
    change |(minresTwoIntervalPolynomial a b c d k).eval x| ≤ _
    have hxq : q.eval x ∈ Icc (-1 : ℝ) 1 := by
      rcases hx with hx | hx
      · exact he.1 ▸ mem_image_of_mem q.eval hx
      · exact he.2 ▸ mem_image_of_mem q.eval hx
    rw [minresTwoIntervalPolynomial_eval, abs_div, abs_of_pos hr]
    apply div_le_div_of_nonneg_right _ hr.le
    exact abs_eval_T_real_le_one k (abs_le.mpr hxq)
  · have hle := le_csSup (twoInterval_values_bdd a b c d p)
      (mem_image_of_mem (fun t => |p.eval t|) hmem)
    rwa [hval, abs_of_pos (one_div_pos.mpr hr)] at hle

private theorem strictSign_of_extremal {s M x y : ℝ} (hs : |s| = 1)
    (hx : x = s * M) (hy : |y| < M) : 0 < s * (x - y) := by
  have hsq : s ^ 2 = 1 := by
    calc s ^ 2 = |s| ^ 2 := by rw [sq_abs]
      _ = 1 := by rw [hs, one_pow]
  have hle : s * y ≤ |y| := by
    calc _ ≤ |s * y| := le_abs_self _
         _ = _ := by rw [abs_mul, hs, one_mul]
  rw [hx, mul_sub, ← mul_assoc, ← sq, hsq, one_mul]
  exact sub_pos.mpr (hle.trans_lt hy)

private theorem roots_of_alternation {k : ℕ} {x : Fin (k + 1) → ℝ}
    (hx : StrictMono x) {f : ℝ → ℝ} (hf : Continuous f)
    (hs : ∀ i : Fin (k + 1), 0 < (-1 : ℝ) ^ (i : ℕ) * f (x i)) :
    ∃ y : Fin k → ℝ, StrictMono y ∧
      ∀ i, y i ∈ Ioo (x i.castSucc) (x i.succ) ∧ f (y i) = 0 := by
  have hr (i : Fin k) : ∃ y ∈ Ioo (x i.castSucc) (x i.succ), f y = 0 := by
    apply hf.exists_mem_Ioo_eq_zero_of_mul_neg (hx (Fin.castSucc_lt_succ (i := i)))
    have h₁ := hs i.castSucc
    have h₂ := hs i.succ
    let u : ℝ := (-1) ^ (i : ℕ)
    have hpow : (-1 : ℝ) ^ (i.succ : ℕ) = -u := by
      simp only [Fin.val_succ, u, pow_succ, mul_neg_one]
    rw [hpow] at h₂
    have hu : u * u = 1 := by rw [← sq, show u ^ 2 = ((-1 : ℝ) ^ 2) ^ (i : ℕ) by
      simp only [u, ← pow_mul]; congr 1; omega]; simp
    have hp := mul_pos h₁ h₂
    change 0 < (u * f (x i.castSucc)) * (-u * f (x i.succ)) at hp
    rw [show (u * f (x i.castSucc)) * (-u * f (x i.succ)) =
        -(u * u) * (f (x i.castSucc) * f (x i.succ)) by ring, hu, neg_one_mul] at hp
    exact neg_pos.mp hp
  choose y hy hy₀ using hr
  refine ⟨y, ?_, fun i => ⟨hy i, hy₀ i⟩⟩
  intro i j hij
  calc
    y i < x i.succ := (hy i).2
    _ ≤ x j.castSucc := hx.monotone (by
      simp only [Fin.le_def, Fin.val_succ, Fin.val_castSucc]
      omega)
    _ < y j := (hy j).1

private theorem twoInterval_reflect_mem {a b c d t : ℝ} (hlen : a - b = d - c)
    (ht : t ∈ Icc c d) : c - b - t ∈ Icc (-a) (-b) :=
  ⟨by linarith [ht.2], by linarith [ht.1]⟩

/-- The even-degree optimality in (4.52). Each interval forces $k$ distinct
zeros of the difference from a strictly better competitor, and normalization
forces one more zero in the gap. -/
theorem minresTwoIntervalPolynomial_minimax {a b c d : ℝ}
    (hb : 0 < b) (hba : b < a) (hc : 0 < c) (hcd : c < d) (hlen : a - b = d - c)
    (k : ℕ) (p : ℝ[X]) (hp : p.natDegree ≤ 2 * k) (hp₀ : p.eval 0 = 1) :
    minresTwoIntervalUniformError a b c d (minresTwoIntervalPolynomial a b c d k) ≤
      minresTwoIntervalUniformError a b c d p := by
  classical
  rw [minresTwoIntervalPolynomial_uniformError hb hba hc hcd hlen]
  let q := minresTwoIntervalMap a b c d
  let P := minresTwoIntervalPolynomial a b c d k
  let D := (T ℝ k).eval (q.eval 0)
  let R := P - p
  have hD : 0 < D := minresTwoInterval_den_pos hb hba hc hcd k
  have hr := (minresTwoIntervalMap_images hb hba hc hcd hlen).2
  have hnode (i : Fin (k + 1)) : ∃ x ∈ Icc c d, q.eval x = node k (i : ℕ) := by
    have h := node_mem_Icc (n := k) (i := (i : ℕ))
    have hi : node k (i : ℕ) ∈ q.eval '' Icc c d := hr.symm ▸ h
    exact hi
  choose x hx hxq using hnode
  have hanti := (minresTwoIntervalMap_strict a b c d hb hc (inner_product_lt_outer hb hba hc hcd)).2
  have hxmono : StrictMono x := by
    intro i j hij
    by_contra! h
    have he := hanti.antitoneOn (hx j) (hx i) h
    rw [hxq, hxq] at he
    exact (not_le_of_gt (node_lt (Nat.lt_succ_iff.mp j.isLt) hij)) he
  by_contra! hbad
  have hsmall (t : ℝ) (ht : t ∈ Icc (-a) (-b) ∪ Icc c d) : |p.eval t| < 1 / D :=
    (le_csSup (twoInterval_values_bdd a b c d p)
      (mem_image_of_mem (fun t => |p.eval t|) ht)).trans_lt hbad
  have hP (i : Fin (k + 1)) : P.eval (x i) = (-1) ^ (i : ℕ) * (1 / D) := by
    rw [minresTwoIntervalPolynomial_eval, show
      (minresTwoIntervalMap a b c d).eval (x i) = node k (i : ℕ) from hxq i,
      eval_T_real_node (Finset.mem_Iic.mpr (Nat.lt_succ_iff.mp i.isLt))]
    ring
  have href (t : ℝ) : P.eval (c - b - t) = P.eval t := by
    change (minresTwoIntervalPolynomial a b c d k).eval (c - b - t) = _
    rw [show c - b - t = 2 * ((c - b) / 2) - t by ring,
      minresTwoIntervalPolynomial_eval_reflection]
  have hsignR (i : Fin (k + 1)) : 0 < (-1 : ℝ) ^ (i : ℕ) * R.eval (x i) := by
    rw [show R.eval (x i) = P.eval (x i) - p.eval (x i) from eval_sub P p _]
    exact strictSign_of_extremal (by simp [abs_pow]) (hP i) (hsmall _ (Or.inr (hx i)))
  have hsignL (i : Fin (k + 1)) : 0 < (-1 : ℝ) ^ (i : ℕ) * R.eval (c - b - x i) := by
    rw [show R.eval (c - b - x i) = P.eval (c - b - x i) - p.eval (c - b - x i) from eval_sub P p _,
      href]
    exact strictSign_of_extremal (by simp [abs_pow]) (hP i)
      (hsmall _ (Or.inl (twoInterval_reflect_mem hlen (hx i))))
  obtain ⟨y, hymono, hy⟩ := roots_of_alternation hxmono R.continuous hsignR
  obtain ⟨z, hzmono, hz⟩ := roots_of_alternation hxmono
    (R.continuous.comp (continuous_const.sub continuous_id)) hsignL
  let right := Finset.univ.image y
  let left := Finset.univ.image (fun i : Fin k => c - b - z i)
  have hypos (i : Fin k) : 0 < y i := hc.trans_le ((hx i.castSucc).1.trans (hy i).1.1.le)
  have hzneg (i : Fin k) : c - b - z i < 0 := by
    have h := (hx i.castSucc).1.trans (hz i).1.1.le
    linarith
  have hright (t : ℝ) (ht : t ∈ right) : 0 < t := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ht
    exact hypos i
  have hleft (t : ℝ) (ht : t ∈ left) : t < 0 := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ht
    exact hzneg i
  have hdis : Disjoint right left := Finset.disjoint_left.mpr fun t ht ht' =>
    (not_lt_of_ge (hright t ht).le) (hleft t ht')
  have hznot : 0 ∉ right ∪ left := by
    intro h
    rcases Finset.mem_union.mp h with h | h
    · exact (lt_irrefl _ (hright 0 h))
    · exact (lt_irrefl _ (hleft 0 h))
  let roots := insert 0 (right ∪ left)
  have hcardR : right.card = k := by
    simp [right, Finset.card_image_of_injective _ hymono.injective]
  have hinj : Function.Injective (fun i : Fin k => c - b - z i) := fun i j h =>
    hzmono.injective (by linarith)
  have hcardL : left.card = k := by
    simp [left, Finset.card_image_of_injective _ hinj]
  have hcard : roots.card = 2 * k + 1 := by
    rw [Finset.card_insert_of_notMem hznot, Finset.card_union_of_disjoint hdis, hcardR, hcardL]
    omega
  have hdeg : R.natDegree ≤ 2 * k := by
    exact (natDegree_sub_le P p).trans (max_le
      (minresTwoIntervalPolynomial_natDegree hb hba hc hcd k).le hp)
  have hR₀ : R = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero' R roots
    · intro t ht
      rcases Finset.mem_insert.mp ht with rfl | ht
      · rw [show R.eval 0 = P.eval 0 - p.eval 0 from eval_sub P p _,
          minresTwoIntervalPolynomial_eval_zero hb hba hc hcd k, hp₀, sub_self]
      rcases Finset.mem_union.mp ht with ht | ht
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ht
        exact (hy i).2
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ht
        exact (hz i).2
    · rw [hcard]
      omega
  simpa [hR₀] using hsignR 0

/-- The exact Chebyshev error in the geometric parameter of Theorem 4.14. -/
theorem minresTwoIntervalPolynomial_uniformError_ratio {a b c d : ℝ}
    (hb : 0 < b) (hba : b < a) (hc : 0 < c) (hcd : c < d) (hlen : a - b = d - c)
    (k : ℕ) :
    let r := (Real.sqrt (a * d) - Real.sqrt (b * c)) /
      (Real.sqrt (a * d) + Real.sqrt (b * c))
    minresTwoIntervalUniformError a b c d (minresTwoIntervalPolynomial a b c d k) =
      2 * r ^ k / (1 + r ^ (2 * k)) := by
  dsimp only
  have hp := inner_product_lt_outer hb hba hc hcd
  have hbc := mul_pos hb hc
  have had := hbc.trans hp
  have hκ : 1 < a * d / (b * c) := (one_lt_div hbc).mpr hp
  have harg : (a * d + b * c) / (a * d - b * c) =
      (a * d / (b * c) + 1) / (a * d / (b * c) - 1) := by
    have hd : a * d / (b * c) - 1 ≠ 0 := sub_ne_zero.mpr hκ.ne'
    rw [div_eq_div_iff (sub_pos.mpr hp).ne' hd]
    field_simp [hbc.ne']
  rw [minresTwoIntervalPolynomial_uniformError hb hba hc hcd hlen,
    minresTwoIntervalMap_eval_zero hp, harg, one_div_eval_T_eq_two_mul_pow_div hκ]
  have hs : 0 < Real.sqrt (b * c) := Real.sqrt_pos.mpr hbc
  have hratio : (Real.sqrt (a * d / (b * c)) - 1) / (Real.sqrt (a * d / (b * c)) + 1) =
      (Real.sqrt (a * d) - Real.sqrt (b * c)) / (Real.sqrt (a * d) + Real.sqrt (b * c)) := by
    rw [Real.sqrt_div had.le]
    have hd : 0 < Real.sqrt (a * d) / Real.sqrt (b * c) + 1 := by positivity
    have hd' : 0 < Real.sqrt (a * d) + Real.sqrt (b * c) := by positivity
    rw [div_eq_div_iff hd.ne' hd'.ne']
    field_simp [hs.ne']
  rw [hratio]

/-- With both intervals reduced to points, this degree-two polynomial
annihilates the two spectral values while remaining normalized at zero. -/
noncomputable def minresTwoSingletonPolynomial (b c : ℝ) : ℝ[X] :=
  C ((-(b * c))⁻¹) * ((X + C b) * (X - C c))

/-- The two-point degeneration has exact minimax error zero in all positive
even degrees. The displayed quadratic attains it. -/
theorem minresTwoSingletonPolynomial_minimax {b c : ℝ} (hb : 0 < b) (hc : 0 < c)
    {k : ℕ} (hk : 1 ≤ k) :
    let p := minresTwoSingletonPolynomial b c
    p.natDegree ≤ 2 * k ∧ p.eval 0 = 1 ∧ minresTwoIntervalUniformError b b c c p = 0 ∧
      ∀ r : ℝ[X], minresTwoIntervalUniformError b b c c p ≤
        minresTwoIntervalUniformError b b c c r := by
  let p := minresTwoSingletonPolynomial b c
  have hm : b * c ≠ 0 := (mul_pos hb hc).ne'
  have hp : p.natDegree = 2 := by
    unfold p minresTwoSingletonPolynomial
    rw [natDegree_C_mul (inv_ne_zero (neg_ne_zero.mpr hm)),
      natDegree_mul (X_add_C_ne_zero b) (X_sub_C_ne_zero c), natDegree_X_add_C, natDegree_X_sub_C]
  have hp₀ : p.eval 0 = 1 := by
    simp only [p, minresTwoSingletonPolynomial, eval_mul, eval_C, eval_add, eval_X,
      zero_add, eval_sub, zero_sub]
    rw [mul_neg, ← neg_mul]
    exact inv_mul_cancel₀ (mul_ne_zero (neg_ne_zero.mpr hb.ne') hc.ne')
  have hleft : p.eval (-b) = 0 := by simp [p, minresTwoSingletonPolynomial]
  have hright : p.eval c = 0 := by simp [p, minresTwoSingletonPolynomial]
  have herr : minresTwoIntervalUniformError b b c c p = 0 := by
    simp [minresTwoIntervalUniformError, hleft, hright]
  change p.natDegree ≤ _ ∧ p.eval 0 = 1 ∧ _ = 0 ∧ _
  refine ⟨hp.le.trans (by omega), hp₀, herr, ?_⟩
  intro r
  rw [herr]
  exact (abs_nonneg _).trans (le_csSup (twoInterval_values_bdd b b c c r)
    (mem_image_of_mem (fun t => |r.eval t|) (Or.inr ⟨le_rfl, le_rfl⟩)))

end ElmanSilvesterWathen.Chapter04
