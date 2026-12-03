/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Complementarity.Merit.General
import Numlib.Optimization.FischerBurmeister.Estimates
import Numlib.Analysis.Variational.Inequality.Product.PFunctions
import Numlib.Analysis.InnerProductSpace.Monotonicity

/-!
# Coordinate bounds for the Chen–Chen–Kanzow residual
-/

open Set Numlib.Optimization

namespace Complementarity

variable {ι A : Type*} [Fintype ι]

local notation "E" => EuclideanSpace ℝ ι

private theorem abs_chenChenKanzow_split {q a b : ℝ} (hq : 0 ≤ q) :
    |chenChenKanzow q a b| = |fischerBurmeister a b| + q * (max 0 a * max 0 b) := by
  by_cases h : 0 < a ∧ 0 < b
  · have hF := fischerBurmeister_neg_iff.mpr h
    have hpen : 0 ≤ q * max 0 a * max 0 b := by positivity
    have hC : chenChenKanzow q a b < 0 := (sub_le_self _ hpen).trans_lt hF
    rw [abs_of_neg hC, abs_of_neg hF, chenChenKanzow]
    ring
  · push Not at h
    by_cases ha : 0 < a
    · simp [chenChenKanzow, max_eq_left (h ha)]
    · simp [chenChenKanzow, max_eq_left (le_of_not_gt ha)]

private theorem bddAbove_range_iff {s : A → ℝ} :
    BddAbove (range s) ↔ ∃ C : ℝ, ∀ k, s k ≤ C := by
  exact ⟨fun ⟨C, hC⟩ ↦ ⟨C, fun k ↦ hC (mem_range_self k)⟩,
    fun ⟨C, hC⟩ ↦ ⟨C, by rintro _ ⟨k, rfl⟩; exact hC k⟩⟩

/-- A family of Euclidean vectors is bounded exactly when each coordinate is bounded. -/
theorem bddAbove_norm_euclidean_iff (v : A → E) :
    BddAbove (range fun k ↦ ‖v k‖) ↔ ∀ i, BddAbove (range fun k ↦ |v k i|) := by
  simp only [bddAbove_range_iff]
  constructor
  · rintro ⟨C, hC⟩ i
    exact ⟨C, fun k ↦ (PiLp.norm_apply_le (v k) i).trans (hC k)⟩
  · intro h
    choose C hC using h
    refine ⟨Real.sqrt (∑ i, (max 0 (C i)) ^ 2), fun k ↦ ?_⟩
    rw [EuclideanSpace.norm_eq]
    apply Real.sqrt_le_sqrt
    exact Finset.sum_le_sum fun i _ ↦
      pow_le_pow_left₀ (norm_nonneg _) ((hC i k).trans (le_max_right _ _)) 2

private theorem max_neg_le_abs_min_left (a b : ℝ) : max 0 (-a) ≤ |min a b| :=
  max_le (abs_nonneg _) ((neg_le_neg (min_le_left a b)).trans (neg_le_abs _))

private theorem max_neg_le_abs_min_right (a b : ℝ) : max 0 (-b) ≤ |min a b| :=
  max_le (abs_nonneg _) ((neg_le_neg (min_le_right a b)).trans (neg_le_abs _))

private theorem abs_min_le_of_pos_mul {a b U V W : ℝ}
    (hU : max 0 (-a) ≤ U) (hV : max 0 (-b) ≤ V) (hW : max 0 a * max 0 b ≤ W) :
    |min a b| ≤ max (max U V) (Real.sqrt W) := by
  by_cases h : min a b ≤ 0
  · rw [abs_of_nonpos h]
    rcases le_total a b with hab | hba
    · rw [min_eq_left hab]
      exact (le_max_right _ _).trans (hU.trans ((le_max_left _ _).trans (le_max_left _ _)))
    · rw [min_eq_right hba]
      exact (le_max_right _ _).trans (hV.trans ((le_max_right _ _).trans (le_max_left _ _)))
  · have hn : 0 ≤ min a b := (lt_of_not_ge h).le
    have hsq : (min a b) ^ 2 ≤ max 0 a * max 0 b := by
      simpa only [pow_two] using mul_le_mul
        ((min_le_left a b).trans (le_max_right _ _))
        ((min_le_right a b).trans (le_max_right _ _)) hn (le_max_left _ _)
    rw [abs_of_nonneg hn]
    exact ((Real.le_sqrt_of_sq_le (hsq.trans hW))).trans (le_max_right _ _)

private theorem bddAbove_abs_chenChenKanzow_iff {q : ℝ} (hq : 0 < q) (a b : A → ℝ) :
    BddAbove (range fun k ↦ |chenChenKanzow q (a k) (b k)|) ↔
      BddAbove (range fun k ↦ max 0 (-a k)) ∧
      BddAbove (range fun k ↦ max 0 (-b k)) ∧
      BddAbove (range fun k ↦ max 0 (a k) * max 0 (b k)) := by
  simp only [bddAbove_range_iff]
  let c : ℝ := 2 / (2 + √(2 : ℝ))
  have hc : 0 < c := by
    dsimp [c]
    positivity
  constructor
  · rintro ⟨C, hC⟩
    have hmin (k : A) : |min (a k) (b k)| ≤ C / c := by
      apply (le_div_iff₀ hc).mpr
      rw [mul_comm]
      have hb := (abs_fischerBurmeister_bounds_min (a k) (b k)).1
      have hle := hC k
      rw [abs_chenChenKanzow_split hq.le] at hle
      have hpos : 0 ≤ q * (max 0 (a k) * max 0 (b k)) := by positivity
      exact hb.trans ((le_add_of_nonneg_right hpos).trans hle)
    refine ⟨⟨C / c, fun k ↦ (max_neg_le_abs_min_left _ _).trans (hmin k)⟩,
      ⟨C / c, fun k ↦ (max_neg_le_abs_min_right _ _).trans (hmin k)⟩, C / q, fun k ↦ ?_⟩
    apply (le_div_iff₀ hq).mpr
    rw [mul_comm]
    have hle := hC k
    rw [abs_chenChenKanzow_split hq.le] at hle
    exact (le_add_of_nonneg_left (abs_nonneg _)).trans hle
  · rintro ⟨⟨U, hU⟩, ⟨V, hV⟩, ⟨W, hW⟩⟩
    refine ⟨(2 + √(2 : ℝ)) * max (max U V) (Real.sqrt W) + q * W, fun k ↦ ?_⟩
    rw [abs_chenChenKanzow_split hq.le]
    apply add_le_add
    · exact (abs_fischerBurmeister_bounds_min _ _).2.trans
        (mul_le_mul_of_nonneg_left (abs_min_le_of_pos_mul (hU k) (hV k) (hW k)) (by positivity))
    · exact mul_le_mul_of_nonneg_left (hW k) hq.le

/-- A family of CCK residuals is bounded exactly when both negative parts
and each coordinatewise product of positive parts admit uniform bounds. -/
theorem bddAbove_norm_euclideanResidual_chenChenKanzow_iff {q : ℝ} (hq : 0 < q)
    (F : E → E) (x : A → E) :
    BddAbove (range fun k ↦ ‖euclideanResidual
      (fun p : ℝ × ℝ ↦ chenChenKanzow q p.1 p.2) F (x k)‖) ↔
    BddAbove (range fun k ↦ ‖WithLp.toLp 2 (fun i : ι ↦ max 0 (-(x k i)))‖) ∧
      BddAbove (range fun k ↦ ‖WithLp.toLp 2 (fun i : ι ↦ max 0 (-(F (x k) i)))‖) ∧
      ∀ i, BddAbove (range fun k ↦ max 0 (x k i) * max 0 (F (x k) i)) := by
  have ha (r : ℝ) : |max 0 r| = max 0 r := abs_of_nonneg (le_max_left _ _)
  simp only [bddAbove_norm_euclidean_iff, ha]
  change (∀ i, BddAbove (range fun k ↦ |chenChenKanzow q (x k i) (F (x k) i)|)) ↔ _
  simp only [bddAbove_abs_chenChenKanzow_iff hq, forall_and]

private theorem mul_le_pos_add_neg (a b : ℝ) :
    a * b ≤ max 0 a * max 0 b + max 0 (-a) * max 0 (-b) := by
  rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
  · simp [max_eq_right ha, max_eq_right hb, max_eq_left (neg_nonpos.mpr ha)]
  · simp [max_eq_right ha, max_eq_left hb, max_eq_left (neg_nonpos.mpr ha),
      mul_nonpos_of_nonneg_of_nonpos ha hb]
  · simp [max_eq_left ha, max_eq_right hb, max_eq_left (neg_nonpos.mpr hb),
      mul_nonpos_of_nonpos_of_nonneg ha hb]
  · simp [max_eq_left ha, max_eq_left hb, max_eq_right (neg_nonneg.mpr ha),
      max_eq_right (neg_nonneg.mpr hb)]

/-- A bounded family of CCK residuals has bounded arguments when the
field is uniformly P on the whole space. -/
theorem bddAbove_norm_of_chenChenKanzow_of_uniformlyP {q : ℝ} (hq : 0 < q)
    {F : E → E} (hP : ProductVI.IsUniformlyPOn F univ) (x : A → E)
    (h : BddAbove (range fun k ↦ ‖euclideanResidual
      (fun p : ℝ × ℝ ↦ chenChenKanzow q p.1 p.2) F (x k)‖)) :
    BddAbove (range fun k ↦ ‖x k‖) := by
  obtain ⟨μ, hμ, hP⟩ := hP
  obtain ⟨hU, hV, hW⟩ := (bddAbove_norm_euclideanResidual_chenChenKanzow_iff hq F x).mp h
  obtain ⟨U, hU⟩ := bddAbove_range_iff.mp hU
  obtain ⟨V, hV⟩ := bddAbove_range_iff.mp hV
  choose W hW using fun i ↦ bddAbove_range_iff.mp (hW i)
  let C : ℝ := (∑ i, max 0 (W i)) + max 0 U * max 0 V
  let D : ℝ := ‖F 0‖
  refine bddAbove_range_iff.mpr ⟨max 1 ((C + D) / μ), fun k ↦ ?_⟩
  by_cases ht : ‖x k‖ ≤ 1
  · exact ht.trans (le_max_left _ _)
  obtain ⟨i, hi⟩ := hP (mem_univ (x k)) (mem_univ 0)
  have hWbound : max 0 (x k i) * max 0 (F (x k) i) ≤ ∑ j, max 0 (W j) :=
    ((hW i k).trans (le_max_right _ _)).trans
      (Finset.single_le_sum (fun j _ ↦ le_max_left 0 (W j)) (Finset.mem_univ i))
  have hUbound : max 0 (-(x k i)) ≤ max 0 U :=
    (PiLp.norm_apply_le (WithLp.toLp 2 (fun j : ι ↦ max 0 (-(x k j)))) i).trans'
      (le_abs_self (max 0 (-(x k i)))) |>.trans ((hU k).trans (le_max_right _ _))
  have hVbound : max 0 (-(F (x k) i)) ≤ max 0 V :=
    (PiLp.norm_apply_le (WithLp.toLp 2 (fun j : ι ↦ max 0 (-(F (x k) j)))) i).trans'
      (le_abs_self (max 0 (-(F (x k) i)))) |>.trans ((hV k).trans (le_max_right _ _))
  have hxy : x k i * F (x k) i ≤ C := (mul_le_pos_add_neg _ _).trans
    (add_le_add hWbound (mul_le_mul hUbound hVbound (le_max_left _ _) (le_max_left _ _)))
  have hneg : -(x k i * F 0 i) ≤ D * ‖x k‖ := by
    refine (neg_le_abs _).trans ?_
    rw [abs_mul, mul_comm]
    exact mul_le_mul (PiLp.norm_apply_le (F 0) i) (PiLp.norm_apply_le (x k) i)
      (abs_nonneg _) (norm_nonneg _)
  have hin : μ * ‖x k‖ ^ 2 ≤ C + D * ‖x k‖ := by
    simp only [sub_zero, ProductVI.blockPairing, PiLp.zero_apply,
      RCLike.inner_apply, RCLike.conj_to_real] at hi
    linarith only [hi, hxy, hneg, mul_sub (x k i) (F (x k) i) (F 0 i)]
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hlt : 1 < ‖x k‖ := lt_of_not_ge ht
  have hb : μ * ‖x k‖ ≤ C + D := by
    apply (mul_le_mul_iff_left₀ (zero_lt_one.trans hlt)).mp
    calc
      _ = μ * ‖x k‖ ^ 2 := by ring
      _ ≤ C + D * ‖x k‖ := hin
      _ ≤ (C + D) * ‖x k‖ := by
        rw [add_mul]
        exact add_le_add (le_mul_of_one_le_right hC hlt.le) le_rfl
  exact ((le_div_iff₀ hμ).mpr (by simpa only [mul_comm] using hb)).trans (le_max_right _ _)

/-- A bounded family of CCK residuals has bounded arguments when the
field is monotone and has a nonnegative point with strictly positive field. -/
theorem bddAbove_norm_of_chenChenKanzow_of_monotone {q : ℝ} (hq : 0 < q)
    {F : E → E} (hmono : IsMonotoneOperatorOn F univ) {u : E}
    (hu : ∀ i, 0 ≤ u i) (hFu : ∀ i, 0 < F u i) (x : A → E)
    (h : BddAbove (range fun k ↦ ‖euclideanResidual
      (fun p : ℝ × ℝ ↦ chenChenKanzow q p.1 p.2) F (x k)‖)) :
    BddAbove (range fun k ↦ ‖x k‖) := by
  obtain ⟨hU, hV, hW⟩ := (bddAbove_norm_euclideanResidual_chenChenKanzow_iff hq F x).mp h
  obtain ⟨U, hU⟩ := bddAbove_range_iff.mp hU
  obtain ⟨V, hV⟩ := bddAbove_range_iff.mp hV
  choose W hW using fun i ↦ bddAbove_range_iff.mp (hW i)
  let C (i : ι) := W i + max 0 U * max 0 V + u i * max 0 V + F u i * max 0 U + F u i * u i
  have hUbound (k : A) (i : ι) : max 0 (-(x k i)) ≤ max 0 U :=
    (le_abs_self _).trans ((PiLp.norm_apply_le (WithLp.toLp 2
      (fun j : ι ↦ max 0 (-(x k j)))) i).trans ((hU k).trans (le_max_right _ _)))
  have hVbound (k : A) (i : ι) : max 0 (-(F (x k) i)) ≤ max 0 V :=
    (le_abs_self _).trans ((PiLp.norm_apply_le (WithLp.toLp 2
      (fun j : ι ↦ max 0 (-(F (x k) j)))) i).trans ((hV k).trans (le_max_right _ _)))
  apply (bddAbove_norm_euclidean_iff x).mpr
  intro j
  refine bddAbove_range_iff.mpr ⟨max (max 0 U) ((∑ i, C i) / F u j), fun k ↦ ?_⟩
  have hsum : (∑ i, F u i * max 0 (x k i)) ≤ ∑ i, C i := by
    have hmon := isMonotoneOperatorOn_iff.mp hmono (mem_univ (x k)) (mem_univ u)
    rw [PiLp.inner_apply] at hmon
    calc
      _ ≤ (∑ i, F u i * max 0 (x k i)) +
          ∑ i, inner ℝ ((F (x k) - F u) i) ((x k - u) i) := le_add_of_nonneg_right hmon
      _ ≤ _ := ?_
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    have hxy : x k i * F (x k) i ≤ W i + max 0 U * max 0 V :=
      (mul_le_pos_add_neg _ _).trans (add_le_add (hW i k)
        (mul_le_mul (hUbound k i) (hVbound k i) (le_max_left _ _) (le_max_left _ _)))
    have hy : -(u i * F (x k) i) ≤ u i * max 0 V := by
      rw [← mul_neg]
      exact mul_le_mul_of_nonneg_left ((le_max_right _ _).trans (hVbound k i)) (hu i)
    have hx : max 0 (x k i) ≤ x k i + max 0 U :=
      max_le (by linarith [(le_max_right 0 (-(x k i))).trans (hUbound k i)])
        (le_add_of_nonneg_right (le_max_left _ _))
    have hh := mul_le_mul_of_nonneg_left hx (hFu i).le
    simp only [PiLp.sub_apply, Real.inner_apply]
    dsimp [C]
    linarith only [hxy, hy, hh, mul_add (F u i) (x k i) (max 0 U),
      mul_sub (x k i - u i) (F (x k) i) (F u i),
      sub_mul (x k i) (u i) (F (x k) i), sub_mul (x k i) (u i) (F u i)]
  have hpos : max 0 (x k j) ≤ (∑ i, C i) / F u j := by
    apply (le_div_iff₀ (hFu j)).mpr
    rw [mul_comm]
    exact (Finset.single_le_sum (fun i _ ↦
      mul_nonneg (hFu i).le (le_max_left _ _)) (Finset.mem_univ j)).trans hsum
  rw [abs_eq_max_neg]
  exact max_le ((le_max_right _ _).trans (hpos.trans (le_max_right _ _)))
    ((le_max_right _ _).trans ((hUbound k j).trans (le_max_left _ _)))

end Complementarity
