/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Gap.ConstrainedLineSearch

/-!
# Stable cluster points of the constrained gap line search
-/

open Filter LineSearch Metric RegularizedGap Set Topology

namespace FacchineiPang.Chapter10

private abbrev interval : Set ℝ := Icc (-1) 3

private noncomputable def field (t : ℝ) : ℝ := -t * (t - 1) * (t - 2)

private noncomputable def merit : ℝ → ℝ := value interval ((1 : ℝ) • LinearMap.id) field

private noncomputable def point (left : Bool) (s : ℝ) : ℝ :=
  if left then -s else 2 + s

private noncomputable def residual (s : ℝ) : ℝ := s * (2 + 3 * s + s ^ 2)

private noncomputable def slope (s : ℝ) : ℝ := 2 + 6 * s + 3 * s ^ 2

private noncomputable def newtonOffset (s : ℝ) : ℝ := (s ^ 2 * (3 + 2 * s)) / slope s

private theorem field_hasDerivAt (t : ℝ) : HasDerivAt field (-(3 * t ^ 2 - 6 * t + 2)) t := by
  have h := ((hasDerivAt_id t).neg.mul ((hasDerivAt_id t).sub_const 1)).mul
    ((hasDerivAt_id t).sub_const 2)
  convert h using 1
  · rfl
  · simp only [id_eq, Pi.neg_apply, Pi.mul_apply]
    ring

private theorem field_contDiff : ContDiff ℝ 1 field := by
  unfold field
  fun_prop

private theorem field_at_point (left : Bool) (s : ℝ) :
    field (point left s) = if left then residual s else -residual s := by
  cases left <;> simp [point, field, residual] <;> ring

private theorem fderiv_at_point (left : Bool) (s d : ℝ) :
    fderiv ℝ field (point left s) d = -slope s * d := by
  rw [fderiv_eq_smul_deriv, (field_hasDerivAt _).deriv, smul_eq_mul]
  cases left <;> simp [point, slope] <;> ring

private theorem interval_nonempty : interval.Nonempty := ⟨0, by norm_num [interval]⟩

private theorem interval_convex : Convex ℝ interval := convex_Icc _ _

private theorem VI_interior_iff {G : ℝ → ℝ} {t : ℝ} (ht : t ∈ Ioo (-1) 3) :
    IsVariationalInequalitySolution G 0 0 interval t ↔ G t = 0 := by
  rw [isVariationalInequalitySolution_zero_zero_iff]
  refine ⟨?_, fun he => ⟨⟨ht.1.le, ht.2.le⟩, fun z _ => by simp [he]⟩⟩
  rintro ⟨_, h⟩
  have hm := h (-1) (by norm_num [interval])
  have hp := h 3 (by norm_num [interval])
  simp only [Real.inner_apply] at hm hp
  exact le_antisymm (nonpos_of_mul_nonneg_left hm (sub_neg.mpr ht.1))
    (nonneg_of_mul_nonneg_left hp (sub_pos.mpr ht.2))

private theorem roots_stable (a : ℝ) (ha : a = 0 ∨ a = 2) :
    IsVIStableSolution interval field a := by
  have hroot : field a = 0 := by
    rcases ha with rfl | rfl <;> norm_num [field]
  have haK : a ∈ Ioo (-1 : ℝ) 3 := by
    rcases ha with rfl | rfl <;> norm_num
  have hasol := (VI_interior_iff haK).mpr hroot
  let R : ℝ := 1 / 4
  have hR : 0 < R := by norm_num [R]
  have herror {t : ℝ} (ht : t ∈ ball a R) : ‖t - a‖ ≤ ‖field t‖ := by
    have habs : |t - a| < 1 / 4 := by simpa [R, mem_ball, Real.dist_eq] using ht
    obtain ⟨hl, hu⟩ := abs_lt.mp habs
    rcases ha with rfl | rfl
    · have hfactor : 1 ≤ |t - 1| * |t - 2| := by
        have h₁ : t - 1 < 0 := by linarith
        have h₂ : t - 2 < 0 := by linarith
        rw [abs_of_neg h₁, abs_of_neg h₂]
        exact (by norm_num : (1 : ℝ) ≤ 3 / 4 * (7 / 4)).trans
          (mul_le_mul (by linarith) (by linarith) (by norm_num) (by linarith))
      simpa only [field, Real.norm_eq_abs, abs_mul, abs_neg, sub_zero, mul_assoc, mul_one] using
        mul_le_mul_of_nonneg_left hfactor (abs_nonneg t)
    · have hfactor : 1 ≤ |t| * |t - 1| := by
        have h₁ : 0 < t := by linarith
        have h₂ : 0 < t - 1 := by linarith
        rw [abs_of_pos h₁, abs_of_pos h₂]
        exact (by norm_num : (1 : ℝ) ≤ 7 / 4 * (3 / 4)).trans
          (mul_le_mul (by linarith) (by linarith) (by norm_num) (by linarith))
      simpa only [field, Real.norm_eq_abs, abs_mul, abs_neg, one_mul] using
        mul_le_mul_of_nonneg_right hfactor (abs_nonneg (t - 2))
  have hleft : a - R ∈ interval ∩ closedBall a R := by
    constructor
    · rcases ha with rfl | rfl <;> norm_num [R, interval]
    · rw [mem_closedBall, Real.dist_eq]
      ring_nf
      norm_num [R]
  have hright : a + R ∈ interval ∩ closedBall a R := by
    constructor
    · rcases ha with rfl | rfl <;> norm_num [R, interval]
    · rw [mem_closedBall, Real.dist_eq]
      ring_nf
      norm_num [R]
  have hlocal {t : ℝ} (ht : t ∈ ball a R) : t ∈ Ioo (-1 : ℝ) 3 := by
    have habs : |t - a| < 1 / 4 := by simpa [R, mem_ball, Real.dist_eq] using ht
    obtain ⟨hl, hu⟩ := abs_lt.mp habs
    rcases ha with rfl | rfl <;> exact ⟨by linarith, by linarith⟩
  refine ⟨⟨hasol, 1, one_pos, R, hR, R, hR, ?_⟩, R, hR, R, hR, ?_⟩
  · intro G _ _ t ht hG
    rw [(VI_interior_iff (hlocal ht)).mp hG, zero_sub, norm_neg, one_mul]
    exact herror ht
  · intro G hG
    have hl : 0 < G (a - R) := by
      have hf : R < field (a - R) := by
        rcases ha with rfl | rfl <;> norm_num [R, field]
      have h := (abs_lt.mp (by simpa only [Real.norm_eq_abs] using hG.2 _ hleft)).1
      linarith only [hf, h]
    have hr : G (a + R) < 0 := by
      have hf : field (a + R) < -R := by
        rcases ha with rfl | rfl <;> norm_num [R, field]
      have h := (abs_lt.mp (by simpa only [Real.norm_eq_abs] using hG.2 _ hright)).2
      linarith only [hf, h]
    obtain ⟨t, ht, hzero⟩ :=
      intermediate_value_Icc' (show a - R ≤ a + R by linarith) hG.1.continuousOn ⟨hr.le, hl.le⟩
    have hb : t ∈ ball a R := by
      rw [mem_ball, Real.dist_eq, abs_lt]
      have hlt := lt_of_le_of_ne ht.1 (by
        intro he
        rw [← he] at hzero
        exact hl.ne' hzero)
      have hrt := lt_of_le_of_ne ht.2 (by
        intro he
        rw [he] at hzero
        exact hr.ne hzero)
      constructor <;> linarith only [hlt, hrt]
    exact ⟨t, hb, (VI_interior_iff (hlocal hb)).mpr hzero⟩

private theorem merit_eq (t : ℝ) (ht : t - field t ∈ interval) :
    merit t = (field t)^2 / 2 := by
  have hI := DGap.isSymmetricCoercive_id (E := ℝ)
  unfold merit
  rw [value_eq_objective_maximizer interval_nonempty isClosed_Icc interval_convex
    (isCoercive_smul hI.isCoercive one_pos)
    (isSymmetric_smul hI.isSymmetric 1)]
  change objective ((1 : ℝ) • LinearMap.id) field t
    (DGap.point interval_nonempty isClosed_Icc interval_convex hI.isCoercive one_pos field t) = _
  rw [DGap.point_eq_bestApprox interval_nonempty isClosed_Icc interval_convex one_pos]
  change objective ((1 : ℝ) • LinearMap.id) field t
    (bestApprox interval (t - (1 : ℝ)⁻¹ • field t)) = _
  simp only [inv_one, one_smul]
  rw [bestApprox_eq_self_of_mem interval_convex ht]
  simp only [objective, LinearMap.id_apply, Real.inner_apply]
  ring

private theorem merit_hasDerivAt (t : ℝ) (ht : t - field t ∈ Ioo (-1) 3) :
    HasDerivAt merit (field t * (-(3 * t ^ 2 - 6 * t + 2))) t := by
  have h := ((field_hasDerivAt t).pow 2).div_const 2
  have h' : HasDerivAt (fun z => (field z) ^ 2 / 2)
      (field t * (-(3 * t ^ 2 - 6 * t + 2))) t := by
    convert h using 1
    ring
  apply h'.congr_of_eventuallyEq
  have hF : Continuous (fun s => s - field s) := continuous_id.sub field_contDiff.continuous
  filter_upwards [hF.continuousAt.preimage_mem_nhds (Ioo_mem_nhds ht.1 ht.2)] with z hz
  exact merit_eq z ⟨hz.1.le, hz.2.le⟩

private theorem residual_pos {s : ℝ} (hs : 0 < s) : 0 < residual s := by
  unfold residual
  positivity

private theorem residual_lower {s : ℝ} (hs : 0 ≤ s) : 2 * s ≤ residual s := by
  have h : 2 ≤ 2 + 3 * s + s ^ 2 := by nlinarith only [hs, sq_nonneg s]
  simpa only [residual, mul_comm 2 s] using mul_le_mul_of_nonneg_left h hs

private theorem residual_factor_mono {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    2 + 3 * s + s ^ 2 ≤ 2 + 3 * t + t ^ 2 := by
  gcongr

private theorem residual_mono {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    residual s ≤ residual t := by
  unfold residual
  exact mul_le_mul hst (residual_factor_mono hs hst) (by positivity) (hs.trans hst)

private theorem slope_pos {s : ℝ} (hs : 0 ≤ s) : 0 < slope s := by
  unfold slope
  positivity

private theorem point_feasible (left : Bool) {s : ℝ} (hs : 0 ≤ s) (hb : s ≤ 1 / 16) :
    point left s ∈ Ioo (-1 : ℝ) 3 := by
  cases left <;> simp only [point, Bool.false_eq_true, ite_false, ite_true, mem_Ioo] <;>
    exact ⟨by linarith, by linarith⟩

private theorem point_projected (left : Bool) {s : ℝ} (hs : 0 ≤ s) (hb : s ≤ 1 / 16) :
    point left s - field (point left s) ∈ Ioo (-1 : ℝ) 3 := by
  have hqro := residual_mono hs hb
  have hqr : residual s ≤ 1 / 4 := hqro.trans (by norm_num [residual])
  have hq₀ : 0 ≤ residual s := by unfold residual; positivity
  rw [field_at_point]
  cases left <;>
    simp only [point, Bool.false_eq_true, ite_false, ite_true, mem_Ioo] <;>
    exact ⟨by linarith, by linarith⟩

private theorem merit_at_point (left : Bool) {s : ℝ} (hs : 0 ≤ s) (hb : s ≤ 1 / 16) :
    merit (point left s) = (residual s)^2 / 2 := by
  have ht := point_projected left hs hb
  rw [merit_eq _ ⟨ht.1.le, ht.2.le⟩, field_at_point]
  cases left <;> simp

private theorem fderiv_merit_at_point (left : Bool) {s : ℝ}
    (hs : 0 ≤ s) (hb : s ≤ 1 / 16) (d : ℝ) :
    fderiv ℝ merit (point left s) d = field (point left s) * (-slope s * d) := by
  rw [fderiv_eq_smul_deriv, (merit_hasDerivAt _ (point_projected left hs hb)).deriv, smul_eq_mul]
  cases left <;> simp [point, slope] <;> ring

private theorem newtonOffset_small {s : ℝ} (hs : 0 < s) (hb : s ≤ 1 / 16) :
    0 < newtonOffset s ∧ newtonOffset s ≤ s / 4 := by
  have h₀ := slope_pos hs.le
  constructor
  · unfold newtonOffset
    positivity
  · apply (div_le_iff₀ h₀).mpr
    have h₁ : s ^ 2 ≤ s / 16 := by
      nlinarith only [mul_nonneg hs.le (sub_nonneg.mpr hb)]
    have h₂ : s ^ 3 ≤ s ^ 2 / 16 := by
      nlinarith only [mul_nonneg (sq_nonneg s) (sub_nonneg.mpr hb)]
    unfold slope
    nlinarith only [hs, h₁, h₂]

private theorem slope_mul_displacement {s : ℝ} (hs : 0 ≤ s) :
    slope s * (s - newtonOffset s) = residual s := by
  have hn := (slope_pos hs).ne'
  unfold newtonOffset residual
  field_simp
  unfold slope
  ring

private theorem linearized_field (left : Bool) {s : ℝ} (z : ℝ) :
    DGap.linearizedField field (point left s) z =
      field (point left s) - slope s * (z - point left s) := by
  rw [DGap.linearizedField, fderiv_at_point]
  ring

private theorem newton_trial (left : Bool) {s : ℝ} (hs : 0 < s) (hb : s ≤ 1 / 16) :
    IsVariationalInequalitySolution (DGap.linearizedField field (point left s))
      0 0 interval (point left (newtonOffset s)) := by
  have hnew := newtonOffset_small hs hb
  have ht := point_feasible left hnew.1.le (by linarith only [hb, hnew.2])
  apply (VI_interior_iff ht).mpr
  rw [linearized_field, field_at_point]
  have he := slope_mul_displacement hs.le
  cases left
  · simp only [point, Bool.false_eq_true, ite_false]
    linear_combination he
  · simp only [point, ite_true]
    linear_combination -he

private theorem newton_merit_slope (left : Bool) {s : ℝ} (hs : 0 < s) (hb : s ≤ 1 / 16) :
    fderiv ℝ merit (point left s) (point left (newtonOffset s) - point left s) =
      -(residual s)^2 := by
  have hnew := newtonOffset_small hs hb
  have ht := point_feasible left hnew.1.le (by linarith only [hb, hnew.2])
  have hz := (VI_interior_iff ht).mp (newton_trial left hs hb)
  rw [linearized_field] at hz
  have he : -slope s * (point left (newtonOffset s) - point left s) = -field (point left s) := by
    linarith only [hz]
  rw [fderiv_merit_at_point left hs.le hb, he, field_at_point]
  cases left <;> simp <;> ring

private theorem point_nonstationary (left : Bool) {s : ℝ}
    (hs : 0 < s) (hb : s ≤ 1 / 16) :
    ¬ IsStationary interval ((1 : ℝ) • LinearMap.id) field (point left s) := by
  intro h
  have ht := (newton_trial left hs hb).1
  have hsign := (isVariationalInequalitySolution_zero_zero_iff.mp h).2 _ ht
  change 0 ≤ inner ℝ (gradient merit (point left s))
    (point left (newtonOffset s) - point left s) at hsign
  rw [inner_gradient_left, newton_merit_slope left hs hb] at hsign
  have hpos : 0 < (residual s)^2 := sq_pos_of_pos (residual_pos hs)
  linarith only [hpos, hsign]

private noncomputable def remote (left : Bool) : ℝ := if left then -1 else 3

private theorem remote_trial (left : Bool) {s : ℝ} (hs : 0 < s) (hb : s ≤ 1 / 16) :
    IsVariationalInequalitySolution (DGap.linearizedField field (point left s))
      0 0 interval (remote left) := by
  have h := point_feasible left hs.le hb
  have hH := (slope_pos hs.le).le
  have hQ := (residual_pos hs).le
  refine isVariationalInequalitySolution_zero_zero_iff.mpr ⟨?_, fun z hz => ?_⟩
  · cases left <;> norm_num [remote, interval]
  · rw [linearized_field, Real.inner_apply, field_at_point]
    cases left
    · simp only [remote, point, Bool.false_eq_true, ite_false]
      exact mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr (le_trans (neg_nonpos.mpr hQ)
          (mul_nonneg hH (by linarith)))) (sub_nonpos.mpr hz.2)
    · simp only [remote, point, ite_true]
      exact mul_nonneg (sub_nonneg.mpr (le_trans
        (mul_nonpos_of_nonneg_of_nonpos hH (by linarith)) hQ)) (sub_nonneg.mpr hz.1)

private theorem remote_rejected (left : Bool) {s : ℝ} (hs : 0 < s) (hb : s ≤ 1 / 16) :
    ¬ satisfiesNewtonDescent merit (1 / 4) 3 (point left s) (remote left - point left s) := by
  intro h
  have hp : 0 < fderiv ℝ merit (point left s) (remote left - point left s) := by
    rw [fderiv_merit_at_point left hs.le hb, field_at_point]
    have hH := slope_pos hs.le
    have hQ := residual_pos hs
    cases left
    · simp only [remote, point, Bool.false_eq_true, ite_false]
      exact mul_pos_of_neg_of_neg (neg_neg_of_pos hQ)
        (mul_neg_of_neg_of_pos (neg_neg_of_pos hH) (by linarith))
    · simp only [remote, point, ite_true]
      exact mul_pos hQ (mul_pos_of_neg_of_neg (neg_neg_of_pos hH) (by linarith))
  have hnonneg : 0 ≤ (1 / 4 : ℝ) * ‖remote left - point left s‖ ^ (3 : ℝ) := by positivity
  change (1 / 4 : ℝ) * ‖remote left - point left s‖ ^ (3 : ℝ) ≤
    -fderiv ℝ merit (point left s) (remote left - point left s) at h
  linarith only [hp, hnonneg, h]

private theorem newton_accepted (left : Bool) {s : ℝ} (hs : 0 < s) (hb : s ≤ 1 / 16) :
    let x := point left s
    let d := point left (newtonOffset s) - x
    satisfiesNewtonDescent merit (1 / 4) 3 x d ∧
      IsModifiedDiniArmijoIndex merit (1 / 4) (-fderiv ℝ merit x d) x d 0 := by
  have hnew := newtonOffset_small hs hb
  have hle : newtonOffset s ≤ s := by linarith only [hnew.2, hs]
  have hsmall : newtonOffset s ≤ 1 / 16 := hle.trans hb
  have hQ := residual_pos hs
  constructor
  · change (1 / 4 : ℝ) * ‖point left (newtonOffset s) - point left s‖ ^ ((3 : ℕ) : ℝ) ≤
      -fderiv ℝ merit (point left s) (point left (newtonOffset s) - point left s)
    rw [newton_merit_slope left hs hb, neg_neg, Real.rpow_natCast]
    have hn : ‖point left (newtonOffset s) - point left s‖ ≤ s := by
      rw [Real.norm_eq_abs, abs_le]
      cases left <;> simp only [point, Bool.false_eq_true, ite_false, ite_true] <;>
        exact ⟨by linarith only [hle, hnew.1], by linarith only [hle, hnew.1]⟩
    have hp : ‖point left (newtonOffset s) - point left s‖ ^ 3 ≤ s ^ 3 :=
      pow_le_pow_left₀ (norm_nonneg _) hn 3
    have h₁ : s ^ 3 ≤ s ^ 2 := by
      have h₂ : 0 ≤ 1 - s := by linarith only [hb]
      nlinarith only [mul_nonneg (sq_nonneg s) h₂]
    have h₂ := pow_le_pow_left₀ (by positivity : 0 ≤ 2 * s) (residual_lower hs.le) 2
    nlinarith only [hp, h₁, h₂, sq_nonneg s]
  · refine ⟨?_, fun _ _ => Nat.zero_le _⟩
    change merit (point left s + dyadicStep 0 • (point left (newtonOffset s) - point left s)) ≤
      merit (point left s) -
        min ((1 / 4 : ℝ) * dyadicStep 0 *
          (-fderiv ℝ merit (point left s) (point left (newtonOffset s) - point left s)))
          ((1 - 1 / 4) * merit (point left s))
    rw [show dyadicStep 0 = 1 by norm_num [dyadicStep], one_smul, add_sub_cancel,
      newton_merit_slope left hs hb, neg_neg,
      merit_at_point left hs.le hb, merit_at_point left hnew.1.le hsmall]
    apply le_trans _ (sub_le_sub_left (min_le_left _ _) _)
    have hq : residual (newtonOffset s) ≤ residual s / 4 := by
      have hd := residual_factor_mono hnew.1.le hle
      unfold residual
      have h₄ : 0 ≤ s / 4 := by positivity
      have hf : 0 ≤ 2 + 3 * newtonOffset s + (newtonOffset s) ^ 2 := by
        nlinarith only [hnew.1, sq_nonneg (newtonOffset s)]
      exact (mul_le_mul hnew.2 hd hf h₄).trans_eq (by ring)
    have hsq := pow_le_pow_left₀ (residual_pos hnew.1).le hq 2
    nlinarith only [hsq, sq_nonneg (residual s)]


private noncomputable def offset : ℕ → ℝ
  | 0 => 1 / 16
  | n + 1 => newtonOffset (offset n) / 2

private theorem offset_bounds (n : ℕ) : 0 < offset n ∧ offset n ≤ 1 / 16 := by
  induction n with
  | zero => norm_num [offset]
  | succ n ih =>
    have h := newtonOffset_small ih.1 ih.2
    change 0 < newtonOffset (offset n) / 2 ∧ newtonOffset (offset n) / 2 ≤ 1 / 16
    exact ⟨by linarith only [h.1], by linarith only [h.2, ih.2]⟩

private theorem offset_order (n : ℕ) :
    offset (n + 1) < newtonOffset (offset n) ∧ newtonOffset (offset n) < offset n := by
  have h := newtonOffset_small (offset_bounds n).1 (offset_bounds n).2
  exact ⟨by change newtonOffset (offset n) / 2 < _; linarith only [h.1],
    by linarith only [h.2, (offset_bounds n).1]⟩

private theorem offset_anti : StrictAnti offset :=
  strictAnti_nat_of_succ_lt fun n => (offset_order n).1.trans (offset_order n).2

private theorem newtonOffset_anti : StrictAnti (newtonOffset ∘ offset) :=
  strictAnti_nat_of_succ_lt fun n => (offset_order (n + 1)).2.trans (offset_order n).1

private theorem offset_avoids_newton (n m : ℕ) : offset n ≠ newtonOffset (offset m) := by
  rcases le_or_gt n m with h | h
  · exact ne_of_gt ((offset_order m).2.trans_le (offset_anti.antitone h))
  · exact ne_of_lt ((offset_anti.antitone (Nat.succ_le_of_lt h)).trans_lt (offset_order m).1)

private theorem offset_tendsto : Tendsto offset atTop (𝓝 0) := by
  have hb (n : ℕ) : offset n ≤ (1 / 16 : ℝ) * (1 / 2 : ℝ) ^ n := by
    induction n with
    | zero => norm_num [offset]
    | succ n ih =>
      have hn := newtonOffset_small (offset_bounds n).1 (offset_bounds n).2
      rw [pow_succ, ← mul_assoc]
      change newtonOffset (offset n) / 2 ≤ _
      linarith only [hn.2, ih, (offset_bounds n).1]
  have hpow := tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)
  exact squeeze_zero (fun n => (offset_bounds n).1.le) hb
    (by simpa only [mul_zero] using hpow.const_mul (1 / 16 : ℝ))

private theorem newtonOffset_tendsto : Tendsto (newtonOffset ∘ offset) atTop (𝓝 0) :=
  squeeze_zero
    (fun n => (newtonOffset_small (offset_bounds n).1 (offset_bounds n).2).1.le)
    (fun n => (offset_order n).2.le) offset_tendsto

private noncomputable def beforeStep (n : ℕ) : ℝ :=
  point (decide (n % 2 = 0)) (offset n)

private noncomputable def afterStep (n : ℕ) : ℝ :=
  point (decide (n % 2 = 0)) (newtonOffset (offset n))

private theorem beforeStep_feasible (n : ℕ) : beforeStep n ∈ interval :=
  let h := point_feasible (decide (n % 2 = 0)) (offset_bounds n).1.le (offset_bounds n).2
  ⟨h.1.le, h.2.le⟩

private theorem afterStep_feasible (n : ℕ) : afterStep n ∈ interval :=
  let h := point_feasible (decide (n % 2 = 0))
    (newtonOffset_small (offset_bounds n).1 (offset_bounds n).2).1.le
    ((offset_order n).2.le.trans (offset_bounds n).2)
  ⟨h.1.le, h.2.le⟩

private theorem point_offset_eq_of_eq {b c : Bool} {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) (he : point b s = point c t) : s = t := by
  cases b <;> cases c <;> simp only [point, Bool.false_eq_true, ite_false, ite_true] at he <;>
    linarith only [hs, ht, he]

private theorem afterStep_injective : Function.Injective afterStep := by
  intro n m h
  have hn := (newtonOffset_small (offset_bounds n).1 (offset_bounds n).2).1
  have hm := (newtonOffset_small (offset_bounds m).1 (offset_bounds m).2).1
  exact newtonOffset_anti.injective (point_offset_eq_of_eq hn hm h)

private theorem beforeStep_ne_afterStep (n m : ℕ) : beforeStep n ≠ afterStep m := by
  intro h
  have hm := (newtonOffset_small (offset_bounds m).1 (offset_bounds m).2).1
  exact offset_avoids_newton n m (point_offset_eq_of_eq (offset_bounds n).1 hm h)

private theorem afterStep_ne_zero (n : ℕ) : afterStep n ≠ 0 := by
  have h := (newtonOffset_small (offset_bounds n).1 (offset_bounds n).2).1
  unfold afterStep
  cases decide (n % 2 = 0) <;> simp only [point, Bool.false_eq_true, ite_false, ite_true] <;>
    intro he <;> linarith only [h, he]

private noncomputable def fallback (z : ℝ) : ℝ := by
  classical
  exact if h : ∃ n, z = afterStep n then beforeStep (Nat.find h + 1) else 0

private theorem fallback_afterStep (n : ℕ) : fallback (afterStep n) = beforeStep (n + 1) := by
  classical
  have hex : ∃ j, afterStep n = afterStep j := ⟨n, rfl⟩
  have he := afterStep_injective (Nat.find_spec hex)
  unfold fallback
  rw [dite_eq_left hex, ← he]

private theorem fallback_beforeStep (n : ℕ) : fallback (beforeStep n) = 0 := by
  classical
  unfold fallback
  exact dite_eq_right (fun ⟨m, hm⟩ => beforeStep_ne_afterStep n m hm)

private theorem fallback_zero : fallback 0 = 0 := by
  classical
  unfold fallback
  exact dite_eq_right (fun ⟨n, hn⟩ => afterStep_ne_zero n hn.symm)

private theorem fallback_mapsTo : MapsTo fallback interval interval := by
  classical
  intro z _
  unfold fallback
  split
  · exact beforeStep_feasible _
  · norm_num [interval]

private theorem merit_zero : merit 0 = 0 := by
  rw [merit_eq]
  · norm_num [field]
  · norm_num [field, interval]

private theorem fallback_nonincrease (z : ℝ) (hz : z ∈ interval) :
    merit (fallback z) ≤ merit z := by
  classical
  by_cases hex : ∃ n, z = afterStep n
  · obtain ⟨n, rfl⟩ := hex
    rw [fallback_afterStep]
    have hn := offset_bounds (n + 1)
    have hm := newtonOffset_small (offset_bounds n).1 (offset_bounds n).2
    unfold beforeStep afterStep
    rw [merit_at_point _ hn.1.le hn.2,
      merit_at_point _ hm.1.le ((offset_order n).2.le.trans (offset_bounds n).2)]
    have hq := residual_mono hn.1.le (offset_order n).1.le
    have hs := pow_le_pow_left₀ (residual_pos hn.1).le hq 2
    linarith only [hs]
  · have hf : fallback z = 0 := by unfold fallback; exact dite_eq_right hex
    rw [hf, merit_zero]
    apply value_nonneg interval_nonempty isClosed_Icc interval_convex
    · exact isCoercive_smul DGap.isSymmetricCoercive_id.isCoercive one_pos
    · exact isSymmetric_smul DGap.isSymmetricCoercive_id.isSymmetric 1
    · exact hz

private theorem fallback_orbit (z : ℝ) :
    Tendsto (fun n => (fallback^[n]) z) atTop (𝓝 0) := by
  classical
  have htwo : fallback (fallback z) = 0 := by
    by_cases hex : ∃ n, z = afterStep n
    · obtain ⟨n, rfl⟩ := hex
      rw [fallback_afterStep, fallback_beforeStep]
    · have hf : fallback z = 0 := by unfold fallback; exact dite_eq_right hex
      rw [hf, fallback_zero]
  have htail (j : ℕ) : (fallback^[2 + j]) z = 0 := by
    induction j with
    | zero =>
      change (fallback^[1 + 1]) z = 0
      rw [Function.iterate_succ_apply', show (1 : ℕ) = 0 + 1 by decide,
        Function.iterate_succ_apply', Function.iterate_zero_apply]
      exact htwo
    | succ j ih => rw [Nat.add_succ, Function.iterate_succ_apply', ih, fallback_zero]
  refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨2, fun k hk => ?_⟩)
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  exact (htail j).symm

private noncomputable def iterate (k : ℕ) : ℝ :=
  if k % 2 = 0 then beforeStep (k / 2) else afterStep (k / 2)

private theorem iterate_even (n : ℕ) : iterate (2 * n) = beforeStep n := by
  have hdiv : (2 * n) / 2 = n := by omega
  have hmod : (2 * n) % 2 = 0 := by omega
  simp only [iterate, hdiv, ite_eq_left hmod]

private theorem iterate_odd (n : ℕ) : iterate (2 * n + 1) = afterStep n := by
  have hdiv : (2 * n + 1) / 2 = n := by omega
  have hmod : (2 * n + 1) % 2 ≠ 0 := by omega
  simp only [iterate, hdiv, ite_eq_right hmod]

private theorem iterate_nonstationary (k : ℕ) :
    ¬ IsStationary interval ((1 : ℝ) • LinearMap.id) field (iterate k) := by
  unfold iterate beforeStep afterStep
  split
  · exact point_nonstationary _ (offset_bounds _).1 (offset_bounds _).2
  · have h := offset_bounds (k / 2)
    exact point_nonstationary _ (newtonOffset_small h.1 h.2).1
      ((offset_order _).2.le.trans h.2)

private theorem stable_cluster_run :
    ConstrainedNewtonLineSearchRun interval field fallback 1 (1 / 4) 3 (1 / 4) iterate
      (fun k => iterate (k + 1) - iterate k) (fun _ => 0) (fun k => decide (k % 2 = 0)) := by
  refine ⟨fun k => ?_, iterate_nonstationary, fun k hk => ?_, fun k hk => ?_⟩
  · unfold iterate
    split
    · exact beforeStep_feasible _
    · exact afterStep_feasible _
  · have hk' : k % 2 ≠ 0 := by simpa using hk
    have hb : iterate k = afterStep (k / 2) := by simp only [iterate, ite_eq_right hk']
    have hn : iterate (k + 1) = beforeStep (k / 2 + 1) := by
      rw [show k + 1 = 2 * (k / 2 + 1) by omega, iterate_even]
    rw [hb, hn, fallback_afterStep]
    refine ⟨rfl, Or.inr ⟨remote (decide ((k / 2) % 2 = 0)), ?_, ?_⟩⟩
    · exact remote_trial _
        (newtonOffset_small (offset_bounds _).1 (offset_bounds _).2).1
        ((offset_order _).2.le.trans (offset_bounds _).2)
    · exact remote_rejected _
        (newtonOffset_small (offset_bounds _).1 (offset_bounds _).2).1
        ((offset_order _).2.le.trans (offset_bounds _).2)
  · have hk' : k % 2 = 0 := by simpa using hk
    have hb : iterate k = beforeStep (k / 2) := by simp only [iterate, ite_eq_left hk']
    have hn : iterate (k + 1) = afterStep (k / 2) := by
      rw [show k + 1 = 2 * (k / 2) + 1 by omega, iterate_odd]
    rw [hb, hn, add_sub_cancel]
    have h := offset_bounds (k / 2)
    obtain ⟨hsafe, hindex⟩ := newton_accepted (decide ((k / 2) % 2 = 0)) h.1 h.2
    refine ⟨newton_trial _ h.1 h.2, hsafe, hindex, ?_⟩
    rw [show dyadicStep 0 = 1 by norm_num [dyadicStep], one_smul, add_sub_cancel]

private theorem iterate_subseq_zero : Tendsto (fun n : ℕ => iterate (4 * n)) atTop (𝓝 0) := by
  have hη : StrictMono (fun n : ℕ => 2 * n) := strictMono_nat_of_lt_succ fun n => by omega
  have h := (offset_tendsto.comp hη.tendsto_atTop).neg
  rw [neg_zero] at h
  refine h.congr fun n => ?_
  change -offset (2 * n) = iterate (4 * n)
  rw [show 4 * n = 2 * (2 * n) by omega, iterate_even]
  unfold beforeStep point
  have he : (2 * n) % 2 = 0 := by omega
  simp [he]

private theorem iterate_subseq_two : Tendsto (fun n : ℕ => iterate (4 * n + 2)) atTop (𝓝 2) := by
  have hη : StrictMono (fun n : ℕ => 2 * n + 1) := strictMono_nat_of_lt_succ fun n => by omega
  have h := (offset_tendsto.comp hη.tendsto_atTop).const_add 2
  rw [add_zero] at h
  refine h.congr fun n => ?_
  change 2 + offset (2 * n + 1) = iterate (4 * n + 2)
  rw [show 4 * n + 2 = 2 * (2 * n + 1) by omega, iterate_even]
  unfold beforeStep point
  have he : (2 * n + 1) % 2 ≠ 0 := by omega
  rw [decide_eq_false he]
  rfl

private theorem point_min_dist (left : Bool) {s : ℝ} (hs : 0 ≤ s) :
    min |point left s| |point left s - 2| ≤ s := by
  cases left
  · simp only [point, Bool.false_eq_true, ite_false, add_sub_cancel_left]
    rw [abs_of_nonneg hs]
    exact min_le_right _ _
  · simp only [point, ite_true, abs_neg, abs_of_nonneg hs]
    exact min_le_left _ _

private theorem iterate_dist_tendsto :
    Tendsto (fun k => min |iterate k| |iterate k - 2|) atTop (𝓝 0) := by
  have hdiv : Tendsto (fun k : ℕ => k / 2) atTop atTop :=
    tendsto_atTop.2 (fun n => eventually_atTop.2 ⟨2 * n, fun k hk => by omega⟩)
  refine squeeze_zero (fun _ => le_min (abs_nonneg _) (abs_nonneg _)) (fun k => ?_)
    (offset_tendsto.comp hdiv)
  unfold iterate
  split
  · exact point_min_dist _ (offset_bounds _).1.le
  · exact (point_min_dist _ ((newtonOffset_small (offset_bounds _).1 (offset_bounds _).2).1.le))
      |>.trans (offset_order _).2.le

private theorem iterate_clusters (z : ℝ) :
    MapClusterPt z atTop iterate ↔ z = 0 ∨ z = 2 := by
  constructor
  · intro h
    obtain ⟨η, hη, ht⟩ := h.tendsto_subseq
    have hlim := ht.abs.min ((ht.sub_const 2).abs)
    have hz := tendsto_nhds_unique hlim (iterate_dist_tendsto.comp hη.tendsto_atTop)
    change min |z| |z - 2| = 0 at hz
    rcases le_total |z| |z - 2| with hle | hle
    · rw [min_eq_left hle, abs_eq_zero] at hz
      exact Or.inl hz
    · rw [min_eq_right hle, abs_eq_zero] at hz
      exact Or.inr (sub_eq_zero.mp hz)
  · rintro (rfl | rfl)
    · have hη : StrictMono (fun n : ℕ => 4 * n) := strictMono_nat_of_lt_succ fun n => by omega
      exact MapClusterPt.of_comp hη.tendsto_atTop iterate_subseq_zero.mapClusterPt
    · have hη : StrictMono (fun n : ℕ => 4 * n + 2) :=
        strictMono_nat_of_lt_succ fun n => by omega
      exact MapClusterPt.of_comp hη.tendsto_atTop iterate_subseq_two.mapClusterPt

private theorem zero_stationary : IsStationary interval ((1 : ℝ) • LinearMap.id) field 0 := by
  have hI := DGap.isSymmetricCoercive_id (E := ℝ)
  exact isStationary_of_isSolution interval_nonempty isClosed_Icc interval_convex
    (isCoercive_smul hI.isCoercive one_pos) (isSymmetric_smul hI.isSymmetric 1)
    (field_hasDerivAt 0).hasFDerivAt (roots_stable 0 (Or.inl rfl)).1.1

/-- The stable-cluster convergence claim of **Theorem 10.4.24(d)** of
[facchinei2003finite] fails with the specified pure-orbit fallback assumptions.
For a cubic on a compact interval, alternation between Newton updates and
merit-decreasing fallback steps gives two distinct stable VI cluster points.
Every pure fallback orbit reaches zero in at most two steps. -/
theorem theorem_10_4_24_d_convergence_counterexample :
    ∃ (F M : ℝ → ℝ) (x d : ℕ → ℝ) (i : ℕ → ℕ) (u : ℕ → Bool),
      ContDiff ℝ 1 F ∧ MapsTo M (Icc (-1) 3) (Icc (-1) 3) ∧
      (∀ z ∈ Icc (-1 : ℝ) 3, value (Icc (-1) 3) ((1 : ℝ) • LinearMap.id) F (M z) ≤
        value (Icc (-1) 3) ((1 : ℝ) • LinearMap.id) F z) ∧
      (∀ z ∈ Icc (-1 : ℝ) 3, Tendsto (fun n => (M^[n]) z) atTop (𝓝 0)) ∧
      IsStationary (Icc (-1) 3) ((1 : ℝ) • LinearMap.id) F 0 ∧
      ConstrainedNewtonLineSearchRun (Icc (-1) 3) F M 1 (1 / 4) 3 (1 / 4) x d i u ∧
      (∀ z, MapClusterPt z atTop x ↔ z = 0 ∨ z = 2) ∧
      IsVIStableSolution (Icc (-1) 3) F 0 ∧ IsVIStableSolution (Icc (-1) 3) F 2 ∧
      ¬ Tendsto x atTop (𝓝 0) := by
  refine ⟨field, fallback, iterate, fun k => iterate (k + 1) - iterate k,
    fun _ => 0, fun k => decide (k % 2 = 0), field_contDiff, fallback_mapsTo, fallback_nonincrease,
    fun z _ => fallback_orbit z, zero_stationary, stable_cluster_run, iterate_clusters,
    roots_stable 0 (Or.inl rfl), roots_stable 2 (Or.inr rfl), ?_⟩
  intro h
  have hη : StrictMono (fun n : ℕ => 4 * n + 2) := strictMono_nat_of_lt_succ fun n => by omega
  have he := tendsto_nhds_unique (h.comp hη.tendsto_atTop) iterate_subseq_two
  exact (by norm_num : (0 : ℝ) ≠ 2) he

end FacchineiPang.Chapter10
