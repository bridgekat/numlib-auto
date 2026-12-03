/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Box.QiModels
import Numlib.Analysis.Calculus.FDeriv.LimitingJacobian.Existence
import Mathlib.Analysis.Calculus.Gradient.Basic

/-!
# Stationarity and regularity for Qi box merits
-/

open Filter InnerProductSpace Metric Set Topology

namespace BoxVI

variable {ι : Type*} [Fintype ι]

local notation "E" => EuclideanSpace ℝ ι
local notation "Pair" => ℝ × ℝ
local notation "Row" => Pair →L[ℝ] ℝ
local notation "K[" l "," u "]" => euclideanBox (fun i ↦ (l i : EReal)) (fun i ↦ (u i : EReal))

/-- Box regularity uses the zero and two sign sets of the Qi residual to
specify the test vectors and their derivative pairing witnesses. -/
def IsQiBoxRegular (l u : E) (F : E → E) (x : E) : Prop :=
  let R := qiBoxResidual l u F x
  ∀ z : E, z ≠ 0 →
    (∀ i, R i = 0 → z i = 0) →
    (∀ i, 0 < R i → 0 < z i) →
    (∀ i, R i < 0 → z i < 0) →
    ∃ y : E, y ≠ 0 ∧
      (∀ i, R i = 0 → y i = 0) ∧
      (∀ i, 0 < R i → 0 ≤ y i) ∧
      (∀ i, R i < 0 → y i ≤ 0) ∧
      0 ≤ inner ℝ z (fderiv ℝ F x y)

/-- The zero-coordinate and weak sign conditions of a box regularity witness. -/
def HasQiWeakSigns (R y : E) : Prop :=
  (∀ i, R i = 0 → y i = 0) ∧ (∀ i, 0 < R i → 0 ≤ y i) ∧ (∀ i, R i < 0 → y i ≤ 0)

omit [Fintype ι] in
private theorem isClosed_hasQiWeakSigns (R : E) : IsClosed {y | HasQiWeakSigns R y} := by
  have he : {y | HasQiWeakSigns R y} =
      ⋂ i, {y : E | R i = 0 → y i = 0} ∩
        ({y : E | 0 < R i → 0 ≤ y i} ∩ {y : E | R i < 0 → y i ≤ 0}) := by
    ext y
    simp [HasQiWeakSigns, forall_and]
  rw [he]
  apply isClosed_iInter
  intro i
  refine IsClosed.inter ?_ (IsClosed.inter ?_ ?_)
  · by_cases h : R i = 0
    · simpa [h] using isClosed_eq (PiLp.continuous_apply 2 _ i) continuous_const
    · simp [h]
  · by_cases h : 0 < R i
    · simpa [h] using isClosed_le continuous_const (PiLp.continuous_apply 2 _ i)
    · simp [h]
  · by_cases h : R i < 0
    · simpa [h] using isClosed_le (PiLp.continuous_apply 2 _ i) continuous_const
    · simp [h]

/-- At a point with nonzero residual, the test-vector side of box
regularity can use weak signs. Normalization preserves a nonzero witness. -/
theorem IsQiBoxRegular.exists_weak_witness {l u : E} {F : E → E} {x z : E}
    (h : IsQiBoxRegular l u F x) (hR : qiBoxResidual l u F x ≠ 0)
    (hz : HasQiWeakSigns (qiBoxResidual l u F x) z) :
    ∃ y : E, y ≠ 0 ∧ HasQiWeakSigns (qiBoxResidual l u F x) y ∧
      0 ≤ inner ℝ z (fderiv ℝ F x y) := by
  classical
  let R := qiBoxResidual l u F x
  have hR' : ∃ i, R i ≠ 0 := by
    by_contra! hzero
    exact hR (by ext i; exact hzero i)
  let v : E := WithLp.toLp 2 (fun i ↦ if R i < 0 then -1 else if 0 < R i then 1 else 0)
  let ε (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)
  have hε (k : ℕ) : 0 < ε k := by dsimp [ε]; positivity
  let z' (k : ℕ) := z + ε k • v
  have hzC (k : ℕ) (i : ι) (hi : R i = 0) : z' k i = 0 := by
    simp [z', v, hi, hz.1 i hi]
  have hzP (k : ℕ) (i : ι) (hi : 0 < R i) : 0 < z' k i := by
    have hp : v i = 1 := by simp [v, hi, hi.not_gt]
    change 0 < z i + ε k * v i
    rw [hp, mul_one]
    exact add_pos_of_nonneg_of_pos (hz.2.1 i hi) (hε k)
  have hzN (k : ℕ) (i : ι) (hi : R i < 0) : z' k i < 0 := by
    have hp : v i = -1 := by simp [v, hi]
    change z i + ε k * v i < 0
    rw [hp, mul_neg_one]
    exact add_neg_of_nonpos_of_neg (hz.2.2 i hi) (neg_neg_of_pos (hε k))
  have hz' (k : ℕ) : z' k ≠ 0 := by
    intro he
    obtain ⟨i, hi⟩ := hR'
    have he' : z' k i = 0 := congrArg (fun y : E ↦ y i) he
    rcases lt_or_gt_of_ne hi with hN | hP
    · exact (hzN k i hN).ne he'
    · exact (hzP k i hP).ne' he'
  choose w hw hwC hwP hwN hwI using fun k ↦ h (z' k) (hz' k) (hzC k) (hzP k) (hzN k)
  let y (k : ℕ) := ‖w k‖⁻¹ • w k
  have hnorm (k : ℕ) : 0 < ‖w k‖ := norm_pos_iff.mpr (hw k)
  have hyN (k : ℕ) : ‖y k‖ = 1 := by
    change ‖‖w k‖⁻¹ • w k‖ = 1
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hnorm k).le),
      inv_mul_cancel₀ (hnorm k).ne']
  have hyS (k : ℕ) : HasQiWeakSigns R (y k) := by
    refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · change ‖w k‖⁻¹ * w k i = 0
      rw [hwC k i hi, mul_zero]
    · exact mul_nonneg (inv_nonneg.mpr (hnorm k).le) (hwP k i hi)
    · exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (hnorm k).le) (hwN k i hi)
  have hyI (k : ℕ) : 0 ≤ inner ℝ (z' k) (fderiv ℝ F x (y k)) := by
    simp only [y, map_smul, real_inner_smul_right]
    exact mul_nonneg (inv_nonneg.mpr (hnorm k).le) (hwI k)
  let C := sphere (0 : E) 1 ∩ {y | HasQiWeakSigns R y}
  have hc : IsCompact C := (isCompact_sphere _ _).inter_right (isClosed_hasQiWeakSigns R)
  have hyC (k : ℕ) : y k ∈ C := ⟨by simpa [mem_sphere, dist_zero_right] using hyN k, hyS k⟩
  obtain ⟨y₀, hy₀, k, hk, hy⟩ := hc.tendsto_subseq hyC
  have hyone : ‖y₀‖ = 1 := by simpa [mem_sphere, dist_zero_right] using hy₀.1
  refine ⟨y₀, fun h0 ↦ by simp [h0] at hyone, hy₀.2, ?_⟩
  have hzt : Tendsto z' atTop (𝓝 z) := by
    have he : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    simpa only [z', zero_smul, add_zero] using
      (tendsto_const_nhds (x := z)).add (he.smul (tendsto_const_nhds (x := v)))
  have hF := (fderiv ℝ F x).continuous.continuousAt.tendsto.comp hy
  exact ge_of_tendsto' ((hzt.comp hk.tendsto_atTop).inner hF) fun n ↦ hyI (k n)

private theorem hasFDerivAt_qi_halfSq {a b : ℝ} (hab : a < b) {p : Pair} {J : Row}
    (hJ : J ∈ clarkeJacobianWithin (qiResidual a b) univ p) :
    HasFDerivAt (fun z ↦ qiResidual a b z ^ 2 / 2) (qiResidual a b p • J) p := by
  have hL : LocallyLipschitz (qiResidual a b) :=
    fun q ↦ (isStronglySemismoothAt_qiResidual a b q).1.self_of_nhds.choose_spec.1
  by_cases hp : qiResidual a b p = 0
  · have hd := (hL.hasFDerivAt_sq_of_eq_zero hp).const_mul (1 / 2 : ℝ)
    convert hd using 1
    · funext y
      ring
    · simp [hp]
  · have hna : p ≠ (a, 0) := fun he ↦ hp (he.symm ▸
      (qiResidual_eq_zero_iff hab.le).mpr ⟨⟨le_rfl, hab.le⟩, by simp⟩)
    have hnb : p ≠ (b, 0) := fun he ↦ hp (he.symm ▸
      (qiResidual_eq_zero_iff hab.le).mpr ⟨⟨hab.le, le_rfl⟩, by simp⟩)
    have hs := contDiffAt_qiResidual_of_ne_corner hab.le hna hnb
    rw [hs.clarkeJacobianWithin_eq_singleton (mem_univ p), mem_singleton_iff] at hJ
    have hd := ((hs.differentiableAt one_ne_zero).hasFDerivAt.pow 2).const_mul (1 / 2 : ℝ)
    rw [hJ]
    convert hd using 1
    · funext y
      ring
    · apply ContinuousLinearMap.ext
      intro y
      simp [smul_eq_mul]
      ring

private theorem qiBoxMerit_eq_sum (l u : E) (F : E → E) (x : E) :
    qiBoxMerit l u F x = ∑ i, qiResidual (l i) (u i) (x i, F x i) ^ 2 / 2 := by
  rw [qiBoxMerit, EuclideanSpace.real_norm_sq_eq, Finset.sum_div]
  rfl

private theorem scalar_row_apply (J : Row) (p : Pair) :
    J p = p.1 * J (1, 0) + p.2 * J (0, 1) := by
  conv_lhs =>
    rw [show p = p.1 • ((1, 0) : Pair) + p.2 • ((0, 1) : Pair) by ext <;> simp]
  simp only [map_add, map_smul, smul_eq_mul]

/-- At a stationary point of Qi merit, box regularity characterizes a
solution of the finite box VI. -/
theorem qiBoxSolution_iff_regular_of_stationary {l u : E} (hlu : ∀ i, l i < u i)
    {F : E → E} {x : E} (hF : DifferentiableAt ℝ F x)
    (hS : gradient (qiBoxMerit l u F) x = 0) :
    IsVariationalInequalitySolution F 0 0 (K[l,u]) x ↔ IsQiBoxRegular l u F x := by
  rw [← qiBoxResidual_eq_zero_iff (fun i ↦ (hlu i).le) F x]
  let R := qiBoxResidual l u F x
  constructor
  · intro h z hz hzC _ _
    exact (hz (by ext i; exact hzC i (congrArg (fun v : E ↦ v i) h))).elim
  · intro hreg
    by_contra hR
    have hne (i : ι) :
        (clarkeJacobianWithin (qiResidual (l i) (u i)) univ (x i, F x i)).Nonempty := by
      have h := (isStronglySemismoothAt_qiResidual (l i) (u i) (x i, F x i)).1.self_of_nhds
      obtain ⟨K, U, hU, hL⟩ := h.choose_spec.1
      obtain ⟨J, hJ⟩ := limitingJacobianWithin_nonempty_of_lipschitzOnWith isOpen_univ
        (mem_univ (x i, F x i)) hU hL
      exact ⟨J, limitingJacobianWithin_subset_clarkeJacobianWithin hJ⟩
    choose J hJ using hne
    let a (i : ι) := J i (1, 0) * R i
    let z : E := WithLp.toLp 2 (fun i ↦ J i (0, 1) * R i)
    have hz : HasQiWeakSigns R z := by
      refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
      · change J i (0, 1) * R i = 0
        rw [hi, mul_zero]
      · exact mul_nonneg (hasQiResidualRowSigns (hlu i) (hJ i)).2.1 hi.le
      · exact mul_nonpos_of_nonneg_of_nonpos (hasQiResidualRowSigns (hlu i) (hJ i)).2.1 hi.le
    obtain ⟨y, hy, ⟨hyC, hyP, hyN⟩, hPair⟩ := hreg.exists_weak_witness hR hz
    have ha (i : ι) (hi : R i ≠ 0) : 0 < J i (1, 0) :=
      qiResidual_first_coeff_pos_of_ne_zero (hlu i) hi (hJ i)
    have hnonneg (i : ι) : 0 ≤ a i * y i := by
      rcases lt_trichotomy (R i) 0 with hi | hi | hi
      · exact mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonneg_of_nonpos
          (ha i hi.ne).le hi.le) (hyN i hi)
      · change 0 ≤ (J i (1, 0) * R i) * y i
        rw [hi, mul_zero, zero_mul]
      · exact mul_nonneg (mul_nonneg (ha i hi.ne').le hi.le) (hyP i hi)
    have hy' : ∃ i, y i ≠ 0 := by
      by_contra! hh
      exact hy (by ext i; exact hh i)
    obtain ⟨j, hj⟩ := hy'
    have hp : 0 < a j * y j := by
      rcases lt_trichotomy (R j) 0 with hi | hi | hi
      · exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (ha j hi.ne) hi)
          (lt_of_le_of_ne (hyN j hi) hj)
      · exact (hj (hyC j hi)).elim
      · exact mul_pos (mul_pos (ha j hi.ne') hi)
          (lt_of_le_of_ne (hyP j hi) hj.symm)
    have hsum : 0 < ∑ i, a i * y i := hp.trans_le
      (Finset.single_le_sum (fun i _ ↦ hnonneg i) (Finset.mem_univ j))
    let D (i : ι) : E →L[ℝ] ℝ := (R i • J i).comp
      ((EuclideanSpace.proj i).prod ((EuclideanSpace.proj i).comp (fderiv ℝ F x)))
    have hd (i : ι) : HasFDerivAt (fun w ↦ qiResidual (l i) (u i) (w i, F w i) ^ 2 / 2)
        (D i) x := by
      let P := EuclideanSpace.proj (𝕜 := ℝ) i
      have hP : HasFDerivAt (fun w : E ↦ (w i, F w i))
          (P.prod (P.comp (fderiv ℝ F x))) x :=
        P.hasFDerivAt.prodMk (P.hasFDerivAt.comp x hF.hasFDerivAt)
      exact (hasFDerivAt_qi_halfSq (hlu i) (hJ i)).comp x hP
    have hderiv : HasFDerivAt (qiBoxMerit l u F) (∑ i, D i) x := by
      rw [funext (qiBoxMerit_eq_sum l u F)]
      convert (HasFDerivAt.sum (u := Finset.univ) fun i _ ↦ hd i) using 1
      funext w
      simp only [Finset.sum_apply]
    have hz' : fderiv ℝ (qiBoxMerit l u F) x = 0 := by
      apply (toDual ℝ E).symm.injective
      simpa only [gradient, map_zero] using hS
    have hEq := congrArg (fun B : E →L[ℝ] ℝ ↦ B y) (hderiv.fderiv.symm.trans hz')
    change (∑ i, D i) y = 0 at hEq
    rw [sum_apply] at hEq
    have hSum : (∑ i, D i y) = (∑ i, a i * y i) + inner ℝ z (fderiv ℝ F x y) := by
      rw [PiLp.inner_apply, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      change R i * J i (y i, fderiv ℝ F x y i) =
        (J i (1, 0) * R i) * y i + fderiv ℝ F x y i * (J i (0, 1) * R i)
      rw [scalar_row_apply]
      ring
    rw [hSum] at hEq
    linarith only [hEq, hsum, hPair]

end BoxVI
