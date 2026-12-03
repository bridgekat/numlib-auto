/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Box.QiResidual
import Numlib.Analysis.Calculus.FDeriv.LimitingJacobian.Smooth

/-!
# Derivatives of the Qi box residual
-/

open Filter Numlib.Optimization Set Topology

namespace BoxVI

local notation "Pair" => ℝ × ℝ
local notation "Row" => Pair →L[ℝ] ℝ
local notation "P" => ContinuousLinearMap.fst ℝ ℝ ℝ
local notation "Q" => ContinuousLinearMap.snd ℝ ℝ ℝ

private noncomputable def cutRadius (r s : ℝ) := √((max 0 r) ^ 2 + s ^ 2)

private theorem cutRadius_zero_first (s : ℝ) : cutRadius 0 s = |s| := by
  simp [cutRadius, Real.sqrt_sq_eq_abs]

private theorem cutRadius_nonpos_first {r : ℝ} (hr : r ≤ 0) (s : ℝ) :
    cutRadius r s = |s| := by
  simp [cutRadius, max_eq_left hr, Real.sqrt_sq_eq_abs]

private theorem cutRadius_zero_second (r : ℝ) : cutRadius r 0 = max 0 r := by
  simp [cutRadius]

private theorem contDiff_posPart_sq : ContDiff ℝ 1 (fun r : ℝ ↦ (max 0 r) ^ 2) := by
  have hL : LipschitzWith 1 (fun r : ℝ ↦ max 0 r) := LipschitzWith.id.const_max 0
  apply hL.locallyLipschitz.contDiff_one_sq_of_ne_zero
  intro r hr
  have h : 0 < r := by
    by_contra! hn
    simp [max_eq_left hn] at hr
  refine contDiffAt_id.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds h] with y hy
  simp [max_eq_right hy.le]

private theorem hasDerivAt_posPart_sq (r : ℝ) :
    HasDerivAt (fun r : ℝ ↦ (max 0 r) ^ 2) (2 * max 0 r) r := by
  by_cases h : 0 < r
  · have hd : HasDerivAt (fun r : ℝ ↦ r ^ 2) (2 * r) r := by
      simpa using (hasDerivAt_pow 2 r)
    rw [max_eq_right h.le]
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds h] with y hy
    simp [max_eq_right hy.le]
  · have hz : max 0 r = 0 := max_eq_left (not_lt.mp h)
    have hL : LipschitzWith 1 (fun r : ℝ ↦ max 0 r) := LipschitzWith.id.const_max 0
    rw [hz, mul_zero]
    simpa using (hL.locallyLipschitz.hasFDerivAt_sq_of_eq_zero hz).hasDerivAt

private theorem contDiffAt_cutRadius_comp {f g : Pair → ℝ} {p : Pair}
    (hf : ContDiffAt ℝ 1 f p) (hg : ContDiffAt ℝ 1 g p)
    (hp : 0 < (max 0 (f p)) ^ 2 + g p ^ 2) :
    ContDiffAt ℝ 1 (fun z ↦ cutRadius (f z) (g z)) p :=
  (((contDiff_posPart_sq.contDiffAt).comp p hf).add (hg.pow 2)).sqrt hp.ne'

private theorem hasFDerivAt_cutRadius_comp {f g : Pair → ℝ} {F G : Row} {p : Pair}
    (hf : HasFDerivAt f F p) (hg : HasFDerivAt g G p)
    (hp : 0 < (max 0 (f p)) ^ 2 + g p ^ 2) :
    HasFDerivAt (fun z ↦ cutRadius (f z) (g z))
      ((max 0 (f p) / cutRadius (f p) (g p)) • F + (g p / cutRadius (f p) (g p)) • G) p := by
  have h := (((hasDerivAt_posPart_sq (f p)).comp_hasFDerivAt p hf).add (hg.pow 2)).sqrt hp.ne'
  have hR : 0 < cutRadius (f p) (g p) := Real.sqrt_pos.mpr hp
  convert h using 1
  · funext x
    rfl
  · apply ContinuousLinearMap.ext
    intro x
    simp only [add_apply, smul_apply, smul_eq_mul, Nat.reduceSub, pow_one, Pi.add_apply,
      Function.comp_apply, two_smul, cutRadius]
    field_simp [hR.ne']
    ring

private theorem cutRadius_input_pos_of_right {r s : ℝ} (hs : s ≠ 0) :
    0 < (max 0 r) ^ 2 + s ^ 2 :=
  add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hs)

private theorem qiResidual_eventuallyEq_of_pos {a b : ℝ} {p : Pair} (hp : 0 < p.2) :
    qiResidual a b =ᶠ[𝓝 p]
      (fun z ↦ z.1 - a + cutRadius (z.1 - b) z.2 - cutRadius (z.1 - a) z.2) := by
  filter_upwards [continuousAt_const.eventually_lt continuousAt_snd hp] with z hz
  exact qiResidual_eq_of_nonneg hz.le

private theorem contDiffAt_qiResidual_of_pos {a b : ℝ} {p : Pair} (hp : 0 < p.2) :
    ContDiffAt ℝ 1 (qiResidual a b) p := by
  have hd (c : ℝ) : ContDiffAt ℝ 1 (fun z : Pair ↦ cutRadius (z.1 - c) z.2) p :=
    contDiffAt_cutRadius_comp (contDiffAt_fst.sub contDiffAt_const) contDiffAt_snd
      (cutRadius_input_pos_of_right hp.ne')
  exact (((contDiffAt_fst.sub contDiffAt_const).add (hd b)).sub (hd a)).congr_of_eventuallyEq
    (qiResidual_eventuallyEq_of_pos hp)

private theorem hasFDerivAt_qiResidual_of_pos {a b : ℝ} {p : Pair} (hp : 0 < p.2) :
    let t₁ := max 0 (p.1 - a)
    let t₂ := max 0 (p.1 - b)
    let r₁ := cutRadius (p.1 - a) p.2
    let r₂ := cutRadius (p.1 - b) p.2
    let D : Row := (1 + t₂ / r₂ - t₁ / r₁) • P + (p.2 / r₂ - p.2 / r₁) • Q
    HasFDerivAt (qiResidual a b) D p := by
  dsimp only
  have hd (c : ℝ) := hasFDerivAt_cutRadius_comp ((P).hasFDerivAt.sub_const c)
    (Q).hasFDerivAt (cutRadius_input_pos_of_right hp.ne')
  have h := (((P).hasFDerivAt.sub_const a).add (hd b)).sub (hd a)
  refine (h.congr_of_eventuallyEq (qiResidual_eventuallyEq_of_pos hp)).congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro x
  simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', smul_eq_mul]
  ring

private theorem qiResidual_eventuallyEq_zero_field_left {a b r : ℝ} (hab : a ≤ b) (hr : r < a) :
    qiResidual a b =ᶠ[𝓝 (r, (0 : ℝ))]
      (fun z ↦ z.1 - b + cutRadius (-z.2) (z.1 - b) - cutRadius (-z.2) (z.1 - a)) := by
  filter_upwards [continuousAt_fst.eventually_lt continuousAt_const hr] with z hz
  have hz' : z.1 < b := hz.trans_le hab
  rw [qiResidual_eq_piecewise hab]
  by_cases hs : 0 ≤ z.2
  · rw [ite_eq_left hs, ite_eq_left hz.le, cutRadius_nonpos_first (neg_nonpos.mpr hs),
      cutRadius_nonpos_first (neg_nonpos.mpr hs), abs_of_nonpos (sub_nonpos.mpr hz'.le),
      abs_of_nonpos (sub_nonpos.mpr hz.le)]
    ring
  · rw [ite_eq_right hs, ite_eq_right (not_le.mpr hz'), ite_eq_right (not_le.mpr hz)]
    simp only [cutRadius, max_eq_right (neg_nonneg.mpr (lt_of_not_ge hs).le), neg_sq]
    rw [add_comm (z.2 ^ 2) ((z.1 - a) ^ 2), add_comm (z.2 ^ 2) ((z.1 - b) ^ 2)]
    ring

private theorem qiResidual_eventuallyEq_zero_field_inside {a b r : ℝ} (ha : a < r) (hb : r < b) :
    qiResidual a b =ᶠ[𝓝 (r, (0 : ℝ))]
      (fun z ↦ z.2 + (z.1 - a - cutRadius z.2 (z.1 - a)) +
        (z.1 - b + cutRadius (-z.2) (z.1 - b))) := by
  filter_upwards [continuousAt_const.eventually_lt continuousAt_fst ha,
    continuousAt_fst.eventually_lt continuousAt_const hb] with z hza hzb
  rw [qiResidual_eq_piecewise (ha.trans hb).le]
  by_cases hs : 0 ≤ z.2
  · rw [ite_eq_left hs, ite_eq_right (not_le.mpr hza), ite_eq_left hzb.le,
      cutRadius_nonpos_first (neg_nonpos.mpr hs), abs_of_nonpos (sub_nonpos.mpr hzb.le)]
    simp only [cutRadius, max_eq_right hs, add_comm (z.2 ^ 2) ((z.1 - a) ^ 2)]
    ring
  · rw [ite_eq_right hs, ite_eq_right (not_le.mpr hzb), ite_eq_left hza.le,
      cutRadius_nonpos_first (lt_of_not_ge hs).le, abs_of_nonneg (sub_nonneg.mpr hza.le)]
    simp only [cutRadius, max_eq_right (neg_nonneg.mpr (lt_of_not_ge hs).le), neg_sq,
      add_comm (z.2 ^ 2) ((z.1 - b) ^ 2)]
    ring

private theorem contDiffAt_qiResidual_zero_field_left {a b r : ℝ} (hab : a ≤ b) (hr : r < a) :
    ContDiffAt ℝ 1 (qiResidual a b) (r, 0) := by
  have hd (c : ℝ) (hc : r < c) :
      ContDiffAt ℝ 1 (fun z : Pair ↦ cutRadius (-z.2) (z.1 - c)) (r, 0) :=
    contDiffAt_cutRadius_comp contDiffAt_snd.neg (contDiffAt_fst.sub contDiffAt_const)
      (cutRadius_input_pos_of_right (sub_neg.mpr hc).ne)
  have hBase : ContDiffAt ℝ 1 (fun z : Pair ↦ z.1 - b) (r, 0) :=
    contDiffAt_fst.sub contDiffAt_const
  have h := ((hBase.add (hd b (hr.trans_le hab))).sub (hd a hr))
  exact h.congr_of_eventuallyEq (qiResidual_eventuallyEq_zero_field_left hab hr)

private theorem contDiffAt_qiResidual_zero_field_inside {a b r : ℝ} (ha : a < r) (hb : r < b) :
    ContDiffAt ℝ 1 (qiResidual a b) (r, 0) := by
  have hd₁ : ContDiffAt ℝ 1 (fun z : Pair ↦ cutRadius z.2 (z.1 - a)) (r, 0) :=
    contDiffAt_cutRadius_comp contDiffAt_snd (contDiffAt_fst.sub contDiffAt_const)
      (cutRadius_input_pos_of_right (sub_pos.mpr ha).ne')
  have hd₂ : ContDiffAt ℝ 1 (fun z : Pair ↦ cutRadius (-z.2) (z.1 - b)) (r, 0) :=
    contDiffAt_cutRadius_comp contDiffAt_snd.neg (contDiffAt_fst.sub contDiffAt_const)
      (cutRadius_input_pos_of_right (sub_neg.mpr hb).ne)
  exact ((contDiffAt_snd.add ((contDiffAt_fst.sub contDiffAt_const).sub hd₁)).add
    ((contDiffAt_fst.sub contDiffAt_const).add hd₂)).congr_of_eventuallyEq
      (qiResidual_eventuallyEq_zero_field_inside ha hb)

private theorem contDiffAt_qiResidual_reflect {a b : ℝ} {p : Pair}
    (h : ContDiffAt ℝ 1 (qiResidual (-b) (-a)) (-p)) :
    ContDiffAt ℝ 1 (qiResidual a b) p := by
  have he : qiResidual a b = fun z : Pair ↦ -qiResidual (-b) (-a) (-z) :=
    funext fun z ↦ qiResidual_reflect a b z.1 z.2
  rw [he]
  exact (h.comp p ((-ContinuousLinearMap.id ℝ Pair).contDiff.contDiffAt)).neg

/-- The Qi residual is continuously differentiable away from the two
endpoint pairs with zero field. -/
theorem contDiffAt_qiResidual_of_ne_corner {a b : ℝ} (hab : a ≤ b) {p : Pair}
    (ha : p ≠ (a, 0)) (hb : p ≠ (b, 0)) : ContDiffAt ℝ 1 (qiResidual a b) p := by
  obtain ⟨r, s⟩ := p
  rcases lt_trichotomy s 0 with hs | hs | hs
  · apply contDiffAt_qiResidual_reflect
    exact contDiffAt_qiResidual_of_pos (neg_pos.mpr hs)
  · subst s
    rcases lt_trichotomy r a with hr | hr | hr
    · exact contDiffAt_qiResidual_zero_field_left hab hr
    · exact (ha (Prod.ext hr rfl)).elim
    · rcases lt_trichotomy r b with h | h | h
      · exact contDiffAt_qiResidual_zero_field_inside hr h
      · exact (hb (Prod.ext h rfl)).elim
      · apply contDiffAt_qiResidual_reflect
        simpa using contDiffAt_qiResidual_zero_field_left (neg_le_neg hab) (neg_lt_neg h)
  · exact contDiffAt_qiResidual_of_pos hs

private theorem hasFDerivAt_qiResidual_reflect {a b : ℝ} {p : Pair} {D : Row}
    (h : HasFDerivAt (qiResidual (-b) (-a)) D (-p)) : HasFDerivAt (qiResidual a b) D p := by
  have h' := (h.comp p ((-ContinuousLinearMap.id ℝ Pair).hasFDerivAt (x := p))).neg
  convert h' using 1
  · funext z
    exact qiResidual_reflect a b z.1 z.2
  · apply ContinuousLinearMap.ext
    intro z
    simp

private theorem hasFDerivAt_radius_zero_field (r c : ℝ) {G : Row} (hG : G (r, 0) = 0)
    (hr : r - c ≠ 0) :
    HasFDerivAt (fun z : Pair ↦ cutRadius (G z) (z.1 - c)) (((r - c) / |r - c|) • P) (r, 0) := by
  have h : 0 < (max 0 (G (r, 0))) ^ 2 + (r - c) ^ 2 := by
    rw [hG, max_self, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_add]
    exact sq_pos_of_ne_zero hr
  apply (hasFDerivAt_cutRadius_comp G.hasFDerivAt ((P).hasFDerivAt.sub_const c) h).congr_fderiv
  simp [hG, cutRadius_zero_first]

private theorem hasFDerivAt_qiResidual_zero_field_left {a b r : ℝ} (hab : a ≤ b) (hr : r < a) :
    HasFDerivAt (qiResidual a b) P (r, 0) := by
  have hd (c : ℝ) (hc : r < c) :
      HasFDerivAt (fun z : Pair ↦ cutRadius (-z.2) (z.1 - c)) (-P) (r, 0) := by
    have h := hasFDerivAt_radius_zero_field r c (G := -Q) (by simp) (sub_neg.mpr hc).ne
    have he : (r - c) / |r - c| = -1 := by
      rw [abs_of_neg (sub_neg.mpr hc), div_neg, div_self (sub_neg.mpr hc).ne]
    rw [he, neg_one_smul] at h
    exact h
  have h := (((P).hasFDerivAt.sub_const b).add (hd b (hr.trans_le hab))).sub (hd a hr)
  exact (h.congr_of_eventuallyEq (qiResidual_eventuallyEq_zero_field_left hab hr)).congr_fderiv
    (by abel)

private theorem hasFDerivAt_qiResidual_zero_field_inside {a b r : ℝ} (ha : a < r) (hb : r < b) :
    HasFDerivAt (qiResidual a b) Q (r, 0) := by
  have hd₁ : HasFDerivAt (fun z : Pair ↦ cutRadius z.2 (z.1 - a)) P (r, 0) := by
    have h := hasFDerivAt_radius_zero_field r a (G := Q) rfl (sub_pos.mpr ha).ne'
    rw [abs_of_pos (sub_pos.mpr ha), div_self (sub_pos.mpr ha).ne', one_smul] at h
    exact h
  have hd₂ : HasFDerivAt (fun z : Pair ↦ cutRadius (-z.2) (z.1 - b)) (-P) (r, 0) := by
    have h := hasFDerivAt_radius_zero_field r b (G := -Q) (by simp) (sub_neg.mpr hb).ne
    rw [abs_of_neg (sub_neg.mpr hb), div_neg, div_self (sub_neg.mpr hb).ne, neg_one_smul] at h
    exact h
  have h := (((Q).hasFDerivAt).add (((P).hasFDerivAt.sub_const a).sub hd₁)).add
    (((P).hasFDerivAt.sub_const b).add hd₂)
  exact (h.congr_of_eventuallyEq (qiResidual_eventuallyEq_zero_field_inside ha hb)).congr_fderiv
    (by abel)

private theorem hasFDerivAt_qiResidual_zero_field_right {a b r : ℝ} (hab : a ≤ b) (hr : b < r) :
    HasFDerivAt (qiResidual a b) P (r, 0) := by
  apply hasFDerivAt_qiResidual_reflect
  simpa using hasFDerivAt_qiResidual_zero_field_left (neg_le_neg hab) (neg_lt_neg hr)

private theorem qiResidual_not_differentiableAt_lower {a b : ℝ} (hab : a < b) :
    ¬ DifferentiableAt ℝ (qiResidual a b) (a, 0) := by
  let p : Pair := (a, 0)
  let d : Pair := (1, 0)
  have hP : HasRightLineDerivAt (qiResidual a b) 0 p d := by
    refine (hasDerivWithinAt_const 0 (Ici 0) 0).congr_of_eventuallyEq ?_ ?_
    · filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
        (gt_mem_nhds (show 0 < b - a by linarith))] with t h₁ h₂
      have ht : 0 ≤ t := h₁
      change qiResidual a b (a + t • (1 : ℝ), 0 + t • (0 : ℝ)) = 0
      rw [smul_eq_mul, smul_zero, mul_one, add_zero]
      exact (qiResidual_eq_zero_iff hab.le).mpr
        ⟨⟨by linarith, by linarith⟩, fun _ _ ↦ by simp⟩
    · simp [p, qiResidual_eq_zero_iff hab.le, hab.le]
  have hN : HasRightLineDerivAt (qiResidual a b) (-1) p (-d) := by
    have hh : HasDerivWithinAt (fun t : ℝ ↦ -t) (-1) (Ici 0) 0 :=
      (hasDerivAt_id (0 : ℝ)).neg.hasDerivWithinAt
    refine hh.congr (fun t ht ↦ ?_) ?_
    · have ht' : 0 ≤ t := ht
      change qiResidual a b (a + t • (-1 : ℝ), 0 + t • (-(0 : ℝ))) = -t
      simp only [smul_eq_mul, mul_neg_one, neg_zero, mul_zero, add_zero]
      rw [qiResidual_eq_piecewise hab.le, ite_eq_left le_rfl, ite_eq_left (by linarith)]
      ring
    · simp [p, qiResidual_eq_zero_iff hab.le, hab.le]
  intro h
  have hf := h.hasFDerivAt
  have h₁ := (hf.hasRightLineDerivAt d).bouligandDerivative_eq.symm.trans hP.bouligandDerivative_eq
  have h₂ := (hf.hasRightLineDerivAt (-d)).bouligandDerivative_eq.symm.trans
    hN.bouligandDerivative_eq
  rw [map_neg, h₁, neg_zero] at h₂
  norm_num at h₂

private theorem qiResidual_not_differentiableAt_upper {a b : ℝ} (hab : a < b) :
    ¬ DifferentiableAt ℝ (qiResidual a b) (b, 0) := by
  intro h
  apply qiResidual_not_differentiableAt_lower (neg_lt_neg hab)
  exact (hasFDerivAt_qiResidual_reflect (a := -b) (b := -a) (p := (-b, 0))
    (D := fderiv ℝ (qiResidual a b) (b, 0)) (by simpa using h.hasFDerivAt)).differentiableAt

private theorem normalized_pair_sum_bounds {t s : ℝ} (ht : 0 ≤ t) (hs : 0 < s) :
    let R := √(t ^ 2 + s ^ 2)
    1 ≤ t / R + s / R ∧ t / R + s / R ≤ 3 / 2 ∧ t / R < 1 := by
  dsimp only
  let R := √(t ^ 2 + s ^ 2)
  have hR : 0 < R := Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hs))
  have hEq : R ^ 2 = t ^ 2 + s ^ 2 := Real.sq_sqrt (by positivity)
  let u := t / R
  let v := s / R
  have hu : 0 ≤ u := div_nonneg ht hR.le
  have hv : 0 < v := div_pos hs hR
  have hS : u ^ 2 + v ^ 2 = 1 := by
    dsimp [u, v]
    field_simp [hR.ne']
    nlinarith only [hEq]
  have h₁ : 1 ≤ u + v := by
    apply le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (add_nonneg hu hv.le)
    nlinarith only [hS, mul_nonneg hu hv.le]
  have h₂ : u + v ≤ (3 / 2 : ℝ) := by
    apply le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (by norm_num : 0 ≤ (3 / 2 : ℝ))
    nlinarith only [hS, sq_nonneg (u - v)]
  have h₃ : u < 1 := by
    apply lt_of_pow_lt_pow_left₀ 2 (by norm_num : 0 ≤ (1 : ℝ))
    nlinarith only [hS, sq_pos_of_pos hv]
  exact ⟨h₁, h₂, h₃⟩

private theorem qiResidual_coefficients_pos_field {a b : ℝ} (hab : a ≤ b) {p : Pair}
    (hp : 0 < p.2) :
    let D := fderiv ℝ (qiResidual a b) p
    0 < D (1, 0) ∧ 0 ≤ D (0, 1) ∧ (p.1 ≤ a → D (0, 1) = 0) ∧
      (1 / 2 : ℝ) ≤ D (1, 0) + D (0, 1) := by
  dsimp only
  rw [(hasFDerivAt_qiResidual_of_pos (a := a) (b := b) hp).fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    smul_eq_mul, mul_one, mul_zero, add_zero, zero_add]
  let t₁ := max 0 (p.1 - a)
  let t₂ := max 0 (p.1 - b)
  let r₁ := cutRadius (p.1 - a) p.2
  let r₂ := cutRadius (p.1 - b) p.2
  have ht : t₂ ≤ t₁ := max_le_max_left _ (sub_le_sub_left hab _)
  have hr : r₂ ≤ r₁ := Real.sqrt_le_sqrt
    (add_le_add (pow_le_pow_left₀ (le_max_left _ _) ht 2) le_rfl)
  have hr₂ : 0 < r₂ := Real.sqrt_pos.mpr (cutRadius_input_pos_of_right hp.ne')
  obtain ⟨_, ht₁₁, ht₁₂⟩ := normalized_pair_sum_bounds (le_max_left 0 (p.1 - a)) hp
  obtain ⟨ht₂₁, _, _⟩ := normalized_pair_sum_bounds (le_max_left 0 (p.1 - b)) hp
  change t₁ / r₁ + p.2 / r₁ ≤ (3 / 2 : ℝ) at ht₁₁
  change t₁ / r₁ < 1 at ht₁₂
  change 1 ≤ t₂ / r₂ + p.2 / r₂ at ht₂₁
  have hD : 0 ≤ p.2 / r₂ - p.2 / r₁ :=
    sub_nonneg.mpr (div_le_div_of_nonneg_left hp.le hr₂ hr)
  change 0 < 1 + t₂ / r₂ - t₁ / r₁ ∧ 0 ≤ p.2 / r₂ - p.2 / r₁ ∧
    (p.1 ≤ a → p.2 / r₂ - p.2 / r₁ = 0) ∧
      (1 / 2 : ℝ) ≤ (1 + t₂ / r₂ - t₁ / r₁) + (p.2 / r₂ - p.2 / r₁)
  have ht₂ : 0 ≤ t₂ / r₂ := div_nonneg (le_max_left _ _) hr₂.le
  refine ⟨by linarith only [ht₁₂, ht₂], hD, ?_, ?_⟩
  · intro ha
    dsimp [r₁, r₂]
    rw [cutRadius_nonpos_first (sub_nonpos.mpr (ha.trans hab)),
      cutRadius_nonpos_first (sub_nonpos.mpr ha), sub_self]
  · linarith only [ht₁₁, ht₂₁]

/-- The scalar signs for the principal-block argument on a strictly
nondegenerate finite interval. -/
def HasQiResidualRowSigns (a b : ℝ) (p : Pair) (J : Row) : Prop :=
  0 ≤ J (1, 0) ∧ 0 ≤ J (0, 1) ∧
  ((p.1 = a ∧ 0 < p.2) ∨ (p.1 = b ∧ p.2 < 0) → J (0, 1) = 0) ∧
  (a < p.1 ∧ p.1 < b ∧ p.2 = 0 → J (1, 0) = 0) ∧
  (J (1, 0) = 0 → a ≤ p.1 ∧ p.1 ≤ b ∧ p.2 = 0) ∧
  (0 < J (1, 0) ∨ 0 < J (0, 1))

private theorem qiResidual_coefficients {a b : ℝ} (hab : a < b) {p : Pair}
    (hD : DifferentiableAt ℝ (qiResidual a b) p) :
    let D := fderiv ℝ (qiResidual a b) p
    HasQiResidualRowSigns a b p D ∧ (1 / 2 : ℝ) ≤ D (1, 0) + D (0, 1) := by
  obtain ⟨r, s⟩ := p
  rcases lt_trichotomy s 0 with hs | hs | hs
  · let p' : Pair := -(r, s)
    have hp' : 0 < p'.2 := neg_pos.mpr hs
    have hD' := (contDiffAt_qiResidual_of_pos (a := -b) (b := -a) hp').differentiableAt
      one_ne_zero
    have he := (hasFDerivAt_qiResidual_reflect (a := a) (b := b) (p := (r, s))
      hD'.hasFDerivAt).fderiv
    dsimp only
    rw [he]
    obtain ⟨ha, hb, hz, hsum⟩ := qiResidual_coefficients_pos_field (neg_le_neg hab.le) hp'
    exact ⟨⟨ha.le, hb, fun h ↦
      h.elim (fun h ↦ (hs.not_gt h.2).elim) (fun h ↦ hz (neg_le_neg h.1.ge)),
      fun h ↦ (hs.ne h.2.2).elim, fun h ↦ (ha.ne' h).elim, Or.inl ha⟩, hsum⟩
  · subst s
    rcases lt_trichotomy r a with hr | hr | hr
    · dsimp only
      rw [(hasFDerivAt_qiResidual_zero_field_left hab.le hr).fderiv]
      exact ⟨⟨zero_le_one, le_rfl, fun _ ↦ rfl,
        fun h ↦ (hr.not_gt h.1).elim, fun h ↦ (one_ne_zero h).elim, Or.inl zero_lt_one⟩,
        by norm_num⟩
    · subst r
      exact (qiResidual_not_differentiableAt_lower hab hD).elim
    · rcases lt_trichotomy r b with h | h | h
      · dsimp only
        rw [(hasFDerivAt_qiResidual_zero_field_inside hr h).fderiv]
        exact ⟨⟨le_rfl, zero_le_one, fun h ↦ h.elim
          (fun h ↦ (lt_irrefl 0 h.2).elim) (fun h ↦ (lt_irrefl 0 h.2).elim),
          fun _ ↦ rfl, fun _ ↦ ⟨hr.le, h.le, rfl⟩, Or.inr zero_lt_one⟩, by norm_num⟩
      · subst r
        exact (qiResidual_not_differentiableAt_upper hab hD).elim
      · dsimp only
        rw [(hasFDerivAt_qiResidual_zero_field_right hab.le h).fderiv]
        exact ⟨⟨zero_le_one, le_rfl, fun _ ↦ rfl,
          fun h' ↦ (h.not_gt h'.2.1).elim, fun h' ↦ (one_ne_zero h').elim, Or.inl zero_lt_one⟩,
          by norm_num⟩
  · obtain ⟨ha, hb, hz, hsum⟩ := qiResidual_coefficients_pos_field hab.le (p := (r, s)) hs
    exact ⟨⟨ha.le, hb, fun h ↦
      h.elim (fun h ↦ hz h.1.le) (fun h ↦ (hs.not_gt h.2).elim),
      fun h ↦ (hs.ne' h.2.2).elim, fun h ↦ (ha.ne' h).elim, Or.inl ha⟩, hsum⟩

private theorem qiResidual_clarke_bounds {a b : ℝ} (hab : a < b) {p : Pair}
    {J : Row} (hJ : J ∈ clarkeJacobianWithin (qiResidual a b) univ p) :
    0 ≤ J (1, 0) ∧ 0 ≤ J (0, 1) ∧ (1 / 2 : ℝ) ≤ J (1, 0) + J (0, 1) := by
  let A := ContinuousLinearMap.apply ℝ ℝ ((1, 0) : Pair)
  let B := ContinuousLinearMap.apply ℝ ℝ ((0, 1) : Pair)
  let S : Set Row := {J | 0 ≤ A J} ∩ {J | 0 ≤ B J} ∩ {J | (1 / 2 : ℝ) ≤ (A + B) J}
  have hC : Convex ℝ S := (convex_halfSpace_ge A.toLinearMap.isLinear _).inter
    (convex_halfSpace_ge B.toLinearMap.isLinear _) |>.inter
      (convex_halfSpace_ge (A + B).toLinearMap.isLinear _)
  have hClosed : IsClosed S := ((isClosed_le continuous_const A.continuous).inter
    (isClosed_le continuous_const B.continuous)).inter
      (isClosed_le continuous_const (A + B).continuous)
  have hSub : limitingJacobianWithin (qiResidual a b) univ p ⊆ S := by
    rintro D ⟨x, hx, _, hD⟩
    apply hClosed.mem_of_tendsto hD
    exact Eventually.of_forall fun k ↦ by
      obtain ⟨h, hsum⟩ := qiResidual_coefficients hab (hx k).2
      exact ⟨⟨h.1, h.2.1⟩, hsum⟩
  obtain ⟨⟨ha, hb⟩, hab'⟩ := convexHull_min hSub hC hJ
  exact ⟨ha, hb, hab'⟩

/-- Every Qi Clarke row satisfies the scalar signs for the box
principal-block nonsingularity criterion. -/
theorem hasQiResidualRowSigns {a b : ℝ} (hab : a < b) {p : Pair} {J : Row}
    (hJ : J ∈ clarkeJacobianWithin (qiResidual a b) univ p) : HasQiResidualRowSigns a b p J := by
  obtain ⟨ha, hb, hab'⟩ := qiResidual_clarke_bounds hab hJ
  have hn : 0 < J (1, 0) ∨ 0 < J (0, 1) := by
    by_contra! hn
    linarith only [hab', hn.1, hn.2]
  by_cases hl : p = (a, 0)
  · subst p
    exact ⟨ha, hb, by simp, by simp, by simp [hab.le], hn⟩
  by_cases hu : p = (b, 0)
  · subst p
    exact ⟨ha, hb, by simp, by simp, by simp [hab.le], hn⟩
  have h := contDiffAt_qiResidual_of_ne_corner hab.le hl hu
  rw [h.clarkeJacobianWithin_eq_singleton (mem_univ p), mem_singleton_iff] at hJ
  subst J
  exact (qiResidual_coefficients hab (h.differentiableAt one_ne_zero)).1

/-- At each nonzero Qi residual the first coefficient in every Clarke row
is strictly positive. -/
theorem qiResidual_first_coeff_pos_of_ne_zero {a b : ℝ} (hab : a < b) {p : Pair} {J : Row}
    (hp : qiResidual a b p ≠ 0) (hJ : J ∈ clarkeJacobianWithin (qiResidual a b) univ p) :
    0 < J (1, 0) := by
  have h := hasQiResidualRowSigns hab hJ
  refine lt_of_le_of_ne h.1 fun hz ↦ hp ?_
  have hzero := h.2.2.2.2.1 hz.symm
  exact (qiResidual_eq_zero_iff hab.le).mpr
    ⟨⟨hzero.1, hzero.2.1⟩, fun z hz ↦ by simp [hzero.2.2]⟩

end BoxVI
