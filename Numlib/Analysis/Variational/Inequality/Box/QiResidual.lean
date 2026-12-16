/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Calculus.FDeriv.Semismooth.Norm
import Numlib.Analysis.Calculus.FDeriv.Semismooth.Products
import Numlib.Optimization.FischerBurmeister.Estimates
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# The scalar Qi residual for finite interval variational inequalities
-/

open Filter InnerProductSpace Numlib.Optimization Set Topology
open scoped NNReal

namespace BoxVI

local notation "Pair" => ℝ × ℝ
local notation "Plane" => WithLp 2 (ℝ × ℝ)

private noncomputable def radius (a b : ℝ) : ℝ := √(a ^ 2 + b ^ 2)

private theorem radius_eq_norm (a b : ℝ) : radius a b = ‖WithLp.toLp 2 (a, b)‖ := by
  rw [WithLp.prod_norm_eq_of_L2]
  change √(a ^ 2 + b ^ 2) = √(‖a‖ ^ 2 + ‖b‖ ^ 2)
  simp [Real.norm_eq_abs]

private theorem radius_zero_right (a : ℝ) : radius a 0 = |a| := by
  simp [radius, Real.sqrt_sq_eq_abs]

private theorem radius_zero_left (b : ℝ) : radius 0 b = |b| := by
  simp [radius, Real.sqrt_sq_eq_abs]

private theorem radius_le_radius_add_abs (a b s : ℝ) :
    radius a s ≤ radius b s + |a - b| := by
  rw [radius_eq_norm, radius_eq_norm, ← radius_zero_right, radius_eq_norm]
  have he : WithLp.toLp 2 (a, s) = (WithLp.toLp 2 (b, s) : Plane) + WithLp.toLp 2 (a - b, 0) := by
    change WithLp.toLp 2 (a, s) = WithLp.toLp 2 ((b, s) + (a - b, 0))
    congr 1
    ext <;> simp
  rw [he]
  exact norm_add_le _ _

private noncomputable def positiveSlice (a b : ℝ) (p : Pair) : ℝ :=
  p.1 - a + radius (max 0 (p.1 - b)) p.2 - radius (max 0 (p.1 - a)) p.2

/-- The Qi box residual, written using Euclidean radii and positive parts.
This definition also applies when the two finite endpoints coincide. -/
noncomputable def qiResidual (a b : ℝ) (p : Pair) : ℝ :=
  positiveSlice a b (p.1, max 0 p.2) -
    positiveSlice (-b) (-a) (-p.1, max 0 (-p.2)) - positiveSlice a b (p.1, 0)

private theorem max_sub_max_neg (t : ℝ) : max 0 t - max 0 (-t) = t := by
  rcases le_total 0 t with ht | ht
  · simp [max_eq_right ht, max_eq_left (neg_nonpos.mpr ht)]
  · simp [max_eq_left ht, max_eq_right (neg_nonneg.mpr ht)]

private theorem positiveSlice_zero_reflect (a b r : ℝ) :
    positiveSlice (-b) (-a) (-r, 0) = -positiveSlice a b (r, 0) := by
  simp only [positiveSlice, radius_zero_right, abs_of_nonneg (le_max_left (0 : ℝ) _)]
  rw [show -r - -a = -(r - a) by ring, show -r - -b = -(r - b) by ring]
  linarith only [max_sub_max_neg (r - a), max_sub_max_neg (r - b)]

private theorem qiResidual_of_nonneg {a b r s : ℝ} (hs : 0 ≤ s) :
    qiResidual a b (r, s) = positiveSlice a b (r, s) := by
  simp [qiResidual, max_eq_right hs, max_eq_left (neg_nonpos.mpr hs),
    positiveSlice_zero_reflect]

/-- On the nonnegative field slice, the Qi residual is the difference of two truncated radii
plus the displacement from the lower bound. -/
theorem qiResidual_eq_of_nonneg {a b r s : ℝ} (hs : 0 ≤ s) :
    qiResidual a b (r, s) =
      r - a + √((max 0 (r - b)) ^ 2 + s ^ 2) - √((max 0 (r - a)) ^ 2 + s ^ 2) :=
  qiResidual_of_nonneg hs

private theorem qiResidual_of_nonpos {a b r s : ℝ} (hs : s ≤ 0) :
    qiResidual a b (r, s) = -positiveSlice (-b) (-a) (-r, -s) := by
  simp [qiResidual, max_eq_left hs, max_eq_right (neg_nonneg.mpr hs)]

/-- Reflection interchanges the two endpoints and reverses the residual sign. -/
theorem qiResidual_reflect (a b r s : ℝ) :
    qiResidual a b (r, s) = -qiResidual (-b) (-a) (-r, -s) := by
  rcases le_total 0 s with hs | hs
  · rw [qiResidual_of_nonneg hs, qiResidual_of_nonpos (neg_nonpos.mpr hs)]
    simp
  · rw [qiResidual_of_nonpos hs, qiResidual_of_nonneg (neg_nonneg.mpr hs)]

private theorem positiveSlice_of_le_lower {a b r s : ℝ} (ha : r ≤ a) (hab : a ≤ b) :
    positiveSlice a b (r, s) = r - a := by
  simp [positiveSlice, max_eq_left (sub_nonpos.mpr ha),
    max_eq_left (sub_nonpos.mpr (ha.trans hab))]

private theorem positiveSlice_of_between {a b r s : ℝ} (ha : a ≤ r) (hb : r ≤ b) (hs : 0 ≤ s) :
    positiveSlice a b (r, s) = r - a + s - radius (r - a) s := by
  simp [positiveSlice, max_eq_right (sub_nonneg.mpr ha), max_eq_left (sub_nonpos.mpr hb),
    radius_zero_left, abs_of_nonneg hs]

private theorem positiveSlice_of_upper_le {a b r s : ℝ} (hb : b ≤ r) (hab : a ≤ b) :
    positiveSlice a b (r, s) = r - a - radius (r - a) s + radius (r - b) s := by
  simp [positiveSlice, max_eq_right (sub_nonneg.mpr hb),
    max_eq_right (sub_nonneg.mpr (hab.trans hb))]
  ring

/-- The positive-part formula agrees with the six branches of (9.4.7). -/
theorem qiResidual_eq_piecewise {a b : ℝ} (hab : a ≤ b) (r s : ℝ) :
    qiResidual a b (r, s) =
      if 0 ≤ s then
        if r ≤ a then r - a
        else if r ≤ b then r - a + s - √((r - a) ^ 2 + s ^ 2)
        else r - a - √((r - a) ^ 2 + s ^ 2) + √((r - b) ^ 2 + s ^ 2)
      else
        if b ≤ r then r - b
        else if a ≤ r then r - b + s + √((r - b) ^ 2 + s ^ 2)
        else r - b - √((r - a) ^ 2 + s ^ 2) + √((r - b) ^ 2 + s ^ 2) := by
  by_cases hs : 0 ≤ s
  · rw [ite_eq_left hs, qiResidual_of_nonneg hs]
    by_cases ha : r ≤ a
    · rw [ite_eq_left ha, positiveSlice_of_le_lower ha hab]
    rw [ite_eq_right ha]
    by_cases hb : r ≤ b
    · rw [ite_eq_left hb, positiveSlice_of_between (le_of_not_ge ha) hb hs, radius]
    · rw [ite_eq_right hb, positiveSlice_of_upper_le (le_of_not_ge hb) hab, radius, radius]
  · rw [ite_eq_right hs, qiResidual_of_nonpos (le_of_not_ge hs)]
    by_cases hb : b ≤ r
    · rw [ite_eq_left hb, positiveSlice_of_le_lower (neg_le_neg hb) (neg_le_neg hab)]
      ring
    rw [ite_eq_right hb]
    by_cases ha : a ≤ r
    · rw [ite_eq_left ha,
        positiveSlice_of_between (neg_le_neg (le_of_not_ge hb)) (neg_le_neg ha)
          (neg_nonneg.mpr (le_of_not_ge hs)), radius]
      rw [show -r - -b = -(r - b) by ring, neg_sq, neg_sq]
      ring
    · rw [ite_eq_right ha, positiveSlice_of_upper_le (neg_le_neg (le_of_not_ge ha))
        (neg_le_neg hab), radius, radius]
      rw [show -r - -b = -(r - b) by ring, show -r - -a = -(r - a) by ring]
      simp only [neg_sq]
      ring

private theorem positiveSlice_ge_sub_upper {a b r s : ℝ} (hab : a ≤ b) (hb : b ≤ r) :
    r - b ≤ positiveSlice a b (r, s) := by
  rw [positiveSlice_of_upper_le hb hab]
  have h := radius_le_radius_add_abs (r - a) (r - b) s
  rw [show r - a - (r - b) = b - a by ring, abs_of_nonneg (sub_nonneg.mpr hab)] at h
  linarith only [h]

private theorem eq_zero_of_nonneg_field {a b r s : ℝ} (hab : a ≤ b) (hs : 0 ≤ s) :
    qiResidual a b (r, s) = 0 ↔ (a ≤ r ∧ r ≤ b) ∧ (r = a ∨ s = 0) := by
  rw [qiResidual_of_nonneg hs]
  by_cases ha : r ≤ a
  · rw [positiveSlice_of_le_lower ha hab, sub_eq_zero]
    exact ⟨fun h ↦ ⟨⟨h.ge, h.le.trans hab⟩, Or.inl h⟩, fun h ↦ le_antisymm ha h.1.1⟩
  · have hlt : a < r := lt_of_not_ge ha
    by_cases hb : r ≤ b
    · rw [positiveSlice_of_between hlt.le hb hs]
      have he : r - a + s - radius (r - a) s = -fischerBurmeister (r - a) s := by
        unfold radius fischerBurmeister
        ring
      rw [he, neg_eq_zero, fischerBurmeister_eq_zero_iff]
      simp [(sub_pos.mpr hlt).ne', hlt.le, hb, hs, hlt.ne']
    · have hlt' := lt_of_not_ge hb
      exact iff_of_false (ne_of_gt ((sub_pos.mpr hlt').trans_le
        (positiveSlice_ge_sub_upper hab hlt'.le))) (fun h ↦ hb h.1.2)

private theorem interval_test_of_nonneg_field {a b r s : ℝ} (hs : 0 ≤ s) :
    ((a ≤ r ∧ r ≤ b) ∧ (r = a ∨ s = 0)) ↔
      r ∈ Icc a b ∧ ∀ z ∈ Icc a b, 0 ≤ s * (z - r) := by
  constructor
  · rintro ⟨hr, h | h⟩
    · exact ⟨hr, fun z hz ↦ mul_nonneg hs (sub_nonneg.mpr (h.symm ▸ hz.1))⟩
    · exact ⟨hr, fun _ _ ↦ by simp [h]⟩
  · rintro ⟨hr, h⟩
    refine ⟨hr, ?_⟩
    by_contra! hn
    have hlt := lt_of_le_of_ne hr.1 hn.1.symm
    have hpos := lt_of_le_of_ne hs hn.2.symm
    exact (mul_neg_of_pos_of_neg hpos (sub_neg.mpr hlt)).not_ge
      (h a ⟨le_rfl, hr.1.trans hr.2⟩)

/-- A Qi scalar residual vanishes exactly at a solution of the finite
interval variational inequality, including a collapsed interval. -/
theorem qiResidual_eq_zero_iff {a b r s : ℝ} (hab : a ≤ b) :
    qiResidual a b (r, s) = 0 ↔ r ∈ Icc a b ∧ ∀ z ∈ Icc a b, 0 ≤ s * (z - r) := by
  rcases le_total 0 s with hs | hs
  · exact (eq_zero_of_nonneg_field hab hs).trans (interval_test_of_nonneg_field hs)
  · have ht := neg_nonneg.mpr hs
    rw [qiResidual_reflect, neg_eq_zero, eq_zero_of_nonneg_field (neg_le_neg hab) ht,
      interval_test_of_nonneg_field ht]
    constructor
    · rintro ⟨hr, h⟩
      exact ⟨⟨neg_le_neg_iff.mp hr.2, neg_le_neg_iff.mp hr.1⟩, fun z hz ↦ by
        have hz' := h (-z) ⟨neg_le_neg hz.2, neg_le_neg hz.1⟩
        nlinarith only [hz']⟩
    · rintro ⟨hr, h⟩
      exact ⟨⟨neg_le_neg hr.2, neg_le_neg hr.1⟩, fun z hz ↦ by
        have hz' := h (-z) ⟨by simpa using neg_le_neg hz.2, by simpa using neg_le_neg hz.1⟩
        nlinarith only [hz']⟩

private theorem qiResidual_ge_sub_upper {a b r s : ℝ} (hab : a ≤ b) (hb : b ≤ r) :
    r - b ≤ qiResidual a b (r, s) := by
  rcases le_total 0 s with hs | hs
  · rw [qiResidual_of_nonneg hs]
    exact positiveSlice_ge_sub_upper hab hb
  · rw [qiResidual_of_nonpos hs,
      positiveSlice_of_le_lower (neg_le_neg hb) (neg_le_neg hab)]
    linarith

/-- Outside the interval the residual norm dominates the distance to
the nearest endpoint. The resulting bound does not depend on the field. -/
theorem abs_le_max_abs_add_abs_qiResidual {a b r s : ℝ} (hab : a ≤ b) :
    |r| ≤ max |a| |b| + |qiResidual a b (r, s)| := by
  apply abs_le.mpr
  constructor
  · by_cases hr : a ≤ r
    · linarith [neg_le_abs a, le_max_left |a| |b|, abs_nonneg (qiResidual a b (r, s))]
    · have h := qiResidual_ge_sub_upper (s := -s) (neg_le_neg hab)
        (neg_le_neg (le_of_not_ge hr))
      rw [← neg_neg (qiResidual (-b) (-a) (-r, -s)), ← qiResidual_reflect] at h
      linarith [neg_le_abs a, le_max_left |a| |b|, neg_le_abs (qiResidual a b (r, s))]
  · by_cases hr : r ≤ b
    · linarith [le_abs_self b, le_max_right |a| |b|, abs_nonneg (qiResidual a b (r, s))]
    · have h := qiResidual_ge_sub_upper (s := s) hab (le_of_not_ge hr)
      linarith [le_abs_self b, le_max_right |a| |b|, le_abs_self (qiResidual a b (r, s))]

private theorem qiResidual_signs_of_nonneg {a b r s : ℝ} (hab : a ≤ b) (hs : 0 ≤ s) :
    (0 < qiResidual a b (r, s) ↔ (a < r ∧ r ≤ b ∧ 0 < s) ∨ b < r) ∧
    (qiResidual a b (r, s) < 0 ↔ r < a) := by
  rw [qiResidual_of_nonneg hs]
  by_cases ha : r ≤ a
  · rw [positiveSlice_of_le_lower ha hab]
    have hb : ¬ b < r := not_lt.mpr (ha.trans hab)
    simp [not_lt.mpr ha, hb, sub_neg, sub_pos]
  · have hlt : a < r := lt_of_not_ge ha
    by_cases hb : r ≤ b
    · rw [positiveSlice_of_between hlt.le hb hs]
      have he : r - a + s - radius (r - a) s = -fischerBurmeister (r - a) s := by
        unfold radius fischerBurmeister
        ring
      have hneg : fischerBurmeister (r - a) s ≤ 0 := by
        by_cases hs' : 0 < s
        · exact (fischerBurmeister_neg_iff.mpr ⟨sub_pos.mpr hlt, hs'⟩).le
        · rw [(fischerBurmeister_eq_zero_iff).mpr ⟨sub_nonneg.mpr hlt.le,
            hs, by simp [le_antisymm (not_lt.mp hs') hs]⟩]
      rw [he, neg_pos, fischerBurmeister_neg_iff]
      simp [hlt, hb, not_lt.mpr hb, not_lt.mpr hlt.le, hneg, sub_pos]
    · have hlt' := lt_of_not_ge hb
      have hpos := (sub_pos.mpr hlt').trans_le (positiveSlice_ge_sub_upper hab hlt'.le (s := s))
      simp [hlt', hpos, not_lt.mpr hpos.le, not_lt.mpr hlt.le]

/-- The strictly positive Qi residual identifies the positive index set of
box regularity. -/
theorem qiResidual_pos_iff {a b r s : ℝ} (hab : a ≤ b) :
    0 < qiResidual a b (r, s) ↔ (a < r ∧ r ≤ b ∧ 0 < s) ∨ b < r := by
  rcases le_total 0 s with hs | hs
  · exact (qiResidual_signs_of_nonneg hab hs).1
  · rw [qiResidual_reflect, neg_pos,
      (qiResidual_signs_of_nonneg (neg_le_neg hab) (neg_nonneg.mpr hs)).2]
    simp [neg_lt_neg_iff, not_lt.mpr hs]

/-- The strictly negative Qi residual identifies the negative index set of
box regularity. -/
theorem qiResidual_neg_iff {a b r s : ℝ} (hab : a ≤ b) :
    qiResidual a b (r, s) < 0 ↔ (a ≤ r ∧ r < b ∧ s < 0) ∨ r < a := by
  rw [qiResidual_reflect, neg_lt_zero, qiResidual_pos_iff (neg_le_neg hab)]
  simp only [neg_lt_neg_iff, neg_le_neg_iff, neg_pos, and_left_comm]

private theorem stronglySemismoothAt_affine {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) (b : F) (a : E) :
    IsStronglySemismoothAt (fun x ↦ L x + b) a := by
  have h : ∀ x : E, fderiv ℝ (fun x ↦ L x + b) x = L :=
    fun x ↦ (L.hasFDerivAt.add_const b).fderiv
  apply (L.contDiff.add contDiff_const).contDiffAt.isStronglySemismoothAt_of_lipschitzOnWith_fderiv
    (U := univ) univ_mem (K := 0)
  rw [funext h]
  exact (LipschitzWith.const L).lipschitzOnWith

private theorem stronglySemismoothAt_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {a : E} (hf : IsStronglySemismoothAt f a) (hg : IsStronglySemismoothAt g a) :
    IsStronglySemismoothAt (fun x ↦ f x + g x) a := by
  let L : Pair →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ
  exact IsStronglySemismoothAt.comp (f := fun x ↦ (f x, g x)) (g := L)
    (L.isStronglySemismoothAt (f a, g a)) (hf.prodMk hg)

private theorem stronglySemismoothAt_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {a : E} (hf : IsStronglySemismoothAt f a) (hg : IsStronglySemismoothAt g a) :
    IsStronglySemismoothAt (fun x ↦ f x - g x) a := by
  let L : Pair →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ
  exact IsStronglySemismoothAt.comp (f := fun x ↦ (f x, g x)) (g := L)
    (L.isStronglySemismoothAt (f a, g a)) (hf.prodMk hg)

private theorem stronglySemismoothAt_posPart (a : ℝ) :
    IsStronglySemismoothAt (fun x : ℝ ↦ max 0 x) a := by
  let L : Pair →L[ℝ] ℝ :=
    (1 / 2 : ℝ) • (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ)
  have he : (fun x : ℝ ↦ max 0 x) = L ∘ (fun x ↦ (x, ‖x‖)) := by
    funext x
    change max 0 x = (1 / 2 : ℝ) * (x + |x|)
    rcases le_total 0 x with hx | hx
    · rw [max_eq_right hx, abs_of_nonneg hx]
      ring
    · rw [max_eq_left hx, abs_of_nonpos hx]
      ring
  rw [he]
  exact IsStronglySemismoothAt.comp (f := fun x : ℝ ↦ (x, ‖x‖)) (g := L)
    (L.isStronglySemismoothAt (a, ‖a‖))
    (((ContinuousLinearMap.id ℝ ℝ).isStronglySemismoothAt a).prodMk (isStronglySemismoothAt_norm a))

private theorem stronglySemismoothAt_radius (p : Pair) :
    IsStronglySemismoothAt (fun x : Pair ↦ radius x.1 x.2) p := by
  let L := (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm.toContinuousLinearMap
  have h := (isStronglySemismoothAt_norm (L p)).comp (L.isStronglySemismoothAt p)
  rw [show (fun x : Pair ↦ radius x.1 x.2) = fun x ↦ ‖L x‖ from
    funext fun x ↦ radius_eq_norm x.1 x.2]
  exact h

private theorem stronglySemismoothAt_positiveSlice (a b : ℝ) (p : Pair) :
    IsStronglySemismoothAt (positiveSlice a b) p := by
  let P := ContinuousLinearMap.fst ℝ ℝ ℝ
  let Q := ContinuousLinearMap.snd ℝ ℝ ℝ
  have ha (c : ℝ) : IsStronglySemismoothAt (fun x : Pair ↦ x.1 - c) p := by
    have h := stronglySemismoothAt_affine P (-c) p
    simpa only [P, ContinuousLinearMap.coe_fst', ← sub_eq_add_neg] using h
  have hr (c : ℝ) : IsStronglySemismoothAt (fun x : Pair ↦ radius (max 0 (x.1 - c)) x.2) p := by
    have hp : IsStronglySemismoothAt (fun x : Pair ↦ max 0 (x.1 - c)) p :=
      IsStronglySemismoothAt.comp (g := fun x : ℝ ↦ max 0 x) (f := fun x : Pair ↦ x.1 - c)
        (a := p) (stronglySemismoothAt_posPart (p.1 - c)) (ha c)
    have hq : IsStronglySemismoothAt (fun x : Pair ↦ (max 0 (x.1 - c), x.2)) p :=
      hp.prodMk (g := fun x : Pair ↦ x.2) (Q.isStronglySemismoothAt p)
    exact IsStronglySemismoothAt.comp (g := fun x : Pair ↦ radius x.1 x.2)
      (f := fun x : Pair ↦ (max 0 (x.1 - c), x.2)) (a := p)
      (stronglySemismoothAt_radius (max 0 (p.1 - c), p.2)) hq
  exact stronglySemismoothAt_sub (f := fun x : Pair ↦ x.1 - a + radius (max 0 (x.1 - b)) x.2)
    (g := fun x : Pair ↦ radius (max 0 (x.1 - a)) x.2)
    (stronglySemismoothAt_add (f := fun x : Pair ↦ x.1 - a)
      (g := fun x : Pair ↦ radius (max 0 (x.1 - b)) x.2) (ha a) (hr b)) (hr a)

/-- The Qi residual is strongly semismooth on the plane. -/
theorem isStronglySemismoothAt_qiResidual (a b : ℝ) (p : Pair) :
    IsStronglySemismoothAt (qiResidual a b) p := by
  let P := ContinuousLinearMap.fst ℝ ℝ ℝ
  let Q := ContinuousLinearMap.snd ℝ ℝ ℝ
  have hp : IsStronglySemismoothAt (fun x : Pair ↦ (x.1, max 0 x.2)) p :=
    (P.isStronglySemismoothAt p).prodMk
      (IsStronglySemismoothAt.comp (f := Q) (stronglySemismoothAt_posPart p.2)
        (Q.isStronglySemismoothAt p))
  have hn : IsStronglySemismoothAt (fun x : Pair ↦ (-x.1, max 0 (-x.2))) p :=
    ((-P).isStronglySemismoothAt p).prodMk
      (IsStronglySemismoothAt.comp (f := -Q) (stronglySemismoothAt_posPart (-p.2))
        ((-Q).isStronglySemismoothAt p))
  have h0 := (P.isStronglySemismoothAt p).prodMk
    (stronglySemismoothAt_affine (0 : Pair →L[ℝ] ℝ) 0 p)
  have h0' : IsStronglySemismoothAt (fun x : Pair ↦ (x.1, (0 : ℝ))) p := by
    convert h0 using 1
    funext x
    simp [P]
  have h1 : IsStronglySemismoothAt (fun x : Pair ↦ positiveSlice a b (x.1, max 0 x.2)) p :=
    IsStronglySemismoothAt.comp (g := positiveSlice a b) (f := fun x : Pair ↦ (x.1, max 0 x.2))
      (a := p) (stronglySemismoothAt_positiveSlice a b (p.1, max 0 p.2)) hp
  have h2 : IsStronglySemismoothAt
      (fun x : Pair ↦ positiveSlice (-b) (-a) (-x.1, max 0 (-x.2))) p :=
    IsStronglySemismoothAt.comp (g := positiveSlice (-b) (-a))
      (f := fun x : Pair ↦ (-x.1, max 0 (-x.2))) (a := p)
      (stronglySemismoothAt_positiveSlice (-b) (-a) (-p.1, max 0 (-p.2))) hn
  have h3 : IsStronglySemismoothAt (fun x : Pair ↦ positiveSlice a b (x.1, 0)) p :=
    IsStronglySemismoothAt.comp (g := positiveSlice a b) (f := fun x : Pair ↦ (x.1, (0 : ℝ)))
      (a := p) (stronglySemismoothAt_positiveSlice a b (p.1, 0)) h0'
  exact stronglySemismoothAt_sub (stronglySemismoothAt_sub h1 h2) h3

end BoxVI
