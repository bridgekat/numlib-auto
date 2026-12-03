/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Complementarity.KKT.PerturbedInversion

/-!
# Necessity of nonsingular mixed Fischer–Burmeister models
-/

open Filter Metric Numlib.Optimization Set Topology

namespace Complementarity.KKT

variable {κ ι : Type*} [Fintype κ] [Fintype ι]

local notation "X" => EuclideanSpace ℝ (κ ⊕ ι)
local notation "U" => EuclideanSpace ℝ κ
local notation "V" => EuclideanSpace ℝ ι

private noncomputable def maskActive (H : X → V) (a : X) : X →L[ℝ] X :=
  assembleResidualRows (Sum.elim (fun i => EuclideanSpace.proj (Sum.inl i))
    (fun i => if H a i = 0 then EuclideanSpace.proj (Sum.inr i) else 0))

private noncomputable def plusDirection (v : X) : X :=
  WithLp.toLp 2 (Sum.elim (fun i => v (Sum.inl i)) (fun i => max (v (Sum.inr i)) 0))

private noncomputable def minusDirection (v : X) : X :=
  WithLp.toLp 2 (Sum.elim (fun _ => 0) (fun i => max (-v (Sum.inr i)) 0))

private theorem sub_max_neg_max (t : ℝ) : max t 0 - max (-t) 0 = t := by
  rcases le_total 0 t with h | h
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
  · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]

omit [Fintype κ] [Fintype ι] in
private theorem plusDirection_sub_minusDirection (v : X) :
    plusDirection v - minusDirection v = v := by
  ext i
  rcases i with i | i
  · exact sub_zero _
  · exact sub_max_neg_max _

private noncomputable def targetSlack (H : X → V) (a : X) (d : V) : X :=
  WithLp.toLp 2 (Sum.elim (fun _ => 0) (fun i =>
    if H a i = 0 ∧ a (Sum.inr i) = 0 then max (d i) 0 else 0))

/-- The stacked field is continuously differentiable when both smooth fields are. -/
theorem contDiff_mixedComplementarityField {G : X → U} {H : X → V}
    (hG : ContDiff ℝ 1 G) (hH : ContDiff ℝ 1 H) :
    ContDiff ℝ 1 (mixedComplementarityField G H) := by
  apply (contDiff_piLp 2).mpr
  intro i
  cases i with
  | inl i => exact (EuclideanSpace.proj i).contDiff.comp hG
  | inr i => exact (EuclideanSpace.proj i).contDiff.comp hH

private theorem fderiv_mixedComplementarityField {G : X → U} {H : X → V}
    (hG : ContDiff ℝ 1 G) (hH : ContDiff ℝ 1 H) (a v : X) (j : κ ⊕ ι) :
    fderiv ℝ (mixedComplementarityField G H) a v j =
      Sum.elim (fun i => fderiv ℝ G a v i) (fun i => fderiv ℝ H a v i) j := by
  have hf := (EuclideanSpace.proj j).hasFDerivAt.comp a
    ((contDiff_mixedComplementarityField hG hH).differentiable one_ne_zero a).hasFDerivAt
  change (EuclideanSpace.proj j ∘L fderiv ℝ (mixedComplementarityField G H) a) v = _
  rw [← hf.fderiv]
  cases j with
  | inl i =>
    exact congrArg (fun A : X →L[ℝ] ℝ => A v)
      ((EuclideanSpace.proj i).hasFDerivAt.comp a
        (hG.differentiable one_ne_zero a).hasFDerivAt).fderiv
  | inr i =>
    exact congrArg (fun A : X →L[ℝ] ℝ => A v)
      ((EuclideanSpace.proj i).hasFDerivAt.comp a
        (hH.differentiable one_ne_zero a).hasFDerivAt).fderiv

private theorem endpoint_derivative_difference {G : X → U} {H : X → V}
    (hG : ContDiff ℝ 1 G) (hH : ContDiff ℝ 1 H) (a v : X)
    (hfree : ∀ i, fderiv ℝ G a v i = 0)
    (hactive : ∀ i, H a i = 0 → a (Sum.inr i) ≠ 0 → fderiv ℝ H a v i = 0) :
    targetSlack H a (fderiv ℝ H a v) - targetSlack H a (-fderiv ℝ H a v) =
      maskActive H a (fderiv ℝ (mixedComplementarityField G H) a v) := by
  ext j
  rw [maskActive, assembleResidualRows_apply]
  cases j with
  | inl i =>
    change 0 - 0 = fderiv ℝ (mixedComplementarityField G H) a v (Sum.inl i)
    rw [fderiv_mixedComplementarityField hG hH, Sum.elim_inl, hfree, sub_zero]
  | inr i =>
    change (if H a i = 0 ∧ a (Sum.inr i) = 0 then max (fderiv ℝ H a v i) 0 else 0) -
      (if H a i = 0 ∧ a (Sum.inr i) = 0 then max (-fderiv ℝ H a v i) 0 else 0) =
      (if H a i = 0 then EuclideanSpace.proj (Sum.inr i) else 0)
        (fderiv ℝ (mixedComplementarityField G H) a v)
    by_cases hi : H a i = 0
    · simp only [hi, true_and, ite_true, EuclideanSpace.coe_proj,
        fderiv_mixedComplementarityField hG hH, Sum.elim_inr]
      by_cases hj : a (Sum.inr i) = 0
      · simpa only [hj, ite_true] using sub_max_neg_max (fderiv ℝ H a v i)
      · simp only [hj, ite_false, sub_zero, hactive i hi hj]
    · simp [hi]

private theorem weight_kernel_condition {p w : ℝ × ℝ} {u v : ℝ}
    (hw : IsFischerBurmeisterWeights p w) (h : w.1 * u + w.2 * v = 0) : u * v ≤ 0 := by
  have ha := hw.bounds.1
  have hb := hw.bounds.2.1
  have hne : w ≠ 0 := by
    intro he
    have hh := hw.1
    rw [he] at hh
    norm_num at hh
  by_contra! hp
  rcases mul_pos_iff.mp hp with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · have h₁ : w.1 = 0 := by
      by_contra hn
      have hneg := mul_neg_of_neg_of_pos (lt_of_le_of_ne ha hn) hu
      linarith only [hneg, h, mul_nonpos_of_nonpos_of_nonneg hb hv.le]
    have h₂ : w.2 = 0 := by rwa [h₁, zero_mul, zero_add, mul_eq_zero, or_iff_left hv.ne'] at h
    exact hne (Prod.ext h₁ h₂)
  · have h₁ : w.1 = 0 := by
      by_contra hn
      have hpos := mul_pos_of_neg_of_neg (lt_of_le_of_ne ha hn) hu
      linarith only [hpos, h, mul_nonneg_of_nonpos_of_nonpos hb hv.le]
    have h₂ : w.2 = 0 := by rwa [h₁, zero_mul, zero_add, mul_eq_zero, or_iff_left hv.ne] at h
    exact hne (Prod.ext h₁ h₂)

private theorem max_mul_max_eq_zero {a b : ℝ} (hab : a * b ≤ 0) : max a 0 * max b 0 = 0 := by
  by_cases ha : 0 < a
  · have hb : b ≤ 0 := nonpos_of_mul_nonpos_right hab ha
    rw [max_eq_right hb, mul_zero]
  · rw [max_eq_right (le_of_not_gt ha), zero_mul]

omit [Fintype κ] [Fintype ι] in
private theorem plusDirection_apply (v : X) (i : ι) :
    plusDirection v (Sum.inr i) = max (v (Sum.inr i)) 0 := rfl

omit [Fintype κ] [Fintype ι] in
private theorem minusDirection_apply (v : X) (i : ι) :
    minusDirection v (Sum.inr i) = max (-v (Sum.inr i)) 0 := rfl

private theorem norm_sub_shift_deriv_zero {k : ℝ} {v : X} (hk : 0 < k)
    {q : ℝ → X} (hzero : q 0 = 0) (hD : HasDerivAt q 0 0)
    (hle : ∀ᶠ t in 𝓝[>] (0 : ℝ), t * ‖v‖ ≤ k * ‖q t‖) : v = 0 := by
  by_contra hv
  have hv' : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hsm : q =o[𝓝 (0 : ℝ)] fun t => t := by
    simpa only [hzero, sub_zero, smul_zero] using hD.isLittleO
  have hsm' := hsm.def (show 0 < ‖v‖ / (2 * k) by positivity)
  have hh := hle.and ((hsm'.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin)
  obtain ⟨t, ht, ht', htp⟩ := hh.exists
  have htpos : 0 < t := htp
  rw [Real.norm_eq_abs, abs_of_pos htpos] at ht'
  have hbound := ht.trans (mul_le_mul_of_nonneg_left ht' hk.le)
  have hid : k * (‖v‖ / (2 * k) * t) = t * ‖v‖ / 2 := by field_simp
  rw [hid] at hbound
  linarith only [hbound, mul_pos htpos hv']

/-- Strong regularity of the product-orthant VI at a solution makes every
mixed Fischer–Burmeister row model nonsingular. -/
theorem fischerBurmeisterModels_isUnit_of_isVIStronglyRegularSolution
    {G : X → U} {H : X → V} (hG : ContDiff ℝ 1 G) (hH : ContDiff ℝ 1 H) {a : X}
    (ha : IsVIStronglyRegularSolution mixedComplementarityOrthant
      (mixedComplementarityField G H) a) {A : X →L[ℝ] X}
    (hA : A ∈ fischerBurmeisterModels G H a) : IsUnit A := by
  have hz := (mixedFischerBurmeisterResidual_eq_zero_iff_isSolution G H a).mpr ha.1
  obtain ⟨_, K, hK, R, hR, ε, hε, _, hp⟩ := ha
  obtain ⟨w, hw, hFree, hSlack⟩ := hA
  have hGzero (i : κ) : G a i = 0 := congrArg (fun z : X => z (Sum.inl i)) hz
  have hComp (i : ι) : 0 ≤ a (Sum.inr i) ∧ 0 ≤ H a i ∧ a (Sum.inr i) * H a i = 0 :=
    fischerBurmeister_eq_zero_iff.mp (congrArg (fun z : X => z (Sum.inr i)) hz)
  apply ContinuousLinearMap.isUnit_iff_isUnit_toLinearMap.mpr
  apply (LinearMap.isUnit_iff_ker_eq_bot _).mpr
  rw [LinearMap.ker_eq_bot']
  intro v hv
  change A v = 0 at hv
  have hfree (i : κ) : fderiv ℝ G a v i = 0 :=
    (hFree i v).symm.trans (congrArg (fun z : X => z (Sum.inl i)) hv)
  have hrow (i : ι) : (w i).1 * v (Sum.inr i) + (w i).2 * fderiv ℝ H a v i = 0 :=
    (hSlack i v).symm.trans (congrArg (fun z : X => z (Sum.inr i)) hv)
  have hsign (i : ι) : v (Sum.inr i) * fderiv ℝ H a v i ≤ 0 :=
    weight_kernel_condition (hw i) (hrow i)
  have hactive (i : ι) (hi : H a i = 0) (hl : a (Sum.inr i) ≠ 0) :
      fderiv ℝ H a v i = 0 := by
    have hp : (a (Sum.inr i), H a i) ≠ 0 := fun h => hl (congrArg Prod.fst h)
    have hpos : 0 < a (Sum.inr i) := lt_of_le_of_ne (hComp i).1 hl.symm
    have he : w i = (0, -1) := by
      simpa [fischerBurmeisterWeights, fischerBurmeisterRadius, hi, Real.sqrt_sq_eq_abs,
        abs_of_pos hpos, div_self hl] using (hw i).2 hp
    have hr := hrow i
    rw [he] at hr
    linarith only [hr]
  have hinactive (i : ι) (hi : H a i ≠ 0) : a (Sum.inr i) = 0 ∧ v (Sum.inr i) = 0 := by
    have hm : a (Sum.inr i) = 0 := (mul_eq_zero.mp (hComp i).2.2).resolve_right hi
    have hp : (a (Sum.inr i), H a i) ≠ 0 := fun h => hi (congrArg Prod.snd h)
    have hpos : 0 < H a i := lt_of_le_of_ne (hComp i).2.1 (Ne.symm hi)
    have he : w i = (-1, 0) := by
      simpa [fischerBurmeisterWeights, fischerBurmeisterRadius, hm, Real.sqrt_sq_eq_abs,
        abs_of_pos hpos, div_self hi] using (hw i).2 hp
    have h := hrow i
    rw [he] at h
    exact ⟨hm, by linarith only [h]⟩
  let M := mixedComplementarityField G H
  let D := fderiv ℝ M a
  let B := maskActive H a
  let v₁ := plusDirection v
  let v₂ := minusDirection v
  let d := fderiv ℝ H a v
  let c₁ := targetSlack H a d
  let c₂ := targetSlack H a (-d)
  let z (u : X) (t : ℝ) := a + t • u
  let q (u c : X) (t : ℝ) := t • c - B (M (z u t))
  have hu : v₁ - v₂ = v := plusDirection_sub_minusDirection v
  have hc : c₁ - c₂ = B (D v) := endpoint_derivative_difference hG hH a v hfree hactive
  have hB₀ : B (M a) = 0 := by
    ext j
    change assembleResidualRows _ _ _ = _
    rw [assembleResidualRows_apply]
    cases j with
    | inl i => exact hGzero i
    | inr i =>
      change (if H a i = 0 then EuclideanSpace.proj (Sum.inr i) else 0) (M a) = 0
      by_cases hi : H a i = 0
      · rw [ite_eq_left hi]
        exact hi
      · simp only [hi, ite_false, zero_apply]
  have hzD (u : X) : HasDerivAt (z u) u 0 := by
    simpa only [z, add_comm, id_eq, one_smul] using
      ((hasDerivAt_id (0 : ℝ)).smul_const u).add_const a
  have hz₀ (u : X) : z u 0 = a := by simp [z]
  have hq₀ (u c : X) : q u c 0 = 0 := by simp [q, hz₀, hB₀]
  have hqD (u c : X) : HasDerivAt (q u c) (c - B (D u)) 0 := by
    have hDiff := ((contDiff_mixedComplementarityField hG hH).differentiable one_ne_zero a)
    have hm := hDiff.hasFDerivAt.comp_hasDerivAt_of_eq 0 (hzD u) (hz₀ u).symm
    have hb := B.hasFDerivAt.comp_hasDerivAt 0 hm
    have hlin : HasDerivAt (fun t : ℝ => t • c) c 0 := by
      simpa only [id_eq, one_smul] using (hasDerivAt_id (0 : ℝ)).smul_const c
    have hfun : q u c = (fun t : ℝ => t • c) - (B ∘ M ∘ z u) := by
      funext t
      rw [Pi.sub_apply]
      rfl
    rw [hfun]
    exact hlin.sub hb
  have hdiffD : HasDerivAt (fun t => q v₁ c₁ t - q v₂ c₂ t) 0 0 := by
    convert (hqD v₁ c₁).sub (hqD v₂ c₂) using 1
    rw [sub_sub_sub_comm, ← map_sub, ← map_sub, hu, hc, sub_self]
  have hposInactive (u : X) :
      ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i, H a i ≠ 0 → 0 ≤ H (z u t) i := by
    apply Filter.eventually_all.mpr
    intro i
    by_cases hi : H a i = 0
    · exact Eventually.of_forall fun _ h => (h hi).elim
    · have hcont := ((EuclideanSpace.proj i).continuous.comp hH.continuous).continuousAt.comp
        (hzD u).continuousAt
      have hpos : 0 < H a i := lt_of_le_of_ne (hComp i).2.1 (Ne.symm hi)
      have hEv : ∀ᶠ t : ℝ in 𝓝 0, 0 < H (z u t) i :=
        hcont.eventually (lt_mem_nhds (by
          simpa only [Function.comp_apply, hz₀, EuclideanSpace.coe_proj] using hpos))
      exact hEv.mono fun t ht _ => ht.le
  have hZQ (u c : X) :
      ∀ᶠ t in 𝓝 (0 : ℝ), z u t ∈ ball a R ∧ ‖q u c t‖ < ε := by
    have hZ : ∀ᶠ t : ℝ in 𝓝 0, z u t ∈ ball a R :=
      (hzD u).continuousAt.preimage_mem_nhds
      (show ball a R ∈ 𝓝 (z u 0) by rw [hz₀]; exact ball_mem_nhds _ hR)
    have hQ : ∀ᶠ t : ℝ in 𝓝 0, q u c t ∈ ball 0 ε :=
      (hqD u c).continuousAt.preimage_mem_nhds
      (show ball 0 ε ∈ 𝓝 (q u c 0) by rw [hq₀]; exact ball_mem_nhds _ hε)
    exact hZ.and (hQ.mono fun t ht => by simpa only [mem_ball, dist_zero_right] using ht)
  have hsol (t : ℝ) (ht : 0 ≤ t) (u e : X) (s : V)
      (hu : ∀ i, u (Sum.inr i) = max (e (Sum.inr i)) 0)
      (he : ∀ i, H a i ≠ 0 → e (Sum.inr i) = 0)
      (hsign : ∀ i, e (Sum.inr i) * s i ≤ 0)
      (hpos : ∀ i, H a i ≠ 0 → 0 ≤ H (z u t) i) :
      IsVariationalInequalitySolution (fun y => q u (targetSlack H a s) t + M y)
        0 0 mixedComplementarityOrthant (z u t) := by
    have hZero : mixedFischerBurmeisterResidual (shiftFree G (q u (targetSlack H a s) t))
        (shiftSlack H (q u (targetSlack H a s) t)) (z u t) = 0 := by
      ext j
      cases j with
      | inl i =>
        change G (z u t) i + (t * 0 - M (z u t) (Sum.inl i)) = 0
        change G (z u t) i + (t * 0 - G (z u t) i) = 0
        ring
      | inr i =>
        change fischerBurmeister (a (Sum.inr i) + t * u (Sum.inr i))
          (H (z u t) i + (t * targetSlack H a s (Sum.inr i) -
            B (M (z u t)) (Sum.inr i))) = 0
        rw [hu, fischerBurmeister_eq_zero_iff]
        have hM : M (z u t) (Sum.inr i) = H (z u t) i := rfl
        have hB : B (M (z u t)) (Sum.inr i) = if H a i = 0 then H (z u t) i else 0 := by
          simp only [B, maskActive, assembleResidualRows_apply, Sum.elim_inr]
          split <;> rfl
        rw [hB]
        by_cases hi : H a i = 0
        · by_cases hl : a (Sum.inr i) = 0
          · simp only [targetSlack, hi, hl, PiLp.toLp_apply, Sum.elim_inr, true_and, ite_true,
              zero_add]
            have hcross := max_mul_max_eq_zero (hsign i)
            refine ⟨mul_nonneg ht (le_max_right _ _), ?_, ?_⟩
            · linarith only [mul_nonneg ht (le_max_right (s i) 0)]
            · linear_combination t ^ 2 * hcross
          · simp only [targetSlack, hi, hl, PiLp.toLp_apply, Sum.elim_inr, true_and, ite_true,
              ite_false, mul_zero, zero_sub, add_neg_cancel, mul_zero, and_true, le_refl]
            exact add_nonneg (hComp i).1 (mul_nonneg ht (le_max_right _ _))
        · have hzero := (hinactive i hi).1
          simp only [targetSlack, hi, hzero, he i hi, PiLp.toLp_apply, Sum.elim_inr,
            ite_false, max_self, mul_zero, sub_zero, add_zero, zero_mul, and_true, le_refl,
            true_and]
          exact hpos i hi
    have h := (mixedFischerBurmeisterResidual_eq_zero_iff_isSolution _ _ _).mp hZero
    convert h using 1
    funext y
    ext j
    cases j with
    | inl i => exact add_comm (q u (targetSlack H a s) t (Sum.inl i)) (G y i)
    | inr i => exact add_comm (q u (targetSlack H a s) t (Sum.inr i)) (H y i)
  apply norm_sub_shift_deriv_zero hK (q := fun t => q v₁ c₁ t - q v₂ c₂ t)
    (by simp [hq₀]) hdiffD
  filter_upwards [(hZQ v₁ c₁).filter_mono nhdsWithin_le_nhds,
    (hZQ v₂ c₂).filter_mono nhdsWithin_le_nhds,
    (hposInactive v₁).filter_mono nhdsWithin_le_nhds,
    (hposInactive v₂).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
    with t h₁ h₂ hPlus hMinus ht
  have ht' : 0 < t := ht
  have he₁ := hsol t ht'.le v₁ v d (plusDirection_apply v)
    (fun i hi => (hinactive i hi).2) hsign hPlus
  have he₂ := hsol t ht'.le v₂ (-v) (-d) (minusDirection_apply v)
    (fun i hi => by change -v (Sum.inr i) = 0; rw [(hinactive i hi).2, neg_zero])
    (fun i => by simpa only [PiLp.neg_apply, neg_mul_neg] using hsign i) hMinus
  have he := hp (q v₁ c₁ t) h₁.2 (q v₂ c₂ t) h₂.2 _ h₁.1 _ h₂.1 he₁ he₂
  have hdist : z v₁ t - z v₂ t = t • v := by
    rw [← hu, smul_sub]
    dsimp only [z]
    abel
  rwa [hdist, norm_smul, Real.norm_eq_abs, abs_of_pos ht'] at he

end Complementarity.KKT
