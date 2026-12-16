/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Sobolev.Boundary.Trace.Density
import Numlib.Analysis.Sobolev.Boundary.Lipschitz.WeakDeriv

/-!
# A bounded local Sobolev extension obtained by folding
-/

open Filter MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped ContDiff ENNReal NNReal

noncomputable section

namespace SobolevEuclidean

variable {N : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin N)
local notation "μ[" S "]" => Measure.restrict (volume : Measure V) (S : Set V)
local notation "H[" D "]" => SobolevEuclidean N 1 2 D

private theorem eLpNorm_indicator_fold_le {S Ω : Set V} {F : V → V} (hF : Measurable F)
    (hS : MeasurableSet S) (hmap : Measure.map F μ[S] ≤ (2 : ℕ) • μ[Ω])
    {f : V → ℝ} (hf : Measurable f) :
    eLpNorm (S.indicator (f ∘ F)) 2 volume ≤ 2 * eLpNorm f 2 μ[Ω] := by
  have ht : (2 : ℕ) • μ[Ω] = (2 : ℝ≥0∞) • μ[Ω] := by rw [two_nsmul, two_smul]
  rw [eLpNorm_indicator_eq_eLpNorm_restrict hS.nullMeasurableSet,
    ← eLpNorm_map_measure hf.aestronglyMeasurable hF.aemeasurable]
  refine (eLpNorm_mono_measure f (hmap.trans_eq ht)).trans ?_
  refine (eLpNorm_smul_measure_le 2 f 2 μ[Ω]).trans ?_
  rw [smul_eq_mul]
  have hpow : (2 : ℝ≥0∞) ^ (1 / (2 : ℝ≥0∞)).toReal ≤ 2 := by
    conv_rhs => rw [← ENNReal.rpow_one (2 : ℝ≥0∞)]
    exact ENNReal.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  simpa only [mul_comm] using mul_le_mul_right hpow (eLpNorm f 2 μ[Ω])

private theorem eLpNorm_fderiv_norm_le {Ω : Opens V} {f : V → ℝ}
    (hf : ContDiff ℝ 1 f) (u : H[Ω]) (hu : fn u =ᵐ[μ[Ω]] f) :
    eLpNorm (fun x ↦ ‖fderiv ℝ f x‖) 2 μ[Ω] ≤ ENNReal.ofReal ‖u‖ := by
  have h := norm_fderiv_ae_eq_norm_gradFn u hf hu
  rw [eLpNorm_congr_norm_ae (hf.continuous_fderiv one_ne_zero).norm.aestronglyMeasurable
    (memLp_gradFn u).aestronglyMeasurable (h.mono fun _ hx ↦ by
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact hx),
    ← ENNReal.ofReal_toReal (memLp_gradFn u).eLpNorm_ne_top,
    ← gradNorm_eq_toReal_eLpNorm_gradFn]
  exact ENNReal.ofReal_le_ofReal (gradNorm_le_norm u)

private theorem norm_fderiv_mul_fold_apply_le {F : V → V} {L : ℝ≥0}
    (hF : LipschitzWith L F) {χ f : V → ℝ} (hχ : ContDiff ℝ 1 χ) (hf : ContDiff ℝ 1 f)
    {x : V} (hx : DifferentiableAt ℝ F x) {A : ℝ} (hA : 0 ≤ A)
    (hχA : ‖χ x‖ ≤ A ∧ ‖fderiv ℝ χ x‖ ≤ A) (i : Fin N) :
    ‖fderiv ℝ (fun t ↦ χ t * f (F t)) x (EuclideanSpace.single i 1)‖ ≤
      A * ‖f (F x)‖ + (A * (L : ℝ)) * ‖fderiv ℝ f (F x)‖ := by
  let e := EuclideanSpace.single i (1 : ℝ)
  have he : ‖e‖ = 1 := by simp [e]
  have hD := ((hχ.differentiable one_ne_zero x).hasFDerivAt).mul
    (((hf.differentiable one_ne_zero (F x)).hasFDerivAt).comp x hx.hasFDerivAt)
  change ‖fderiv ℝ (χ * (f ∘ F)) x e‖ ≤ _
  rw [hD.fderiv, add_apply, smul_apply, smul_apply, ContinuousLinearMap.comp_apply]
  have hF' : ‖fderiv ℝ F x e‖ ≤ (L : ℝ) := by
    calc
      _ ≤ ‖fderiv ℝ F x‖ * ‖e‖ := (fderiv ℝ F x).le_opNorm e
      _ ≤ _ := by rw [he, mul_one]; exact norm_fderiv_le_of_lipschitz ℝ hF
  have hχ' : ‖fderiv ℝ χ x e‖ ≤ A := by
    calc
      _ ≤ ‖fderiv ℝ χ x‖ * ‖e‖ := (fderiv ℝ χ x).le_opNorm e
      _ ≤ _ := by rw [he, mul_one]; exact hχA.2
  calc
    _ ≤ ‖χ x‖ * ‖fderiv ℝ f (F x) (fderiv ℝ F x e)‖ + ‖f (F x)‖ * ‖fderiv ℝ χ x e‖ := by
      simpa only [Function.comp_apply, norm_smul] using
        norm_add_le (χ x • fderiv ℝ f (F x) (fderiv ℝ F x e)) (f (F x) • fderiv ℝ χ x e)
    _ ≤ A * (‖fderiv ℝ f (F x)‖ * L) + ‖f (F x)‖ * A := by
      refine add_le_add (mul_le_mul hχA.1 ?_ (norm_nonneg _) hA)
        (mul_le_mul_of_nonneg_left hχ' (norm_nonneg _))
      exact ((fderiv ℝ f (F x)).le_opNorm _).trans
        (mul_le_mul_of_nonneg_left hF' (norm_nonneg _))
    _ = _ := by ring

set_option maxHeartbeats 2100000 in
-- The gradient estimate combines weak derivatives with the pushforward measure inequality.
private theorem exists_norm_bound_fold_on_smooth {Ω : Opens V} {F : V → V} {L : ℝ≥0}
    (hF : LipschitzWith L F) {χ : V → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hmap : Measure.map F μ[tsupport χ] ≤ (2 : ℕ) • μ[Ω]) :
    ∃ C : ℝ, ∀ (u : H[Ω]) (w : H[⊤]) {K : ℝ≥0} {f : V → ℝ},
      ContDiff ℝ 1 f → fn u =ᵐ[μ[Ω]] f →
      LipschitzWith K (fun x ↦ χ x * f (F x)) →
      fn w =ᵐ[μ[⊤]] (fun x ↦ χ x * f (F x)) → ‖w‖ ≤ C * ‖u‖ := by
  obtain ⟨A, hA⟩ := (IsSobolevCutoff.of_hasCompactSupport (Ω := ⊤) hχ hχc
    (subset_univ _)).exists_bound
  have hAn (x : V) : ‖χ x‖ ≤ A ∧ ‖fderiv ℝ χ x‖ ≤ A := by
    simpa only [Real.norm_eq_abs] using hA x
  have hA₀ : 0 ≤ A := (norm_nonneg _).trans (hAn 0).1
  let C₀ := 2 * A * (1 + (L : ℝ))
  have hC₀ : 0 ≤ C₀ := by positivity
  let S := tsupport χ
  have hS : MeasurableSet S := (isClosed_tsupport χ).measurableSet
  refine ⟨Fintype.card (MultiIndexLE (Fin N) 1) * C₀, fun u w K f hf hu hLip hw ↦ ?_⟩
  let G₀ := S.indicator (fun x ↦ ‖f (F x)‖)
  let G₁ := S.indicator (fun x ↦ ‖fderiv ℝ f (F x)‖)
  let W := fun x ↦ χ x * f (F x)
  have hWsup : tsupport W ⊆ S := tsupport_mul_subset_left
  have hWc : HasCompactSupport W := hχc.of_isClosed_subset (isClosed_tsupport W) hWsup
  have hg₀' := eLpNorm_indicator_fold_le hF.continuous.measurable hS hmap
    (f := fun x ↦ ‖f x‖) hf.continuous.norm.measurable
  have hg₀ : eLpNorm G₀ 2 volume ≤ 2 * ENNReal.ofReal ‖u‖ := by
    refine hg₀'.trans (mul_le_mul_right ?_ 2)
    have he : eLpNorm (fun x ↦ ‖f x‖) 2 μ[Ω] = eLpNorm f 2 μ[Ω] :=
      eLpNorm_congr_norm_ae hf.continuous.norm.aestronglyMeasurable
        hf.continuous.aestronglyMeasurable
        (Eventually.of_forall fun x ↦ Real.norm_of_nonneg (norm_nonneg (f x)))
    rw [he, ← eLpNorm_congr_ae hu]
    exact SobolevMultiIndex.eLpNorm_fn_le_ofReal_norm u
  have hg₁ : eLpNorm G₁ 2 volume ≤ 2 * ENNReal.ofReal ‖u‖ :=
    (eLpNorm_indicator_fold_le hF.continuous.measurable hS hmap
      (hf.continuous_fderiv one_ne_zero).norm.measurable).trans
      (mul_le_mul_right (eLpNorm_fderiv_norm_le hf u hu) 2)
  have htwo (s : ℝ) : (2 : ℝ≥0∞) * ENNReal.ofReal s = ENNReal.ofReal (2 * s) := by
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hz : eLpNorm W 2 volume ≤ ENNReal.ofReal (C₀ * ‖u‖) := by
    have hpoint (x : V) : ‖W x‖ ≤ ‖(A • G₀) x‖ := by
      by_cases hx : x ∈ S
      · simp only [W, G₀, indicator_of_mem hx, Pi.smul_apply, smul_eq_mul, norm_mul,
          Real.norm_of_nonneg hA₀, Real.norm_of_nonneg (norm_nonneg _)]
        exact mul_le_mul_of_nonneg_right (hAn x).1 (norm_nonneg _)
      · simp [W, G₀, indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport hx]
    calc
      _ ≤ eLpNorm (A • G₀) 2 volume := eLpNorm_mono hLip.continuous.aestronglyMeasurable hpoint
      _ = ENNReal.ofReal A * eLpNorm G₀ 2 volume := by
        rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs, abs_of_nonneg hA₀]
      _ ≤ ENNReal.ofReal (C₀ * ‖u‖) := by
        refine (mul_le_mul_right hg₀ _).trans ?_
        rw [ENNReal.ofReal_mul hC₀]
        have he : ENNReal.ofReal A * 2 ≤ ENNReal.ofReal C₀ := by
          rw [mul_comm, htwo]
          apply ENNReal.ofReal_le_ofReal
          dsimp only [C₀]
          nlinarith only [hA₀, L.coe_nonneg]
        calc
          _ = (ENNReal.ofReal A * 2) * ENNReal.ofReal ‖u‖ := by rw [mul_assoc]
          _ ≤ _ := by gcongr
  have hd (i : Fin N) :
      eLpNorm (fun x ↦ fderiv ℝ W x (EuclideanSpace.single i 1)) 2 volume ≤
        ENNReal.ofReal (C₀ * ‖u‖) := by
    have hpoint : ∀ᵐ x ∂volume, ‖fderiv ℝ W x (EuclideanSpace.single i 1)‖ ≤
        ‖(A • G₀ + (A * (L : ℝ)) • G₁) x‖ := by
      filter_upwards [hF.ae_differentiableAt (μ := volume)] with x hx
      by_cases hxs : x ∈ S
      · simp only [Pi.add_apply, Pi.smul_apply, G₀, G₁, indicator_of_mem hxs, smul_eq_mul]
        have hnn : 0 ≤ A * ‖f (F x)‖ + (A * (L : ℝ)) * ‖fderiv ℝ f (F x)‖ :=
          add_nonneg (mul_nonneg hA₀ (norm_nonneg _)) (mul_nonneg (by positivity) (norm_nonneg _))
        rw [Real.norm_of_nonneg hnn]
        exact norm_fderiv_mul_fold_apply_le hF (hχ.of_le (by simp)) hf hx hA₀ (hAn x) i
      · rw [fderiv_of_notMem_tsupport ℝ (fun h ↦ hxs (hWsup h)),
          zero_apply, norm_zero]
        exact norm_nonneg _
    have hAL : 0 ≤ A * (L : ℝ) := by positivity
    calc
      _ ≤ eLpNorm (A • G₀ + (A * (L : ℝ)) • G₁) 2 volume :=
        eLpNorm_mono_ae (measurable_fderiv_apply_const ℝ W _).aestronglyMeasurable hpoint
      _ ≤ eLpNorm (A • G₀) 2 volume + eLpNorm ((A * (L : ℝ)) • G₁) 2 volume :=
        eLpNorm_add_le (by norm_num)
      _ ≤ ENNReal.ofReal A * (2 * ENNReal.ofReal ‖u‖) +
          ENNReal.ofReal (A * (L : ℝ)) * (2 * ENNReal.ofReal ‖u‖) := by
        rw [eLpNorm_const_smul, eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs,
          Real.eNorm_eq_ofReal_abs, abs_of_nonneg hA₀, abs_of_nonneg hAL]
        exact add_le_add (mul_le_mul_right hg₀ _) (mul_le_mul_right hg₁ _)
      _ = _ := by
        rw [htwo, ← ENNReal.ofReal_mul hA₀, ← ENNReal.ofReal_mul hAL, ← ENNReal.ofReal_add
            (by positivity) (by positivity)]
        congr 1
        dsimp only [C₀]
        ring
  rw [mul_assoc]
  apply norm_le_card_mul_of_forall_norm_weakDeriv_le
  intro i
  rcases MultiIndexLE.eq_zero_or_exists_eq_single i with rfl | ⟨j, rfl⟩
  · rw [Lp.norm_def]
    have hw' : fn w =ᵐ[volume] W := by
      change fn w =ᵐ[(volume : Measure V).restrict univ] W at hw
      simpa only [Measure.restrict_univ] using hw
    change (eLpNorm (fn w) 2 (volume.restrict univ)).toReal ≤ _
    rw [Measure.restrict_univ, eLpNorm_congr_ae hw']
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hz).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  · have hwd := weakDeriv_single_ae_eq w hw
      (hLip.hasWeakIteratedLineDerivOn_fderiv_apply_of_hasCompactSupport hWc
        (EuclideanSpace.single j 1))
    rw [Lp.norm_def, eLpNorm_congr_ae hwd, Opens.coe_top, Measure.restrict_univ]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hd j)).trans_eq
      (ENNReal.toReal_ofReal (by positivity))

set_option maxHeartbeats 2500000 in
-- Extend the uniformly bounded fold from dense smooth restrictions.
/-- A Lipschitz fold with controlled volume distortion extends the product
of an H¹ function and a subordinate smooth cutoff by a bounded linear map. -/
theorem exists_extensionL_of_localFold {Ω : Opens V} (hd : HasSmoothDensity N 2 Ω)
    {F : V → V} {L : ℝ≥0} (hF : LipschitzWith L F) {χ : V → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hid : EqOn F id ((Ω : Set V) ∩ tsupport χ))
    (hmap : Measure.map F μ[tsupport χ] ≤ (2 : ℕ) • μ[Ω]) :
    ∃ P : H[Ω] →L[ℝ] H[⊤], ∀ u, fn (P u) =ᵐ[μ[Ω]] fun x ↦ χ x * fn u x := by
  let S := smoothRestrictions N 2 Ω
  let f (u : S) := smoothRep u
  let g (u : S) (x : V) := χ x * f u (F x)
  have hf (u : S) : ContDiff ℝ 1 (f u) := (contDiff_smoothRep u).of_le (by simp)
  have hf_ae (u : S) : fn (u : H[Ω]) =ᵐ[μ[Ω]] f u := fn_ae_eq_smoothRep u
  have hg_c (u : S) : HasCompactSupport (g u) := hχc.mul_right
  have hg_lip (u : S) : ∃ K, LipschitzWith K (g u) := by
    have hχ₁ : ContDiff ℝ 1 χ := hχ.of_le (by simp)
    obtain ⟨Kχ, hKχ⟩ := hχ₁.lipschitzWith_of_hasCompactSupport hχc one_ne_zero
    obtain ⟨Kf, hKf⟩ := (hf u).lipschitzWith_of_hasCompactSupport
      (hasCompactSupport_smoothRep u) one_ne_zero
    obtain ⟨A, hA⟩ := hχc.exists_bound_of_continuous hχ.continuous
    obtain ⟨B, hB⟩ := (hasCompactSupport_smoothRep u).exists_bound_of_continuous
      (continuous_smoothRep u)
    exact hKχ.exists_lipschitzWith_mul_of_bound (hKf.comp hF) hA (fun x ↦ hB (F x))
  choose K hK using hg_lip
  choose w hw using fun u : S ↦
    ((hK u).memSobolevEuclidean_one_of_hasCompactSupport (hg_c u)).exists_sobolevMultiIndex
  have ht : (2 : ℕ) • μ[Ω] = (2 : ℝ≥0∞) • μ[Ω] := by rw [two_nsmul, two_smul]
  have hq : QuasiMeasurePreserving F μ[tsupport χ] μ[Ω] :=
    ⟨hF.continuous.measurable.aemeasurable,
      Measure.absolutelyContinuous_of_le_smul (hmap.trans_eq ht)⟩
  have transport {a b : V → ℝ} (hab : a =ᵐ[μ[Ω]] b) :
      (fun x ↦ χ x * a (F x)) =ᵐ[μ[⊤]] fun x ↦ χ x * b (F x) := by
    have hcomp := hq.ae_eq_comp hab
    have ht := (ae_restrict_iff' (isClosed_tsupport χ).measurableSet).1 hcomp
    change _ =ᵐ[(volume : Measure V).restrict univ] _
    rw [Measure.restrict_univ]
    filter_upwards [ht] with x hx
    by_cases hxχ : x ∈ tsupport χ
    · exact congrArg (χ x * ·) (hx hxχ)
    · rw [image_eq_zero_of_notMem_tsupport hxχ, zero_mul, zero_mul]
  let E : S →ₗ[ℝ] H[⊤] :=
    { toFun := w
      map_add' := fun u v ↦ by
        apply ext_of_fn_ae_eq
        have hfadd : f (u + v) =ᵐ[μ[Ω]] f u + f v := by
          filter_upwards [hf_ae (u + v), hf_ae u, hf_ae v, fn_add (u : H[Ω]) (v : H[Ω])]
            with x h₁ h₂ h₃ h₄
          exact h₁.symm.trans (by simpa only [Submodule.coe_add, Pi.add_apply, h₂, h₃] using h₄)
        filter_upwards [hw (u + v), hw u, hw v, fn_add (w u) (w v), transport hfadd]
          with x h₁ h₂ h₃ h₄ h₅
        rw [h₁, h₄, Pi.add_apply, h₂, h₃]
        dsimp only [g] at *
        rw [h₅, Pi.add_apply, mul_add]
      map_smul' := fun c u ↦ by
        apply ext_of_fn_ae_eq
        have hfs : f (c • u) =ᵐ[μ[Ω]] c • f u := by
          filter_upwards [hf_ae (c • u), hf_ae u, fn_smul c (u : H[Ω])] with x h₁ h₂ h₃
          exact h₁.symm.trans (by simpa only [Submodule.coe_smul, Pi.smul_apply, h₂] using h₃)
        filter_upwards [hw (c • u), hw u, fn_smul c (w u), transport hfs]
          with x h₁ h₂ h₃ h₄
        rw [h₁, RingHom.id_apply, h₃, Pi.smul_apply, h₂]
        dsimp only [g] at *
        rw [h₄, Pi.smul_apply]
        rw [smul_eq_mul, smul_eq_mul]
        ring }
  have hrange : DenseRange S.subtype := hd.dense_smoothRestrictions.denseRange_subtypeVal
  have hbound : ∃ C : ℝ, ∀ u : S, ‖E u‖ ≤ C * ‖S.subtype u‖ := by
    obtain ⟨C, hC⟩ := exists_norm_bound_fold_on_smooth hF hχ hχc hmap
    exact ⟨C, fun u ↦ hC (u : H[Ω]) (w u) (hf u) (hf_ae u) (hK u) (hw u)⟩
  let P := E.extendOfNorm S.subtype
  have hPw (u : S) : P (u : H[Ω]) = w u := LinearMap.extendOfNorm_eq hrange hbound u
  let b := (EuclideanSpace.basisFun (Fin N) ℝ).toBasis
  let R := restrictL ℝ b 1 2 volume (le_top : Ω ≤ ⊤)
  let J := fnL ℝ b 1 2 Ω volume
  have hχp : MemLp χ ⊤ μ[Ω] := (hχ.continuous.memLp_of_hasCompactSupport hχc).restrict _
  let χp := hχp.toLp χ
  let M := (ContinuousLinearMap.mul ℝ ℝ).holderL μ[Ω] ⊤ 2 2 χp
  have hM (u : H[Ω]) : (M (J u) : V → ℝ) =ᵐ[μ[Ω]] fun x ↦ χ x * fn u x := by
    filter_upwards [(ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (r := 2) χp (J u),
      hχp.coeFn_toLp] with x hx hxx
    change M (J u) x = χp x * fn u x at hx
    rwa [hxx] at hx
  have heq (u : H[Ω]) : J (R (P u)) = M (J u) := by
    apply hd.dense_smoothRestrictions.induction
      (P := fun v : H[Ω] ↦ J (R (P v)) = M (J v)) _ _ u
    · intro v hv
      let v' : S := ⟨v, hv⟩
      have hv' := hPw v'
      change P v = w v' at hv'
      apply Lp.ext
      have hR := fn_restrictL (le_top : Ω ≤ ⊤) (P v)
      have hW := ae_restrict_of_ae_restrict_of_subset (show Ω ≤ ⊤ from le_top) (hw v')
      rw [hv'] at hR
      have he := hf_ae v'
      filter_upwards [hR, hW, he, hM v, ae_restrict_mem Ω.isOpen.measurableSet]
        with x h₁ h₂ h₃ h₄ hxΩ
      change fn (R (P v)) x = M (J v) x
      change fn (R (w v')) x = fn (w v') x at h₁
      change fn v x = f v' x at h₃
      rw [hv', h₁, h₂, h₄]
      by_cases hxχ : x ∈ tsupport χ
      · change χ x * f v' (F x) = χ x * fn v x
        rw [hid ⟨hxΩ, hxχ⟩, id_eq, h₃]
      · simp [g, image_eq_zero_of_notMem_tsupport hxχ]
    · exact isClosed_eq (J.continuous.comp (R.continuous.comp P.continuous))
        (M.continuous.comp J.continuous)
  refine ⟨P, fun u ↦ ?_⟩
  have he := (congrArg (fun q : Lp ℝ 2 μ[Ω] ↦ (q : V → ℝ)) (heq u))
  change fn (R (P u)) = (M (J u) : V → ℝ) at he
  exact (fn_restrictL (le_top : Ω ≤ ⊤) (P u)).symm.trans
    ((EventuallyEq.of_eq he).trans (hM u))

end SobolevEuclidean
