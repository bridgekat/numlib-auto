/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.FiniteElement.Conforming.Triangulation
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter08.SobolevConvectionGreen

/-!
# Elman, Silvester and Wathen, Chapter 8: Triple products and traces in the convection identity

This module accompanies Chapter 8 of [elman2014finite]. The volume product of two H¹ values and a
square-integrable factor.
-/

open EuclideanSpace Filter MeasureTheory SobolevMultiIndex TopologicalSpace
open scoped ENNReal NNReal Topology

namespace ElmanSilvesterWathen.Chapter08

noncomputable section

local instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩

private instance : ENNReal.HolderTriple 4 4 2 := ⟨by
  have h := congrArg (fun x : ℝ≥0 => (x : ℝ≥0∞))
    (show (4 : ℝ≥0)⁻¹ + 4⁻¹ = 2⁻¹ by norm_num)
  simpa only [ENNReal.coe_add, ENNReal.coe_inv (by norm_num : (4 : ℝ≥0) ≠ 0),
    ENNReal.coe_inv (by norm_num : (2 : ℝ≥0) ≠ 0), ENNReal.coe_ofNat] using h⟩

variable {n : ℕ} {Ω : Opens (FlowSpace n)}

local notation "V" => FlowSpace n
local notation "μ" => volume.restrict (Ω : Set V)
local notation "H" => SobolevEuclidean n 1 2 Ω
local notation "W" => SobolevEuclidean n 1 1 Ω
local notation "Tuple" => SobolevMultiIndexTuple ℝ (Fin n) 1 1 Ω volume

/-- The volume product of two H¹ values and a square-integrable factor. -/
def navierStokesL1Product (E : NavierStokesL4Embedding Ω) (u v : H) (z : Lp ℝ 2 μ) :
    Lp ℝ 1 μ :=
  (ContinuousLinearMap.mul ℝ ℝ).holderL μ 2 2 1
    ((ContinuousLinearMap.mul ℝ ℝ).holderL μ 4 4 2 (E.toL4 u) (E.toL4 v)) z

/-- The $L^1$ product agrees with pointwise multiplication almost everywhere. -/
theorem navierStokesL1Product_ae_eq (E : NavierStokesL4Embedding Ω)
    (u v : H) (z : Lp ℝ 2 μ) :
    (navierStokesL1Product E u v z : V → ℝ) =ᵐ[μ] fun x => fn u x * fn v x * z x := by
  let uv := (ContinuousLinearMap.mul ℝ ℝ).holderL μ 4 4 2 (E.toL4 u) (E.toL4 v)
  filter_upwards [(ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (r := 1) uv z,
    (ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (r := 2) (E.toL4 u) (E.toL4 v),
    E.ae_eq u, E.ae_eq v] with x h1 h2 hu hv
  change (navierStokesL1Product E u v z) x = uv x * z x at h1
  change uv x = E.toL4 u x * E.toL4 v x at h2
  rw [h1, h2, hu, hv]

private theorem continuous_navierStokesL1Product (E : NavierStokesL4Embedding Ω) :
    Continuous (fun a : H × H × Lp ℝ 2 μ => navierStokesL1Product E a.1 a.2.1 a.2.2) := by
  unfold navierStokesL1Product
  have h₁ := ((ContinuousLinearMap.mul ℝ ℝ).holderL μ 4 4 2).continuous
  have h₂ := ((ContinuousLinearMap.mul ℝ ℝ).holderL μ 2 2 1).continuous
  exact (h₂.comp ((h₁.comp (E.toL4.continuous.comp continuous_fst)).clm_apply
    (E.toL4.continuous.comp continuous_snd.fst))).clm_apply continuous_snd.snd

private def sobolevTripleDerivative (E : NavierStokesL4Embedding Ω)
    (z u v : H) (j : Fin n) : Lp ℝ 1 μ :=
  navierStokesL1Product E u v (weakDeriv z (MultiIndexLE.single j)) +
    navierStokesL1Product E z v (weakDeriv u (MultiIndexLE.single j)) +
    navierStokesL1Product E z u (weakDeriv v (MultiIndexLE.single j))

private def sobolevTripleTuple (E : NavierStokesL4Embedding Ω) (z u v : H) : Tuple :=
  WithLp.toLp 1 fun α =>
    if h : α = 0 then navierStokesL1Product E z u (weakDeriv v 0)
    else sobolevTripleDerivative E z u v
      ((MultiIndexLE.eq_zero_or_exists_eq_single α).resolve_left h).choose

private theorem sobolevTripleTuple_zero (E : NavierStokesL4Embedding Ω) (z u v : H) :
    sobolevTripleTuple E z u v 0 = navierStokesL1Product E z u (weakDeriv v 0) := by
  change (if _ : (0 : MultiIndexLE (Fin n) 1) = 0 then _ else _) = _
  exact dite_eq_left rfl

private theorem sobolevTripleTuple_single (E : NavierStokesL4Embedding Ω)
    (z u v : H) (j : Fin n) :
    sobolevTripleTuple E z u v (MultiIndexLE.single j) = sobolevTripleDerivative E z u v j := by
  unfold sobolevTripleTuple
  let h := MultiIndexLE.single_ne_zero j
  rw [PiLp.toLp_apply, dite_eq_right h]
  let hex := (MultiIndexLE.eq_zero_or_exists_eq_single (MultiIndexLE.single j)).resolve_left h
  have he := MultiIndexLE.single_injective hex.choose_spec
  rw [← he]

private theorem continuous_navierStokesL1Product_weakDeriv (E : NavierStokesL4Embedding Ω)
    (α : MultiIndexLE (Fin n) 1) :
    Continuous (fun a : H × H × H => navierStokesL1Product E a.1 a.2.1 (weakDeriv a.2.2 α)) := by
  let D : H →L[ℝ] Lp ℝ 2 μ := weakDerivL ℝ (basisFun (Fin n) ℝ).toBasis 1 2 Ω volume α
  have hc : Continuous (fun a : H × H × H => (a.1, a.2.1, D a.2.2)) :=
    continuous_fst.prodMk (continuous_snd.fst.prodMk (D.continuous.comp continuous_snd.snd))
  have hd : ∀ y : H, D y = weakDeriv y α := fun y => weakDerivL_apply α y
  simpa only [Function.comp_def, hd] using (continuous_navierStokesL1Product E).comp hc

private theorem continuous_sobolevTripleTuple (E : NavierStokesL4Embedding Ω) :
    Continuous (fun a : H × H × H => sobolevTripleTuple E a.1 a.2.1 a.2.2) := by
  let e := PiLp.continuousLinearEquiv 1 ℝ (fun _ : MultiIndexLE (Fin n) 1 => Lp ℝ 1 μ)
  apply e.symm.continuous.comp (continuous_pi _)
  intro α
  change Continuous (fun a : H × H × H => sobolevTripleTuple E a.1 a.2.1 a.2.2 α)
  rcases MultiIndexLE.eq_zero_or_exists_eq_single α with rfl | ⟨j, rfl⟩
  · simpa only [sobolevTripleTuple_zero] using continuous_navierStokesL1Product_weakDeriv E 0
  · simp only [sobolevTripleTuple_single, sobolevTripleDerivative]
    let p : MultiIndexLE (Fin n) 1 := MultiIndexLE.single j
    let h := continuous_navierStokesL1Product_weakDeriv E p
    have hc₁ : Continuous (fun a : H × H × H => (a.2.1, a.2.2, a.1)) :=
      continuous_snd.fst.prodMk (continuous_snd.snd.prodMk continuous_fst)
    have hc₂ : Continuous (fun a : H × H × H => (a.1, a.2.2, a.2.1)) :=
      continuous_fst.prodMk (continuous_snd.snd.prodMk continuous_snd.fst)
    exact ((h.comp hc₁).add (h.comp hc₂)).add h

set_option maxHeartbeats 1000000 in
-- The weak derivatives are identified for smooth representatives before taking the closed limit.
private theorem sobolevTripleTuple_mem_of_smooth {B : BoundaryData Ω}
    (E : NavierStokesL4Embedding Ω) (z u v : H) {f g h : V → ℝ}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (hh : ContDiff ℝ 1 h)
    (hz : fn z =ᵐ[μ] f) (hu : fn u =ᵐ[μ] g) (hv : fn v =ᵐ[μ] h) :
    sobolevTripleTuple E z u v ∈ SobolevMultiIndex ℝ (basisFun (Fin n) ℝ).toBasis 1 1 Ω volume := by
  have hfg : ContDiff ℝ 1 (fun x => f x * g x) := hf.mul hg
  have hprod : ContDiff ℝ 1 (fun x => f x * g x * h x) := hfg.mul hh
  have hp : MemSobolev (fun x => f x * g x * h x) 1 1 Ω volume :=
    ContDiff.memSobolev_of_isBounded B.isBounded hprod 1
  obtain ⟨w, hw⟩ := (hp.memSobolevMultiIndex
    (b := (basisFun (Fin n) ℝ).toBasis)).exists_sobolevMultiIndex
  suffices ht : sobolevTripleTuple E z u v = (w : Tuple) by rw [ht]; exact w.property
  refine PiLp.ext fun α => ?_
  rcases MultiIndexLE.eq_zero_or_exists_eq_single α with rfl | ⟨j, rfl⟩
  · rw [sobolevTripleTuple_zero]
    apply Lp.ext
    exact (navierStokesL1Product_ae_eq E z u (weakDeriv v 0)).trans
      (((hz.mul hu).mul hv).trans hw.symm)
  · rw [sobolevTripleTuple_single]
    change sobolevTripleDerivative E z u v j = weakDeriv w (MultiIndexLE.single j)
    apply Lp.ext
    have hdw := SobolevEuclidean.weakDeriv_single_ae_eq w hw
      (hprod.contDiffOn.hasWeakIteratedLineDerivOn_single Ω j)
    have hdz := Elliptic.weakDeriv_single_ae_eq_fderiv_of_contDiffOn Ω hf.contDiffOn hz j
    have hdu := Elliptic.weakDeriv_single_ae_eq_fderiv_of_contDiffOn Ω hg.contDiffOn hu j
    have hdv := Elliptic.weakDeriv_single_ae_eq_fderiv_of_contDiffOn Ω hh.contDiffOn hv j
    let a := navierStokesL1Product E u v (weakDeriv z (MultiIndexLE.single j))
    let b := navierStokesL1Product E z v (weakDeriv u (MultiIndexLE.single j))
    let c := navierStokesL1Product E z u (weakDeriv v (MultiIndexLE.single j))
    filter_upwards [Lp.coeFn_add (a+b) c, Lp.coeFn_add a b, hdw, hdz, hdu, hdv, hz, hu, hv,
      navierStokesL1Product_ae_eq E u v (weakDeriv z (MultiIndexLE.single j)),
      navierStokesL1Product_ae_eq E z v (weakDeriv u (MultiIndexLE.single j)),
      navierStokesL1Product_ae_eq E z u (weakDeriv v (MultiIndexLE.single j))]
      with x hsum hs hdw' hdz' hdu' hdv' hzx hux hvx ha hb hc
    change (a + b + c) x = _
    change a x = _ at ha
    change b x = _ at hb
    change c x = _ at hc
    rw [hsum, Pi.add_apply, hs, Pi.add_apply, ha, hb, hc, hzx, hux, hvx,
      hdz', hdu', hdv', hdw', fderiv_fun_mul (hfg.differentiable (by norm_num) x)
        (hh.differentiable (by norm_num) x),
      fderiv_fun_mul (hf.differentiable (by norm_num) x) (hg.differentiable (by norm_num) x)]
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring

/-- Three H¹ factors with L⁴ volume control have a W¹¹ product.
The element is built by taking the closed limit of the classical products. -/
def navierStokesSobolevTripleProduct {B : BoundaryData Ω}
    (E : NavierStokesL4Embedding Ω) (hd : SobolevEuclidean.HasSmoothDensity n 2 Ω)
    (z u v : H) : W := by
  refine ⟨sobolevTripleTuple E z u v, ?_⟩
  obtain ⟨f, hf, _, Z, hz, htZ⟩ := hd z
  obtain ⟨g, hg, _, U, hu, htU⟩ := hd u
  obtain ⟨h, hh, _, Vseq, hv, htV⟩ := hd v
  have ht := (continuous_sobolevTripleTuple E).continuousAt.tendsto.comp
    (htZ.prodMk_nhds (htU.prodMk_nhds htV))
  exact SobolevMultiIndex.isClosed.mem_of_tendsto ht (.of_forall fun k =>
    sobolevTripleTuple_mem_of_smooth (B := B) E _ _ _
      ((hf k).of_le (by simp)) ((hg k).of_le (by simp)) ((hh k).of_le (by simp)) (hz k) (hu k)
        (hv k))


/-- The weak derivative of the triple product is the three-term product rule. -/
theorem navierStokesSobolevTripleProduct_single_ae_eq {B : BoundaryData Ω}
    (E : NavierStokesL4Embedding Ω) (hd : SobolevEuclidean.HasSmoothDensity n 2 Ω)
    (z u v : H) (j : Fin n) :
    (weakDeriv (navierStokesSobolevTripleProduct (B := B) E hd z u v)
      (MultiIndexLE.single j) : V → ℝ) =ᵐ[μ] fun x =>
      fn u x * fn v x * weakDeriv z (MultiIndexLE.single j) x +
        fn z x * fn v x * weakDeriv u (MultiIndexLE.single j) x +
        fn z x * fn u x * weakDeriv v (MultiIndexLE.single j) x := by
  change (sobolevTripleTuple E z u v (MultiIndexLE.single j) : V → ℝ) =ᵐ[μ] _
  rw [sobolevTripleTuple_single]
  let a := navierStokesL1Product E u v (weakDeriv z (MultiIndexLE.single j))
  let b := navierStokesL1Product E z v (weakDeriv u (MultiIndexLE.single j))
  let c := navierStokesL1Product E z u (weakDeriv v (MultiIndexLE.single j))
  filter_upwards [Lp.coeFn_add (a + b) c, Lp.coeFn_add a b,
    navierStokesL1Product_ae_eq E u v (weakDeriv z (MultiIndexLE.single j)),
    navierStokesL1Product_ae_eq E z v (weakDeriv u (MultiIndexLE.single j)),
    navierStokesL1Product_ae_eq E z u (weakDeriv v (MultiIndexLE.single j))]
    with x hs' hs ha hb hc
  change (a + b + c) x = _
  change a x = _ at ha
  change b x = _ at hb
  change c x = _ at hc
  rw [hs', Pi.add_apply, hs, Pi.add_apply, ha, hb, hc]

/-- The Sobolev triple product has the expected volume values. -/
theorem navierStokesSobolevTripleProduct_ae_eq {B : BoundaryData Ω}
    (E : NavierStokesL4Embedding Ω) (hd : SobolevEuclidean.HasSmoothDensity n 2 Ω) (z u v : H) :
    fn (navierStokesSobolevTripleProduct (B := B) E hd z u v) =ᵐ[μ]
      fun x => fn z x * fn u x * fn v x := by
  change (sobolevTripleTuple E z u v 0 : V → ℝ) =ᵐ[μ] _
  rw [sobolevTripleTuple_zero]
  exact navierStokesL1Product_ae_eq E z u (weakDeriv v 0)

private theorem continuous_navierStokesSobolevTripleProduct {B : BoundaryData Ω}
    (E : NavierStokesL4Embedding Ω) (hd : SobolevEuclidean.HasSmoothDensity n 2 Ω) :
    Continuous (fun a : H × H × H => navierStokesSobolevTripleProduct (B :=
      B) E hd a.1 a.2.1 a.2.2) :=
  (continuous_sobolevTripleTuple E).subtype_mk _

private theorem ae_eq_of_tendstoInMeasure_triple {X : Type*} [MeasurableSpace X]
    {σ : Measure X} {F G Hseq P : ℕ → X → ℝ} {f g h p : X → ℝ}
    (hF : TendstoInMeasure σ F atTop f) (hG : TendstoInMeasure σ G atTop g)
    (hH : TendstoInMeasure σ Hseq atTop h) (hP : TendstoInMeasure σ P atTop p)
    (heq : ∀ k, P k =ᵐ[σ] fun x => F k x * G k x * Hseq k x) :
    p =ᵐ[σ] fun x => f x * g x * h x := by
  obtain ⟨i, hi, hFae⟩ := hF.exists_seq_tendsto_ae
  obtain ⟨j, hj, hGae⟩ := (hG.comp hi.tendsto_atTop).exists_seq_tendsto_ae
  have hij := hi.tendsto_atTop.comp hj.tendsto_atTop
  obtain ⟨k, hk, hHae⟩ := (hH.comp hij).exists_seq_tendsto_ae
  obtain ⟨l, hl, hPae⟩ := (hP.comp (hij.comp hk.tendsto_atTop)).exists_seq_tendsto_ae
  filter_upwards [hFae, hGae, hHae, hPae, ae_all_iff.mpr heq] with x hFx hGx hHx hPx hEq
  have hFseq := hFx.comp (hj.tendsto_atTop.comp (hk.tendsto_atTop.comp hl.tendsto_atTop))
  have hGseq := hGx.comp (hk.tendsto_atTop.comp hl.tendsto_atTop)
  have hHseq := hHx.comp hl.tendsto_atTop
  have hmul := (hFseq.mul hGseq).mul hHseq
  have hpointwise : (fun m => P (i (j (k (l m)))) x) = fun m =>
      F (i (j (k (l m)))) x * G (i (j (k (l m)))) x * Hseq (i (j (k (l m)))) x :=
    funext fun m => hEq _
  change Tendsto (fun m => P (i (j (k (l m)))) x) atTop _ at hPx
  rw [hpointwise] at hPx
  exact tendsto_nhds_unique hPx hmul

set_option maxHeartbeats 1000000 in
-- L² convergence of the three trace factors identifies the strongly convergent W¹¹ trace.
/-- The L¹ trace of the Sobolev triple product equals the product of
the three L² traces almost everywhere. -/
theorem navierStokesSobolevTripleProduct_trace {B : BoundaryData Ω} (T : B.TraceFamily)
    (E : NavierStokesL4Embedding Ω) (hd : SobolevEuclidean.HasSmoothDensity n 2 Ω) (z u v : H) :
    (T.traceL 1 ENNReal.one_ne_top (navierStokesSobolevTripleProduct (B := B) E hd z u v) :
      V → ℝ) =ᵐ[B.σ] fun x =>
        T.traceL 2 ENNReal.ofNat_ne_top z x * T.traceL 2 ENNReal.ofNat_ne_top u x *
          T.traceL 2 ENNReal.ofNat_ne_top v x := by
  obtain ⟨f, hf, _, Z, hz, htZ⟩ := hd z
  obtain ⟨g, hg, _, U, hu, htU⟩ := hd u
  obtain ⟨h, hh, _, Vseq, hv, htV⟩ := hd v
  let triple : H × H × H → W := fun a =>
    navierStokesSobolevTripleProduct (B := B) E hd a.1 a.2.1 a.2.2
  let input : ℕ → H × H × H := fun k => (Z k, U k, Vseq k)
  let Wseq : ℕ → W := triple ∘ input
  have ht : Tendsto input atTop (𝓝 (z, u, v)) :=
    htZ.prodMk_nhds (htU.prodMk_nhds htV)
  have hc : Continuous triple := continuous_navierStokesSobolevTripleProduct (B := B) E hd
  have hW : Tendsto Wseq atTop (𝓝 (triple (z, u, v))) :=
    (hc.tendsto (z, u, v)).comp ht
  let tr₂ : H →L[ℝ] Lp ℝ 2 B.σ := T.traceL 2 ENNReal.ofNat_ne_top
  let tr₁ : W →L[ℝ] Lp ℝ 1 B.σ := T.traceL 1 ENNReal.one_ne_top
  have hbdry (k : ℕ) : (tr₁ (Wseq k) : V → ℝ) =ᵐ[B.σ] fun x =>
      tr₂ (Z k) x * tr₂ (U k) x * tr₂ (Vseq k) x := by
    have hval : fn (Wseq k) =ᵐ[μ] fun x => f k x * g k x * h k x :=
      (navierStokesSobolevTripleProduct_ae_eq (B := B) E hd (Z k) (U k) (Vseq k)).trans
        (((hz k).mul (hu k)).mul (hv k))
    have hf₁ : ContDiff ℝ 1 (f k) := (hf k).of_le (by simp)
    have hg₁ : ContDiff ℝ 1 (g k) := (hg k).of_le (by simp)
    have hh₁ : ContDiff ℝ 1 (h k) := (hh k).of_le (by simp)
    have hp : ContDiff ℝ 1 (fun x => f k x * g k x * h k x) := (hf₁.mul hg₁).mul hh₁
    have h1 := T.traceL_ae_eq 1 ENNReal.one_ne_top (Wseq k) _ hval hp.continuous.continuousOn
    have hZ := T.traceL_ae_eq 2 ENNReal.ofNat_ne_top (Z k) _ (hz k) (hf k).continuous.continuousOn
    have hU := T.traceL_ae_eq 2 ENNReal.ofNat_ne_top (U k) _ (hu k) (hg k).continuous.continuousOn
    have hV :=
      T.traceL_ae_eq 2 ENNReal.ofNat_ne_top (Vseq k) _ (hv k) (hh k).continuous.continuousOn
    exact h1.trans ((hZ.mul hU).mul hV).symm
  have hZ : Tendsto (fun k => tr₂ (Z k)) atTop (𝓝 (tr₂ z)) :=
    (tr₂.continuous.tendsto z).comp htZ
  have hU : Tendsto (fun k => tr₂ (U k)) atTop (𝓝 (tr₂ u)) :=
    (tr₂.continuous.tendsto u).comp htU
  have hV : Tendsto (fun k => tr₂ (Vseq k)) atTop (𝓝 (tr₂ v)) :=
    (tr₂.continuous.tendsto v).comp htV
  have hP : Tendsto (fun k => tr₁ (Wseq k)) atTop
      (𝓝 (tr₁ (navierStokesSobolevTripleProduct (B := B) E hd z u v))) :=
    (tr₁.continuous.tendsto _).comp hW
  exact ae_eq_of_tendstoInMeasure_triple (σ := B.σ)
    (F := fun k x => tr₂ (Z k) x) (G := fun k x => tr₂ (U k) x)
    (Hseq := fun k x => tr₂ (Vseq k) x) (P := fun k x => tr₁ (Wseq k) x)
    (tendstoInMeasure_of_tendsto_Lp hZ) (tendstoInMeasure_of_tendsto_Lp hU)
    (tendstoInMeasure_of_tendsto_Lp hV) (tendstoInMeasure_of_tendsto_Lp hP) hbdry


end
end ElmanSilvesterWathen.Chapter08
