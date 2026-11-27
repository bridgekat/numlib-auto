/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Calculus.ContDiffOnClosure
import NumlibSurface.ElmanSilvesterWathen.Chapter11.VerticalCavityRampedSlice

/-! # Closure-regular vertical cavity heat slices -/

namespace ElmanSilvesterWathen.Chapter11

open Chapter03 Filter MeasureTheory Set

noncomputable section

/-- A scalar closure-regular function on an open interval has a global $C^2$
representative on that interval, with the same ordinary second derivative. -/
theorem exists_global_c2_eqOn_Ioo_of_contDiffOnClosure {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : ContDiffOnClosure ℝ 2 f (Ioo a b)) :
    ∃ g : ℝ → ℝ, ContDiff ℝ 2 g ∧ EqOn g f (Ioo a b) ∧
      EqOn (deriv (deriv g)) (deriv (deriv f)) (Ioo a b) := by
  obtain ⟨D, hD, hEq⟩ := hf.exists_continuousOn_closure_iteratedFDeriv (m := 2) (by norm_num)
  rw [closure_Ioo hab.ne] at hD
  let eval := ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => ℝ) ℝ (fun _ => 1)
  let e : C(Icc a b, ℝ) :=
    ⟨fun y => D y (fun _ => 1), (eval.continuous.comp_continuousOn hD).comp_continuous
      continuous_subtype_val (fun y => y.property)⟩
  let d₂ := ContinuousMap.IccExtend hab.le e
  have heq₂ (y : ℝ) (hy : y ∈ Ioo a b) : d₂ y = deriv (deriv f) y := by
    rw [ContinuousMap.coe_IccExtend, Set.IccExtend_of_mem hab.le _ (Ioo_subset_Icc_self hy)]
    change D y (fun _ => 1) = deriv (deriv f) y
    rw [hEq hy, ← iteratedDeriv_eq_iteratedFDeriv]
    change iteratedDeriv (1 + 1) f y = _
    rw [iteratedDeriv_succ, iteratedDeriv_one]
  let c := (a + b) / 2
  have hc : c ∈ Ioo a b := ⟨by dsimp [c]; linarith, by dsimp [c]; linarith⟩
  have hseg {y : ℝ} (hy : y ∈ Ioo a b) : uIcc c y ⊆ Ioo a b :=
    fun _ hx => ⟨(lt_min hc.1 hy.1).trans_le hx.1, hx.2.trans_lt (max_lt hc.2 hy.2)⟩
  let d₁ (y : ℝ) := deriv f c + ∫ s in c..y, d₂ s
  let g (y : ℝ) := f c + ∫ s in c..y, d₁ s
  have hd₁ (y : ℝ) : HasDerivAt d₁ (d₂ y) y :=
    ((d₂.continuous.integral_hasStrictDerivAt c y).hasDerivAt).const_add _
  have hC₁ : ContDiff ℝ 1 d₁ := by
    rw [contDiff_one_iff_deriv,
      show deriv d₁ = d₂ from funext fun y => (hd₁ y).deriv]
    exact ⟨fun y => (hd₁ y).differentiableAt, d₂.continuous⟩
  have hd₀ (y : ℝ) : HasDerivAt g (d₁ y) y :=
    ((hC₁.continuous.integral_hasStrictDerivAt c y).hasDerivAt).const_add _
  have hC₂ : ContDiff ℝ 2 g := by
    change ContDiff ℝ (1 + 1) g
    rw [contDiff_succ_iff_deriv, show deriv g = d₁ from funext fun y => (hd₀ y).deriv]
    exact ⟨fun y => (hd₀ y).differentiableAt, by simp, hC₁⟩
  have hEq₁ (y : ℝ) (hy : y ∈ Ioo a b) : d₁ y = deriv f y := by
    have hf' : ContDiffOn ℝ 1 (deriv f) (Ioo a b) :=
      hf.contDiffOn.deriv_of_isOpen isOpen_Ioo (by norm_num)
    have hder (z : ℝ) (hz : z ∈ uIcc c y) : HasDerivAt (deriv f) (d₂ z) z := by
      have hs := hseg hy hz
      rw [heq₂ z hs]
      exact ((hf'.differentiableOn (by norm_num) z hs).differentiableAt
        (isOpen_Ioo.mem_nhds hs)).hasDerivAt
    have hk := intervalIntegral.integral_eq_sub_of_hasDerivAt hder
      (d₂.continuous.intervalIntegrable c y)
    unfold d₁
    linarith only [hk]
  refine ⟨g, hC₂, ?_, ?_⟩
  · intro y hy
    have hder (z : ℝ) (hz : z ∈ uIcc c y) : HasDerivAt f (d₁ z) z := by
      have hs := hseg hy hz
      rw [hEq₁ z hs]
      exact ((hf.contDiffOn.differentiableOn (by norm_num) z hs).differentiableAt
        (isOpen_Ioo.mem_nhds hs)).hasDerivAt
    have hk := intervalIntegral.integral_eq_sub_of_hasDerivAt hder
      (hC₁.continuous.intervalIntegrable c y)
    unfold g
    linarith only [hk]
  · intro y hy
    rw [show deriv g = d₁ from funext fun z => (hd₀ z).deriv, (hd₁ y).deriv, heq₂ y hy]

open scoped ENNReal

local notation "V" => FlowSpace 2

/-- The ramped wall values of a continuous closed-interval representative, and
the scalar $L^2$ heat rate on the open interval, give a physical weak slice.
The pressure is the hydrostatic primitive of the original scalar profile. -/
theorem cavityVerticalSlice_exists_isWeak_of_contDiffOnClosure {L H : ℝ}
    (hL : 0 < L) (hH : 0 < H) {f : ℝ → ℝ}
    (hf : ContDiffOnClosure ℝ 2 f (Ioo 0 H)) (hfc : ContinuousOn f (Icc 0 H))
    (ν ε t : ℝ) (hhot : f 0 = temperatureWallAmplitude t)
    (hcold : f H = -temperatureWallAmplitude t)
    (b : Lp ℝ 2 ((volume : Measure ℝ).restrict (Ioo 0 H)))
    (hb : (b : ℝ → ℝ) =ᵐ[(volume : Measure ℝ).restrict (Ioo 0 H)]
      fun y => ε * deriv (deriv f) y) :
    ∃ (θ : BoussinesqTemperature (rectangularCavity L H))
      (p : StokesPressure (rectangularCavity L H)),
      ((temperatureToL2 _ θ : V → ℝ) =ᵐ[volume.restrict (rectangularCavity L H : Set V)]
        cavityVerticalExtension f) ∧
      ((p : V → ℝ) =ᵐ[volume.restrict (rectangularCavity L H : Set V)]
        cavityVerticalExtension (cavityHydrostaticPrimitive f)) ∧
      IsWeakCavityRamped hL hH .vertical ν ε t 0 p θ 0 (cavityVerticalExtrusionL2 hL H b) := by
  obtain ⟨g, hg, heq, hd⟩ := exists_global_c2_eqOn_Ioo_of_contDiffOnClosure hH hf
  have heq' : EqOn g f (Icc 0 H) :=
    heq.of_subset_closure hg.continuous.continuousOn hfc Ioo_subset_Icc_self
      (by rw [closure_Ioo hH.ne])
  have hb' : (b : ℝ → ℝ) =ᵐ[(volume : Measure ℝ).restrict (Ioo 0 H)]
      fun y => ε * deriv (deriv g) y := by
    filter_upwards [hb, ae_restrict_mem measurableSet_Ioo] with y hby hy
    rwa [hd hy]
  refine ⟨cavityVerticalTemperature hL hH hg,
    temperatureToL2 _ (cavityVerticalHydrostaticH1 hL hH hg.continuous),
    (cavityVerticalTemperature_ae_eq hL hH hg).trans ?_,
    (cavityVerticalHydrostatic_ae_eq hL hH hg.continuous).trans ?_,
    cavityVerticalSlice_isWeak_of_L2HeatRate hL hH hg ν ε t
      ((heq' (left_mem_Icc.2 hH.le)).trans hhot)
      ((heq' (right_mem_Icc.2 hH.le)).trans hcold) b hb'⟩
  · filter_upwards [ae_restrict_mem (rectangularCavity L H).isOpen.measurableSet] with x hx
    exact heq hx.2
  · filter_upwards [ae_restrict_mem (rectangularCavity L H).isOpen.measurableSet] with x hx
    have hx' : x 1 ∈ Ioo 0 H := hx.2
    change (∫ s in (0 : ℝ)..(x 1), g s) = ∫ s in (0 : ℝ)..(x 1), f s
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hx'.1.le]
    exact heq'.mono (Icc_subset_Icc le_rfl hx'.2.le)

end

end ElmanSilvesterWathen.Chapter11
