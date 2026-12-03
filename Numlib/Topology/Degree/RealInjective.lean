/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Numlib.Topology.Degree.Translation
import Numlib.Topology.Degree.WeakUnivalence

/-!
# Degree of a continuous injection on the real line
-/

open Bornology Metric Set

namespace BrouwerDegree

private theorem admissible_Ioo {a b p : ℝ} {f : ℝ → ℝ} (hab : a < b)
    (hf : ContinuousOn f (closure (Ioo a b))) (ha : f a ≠ p) (hb : f b ≠ p) :
    Admissible f (Ioo a b) p := by
  refine ⟨isOpen_Ioo, isBounded_Ioo _ _, hf, ?_⟩
  rintro ⟨x, hx, he⟩
  rw [frontier_Ioo hab] at hx
  rcases hx with (rfl | rfl)
  · exact ha he
  · exact hb he

private theorem value_eq_of_same_sign_on_endpoints (d : BrouwerDegree ℝ)
    {a b : ℝ} {f g : ℝ → ℝ} (hab : a < b)
    (hf : ContinuousOn f (closure (Ioo a b))) (hg : ContinuousOn g (closure (Ioo a b)))
    (ha : (0 < f a ∧ 0 < g a) ∨ (f a < 0 ∧ g a < 0))
    (hb : (0 < f b ∧ 0 < g b) ∨ (f b < 0 ∧ g b < 0)) :
    d.value f (Ioo a b) 0 = d.value g (Ioo a b) 0 := by
  let H (v : ℝ × ℝ) := (1 - v.1) * f v.2 + v.1 * g v.2
  have hf' : ContinuousOn (fun v : ℝ × ℝ ↦ f v.2) (Icc 0 1 ×ˢ closure (Ioo a b)) :=
    hf.comp continuousOn_snd fun _ hv ↦ hv.2
  have hg' : ContinuousOn (fun v : ℝ × ℝ ↦ g v.2) (Icc 0 1 ×ˢ closure (Ioo a b)) :=
    hg.comp continuousOn_snd fun _ hv ↦ hv.2
  have hH : ContinuousOn H (Icc 0 1 ×ˢ closure (Ioo a b)) :=
    ((continuousOn_const.sub continuousOn_fst).mul hf').add (continuousOn_fst.mul hg')
  have hav (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (x : ℝ) (hx : x ∈ frontier (Ioo a b)) :
      H (t, x) ≠ 0 := by
    rw [frontier_Ioo hab] at hx
    have hsgn : (0 < f x ∧ 0 < g x) ∨ (f x < 0 ∧ g x < 0) := by
      rcases hx with (rfl | rfl)
      · exact ha
      · exact hb
    rcases lt_or_eq_of_le ht.2 with ht₁ | rfl
    · have ht' := sub_pos.mpr ht₁
      rcases hsgn with ⟨hf₀, hg₀⟩ | ⟨hf₀, hg₀⟩
      · exact ne_of_gt (add_pos_of_pos_of_nonneg (mul_pos ht' hf₀) (mul_nonneg ht.1 hg₀.le))
      · exact ne_of_lt (add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg ht' hf₀)
          (mul_nonpos_of_nonneg_of_nonpos ht.1 hg₀.le))
    · have hn : g x ≠ 0 := hsgn.elim (fun h ↦ h.2.ne') (fun h ↦ h.2.ne)
      simpa [H] using hn
  simpa only [H, sub_zero, sub_self, one_mul, zero_mul, add_zero, zero_add] using
    d.homotopy_invariance isOpen_Ioo (isBounded_Ioo _ _) hH continuousOn_const hav
      0 (by simp) 1 (by simp)

private theorem value_neg_on_unit_interval (d : BrouwerDegree ℝ) :
    d.value (fun x ↦ -x) (Ioo (-1) 1) 0 = -1 := by
  let f (x : ℝ) := x ^ 2 - 1
  have hf : Continuous f := (continuous_id.pow 2).sub continuous_const
  have had : Admissible f (Ioo (-2) 2) 0 :=
    admissible_Ioo (by norm_num) hf.continuousOn (by norm_num [f]) (by norm_num [f])
  have hc : Admissible (fun _ : ℝ ↦ (3 : ℝ)) (Ioo (-2) 2) 0 :=
    admissible_Ioo (by norm_num) continuousOn_const (by norm_num) (by norm_num)
  have hzero : d.value f (Ioo (-2) 2) 0 = 0 := by
    rw [d.value_eq_of_eqOn_frontier had continuousOn_const (g := fun _ ↦ 3) ?_,
      d.value_eq_zero_of_notMem_closure_image hc]
    · intro hz
      have hsub : (fun _ : ℝ ↦ (3 : ℝ)) '' Ioo (-2) 2 ⊆ {3} := by
        rintro _ ⟨x, _, rfl⟩
        exact mem_singleton _
      have hn := closure_minimal hsub isClosed_singleton hz
      norm_num at hn
    · intro x hx
      rw [frontier_Ioo (by norm_num : (-2 : ℝ) < 2)] at hx
      rcases hx with (rfl | rfl) <;> norm_num [f]
  have hadd := d.additivity had (U₁ := Ioo (-2) 0) (U₂ := Ioo 0 2)
    (Ioo_subset_Ioo le_rfl (by norm_num)) (Ioo_subset_Ioo (by norm_num) le_rfl)
    isOpen_Ioo isOpen_Ioo
    (disjoint_left.mpr fun x h₁ h₂ ↦ h₁.2.not_gt h₂.1) (by
      intro x _ hx
      have he : (x - 1) * (x + 1) = 0 := by dsimp [f] at hx; nlinarith
      rcases mul_eq_zero.mp he with hx | hx
      · have : x = 1 := by linarith
        subst x
        exact Or.inr (by norm_num)
      · have : x = -1 := by linarith
        subst x
        exact Or.inl (by norm_num))
  have hn : d.value f (Ioo (-2) 0) 0 = d.value (fun x ↦ -(x + 1)) (Ioo (-2) 0) 0 :=
    d.value_eq_of_same_sign_on_endpoints (by norm_num) hf.continuousOn
      ((continuous_id.add continuous_const).neg.continuousOn)
      (by norm_num [f]) (by norm_num [f])
  have hp : d.value f (Ioo 0 2) 0 = d.value (fun x ↦ x - 1) (Ioo 0 2) 0 :=
    d.value_eq_of_same_sign_on_endpoints (by norm_num) hf.continuousOn
      ((continuous_id.sub continuous_const).continuousOn)
      (by norm_num [f]) (by norm_num [f])
  have hpos : d.value (fun x ↦ x - 1) (Ioo 0 2) 0 = 1 := by
    have hid : Admissible id (Ioo (0 : ℝ) 2) 1 :=
      admissible_Ioo (by norm_num) continuous_id.continuousOn (by norm_num) (by norm_num)
    exact (d.value_sub_target hid).symm.trans
      (d.normalization isOpen_Ioo (isBounded_Ioo _ _) (by norm_num))
  have hnegAd : Admissible (fun x : ℝ ↦ -(x + 1)) (Ioo (-2) 0) 0 :=
    admissible_Ioo (by norm_num) ((continuous_id.add continuous_const).neg.continuousOn)
      (by norm_num) (by norm_num)
  have hdom : (fun x : ℝ ↦ x + (-1)) ⁻¹' Ioo (-2) 0 = Ioo (-1) 1 := by
    ext x
    simp only [mem_preimage, mem_Ioo]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
  have hneg := d.value_translate_domain hnegAd (-1)
  rw [hdom] at hneg
  simp only [add_assoc, neg_add_cancel, add_zero] at hneg
  rw [hzero, hn, hp, hpos, ← hneg] at hadd
  omega

private theorem value_neg_on_centered_interval (d : BrouwerDegree ℝ) {r : ℝ} (hr : 0 < r) :
    d.value (fun x ↦ -x) (Ioo (-r) r) 0 = -1 := by
  have had (s : ℝ) (hs : 0 < s) : Admissible (fun x : ℝ ↦ -x) (Ioo (-s) s) 0 :=
    admissible_Ioo (by linarith) continuous_neg.continuousOn (by simp [hs.ne']) (by simp [hs.ne'])
  rcases le_total r 1 with h | h
  · rw [← d.excision (had 1 zero_lt_one) (Ioo_subset_Ioo (neg_le_neg h) h) isOpen_Ioo]
    · exact d.value_neg_on_unit_interval
    · intro x _ hx
      have : x = 0 := neg_eq_zero.mp hx
      simp only [this, mem_Ioo, neg_lt_zero, hr, and_self]
  · rw [d.excision (had r hr) (Ioo_subset_Ioo (neg_le_neg h) h) isOpen_Ioo]
    · exact d.value_neg_on_unit_interval
    · intro x _ hx
      have : x = 0 := neg_eq_zero.mp hx
      simp only [this]
      norm_num

/-- A continuous injection on the closure of a bounded open set of the real
line has degree one or negative one at each attained interior value. -/
theorem hasUnitValueOnInjective_real (d : BrouwerDegree ℝ) : d.HasUnitValueOnInjective := by
  intro g U p hadm hinj hp
  obtain ⟨a, ha, rfl⟩ := hp
  obtain ⟨R, hR, hRU⟩ := Metric.isOpen_iff.mp hadm.1 a ha
  let r := R / 2
  have hr : 0 < r := half_pos hR
  let V := Ioo (a - r) (a + r)
  have hlt : a - r < a + r := by linarith
  have haV : a ∈ V := ⟨by linarith, by linarith⟩
  have hcl : closure V ⊆ U := by
    rw [show V = Ioo (a - r) (a + r) by rfl, closure_Ioo hlt.ne, ← Real.closedBall_eq_Icc]
    exact (closedBall_subset_ball (half_lt_self hR)).trans hRU
  have hV : V ⊆ U := subset_closure.trans hcl
  have hg : ContinuousOn g (closure V) := hadm.2.2.1.mono (hcl.trans subset_closure)
  have hadV : Admissible g V (g a) := by
    refine ⟨isOpen_Ioo, isBounded_Ioo _ _, hg, ?_⟩
    rintro ⟨x, hx, he⟩
    have heq := hinj (hcl (frontier_subset_closure hx) |> subset_closure) (subset_closure ha) he
    have hVO : IsOpen V := isOpen_Ioo
    exact hx.2 (hVO.interior_eq.symm ▸ (heq.symm ▸ haV))
  rw [d.excision hadm hV isOpen_Ioo (fun x hx he ↦
    (hinj (subset_closure hx) (subset_closure ha) he).symm ▸ haV), d.value_sub_target hadV]
  have hAi : Icc (a - r) (a + r) ⊆ closure U :=
    (closure_Ioo hlt.ne ▸ hcl).trans subset_closure
  have hM := (hadm.2.2.1.mono hAi).strictMonoOn_of_injOn_Icc' hlt.le (hinj.mono hAi)
  have hleft := left_mem_Icc.mpr hlt.le
  have hright := right_mem_Icc.mpr hlt.le
  have hmiddle := Ioo_subset_Icc_self haV
  have ha₁ : a - r < a := haV.1
  have ha₂ : a < a + r := haV.2
  rcases hM with hM | hM
  · left
    have he := d.value_eq_of_same_sign_on_endpoints (f := fun x ↦ g x - g a)
      (g := fun x ↦ x - a) hlt (hg.sub continuousOn_const)
      (continuous_id.sub continuous_const).continuousOn
      (Or.inr ⟨sub_neg.mpr (hM hleft hmiddle ha₁), sub_neg.mpr ha₁⟩)
      (Or.inl ⟨sub_pos.mpr (hM hmiddle hright ha₂), sub_pos.mpr ha₂⟩)
    have hid : Admissible id V a := admissible_Ioo hlt continuous_id.continuousOn ha₁.ne ha₂.ne'
    exact he.trans ((d.value_sub_target hid).symm.trans
      (d.normalization isOpen_Ioo (isBounded_Ioo _ _) haV))
  · right
    have hsign := d.value_eq_of_same_sign_on_endpoints (f := fun x ↦ g x - g a)
      (g := fun x ↦ a - x) hlt (hg.sub continuousOn_const)
      (continuous_const.sub continuous_id).continuousOn
      (Or.inl ⟨sub_pos.mpr (hM hleft hmiddle ha₁), sub_pos.mpr ha₁⟩)
      (Or.inr ⟨sub_neg.mpr (hM hmiddle hright ha₂), sub_neg.mpr ha₂⟩)
    have hRev : Admissible (fun x ↦ a - x) V 0 := admissible_Ioo hlt
      (continuous_const.sub continuous_id).continuousOn (sub_ne_zero.mpr ha₁.ne')
      (sub_ne_zero.mpr ha₂.ne)
    have he := d.value_translate_domain hRev a
    have hdom : (fun x : ℝ ↦ x + a) ⁻¹' V = Ioo (-r) r := by
      ext x
      simp only [V, mem_preimage, mem_Ioo]
      constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
    rw [hdom] at he
    have hf : (fun x : ℝ ↦ a - (x + a)) = fun x ↦ -x := by
      funext x
      abel
    rw [hf] at he
    exact hsign.trans (he.symm.trans (d.value_neg_on_centered_interval hr))


section Transport

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

private theorem isBounded_preimage_equiv (e : Y ≃L[ℝ] X) {U : Set Y} (hU : IsBounded U) :
    IsBounded (e.symm ⁻¹' U) := by
  change IsBounded (e.toEquiv.symm ⁻¹' U)
  rw [← e.toEquiv.image_eq_preimage_symm]
  exact e.toContinuousLinearMap.lipschitzWith.isBounded_image hU

private theorem admissible_conj (e : Y ≃L[ℝ] X) {g : Y → Y} {U : Set Y} {p : Y}
    (h : Admissible g U p) :
    Admissible (fun x ↦ e (g (e.symm x))) (e.symm ⁻¹' U) (e p) := by
  refine ⟨h.1.preimage e.symm.continuous, isBounded_preimage_equiv e h.2.1, ?_, ?_⟩
  · change ContinuousOn _ (closure (e.symm.toHomeomorph ⁻¹' U))
    rw [← e.symm.toHomeomorph.preimage_closure]
    exact e.continuous.comp_continuousOn
      (h.2.2.1.comp e.symm.continuous.continuousOn fun _ hx ↦ hx)
  · change e p ∉ _ '' frontier (e.symm.toHomeomorph ⁻¹' U)
    rw [← e.symm.toHomeomorph.preimage_frontier]
    rintro ⟨x, hx, he⟩
    exact h.2.2.2 ⟨e.symm x, hx, e.injective he⟩

/-- Continuous linear coordinates transport a Brouwer degree by conjugation. -/
def conjContinuousLinearEquiv (d : BrouwerDegree X) (e : Y ≃L[ℝ] X) : BrouwerDegree Y where
  value g U p := d.value (fun x ↦ e (g (e.symm x))) (e.symm ⁻¹' U) (e p)
  congr hf hg he := d.congr (admissible_conj e hf) (admissible_conj e hg) <| by
    intro x hx
    change x ∈ closure (e.symm.toHomeomorph ⁻¹' _) at hx
    rw [← e.symm.toHomeomorph.preimage_closure] at hx
    exact congrArg e (he hx)
  normalization hU hb hp := by
    rw [show (fun x ↦ e (id (e.symm x))) = id from funext e.apply_symm_apply]
    exact d.normalization
      (hU.preimage e.symm.continuous) (isBounded_preimage_equiv e hb)
      (show e.symm (e _) ∈ _ from by simpa only [e.symm_apply_apply] using hp)
  additivity {_ _ _} h {_ _} h₁ h₂ ho₁ ho₂ hd hc := by
    refine d.additivity (admissible_conj e h) (preimage_mono h₁) (preimage_mono h₂)
      (ho₁.preimage e.symm.continuous) (ho₂.preimage e.symm.continuous)
      (hd.preimage e.symm) ?_
    intro x hx he
    change x ∈ closure (e.symm.toHomeomorph ⁻¹' _) at hx
    rw [← e.symm.toHomeomorph.preimage_closure] at hx
    exact hc _ hx (e.injective he)
  homotopy_invariance {_ H p} hU hb hH hp hav s hs t ht := by
    refine d.homotopy_invariance (hU.preimage e.symm.continuous)
      (isBounded_preimage_equiv e hb) (H := fun x ↦ e (H (x.1, e.symm x.2)))
      (p := fun t ↦ e (p t)) ?_ (e.continuous.comp_continuousOn hp) ?_ s hs t ht
    · have hC : Continuous (fun x : ℝ × X ↦ (x.1, e.symm x.2)) :=
        continuous_fst.prodMk (e.symm.continuous.comp continuous_snd)
      refine e.continuous.comp_continuousOn (hH.comp hC.continuousOn ?_)
      intro x hx
      refine ⟨hx.1, ?_⟩
      have hx₂ : x.2 ∈ closure (e.symm.toHomeomorph ⁻¹' _) := hx.2
      rw [← e.symm.toHomeomorph.preimage_closure] at hx₂
      exact hx₂
    · intro t ht x hx he
      change x ∈ frontier (e.symm.toHomeomorph ⁻¹' _) at hx
      rw [← e.symm.toHomeomorph.preimage_frontier] at hx
      exact hav t ht (e.symm x) hx (e.injective he)

end Transport

/-- The injective degree property holds in one Euclidean dimension. -/
theorem hasUnitValueOnInjective_euclidean_one
    (d : BrouwerDegree (EuclideanSpace ℝ (Fin 1))) : d.HasUnitValueOnInjective := by
  let e : ℝ ≃L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    (PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 ↦ ℝ)).symm
  intro g U p hadm hg hpg
  let f (x : ℝ) := e.symm (g (e x))
  let V := e ⁻¹' U
  have hadm' : Admissible f V (e.symm p) := admissible_conj e.symm hadm
  have hinj : InjOn f (closure V) := by
    have hpre : closure V = e.toHomeomorph ⁻¹' closure U :=
      e.toHomeomorph.preimage_closure U |>.symm
    rw [hpre]
    exact fun x hx y hy he ↦ e.injective (hg hx hy (e.symm.injective he))
  have him : e.symm p ∈ f '' V := by
    obtain ⟨x, hx, rfl⟩ := hpg
    refine ⟨e.symm x, ?_, ?_⟩
    · simpa [V] using hx
    · simp [f]
  have hunit := (d.conjContinuousLinearEquiv e).hasUnitValueOnInjective_real hadm' hinj him
  have hfun : (fun x ↦ e (f (e.symm x))) = g := by
    ext x
    simp [f]
  have hdom : e.symm ⁻¹' V = U := by
    ext x
    simp [V]
  simpa only [conjContinuousLinearEquiv, hfun, hdom, e.apply_symm_apply] using hunit

end BrouwerDegree
