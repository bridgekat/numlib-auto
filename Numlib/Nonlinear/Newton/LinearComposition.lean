/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Numlib.Nonlinear.Newton.LinearApproximation
import Numlib.Nonlinear.Newton.UniformModelRemainder
import Numlib.Topology.Semicontinuity.CompactModels

/-!
# Composition of linear Newton models
-/

open Filter Set Topology
open scoped NNReal

namespace Newton

variable {E F H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup H] [NormedSpace ℝ H]
variable {f : E → F} {g : F → H} {a x : E}

/-- The linear Newton models obtained by composing one outer and one inner model. -/
def composeLinearModels (f : E → F) (Tf : E → Set (E →L[ℝ] F))
    (Tg : F → Set (F →L[ℝ] H)) (x : E) : Set (E →L[ℝ] H) :=
  (fun p : (F →L[ℝ] H) × (E →L[ℝ] F) => p.1.comp p.2) '' (Tg (f x) ×ˢ Tf x)

private theorem composition_remainder_le {A : E →L[ℝ] F} {B : F →L[ℝ] H}
    {C K μ ν : ℝ} {j : ℕ}
    (hC : 0 ≤ C) (hμ : 0 ≤ μ)
    (hnorm : ‖B‖ ≤ C) (hLip : ‖f x - f a‖ ≤ K * ‖x - a‖)
    (hf : ‖f x + A (a - x) - f a‖ ≤ ν * ‖x - a‖ ^ j)
    (hg : ‖g (f x) + B (f a - f x) - g (f a)‖ ≤ μ * ‖f x - f a‖ ^ j) :
    ‖(g ∘ f) x + (B.comp A) (a - x) - (g ∘ f) a‖ ≤
      (μ * K ^ j + C * ν) * ‖x - a‖ ^ j := by
  let e := f x + A (a - x) - f a
  let v := g (f x) + B (f a - f x) - g (f a)
  have heq : (g ∘ f) x + (B.comp A) (a - x) - (g ∘ f) a = v + B e := by
    simp only [Function.comp_apply, ContinuousLinearMap.comp_apply, v, e, map_add, map_sub]
    abel
  rw [heq]
  calc
    ‖v + B e‖ ≤ ‖v‖ + ‖B‖ * ‖e‖ :=
      (norm_add_le _ _).trans (add_le_add le_rfl (B.le_opNorm e))
    _ ≤ μ * (K * ‖x - a‖) ^ j + C * (ν * ‖x - a‖ ^ j) := by
      exact add_le_add (hg.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) hLip _) hμ))
        (mul_le_mul hnorm hf (norm_nonneg _) hC)
    _ = _ := by rw [mul_pow]; ring

/-- Composition preserves the linear Newton model conditions and preserves
a quadratic remainder if both constituent models have quadratic remainders. -/
theorem IsLinearApproximationAt.comp_linearModels {Tf : E → Set (E →L[ℝ] F)}
    {Tg : F → Set (F →L[ℝ] H)} (hf : IsLinearApproximationAt f Tf a)
    (hg : IsLinearApproximationAt g Tg (f a)) :
    let T := composeLinearModels f Tf Tg
    IsLinearApproximationAt (g ∘ f) T a ∧
      (StrongApproximationAt f (fun x => (fun A : E →L[ℝ] F => (A : E → F)) '' Tf x) a →
        StrongApproximationAt g (fun y => (fun B : F →L[ℝ] H => (B : F → H)) '' Tg y) (f a) →
        StrongApproximationAt (g ∘ f) (fun x => (fun A : E →L[ℝ] H => (A : E → H)) '' T x) a) := by
  let T := composeLinearModels f Tf Tg
  let M (x : E) := (fun A : E →L[ℝ] H => (A : E → H)) '' T x
  have hcont : Continuous (fun p : (F →L[ℝ] H) × (E →L[ℝ] F) => p.1.comp p.2) :=
    continuous_fst.clm_comp continuous_snd
  have hne (x : E) : (T x).Nonempty :=
    ((hg.nonempty (f x)).prod (hf.nonempty x)).image _
  have hcompact (x : E) : IsCompact (T x) :=
    ((hg.compact (f x)).prod (hf.compact x)).image hcont
  obtain ⟨K, V, hV, hK⟩ := hf.locallyLipschitz
  have hfAt := hK.continuousOn.continuousAt hV
  obtain ⟨L, W, hW, hL⟩ := hg.locallyLipschitz
  have hLip : ∃ N : NNReal, ∃ U ∈ 𝓝 a, LipschitzOnWith N (g ∘ f) U :=
    ⟨L * K, V ∩ f ⁻¹' W, inter_mem hV (hfAt.eventually hW),
      hL.comp (hK.mono inter_subset_left) (fun x hx => hx.2)⟩
  have hUHC : UpperHemicontinuousAt T a :=
    (((hg.upperHemicontinuousAt.comp hfAt).prod_sets_of_isCompact hf.upperHemicontinuousAt
      (hg.compact (f a)) (hf.compact a)).continuous_image
      ((hg.compact (f a)).prod (hf.compact a))) (hcont.comp continuous_snd)
  have hMne : ∀ᶠ x in 𝓝 a, (M x).Nonempty :=
    Eventually.of_forall fun x => (hne x).image _
  have hMz : ∀ᶠ x in 𝓝 a, ∀ H ∈ M x, H 0 = 0 := by
    refine Eventually.of_forall fun x H hH => ?_
    obtain ⟨A, _, heq⟩ := hH
    rw [← heq]
    exact map_zero A
  obtain ⟨C, hC, hCb⟩ := hg.eventually_norm_le_models
  have hlinear : ApproximationAt (g ∘ f) M a := by
    apply approximationAt_of_eventually_norm_remainder_le hMne hMz
    intro ε hε
    let δ := ε / ((K : ℝ) + C + 1)
    have hδ : 0 < δ := div_pos hε (by positivity)
    filter_upwards [hV, hf.approximation.eventually_norm_remainder_le hδ,
      hfAt.eventually (hg.approximation.eventually_norm_remainder_le hδ),
      hfAt.eventually hCb] with x hx hxF hxG hxC
    rintro _ ⟨_, ⟨⟨B, A⟩, ⟨hB, hA⟩, rfl⟩, rfl⟩
    have hbound := composition_remainder_le (j := 1) hC.le hδ.le (hxC B hB)
      (hK.norm_sub_le hx (mem_of_mem_nhds hV)) (by
        simpa only [pow_one] using hxF A (mem_image_of_mem _ hA))
      (by simpa only [pow_one] using hxG B (mem_image_of_mem _ hB))
    simp only [pow_one] at hbound
    have heq : δ * ((K : ℝ) + C + 1) = ε := by
      dsimp only [δ]
      field_simp
    refine hbound.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    rw [← heq]
    nlinarith only [hδ.le]
  refine ⟨⟨hLip, hlinear, hne, hcompact, hUHC⟩, ?_⟩
  rintro ⟨D₁, hD₁, hF⟩ ⟨D₂, hD₂, hG⟩
  refine ⟨D₂ * (K : ℝ) ^ 2 + C * D₁, by positivity, ?_⟩
  filter_upwards [hV, hF, hfAt.eventually hG, hfAt.eventually hCb] with x hx hxF hxG hxC
  refine ⟨(hne x).image _, ?_⟩
  rintro _ ⟨_, ⟨⟨B, A⟩, ⟨hB, hA⟩, rfl⟩, rfl⟩
  exact ⟨map_zero _, composition_remainder_le (j := 2) hC.le hD₂.le (hxC B hB)
    (hK.norm_sub_le hx (mem_of_mem_nhds hV))
    (hxF.2 A (mem_image_of_mem _ hA)).2 (hxG.2 B (mem_image_of_mem _ hB)).2⟩

end Newton
